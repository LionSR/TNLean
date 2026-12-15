/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Algebra.Matrix.TraceFormDuality
import TNLean.MPS.Tensor.Chain.Defs
import TNLean.MPS.Tensor.VaryingBond.VaryingBondChain

/-!
# Varying-dimension periodic chains, arc spanning, and overlapping-window Lemma 5

Extends the site-dependent closed-chain overlapping-window route of arXiv:1804.04964,
Section `normal_alt` (lines 1915--2255 of `Papers/1804.04964/paper_normal.tex`) to arbitrary
site-dependent physical dimensions `d : Fin n → ℕ` and positive bond dimensions
`D : Fin n → ℕ`.

## Main results

* `VaryingChainTensor.eq_of_trace_pairing_span_rect`,
  `VaryingChainTensor.eq_of_span_mul_left_rect`,
  `VaryingChainTensor.eq_of_mul_span_right_rect`: rectangular trace stripping and factor
  cancellation against spanning families.
* `VaryingChainTensor.exists_bondOperator_of_intertwine_span_rect`: constructs the unique
  square bond operator `X : Matrix (Fin q) (Fin q) ℂ` intertwining spanning rectangular
  families `W₁`, `W₂` (`0 < p, r`).
* `VaryingChainTensor.IsWindowInjective.arc_span`: window injectivity at length `L > 0` with
  positive bond dimensions implies spanning of every arc of length `m ≥ L`.
* `VaryingChainTensor.overlapWindow_exists_bondOperator`: Lemma 5 of arXiv:1804.04964 for
  varying-dimension site-dependent closed chains on `n ≥ 2L + 1` sites.
-/

open scoped Matrix BigOperators Fin.NatCast

namespace VaryingChainTensor

/-! ### Reindexing rectangular matrices along dimension equalities -/

/-- Reindex a rectangular complex matrix along equalities of its row and column dimensions. -/
def matReindex {p₁ q₁ p₂ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂) :
    Matrix (Fin p₁) (Fin q₁) ℂ ≃ₗ[ℂ] Matrix (Fin p₂) (Fin q₂) ℂ :=
  Matrix.reindexLinearEquiv ℂ ℂ (finCongr hp) (finCongr hq)

@[simp] theorem matReindex_refl {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℂ) :
    matReindex rfl rfl M = M := by simp [matReindex]

theorem matReindex_trans {p₁ q₁ p₂ q₂ p₃ q₃ : ℕ}
    (hp₁ : p₁ = p₂) (hq₁ : q₁ = q₂) (hp₂ : p₂ = p₃) (hq₂ : q₂ = q₃)
    (M : Matrix (Fin p₁) (Fin q₁) ℂ) :
    matReindex hp₂ hq₂ (matReindex hp₁ hq₁ M) =
      matReindex (hp₁.trans hp₂) (hq₁.trans hq₂) M := by
  subst hp₁; subst hq₁; subst hp₂; subst hq₂; simp [matReindex]

theorem matReindex_mul {p₁ q₁ r₁ p₂ q₂ r₂ : ℕ}
    (hp : p₁ = p₂) (hq : q₁ = q₂) (hr : r₁ = r₂)
    (M : Matrix (Fin p₁) (Fin q₁) ℂ) (N : Matrix (Fin q₁) (Fin r₁) ℂ) :
    matReindex hp hq M * matReindex hq hr N = matReindex hp hr (M * N) := by
  subst hp; subst hq; subst hr; simp [matReindex]

theorem matReindex_mul_left {p₁ p₂ q r : ℕ} (hp : p₁ = p₂)
    (M : Matrix (Fin p₁) (Fin q) ℂ) (N : Matrix (Fin q) (Fin r) ℂ) :
    matReindex hp rfl M * N = matReindex hp rfl (M * N) := by subst hp; simp [matReindex]

theorem matReindex_mul_right {p q r₁ r₂ : ℕ} (hr : r₁ = r₂)
    (M : Matrix (Fin p) (Fin q) ℂ) (N : Matrix (Fin q) (Fin r₁) ℂ) :
    M * matReindex rfl hr N = matReindex rfl hr (M * N) := by subst hr; simp [matReindex]

theorem matReindex_mul_mid {p q₁ q₂ r : ℕ} (hq : q₁ = q₂)
    (M : Matrix (Fin p) (Fin q₁) ℂ) (N : Matrix (Fin q₂) (Fin r) ℂ) :
    matReindex rfl hq M * N = M * matReindex hq.symm rfl N := by subst hq; simp [matReindex]

theorem trace_matReindex {p₁ p₂ : ℕ} (hp : p₁ = p₂) (M : Matrix (Fin p₁) (Fin p₁) ℂ) :
    Matrix.trace (matReindex hp hp M) = Matrix.trace M := by subst hp; simp [matReindex]

theorem matReindex_span_top {ι : Sort*} {p₁ q₁ p₂ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂)
    (F : ι → Matrix (Fin p₁) (Fin q₁) ℂ) :
    Submodule.span ℂ (Set.range fun i => matReindex hp hq (F i)) = ⊤ ↔
      Submodule.span ℂ (Set.range F) = ⊤ := by subst hp; subst hq; simp [matReindex]

/-! ### Rectangular trace pairing, cancellation, and intertwining -/

private theorem mul_single_apply_same {p q r : ℕ} (M : Matrix (Fin p) (Fin q) ℂ)
    (b : Fin q) (a : Fin r) (i : Fin p) : (M * Matrix.single b a (1 : ℂ)) i a = M i b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single b]
  · simp [Matrix.single]
  · intro k _ hkb; simp [Matrix.single, Ne.symm hkb]
  · simp

private theorem single_mul_apply_same {p q r : ℕ} (M : Matrix (Fin q) (Fin r) ℂ)
    (a : Fin p) (b : Fin q) (k : Fin r) : (Matrix.single a b (1 : ℂ) * M) a k = M b k := by
  rw [Matrix.mul_apply, Finset.sum_eq_single b]
  · simp [Matrix.single]
  · intro x _ hxb; simp [Matrix.single, Ne.symm hxb]
  · simp

private theorem trace_mul_single_rect {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℂ)
    (b : Fin q) (a : Fin p) : Matrix.trace (M * Matrix.single b a (1 : ℂ)) = M a b := by
  rw [Matrix.trace, Finset.sum_eq_single a]
  · exact mul_single_apply_same M b a a
  · intro x _ hxa; rw [Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ => by simp [Matrix.single, Ne.symm hxa]
  · simp

/-- Nondegeneracy of the bilinear trace pairing on rectangular matrices. -/
theorem eq_zero_of_forall_trace_mul_right_rect {p q : ℕ} {M : Matrix (Fin p) (Fin q) ℂ}
    (h : ∀ Q : Matrix (Fin q) (Fin p) ℂ, Matrix.trace (M * Q) = 0) : M = 0 := by
  ext a b
  rw [← trace_mul_single_rect M b a, h (Matrix.single b a (1 : ℂ))]
  rfl

/-- **Rectangular trace stripping against a spanning family** (arXiv:1804.04964, Section
`normal_alt`, lines 1940--1960 and 2134--2179). -/
theorem eq_of_trace_pairing_span_rect {ι : Sort*} {p q : ℕ}
    {F : ι → Matrix (Fin q) (Fin p) ℂ} (hspan : Submodule.span ℂ (Set.range F) = ⊤)
    {M N : Matrix (Fin p) (Fin q) ℂ}
    (h : ∀ i, Matrix.trace (M * F i) = Matrix.trace (N * F i)) : M = N := by
  let φ : Matrix (Fin q) (Fin p) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun Q => Matrix.trace ((M - N) * Q)
      map_add' := fun Q₁ Q₂ => by rw [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c Q => by rw [Matrix.mul_smul, Matrix.trace_smul]; rfl }
  have hφ : φ = 0 := LinearMap.ext_on_range (v := F) hspan fun i => by
    change Matrix.trace ((M - N) * F i) = 0
    rw [Matrix.sub_mul, Matrix.trace_sub, h i, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_forall_trace_mul_right_rect fun Q =>
    congrArg (fun f => f Q) hφ)

/-- **Rectangular trace-duality span criterion.** A subspace `W` of `Matrix (Fin p) (Fin q) ℂ`
whose orthogonal complement under `(X, R) ↦ tr(X * R)` is zero equals `⊤`. -/
theorem eq_top_of_rect_trace_separating {p q : ℕ}
    {W : Submodule ℂ (Matrix (Fin p) (Fin q) ℂ)}
    (hSep : ∀ R : Matrix (Fin q) (Fin p) ℂ,
      (∀ X ∈ W, Matrix.trace (X * R) = 0) → R = 0) : W = ⊤ := by
  rw [← Submodule.dualAnnihilator_eq_bot_iff, eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  let R : Matrix (Fin q) (Fin p) ℂ := Matrix.of fun b a => f (Matrix.single a b (1 : ℂ))
  have hf_eq : ∀ X : Matrix (Fin p) (Fin q) ℂ, f X = Matrix.trace (X * R) := by
    intro X
    refine Matrix.induction_on' X (by simp)
      (fun X₁ X₂ h₁ h₂ => by rw [map_add, Matrix.add_mul, Matrix.trace_add, h₁, h₂])
      (fun a b c => ?_)
    have hsc : Matrix.single a b c = c • Matrix.single a b (1 : ℂ) := by
      ext x y; simp [Matrix.single, smul_eq_mul]
    rw [hsc, map_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    congr 1
    rw [Matrix.trace_mul_comm, trace_mul_single_rect R a b]; rfl
  have hR : R = 0 := hSep R fun X hX => by
    rw [← hf_eq X]; exact (Submodule.mem_dualAnnihilator f).mp hf X hX
  ext X; rw [hf_eq X, hR, Matrix.mul_zero, Matrix.trace_zero]; rfl

/-- **Left cancellation against a spanning rectangular family.** If `0 < p` and
`W : ι → Matrix (Fin p) (Fin q) ℂ` spans `⊤`, then `W a * X = W a * Y` for all `a` implies
`X = Y`. -/
theorem eq_of_span_mul_left_rect {ι : Sort*} {p q r : ℕ} (hp : 0 < p)
    {W : ι → Matrix (Fin p) (Fin q) ℂ} (hspan : Submodule.span ℂ (Set.range W) = ⊤)
    {X Y : Matrix (Fin q) (Fin r) ℂ} (h : ∀ a, W a * X = W a * Y) : X = Y := by
  let L : Matrix (Fin p) (Fin q) ℂ →ₗ[ℂ] Matrix (Fin p) (Fin r) ℂ :=
    { toFun := fun M => M * (X - Y)
      map_add' := fun M₁ M₂ => Matrix.add_mul M₁ M₂ (X - Y)
      map_smul' := fun c M => Matrix.smul_mul c M (X - Y) }
  have hL : L = 0 := LinearMap.ext_on_range (v := W) hspan fun a => by
    change W a * (X - Y) = 0; rw [Matrix.mul_sub, h a, sub_self]
  let i₀ : Fin p := ⟨0, hp⟩
  ext γ k
  have hentry := congrArg (fun M : Matrix (Fin p) (Fin r) ℂ => M i₀ k)
    (congrArg (fun f => f (Matrix.single i₀ γ (1 : ℂ))) hL)
  rw [show L (Matrix.single i₀ γ (1 : ℂ)) = Matrix.single i₀ γ (1 : ℂ) * (X - Y) from rfl,
    single_mul_apply_same] at hentry
  exact sub_eq_zero.mp hentry

/-- **Right cancellation against a spanning rectangular family.** If `0 < r` and
`W : κ → Matrix (Fin q) (Fin r) ℂ` spans `⊤`, then `X * W b = Y * W b` for all `b` implies
`X = Y`. -/
theorem eq_of_mul_span_right_rect {κ : Sort*} {p q r : ℕ} (hr : 0 < r)
    {W : κ → Matrix (Fin q) (Fin r) ℂ} (hspan : Submodule.span ℂ (Set.range W) = ⊤)
    {X Y : Matrix (Fin p) (Fin q) ℂ} (h : ∀ b, X * W b = Y * W b) : X = Y := by
  let R : Matrix (Fin q) (Fin r) ℂ →ₗ[ℂ] Matrix (Fin p) (Fin r) ℂ :=
    { toFun := fun M => (X - Y) * M
      map_add' := fun M₁ M₂ => Matrix.mul_add (X - Y) M₁ M₂
      map_smul' := fun c M => Matrix.mul_smul (X - Y) c M }
  have hR : R = 0 := LinearMap.ext_on_range (v := W) hspan fun b => by
    change (X - Y) * W b = 0; rw [Matrix.sub_mul, h b, sub_self]
  let k₀ : Fin r := ⟨0, hr⟩
  ext i γ
  have hentry := congrArg (fun M : Matrix (Fin p) (Fin r) ℂ => M i k₀)
    (congrArg (fun f => f (Matrix.single γ k₀ (1 : ℂ))) hR)
  rw [show R (Matrix.single γ k₀ (1 : ℂ)) = (X - Y) * Matrix.single γ k₀ (1 : ℂ) from rfl,
    mul_single_apply_same] at hentry
  exact sub_eq_zero.mp hentry

/-- **Rectangular spanning intertwining lemma** (arXiv:1804.04964, Lemma 5, lines 2211--2255 of
`Papers/1804.04964/paper_normal.tex`, generalized to rectangular matrix spaces).

Given spanning families `W₁ : ι → Matrix (Fin p) (Fin q) ℂ` and
`W₂ : κ → Matrix (Fin q) (Fin r) ℂ` (`0 < p, r`) and `F, G` with `F a * W₂ b = W₁ a * G b`,
expanding `E_{β, 0}` over `W₂` produces the unique `X : Matrix (Fin q) (Fin q) ℂ` satisfying
`F a = W₁ a * X` and `G b = X * W₂ b`. -/
theorem exists_bondOperator_of_intertwine_span_rect {ι κ : Type*} {p q r : ℕ}
    (hp : 0 < p) (hr : 0 < r)
    {W₁ : ι → Matrix (Fin p) (Fin q) ℂ} {W₂ : κ → Matrix (Fin q) (Fin r) ℂ}
    (hW₁ : Submodule.span ℂ (Set.range W₁) = ⊤)
    (hW₂ : Submodule.span ℂ (Set.range W₂) = ⊤)
    (F : ι → Matrix (Fin p) (Fin q) ℂ) (G : κ → Matrix (Fin q) (Fin r) ℂ)
    (h : ∀ a b, F a * W₂ b = W₁ a * G b) :
    ∃ X : Matrix (Fin q) (Fin q) ℂ,
      (∀ a, F a = W₁ a * X) ∧ (∀ b, G b = X * W₂ b) := by
  classical
  let k₀ : Fin r := ⟨0, hr⟩
  have hexp : ∀ β : Fin q, ∃ α : κ →₀ ℂ,
      α.sum (fun b c => c • W₂ b) = Matrix.single β k₀ (1 : ℂ) := fun β => by
    simpa [Finsupp.linearCombination_apply] using
      (Finsupp.mem_span_range_iff_exists_finsupp (R := ℂ) (v := W₂)).mp
        (hW₂ ▸ Submodule.mem_top)
  choose α hα using hexp
  let X : Matrix (Fin q) (Fin q) ℂ := fun γ β => (α β).sum (fun b c => c * G b γ k₀)
  have hF : ∀ a, F a = W₁ a * X := fun a => by
    ext i β
    have hsum : F a * (α β).sum (fun b c => c • W₂ b) =
        (α β).sum (fun b c => c • (W₁ a * G b)) := by
      simp only [Finsupp.sum, Matrix.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by rw [Matrix.mul_smul, h a b]
    calc F a i β
        = (F a * Matrix.single β k₀ (1 : ℂ)) i k₀ := (mul_single_apply_same (F a) β k₀ i).symm
      _ = (F a * (α β).sum (fun b c => c • W₂ b)) i k₀ := by rw [hα β]
      _ = ((α β).sum (fun b c => c • (W₁ a * G b))) i k₀ := by rw [hsum]
      _ = (α β).sum (fun b c => c * ∑ γ : Fin q, W₁ a i γ * G b γ k₀) := by
            simp only [Finsupp.sum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
              Matrix.mul_apply]
      _ = ∑ γ : Fin q, W₁ a i γ * (α β).sum (fun b c => c * G b γ k₀) := by
            simp only [Finsupp.sum, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun b _ => by ring
      _ = (W₁ a * X) i β := rfl
  refine ⟨X, hF, fun b => eq_of_span_mul_left_rect hp hW₁ fun a => ?_⟩
  rw [← h a b, hF a, Matrix.mul_assoc]

/-! ### Cyclic site shifts and arc products -/

/-- Advance a site on the `n`-site closed chain by `m` cyclic steps. -/
@[reducible] def shiftSite {n : ℕ} (s : Fin n) : ℕ → Fin n
  | 0 => s
  | m + 1 => finRotate n (shiftSite s m)

@[simp] theorem shiftSite_zero {n : ℕ} (s : Fin n) : shiftSite s 0 = s := rfl

@[simp] theorem shiftSite_succ {n : ℕ} (s : Fin n) (m : ℕ) :
    shiftSite s (m + 1) = finRotate n (shiftSite s m) := rfl

theorem shiftSite_add {n : ℕ} (s : Fin n) (m₁ m₂ : ℕ) :
    shiftSite s (m₁ + m₂) = shiftSite (shiftSite s m₁) m₂ := by
  induction m₂ with
  | zero => rfl
  | succ m₂ ih => rw [← Nat.add_assoc, shiftSite_succ, shiftSite_succ, ih]

theorem shiftSite_succ' {n : ℕ} (s : Fin n) (m : ℕ) :
    shiftSite (finRotate n s) m = shiftSite s (m + 1) := by
  have h1 : shiftSite s 1 = finRotate n s := rfl
  rw [← h1, ← shiftSite_add, Nat.add_comm]

theorem shiftSite_eq_add {n : ℕ} [NeZero n] (s : Fin n) (m : ℕ) :
    shiftSite s m = s + (m : Fin n) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [shiftSite_succ,
        show finRotate n (shiftSite s m) = shiftSite s m + 1 from
          MPSChainTensor.cyclicSucc_eq_add_one _,
        ih, Nat.cast_add, Nat.cast_one, add_assoc]

theorem shiftSite_n {n : ℕ} [NeZero n] (s : Fin n) : shiftSite s n = s := by
  rw [shiftSite_eq_add, Fin.natCast_self, add_zero]

theorem shiftSite_zero_val {n : ℕ} [NeZero n] (k : Fin n) : shiftSite (0 : Fin n) k.val = k := by
  rw [shiftSite_eq_add, zero_add, Fin.cast_val_eq_self]

/-- Physical configurations along an arc of `m` consecutive sites starting at `s`. -/
abbrev ArcWord {n : ℕ} (d : Fin n → ℕ) (s : Fin n) (m : ℕ) : Type :=
  (j : Fin m) → Fin (d (shiftSite s j.val))

private theorem arcWord_val_congr {n : ℕ} {d : Fin n → ℕ} {s : Fin n} {m : ℕ}
    (w : ArcWord d s m) {j₁ j₂ : Fin m} (h : j₁.val = j₂.val) :
    (w j₁).val = (w j₂).val :=
  congrArg (fun j => (w j).val) (Fin.ext h)

/-- Prefix of an arc word of length `m₁ + m₂`. -/
def arcWordTake {n : ℕ} {d : Fin n → ℕ} {s : Fin n} {m₁ m₂ : ℕ}
    (w : ArcWord d s (m₁ + m₂)) : ArcWord d s m₁ := fun j => w (Fin.castAdd m₂ j)

/-- Suffix of an arc word of length `m₁ + m₂`. -/
def arcWordDrop {n : ℕ} {d : Fin n → ℕ} {s : Fin n} {m₁ m₂ : ℕ}
    (w : ArcWord d s (m₁ + m₂)) : ArcWord d (shiftSite s m₁) m₂ :=
  fun j => Fin.cast (congrArg d (shiftSite_add s m₁ j.val)) (w (Fin.natAdd m₁ j))

/-- Concatenation of two adjacent arc words. -/
def arcWordAppend {n : ℕ} {d : Fin n → ℕ} {s : Fin n} {m₁ m₂ : ℕ}
    (w₁ : ArcWord d s m₁) (w₂ : ArcWord d (shiftSite s m₁) m₂) :
    ArcWord d s (m₁ + m₂) := fun j =>
  if h : j.val < m₁ then w₁ ⟨j.val, h⟩
  else Fin.cast
    (congrArg d (by rw [← shiftSite_add, Nat.add_sub_cancel' (Nat.le_of_not_lt h)]))
    (w₂ ⟨j.val - m₁, by omega⟩)

/-- Prepend a single site letter to an arc word starting at the cyclic successor. -/
def arcWordCons {n : ℕ} {d : Fin n → ℕ} {s : Fin n} {m : ℕ}
    (i : Fin (d s)) (w : ArcWord d (finRotate n s) m) :
    ArcWord d s (m + 1)
  | ⟨0, _⟩ => i
  | ⟨k + 1, hk⟩ =>
      Fin.cast (congrArg d (shiftSite_succ' s k)) (w ⟨k, Nat.lt_of_succ_lt_succ hk⟩)

/-- Drop the last letter of a nonempty arc word. -/
def arcWordInit {n : ℕ} {d : Fin n → ℕ} {s : Fin n} {m : ℕ}
    (w : ArcWord d s (m + 1)) : ArcWord d s m := fun j => w j.castSucc

/-- Drop the first letter of a nonempty arc word. -/
def arcWordTail {n : ℕ} {d : Fin n → ℕ} {s : Fin n} {m : ℕ}
    (w : ArcWord d s (m + 1)) : ArcWord d (finRotate n s) m :=
  fun j => Fin.cast (congrArg d (shiftSite_succ' s j.val).symm) (w j.succ)

/-- Append a single letter at the end of an arc word. -/
def arcWordSnoc {n : ℕ} {d : Fin n → ℕ} {s : Fin n} {m : ℕ}
    (w : ArcWord d s m) (i : Fin (d (shiftSite s m))) : ArcWord d s (m + 1) :=
  Fin.lastCases i (fun j => w j)

/-- Reindex an arc word along an equality of lengths. -/
def arcWordCast {n : ℕ} {d : Fin n → ℕ} {s : Fin n} {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (w : ArcWord d s m₁) : ArcWord d s m₂ := fun j => w (Fin.cast hm.symm j)

/-- Reindex an arc word along an equality of starting sites. -/
def arcWordRebase {n : ℕ} {d : Fin n → ℕ} {s₁ s₂ : Fin n} {m : ℕ} (hs : s₁ = s₂)
    (w : ArcWord d s₁ m) : ArcWord d s₂ m :=
  fun j => Fin.cast (congrArg (fun t => d (shiftSite t j.val)) hs) (w j)

/-- View a closed-chain configuration as an arc word of length `n` starting at site `0`. -/
def arcWordOfConfig {n : ℕ} [NeZero n] {d : Fin n → ℕ} (σ : (k : Fin n) → Fin (d k)) :
    ArcWord d (0 : Fin n) n :=
  fun k => Fin.cast (congrArg d (shiftSite_zero_val k).symm) (σ k)

theorem arcWordAppend_take_drop {n : ℕ} {d : Fin n → ℕ} {s : Fin n} {m₁ m₂ : ℕ}
    (w : ArcWord d s (m₁ + m₂)) :
    arcWordAppend (arcWordTake w) (arcWordDrop w) = w := by
  funext j; apply Fin.ext
  unfold arcWordAppend arcWordTake arcWordDrop
  by_cases h : j.val < m₁
  · rw [dite_eq_left h]; exact arcWord_val_congr w rfl
  · rw [dite_eq_right h, Fin.val_cast, Fin.val_cast]
    exact arcWord_val_congr w (by simp only [Fin.val_natAdd]; omega)

theorem arcWordCons_head_tail {n : ℕ} {d : Fin n → ℕ} {s : Fin n} {m : ℕ}
    (w : ArcWord d s (m + 1)) : arcWordCons (w 0) (arcWordTail w) = w := by
  funext ⟨k, hk⟩
  cases k with
  | zero => rfl
  | succ k => apply Fin.ext; rfl

/-- **Arc product of a varying-dimension closed chain** (arXiv:1804.04964, Section
`normal_alt`, lines 1915--2255 of `Papers/1804.04964/paper_normal.tex`). -/
def arcEval {n : ℕ} {d D : Fin n → ℕ} (A : VaryingChainTensor d D) (s : Fin n) (m : ℕ)
    (w : ArcWord d s m) : Matrix (Fin (D s)) (Fin (D (shiftSite s m))) ℂ :=
  Kraus.Chain.eval
    (fun j => Fin (d (shiftSite s j)))
    (fun j => Fin (D (shiftSite s j)))
    (fun j => A (shiftSite s j.val))
    w

@[simp] theorem arcEval_zero {n : ℕ} {d D : Fin n → ℕ} (A : VaryingChainTensor d D) (s : Fin n)
    (w : ArcWord d s 0) : arcEval A s 0 w = 1 := rfl

/-- Peeling off the rightmost site matrix of an arc product. -/
theorem arcEval_succ' {n : ℕ} {d D : Fin n → ℕ} (A : VaryingChainTensor d D) (s : Fin n) {m : ℕ}
    (w : ArcWord d s (m + 1)) :
    arcEval A s (m + 1) w =
      arcEval A s m (arcWordInit w) * A (shiftSite s m) (w (Fin.last m)) :=
  Kraus.Chain.eval_succ'
    (fun j => Fin (d (shiftSite s j))) (fun j => Fin (D (shiftSite s j)))
    (fun j => A (shiftSite s j.val)) w

theorem arcEval_snoc {n : ℕ} {d D : Fin n → ℕ} (A : VaryingChainTensor d D) (s : Fin n) {m : ℕ}
    (w : ArcWord d s m) (i : Fin (d (shiftSite s m))) :
    arcEval A s (m + 1) (arcWordSnoc w i) = arcEval A s m w * A (shiftSite s m) i := by
  rw [arcEval_succ']
  have hinit : arcWordInit (arcWordSnoc w i) = w := funext fun j => by
    simp [arcWordInit, arcWordSnoc]
  rw [hinit, show arcWordSnoc w i (Fin.last m) = i from by simp [arcWordSnoc]]

theorem arcEval_cast {n : ℕ} {d D : Fin n → ℕ} (A : VaryingChainTensor d D) (s : Fin n)
    {m₁ m₂ : ℕ} (hm : m₁ = m₂) (w : ArcWord d s m₁) :
    arcEval A s m₂ (arcWordCast hm w) =
      matReindex rfl (congrArg (fun m => D (shiftSite s m)) hm) (arcEval A s m₁ w) := by
  subst hm
  have h : arcWordCast rfl w = w := funext fun j => by simp [arcWordCast]
  rw [h, matReindex_refl]

theorem arcEval_rebase {n : ℕ} {d D : Fin n → ℕ} (A : VaryingChainTensor d D)
    {s₁ s₂ : Fin n} (hs : s₁ = s₂) (m : ℕ) (w : ArcWord d s₁ m) :
    arcEval A s₂ m (arcWordRebase hs w) =
      matReindex (congrArg D hs) (congrArg (fun t => D (shiftSite t m)) hs)
        (arcEval A s₁ m w) := by
  subst hs
  have h : arcWordRebase rfl w = w := funext fun j => by simp [arcWordRebase]
  rw [h, matReindex_refl]

private theorem siteMat_congr_site {n : ℕ} {d D : Fin n → ℕ} (A : VaryingChainTensor d D)
    {s₁ s₂ : Fin n} (hs : s₁ = s₂) (i : Fin (d s₂)) :
    A s₁ (Fin.cast (congrArg d hs.symm) i) =
      matReindex (congrArg D hs.symm) (congrArg (fun t => D (finRotate n t)) hs.symm)
        (A s₂ i) := by
  subst hs; simp [matReindex]

/-- Concatenation splits an arc product at the intermediate bond. -/
theorem arcEval_append {n : ℕ} {d D : Fin n → ℕ} (A : VaryingChainTensor d D) (s : Fin n)
    {m₁ m₂ : ℕ} (w₁ : ArcWord d s m₁) (w₂ : ArcWord d (shiftSite s m₁) m₂) :
    matReindex rfl (congrArg D (shiftSite_add s m₁ m₂))
        (arcEval A s (m₁ + m₂) (arcWordAppend w₁ w₂)) =
      arcEval A s m₁ w₁ * arcEval A (shiftSite s m₁) m₂ w₂ := by
  induction m₂ with
  | zero =>
      have heq : arcWordAppend w₁ w₂ = w₁ := funext fun j => by simp [arcWordAppend]
      rw [heq, arcEval_zero, Matrix.mul_one, matReindex_refl]
      rfl
  | succ m₂ ih =>
      have hinit : arcWordInit (m := m₁ + m₂) (arcWordAppend (m₁ := m₁) (m₂ := m₂ + 1) w₁ w₂) =
          arcWordAppend w₁ (arcWordInit w₂) := by
        funext j; apply Fin.ext
        unfold arcWordInit arcWordAppend
        by_cases h : j.val < m₁
        · simp [h]
        · simp only [Fin.val_castSucc, dite_eq_right h, Fin.val_cast]
          exact arcWord_val_congr w₂ rfl
      have hsite : shiftSite s (m₁ + m₂) = shiftSite (shiftSite s m₁) m₂ := shiftSite_add s m₁ m₂
      have hidx : arcWordAppend w₁ w₂ (Fin.last (m₁ + m₂)) =
          Fin.cast (congrArg d hsite.symm) (w₂ (Fin.last m₂)) := by
        apply Fin.ext; unfold arcWordAppend
        rw [dite_eq_right (by simp : ¬ (Fin.last (m₁ + m₂)).val < m₁), Fin.val_cast, Fin.val_cast]
        exact arcWord_val_congr w₂ (by simp)
      have hlast := siteMat_congr_site A hsite (w₂ (Fin.last m₂))
      rw [← hidx] at hlast
      have hpeel : arcEval A s (m₁ + (m₂ + 1)) (arcWordAppend w₁ w₂) =
          arcEval A s (m₁ + m₂) (arcWordInit (m := m₁ + m₂)
            (arcWordAppend (m₁ := m₁) (m₂ := m₂ + 1) w₁ w₂)) *
            A (shiftSite s (m₁ + m₂)) (arcWordAppend (m₁ := m₁) (m₂ := m₂ + 1) w₁ w₂
              (Fin.last (m₁ + m₂))) :=
        arcEval_succ' A s (m := m₁ + m₂) (arcWordAppend (m₁ := m₁) (m₂ := m₂ + 1) w₁ w₂)
      rw [hpeel, hinit, hlast, arcEval_succ', ← Matrix.mul_assoc, ← ih,
        ← matReindex_mul_right, matReindex_trans, ← matReindex_mul_mid]

/-- Peeling off the leftmost site matrix of an arc product. -/
theorem arcEval_cons {n : ℕ} {d D : Fin n → ℕ} (A : VaryingChainTensor d D) (s : Fin n) {m : ℕ}
    (i : Fin (d s)) (w : ArcWord d (finRotate n s) m) :
    matReindex rfl (congrArg D (shiftSite_succ' s m).symm)
        (arcEval A s (m + 1) (arcWordCons i w)) =
      A s i * arcEval A (finRotate n s) m w := by
  let w₁ : ArcWord d s 1 := fun j => Fin.cast (congrArg d (by
    have hj : j.val = 0 := Nat.lt_one_iff.mp j.isLt; rw [hj, shiftSite_zero])) i
  have h1 : arcEval A s 1 w₁ = A s i := by
    rw [arcEval_succ', arcEval_zero, Matrix.one_mul]
    congr 1
  have happ : arcWordCast (Nat.add_comm 1 m) (arcWordAppend w₁ w) = arcWordCons i w := by
    funext ⟨k, hk⟩
    cases k with
    | zero => apply Fin.ext; simp [arcWordCast, arcWordAppend, arcWordCons, w₁]
    | succ k =>
        apply Fin.ext
        simp only [arcWordCast, arcWordAppend, arcWordCons, Fin.val_cast]
        rw [dite_eq_right (by omega : ¬ k + 1 < 1), Fin.val_cast]
        exact arcWord_val_congr w (by simp)
  rw [← happ, arcEval_cast, matReindex_trans]
  have hsplit := arcEval_append A s w₁ w
  rw [h1] at hsplit
  exact hsplit

/-- Peeling off the leftmost site matrix of an arbitrary nonempty arc word. -/
theorem arcEval_head_tail {n : ℕ} {d D : Fin n → ℕ} (A : VaryingChainTensor d D) (s : Fin n)
    {m : ℕ} (w : ArcWord d s (m + 1)) :
    matReindex rfl (congrArg D (shiftSite_succ' s m).symm) (arcEval A s (m + 1) w) =
      A s (w 0) * arcEval A (finRotate n s) m (arcWordTail w) := by
  conv_lhs => rw [← arcWordCons_head_tail w]
  exact arcEval_cons A s (w 0) (arcWordTail w)

section ClosedChain

variable {n : ℕ} [NeZero n]

/-- Full-cycle matrix product starting and ending at bond `s`, closed via `shiftSite s n = s`. -/
def cycleEval {d D : Fin n → ℕ} (A : VaryingChainTensor d D) (s : Fin n)
    (w : ArcWord d s n) : Matrix (Fin (D s)) (Fin (D s)) ℂ :=
  matReindex rfl (congrArg D (shiftSite_n s)) (arcEval A s n w)

/-- Closed-chain state amplitude `tr(A_0^{σ_0} ⋯ A_{n-1}^{σ_{n-1}})` of a varying-dimension
periodic chain. -/
def coeff {d D : Fin n → ℕ} (A : VaryingChainTensor d D)
    (σ : (k : Fin n) → Fin (d k)) : ℂ :=
  Matrix.trace (cycleEval A (0 : Fin n) (arcWordOfConfig σ))

/-- The closed-chain coefficient expands as the sum over cyclic virtual paths around the ring. -/
theorem coeff_eq_sum_cyclic {d D : Fin n → ℕ} (A : VaryingChainTensor d D)
    (σ : (k : Fin n) → Fin (d k)) :
    coeff A σ = ∑ α : (k : Fin n) → Fin (D k), ∏ k, A k (σ k) (α k) (α (finRotate n k)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have htr : coeff A σ = ∑ a : Fin (D (shiftSite (0 : Fin (m + 1)) 0)),
      Kraus.Chain.eval
        (fun j => Fin (d (shiftSite (0 : Fin (m + 1)) j)))
        (fun j => Fin (D (shiftSite (0 : Fin (m + 1)) j)))
        (fun j => A (shiftSite (0 : Fin (m + 1)) j.val))
        (arcWordOfConfig σ) a
        ((finCongr (congrArg D (shiftSite_n (0 : Fin (m + 1)))).symm) a) := rfl
  rw [htr, Kraus.Chain.sum_diag_eval_eq_sum_cyclic
    (fun j => Fin (d (shiftSite (0 : Fin (m + 1)) j)))
    (fun j => Fin (D (shiftSite (0 : Fin (m + 1)) j)))
    (fun j => A (shiftSite (0 : Fin (m + 1)) j.val))
    (arcWordOfConfig σ)
    (finCongr (congrArg D (shiftSite_n (0 : Fin (m + 1)))).symm)]
  let e : ((k : Fin (m + 1)) → Fin (D (shiftSite (0 : Fin (m + 1)) k.val))) ≃
      ((k : Fin (m + 1)) → Fin (D k)) :=
    Equiv.piCongrRight fun k => finCongr (congrArg D (shiftSite_zero_val k))
  refine Fintype.sum_equiv e _ _ fun g => Finset.prod_congr rfl fun k _ => ?_
  have hsk : shiftSite (0 : Fin (m + 1)) k.val = k := shiftSite_zero_val k
  have hsk1 : shiftSite (0 : Fin (m + 1)) (k.val + 1) = finRotate (m + 1) k := by
    rw [shiftSite_succ, hsk]
  have hsnoc : ∀ (j : Fin (m + 2)),
      (Fin.snoc (α := fun q : Fin (m + 2) => Fin (D (shiftSite (0 : Fin (m + 1)) q.val))) g
        ((finCongr (congrArg D (shiftSite_n (0 : Fin (m + 1)))).symm)
          (g ⟨0, Nat.succ_pos m⟩)) j).val =
      if h : j.val < m + 1 then (g ⟨j.val, h⟩).val else (g ⟨0, Nat.succ_pos m⟩).val := by
    intro j
    refine Fin.lastCases ?_ (fun p => ?_) j
    · simp [Fin.snoc_last]
      rfl
    · simp [Fin.snoc_castSucc, p.isLt]
  have hrot_val : (Fin.snoc
      (α := fun q : Fin (m + 2) => Fin (D (shiftSite (0 : Fin (m + 1)) q.val))) g
      ((finCongr (congrArg D (shiftSite_n (0 : Fin (m + 1)))).symm)
        (g ⟨0, Nat.succ_pos m⟩)) k.succ).val = (e g (finRotate (m + 1) k)).val := by
    rw [hsnoc k.succ]
    simp only [Fin.val_succ, e, Equiv.piCongrRight_apply]
    by_cases hk : k.val + 1 < m + 1
    · rw [dite_eq_left hk]
      have hrot : finRotate (m + 1) k = ⟨k.val + 1, hk⟩ := by
        apply Fin.ext
        cases m with
        | zero => omega
        | succ m' => simp [finRotate_apply, Fin.val_add, Nat.mod_eq_of_lt hk]
      rw [hrot]; rfl
    · rw [dite_eq_right hk]
      have hrot : finRotate (m + 1) k = ⟨0, Nat.succ_pos m⟩ := by
        apply Fin.ext
        cases m with
        | zero => simp [Fin.eq_zero]
        | succ m' =>
          have hkv : k.val = m' + 1 := by omega
          simp [finRotate_apply, Fin.val_add, hkv]
      rw [hrot]; rfl
  have hentry : ∀ {s₁ s₂ : Fin (m + 1)} (hs : s₁ = s₂)
      (i₁ : Fin (d s₁)) (i₂ : Fin (d s₂)) (_ : i₁.val = i₂.val)
      (a₁ : Fin (D s₁)) (a₂ : Fin (D s₂)) (_ : a₁.val = a₂.val)
      (b₁ : Fin (D (finRotate (m + 1) s₁))) (b₂ : Fin (D (finRotate (m + 1) s₂)))
      (_ : b₁.val = b₂.val),
      A s₁ i₁ a₁ b₁ = A s₂ i₂ a₂ b₂ := by
    intro s₁ s₂ hs i₁ i₂ hi a₁ a₂ ha b₁ b₂ hb
    subst hs
    rw [Fin.ext hi, Fin.ext ha, Fin.ext hb]
  exact hentry hsk _ _ rfl _ _ rfl _ _ hrot_val

/-- On a `VaryingBondChain`, `VaryingChainTensor.coeff` agrees with `VaryingBondChain.coeff`. -/
theorem coeff_varyingBondChain {d D : ℕ} (A : VaryingBondChain d D n) (σ : Fin n → Fin d) :
    coeff (d := fun _ : Fin n => d) (D := A.bondDim) A.tensor σ = A.coeff σ := by
  rw [coeff_eq_sum_cyclic, A.coeff_eq_sum_cyclic]

private def rotateCycleWord {d : Fin n → ℕ} (s : Fin n) (w : ArcWord d s n) :
    ArcWord d (finRotate n s) n :=
  let hm : n = (n - 1) + 1 := by have := NeZero.pos n; omega
  let w' : ArcWord d s ((n - 1) + 1) := arcWordCast hm w
  arcWordCast hm.symm
    (arcWordSnoc (arcWordTail w')
      (Fin.cast (congrArg d (by
        rw [Fin.val_zero, shiftSite_zero, shiftSite_succ', ← hm, shiftSite_n])) (w' 0)))

private theorem trace_cycleEval_rotate {d D : Fin n → ℕ} (A : VaryingChainTensor d D)
    (s : Fin n) (w : ArcWord d s n) :
    Matrix.trace (cycleEval A s w) =
      Matrix.trace (cycleEval A (finRotate n s) (rotateCycleWord s w)) := by
  have hm : n = (n - 1) + 1 := by have := NeZero.pos n; omega
  let w' : ArcWord d s ((n - 1) + 1) := arcWordCast hm w
  let i0 : Fin (d s) := w' 0
  have hw_eq : w = arcWordCast hm.symm w' := funext fun j => by simp [w', arcWordCast]
  have hhs : shiftSite (finRotate n s) (n - 1) = s := by
    rw [shiftSite_succ', ← hm, shiftSite_n]
  have hLHS : cycleEval A s w =
      A s i0 * matReindex rfl (congrArg D hhs)
        (arcEval A (finRotate n s) (n - 1) (arcWordTail w')) := by
    rw [hw_eq, cycleEval, arcEval_cast, matReindex_trans, matReindex_mul_right,
      ← arcEval_head_tail A s w', matReindex_trans]
  have hRHS : cycleEval A (finRotate n s) (rotateCycleWord s w) =
      matReindex rfl (congrArg D hhs)
          (arcEval A (finRotate n s) (n - 1) (arcWordTail w')) *
        A s i0 := by
    change matReindex rfl (congrArg D (shiftSite_n (finRotate n s)))
      (arcEval A (finRotate n s) n
        (arcWordCast hm.symm
          (arcWordSnoc (arcWordTail w') (Fin.cast (congrArg d hhs.symm) i0)))) = _
    rw [arcEval_cast, matReindex_trans, arcEval_snoc, siteMat_congr_site A hhs i0,
      ← matReindex_mul rfl (congrArg D hhs)
        (congrArg (fun t => D (finRotate n t)) hhs),
      matReindex_trans, matReindex_mul_right]
    simp
  rw [hLHS, hRHS, Matrix.trace_mul_comm]

/-- Equal closed-chain amplitudes at site `0` yield equal full-cycle traces at every starting
site `s : Fin n`, even when `A` and `B` have a priori different bond dimensions `D_A`, `D_B`. -/
theorem trace_cycleEval_eq_of_coeff_eq {d D_A D_B : Fin n → ℕ}
    {A : VaryingChainTensor d D_A} {B : VaryingChainTensor d D_B}
    (hAB : ∀ σ, coeff A σ = coeff B σ) (s : Fin n) (w : ArcWord d s n) :
    Matrix.trace (cycleEval A s w) = Matrix.trace (cycleEval B s w) := by
  have hrot_inv : ∀ (t : Fin n) (u : ArcWord d (finRotate n t) n),
      ∃ v : ArcWord d t n, rotateCycleWord t v = u := by
    intro t u
    have hm : n = (n - 1) + 1 := by have := NeZero.pos n; omega
    let u' : ArcWord d (finRotate n t) ((n - 1) + 1) := arcWordCast hm u
    have hhs : shiftSite (finRotate n t) (n - 1) = t := by
      rw [shiftSite_succ', ← hm, shiftSite_n]
    let v : ArcWord d t n :=
      arcWordCast hm.symm
        (arcWordCons (Fin.cast (congrArg d hhs) (u' (Fin.last (n - 1)))) (arcWordInit u'))
    refine ⟨v, funext fun j => Fin.ext ?_⟩
    let wrot := arcWordSnoc (arcWordTail (arcWordCast hm v))
      (Fin.cast (congrArg d (by
        rw [Fin.val_zero, shiftSite_zero, shiftSite_succ', ← hm, shiftSite_n]))
        (arcWordCast hm v 0))
    by_cases hj : j.val < n - 1
    · trans (wrot (⟨j.val, hj⟩ : Fin (n - 1)).castSucc).val
      · exact arcWord_val_congr wrot rfl
      · simp only [wrot, arcWordSnoc, Fin.lastCases_castSucc, arcWordTail, Fin.val_cast]
        trans (arcWordCons (Fin.cast (congrArg d hhs) (u' (Fin.last (n - 1))))
          (arcWordInit u') ⟨j.val + 1, by omega⟩).val
        · exact arcWord_val_congr _ rfl
        · exact arcWord_val_congr u rfl
    · trans (wrot (Fin.last (n - 1))).val
      · exact arcWord_val_congr wrot (by have := j.isLt; rw [Fin.val_cast, Fin.val_last]; omega)
      · simp only [wrot, arcWordSnoc, Fin.lastCases_last, Fin.val_cast]
        trans (arcWordCons (Fin.cast (congrArg d hhs) (u' (Fin.last (n - 1))))
          (arcWordInit u') ⟨0, by omega⟩).val
        · exact arcWord_val_congr _ rfl
        · exact arcWord_val_congr u (by have := j.isLt; rw [Fin.val_cast, Fin.val_last]; omega)
  have hstep : ∀ (k : ℕ) (w : ArcWord d (shiftSite (0 : Fin n) k) n),
      Matrix.trace (cycleEval A (shiftSite (0 : Fin n) k) w) =
        Matrix.trace (cycleEval B (shiftSite (0 : Fin n) k) w) := by
    intro k
    induction k with
    | zero =>
        intro w
        let σ : (j : Fin n) → Fin (d j) :=
          fun j => Fin.cast (congrArg d (shiftSite_zero_val j)) (w j)
        have hσ : arcWordOfConfig σ = w := funext fun j => by
          apply Fin.ext; simp [arcWordOfConfig, σ]
        rw [← hσ]; exact hAB σ
    | succ k ih =>
        intro w
        obtain ⟨v, hv⟩ := hrot_inv (shiftSite (0 : Fin n) k) w
        rw [← hv, ← trace_cycleEval_rotate A, ← trace_cycleEval_rotate B]
        exact ih v
  have hs : shiftSite (0 : Fin n) s.val = s := shiftSite_zero_val s
  have h := hstep s.val (arcWordRebase hs.symm w)
  have hre : ∀ {D : Fin n → ℕ} (T : VaryingChainTensor d D),
      Matrix.trace (cycleEval T (shiftSite (0 : Fin n) s.val) (arcWordRebase hs.symm w)) =
        Matrix.trace (cycleEval T s w) := by
    intro D T
    rw [cycleEval, cycleEval, arcEval_rebase T hs.symm n w, matReindex_trans]
    have htr := trace_matReindex (congrArg D hs.symm) (cycleEval T s w)
    rw [cycleEval, matReindex_trans] at htr; exact htr
  rw [hre A, hre B] at h; exact h

/-! ### Window injectivity and arc spanning for `m ≥ L` -/

/-- **Window injectivity of a varying-dimension closed chain** (arXiv:1804.04964, Section
`normal_alt`, lines 1928--1940 of `Papers/1804.04964/paper_normal.tex`, generalized to window
length `L` and site-dependent physical and bond dimensions). -/
def IsWindowInjective {d D : Fin n → ℕ} (A : VaryingChainTensor d D) (L : ℕ) : Prop :=
  ∀ s : Fin n, Submodule.span ℂ (Set.range (arcEval A s L)) = ⊤

omit [NeZero n] in
/-- **Arc spanning for `m ≥ L`** (arXiv:1804.04964, Section `normal_alt`, line 1940,
varying-dimension form). Proved by induction on `m ≥ L` via rectangular trace nondegeneracy. -/
theorem IsWindowInjective.arc_span {d D : Fin n → ℕ} {A : VaryingChainTensor d D}
    {L : ℕ} (hL : 0 < L) (hD : ∀ k, 0 < D k) (hA : IsWindowInjective A L)
    {m : ℕ} (hm : L ≤ m) (s : Fin n) :
    Submodule.span ℂ (Set.range (arcEval A s m)) = ⊤ := by
  induction m, hm using Nat.le_induction generalizing s with
  | base => exact hA s
  | succ m hLm IH =>
      apply eq_top_of_rect_trace_separating
      intro R hR
      let R' : Matrix (Fin (D (shiftSite (finRotate n s) m))) (Fin (D s)) ℂ :=
        matReindex (congrArg D (shiftSite_succ' s m).symm) rfl R
      have hRA : ∀ i : Fin (d s), R' * A s i = 0 := fun i => by
        apply eq_of_trace_pairing_span_rect (F := arcEval A (finRotate n s) m)
          (IH (finRotate n s)) (N := 0)
        intro u
        rw [Matrix.zero_mul, Matrix.trace_zero]
        have hmem := hR (arcEval A s (m + 1) (arcWordCons i u))
          (Submodule.subset_span ⟨arcWordCons i u, rfl⟩)
        have hcons := arcEval_cons A s i u
        calc Matrix.trace ((R' * A s i) * arcEval A (finRotate n s) m u)
            = Matrix.trace ((A s i * arcEval A (finRotate n s) m u) * R') := by
                rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
          _ = Matrix.trace (matReindex rfl (congrArg D (shiftSite_succ' s m).symm)
                (arcEval A s (m + 1) (arcWordCons i u)) * R') := by rw [← hcons]
          _ = Matrix.trace (arcEval A s (m + 1) (arcWordCons i u) * R) := by
                simp only [R']; rw [matReindex_mul_mid, matReindex_trans, matReindex_refl]
          _ = 0 := hmem
      obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
      have hRL : ∀ w : ArcWord d s (L' + 1), R' * arcEval A s (L' + 1) w = 0 := fun w => by
        have hre : matReindex rfl (congrArg D (shiftSite_succ' s L').symm)
            (R' * arcEval A s (L' + 1) w) = 0 := by
          rw [← matReindex_mul_right, arcEval_head_tail A s w, ← Matrix.mul_assoc, hRA (w 0),
            Matrix.zero_mul]
        exact (matReindex rfl (congrArg D (shiftSite_succ' s L').symm)).injective
          (by rw [hre, map_zero])
      have hR'0 : R' = 0 := eq_of_mul_span_right_rect (hD (shiftSite s (L' + 1))) (hA s)
        fun w => by rw [Matrix.zero_mul]; exact hRL w
      exact (matReindex (congrArg D (shiftSite_succ' s m).symm) rfl).injective
        (by rw [map_zero]; exact hR'0)

/-- Full-cycle products of a window-injective chain span the square matrix algebra at every
bond `s : Fin n`, provided `0 < L ≤ n`. -/
theorem IsWindowInjective.cycleEval_span {d D : Fin n → ℕ} {A : VaryingChainTensor d D}
    {L : ℕ} (hL : 0 < L) (hn : L ≤ n) (hD : ∀ k, 0 < D k) (hA : IsWindowInjective A L)
    (s : Fin n) : Submodule.span ℂ (Set.range (cycleEval A s)) = ⊤ :=
  (matReindex_span_top rfl (congrArg D (shiftSite_n s)) (arcEval A s n)).mpr
    (hA.arc_span hL hD hn s)

/-! ### Varying-dimension overlapping-window Lemma 5 -/

private theorem window_letter_step {d D : Fin n → ℕ} {A : VaryingChainTensor d D}
    {L : ℕ} (hL : 0 < L) (hn : 2 * L + 1 ≤ n) (hD : ∀ k, 0 < D k)
    (hA : IsWindowInjective A L) {r : Fin n} {j q : ℕ} (hq : L + (j + 1) + q = n)
    {C : ArcWord d (shiftSite r j) L →
      Matrix (Fin (D (shiftSite r j))) (Fin (D (shiftSite r (L + j)))) ℂ}
    {C' : ArcWord d (shiftSite r (j + 1)) L →
      Matrix (Fin (D (shiftSite r (j + 1)))) (Fin (D (shiftSite r (L + (j + 1))))) ℂ}
    (hstate : ∀ (pre : ArcWord d r j) (u : ArcWord d (shiftSite r j) (L + 1))
      (post : ArcWord d (shiftSite r (L + (j + 1))) q),
      Matrix.trace (arcEval A r j pre *
          (C (arcWordInit u) *
            A (shiftSite r (L + j)) (Fin.cast (congrArg d (by
              rw [Fin.val_last, ← shiftSite_add, Nat.add_comm])) (u (Fin.last L)))) *
          matReindex rfl (congrArg D (by rw [← shiftSite_add, hq, shiftSite_n]))
            (arcEval A (shiftSite r (L + (j + 1))) q post)) =
        Matrix.trace (arcEval A r j pre *
          (A (shiftSite r j) (u 0) * C' (arcWordTail u)) *
          matReindex rfl (congrArg D (by rw [← shiftSite_add, hq, shiftSite_n]))
            (arcEval A (shiftSite r (L + (j + 1))) q post)))
    (u : ArcWord d (shiftSite r j) (L + 1)) :
    C (arcWordInit u) *
        A (shiftSite r (L + j)) (Fin.cast (congrArg d (by
          rw [Fin.val_last, ← shiftSite_add, Nat.add_comm])) (u (Fin.last L))) =
      A (shiftSite r j) (u 0) * C' (arcWordTail u) := by
  have hs2 : shiftSite (shiftSite r (L + (j + 1))) (q + j) = shiftSite r j := by
    rw [← shiftSite_add, show L + (j + 1) + (q + j) = j + n by omega, shiftSite_add, shiftSite_n]
  have hcomp_span : Submodule.span ℂ
      (Set.range fun ρ : ArcWord d (shiftSite r (L + (j + 1))) (q + j) =>
        matReindex rfl (congrArg D hs2)
          (arcEval A (shiftSite r (L + (j + 1))) (q + j) ρ)) = ⊤ :=
    (matReindex_span_top rfl (congrArg D hs2) _).mpr (hA.arc_span hL hD (by omega) _)
  apply eq_of_trace_pairing_span_rect hcomp_span
  intro ρ
  let post : ArcWord d (shiftSite r (L + (j + 1))) q := arcWordTake ρ
  have hs_post : shiftSite (shiftSite r (L + (j + 1))) q = r := by
    rw [← shiftSite_add, hq, shiftSite_n]
  let pre : ArcWord d r j := arcWordRebase hs_post (arcWordDrop ρ)
  have key : ∀ M : Matrix (Fin (D (shiftSite r j))) (Fin (D (shiftSite r (L + (j + 1))))) ℂ,
      Matrix.trace (M * matReindex rfl (congrArg D hs2)
          (arcEval A (shiftSite r (L + (j + 1))) (q + j) ρ)) =
        Matrix.trace (arcEval A r j pre * M *
          matReindex rfl (congrArg D hs_post)
            (arcEval A (shiftSite r (L + (j + 1))) q post)) := by
    intro M
    have hsplit := arcEval_append A (shiftSite r (L + (j + 1))) (arcWordTake ρ) (arcWordDrop ρ)
    rw [arcWordAppend_take_drop] at hsplit
    have hpre_eval := arcEval_rebase A hs_post j (arcWordDrop ρ)
    have hρ : matReindex rfl (congrArg D hs2)
          (arcEval A (shiftSite r (L + (j + 1))) (q + j) ρ) =
        matReindex rfl (congrArg D hs_post) (arcEval A (shiftSite r (L + (j + 1))) q post) *
          arcEval A r j pre := by
      rw [hpre_eval, matReindex_mul, ← hsplit, matReindex_trans]
    rw [hρ, ← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.trace_mul_comm]
  rw [key, key]
  exact hstate pre u post

private def shiftWindow {d : Fin n → ℕ} {r : Fin n} {L : ℕ} (k : ℕ) (hk : k ≤ L)
    (a : ArcWord d r L) (b : ArcWord d (shiftSite r L) L) :
    ArcWord d (shiftSite r k) L := fun i =>
  if h : i.val + k < L then
    Fin.cast (congrArg d (by
      have hi : (⟨i.val + k, h⟩ : Fin L).val = i.val + k := rfl
      rw [hi, ← shiftSite_add, Nat.add_comm])) (a ⟨i.val + k, h⟩)
  else
    Fin.cast (congrArg d (by
      have hi : (⟨i.val + k - L, by have := i.isLt; omega⟩ : Fin L).val = i.val + k - L := rfl
      rw [hi, ← shiftSite_add, ← shiftSite_add]; congr 1; omega))
      (b ⟨i.val + k - L, by have := i.isLt; omega⟩)

omit [NeZero n] in
private theorem shiftWindow_zero {d : Fin n → ℕ} {r : Fin n} {L : ℕ} (hk : 0 ≤ L)
    (a : ArcWord d r L) (b : ArcWord d (shiftSite r L) L) : shiftWindow 0 hk a b = a := by
  funext i; apply Fin.ext; unfold shiftWindow
  rw [dite_eq_left (by omega : i.val + 0 < L), Fin.val_cast]; exact arcWord_val_congr a (by simp)

omit [NeZero n] in
private theorem shiftWindow_self {d : Fin n → ℕ} {r : Fin n} {L : ℕ} (hk : L ≤ L)
    (a : ArcWord d r L) (b : ArcWord d (shiftSite r L) L) : shiftWindow L hk a b = b := by
  funext i; apply Fin.ext; unfold shiftWindow
  rw [dite_eq_right (by omega : ¬ i.val + L < L), Fin.val_cast]; exact arcWord_val_congr b (by simp)

omit [NeZero n] in
private theorem shiftWindow_zero_apply {d : Fin n → ℕ} {r : Fin n} {L' k : ℕ}
    (hk : k ≤ L') (hk' : k ≤ L' + 1) (a : ArcWord d r (L' + 1))
    (b : ArcWord d (shiftSite r (L' + 1)) (L' + 1)) :
    shiftWindow k hk' a b 0 = a ⟨k, by omega⟩ := by
  apply Fin.ext; unfold shiftWindow
  rw [dite_eq_left (by simp; omega : (0 : Fin (L' + 1)).val + k < L' + 1), Fin.val_cast]
  exact arcWord_val_congr a (by simp)

omit [NeZero n] in
private theorem tail_snoc_shiftWindow {d : Fin n → ℕ} {r : Fin n} {L' k : ℕ}
    (hk : k ≤ L') (hk' : k ≤ L' + 1) (hk1 : k + 1 ≤ L' + 1) (a : ArcWord d r (L' + 1))
    (b : ArcWord d (shiftSite r (L' + 1)) (L' + 1)) :
    arcWordTail (arcWordSnoc (shiftWindow k hk' a b)
      (Fin.cast (congrArg d (by
        rw [← shiftSite_add, ← shiftSite_add, Nat.add_comm])) (b ⟨k, by omega⟩))) =
      shiftWindow (k + 1) hk1 a b := by
  funext i; apply Fin.ext; unfold arcWordTail; rw [Fin.val_cast]
  refine Fin.lastCases ?_ (fun p => ?_) i
  · simp only [Fin.succ_last, arcWordSnoc, Fin.lastCases_last, Fin.val_cast]; unfold shiftWindow
    rw [dite_eq_right (by rw [Fin.val_last]; omega : ¬ (Fin.last L').val + (k + 1) < L' + 1),
      Fin.val_cast]
    exact arcWord_val_congr b (by change k = (Fin.last L').val + (k + 1) - (L' + 1); simp; omega)
  · simp only [Fin.succ_castSucc, arcWordSnoc, Fin.lastCases_castSucc]; unfold shiftWindow
    have hp := p.isLt
    by_cases h2 : p.val + 1 + k < L' + 1
    · rw [dite_eq_left (by simp; omega : (p.succ : Fin (L' + 1)).val + k < L' + 1),
        dite_eq_left (by simp; omega : (p.castSucc : Fin (L' + 1)).val + (k + 1) < L' + 1),
        Fin.val_cast, Fin.val_cast]; exact arcWord_val_congr a (by simp; omega)
    · rw [dite_eq_right (by simp; omega : ¬ (p.succ : Fin (L' + 1)).val + k < L' + 1),
        dite_eq_right (by simp; omega : ¬ (p.castSucc : Fin (L' + 1)).val + (k + 1) < L' + 1),
        Fin.val_cast, Fin.val_cast]; exact arcWord_val_congr b (by simp; omega)

omit [NeZero n] in
private theorem chain_windows {d D : Fin n → ℕ} {A : VaryingChainTensor d D} {L : ℕ}
    (hL : 0 < L) (r : Fin n)
    (C : (k : ℕ) → ArcWord d (shiftSite r k) L →
      Matrix (Fin (D (shiftSite r k))) (Fin (D (shiftSite r (L + k)))) ℂ)
    (hstep : ∀ k, k < L → ∀ u : ArcWord d (shiftSite r k) (L + 1),
      C k (arcWordInit u) *
          A (shiftSite r (L + k)) (Fin.cast (congrArg d (by
            rw [Fin.val_last, ← shiftSite_add, Nat.add_comm])) (u (Fin.last L))) =
        A (shiftSite r k) (u 0) * C (k + 1) (arcWordTail u))
    (a : ArcWord d r L) (b : ArcWord d (shiftSite r L) L) :
    C 0 a * matReindex rfl (congrArg D (shiftSite_add r L L).symm)
        (arcEval A (shiftSite r L) L b) = arcEval A r L a * C L b := by
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  have S : ∀ k (hk : k ≤ L' + 1),
      C 0 a * matReindex rfl (congrArg D (shiftSite_add r (L' + 1) k).symm)
          (arcEval A (shiftSite r (L' + 1)) k (fun i => b (Fin.castLE hk i))) =
        arcEval A r k (fun i => a (Fin.castLE hk i)) * C k (shiftWindow k hk a b) := by
    intro k
    induction k with
    | zero =>
        intro hk
        rw [matReindex_refl, arcEval_zero, arcEval_zero, Matrix.mul_one, Matrix.one_mul,
          shiftWindow_zero hk]
    | succ k IH =>
        intro hk1
        have hk : k ≤ L' := by omega
        let b_k : Fin (d (shiftSite (shiftSite r k) (L' + 1))) :=
          Fin.cast (congrArg d (by rw [← shiftSite_add, ← shiftSite_add, Nat.add_comm]))
            (b ⟨k, by omega⟩)
        let u := arcWordSnoc (shiftWindow k (by omega) a b) b_k
        have hinit : arcWordInit u = shiftWindow k (by omega) a b := funext fun i => by
          simp [u, arcWordInit, arcWordSnoc]
        have hlast : u (Fin.last (L' + 1)) = b_k := by simp [u, arcWordSnoc]
        have hzero : u 0 = a ⟨k, by omega⟩ := by
          have : u 0 = shiftWindow k (by omega) a b 0 :=
            Fin.lastCases_castSucc
              (motive := fun j => Fin (d (shiftSite (shiftSite r k) j.val))) (0 : Fin (L' + 1))
          rw [this]; exact shiftWindow_zero_apply hk (by omega) a b
        have hstep_k := hstep k (by omega) u
        rw [hinit, hlast, hzero, tail_snoc_shiftWindow hk (by omega) hk1 a b] at hstep_k
        rw [show Fin.cast (congrArg d (by rw [← shiftSite_add, Nat.add_comm])) b_k =
          Fin.cast (congrArg d (shiftSite_add r (L' + 1) k).symm) (b ⟨k, by omega⟩) from
          Fin.ext (by simp [b_k])] at hstep_k
        rw [arcEval_succ' A (shiftSite r (L' + 1)) (fun i => b (Fin.castLE hk1 i)),
          arcEval_succ' A r (fun i => a (Fin.castLE hk1 i)),
          ← matReindex_mul_right, ← Matrix.mul_assoc]
        have hmid : C 0 a *
            arcEval A (shiftSite r (L' + 1)) k (fun i => b (Fin.castLE (by omega) i)) *
            matReindex rfl (congrArg D (shiftSite_add r (L' + 1) (k + 1)).symm)
              (A (shiftSite (shiftSite r (L' + 1)) k) (b ⟨k, by omega⟩)) =
            C 0 a * matReindex rfl (congrArg D (shiftSite_add r (L' + 1) k).symm)
                (arcEval A (shiftSite r (L' + 1)) k (fun i => b (Fin.castLE (by omega) i))) *
              A (shiftSite r (L' + 1 + k))
                (Fin.cast (congrArg d (shiftSite_add r (L' + 1) k).symm) (b ⟨k, by omega⟩)) := by
          rw [siteMat_congr_site A (shiftSite_add r (L' + 1) k) (b ⟨k, by omega⟩),
            matReindex_mul_right, ← matReindex_mul rfl
              (congrArg D (shiftSite_add r (L' + 1) k).symm)
              (congrArg D (shiftSite_add r (L' + 1) (k + 1)).symm), matReindex_mul_right]
        change C 0 a *
            arcEval A (shiftSite r (L' + 1)) k (fun i => b (Fin.castLE (by omega) i)) *
            matReindex rfl (congrArg D (shiftSite_add r (L' + 1) (k + 1)).symm)
              (A (shiftSite (shiftSite r (L' + 1)) k) (b ⟨k, by omega⟩)) =
          arcEval A r k (fun i => a (Fin.castLE (by omega) i)) *
            A (shiftSite r k) (a ⟨k, by omega⟩) * C (k + 1) (shiftWindow (k + 1) hk1 a b)
        rw [hmid, IH (by omega), Matrix.mul_assoc, hstep_k, ← Matrix.mul_assoc]
  have hfull := S (L' + 1) le_rfl
  rw [shiftWindow_self le_rfl] at hfull; exact hfull

/-- **Lemma 5 of arXiv:1804.04964 for varying-dimension site-dependent closed chains**
(Section `normal_alt`, lines 2045--2255 of `Papers/1804.04964/paper_normal.tex`).

On a closed chain of `n ≥ 2L + 1` sites with site-dependent physical dimensions `d : Fin n → ℕ`,
positive bond dimensions `D : Fin n → ℕ`, and every length-`L` window injective (`0 < L`), if
deformed window tensors `C 0, …, C L` around the bond `shiftSite r L` produce identical
closed-chain states for consecutive window positions, then there exists a unique square bond
operator `X : Matrix (Fin (D (shiftSite r L))) (Fin (D (shiftSite r L))) ℂ` such that
`C 0 a = arcEval A r L a * X` and
`C L b = X * matReindex rfl _ (arcEval A (shiftSite r L) L b)`. -/
theorem overlapWindow_exists_bondOperator {d D : Fin n → ℕ} {A : VaryingChainTensor d D}
    {L : ℕ} (hL : 0 < L) (hn : 2 * L + 1 ≤ n) (hD : ∀ k, 0 < D k)
    (hA : IsWindowInjective A L) (r : Fin n)
    (C : (k : ℕ) → ArcWord d (shiftSite r k) L →
      Matrix (Fin (D (shiftSite r k))) (Fin (D (shiftSite r (L + k)))) ℂ)
    (hstate : ∀ j, j < L → ∀ {q : ℕ} (hq : L + (j + 1) + q = n),
      ∀ (pre : ArcWord d r j) (u : ArcWord d (shiftSite r j) (L + 1))
        (post : ArcWord d (shiftSite r (L + (j + 1))) q),
      Matrix.trace (arcEval A r j pre *
          (C j (arcWordInit u) *
            A (shiftSite r (L + j)) (Fin.cast (congrArg d (by
              rw [Fin.val_last, ← shiftSite_add, Nat.add_comm])) (u (Fin.last L)))) *
          matReindex rfl (congrArg D (by rw [← shiftSite_add, hq, shiftSite_n]))
            (arcEval A (shiftSite r (L + (j + 1))) q post)) =
        Matrix.trace (arcEval A r j pre *
          (A (shiftSite r j) (u 0) * C (j + 1) (arcWordTail u)) *
          matReindex rfl (congrArg D (by rw [← shiftSite_add, hq, shiftSite_n]))
            (arcEval A (shiftSite r (L + (j + 1))) q post))) :
    ∃ X : Matrix (Fin (D (shiftSite r L))) (Fin (D (shiftSite r L))) ℂ,
      (∀ a, C 0 a = arcEval A r L a * X) ∧
        (∀ b, C L b = X * matReindex rfl (congrArg D (shiftSite_add r L L).symm)
          (arcEval A (shiftSite r L) L b)) := by
  have hstep : ∀ k, k < L → ∀ u : ArcWord d (shiftSite r k) (L + 1),
      C k (arcWordInit u) *
          A (shiftSite r (L + k)) (Fin.cast (congrArg d (by
            rw [Fin.val_last, ← shiftSite_add, Nat.add_comm])) (u (Fin.last L))) =
        A (shiftSite r k) (u 0) * C (k + 1) (arcWordTail u) := fun k hk u =>
    window_letter_step hL hn hD hA (r := r) (j := k) (q := n - (L + (k + 1))) (by omega)
      (fun pre u' post => hstate k hk (by omega) pre u' post) u
  have hW₂ : Submodule.span ℂ (Set.range fun b : ArcWord d (shiftSite r L) L =>
      matReindex rfl (congrArg D (shiftSite_add r L L).symm)
        (arcEval A (shiftSite r L) L b)) = ⊤ :=
    (matReindex_span_top rfl (congrArg D (shiftSite_add r L L).symm) _).mpr (hA (shiftSite r L))
  exact exists_bondOperator_of_intertwine_span_rect
    (hD r) (hD (shiftSite r (L + L))) (hA r) hW₂ (C 0) (C L) (chain_windows hL r C hstep)

end ClosedChain

end VaryingChainTensor
