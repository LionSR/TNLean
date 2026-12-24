/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Cohomology.CocycleCohomology
public import TNLean.MPS.Examples.ControlledZ.ControlledZSymmetricCircuit

/-!
# Split-index MPS symmetry charge rigidity

This module defines split-index matrix product states (SIMPS) on the ring `Fin N` carrying a
projective virtual representation of the combined `ℤ₂ × ℤ₂` symmetry (`∏ Z` and `∏ CZ`), together
with the pinned-zero and uniform-boundary spanning hypotheses needed to read off virtual operators
from physical traces.

The main theorem `ControlledZGauging.commPhase_eq_of_truncZ_endpoint_action` shows that whenever
two disjointly supported operators `O_L, O_R` realize the truncated string `truncZOp N I` on a
pinned-zero-spanning SIMPS and `O_L` carries a definite `∏ CZ` conjugation charge
`U₂ * O_L = β • (O_L * U₂)`, the scalar `β` is rigidly fixed to the commutator phase
`ScalarCocycle.commPhase ω zmod2SqGenZ zmod2SqGenCZ` of the split-index projective representation.

Source context: Stephen (`arXiv:2404.15883`, Sections 3.4 and 3.4.4) and Franco-Rubio
(`arXiv:2502.20257`, lines 3970–4001).

## Main definitions

* `ControlledZGauging.simpsState`: the periodic state amplitude
  `σ ↦ tr (S^{σ_0, σ_1} ⋯ S^{σ_{N-1}, σ_0})` of a split-index tensor `S`.
* `ControlledZGauging.IsSplitIndexSymmetric`: virtual projective implementation of the combined
  `ℤ₂ × ℤ₂` symmetry (`splitLegPhase`) on a split-index tensor `S`.
* `ControlledZGauging.simpsWordProd`, `ControlledZGauging.simpsWordCZSign`,
  `ControlledZGauging.simpsWordZSign`: matrix product and symmetry signs along an open word with
  fixed boundary bits.
* `ControlledZGauging.IsPinnedZeroSpanning`, `ControlledZGauging.IsUniformBoundarySpanning`:
  finite-length spanning conditions for open split-index words.

## Main results

* `ControlledZGauging.simpsWordProd_conj_X`, `ControlledZGauging.simpsWordProd_conj_Z`:
  conjugation of open split-index word products by the virtual symmetry matrices.
* `ControlledZGauging.commPhase_eq_of_truncZ_endpoint_action`: charge rigidity fixing the `∏ CZ`
  charge of any left endpoint operator realizing a truncated `∏ Z` string on a SIMPS.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators ScalarCohomology
open Matrix ManyBody MPOTensor ScalarCohomology Fin.CommRing

namespace ControlledZGauging

/-! ### Split-index states, symmetries, and open word products -/

/-- The periodic state amplitude `σ ↦ tr (S^{σ_0, σ_1} ⋯ S^{σ_{N-1}, σ_0})` of a split-index
tensor `S` on the ring `Fin N`.
Source: `arXiv:2502.20257`, lines 3970–4001; `arXiv:2404.15883`, Section 3.4. -/
def simpsState {D : ℕ} (S : Fin 2 → Fin 2 → Matrix (Fin D) (Fin D) ℂ) (N : ℕ) [NeZero N] :
    (Fin N → Fin 2) → ℂ :=
  fun σ ↦ (List.ofFn fun k : Fin N ↦ S (σ k) (σ (k + 1))).prod.trace

/-- A split-index tensor `S` is symmetric under the combined `ℤ₂ × ℤ₂` symmetry (`∏ Z` and `∏ CZ`)
with projective representation `ρ` when `ρ(g) S^{ab} = χ_g(a, b) S^{ab} ρ(g)` for all `g, a, b`.
Source: `arXiv:2404.15883`, Section 3.4; `arXiv:2502.20257`, line 3970. -/
def IsSplitIndexSymmetric {D : ℕ} (S : Fin 2 → Fin 2 → Matrix (Fin D) (Fin D) ℂ)
    {ω : ScalarCocycle (Multiplicative (ZMod 2 × ZMod 2))}
    (ρ : ProjectiveRepresentation (D := D) ω) : Prop :=
  ∀ (g : Multiplicative (ZMod 2 × ZMod 2)) (a b : Fin 2),
    (ρ.X g : Matrix (Fin D) (Fin D) ℂ) * S a b =
      splitLegPhase g a b • (S a b * (ρ.X g : Matrix (Fin D) (Fin D) ℂ))

/-- Matrix product `S^{a, u_0} S^{u_0, u_1} ⋯ S^{u_{m-1}, b}` along an open word `u` of length `m`
with left boundary bit `a` and right boundary bit `b`. -/
def simpsWordProd {D : ℕ} (S : Fin 2 → Fin 2 → Matrix (Fin D) (Fin D) ℂ) {m : ℕ}
    (a : Fin 2) (u : Fin m → Fin 2) (b : Fin 2) : Matrix (Fin D) (Fin D) ℂ :=
  (List.ofFn fun k : Fin (m + 1) ↦
    S (if h : k.val = 0 then a else u ⟨k.val - 1, by omega⟩)
      (if h : k.val < m then u ⟨k.val, h⟩ else b)).prod

/-- Controlled-`Z` sign `∏_{k=0}^m (-1)^{w_k w_{k+1}}` along the open word `(a, u, b)`. -/
def simpsWordCZSign {m : ℕ} (a : Fin 2) (u : Fin m → Fin 2) (b : Fin 2) : ℂ :=
  ∏ k : Fin (m + 1),
    czSign (if h : k.val = 0 then a else u ⟨k.val - 1, by omega⟩)
      (if h : k.val < m then u ⟨k.val, h⟩ else b)

/-- On-site `Z` sign `∏_{k=0}^m (-1)^{w_k}` along `(a, u)`. -/
def simpsWordZSign {m : ℕ} (a : Fin 2) (u : Fin m → Fin 2) : ℂ :=
  ∏ k : Fin (m + 1), zSign (if h : k.val = 0 then a else u ⟨k.val - 1, by omega⟩)

/-- A split-index tensor `S` is **pinned-zero spanning** at length `ℓ` when `S^{00}` is invertible
and the open-word products `{simpsWordProd S 0 u 0 | u : Fin ℓ → Fin 2}` span `Mat_D(ℂ)`. -/
def IsPinnedZeroSpanning {D : ℕ} (S : Fin 2 → Fin 2 → Matrix (Fin D) (Fin D) ℂ) (ℓ : ℕ) : Prop :=
  IsUnit (S 0 0) ∧
    Submodule.span ℂ (Set.range fun u : Fin ℓ → Fin 2 ↦ simpsWordProd S 0 u 0) = ⊤

/-- A split-index tensor `S` is **uniformly boundary-spanning** at length `ℓ` when `S^{00}` is
invertible and `{simpsWordProd S a u b | u : Fin ℓ → Fin 2}` spans `Mat_D(ℂ)` for every pair of
boundary bits `(a, b)`. Source: `arXiv:2404.15883`, Section 3.4 (injective SIMPS condition). -/
def IsUniformBoundarySpanning {D : ℕ} (S : Fin 2 → Fin 2 → Matrix (Fin D) (Fin D) ℂ)
    (ℓ : ℕ) : Prop :=
  IsUnit (S 0 0) ∧
    ∀ a b : Fin 2,
      Submodule.span ℂ (Set.range fun u : Fin ℓ → Fin 2 ↦ simpsWordProd S a u b) = ⊤

theorem IsUniformBoundarySpanning.isPinnedZeroSpanning {D : ℕ}
    {S : Fin 2 → Fin 2 → Matrix (Fin D) (Fin D) ℂ} {ℓ : ℕ}
    (h : IsUniformBoundarySpanning S ℓ) : IsPinnedZeroSpanning S ℓ :=
  ⟨h.1, h.2 0 0⟩

lemma simpsWordCZSign_zero (m : ℕ) :
    simpsWordCZSign (m := m) 0 (fun _ ↦ 0) 0 = 1 := by
  refine Finset.prod_eq_one fun k _ ↦ ?_
  split_ifs <;> simp [czSign]

lemma simpsWordCZSign_mul_self {m : ℕ} (a : Fin 2) (u : Fin m → Fin 2) (b : Fin 2) :
    simpsWordCZSign a u b * simpsWordCZSign a u b = 1 := by
  rw [simpsWordCZSign, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun _ _ ↦ czSign_mul_self _ _

lemma simpsWordZSign_zero (m : ℕ) :
    simpsWordZSign (m := m) 0 (fun _ ↦ 0) = 1 := by
  refine Finset.prod_eq_one fun k _ ↦ ?_
  split_ifs <;> simp [zSign]

lemma simpsWordProd_zero {D : ℕ} (S : Fin 2 → Fin 2 → Matrix (Fin D) (Fin D) ℂ) (m : ℕ) :
    simpsWordProd S (m := m) 0 (fun _ ↦ 0) 0 = (S 0 0) ^ (m + 1) := by
  have hfn : (fun k : Fin (m + 1) ↦
      S (if h : k.val = 0 then 0 else (fun _ : Fin m ↦ (0 : Fin 2)) ⟨k.val - 1, by omega⟩)
        (if h : k.val < m then (fun _ : Fin m ↦ (0 : Fin 2)) ⟨k.val, h⟩ else 0)) =
      fun _ ↦ S 0 0 := by
    funext k; split_ifs <;> rfl
  rw [simpsWordProd, hfn, List.ofFn_const, List.prod_replicate]

theorem list_prod_conj_of_step {D : ℕ} (V : Matrix (Fin D) (Fin D) ℂ)
    {n : ℕ} (M : Fin n → Matrix (Fin D) (Fin D) ℂ) (c : Fin n → ℂ)
    (hstep : ∀ k, V * M k = c k • (M k * V)) :
    V * (List.ofFn M).prod = (∏ k, c k) • ((List.ofFn M).prod * V) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, ← Matrix.mul_assoc, hstep 0,
      Matrix.smul_mul, Matrix.mul_assoc, ih (fun k ↦ M k.succ) (fun k ↦ c k.succ)
        (fun k ↦ hstep k.succ),
      Matrix.mul_smul, smul_smul, Matrix.mul_assoc]

/-- Conjugating an open split-index word product by the virtual `∏ CZ` matrix extracts the open
controlled-`Z` sign `simpsWordCZSign`. -/
theorem simpsWordProd_conj_X {D : ℕ} {S : Fin 2 → Fin 2 → Matrix (Fin D) (Fin D) ℂ}
    {ω : ScalarCocycle (Multiplicative (ZMod 2 × ZMod 2))}
    {ρ : ProjectiveRepresentation (D := D) ω} (hS : IsSplitIndexSymmetric S ρ)
    {m : ℕ} (a : Fin 2) (u : Fin m → Fin 2) (b : Fin 2) :
    (ρ.X zmod2SqGenCZ : Matrix (Fin D) (Fin D) ℂ) * simpsWordProd S a u b =
      simpsWordCZSign a u b •
        (simpsWordProd S a u b * (ρ.X zmod2SqGenCZ : Matrix (Fin D) (Fin D) ℂ)) := by
  refine list_prod_conj_of_step _ _ _ fun k ↦ ?_
  simpa only [splitLegPhase, zmod2SqGenCZ, toAdd_ofAdd, ↓reduceIte, one_ne_zero, one_mul] using
    hS zmod2SqGenCZ _ _

/-- Conjugating an open split-index word product by the virtual `∏ Z` matrix extracts the open
on-site `Z` sign `simpsWordZSign`. -/
theorem simpsWordProd_conj_Z {D : ℕ} {S : Fin 2 → Fin 2 → Matrix (Fin D) (Fin D) ℂ}
    {ω : ScalarCocycle (Multiplicative (ZMod 2 × ZMod 2))}
    {ρ : ProjectiveRepresentation (D := D) ω} (hS : IsSplitIndexSymmetric S ρ)
    {m : ℕ} (a : Fin 2) (u : Fin m → Fin 2) (b : Fin 2) :
    (ρ.X zmod2SqGenZ : Matrix (Fin D) (Fin D) ℂ) * simpsWordProd S a u b =
      simpsWordZSign a u •
        (simpsWordProd S a u b * (ρ.X zmod2SqGenZ : Matrix (Fin D) (Fin D) ℂ)) := by
  refine list_prod_conj_of_step _ _ _ fun k ↦ ?_
  simpa only [splitLegPhase, zmod2SqGenZ, toAdd_ofAdd, ↓reduceIte, one_ne_zero, mul_one] using
    hS zmod2SqGenZ _ _

/-- In any projective representation of `ℤ₂ × ℤ₂` with factor system `ω`, conjugating the virtual
`∏ Z` matrix by the virtual `∏ CZ` matrix multiplies it by `commPhase ω (0, 1) (1, 0)`. -/
theorem projRep_conj_Z_by_X {D : ℕ}
    {ω : ScalarCocycle (Multiplicative (ZMod 2 × ZMod 2))}
    (ρ : ProjectiveRepresentation (D := D) ω) :
    (ρ.X zmod2SqGenCZ : Matrix (Fin D) (Fin D) ℂ) * (ρ.X zmod2SqGenZ : Matrix (Fin D) (Fin D) ℂ) *
        (((ρ.X zmod2SqGenCZ)⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) =
      (ScalarCocycle.commPhase ω zmod2SqGenCZ zmod2SqGenZ : ℂ) •
        (ρ.X zmod2SqGenZ : Matrix (Fin D) (Fin D) ℂ) := by
  have h1 := ρ.map_mul zmod2SqGenCZ zmod2SqGenZ
  have h2 := ρ.map_mul zmod2SqGenZ zmod2SqGenCZ
  rw [zmod2Sq_mul_comm zmod2SqGenZ zmod2SqGenCZ] at h2
  have hXZ : (ρ.X zmod2SqGenCZ : Matrix (Fin D) (Fin D) ℂ) *
        (ρ.X zmod2SqGenZ : Matrix (Fin D) (Fin D) ℂ) =
      (ScalarCocycle.commPhase ω zmod2SqGenCZ zmod2SqGenZ : ℂ) •
        ((ρ.X zmod2SqGenZ : Matrix (Fin D) (Fin D) ℂ) *
          (ρ.X zmod2SqGenCZ : Matrix (Fin D) (Fin D) ℂ)) := by
    rw [h1, h2, smul_smul, ScalarCocycle.commPhase, Units.val_mul, Units.val_inv_eq_inv_val,
      mul_assoc, inv_mul_cancel₀ (ω (zmod2SqGenZ, zmod2SqGenCZ)).ne_zero, mul_one]
  rw [hXZ, Matrix.smul_mul, Matrix.mul_assoc, Units.mul_inv (ρ.X zmod2SqGenCZ), Matrix.mul_one]

/-! ### List-product splitting and trace-bilinear extraction -/

/-- Splitting `List.ofFn f` at position `k ≤ N` into a prefix of length `k` and suffix of length
`N - k`. -/
theorem list_ofFn_split {α : Type*} {N : ℕ} (f : Fin N → α) {k : ℕ} (hk : k ≤ N) :
    List.ofFn f =
      List.ofFn (fun i : Fin k ↦ f ⟨i.val, by omega⟩) ++
        List.ofFn (fun i : Fin (N - k) ↦ f ⟨k + i.val, by omega⟩) := by
  refine List.ext_getElem (by simp; omega) fun n h1 h2 ↦ ?_
  rw [List.getElem_ofFn, List.getElem_append]
  split_ifs with hlt
  · simp [List.getElem_ofFn]
  · simp only [List.length_ofFn] at hlt
    rw [List.getElem_ofFn]
    congr 1; ext; simp only [List.length_ofFn]; omega

private theorem list_ofFn_split4 {α : Type*} {N a b c : ℕ} (f : Fin N → α)
    (hab : a ≤ b) (hbc : b ≤ c) (hcN : c ≤ N) :
    List.ofFn f =
      List.ofFn (fun i : Fin a ↦ f ⟨i.val, by omega⟩) ++
        List.ofFn (fun i : Fin (b - a) ↦ f ⟨a + i.val, by omega⟩) ++
        List.ofFn (fun i : Fin (c - b) ↦ f ⟨b + i.val, by omega⟩) ++
        List.ofFn (fun i : Fin (N - c) ↦ f ⟨c + i.val, by omega⟩) := by
  rw [list_ofFn_split f hcN, list_ofFn_split (fun i : Fin c ↦ f ⟨i.val, by omega⟩) hbc,
    list_ofFn_split (fun i : Fin b ↦ f ⟨i.val, by omega⟩) hab]

/-- Adding `1` to `⟨k, _⟩ : Fin N` when `k + 1 < N` does not wrap around. -/
lemma fin_add_one_val_of_lt {N k : ℕ} [NeZero N] (hk : k + 1 < N) :
    ((⟨k, by omega⟩ : Fin N) + 1) = ⟨k + 1, hk⟩ := by
  ext
  rw [Fin.val_add, Fin.val_one']
  have h1 : 1 < N := by omega
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt hk]

/-- Adding `1` to the last site `⟨N - 1, _⟩ : Fin N` wraps around to `⟨0, _⟩`. -/
lemma fin_last_add_one {N : ℕ} [NeZero N] :
    ((⟨N - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne N)) Nat.one_pos⟩ : Fin N) + 1) =
      ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩ := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  ext
  by_cases h1 : N = 1
  · subst h1; simp
  · have h1m : 1 % N = 1 := Nat.mod_eq_of_lt (by omega)
    rw [Fin.val_add, Fin.val_one', h1m]
    change (N - 1 + 1) % N = 0
    rw [show N - 1 + 1 = N by omega, Nat.mod_self]

private theorem trace_quad_eq_of_span {D : ℕ}
    {ι₁ ι₂ : Type*} (M₁ : ι₁ → Matrix (Fin D) (Fin D) ℂ) (M₂ : ι₂ → Matrix (Fin D) (Fin D) ℂ)
    (h1 : Submodule.span ℂ (Set.range M₁) = ⊤) (h2 : Submodule.span ℂ (Set.range M₂) = ⊤)
    {A₁ B₁ A₂ B₂ : Matrix (Fin D) (Fin D) ℂ}
    (heq : ∀ x y, (A₁ * M₁ x * B₁ * M₂ y).trace = (A₂ * M₁ x * B₂ * M₂ y).trace) :
    ∀ i j k l, A₁ i j * B₁ k l = A₂ i j * B₂ k l := by
  have hlin (X Y : Matrix (Fin D) (Fin D) ℂ) :
      (A₁ * X * B₁ * Y).trace = (A₂ * X * B₂ * Y).trace := by
    have hX : ∀ y, (A₁ * X * B₁ * M₂ y).trace = (A₂ * X * B₂ * M₂ y).trace := by
      intro y
      have hmem : X ∈ Submodule.span ℂ (Set.range M₁) := h1 ▸ Submodule.mem_top
      induction hmem using Submodule.span_induction with
      | mem z hz => obtain ⟨x, rfl⟩ := hz; exact heq x y
      | zero => simp
      | add u v _ _ ihu ihv =>
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, ihu, ihv]
      | smul c u _ ihu =>
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, ihu]
    have hmem : Y ∈ Submodule.span ℂ (Set.range M₂) := h2 ▸ Submodule.mem_top
    induction hmem using Submodule.span_induction with
    | mem z hz => obtain ⟨y, rfl⟩ := hz; exact hX y
    | zero => simp
    | add u v _ _ ihu ihv =>
      simp only [Matrix.mul_add, Matrix.trace_add, ihu, ihv]
    | smul c u _ ihu =>
      simp only [Matrix.mul_smul, Matrix.trace_smul, ihu]
  intro i j k l
  have htr := hlin (Matrix.single j k 1) (Matrix.single l i 1)
  have hcalc (A B : Matrix (Fin D) (Fin D) ℂ) :
      (A * Matrix.single j k (1 : ℂ) * B * Matrix.single l i (1 : ℂ)).trace = A i j * B k l := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single]
    rw [Finset.sum_eq_single i]
    · simp only [Matrix.of_apply]
      rw [Finset.sum_eq_single l]
      · simp only [Finset.sum_mul]
        rw [Finset.sum_eq_single k]
        · rw [Finset.sum_eq_single j]
          · simp
          · intro b _ hb; simp [hb.symm]
          · intro h; exact absurd (Finset.mem_univ j) h
        · intro c _ hc
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          simp [hc.symm]
        · intro h; exact absurd (Finset.mem_univ k) h
      · intro d _ hd; simp [hd.symm]
      · intro h; exact absurd (Finset.mem_univ l) h
    · intro a _ ha
      refine Finset.sum_eq_zero fun d _ ↦ ?_
      simp [ha.symm]
    · intro h; exact absurd (Finset.mem_univ i) h
  rwa [hcalc, hcalc] at htr

/-! ### Charge rigidity for truncated `∏ Z` endpoint operators -/

private theorem span_mul_unit_right {D : ℕ} {ι : Type*}
    (M : ι → Matrix (Fin D) (Fin D) ℂ) (hspan : Submodule.span ℂ (Set.range M) = ⊤)
    {T : Matrix (Fin D) (Fin D) ℂ} (hT : IsUnit T) :
    Submodule.span ℂ (Set.range fun x ↦ M x * T) = ⊤ := by
  obtain ⟨u, rfl⟩ := hT
  refine eq_top_iff.mpr fun X _ ↦ ?_
  have hmem : X * ((u⁻¹ : Units (Matrix (Fin D) (Fin D) ℂ)) : Matrix (Fin D) (Fin D) ℂ) ∈
      Submodule.span ℂ (Set.range M) :=
    hspan ▸ Submodule.mem_top
  have hmul : ∀ Y ∈ Submodule.span ℂ (Set.range M),
      Y * (u : Matrix (Fin D) (Fin D) ℂ) ∈ Submodule.span ℂ (Set.range fun x ↦ M x * u) := by
    intro Y hY
    induction hY using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x, rfl⟩ := hz
      exact Submodule.subset_span ⟨x, rfl⟩
    | zero => rw [Matrix.zero_mul]; exact Submodule.zero_mem _
    | add a b _ _ iha ihb => rw [Matrix.add_mul]; exact Submodule.add_mem _ iha ihb
    | smul c a _ iha => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ c iha
  have hres := hmul _ hmem
  rwa [Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one] at hres

private abbrev blockCfg (N W ℓ : ℕ) (uL uR : Fin (2 * W + 1) → Fin 2) (vT vB : Fin ℓ → Fin 2) :
    Fin N → Fin 2 :=
  fun k ↦
    if h1 : 1 ≤ k.val ∧ k.val ≤ 2 * W + 1 then uL ⟨k.val - 1, by omega⟩
    else if h2 : 2 * W + 3 ≤ k.val ∧ k.val ≤ 2 * W + 2 + ℓ then
      vT ⟨k.val - (2 * W + 3), by omega⟩
    else if h3 : 2 * W + 4 + ℓ ≤ k.val ∧ k.val ≤ 4 * W + 4 + ℓ then
      uR ⟨k.val - (2 * W + 4 + ℓ), by omega⟩
    else if h4 : 4 * W + 6 + ℓ ≤ k.val ∧ k.val ≤ 4 * W + 5 + 2 * ℓ then
      vB ⟨k.val - (4 * W + 6 + ℓ), by omega⟩
    else 0

private theorem mem_ringArc {N L R : ℕ} {k : Fin N} (h : L ≤ k.val ∧ k.val ≤ R) :
    k ∈ ringArc N L R :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩

section BlockCfg

variable {N W ℓ : ℕ} {uL uR uL' uR' : Fin (2 * W + 1) → Fin 2} {vT vB vT' vB' : Fin ℓ → Fin 2}

private theorem blockCfg_uL (k : Fin N) (j : Fin (2 * W + 1)) (h : k.val = 1 + j.val) :
    blockCfg N W ℓ uL uR vT vB k = uL j := by
  have := j.isLt
  dsimp only [blockCfg]
  rw [dite_eq_left (by omega)]
  exact congrArg uL (Fin.ext (by dsimp only; omega))

private theorem blockCfg_vT (k : Fin N) (j : Fin ℓ) (h : k.val = 2 * W + 3 + j.val) :
    blockCfg N W ℓ uL uR vT vB k = vT j := by
  have := j.isLt
  dsimp only [blockCfg]
  rw [dite_eq_right (by omega), dite_eq_left (by omega)]
  exact congrArg vT (Fin.ext (by dsimp only; omega))

private theorem blockCfg_uR (k : Fin N) (j : Fin (2 * W + 1))
    (h : k.val = 2 * W + 4 + ℓ + j.val) : blockCfg N W ℓ uL uR vT vB k = uR j := by
  have := j.isLt
  dsimp only [blockCfg]
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
  exact congrArg uR (Fin.ext (by dsimp only; omega))

private theorem blockCfg_vB (k : Fin N) (j : Fin ℓ) (h : k.val = 4 * W + 6 + ℓ + j.val) :
    blockCfg N W ℓ uL uR vT vB k = vB j := by
  have := j.isLt
  dsimp only [blockCfg]
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_left (by omega)]
  exact congrArg vB (Fin.ext (by dsimp only; omega))

/-- The value of `blockCfg` at a site depends only on the block containing that site. -/
private theorem blockCfg_congr {k : Fin N}
    (hL : 1 ≤ k.val ∧ k.val ≤ 2 * W + 1 → uL = uL')
    (hT : 2 * W + 3 ≤ k.val ∧ k.val ≤ 2 * W + 2 + ℓ → vT = vT')
    (hR : 2 * W + 4 + ℓ ≤ k.val ∧ k.val ≤ 4 * W + 4 + ℓ → uR = uR')
    (hB : 4 * W + 6 + ℓ ≤ k.val ∧ k.val ≤ 4 * W + 5 + 2 * ℓ → vB = vB') :
    blockCfg N W ℓ uL uR vT vB k = blockCfg N W ℓ uL' uR' vT' vB' k := by
  dsimp only [blockCfg]
  exact dite_congr rfl (fun h ↦ by rw [hL h]) fun _ ↦
    dite_congr rfl (fun h ↦ by rw [hT h]) fun _ ↦
      dite_congr rfl (fun h ↦ by rw [hR h]) fun _ ↦
        dite_congr rfl (fun h ↦ by rw [hB h]) fun _ ↦ rfl

private theorem blockCfg_zero (k : Fin N) :
    blockCfg N W ℓ (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) k = 0 := by
  simp only [blockCfg, dite_eq_ite, ite_self]

/-- `blockCfg` vanishes on the sites separating the four blocks and after the last one. -/
private theorem blockCfg_eq_zero {k : Fin N}
    (h : k.val = 0 ∨ k.val = 2 * W + 2 ∨ k.val = 2 * W + 3 + ℓ ∨ k.val = 4 * W + 5 + ℓ ∨
      4 * W + 6 + 2 * ℓ ≤ k.val) : blockCfg N W ℓ uL uR vT vB k = 0 :=
  (blockCfg_congr (fun _ ↦ by omega) (fun _ ↦ by omega) (fun _ ↦ by omega)
    fun _ ↦ by omega).trans (blockCfg_zero k)

private theorem blockCfg_add_one_eq_zero [NeZero N] {k : Fin N}
    (h : k.val = 2 * W + 1 ∨ k.val = 2 * W + 2 + ℓ ∨ k.val = 4 * W + 4 + ℓ ∨
      4 * W + 5 + 2 * ℓ ≤ k.val) : blockCfg N W ℓ uL uR vT vB (k + 1) = 0 := by
  by_cases hlt : k.val + 1 < N
  · rw [fin_add_one_val_of_lt (k := k.val) hlt]
    exact blockCfg_eq_zero (by dsimp only; omega)
  · have hk : k = ⟨N - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ := Fin.ext (by dsimp only; omega)
    rw [hk, fin_last_add_one]
    exact blockCfg_eq_zero (Or.inl rfl)

end BlockCfg

/-- The product of `S` along a stretch of consecutive sites, starting at site `a`, is the open-word
product of the labels in between with the labels at the two ends as boundary bits. -/
theorem ofFn_prod_eq_simpsWordProd {D N m M a : ℕ} [NeZero N]
    (S : Fin 2 → Fin 2 → Matrix (Fin D) (Fin D) ℂ) (g : Fin N → Fin 2) (u : Fin m → Fin 2)
    {b₀ b₁ : Fin 2}
    (e : Fin M → Fin N) (he : ∀ i, (e i).val = a + i.val) (hM : M = m + 1)
    (h0 : ∀ k : Fin N, k.val = a → g k = b₀)
    (h1 : ∀ (k : Fin N) (j : Fin m), k.val = a + 1 + j.val → g k = u j)
    (h2 : ∀ k : Fin N, k.val = a + m → g (k + 1) = b₁) :
    (List.ofFn fun i ↦ S (g (e i)) (g (e i + 1))).prod = simpsWordProd S b₀ u b₁ := by
  subst hM
  rw [simpsWordProd]
  refine congrArg (fun F ↦ (List.ofFn F).prod) (funext fun i ↦ ?_)
  have hi := he i
  have hlt := i.isLt
  refine congrArg₂ S ?_ ?_
  · split_ifs with h
    · exact h0 _ (by omega)
    · exact h1 _ _ (by dsimp only; omega)
  · split_ifs with h
    · have hN := (e ⟨i.val + 1, by omega⟩).isLt
      rw [he] at hN
      have hs : e i + 1 = ⟨(e i).val + 1, by dsimp only at hN; omega⟩ :=
        fin_add_one_val_of_lt (k := (e i).val) (by dsimp only at hN; omega)
      rw [hs]
      exact h1 _ _ (by dsimp only; omega)
    · exact h2 _ (by omega)

private theorem simpsState_blockCfg {D N W ℓ : ℕ} [NeZero N] (hN : 4 * W + 2 * ℓ + 6 ≤ N)
    (S : Fin 2 → Fin 2 → Matrix (Fin D) (Fin D) ℂ)
    (uL uR : Fin (2 * W + 1) → Fin 2) (vT vB : Fin ℓ → Fin 2) :
    simpsState S N (blockCfg N W ℓ uL uR vT vB) =
      (simpsWordProd S 0 uL 0 * simpsWordProd S 0 vT 0 * simpsWordProd S 0 uR 0 *
        (simpsWordProd S 0 vB 0 * (S 0 0) ^ (N - (4 * W + 2 * ℓ + 6)))).trace := by
  let σ := blockCfg N W ℓ uL uR vT vB
  let f : Fin N → Matrix (Fin D) (Fin D) ℂ := fun k ↦ S (σ k) (σ (k + 1))
  rw [simpsState, list_ofFn_split4 f (a := 2 * W + 2) (b := 2 * W + 3 + ℓ)
    (c := 4 * W + 5 + ℓ) (by omega) (by omega) (by omega)]
  simp only [List.prod_append]
  have hL : (List.ofFn fun i : Fin (2 * W + 2) ↦ f ⟨i.val, by omega⟩).prod =
      simpsWordProd S 0 uL 0 :=
    ofFn_prod_eq_simpsWordProd (a := 0) S σ uL _ (fun i ↦ (Nat.zero_add _).symm) rfl
      (fun _ h ↦ blockCfg_eq_zero (Or.inl h)) (fun k j h ↦ blockCfg_uL k j (by omega))
      fun _ h ↦ blockCfg_add_one_eq_zero (by omega)
  have hT : (List.ofFn fun i : Fin (2 * W + 3 + ℓ - (2 * W + 2)) ↦
        f ⟨2 * W + 2 + i.val, by omega⟩).prod = simpsWordProd S 0 vT 0 :=
    ofFn_prod_eq_simpsWordProd (a := 2 * W + 2) S σ vT _ (fun _ ↦ rfl) (by omega)
      (fun _ h ↦ blockCfg_eq_zero (by omega)) (fun k j h ↦ blockCfg_vT k j (by omega))
      fun _ h ↦ blockCfg_add_one_eq_zero (by omega)
  have hR : (List.ofFn fun i : Fin (4 * W + 5 + ℓ - (2 * W + 3 + ℓ)) ↦
        f ⟨2 * W + 3 + ℓ + i.val, by omega⟩).prod = simpsWordProd S 0 uR 0 :=
    ofFn_prod_eq_simpsWordProd (a := 2 * W + 3 + ℓ) S σ uR _ (fun _ ↦ rfl) (by omega)
      (fun _ h ↦ blockCfg_eq_zero (by omega)) (fun k j h ↦ blockCfg_uR k j (by omega))
      fun _ h ↦ blockCfg_add_one_eq_zero (by omega)
  have hB : (List.ofFn fun i : Fin (N - (4 * W + 5 + ℓ)) ↦
        f ⟨4 * W + 5 + ℓ + i.val, by omega⟩).prod =
      simpsWordProd S 0 vB 0 * (S 0 0) ^ (N - (4 * W + 2 * ℓ + 6)) := by
    rw [list_ofFn_split (k := ℓ + 1) _ (by omega), List.prod_append]
    congr 1
    · exact ofFn_prod_eq_simpsWordProd (a := 4 * W + 5 + ℓ) S σ vB _ (fun _ ↦ rfl) rfl
        (fun _ h ↦ blockCfg_eq_zero (by omega)) (fun k j h ↦ blockCfg_vB k j (by omega))
        fun _ h ↦ blockCfg_add_one_eq_zero (by omega)
    · have hconst : (List.ofFn fun i : Fin (N - (4 * W + 5 + ℓ) - (ℓ + 1)) ↦
          f ⟨4 * W + 5 + ℓ + (ℓ + 1 + i.val), by omega⟩) =
          List.replicate (N - (4 * W + 5 + ℓ) - (ℓ + 1)) (S 0 0) := by
        rw [← List.ofFn_const]
        refine congrArg List.ofFn (funext fun i ↦ congrArg₂ S ?_ ?_)
        · exact blockCfg_eq_zero (by dsimp only; omega)
        · exact blockCfg_add_one_eq_zero (by dsimp only; omega)
      rw [hconst, List.prod_replicate]
      congr 1
      omega
  rw [hL, hT, hR, hB]

/-- Matrix entries of a product of two operators supported on the two endpoint arcs, between block
configurations with the same middle blocks, factor into the entries of the two operators read on the
all-zero background. -/
private theorem mul_apply_blockCfg {N W ℓ : ℕ}
    {O_L O_R : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ}
    (hOL : O_L ∈ supportedOperators (fun _ : Fin N ↦ Fin 2) (ringArc N 1 (2 * W + 1)))
    (hOR : O_R ∈ supportedOperators (fun _ : Fin N ↦ Fin 2)
      (ringArc N (2 * W + 4 + ℓ) (4 * W + 4 + ℓ)))
    (uL uR : Fin (2 * W + 1) → Fin 2) (vT vB : Fin ℓ → Fin 2) :
    (O_L * O_R) (blockCfg N W ℓ (fun _ ↦ 0) (fun _ ↦ 0) vT vB) (blockCfg N W ℓ uL uR vT vB) =
      O_L (blockCfg N W ℓ (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0))
          (blockCfg N W ℓ uL (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)) *
        O_R (blockCfg N W ℓ (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0))
          (blockCfg N W ℓ (fun _ ↦ 0) uR (fun _ ↦ 0) (fun _ ↦ 0)) := by
  let C_L := ringArc N 1 (2 * W + 1)
  let C_R := ringArc N (2 * W + 4 + ℓ) (4 * W + 4 + ℓ)
  have hdisj : Disjoint C_L C_R := by
    refine Finset.disjoint_left.mpr fun k hkL hkR ↦ ?_
    have h1 := (Finset.mem_filter.mp hkL).2
    have h2 := (Finset.mem_filter.mp hkR).2
    omega
  let mkCfg := blockCfg N W ℓ
  let s0 : Fin (2 * W + 1) → Fin 2 := fun _ ↦ 0
  let t0 : Fin ℓ → Fin 2 := fun _ ↦ 0
  have hOL_indep :
      O_L (mkCfg s0 s0 vT vB) (mkCfg uL s0 vT vB) =
        O_L (mkCfg s0 s0 t0 t0) (mkCfg uL s0 t0 t0) := by
    refine (mem_supportedOperators_iff.mp hOL).2 _ _ _ _ ?_ ?_ ?_ ?_
    · intro k hk
      have hk' := (Finset.mem_filter.mp hk).2
      exact blockCfg_congr (fun _ ↦ rfl) (fun _ ↦ by omega) (fun _ ↦ by omega) fun _ ↦ by omega
    · intro k hk
      have hk' := (Finset.mem_filter.mp hk).2
      exact blockCfg_congr (fun _ ↦ rfl) (fun _ ↦ by omega) (fun _ ↦ by omega) fun _ ↦ by omega
    · exact fun k hk ↦ blockCfg_congr
        (fun h ↦ absurd (mem_ringArc h) hk)
        (fun _ ↦ rfl) (fun _ ↦ rfl) fun _ ↦ rfl
    · exact fun k hk ↦ blockCfg_congr
        (fun h ↦ absurd (mem_ringArc h) hk)
        (fun _ ↦ rfl) (fun _ ↦ rfl) fun _ ↦ rfl
  have hOR_indep :
      O_R (mkCfg uL s0 vT vB) (mkCfg uL uR vT vB) =
        O_R (mkCfg s0 s0 t0 t0) (mkCfg s0 uR t0 t0) := by
    refine (mem_supportedOperators_iff.mp hOR).2 _ _ _ _ ?_ ?_ ?_ ?_
    · intro k hk
      have hk' := (Finset.mem_filter.mp hk).2
      exact blockCfg_congr (fun _ ↦ by omega) (fun _ ↦ by omega) (fun _ ↦ rfl) fun _ ↦ by omega
    · intro k hk
      have hk' := (Finset.mem_filter.mp hk).2
      exact blockCfg_congr (fun _ ↦ by omega) (fun _ ↦ by omega) (fun _ ↦ rfl) fun _ ↦ by omega
    · exact fun k hk ↦ blockCfg_congr (fun _ ↦ rfl) (fun _ ↦ rfl)
        (fun h ↦ absurd (mem_ringArc h) hk) fun _ ↦ rfl
    · exact fun k hk ↦ blockCfg_congr (fun _ ↦ rfl) (fun _ ↦ rfl)
        (fun h ↦ absurd (mem_ringArc h) hk) fun _ ↦ rfl
  rw [mul_apply_of_mem_supportedOperators_of_disjoint hOL hOR hdisj]
  have hmid : (fun k : Fin N ↦ if k ∈ C_L then mkCfg uL uR vT vB k
      else mkCfg s0 s0 vT vB k) = mkCfg uL s0 vT vB := by
    funext k
    by_cases hk : k ∈ C_L
    · have hk' := (Finset.mem_filter.mp hk).2
      rw [ite_eq_left hk]
      exact blockCfg_congr (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ by omega) fun _ ↦ rfl
    · rw [ite_eq_right hk]
      exact blockCfg_congr
        (fun h ↦ absurd (mem_ringArc h) hk)
        (fun _ ↦ rfl) (fun _ ↦ rfl) fun _ ↦ rfl
  rw [hmid, hOL_indep, hOR_indep]

/-- Sites outside the two endpoint arcs are fixed by an operator supported on them, so its action at
a block configuration is a sum over the two endpoint words. -/
private theorem mulVec_blockCfg_eq_sum {N W ℓ : ℕ} (hN : 4 * W + 2 * ℓ + 6 ≤ N)
    {M : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ}
    (hM : M ∈ supportedOperators (fun _ : Fin N ↦ Fin 2)
      (ringArc N 1 (2 * W + 1) ∪ ringArc N (2 * W + 4 + ℓ) (4 * W + 4 + ℓ)))
    (ψ : (Fin N → Fin 2) → ℂ) (vT vB : Fin ℓ → Fin 2) :
    (M *ᵥ ψ) (blockCfg N W ℓ (fun _ ↦ 0) (fun _ ↦ 0) vT vB) =
      ∑ p : (Fin (2 * W + 1) → Fin 2) × (Fin (2 * W + 1) → Fin 2),
        M (blockCfg N W ℓ (fun _ ↦ 0) (fun _ ↦ 0) vT vB) (blockCfg N W ℓ p.1 p.2 vT vB) *
          ψ (blockCfg N W ℓ p.1 p.2 vT vB) := by
  let C_L := ringArc N 1 (2 * W + 1)
  let C_R := ringArc N (2 * W + 4 + ℓ) (4 * W + 4 + ℓ)
  let τ₀ := blockCfg N W ℓ (fun _ ↦ 0) (fun _ ↦ 0) vT vB
  change (∑ τ, M τ₀ τ * ψ τ) = _
  let emb : (Fin (2 * W + 1) → Fin 2) × (Fin (2 * W + 1) → Fin 2) → (Fin N → Fin 2) :=
    fun p ↦ blockCfg N W ℓ p.1 p.2 vT vB
  have hemb_inj : Function.Injective emb := by
    intro p q hpq
    refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
    · have := congrFun hpq ⟨1 + j.val, by omega⟩
      dsimp only [emb, blockCfg] at this
      split_ifs at this <;> try omega
      simpa [show 1 + j.val - 1 = j.val by omega] using this
    · have := congrFun hpq ⟨2 * W + 4 + ℓ + j.val, by omega⟩
      dsimp only [emb, blockCfg] at this
      split_ifs at this <;> try omega
      simpa [show 2 * W + 4 + ℓ + j.val - (2 * W + 4 + ℓ) = j.val by omega] using this
  rw [← Finset.sum_image (f := fun τ ↦ M (τ₀) τ * ψ τ)
    (g := emb) (fun _ _ _ _ h ↦ hemb_inj h)]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun τ _ hτ ↦ ?_
  have hdiff : ∃ k ∉ C_L ∪ C_R, τ₀ k ≠ τ k := by
    by_contra hall
    push Not at hall
    apply hτ
    let p0 : (Fin (2 * W + 1) → Fin 2) × (Fin (2 * W + 1) → Fin 2) :=
      (fun j ↦ τ ⟨1 + j.val, by omega⟩, fun j ↦ τ ⟨2 * W + 4 + ℓ + j.val, by omega⟩)
    refine Finset.mem_image.mpr ⟨p0, Finset.mem_univ _, funext fun k ↦ ?_⟩
    by_cases hkL : k ∈ C_L
    · have hk' := (Finset.mem_filter.mp hkL).2
      dsimp only [emb, p0, blockCfg]; split_ifs
      congr 1; ext; dsimp; omega
    · by_cases hkR : k ∈ C_R
      · have hk' := (Finset.mem_filter.mp hkR).2
        dsimp only [emb, p0, blockCfg]; split_ifs <;> try omega
        congr 1; ext; dsimp; omega
      · have hkU : k ∉ C_L ∪ C_R := by simp [hkL, hkR]
        have hsame : emb p0 k = τ₀ k := by
          have h1 : ¬ (1 ≤ k.val ∧ k.val ≤ 2 * W + 1) := fun h ↦
            hkL (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have h2 : ¬ (2 * W + 4 + ℓ ≤ k.val ∧ k.val ≤ 4 * W + 4 + ℓ) := fun h ↦
            hkR (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          dsimp only [emb, p0, τ₀, blockCfg]; split_ifs <;> omega
        rw [hsame, hall k hkU]
  obtain ⟨k, hk, hne⟩ := hdiff
  rw [apply_eq_zero_of_mem_supportedOperators hM hk hne, zero_mul]

/-- On a block configuration with empty endpoint blocks, the truncated `∏ Z` sign is the on-site
sign of the middle word. -/
private theorem prod_zSign_blockCfg {N W ℓ : ℕ} (hN : 4 * W + 2 * ℓ + 6 ≤ N)
    (vT vB : Fin ℓ → Fin 2) :
    (∏ k ∈ ringArc N (W + 1) (3 * W + 4 + ℓ),
      zSign (blockCfg N W ℓ (fun _ ↦ 0) (fun _ ↦ 0) vT vB k)) = simpsWordZSign 0 vT := by
  have htop_sub : ringArc N (2 * W + 3) (2 * W + 2 + ℓ) ⊆
      ringArc N (W + 1) (3 * W + 4 + ℓ) := by
    intro k hk
    have hk' := (Finset.mem_filter.mp hk).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  rw [← Finset.prod_subset htop_sub]
  · rw [simpsWordZSign, Fin.prod_univ_succ]
    simp only [Fin.val_zero, ↓reduceDIte, zSign, Fin.val_zero, pow_zero, one_mul]
    refine Finset.prod_bij (fun k hk ↦ ⟨k.val - (2 * W + 3), by
        have := (Finset.mem_filter.mp hk).2; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro k1 hk1 k2 hk2 heq
      have h1 := (Finset.mem_filter.mp hk1).2
      have h2 := (Finset.mem_filter.mp hk2).2
      have hv := congrArg Fin.val heq
      dsimp at hv; ext; omega
    · intro j _
      have hj := j.isLt
      refine ⟨⟨2 * W + 3 + j.val, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
      ext; dsimp; omega
    · intro k hk
      have hk' := (Finset.mem_filter.mp hk).2
      have hne : ¬ (k.val - (2 * W + 3) + 1 = 0) := by omega
      simp only [Fin.val_succ, hne, ↓reduceDIte, Nat.add_sub_cancel]
      rw [show blockCfg N W ℓ (fun _ ↦ 0) (fun _ ↦ 0) vT vB k =
        vT ⟨k.val - (2 * W + 3), by omega⟩ from blockCfg_vT k _ (by dsimp only; omega)]
  · intro k hkI hkNot
    have h1 := (Finset.mem_filter.mp hkI).2
    have h2 : ¬ (2 * W + 3 ≤ k.val ∧ k.val ≤ 2 * W + 2 + ℓ) := fun h ↦
      hkNot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hzero : blockCfg N W ℓ (fun _ ↦ 0) (fun _ ↦ 0) vT vB k = 0 :=
      (blockCfg_congr (fun _ ↦ rfl) (fun h ↦ absurd h h2) (fun _ ↦ rfl)
        fun _ ↦ by omega).trans (blockCfg_zero k)
    rw [hzero]; simp [zSign]

/-- The `∏ CZ` phase of a block configuration with only the left endpoint block occupied is the
controlled-`Z` sign of that block between zero boundary bits. -/
private theorem czPhase_blockCfg_uL {N W ℓ : ℕ} [NeZero N] (hN : 4 * W + 2 * ℓ + 6 ≤ N)
    (uL : Fin (2 * W + 1) → Fin 2) :
    czPhase (blockCfg N W ℓ uL (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)) =
      simpsWordCZSign 0 uL 0 := by
  rw [czPhase]
  have hsub : ringArc N 0 (2 * W + 1) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.prod_subset hsub]
  · rw [simpsWordCZSign]
    refine Finset.prod_bij (fun k hk ↦ ⟨k.val, by
        have := (Finset.mem_filter.mp hk).2; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun k1 _ k2 _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ ↦ ⟨⟨j.val, by have := j.isLt; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := j.isLt; omega⟩,
        Fin.ext rfl⟩)
      fun k hk ↦ ?_
    have hk' := (Finset.mem_filter.mp hk).2
    have hk1 : k + 1 = ⟨k.val + 1, by omega⟩ := fin_add_one_val_of_lt (by omega)
    rw [hk1]
    congr 1
    · split_ifs with h
      · exact blockCfg_eq_zero (Or.inl h)
      · exact blockCfg_uL k _ (by dsimp only at h ⊢; omega)
    · split_ifs with h
      · exact blockCfg_uL _ _ (Nat.add_comm _ _)
      · exact blockCfg_eq_zero (by dsimp only at h ⊢; omega)
  · intro k _ hkNot
    have hk' : ¬ (0 ≤ k.val ∧ k.val ≤ 2 * W + 1) := fun h ↦
      hkNot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have h1 : blockCfg N W ℓ uL (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) k = 0 :=
      (blockCfg_congr (fun _ ↦ by omega) (fun _ ↦ rfl) (fun _ ↦ rfl) fun _ ↦ rfl).trans
        (blockCfg_zero k)
    rw [h1]; simp [czSign]

/-- **Split-index charge rigidity.** Let `S` be a pinned-zero-spanning split-index tensor of
length `ℓ` symmetric under `combinedFamily` with projective representation `ρ` of factor system
`ω`. On a ring of `N ≥ 4 * W + 2 * ℓ + 6` sites, suppose `O_L` and `O_R` are supported on
the disjoint endpoint arcs `ringArc N 1 (2 * W + 1)` and
`ringArc N (2 * W + 4 + ℓ) (4 * W + 4 + ℓ)` around `L = W + 1` and `R = 3 * W + 4 + ℓ`, satisfy
`(O_L * O_R) *ᵥ simpsState S N = truncZOp N (ringArc N L R) *ᵥ simpsState S N`, and `O_L` has
definite `∏ CZ` conjugation charge `U₂ * O_L = β • (O_L * U₂)`. Then `β` is rigidly equal to
the commutator phase `ScalarCocycle.commPhase ω zmod2SqGenZ zmod2SqGenCZ`.
Source: `arXiv:2404.15883`, Sections 3.4 and 3.4.4. -/
theorem commPhase_eq_of_truncZ_endpoint_action {D N W ℓ : ℕ} [NeZero N] (hD : 0 < D)
    (hN : 4 * W + 2 * ℓ + 6 ≤ N)
    {S : Fin 2 → Fin 2 → Matrix (Fin D) (Fin D) ℂ}
    {ω : ScalarCocycle (Multiplicative (ZMod 2 × ZMod 2))}
    {ρ : ProjectiveRepresentation (D := D) ω}
    (hS : IsSplitIndexSymmetric S ρ) (hspan : IsPinnedZeroSpanning S ℓ)
    {O_L O_R : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ} {β : ℂ}
    (hOL : O_L ∈ supportedOperators (fun _ : Fin N ↦ Fin 2) (ringArc N 1 (2 * W + 1)))
    (hOR : O_R ∈ supportedOperators (fun _ : Fin N ↦ Fin 2)
      (ringArc N (2 * W + 4 + ℓ) (4 * W + 4 + ℓ)))
    (hcharge : mpo (combinedFamily.tensor zmod2SqGenCZ) N * O_L =
      β • (O_L * mpo (combinedFamily.tensor zmod2SqGenCZ) N))
    (hact : (O_L * O_R) *ᵥ simpsState S N =
      truncZOp N (ringArc N (W + 1) (3 * W + 4 + ℓ)) *ᵥ simpsState S N) :
    β = (ScalarCocycle.commPhase ω zmod2SqGenZ zmod2SqGenCZ : ℂ) := by
  let C_L := ringArc N 1 (2 * W + 1)
  let C_R := ringArc N (2 * W + 4 + ℓ) (4 * W + 4 + ℓ)
  let I := ringArc N (W + 1) (3 * W + 4 + ℓ)
  let mkCfg := blockCfg N W ℓ
  let s0 : Fin (2 * W + 1) → Fin 2 := fun _ ↦ 0
  let t0 : Fin ℓ → Fin 2 := fun _ ↦ 0
  let Ttail : Matrix (Fin D) (Fin D) ℂ := (S 0 0) ^ (N - (4 * W + 2 * ℓ + 6))
  have hstate_fac (uL uR : Fin (2 * W + 1) → Fin 2) (vT vB : Fin ℓ → Fin 2) :
      simpsState S N (mkCfg uL uR vT vB) =
        (simpsWordProd S 0 uL 0 * simpsWordProd S 0 vT 0 *
          simpsWordProd S 0 uR 0 * (simpsWordProd S 0 vB 0 * Ttail)).trace :=
    simpsState_blockCfg hN S uL uR vT vB
  -- Local operator matrix elements read at the all-zero background configuration.
  let cL (uL : Fin (2 * W + 1) → Fin 2) : ℂ := O_L (mkCfg s0 s0 t0 t0) (mkCfg uL s0 t0 t0)
  let cR (uR : Fin (2 * W + 1) → Fin 2) : ℂ := O_R (mkCfg s0 s0 t0 t0) (mkCfg s0 uR t0 t0)
  let Q_L : Matrix (Fin D) (Fin D) ℂ := ∑ uL, cL uL • simpsWordProd S 0 uL 0
  let Q_R : Matrix (Fin D) (Fin D) ℂ := ∑ uR, cR uR • simpsWordProd S 0 uR 0
  -- Evaluate `((O_L * O_R) *ᵥ simpsState S N) (mkCfg s0 s0 vT vB)` as a trace with `Q_L, Q_R`.
  have hLHS (vT vB : Fin ℓ → Fin 2) :
      ((O_L * O_R) *ᵥ simpsState S N) (mkCfg s0 s0 vT vB) =
        (Q_L * simpsWordProd S 0 vT 0 * Q_R * (simpsWordProd S 0 vB 0 * Ttail)).trace := by
    have hprod_supp : O_L * O_R ∈ supportedOperators (fun _ : Fin N ↦ Fin 2) (C_L ∪ C_R) :=
      mul_mem (supportedOperators_mono Finset.subset_union_left hOL)
        (supportedOperators_mono Finset.subset_union_right hOR)
    have hsum : ((O_L * O_R) *ᵥ simpsState S N) (mkCfg s0 s0 vT vB) =
        ∑ p : (Fin (2 * W + 1) → Fin 2) × (Fin (2 * W + 1) → Fin 2), cL p.1 * cR p.2 *
          (simpsWordProd S 0 p.1 0 * simpsWordProd S 0 vT 0 * simpsWordProd S 0 p.2 0 *
            (simpsWordProd S 0 vB 0 * Ttail)).trace :=
      (mulVec_blockCfg_eq_sum hN hprod_supp _ vT vB).trans
        (Finset.sum_congr rfl fun p _ ↦ congrArg₂ (· * ·)
          (mul_apply_blockCfg hOL hOR p.1 p.2 vT vB) (hstate_fac p.1 p.2 vT vB))
    rw [hsum, Fintype.sum_prod_type]
    simp only [Q_L, Q_R, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun uR _ ↦ Finset.sum_congr rfl fun uL _ ↦ by ring
  -- Evaluate `(truncZOp N I *ᵥ simpsState S N) (mkCfg s0 s0 vT vB)` using virtual `Z`.
  let Z : Matrix (Fin D) (Fin D) ℂ := (ρ.X zmod2SqGenZ : Matrix (Fin D) (Fin D) ℂ)
  let Zinv : Matrix (Fin D) (Fin D) ℂ :=
    (((ρ.X zmod2SqGenZ)⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)
  have hZZinv : Z * Zinv = 1 := Units.mul_inv (ρ.X zmod2SqGenZ)
  have hRHS (vT vB : Fin ℓ → Fin 2) :
      (truncZOp N I *ᵥ simpsState S N) (mkCfg s0 s0 vT vB) =
        ((simpsWordProd S 0 s0 0 * Z) * simpsWordProd S 0 vT 0 *
          (Zinv * simpsWordProd S 0 s0 0) * (simpsWordProd S 0 vB 0 * Ttail)).trace := by
    rw [truncZOp, Matrix.mulVec_diagonal, hstate_fac]
    have hZprod : (∏ k ∈ I, zSign (mkCfg s0 s0 vT vB k)) = simpsWordZSign 0 vT :=
      prod_zSign_blockCfg hN vT vB
    rw [hZprod]
    have hconj := simpsWordProd_conj_Z hS 0 vT 0
    have hZ_pull : simpsWordZSign 0 vT • simpsWordProd S 0 vT 0 =
        Z * simpsWordProd S 0 vT 0 * Zinv := by
      calc simpsWordZSign 0 vT • simpsWordProd S 0 vT 0
          = simpsWordZSign 0 vT • (simpsWordProd S 0 vT 0 * (Z * Zinv)) := by
              rw [hZZinv, Matrix.mul_one]
        _ = (simpsWordZSign 0 vT • (simpsWordProd S 0 vT 0 * Z)) * Zinv := by
              rw [← Matrix.mul_assoc, Matrix.smul_mul]
        _ = (Z * simpsWordProd S 0 vT 0) * Zinv := by rw [← hconj]
    rw [← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.smul_mul, ← Matrix.smul_mul,
      ← Matrix.mul_smul, hZ_pull]
    simp only [Matrix.mul_assoc]
  -- Extract proportionality `μ₁ • Q_L = μ₂ • (P₀ * Z)` with `μ₁, μ₂ ≠ 0` by spanning.
  have hTtail_unit : IsUnit Ttail := hspan.1.pow _
  have hbot_span : Submodule.span ℂ
      (Set.range fun vB : Fin ℓ → Fin 2 ↦ simpsWordProd S 0 vB 0 * Ttail) = ⊤ :=
    span_mul_unit_right _ hspan.2 hTtail_unit
  have hentry := trace_quad_eq_of_span
    (fun vT : Fin ℓ → Fin 2 ↦ simpsWordProd S 0 vT 0)
    (fun vB : Fin ℓ → Fin 2 ↦ simpsWordProd S 0 vB 0 * Ttail)
    hspan.2 hbot_span
    (A₁ := Q_L) (B₁ := Q_R)
    (A₂ := simpsWordProd S 0 s0 0 * Z) (B₂ := Zinv * simpsWordProd S 0 s0 0)
    fun vT vB ↦ by
      have hpt := congrFun hact (mkCfg s0 s0 vT vB)
      rw [hLHS, hRHS] at hpt
      exact hpt
  have hP0_unit : IsUnit (simpsWordProd S 0 s0 0) := by
    rw [simpsWordProd_zero]; exact hspan.1.pow _
  have hA2_unit : IsUnit (simpsWordProd S 0 s0 0 * Z) :=
    hP0_unit.mul ⟨ρ.X zmod2SqGenZ, rfl⟩
  have hZinv_unit : IsUnit Zinv := ⟨(ρ.X zmod2SqGenZ)⁻¹, rfl⟩
  have hB2_unit : IsUnit (Zinv * simpsWordProd S 0 s0 0) := hZinv_unit.mul hP0_unit
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  have hA2_ne : simpsWordProd S 0 s0 0 * Z ≠ 0 := hA2_unit.ne_zero
  have hB2_ne : Zinv * simpsWordProd S 0 s0 0 ≠ 0 := hB2_unit.ne_zero
  obtain ⟨k₀, l₀, hB2_kl⟩ : ∃ k l, (Zinv * simpsWordProd S 0 s0 0) k l ≠ 0 := by
    by_contra h; push Not at h; exact hB2_ne (Matrix.ext fun k l ↦ h k l)
  let μ₁ : ℂ := Q_R k₀ l₀
  let μ₂ : ℂ := (Zinv * simpsWordProd S 0 s0 0) k₀ l₀
  have hprop : μ₁ • Q_L = μ₂ • (simpsWordProd S 0 s0 0 * Z) := by
    ext i j
    rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm μ₁, mul_comm μ₂]
    exact hentry i j k₀ l₀
  -- Conjugate both sides by `X = ρ.X zmod2SqGenCZ` and use `hcharge`.
  let X : Matrix (Fin D) (Fin D) ℂ := (ρ.X zmod2SqGenCZ : Matrix (Fin D) (Fin D) ℂ)
  let Xinv : Matrix (Fin D) (Fin D) ℂ :=
    (((ρ.X zmod2SqGenCZ)⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)
  have hXXinv : X * Xinv = 1 := Units.mul_inv (ρ.X zmod2SqGenCZ)
  have hcz_zero : czPhase (mkCfg s0 s0 t0 t0) = 1 := by
    refine Finset.prod_eq_one fun k _ ↦ ?_
    have h0 (m : Fin N) : mkCfg s0 s0 t0 t0 m = 0 := blockCfg_zero m
    rw [h0 k, h0 (k + 1)]; simp [czSign]
  have hcz_uL (uL : Fin (2 * W + 1) → Fin 2) :
      czPhase (mkCfg uL s0 t0 t0) = simpsWordCZSign 0 uL 0 := czPhase_blockCfg_uL hN uL
  have hcL_charge (uL : Fin (2 * W + 1) → Fin 2) :
      cL uL = β * (cL uL * simpsWordCZSign 0 uL 0) := by
    have hU2 : mpo (combinedFamily.tensor zmod2SqGenCZ) N = Matrix.diagonal czPhase := by
      rw [mpo_combinedFamily]
      congr 1; funext σ; exact Finset.prod_congr rfl fun k _ ↦ by simp [splitLegPhase, zmod2SqGenCZ]
    have hpt := congrFun (congrFun hcharge (mkCfg s0 s0 t0 t0)) (mkCfg uL s0 t0 t0)
    rw [hU2, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul,
      hcz_zero, one_mul, hcz_uL uL] at hpt
    exact hpt
  have hQL_conj : β • (X * Q_L * Xinv) = Q_L := by
    simp only [Q_L, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun uL _ ↦ ?_
    have hX := simpsWordProd_conj_X hS 0 uL 0
    have hpull : X * simpsWordProd S 0 uL 0 * Xinv =
        simpsWordCZSign 0 uL 0 • simpsWordProd S 0 uL 0 := by
      rw [hX, Matrix.smul_mul, Matrix.mul_assoc, hXXinv, Matrix.mul_one]
    rw [hpull, smul_smul, smul_smul, mul_assoc, ← hcL_charge uL]
  have hP0Z_conj : X * (simpsWordProd S 0 s0 0 * Z) * Xinv =
      (ScalarCocycle.commPhase ω zmod2SqGenCZ zmod2SqGenZ : ℂ) •
        (simpsWordProd S 0 s0 0 * Z) := by
    have hXP0 : X * simpsWordProd S 0 s0 0 = simpsWordProd S 0 s0 0 * X := by
      simpa only [s0, simpsWordCZSign_zero, one_smul] using simpsWordProd_conj_X hS 0 s0 0
    calc X * (simpsWordProd S 0 s0 0 * Z) * Xinv
        = (X * simpsWordProd S 0 s0 0) * Z * Xinv := by simp only [Matrix.mul_assoc]
      _ = simpsWordProd S 0 s0 0 * (X * Z * Xinv) := by
            rw [hXP0]; simp only [Matrix.mul_assoc]
      _ = simpsWordProd S 0 s0 0 *
            ((ScalarCocycle.commPhase ω zmod2SqGenCZ zmod2SqGenZ : ℂ) • Z) := by
            rw [projRep_conj_Z_by_X ρ]
      _ = (ScalarCocycle.commPhase ω zmod2SqGenCZ zmod2SqGenZ : ℂ) •
            (simpsWordProd S 0 s0 0 * Z) := Matrix.mul_smul _ _ _
  have hfinal : (1 : ℂ) • (μ₂ • (simpsWordProd S 0 s0 0 * Z)) =
      (β * (ScalarCocycle.commPhase ω zmod2SqGenCZ zmod2SqGenZ : ℂ)) •
        (μ₂ • (simpsWordProd S 0 s0 0 * Z)) := by
    calc (1 : ℂ) • (μ₂ • (simpsWordProd S 0 s0 0 * Z))
        = μ₁ • Q_L := by rw [one_smul, ← hprop]
      _ = μ₁ • (β • (X * Q_L * Xinv)) := by rw [hQL_conj]
      _ = β • (X * (μ₁ • Q_L) * Xinv) := by
            rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm]
      _ = β • (X * (μ₂ • (simpsWordProd S 0 s0 0 * Z)) * Xinv) := by rw [hprop]
      _ = (β * (ScalarCocycle.commPhase ω zmod2SqGenCZ zmod2SqGenZ : ℂ)) •
            (μ₂ • (simpsWordProd S 0 s0 0 * Z)) := by
            rw [Matrix.mul_smul, Matrix.smul_mul, hP0Z_conj, smul_comm μ₂, smul_smul]
  have hscalar : (1 : ℂ) = β * (ScalarCocycle.commPhase ω zmod2SqGenCZ zmod2SqGenZ : ℂ) :=
    smul_left_injective ℂ (smul_ne_zero hB2_kl hA2_ne) hfinal
  have hswap : (ScalarCocycle.commPhase ω zmod2SqGenCZ zmod2SqGenZ : ℂ) *
      (ScalarCocycle.commPhase ω zmod2SqGenZ zmod2SqGenCZ : ℂ) = 1 := by
    rw [ScalarCocycle.commPhase, ScalarCocycle.commPhase, Units.val_mul, Units.val_mul,
      Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]
    have h1 := (ω (zmod2SqGenZ, zmod2SqGenCZ)).ne_zero
    have h2 := (ω (zmod2SqGenCZ, zmod2SqGenZ)).ne_zero
    field_simp
  calc β = β * ((ScalarCocycle.commPhase ω zmod2SqGenCZ zmod2SqGenZ : ℂ) *
            (ScalarCocycle.commPhase ω zmod2SqGenZ zmod2SqGenCZ : ℂ)) := by rw [hswap, mul_one]
    _ = (β * (ScalarCocycle.commPhase ω zmod2SqGenCZ zmod2SqGenZ : ℂ)) *
          (ScalarCocycle.commPhase ω zmod2SqGenZ zmod2SqGenCZ : ℂ) := by ring
    _ = (ScalarCocycle.commPhase ω zmod2SqGenZ zmod2SqGenCZ : ℂ) := by rw [← hscalar, one_mul]

end ControlledZGauging
