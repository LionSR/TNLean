/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionMultiBlockZigzag

/-!
# Full multi-block weak-Hopf algebra, coproduct, coassociativity, and counits

Constructs the full multi-block weak-Hopf algebra
`MultiBlockWeakHopfAlg M = ∏_f End(⨁_{x,y} ℂ^{M_{f,x}^y})`, its matrix-unit basis, block
projections, multiplicative coassociative coproduct `coprod`, and left/right counits from
`MultiBlockWeakHopfData`:

1. `MultiBlockWeakHopfIdx`, `MultiBlockWeakHopfAlg`, `MultiBlockWeakHopfPairAlg`,
   `MultiBlockWeakHopfBasisIdx`, `mbWeakHopfUnit`, `mbWeakHopfDual`, `mbWeakHopfKron`,
   `mbWeakHopfBlockProj`, `mbWeakHopfSrcProj`, `mbWeakHopfTgtProj`.
2. `MultiBlockWeakHopfData.coprod`, `coprodCoeff`, `coprod_mul`, `coprod_one`
   (`Δ_H(1) = ∑_x P_x^{src} ⊗ P_x^{tgt}`), and `coprodCoeff_coassoc`.
3. `coprod_counit_left`, `coprod_counit_right`, `counitLeft`, and `counitRight`.

Source: Etingof–Nikshych–Ostrik 2005, *Ann. of Math.* 162, Thm. 2.3;
Böhm–Nill–Szlachányi 1999, *J. Algebra* 221, §2;
Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, §3 (`coupledpent`, lines 517–605).
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

noncomputable section

open MPOTensor
open scoped BigOperators

namespace MPSTensor.MPOSymmetry

-- `simp` would otherwise search for a nonemptiness instance of every index type it meets.
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero

local macro:70 lhs:term:70 " *ₘ " rhs:term:71 : term =>
  `(@HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid $lhs $rhs)

/-! ### Weak-Hopf algebra types, matrix-unit basis, and block projections -/

section WeakHopfAlgebraDefs

variable {r s : ℕ}

/-- Full weak-Hopf index `(x, y, i)` for channel `f` transitioning from block `x` to `y`. -/
abbrev MultiBlockWeakHopfIdx (M : Fin r → Fin s → Fin s → ℕ) (f : Fin r) :=
  (x : Fin s) × (y : Fin s) × Fin (M f x y)

/-- Full multi-block weak-Hopf algebra `∏_f End(⨁_{x,y} ℂ^{M_{f,x}^y})`. -/
abbrev MultiBlockWeakHopfAlg (M : Fin r → Fin s → Fin s → ℕ) :=
  ∀ f : Fin r, Matrix (MultiBlockWeakHopfIdx M f) (MultiBlockWeakHopfIdx M f) ℂ

/-- Two-leg weak-Hopf algebra `∏_{a,b} End((⨁ ℂ^{M_a}) ⊗ (⨁ ℂ^{M_b}))`. -/
abbrev MultiBlockWeakHopfPairAlg (M : Fin r → Fin s → Fin s → ℕ) :=
  ∀ a b : Fin r,
    Matrix (MultiBlockWeakHopfIdx M a × MultiBlockWeakHopfIdx M b)
      (MultiBlockWeakHopfIdx M a × MultiBlockWeakHopfIdx M b) ℂ

/-- Matrix-unit basis index `(f, (p₁, p₂))` of `MultiBlockWeakHopfAlg M`. -/
abbrev MultiBlockWeakHopfBasisIdx (M : Fin r → Fin s → Fin s → ℕ) :=
  (f : Fin r) × (MultiBlockWeakHopfIdx M f × MultiBlockWeakHopfIdx M f)

/-- Matrix-unit basis element `E_{f; p₁, p₂}` of `MultiBlockWeakHopfAlg M`. -/
def mbWeakHopfUnit {M : Fin r → Fin s → Fin s → ℕ}
    (p : MultiBlockWeakHopfBasisIdx M) : MultiBlockWeakHopfAlg M :=
  fun f q₁ q₂ ↦ if hf : f = p.1 then
    if q₁ = hf ▸ p.2.1 ∧ q₂ = hf ▸ p.2.2 then 1 else 0 else 0

/-- Dual coordinate functional `X ↦ X_{f}(p₁, p₂)` on `MultiBlockWeakHopfAlg M`. -/
def mbWeakHopfDual {M : Fin r → Fin s → Fin s → ℕ}
    (p : MultiBlockWeakHopfBasisIdx M) (X : MultiBlockWeakHopfAlg M) : ℂ :=
  X p.1 p.2.1 p.2.2

/-- Kronecker product `U ⊗ V` in `MultiBlockWeakHopfPairAlg M`. -/
def mbWeakHopfKron {M : Fin r → Fin s → Fin s → ℕ}
    (U V : MultiBlockWeakHopfAlg M) : MultiBlockWeakHopfPairAlg M :=
  fun a b p q ↦ U a p.1 q.1 * V b p.2 q.2

/-- Block projection `P_{x → y}` onto the `(x → y)` sector in every channel. -/
def mbWeakHopfBlockProj (M : Fin r → Fin s → Fin s → ℕ) (x y : Fin s) :
    MultiBlockWeakHopfAlg M :=
  fun _ p q ↦ if p = q ∧ p.1 = x ∧ p.2.1 = y then 1 else 0

/-- Source-block projection `P_x^{src}` onto transitions starting at `x`. -/
def mbWeakHopfSrcProj (M : Fin r → Fin s → Fin s → ℕ) (x : Fin s) :
    MultiBlockWeakHopfAlg M :=
  fun _ p q ↦ if p = q ∧ p.1 = x then 1 else 0

/-- Target-block projection `P_y^{tgt}` onto transitions ending at `y`. -/
def mbWeakHopfTgtProj (M : Fin r → Fin s → Fin s → ℕ) (y : Fin s) :
    MultiBlockWeakHopfAlg M :=
  fun _ p q ↦ if p = q ∧ p.2.1 = y then 1 else 0

theorem mbWeakHopfUnit_apply {M : Fin r → Fin s → Fin s → ℕ}
    (p : MultiBlockWeakHopfBasisIdx M) (f : Fin r) (q₁ q₂ : MultiBlockWeakHopfIdx M f) :
    mbWeakHopfUnit p f q₁ q₂ = if p = ⟨f, q₁, q₂⟩ then 1 else 0 := by
  rcases p with ⟨g, u₁, u₂⟩; by_cases hf : f = g
  · subst hf; simp only [mbWeakHopfUnit, ↓reduceDIte, Sigma.mk.inj_iff, heq_eq_eq, true_and,
      Prod.mk.injEq]
    by_cases h1 : q₁ = u₁ <;> by_cases h2 : q₂ = u₂ <;> simp [h1, h2, eq_comm]
  · simp [mbWeakHopfUnit, hf, Ne.symm hf]

theorem mbWeakHopfKron_mul {M : Fin r → Fin s → Fin s → ℕ}
    (U₁ V₁ U₂ V₂ : MultiBlockWeakHopfAlg M) (a b : Fin r) :
    mbWeakHopfKron U₁ V₁ a b * mbWeakHopfKron U₂ V₂ a b =
      mbWeakHopfKron (U₁ * U₂) (V₁ * V₂) a b := by
  ext ⟨p₁, q₁⟩ ⟨p₂, q₂⟩
  simp only [Matrix.mul_apply, mbWeakHopfKron, Pi.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem mbWeakHopfAlg_eq_sum_unit {M : Fin r → Fin s → Fin s → ℕ} (X : MultiBlockWeakHopfAlg M) :
    X = ∑ p : MultiBlockWeakHopfBasisIdx M, mbWeakHopfDual p X • mbWeakHopfUnit p := by
  funext f; ext q₁ q₂
  simp only [Finset.sum_apply, Matrix.sum_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
    mbWeakHopfUnit_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, mbWeakHopfDual]

theorem sum_mbWeakHopfSrcProj (M : Fin r → Fin s → Fin s → ℕ) :
    (∑ x : Fin s, mbWeakHopfSrcProj M x) = 1 := by
  funext f; ext p q
  simp only [Finset.sum_apply, Matrix.sum_apply, mbWeakHopfSrcProj, Pi.one_apply, Matrix.one_apply]
  by_cases hpq : p = q
  · subst hpq; simp
  · simp [hpq]

theorem sum_mbWeakHopfTgtProj (M : Fin r → Fin s → Fin s → ℕ) :
    (∑ y : Fin s, mbWeakHopfTgtProj M y) = 1 := by
  funext f; ext p q
  simp only [Finset.sum_apply, Matrix.sum_apply, mbWeakHopfTgtProj, Pi.one_apply, Matrix.one_apply]
  by_cases hpq : p = q
  · subst hpq; simp
  · simp [hpq]

theorem mbWeakHopfSrcProj_mul_self (M : Fin r → Fin s → Fin s → ℕ) (x : Fin s) :
    mbWeakHopfSrcProj M x * mbWeakHopfSrcProj M x = mbWeakHopfSrcProj M x := by
  funext f; ext p q
  simp only [Pi.mul_apply, Matrix.mul_apply, mbWeakHopfSrcProj]
  rw [Finset.sum_eq_single p (fun u _ hu ↦ by simp [Ne.symm hu]) (absurd (Finset.mem_univ _))]
  by_cases hpq : p = q <;> by_cases hx : p.1 = x <;> simp [hpq, hx]

theorem mbWeakHopfTgtProj_mul_self (M : Fin r → Fin s → Fin s → ℕ) (y : Fin s) :
    mbWeakHopfTgtProj M y * mbWeakHopfTgtProj M y = mbWeakHopfTgtProj M y := by
  funext f; ext p q
  simp only [Pi.mul_apply, Matrix.mul_apply, mbWeakHopfTgtProj]
  rw [Finset.sum_eq_single p (fun u _ hu ↦ by simp [Ne.symm hu]) (absurd (Finset.mem_univ _))]
  by_cases hpq : p = q <;> by_cases hy : p.2.1 = y <;> simp [hpq, hy]

end WeakHopfAlgebraDefs

/-! ### Matrix factorization of the weak-Hopf coproduct, coassociativity, and counits -/

section CoprodFactorization

variable {r s : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}

private def whBlockDiag {ι : Type*} [DecidableEq ι] {α β : ι → Type*}
    (A : ∀ i, Matrix (α i) (β i) ℂ) : Matrix ((i : ι) × α i) ((i : ι) × β i) ℂ :=
  fun p q ↦ if h : p.1 = q.1 then A p.1 p.2 (h ▸ q.2) else 0

private theorem whBlockDiag_one {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    [∀ i, DecidableEq (α i)] : whBlockDiag (fun i ↦ (1 : Matrix (α i) (α i) ℂ)) = 1 := by
  ext ⟨i₁, a₁⟩ ⟨i₂, a₂⟩; simp only [whBlockDiag, Matrix.one_apply]
  by_cases hi : i₁ = i₂
  · subst hi; simp
  · simp [hi]

private theorem whBlockDiag_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α β γ : ι → Type*} [∀ i, Fintype (β i)]
    (A : ∀ i, Matrix (α i) (β i) ℂ) (B : ∀ i, Matrix (β i) (γ i) ℂ) :
    whBlockDiag A *ₘ whBlockDiag B = whBlockDiag (fun i ↦ A i *ₘ B i) := by
  ext ⟨i₁, a₁⟩ ⟨i₂, c₂⟩; rw [Matrix.mul_apply, Fintype.sum_sigma]
  rw [Finset.sum_eq_single i₁ (fun _ _ hj ↦ Finset.sum_eq_zero fun _ _ ↦ by
    simp [whBlockDiag, Ne.symm hj]) (absurd (Finset.mem_univ _))]
  by_cases hi : i₁ = i₂
  · subst hi; simp [whBlockDiag, Matrix.mul_apply]
  · simp [whBlockDiag, hi]

private def whFiberDiag {ι κ : Type*} [DecidableEq κ] {α : ι → κ → Type*} {β : κ → Type*}
    [∀ c, DecidableEq (β c)]
    (A : ∀ c : κ, Matrix ((z : ι) × α z c) ((z : ι) × α z c) ℂ) :
    Matrix ((z : ι) × (c : κ) × (α z c × β c)) ((z : ι) × (c : κ) × (α z c × β c)) ℂ :=
  fun p q ↦ if hc : p.2.1 = q.2.1 then
    if p.2.2.2 = hc ▸ q.2.2.2 then A p.2.1 ⟨p.1, p.2.2.1⟩ ⟨q.1, hc ▸ q.2.2.1⟩ else 0 else 0

private theorem whFiberDiag_one {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {α : ι → κ → Type*} {β : κ → Type*} [∀ z c, DecidableEq (α z c)] [∀ c, DecidableEq (β c)] :
    whFiberDiag (α := α) (β := β) (fun _ ↦ 1) = 1 := by
  ext ⟨z₁, ⟨c₁, a₁, b₁⟩⟩ ⟨z₂, ⟨c₂, a₂, b₂⟩⟩; simp only [whFiberDiag, Matrix.one_apply]
  by_cases hz : z₁ = z₂ <;> by_cases hc : c₁ = c₂
  · subst hz hc; by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [ha, hb]
  · subst hz; simp [hc]
  · subst hc; by_cases hb : b₁ = b₂ <;> simp [hz, hb]
  · simp [hz, hc]

private theorem whFiberDiag_mul {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {α : ι → κ → Type*} {β : κ → Type*} [∀ z c, Fintype (α z c)] [∀ c, Fintype (β c)]
    [∀ c, DecidableEq (β c)] (A B : ∀ c : κ, Matrix ((z : ι) × α z c) ((z : ι) × α z c) ℂ) :
    whFiberDiag (β := β) (fun c ↦ A c *ₘ B c) =
      whFiberDiag (β := β) A *ₘ whFiberDiag (β := β) B := by
  ext ⟨z₁, ⟨c₁, a₁, b₁⟩⟩ ⟨z₂, ⟨c₂, a₂, b₂⟩⟩
  simp only [Matrix.mul_apply, whFiberDiag, Fintype.sum_sigma, Fintype.sum_prod_type]
  by_cases hc : c₁ = c₂
  · subst hc; simp only [↓reduceDIte]
    have hstep : ∀ z : ι, (∑ c : κ, ∑ a : α z c, ∑ b : β c,
        (if h1 : c₁ = c then if b₁ = h1 ▸ b then A c₁ ⟨z₁, a₁⟩ ⟨z, h1 ▸ a⟩ else 0 else 0) *
        (if h2 : c = c₁ then if b = h2 ▸ b₂ then B c ⟨z, a⟩ ⟨z₂, h2 ▸ a₂⟩ else 0 else 0)) =
        if b₁ = b₂ then ∑ a : α z c₁,
          A c₁ ⟨z₁, a₁⟩ ⟨z, a⟩ * B c₁ ⟨z, a⟩ ⟨z₂, a₂⟩ else 0 := fun z ↦ by
      rw [Finset.sum_eq_single c₁ (fun _ _ h ↦ by simp [Ne.symm h]) (absurd (Finset.mem_univ _))]
      simp only [↓reduceDIte]
      have hb : ∀ a : α z c₁, (∑ b : β c₁, (if b₁ = b then A c₁ ⟨z₁, a₁⟩ ⟨z, a⟩ else 0) *
          (if b = b₂ then B c₁ ⟨z, a⟩ ⟨z₂, a₂⟩ else 0)) =
          if b₁ = b₂ then A c₁ ⟨z₁, a₁⟩ ⟨z, a⟩ * B c₁ ⟨z, a⟩ ⟨z₂, a₂⟩ else 0 := fun _ ↦ by
        rw [Finset.sum_eq_single b₁ (fun _ _ h ↦ by simp [Ne.symm h]) (absurd (Finset.mem_univ _))]
        by_cases h : b₁ = b₂ <;> simp [h]
      simp_rw [hb]; by_cases h : b₁ = b₂ <;> simp [h]
    simp_rw [hstep]; by_cases h : b₁ = b₂ <;> simp [h]
  · simp only [hc, ↓reduceDIte]
    refine (Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ ?_).symm
    by_cases h1 : c₁ = c
    · subst h1; simp [hc]
    · simp [h1]

private theorem whBlockDiag_mul_fiberDiag_mul_blockDiag {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {σ : ι → Type*} {α : ι → κ → Type*} {β : κ → Type*}
    [∀ z c, Fintype (α z c)] [∀ c, Fintype (β c)] [∀ c, DecidableEq (β c)]
    (L : ∀ z, Matrix (σ z) ((c : κ) × (α z c × β c)) ℂ)
    (D : ∀ c, Matrix ((z : ι) × α z c) ((z : ι) × α z c) ℂ)
    (K : ∀ z, Matrix ((c : κ) × (α z c × β c)) (σ z) ℂ)
    (z₁ z₂ : ι) (p₁ : σ z₁) (p₂ : σ z₂) :
    ((whBlockDiag L *ₘ whFiberDiag (α := α) (β := β) D) *ₘ whBlockDiag K) ⟨z₁, p₁⟩ ⟨z₂, p₂⟩ =
      ∑ c : κ, ∑ b : β c, ∑ a₁ : α z₁ c, ∑ a₂ : α z₂ c,
        L z₁ p₁ ⟨c, a₁, b⟩ * D c ⟨z₁, a₁⟩ ⟨z₂, a₂⟩ * K z₂ ⟨c, a₂, b⟩ p₂ := by
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single z₂ (fun _ _ h ↦
    Finset.sum_eq_zero fun _ _ ↦ by simp [whBlockDiag, h]) (absurd (Finset.mem_univ _))]
  simp only [Matrix.mul_apply, whBlockDiag, ↓reduceDIte, Fintype.sum_sigma, Fintype.sum_prod_type]
  have hinner : ∀ (c : κ) (a₂ : α z₂ c) (b : β c),
      (∑ z : ι, ∑ c₁ : κ, ∑ a₁ : α z c₁, ∑ b₁ : β c₁,
        (if h : z₁ = z then L z₁ p₁ (h ▸ ⟨c₁, a₁, b₁⟩) else 0) *
        whFiberDiag (α := α) (β := β) D ⟨z, ⟨c₁, a₁, b₁⟩⟩ ⟨z₂, ⟨c, a₂, b⟩⟩) =
      ∑ a₁ : α z₁ c, L z₁ p₁ ⟨c, a₁, b⟩ * D c ⟨z₁, a₁⟩ ⟨z₂, a₂⟩ := fun c a₂ b ↦ by
    rw [Finset.sum_eq_single z₁ (fun _ _ hz ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hz])
            (absurd (Finset.mem_univ _)),
      Finset.sum_eq_single c (fun _ _ hc ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ by simp [whFiberDiag, hc]) (absurd (Finset.mem_univ _))]
    refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
    rw [Finset.sum_eq_single b (fun _ _ hb ↦ by simp [whFiberDiag, hb])
      (absurd (Finset.mem_univ _))]
    simp [whFiberDiag]
  simp_rw [hinner]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ ↦ ?_)
  simp_rw [Finset.sum_mul]; exact Finset.sum_comm

private def whPairIdxOfSeq (a b : Fin r)
    (u : (p : Fin s × Fin s) × SequentialActionMultiplicity M a b p.1 p.2) :
    MultiBlockWeakHopfIdx M a × MultiBlockWeakHopfIdx M b :=
  (⟨u.2.1, u.1.2, u.2.2.1⟩, ⟨u.1.1, u.2.1, u.2.2.2⟩)

private theorem whPairIdxOfSeq_injective (a b : Fin r) :
    Function.Injective (whPairIdxOfSeq (M := M) a b) := by
  rintro ⟨⟨x₁, y₁⟩, ⟨z₁, i₁, j₁⟩⟩ ⟨⟨x₂, y₂⟩, ⟨z₂, i₂, j₂⟩⟩ h
  have h1 := Prod.mk.inj h
  have hz : z₁ = z₂ := congrArg Sigma.fst h1.1; subst hz
  have hx : x₁ = x₂ := congrArg Sigma.fst h1.2; subst hx
  have hy : y₁ = y₂ := (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h1.1).2)).1; subst hy
  have hi : i₁ = i₂ := eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h1.1).2)).2
  have hj : j₁ = j₂ := eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h1.2).2)).2
  subst hi hj; rfl

private theorem whPairIdxOfSeq_ne_of_ne (a b : Fin r)
    (z₁ y₁ x₁ z₁' : Fin s) (i₁ : Fin (M a z₁ y₁)) (j₁ : Fin (M b x₁ z₁'))
    (hz : z₁ ≠ z₁') (u : (p : Fin s × Fin s) × SequentialActionMultiplicity M a b p.1 p.2) :
    (⟨z₁, y₁, i₁⟩, ⟨x₁, z₁', j₁⟩) ≠ whPairIdxOfSeq a b u := fun h ↦
  hz ((congrArg (fun q ↦ q.1.1) h).trans (congrArg (fun q ↦ q.2.2.1) h).symm)

private def whEmbSeq (a b : Fin r) :
    Matrix (MultiBlockWeakHopfIdx M a × MultiBlockWeakHopfIdx M b)
      ((p : Fin s × Fin s) × SequentialActionMultiplicity M a b p.1 p.2) ℂ :=
  fun p u ↦ if p = whPairIdxOfSeq a b u then 1 else 0

private def whProjSeq (a b : Fin r) :
    Matrix ((p : Fin s × Fin s) × SequentialActionMultiplicity M a b p.1 p.2)
      (MultiBlockWeakHopfIdx M a × MultiBlockWeakHopfIdx M b) ℂ :=
  fun u p ↦ if whPairIdxOfSeq a b u = p then 1 else 0

private theorem whProjSeq_mul_embSeq (a b : Fin r) :
    whProjSeq (M := M) a b *ₘ whEmbSeq a b = 1 := by
  ext u₁ u₂; rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [whProjSeq, whEmbSeq]
  rw [Finset.sum_eq_single (whPairIdxOfSeq a b u₁) (fun _ _ h ↦ by simp [Ne.symm h])
    (absurd (Finset.mem_univ _))]
  simp [(whPairIdxOfSeq_injective a b).eq_iff]

private theorem whEmbSeq_mul_projSeq (a b : Fin r) :
    whEmbSeq (M := M) a b *ₘ whProjSeq a b =
      ∑ x : Fin s, mbWeakHopfKron (mbWeakHopfSrcProj M x) (mbWeakHopfTgtProj M x) a b := by
  ext ⟨⟨z₁, y₁, i₁⟩, ⟨x₁, z₁', j₁⟩⟩ ⟨⟨z₂, y₂, i₂⟩, ⟨x₂, z₂', j₂⟩⟩
  rw [Matrix.mul_apply]; simp only [whEmbSeq, whProjSeq, Matrix.sum_apply, mbWeakHopfKron,
    mbWeakHopfSrcProj, mbWeakHopfTgtProj]
  by_cases hz : z₁ = z₁'
  · subst hz
    let u₀ : (p : Fin s × Fin s) × SequentialActionMultiplicity M a b p.1 p.2 :=
      ⟨(x₁, y₁), ⟨z₁, i₁, j₁⟩⟩
    rw [Finset.sum_eq_single u₀ (fun u _ hu ↦ by
      have hne : (⟨z₁, y₁, i₁⟩, ⟨x₁, z₁, j₁⟩) ≠ whPairIdxOfSeq a b u := fun h ↦
        hu ((whPairIdxOfSeq_injective a b) h).symm
      simp [hne]) (absurd (Finset.mem_univ _))]
    rw [Finset.sum_eq_single z₁ (fun x _ hx ↦ by simp [Ne.symm hx]) (absurd (Finset.mem_univ _))]
    by_cases hEq : (⟨z₁, y₁, i₁⟩ : MultiBlockWeakHopfIdx M a) = ⟨z₂, y₂, i₂⟩ ∧
        (⟨x₁, z₁, j₁⟩ : MultiBlockWeakHopfIdx M b) = ⟨x₂, z₂', j₂⟩
    · rcases hEq with ⟨hA, hB⟩; simp [u₀, whPairIdxOfSeq, hA, hB]
    · have hne : whPairIdxOfSeq a b u₀ ≠ (⟨z₂, y₂, i₂⟩, ⟨x₂, z₂', j₂⟩) :=
        fun h ↦ hEq (Prod.mk.inj h)
      simp only [u₀, hne, ↓reduceIte, mul_zero]
      by_cases hA : (⟨z₁, y₁, i₁⟩ : MultiBlockWeakHopfIdx M a) = ⟨z₂, y₂, i₂⟩
      · have hB : (⟨x₁, z₁, j₁⟩ : MultiBlockWeakHopfIdx M b) ≠ ⟨x₂, z₂', j₂⟩ :=
          fun h ↦ hEq ⟨hA, h⟩
        simp [hB]
      · simp [hA]
  · rw [Finset.sum_eq_zero fun u _ ↦ by simp [whPairIdxOfSeq_ne_of_ne a b z₁ y₁ x₁ z₁' i₁ j₁ hz u]]
    exact (Finset.sum_eq_zero fun x _ ↦ by
      by_cases hx : z₁ = x
      · subst hx; simp [Ne.symm hz]
      · simp [hx]).symm

private def whPairToAlg (X : MultiBlockWeakHopfAlg M) (f : Fin r) :
    Matrix ((p : Fin s × Fin s) × Fin (M f p.1 p.2))
      ((p : Fin s × Fin s) × Fin (M f p.1 p.2)) ℂ :=
  fun u₁ u₂ ↦ X f ⟨u₁.1.1, u₁.1.2, u₁.2⟩ ⟨u₂.1.1, u₂.1.2, u₂.2⟩

private theorem whPairToAlg_one (f : Fin r) : whPairToAlg (M := M) 1 f = 1 := by
  ext ⟨⟨x₁, y₁⟩, i₁⟩ ⟨⟨x₂, y₂⟩, i₂⟩
  simp only [whPairToAlg, Pi.one_apply, Matrix.one_apply]
  by_cases hx : x₁ = x₂ <;> by_cases hy : y₁ = y₂
  · subst hx hy; by_cases hi : i₁ = i₂ <;> simp [hi]
  · subst hx; simp [hy]
  · subst hy; simp [hx]
  · simp [hx, hy]

private theorem whPairToAlg_mul (X Y : MultiBlockWeakHopfAlg M) (f : Fin r) :
    whPairToAlg (X * Y) f = whPairToAlg X f * whPairToAlg Y f := by
  ext ⟨⟨x₁, y₁⟩, i₁⟩ ⟨⟨x₂, y₂⟩, i₂⟩
  simp only [whPairToAlg, Pi.mul_apply, Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_prod_type]

private theorem whLeftDiag_mul_fBlock (F : FusionFSymbols Nf) (X : MultiBlockWeakHopfAlg M)
    (a b c : Fin r) :
    whFiberDiag (α := fun (p : Fin s × Fin s) d ↦ Fin (M d p.1 p.2))
        (β := fun d ↦ FusionLeftMultiplicity Nf a b c d) (whPairToAlg X) *ₘ
      whBlockDiag (fun p : Fin s × Fin s ↦ multiBlockFBlock (M := M) F a b c p.1 p.2) =
      whBlockDiag (fun p : Fin s × Fin s ↦ multiBlockFBlock (M := M) F a b c p.1 p.2) *ₘ
        whFiberDiag (α := fun (p : Fin s × Fin s) d ↦ Fin (M d p.1 p.2))
          (β := fun d ↦ FusionRightMultiplicity Nf a b c d) (whPairToAlg X) := by
  ext ⟨p₁, ⟨d₁, l₁, qL⟩⟩ ⟨p₂, ⟨d₂, l₂, qR⟩⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_sigma,
    Finset.sum_eq_single p₂ (fun _ _ hp ↦ Finset.sum_eq_zero fun _ _ ↦ by
      simp [whBlockDiag, hp]) (absurd (Finset.mem_univ _)),
    Finset.sum_eq_single p₁ (fun _ _ hp ↦ Finset.sum_eq_zero fun _ _ ↦ by
      simp [whBlockDiag, Ne.symm hp])
        (absurd (Finset.mem_univ _)), Fintype.sum_sigma, Fintype.sum_sigma]
  simp only [whBlockDiag, ↓reduceDIte, Fintype.sum_prod_type, whFiberDiag, multiBlockFBlock]
  rw [Finset.sum_eq_single d₁ (fun _ _ hd ↦ by simp [Ne.symm hd]) (absurd (Finset.mem_univ _)),
    Finset.sum_eq_single d₁ (fun _ _ hd ↦ by simp [Ne.symm hd]) (absurd (Finset.mem_univ _))]
  simp only [↓reduceDIte]
  by_cases hd : d₁ = d₂
  · subst hd; simp only [↓reduceDIte]
    rw [Finset.sum_eq_single l₂ (fun _ _ hl ↦ by simp [hl]) (absurd (Finset.mem_univ _)),
      Finset.sum_eq_single l₁ (fun _ _ hl ↦ by simp [Ne.symm hl]) (absurd (Finset.mem_univ _)),
      Finset.sum_eq_single qL (fun _ _ hq ↦ by simp [Ne.symm hq]) (absurd (Finset.mem_univ _)),
      Finset.sum_eq_single qR (fun _ _ hq ↦ by simp [hq])
        (absurd (Finset.mem_univ _))]; simp [mul_comm]
  · simp [hd]

end CoprodFactorization

namespace MultiBlockWeakHopfData

variable {r s : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}
  {e : Fin r} {dual : Fin r → Fin r} {F : FusionFSymbols Nf}
  {L : MultiBlockLSymbols Nf M} {K : MultiBlockLSymbolInv Nf M}

/-- Full weak-Hopf coproduct `Δ_H : H → H ⊗ H` on `MultiBlockWeakHopfAlg M`. -/
def coprod (_hd : MultiBlockWeakHopfData Nf M e dual F L K) (X : MultiBlockWeakHopfAlg M) :
    MultiBlockWeakHopfPairAlg M :=
  fun a b p q ↦
    if h1 : p.1.1 = p.2.2.1 then
      if h2 : q.1.1 = q.2.2.1 then
        ∑ f : Fin r, ∑ μ : Fin (Nf a b f),
          ∑ l₁ : Fin (M f p.2.1 p.1.2.1), ∑ l₂ : Fin (M f q.2.1 q.1.2.1),
            L a b p.2.1 p.1.2.1 ⟨p.1.1, p.1.2.2, h1 ▸ p.2.2.2⟩ ⟨f, l₁, μ⟩ *
              X f ⟨p.2.1, p.1.2.1, l₁⟩ ⟨q.2.1, q.1.2.1, l₂⟩ *
              K a b q.2.1 q.1.2.1 ⟨f, l₂, μ⟩ ⟨q.1.1, q.1.2.2, h2 ▸ q.2.2.2⟩
      else 0
    else 0

private theorem coprod_eq_matrix_prod (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (X : MultiBlockWeakHopfAlg M) (a b : Fin r) :
    hd.coprod X a b =
      whEmbSeq (M := M) a b *ₘ
        ((whBlockDiag (fun p : Fin s × Fin s ↦ L a b p.1 p.2) *ₘ
          whFiberDiag (α := fun (p : Fin s × Fin s) f ↦ Fin (M f p.1 p.2))
            (β := fun f ↦ Fin (Nf a b f)) (whPairToAlg X)) *ₘ
          whBlockDiag (fun p : Fin s × Fin s ↦ K a b p.1 p.2)) *ₘ
        whProjSeq (M := M) a b := by
  let A := (whBlockDiag (fun p : Fin s × Fin s ↦ L a b p.1 p.2) *ₘ
    whFiberDiag (α := fun (p : Fin s × Fin s) f ↦ Fin (M f p.1 p.2))
      (β := fun f ↦ Fin (Nf a b f)) (whPairToAlg X)) *ₘ
    whBlockDiag (fun p : Fin s × Fin s ↦ K a b p.1 p.2)
  ext ⟨⟨z₁, y₁, i₁⟩, ⟨x₁, z₁', j₁⟩⟩ ⟨⟨z₂, y₂, i₂⟩, ⟨x₂, z₂', j₂⟩⟩
  change hd.coprod X a b _ _ = (whEmbSeq (M := M) a b *ₘ A *ₘ whProjSeq (M := M) a b) _ _
  rw [Matrix.mul_apply]; simp only [Matrix.mul_apply, whEmbSeq, whProjSeq, coprod]
  by_cases h1 : z₁ = z₁'
  · subst h1; by_cases h2 : z₂ = z₂'
    · subst h2; simp only [↓reduceDIte]
      rw [Finset.sum_eq_single (⟨(x₂, y₂), ⟨z₂, i₂, j₂⟩⟩ : (p : Fin s × Fin s) ×
            SequentialActionMultiplicity M a b p.1 p.2) (fun u _ hu ↦ by
            have hne : whPairIdxOfSeq a b u ≠ (⟨z₂, y₂, i₂⟩, ⟨x₂, z₂, j₂⟩) :=
              fun h ↦ hu (whPairIdxOfSeq_injective a b h)
            simp [hne]) (absurd (Finset.mem_univ _)),
        Finset.sum_eq_single (⟨(x₁, y₁), ⟨z₁, i₁, j₁⟩⟩ : (p : Fin s × Fin s) ×
            SequentialActionMultiplicity M a b p.1 p.2) (fun u _ hu ↦ by
            have hne : (⟨z₁, y₁, i₁⟩, ⟨x₁, z₁, j₁⟩) ≠ whPairIdxOfSeq a b u :=
              fun h ↦ hu (whPairIdxOfSeq_injective a b h.symm)
            simp [hne]) (absurd (Finset.mem_univ _))]
      simp only [whPairIdxOfSeq, ↓reduceIte, one_mul, mul_one]
      exact (whBlockDiag_mul_fiberDiag_mul_blockDiag (fun p : Fin s × Fin s ↦ L a b p.1 p.2)
        (whPairToAlg X) (fun p : Fin s × Fin s ↦ K a b p.1 p.2)
        (x₁, y₁) (x₂, y₂) ⟨z₁, i₁, j₁⟩ ⟨z₂, i₂, j₂⟩).symm
    · simp only [h2, ↓reduceDIte]
      exact (Finset.sum_eq_zero fun u _ ↦ by
        simp [(whPairIdxOfSeq_ne_of_ne a b z₂ y₂ x₂ z₂' i₂ j₂ h2 u).symm]).symm
  · simp only [h1, ↓reduceDIte]
    exact (Finset.sum_eq_zero fun _ _ ↦ mul_eq_zero_of_left (Finset.sum_eq_zero fun u _ ↦ by
      simp [whPairIdxOfSeq_ne_of_ne a b z₁ y₁ x₁ z₁' i₁ j₁ h1 u]) _).symm

/-- The coproduct vanishes unless the left middle blocks agree. -/
private theorem coprod_of_left_ne (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (X : MultiBlockWeakHopfAlg M) {a b : Fin r}
    {p q : MultiBlockWeakHopfIdx M a × MultiBlockWeakHopfIdx M b} (h : p.1.1 ≠ p.2.2.1) :
    hd.coprod X a b p q = 0 :=
  dite_eq_right h

/-- The coproduct vanishes unless the right middle blocks agree. -/
private theorem coprod_of_right_ne (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (X : MultiBlockWeakHopfAlg M) {a b : Fin r}
    {p q : MultiBlockWeakHopfIdx M a × MultiBlockWeakHopfIdx M b} (h : q.1.1 ≠ q.2.2.1) :
    hd.coprod X a b p q = 0 := by
  unfold coprod
  split_ifs <;> rfl

/-- Structure coefficients `c^X_{p,q}` of `coprod` in the matrix-unit basis. -/
def coprodCoeff (hd : MultiBlockWeakHopfData Nf M e dual F L K) (X : MultiBlockWeakHopfAlg M)
    (p q : MultiBlockWeakHopfBasisIdx M) : ℂ :=
  hd.coprod X p.1 q.1 (p.2.1, q.2.1) (p.2.2, q.2.2)

private theorem coprodCoeff_of_left_ne (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (X : MultiBlockWeakHopfAlg M) {p q : MultiBlockWeakHopfBasisIdx M}
    (h : p.2.1.1 ≠ q.2.1.2.1) : hd.coprodCoeff X p q = 0 :=
  hd.coprod_of_left_ne X h

private theorem coprodCoeff_of_right_ne (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (X : MultiBlockWeakHopfAlg M) {p q : MultiBlockWeakHopfBasisIdx M}
    (h : p.2.2.1 ≠ q.2.2.2.1) : hd.coprodCoeff X p q = 0 :=
  hd.coprod_of_right_ne X h

theorem coprod_eq_sum_kron (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (X : MultiBlockWeakHopfAlg M) (a b : Fin r) :
    hd.coprod X a b = ∑ p, ∑ q, hd.coprodCoeff X p q •
      mbWeakHopfKron (mbWeakHopfUnit p) (mbWeakHopfUnit q) a b := by
  ext ⟨p₁, q₁⟩ ⟨p₂, q₂⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mbWeakHopfKron,
    mbWeakHopfUnit_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (⟨a, p₁, p₂⟩ : MultiBlockWeakHopfBasisIdx M)
    (fun p _ hp ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hp]) (absurd (Finset.mem_univ _))]
  simp only [↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ, coprodCoeff]

theorem coprod_add (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (X Y : MultiBlockWeakHopfAlg M) : hd.coprod (X + Y) = hd.coprod X + hd.coprod Y := by
  funext a b; ext p q
  change _ = hd.coprod X a b p q + hd.coprod Y a b p q
  by_cases h1 : p.1.1 = p.2.2.1
  · by_cases h2 : q.1.1 = q.2.2.1
    · simp only [coprod, h1, h2, ↓reduceDIte, Pi.add_apply, Matrix.add_apply, mul_add, add_mul,
        Finset.sum_add_distrib]
    · simp only [hd.coprod_of_right_ne _ h2, add_zero]
  · simp only [hd.coprod_of_left_ne _ h1, add_zero]

theorem coprod_smul (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (α : ℂ) (X : MultiBlockWeakHopfAlg M) : hd.coprod (α • X) = α • hd.coprod X := by
  funext a b; ext p q
  change _ = α * hd.coprod X a b p q
  by_cases h1 : p.1.1 = p.2.2.1
  · by_cases h2 : q.1.1 = q.2.2.1
    · simp only [coprod, h1, h2, ↓reduceDIte, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    · simp only [hd.coprod_of_right_ne _ h2, mul_zero]
  · simp only [hd.coprod_of_left_ne _ h1, mul_zero]

theorem coprodCoeff_eq_sum (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (X : MultiBlockWeakHopfAlg M) (p q : MultiBlockWeakHopfBasisIdx M) :
    hd.coprodCoeff X p q =
      ∑ u, mbWeakHopfDual u X * hd.coprodCoeff (mbWeakHopfUnit u) p q := by
  let g : MultiBlockWeakHopfAlg M →ₗ[ℂ] ℂ :=
    { toFun X := hd.coprodCoeff X p q
      map_add' X Y := congrFun (congrFun (congrFun (congrFun (hd.coprod_add X Y) p.1) q.1)
        (p.2.1, q.2.1)) (p.2.2, q.2.2)
      map_smul' α X := congrFun (congrFun (congrFun (congrFun (hd.coprod_smul α X) p.1) q.1)
        (p.2.1, q.2.1)) (p.2.2, q.2.2) }
  calc hd.coprodCoeff X p q = g (∑ u, mbWeakHopfDual u X • mbWeakHopfUnit u) :=
        congrArg g (mbWeakHopfAlg_eq_sum_unit X)
    _ = _ := (map_sum g _ _).trans (Finset.sum_congr rfl fun u _ ↦ map_smul g _ _)

/-- **Multiplicativity** `Δ_H(X * Y) = Δ_H(X) * Δ_H(Y)` of the weak-Hopf coproduct. -/
theorem coprod_mul (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (X Y : MultiBlockWeakHopfAlg M) (a b : Fin r) :
    hd.coprod (X * Y) a b = hd.coprod X a b * hd.coprod Y a b := by
  rw [hd.coprod_eq_matrix_prod, hd.coprod_eq_matrix_prod, hd.coprod_eq_matrix_prod]
  have hKL : whBlockDiag (fun p : Fin s × Fin s ↦ K a b p.1 p.2) *ₘ
      whBlockDiag (fun p : Fin s × Fin s ↦ L a b p.1 p.2) = 1 :=
    (whBlockDiag_mul _ _).trans (by simp only [hd.hKL]; exact whBlockDiag_one)
  have hD : whFiberDiag (α := fun (p : Fin s × Fin s) f ↦ Fin (M f p.1 p.2))
        (β := fun f ↦ Fin (Nf a b f)) (whPairToAlg (X * Y)) =
      whFiberDiag (α := fun (p : Fin s × Fin s) f ↦ Fin (M f p.1 p.2))
        (β := fun f ↦ Fin (Nf a b f)) (whPairToAlg X) *ₘ
      whFiberDiag (α := fun (p : Fin s × Fin s) f ↦ Fin (M f p.1 p.2))
        (β := fun f ↦ Fin (Nf a b f)) (whPairToAlg Y) := by
    rw [← whFiberDiag_mul]; congr 1; funext f; exact whPairToAlg_mul X Y f
  calc _ = whEmbSeq (M := M) a b *ₘ (whBlockDiag (fun p : Fin s × Fin s ↦ L a b p.1 p.2) *ₘ
          (whFiberDiag (β := fun f ↦ Fin (Nf a b f)) (whPairToAlg X) *ₘ
            ((whBlockDiag (fun p : Fin s × Fin s ↦ K a b p.1 p.2) *ₘ
              ((whProjSeq (M := M) a b *ₘ whEmbSeq (M := M) a b) *ₘ
                whBlockDiag (fun p : Fin s × Fin s ↦ L a b p.1 p.2))) *ₘ
              whFiberDiag (β := fun f ↦ Fin (Nf a b f)) (whPairToAlg Y))) *ₘ
          whBlockDiag (fun p : Fin s × Fin s ↦ K a b p.1 p.2)) *ₘ whProjSeq (M := M) a b := by
        rw [whProjSeq_mul_embSeq, Matrix.one_mul, hKL, Matrix.one_mul, ← hD]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- **Unit idempotent** `Δ_H(1) = ∑_x P_x^{src} ⊗ P_x^{tgt}`. -/
theorem coprod_one (hd : MultiBlockWeakHopfData Nf M e dual F L K) (a b : Fin r) :
    hd.coprod 1 a b = ∑ x : Fin s,
      mbWeakHopfKron (mbWeakHopfSrcProj M x) (mbWeakHopfTgtProj M x) a b := by
  rw [hd.coprod_eq_matrix_prod]
  have hLK : whBlockDiag (fun p : Fin s × Fin s ↦ L a b p.1 p.2) *ₘ
      whBlockDiag (fun p : Fin s × Fin s ↦ K a b p.1 p.2) = 1 :=
    (whBlockDiag_mul _ _).trans (by simp only [hd.hLK]; exact whBlockDiag_one)
  have hD1 : whFiberDiag (α := fun (p : Fin s × Fin s) f ↦ Fin (M f p.1 p.2))
      (β := fun f ↦ Fin (Nf a b f)) (whPairToAlg (M := M) 1) = 1 := by
    rw [show whPairToAlg (M := M) 1 = fun _ ↦ 1 from funext whPairToAlg_one]; exact whFiberDiag_one
  rw [hD1, Matrix.mul_one, hLK, Matrix.mul_one, whEmbSeq_mul_projSeq]

private theorem coprod_unit_apply (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    {a₁ b₁ v : Fin r} {u₁ u₂ : MultiBlockWeakHopfIdx M v}
    {r₁ r₂ : MultiBlockWeakHopfIdx M a₁} {s₁ s₂ : MultiBlockWeakHopfIdx M b₁}
    (h1 : r₁.1 = s₁.2.1) (h2 : r₂.1 = s₂.2.1) :
    hd.coprod (mbWeakHopfUnit ⟨v, u₁, u₂⟩) a₁ b₁ (r₁, s₁) (r₂, s₂) =
      if hu : u₁.1 = s₁.1 ∧ u₁.2.1 = r₁.2.1 ∧ u₂.1 = s₂.1 ∧ u₂.2.1 = r₂.2.1 then
        ∑ η : Fin (Nf a₁ b₁ v),
          L a₁ b₁ s₁.1 r₁.2.1 ⟨r₁.1, r₁.2.2, h1 ▸ s₁.2.2⟩ ⟨v, hu.1 ▸ hu.2.1 ▸ u₁.2.2, η⟩ *
          K a₁ b₁ s₂.1 r₂.2.1 ⟨v, hu.2.2.1 ▸ hu.2.2.2 ▸ u₂.2.2, η⟩ ⟨r₂.1, r₂.2.2, h2 ▸ s₂.2.2⟩
      else 0 := by
  rcases u₁ with ⟨a', b', n₁⟩; rcases u₂ with ⟨c', d', n₂⟩
  simp only [coprod, h1, h2, ↓reduceDIte]
  rw [Finset.sum_eq_single v (fun f _ hf ↦ Finset.sum_eq_zero fun _ _ ↦
    Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
      simp [mbWeakHopfUnit_apply, Ne.symm hf]) (absurd (Finset.mem_univ _))]
  by_cases hu : a' = s₁.1 ∧ b' = r₁.2.1 ∧ c' = s₂.1 ∧ d' = r₂.2.1
  · rcases hu with ⟨rfl, rfl, rfl, rfl⟩; simp only [and_self, ↓reduceDIte]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    rw [Finset.sum_eq_single n₁ (fun l₁ _ hl ↦ Finset.sum_eq_zero fun _ _ ↦ by
          simp [mbWeakHopfUnit_apply, Ne.symm hl]) (absurd (Finset.mem_univ _)),
      Finset.sum_eq_single n₂ (fun l₂ _ hl ↦ by
          simp [mbWeakHopfUnit_apply, Ne.symm hl]) (absurd (Finset.mem_univ _))]
    simp [mbWeakHopfUnit_apply]
  · simp only [hu, ↓reduceDIte]
    refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun l₁ _ ↦
      Finset.sum_eq_zero fun l₂ _ ↦ ?_
    have hne : (⟨v, ⟨a', b', n₁⟩, ⟨c', d', n₂⟩⟩ : MultiBlockWeakHopfBasisIdx M) ≠
        ⟨v, ⟨s₁.1, r₁.2.1, l₁⟩, ⟨s₂.1, r₂.2.1, l₂⟩⟩ := fun h ↦ hu <| by
      have h' := Prod.mk.inj (eq_of_heq (Sigma.mk.inj h).2)
      exact ⟨congrArg Sigma.fst h'.1, congrArg (fun u ↦ u.2.1) h'.1,
        congrArg Sigma.fst h'.2, congrArg (fun u ↦ u.2.1) h'.2⟩
    simp [mbWeakHopfUnit_apply, hne]

private theorem sum_pull2_5 {α₁ α₂ δ κ : Type} {β γ ε : κ → Type}
    [Fintype α₁] [Fintype α₂] [Fintype δ] [Fintype κ]
    [∀ d, Fintype (β d)] [∀ d, Fintype (γ d)] [∀ d, Fintype (ε d)]
    (g : α₁ → α₂ → δ → (d : κ) → β d → γ d → ε d → ℂ) :
    (∑ n₁, ∑ n₂, ∑ η, ∑ d, ∑ χ, ∑ l₁, ∑ l₂, g n₁ n₂ η d χ l₁ l₂) =
      ∑ d, ∑ η, ∑ χ, ∑ l₁, ∑ l₂, ∑ n₁, ∑ n₂, g n₁ n₂ η d χ l₁ l₂ := by
  have h1 : ∀ n₁ n₂, (∑ η, ∑ d, ∑ χ, ∑ l₁, ∑ l₂, g n₁ n₂ η d χ l₁ l₂) =
      ∑ d, ∑ η, ∑ χ, ∑ l₁, ∑ l₂, g n₁ n₂ η d χ l₁ l₂ := fun _ _ ↦ Finset.sum_comm
  simp_rw [h1]
  have h2 : ∀ n₁, (∑ n₂, ∑ d, ∑ η, ∑ χ, ∑ l₁, ∑ l₂, g n₁ n₂ η d χ l₁ l₂) =
      ∑ d, ∑ η, ∑ χ, ∑ l₁, ∑ l₂, ∑ n₂, g n₁ n₂ η d χ l₁ l₂ := fun _ ↦
    Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
          (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm))))
  simp_rw [h2]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm))))

private theorem coprodCoeff_coassoc_lhs (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (X : MultiBlockWeakHopfAlg M) (a b c : Fin r) (x₁ y₁ z₁ w₁ x₂ y₂ z₂ w₂ : Fin s)
    (i₁ : Fin (M a z₁ y₁)) (j₁ : Fin (M b w₁ z₁)) (k₁ : Fin (M c x₁ w₁))
    (i₂ : Fin (M a z₂ y₂)) (j₂ : Fin (M b w₂ z₂)) (k₂ : Fin (M c x₂ w₂)) :
    (∑ u, hd.coprodCoeff X u ⟨c, ⟨x₁, w₁, k₁⟩, ⟨x₂, w₂, k₂⟩⟩ *
        hd.coprodCoeff (mbWeakHopfUnit u) ⟨a, ⟨z₁, y₁, i₁⟩, ⟨z₂, y₂, i₂⟩⟩
          ⟨b, ⟨w₁, z₁, j₁⟩, ⟨w₂, z₂, j₂⟩⟩) =
      ∑ d, ∑ qL : FusionLeftMultiplicity Nf a b c d, ∑ l₁ : Fin (M d x₁ y₁),
        ∑ l₂ : Fin (M d x₂ y₂),
          multiBlockLeftCompose L a b c x₁ y₁ ⟨z₁, w₁, i₁, j₁, k₁⟩ ⟨d, l₁, qL⟩ *
            whPairToAlg X d ⟨(x₁, y₁), l₁⟩ ⟨(x₂, y₂), l₂⟩ *
            multiBlockLeftComposeInv K a b c x₂ y₂ ⟨d, l₂, qL⟩ ⟨z₂, w₂, i₂, j₂, k₂⟩ := by
  have hcol : ∀ v : Fin r,
      (∑ a₁, ∑ b₁, ∑ n₁ : Fin (M v a₁ b₁), ∑ a₂, ∑ b₂, ∑ n₂ : Fin (M v a₂ b₂),
        hd.coprod X v c (⟨a₁, b₁, n₁⟩, ⟨x₁, w₁, k₁⟩) (⟨a₂, b₂, n₂⟩, ⟨x₂, w₂, k₂⟩) *
        if hu : a₁ = w₁ ∧ b₁ = y₁ ∧ a₂ = w₂ ∧ b₂ = y₂ then
          ∑ η, L a b w₁ y₁ ⟨z₁, i₁, j₁⟩ ⟨v, hu.1 ▸ hu.2.1 ▸ n₁, η⟩ *
            K a b w₂ y₂ ⟨v, hu.2.2.1 ▸ hu.2.2.2 ▸ n₂, η⟩ ⟨z₂, i₂, j₂⟩ else 0) =
      ∑ d, ∑ η : Fin (Nf a b v), ∑ χ : Fin (Nf v c d),
        ∑ l₁ : Fin (M d x₁ y₁), ∑ l₂ : Fin (M d x₂ y₂),
          (∑ n₁, L a b w₁ y₁ ⟨z₁, i₁, j₁⟩ ⟨v, n₁, η⟩ * L v c x₁ y₁ ⟨w₁, n₁, k₁⟩ ⟨d, l₁, χ⟩) *
          X d ⟨x₁, y₁, l₁⟩ ⟨x₂, y₂, l₂⟩ *
          (∑ n₂, K v c x₂ y₂ ⟨d, l₂, χ⟩ ⟨w₂, n₂, k₂⟩ * K a b w₂ y₂ ⟨v, n₂, η⟩ ⟨z₂, i₂, j₂⟩) := by
    intro v
    rw [Finset.sum_eq_single w₁ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
            Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [h])
              (absurd (Finset.mem_univ _)),
      Finset.sum_eq_single y₁ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
            Finset.sum_eq_zero fun _ _ ↦ by simp [h]) (absurd (Finset.mem_univ _))]
    have h2 : ∀ n₁ : Fin (M v w₁ y₁),
        (∑ a₂, ∑ b₂, ∑ n₂ : Fin (M v a₂ b₂),
          hd.coprod X v c (⟨w₁, y₁, n₁⟩, ⟨x₁, w₁, k₁⟩) (⟨a₂, b₂, n₂⟩, ⟨x₂, w₂, k₂⟩) *
          if hu : w₁ = w₁ ∧ y₁ = y₁ ∧ a₂ = w₂ ∧ b₂ = y₂ then
            ∑ η, L a b w₁ y₁ ⟨z₁, i₁, j₁⟩ ⟨v, hu.1 ▸ hu.2.1 ▸ n₁, η⟩ *
              K a b w₂ y₂ ⟨v, hu.2.2.1 ▸ hu.2.2.2 ▸ n₂, η⟩ ⟨z₂, i₂, j₂⟩ else 0) =
        ∑ n₂ : Fin (M v w₂ y₂), ∑ η : Fin (Nf a b v), ∑ d, ∑ χ, ∑ l₁, ∑ l₂,
          L a b w₁ y₁ ⟨z₁, i₁, j₁⟩ ⟨v, n₁, η⟩ * L v c x₁ y₁ ⟨w₁, n₁, k₁⟩ ⟨d, l₁, χ⟩ *
            X d ⟨x₁, y₁, l₁⟩ ⟨x₂, y₂, l₂⟩ *
            (K v c x₂ y₂ ⟨d, l₂, χ⟩ ⟨w₂, n₂, k₂⟩ * K a b w₂ y₂ ⟨v, n₂, η⟩ ⟨z₂, i₂, j₂⟩) := by
      intro n₁
      rw [Finset.sum_eq_single w₂ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
            Finset.sum_eq_zero fun _ _ ↦ by simp [h]) (absurd (Finset.mem_univ _)),
        Finset.sum_eq_single y₂ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [h])
          (absurd (Finset.mem_univ _))]
      refine Finset.sum_congr rfl fun n₂ _ ↦ ?_
      simp only [and_self, ↓reduceDIte, coprod, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring
    refine (Finset.sum_congr rfl fun n₁ _ ↦ h2 n₁).trans ?_
    rw [sum_pull2_5]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ ?_
    simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Fintype.sum_sigma]
  refine ((Finset.sum_congr rfl fun v _ ↦ Eq.trans ?_ (hcol v)).trans Finset.sum_comm).trans ?_
  · simp only [Fintype.sum_prod_type, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          congrArg _ (hd.coprod_unit_apply (r₁ := ⟨z₁, y₁, i₁⟩) (r₂ := ⟨z₂, y₂, i₂⟩)
            (s₁ := ⟨w₁, z₁, j₁⟩) (s₂ := ⟨w₂, z₂, j₂⟩) rfl rfl)
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type, multiBlockLeftCompose,
    multiBlockLeftComposeInv, whPairToAlg]

private theorem coprodCoeff_coassoc_rhs (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (X : MultiBlockWeakHopfAlg M) (a b c : Fin r) (x₁ y₁ z₁ w₁ x₂ y₂ z₂ w₂ : Fin s)
    (i₁ : Fin (M a z₁ y₁)) (j₁ : Fin (M b w₁ z₁)) (k₁ : Fin (M c x₁ w₁))
    (i₂ : Fin (M a z₂ y₂)) (j₂ : Fin (M b w₂ z₂)) (k₂ : Fin (M c x₂ w₂)) :
    (∑ v, hd.coprodCoeff X ⟨a, ⟨z₁, y₁, i₁⟩, ⟨z₂, y₂, i₂⟩⟩ v *
        hd.coprodCoeff (mbWeakHopfUnit v) ⟨b, ⟨w₁, z₁, j₁⟩, ⟨w₂, z₂, j₂⟩⟩
          ⟨c, ⟨x₁, w₁, k₁⟩, ⟨x₂, w₂, k₂⟩⟩) =
      ∑ d, ∑ qR : FusionRightMultiplicity Nf a b c d, ∑ l₁ : Fin (M d x₁ y₁),
        ∑ l₂ : Fin (M d x₂ y₂),
          multiBlockRightCompose L a b c x₁ y₁ ⟨z₁, w₁, i₁, j₁, k₁⟩ ⟨d, l₁, qR⟩ *
            whPairToAlg X d ⟨(x₁, y₁), l₁⟩ ⟨(x₂, y₂), l₂⟩ *
            multiBlockRightComposeInv K a b c x₂ y₂ ⟨d, l₂, qR⟩ ⟨z₂, w₂, i₂, j₂, k₂⟩ := by
  have hcol : ∀ f : Fin r,
      (∑ a₁, ∑ b₁, ∑ m₁ : Fin (M f a₁ b₁), ∑ a₂, ∑ b₂, ∑ m₂ : Fin (M f a₂ b₂),
        hd.coprod X a f (⟨z₁, y₁, i₁⟩, ⟨a₁, b₁, m₁⟩) (⟨z₂, y₂, i₂⟩, ⟨a₂, b₂, m₂⟩) *
        if hu : a₁ = x₁ ∧ b₁ = z₁ ∧ a₂ = x₂ ∧ b₂ = z₂ then
          ∑ μ, L b c x₁ z₁ ⟨w₁, j₁, k₁⟩ ⟨f, hu.1 ▸ hu.2.1 ▸ m₁, μ⟩ *
            K b c x₂ z₂ ⟨f, hu.2.2.1 ▸ hu.2.2.2 ▸ m₂, μ⟩ ⟨w₂, j₂, k₂⟩ else 0) =
      ∑ d, ∑ μ : Fin (Nf b c f), ∑ ν : Fin (Nf a f d),
        ∑ l₁ : Fin (M d x₁ y₁), ∑ l₂ : Fin (M d x₂ y₂),
          (∑ m₁, L b c x₁ z₁ ⟨w₁, j₁, k₁⟩ ⟨f, m₁, μ⟩ * L a f x₁ y₁ ⟨z₁, i₁, m₁⟩ ⟨d, l₁, ν⟩) *
          X d ⟨x₁, y₁, l₁⟩ ⟨x₂, y₂, l₂⟩ *
          (∑ m₂, K a f x₂ y₂ ⟨d, l₂, ν⟩ ⟨z₂, i₂, m₂⟩ * K b c x₂ z₂ ⟨f, m₂, μ⟩ ⟨w₂, j₂, k₂⟩) := by
    intro f
    rw [Finset.sum_eq_single x₁ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
            Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [h])
              (absurd (Finset.mem_univ _)),
      Finset.sum_eq_single z₁ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
            Finset.sum_eq_zero fun _ _ ↦ by simp [h]) (absurd (Finset.mem_univ _))]
    have h2 : ∀ m₁ : Fin (M f x₁ z₁),
        (∑ a₂, ∑ b₂, ∑ m₂ : Fin (M f a₂ b₂),
          hd.coprod X a f (⟨z₁, y₁, i₁⟩, ⟨x₁, z₁, m₁⟩) (⟨z₂, y₂, i₂⟩, ⟨a₂, b₂, m₂⟩) *
          if hu : x₁ = x₁ ∧ z₁ = z₁ ∧ a₂ = x₂ ∧ b₂ = z₂ then
            ∑ μ, L b c x₁ z₁ ⟨w₁, j₁, k₁⟩ ⟨f, hu.1 ▸ hu.2.1 ▸ m₁, μ⟩ *
              K b c x₂ z₂ ⟨f, hu.2.2.1 ▸ hu.2.2.2 ▸ m₂, μ⟩ ⟨w₂, j₂, k₂⟩ else 0) =
        ∑ m₂ : Fin (M f x₂ z₂), ∑ μ : Fin (Nf b c f), ∑ d, ∑ ν, ∑ l₁, ∑ l₂,
          L b c x₁ z₁ ⟨w₁, j₁, k₁⟩ ⟨f, m₁, μ⟩ * L a f x₁ y₁ ⟨z₁, i₁, m₁⟩ ⟨d, l₁, ν⟩ *
            X d ⟨x₁, y₁, l₁⟩ ⟨x₂, y₂, l₂⟩ *
            (K a f x₂ y₂ ⟨d, l₂, ν⟩ ⟨z₂, i₂, m₂⟩ * K b c x₂ z₂ ⟨f, m₂, μ⟩ ⟨w₂, j₂, k₂⟩) := by
      intro m₁
      rw [Finset.sum_eq_single x₂ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
            Finset.sum_eq_zero fun _ _ ↦ by simp [h]) (absurd (Finset.mem_univ _)),
        Finset.sum_eq_single z₂ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [h])
          (absurd (Finset.mem_univ _))]
      refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
      simp only [and_self, ↓reduceDIte, coprod, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring
    refine (Finset.sum_congr rfl fun m₁ _ ↦ h2 m₁).trans ?_
    rw [sum_pull2_5]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ ?_
    simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Fintype.sum_sigma]
  refine ((Finset.sum_congr rfl fun v _ ↦ Eq.trans ?_ (hcol v)).trans Finset.sum_comm).trans ?_
  · simp only [Fintype.sum_prod_type, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          congrArg _ (hd.coprod_unit_apply (r₁ := ⟨w₁, z₁, j₁⟩) (r₂ := ⟨w₂, z₂, j₂⟩)
            (s₁ := ⟨x₁, w₁, k₁⟩) (s₂ := ⟨x₂, w₂, k₂⟩) rfl rfl)
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type, multiBlockRightCompose,
    multiBlockRightComposeInv, whPairToAlg]

/-- **Coassociativity** of the weak-Hopf coproduct in the matrix-unit basis. -/
theorem coprodCoeff_coassoc (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (X : MultiBlockWeakHopfAlg M) (p q w : MultiBlockWeakHopfBasisIdx M) :
    (∑ u, hd.coprodCoeff X u w * hd.coprodCoeff (mbWeakHopfUnit u) p q) =
      ∑ v, hd.coprodCoeff X p v * hd.coprodCoeff (mbWeakHopfUnit v) q w := by
  classical
  rcases p with ⟨a, ⟨z₁, y₁, i₁⟩, ⟨z₂, y₂, i₂⟩⟩
  rcases q with ⟨b, ⟨w₁, z₁', j₁⟩, ⟨w₂, z₂', j₂⟩⟩
  rcases w with ⟨c, ⟨x₁, w₁', k₁⟩, ⟨x₂, w₂', k₂⟩⟩
  by_cases hz₁ : z₁ = z₁'
  · subst hz₁; by_cases hz₂ : z₂ = z₂'
    · subst hz₂; by_cases hw₁ : w₁ = w₁'
      · subst hw₁; by_cases hw₂ : w₂ = w₂'
        · subst hw₂
          let _ : ∀ p : Fin s × Fin s, DecidableEq (MultiBlockTripleSeqIdx M a b c p.1 p.2) :=
            fun _ ↦ Sigma.instDecidableEqSigma
          let LC := whBlockDiag (fun p : Fin s × Fin s ↦ multiBlockLeftCompose L a b c p.1 p.2)
          let LCI := whBlockDiag (fun p : Fin s × Fin s ↦ multiBlockLeftComposeInv K a b c p.1 p.2)
          let RC := whBlockDiag (fun p : Fin s × Fin s ↦ multiBlockRightCompose L a b c p.1 p.2)
          let RCI := whBlockDiag (fun p : Fin s × Fin s ↦ multiBlockRightComposeInv K a b c p.1 p.2)
          let FB := whBlockDiag (fun p : Fin s × Fin s ↦ multiBlockFBlock (M := M) F a b c p.1 p.2)
          let LD := whFiberDiag (α := fun (p : Fin s × Fin s) d ↦ Fin (M d p.1 p.2))
            (β := fun d ↦ FusionLeftMultiplicity Nf a b c d) (whPairToAlg X)
          let RD := whFiberDiag (α := fun (p : Fin s × Fin s) d ↦ Fin (M d p.1 p.2))
            (β := fun d ↦ FusionRightMultiplicity Nf a b c d) (whPairToAlg X)
          have hP : LC *ₘ FB = RC := (whBlockDiag_mul _ _).trans (congrArg whBlockDiag
            (funext fun p ↦ (multiBlockCoupledPentagon_iff_leftCompose_mul_fBlock F L).mp hd.hPent
              a b c p.1 p.2))
          have hLCI : LCI *ₘ LC = 1 := (whBlockDiag_mul _ _).trans
            (by simp only [multiBlockLeftCompose_inv_mul hd.hKL]; exact whBlockDiag_one)
          have hRCI : RC *ₘ RCI = 1 := (whBlockDiag_mul _ _).trans (by
            have h1 : (fun p : Fin s × Fin s ↦ multiBlockRightCompose L a b c p.1 p.2 *ₘ
                multiBlockRightComposeInv K a b c p.1 p.2) = fun _ ↦ 1 :=
              funext fun p ↦ multiBlockRightCompose_mul_inv hd.hLK a b c p.1 p.2
            rw [h1]; exact whBlockDiag_one)
          have hMat : (LC *ₘ LD) *ₘ LCI = (RC *ₘ RD) *ₘ RCI := by
            have h1 : (LC *ₘ LD) *ₘ LCI *ₘ RC = RC *ₘ RD := by
              rw [← hP, Matrix.mul_assoc (LC *ₘ LD), ← Matrix.mul_assoc LCI, hLCI, Matrix.one_mul,
                Matrix.mul_assoc, whLeftDiag_mul_fBlock F X a b c, ← Matrix.mul_assoc]
            rw [← Matrix.mul_one ((LC *ₘ LD) *ₘ LCI), ← hRCI, ← Matrix.mul_assoc, h1]
          have hMatEntry := congrFun (congrFun hMat ⟨(x₁, y₁), ⟨z₁, w₁, i₁, j₁, k₁⟩⟩)
            ⟨(x₂, y₂), ⟨z₂, w₂, i₂, j₂, k₂⟩⟩
          rw [whBlockDiag_mul_fiberDiag_mul_blockDiag, whBlockDiag_mul_fiberDiag_mul_blockDiag]
            at hMatEntry
          rw [hd.coprodCoeff_coassoc_lhs, hd.coprodCoeff_coassoc_rhs, hMatEntry]
        · rw [Finset.sum_eq_zero fun u _ ↦ ?_, Finset.sum_eq_zero fun v _ ↦
            mul_eq_zero_of_right _ (hd.coprodCoeff_of_right_ne _ hw₂)]
          rcases u with ⟨_, _, u₂⟩
          by_cases hu : u₂.1 = w₂
          · exact mul_eq_zero_of_left (hd.coprodCoeff_of_right_ne _ (hu.trans_ne hw₂)) _
          · simp only [coprodCoeff]; rw [hd.coprod_unit_apply (rfl : z₁ = z₁) (rfl : z₂ = z₂)]
            simp [hu]
      · rw [Finset.sum_eq_zero fun u _ ↦ ?_, Finset.sum_eq_zero fun v _ ↦
          mul_eq_zero_of_right _ (hd.coprodCoeff_of_left_ne _ hw₁)]
        rcases u with ⟨_, u₁, _⟩
        by_cases hu : u₁.1 = w₁
        · exact mul_eq_zero_of_left (hd.coprodCoeff_of_left_ne _ (hu.trans_ne hw₁)) _
        · simp only [coprodCoeff]; rw [hd.coprod_unit_apply (rfl : z₁ = z₁) (rfl : z₂ = z₂)]
          simp [hu]
    · rw [Finset.sum_eq_zero fun u _ ↦ mul_eq_zero_of_right _ (hd.coprodCoeff_of_right_ne _ hz₂),
        Finset.sum_eq_zero fun v _ ↦ ?_]
      rcases v with ⟨_, _, v₂⟩
      by_cases hv : v₂.2.1 = z₂'
      · exact mul_eq_zero_of_left (hd.coprodCoeff_of_right_ne _ (hv ▸ hz₂)) _
      · by_cases hw₁ : w₁ = w₁'
        · by_cases hw₂ : w₂ = w₂'
          · simp only [coprodCoeff]; rw [hd.coprod_unit_apply hw₁ hw₂]; simp [hv]
          · exact mul_eq_zero_of_right _ (hd.coprodCoeff_of_right_ne _ hw₂)
        · exact mul_eq_zero_of_right _ (hd.coprodCoeff_of_left_ne _ hw₁)
  · rw [Finset.sum_eq_zero fun u _ ↦ mul_eq_zero_of_right _ (hd.coprodCoeff_of_left_ne _ hz₁),
      Finset.sum_eq_zero fun v _ ↦ ?_]
    rcases v with ⟨_, v₁, _⟩
    by_cases hv : v₁.2.1 = z₁'
    · exact mul_eq_zero_of_left (hd.coprodCoeff_of_left_ne _ (hv ▸ hz₁)) _
    · by_cases hw₁ : w₁ = w₁'
      · by_cases hw₂ : w₂ = w₂'
        · simp only [coprodCoeff]; rw [hd.coprod_unit_apply hw₁ hw₂]; simp [hv]
        · exact mul_eq_zero_of_right _ (hd.coprodCoeff_of_right_ne _ hw₂)
      · exact mul_eq_zero_of_right _ (hd.coprodCoeff_of_left_ne _ hw₁)

/-- Left counit evaluation of `Δ_H(X)` at channel `(e, b)`. -/
theorem coprod_counit_left (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (X : MultiBlockWeakHopfAlg M) (b : Fin r) (u₁ u₂ : Fin s)
    (ie₁ : Fin (M e u₁ u₁)) (ie₂ : Fin (M e u₂ u₂))
    (q₁ q₂ : MultiBlockWeakHopfIdx M b) :
    hd.coprod X e b (⟨u₁, u₁, ie₁⟩, q₁) (⟨u₂, u₂, ie₂⟩, q₂) =
      if u₁ = q₁.2.1 ∧ u₂ = q₂.2.1 then
        hd.lam u₁ * (hd.lam u₂)⁻¹ * X b q₁ q₂ else 0 := by
  have hie : ∀ (z : Fin s) (u : Fin (M e z z)), u = ⟨0, by rw [hd.hMe]; simp⟩ := fun z u ↦
    Fin.ext (by have := u.isLt; have h1 : M e z z = 1 := (by simp [hd.hMe]); omega)
  have hμu : ∀ (v : Fin r), Fin (Nf e b v) → v = b := fun v μ ↦ by
    by_contra hne; have h0 : Nf e b v = 0 := by rw [(hd.hN.isFusionUnit b v).1]; simp [hne]
    exact absurd μ.isLt (by omega)
  have hμ0 : ∀ (μ : Fin (Nf e b b)), μ = ⟨0, by rw [hd.hN.unit_left]; simp⟩ := fun μ ↦
    Fin.ext (by have := μ.isLt; have := hd.hN.unit_left b; omega)
  rcases q₁ with ⟨x₁, y₁, j₁⟩; rcases q₂ with ⟨x₂, y₂, j₂⟩
  dsimp only [coprod]
  by_cases h1 : u₁ = y₁
  · subst h1; by_cases h2 : u₂ = y₂
    · subst h2; simp only [and_self, ↓reduceIte, ↓reduceDIte]
      rw [hie u₁ ie₁, hie u₂ ie₂, Finset.sum_eq_single b (fun f _ hf ↦ Finset.sum_eq_zero fun μ _ ↦
            (hf (hμu f μ)).elim) (absurd (Finset.mem_univ _)),
        Finset.sum_eq_single (⟨0, by rw [hd.hN.unit_left]; simp⟩ : Fin (Nf e b b))
            (fun μ _ hμ ↦ (hμ (hμ0 μ)).elim) (absurd (Finset.mem_univ _))]
      simp_rw [hd.hLL_u, hd.hKL_u]
      rw [Finset.sum_eq_single j₁ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm h])
            (absurd (Finset.mem_univ _)),
        Finset.sum_eq_single j₂ (fun _ _ h ↦ by simp [h]) (absurd (Finset.mem_univ _))]
      simp only [↓reduceIte]; field_simp [hd.hlam u₂, hd.hcL b]
    · simp [h2]
  · simp [h1]

/-- Right counit evaluation of `Δ_H(X)` at channel `(a, e)`. -/
theorem coprod_counit_right (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (X : MultiBlockWeakHopfAlg M) (a : Fin r) (p₁ p₂ : MultiBlockWeakHopfIdx M a)
    (u₁ u₂ : Fin s) (ie₁ : Fin (M e u₁ u₁)) (ie₂ : Fin (M e u₂ u₂)) :
    hd.coprod X a e (p₁, ⟨u₁, u₁, ie₁⟩) (p₂, ⟨u₂, u₂, ie₂⟩) =
      if p₁.1 = u₁ ∧ p₂.1 = u₂ then
        hd.lam u₁ * (hd.lam u₂)⁻¹ * X a p₁ p₂ else 0 := by
  have hie : ∀ (z : Fin s) (u : Fin (M e z z)), u = ⟨0, by rw [hd.hMe]; simp⟩ := fun z u ↦
    Fin.ext (by have := u.isLt; have h1 : M e z z = 1 := (by simp [hd.hMe]); omega)
  have hμu : ∀ (v : Fin r), Fin (Nf a e v) → v = a := fun v μ ↦ by
    by_contra hne; have h0 : Nf a e v = 0 := by rw [(hd.hN.isFusionUnit a v).2]; simp [hne]
    exact absurd μ.isLt (by omega)
  have hμ0 : ∀ (μ : Fin (Nf a e a)), μ = ⟨0, by rw [hd.hN.unit_right]; simp⟩ := fun μ ↦
    Fin.ext (by have := μ.isLt; have := hd.hN.unit_right a; omega)
  rcases p₁ with ⟨x₁, y₁, i₁⟩; rcases p₂ with ⟨x₂, y₂, i₂⟩
  dsimp only [coprod]
  by_cases h1 : x₁ = u₁
  · subst h1; by_cases h2 : x₂ = u₂
    · subst h2; simp only [and_self, ↓reduceIte, ↓reduceDIte]
      rw [hie x₁ ie₁, hie x₂ ie₂, Finset.sum_eq_single a (fun f _ hf ↦ Finset.sum_eq_zero fun μ _ ↦
            (hf (hμu f μ)).elim) (absurd (Finset.mem_univ _)),
        Finset.sum_eq_single (⟨0, by rw [hd.hN.unit_right]; simp⟩ : Fin (Nf a e a))
            (fun μ _ hμ ↦ (hμ (hμ0 μ)).elim) (absurd (Finset.mem_univ _))]
      simp_rw [hd.hLR_u, hd.hKR_u]
      rw [Finset.sum_eq_single i₁ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm h])
            (absurd (Finset.mem_univ _)),
        Finset.sum_eq_single i₂ (fun _ _ h ↦ by simp [h]) (absurd (Finset.mem_univ _))]
      simp only [↓reduceIte]; field_simp [hd.hlam x₂, hd.hcR a]
    · simp [h2]
  · simp [h1]

/-- Target counit scalar `l_y(X) = ∑_v (λ_v / λ_y) X_e((y, y, 0), (v, v, 0))`. -/
def counitLeftCoeff (hd : MultiBlockWeakHopfData Nf M e dual F L K) (y : Fin s)
    (X : MultiBlockWeakHopfAlg M) : ℂ :=
  ∑ v : Fin s, hd.lam v * (hd.lam y)⁻¹ *
    X e ⟨y, y, ⟨0, by rw [hd.hMe]; simp⟩⟩ ⟨v, v, ⟨0, by rw [hd.hMe]; simp⟩⟩

/-- Source counit scalar `r_x(X) = ∑_u (λ_x / λ_u) X_e((u, u, 0), (x, x, 0))`. -/
def counitRightCoeff (hd : MultiBlockWeakHopfData Nf M e dual F L K) (x : Fin s)
    (X : MultiBlockWeakHopfAlg M) : ℂ :=
  ∑ u : Fin s, hd.lam x * (hd.lam u)⁻¹ *
    X e ⟨u, u, ⟨0, by rw [hd.hMe]; simp⟩⟩ ⟨x, x, ⟨0, by rw [hd.hMe]; simp⟩⟩

/-- Target counit map `ε_L(X) = ∑_y l_y(X) P_y^{tgt}`. -/
def counitLeft (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (X : MultiBlockWeakHopfAlg M) : MultiBlockWeakHopfAlg M :=
  ∑ y : Fin s, hd.counitLeftCoeff y X • mbWeakHopfTgtProj M y

/-- Source counit map `ε_R(X) = ∑_x r_x(X) P_x^{src}`. -/
def counitRight (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (X : MultiBlockWeakHopfAlg M) : MultiBlockWeakHopfAlg M :=
  ∑ x : Fin s, hd.counitRightCoeff x X • mbWeakHopfSrcProj M x

end MultiBlockWeakHopfData
end MPSTensor.MPOSymmetry
