/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Gauging.GaussProjectorCommutation

/-!
# Wrapped `N = 2` periodic-chain Gauss-projector commutation

Analyzes the wrapped periodic chain of length `N = 2` for FBC25, Proposition `prop:comm_proj`
(`arXiv:2502.20257`, lines 3602--3655) and Seifnashri, Section 3.2 (`arXiv:2308.05151v3`,
lines 1745--1960), where the two placed Gauss projectors `P₀` and `P₁` share both gauge links.

This module establishes:
1. Exact conjugator-sum sector expansion for `Commute P₁ P₀` via `wrappedSectorBlockRightLeft`
   and `wrappedSectorBlockLeftRight`.
2. Three-site trace-closing identities giving an unconditional reduction from three-site
   commutation to `N = 2` commutation (extending every forward sufficiency result from `N ≥ 3`
   to all `N ≥ 2`), together with the exact term-by-term eight-associator identity under
   `HasThreeDefectAssociator R F`.
3. Positive minimal-dimension and small-group sharpness converses at `N = 2`: every cocycle
   associator at `d = 1` is automatically a `ℂˣ`-coboundary, and for `G = Z/2Z` or `G = Z/3Z`
   (arbitrary `d > 0`), `N = 2` commutation (un-regauged or after a normalized unitary phase
   regauging) forces the normalized associator to be a `ℂˣ`-coboundary (and pointwise `1` for
   `Z/2Z`).

Counterexamples refuting all `N ≥ 3` commuting-projector converses, the wrapped eight-associator
converse, and both the unrestricted and normalized phase-regauging converses in `H³` at `N = 2`
(attaining the strictly minimal parameters `|G| = 4, d = 2`) live in
`TNLean/MPS/MPU/Gauging/GaussProjectorCommutationTwoCounterexamples.lean`.

**Scope restriction (abstract associator):** Results invoking `HasThreeDefectAssociator R F`
assume the three-defect associator relation rather than deriving `F = ω` from raw MPU fusion
tensors (`arXiv:2502.20257`, Appendix `app:associativity`, lines 6040--6962), which is left to
QCALean per `docs/related_libraries.md`; see
`docs/paper-gaps/fbc25_gauss_law_commuting_projector_source_audit.tex`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix ScalarCohomology

/- These `simp` lemmas search for an `IsEmpty` instance on every index type they meet, which
dominates the elaboration of this file. -/
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero IsEmpty.exists_iff IsEmpty.forall_iff
  Matrix.trace_eq_zero_of_isEmpty Matrix.dotProduct_of_isEmpty

namespace MPOTensor

/-! ### Wrapped two-site sector expansion -/

section WrappedSectorExpansion

/-- Swapping the two sites of a periodic two-site chain (`0 ↔ 1`). -/
def swapTwoSiteEquiv : Fin 2 ≃ Fin 2 where
  toFun i := i + 1
  invFun i := i + 1
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Conjugation of a two-site matter operator by the site swap `0 ↔ 1`. -/
def swapTwoSiteMatter {d : ℕ} (A : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ) :
    Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ :=
  Matrix.submatrix A (· ∘ swapTwoSiteEquiv) (· ∘ swapTwoSiteEquiv)

private def swapTwoSiteArrow (d : ℕ) : (Fin 2 → Fin d) ≃ (Fin 2 → Fin d) where
  toFun u := u ∘ swapTwoSiteEquiv
  invFun u := u ∘ swapTwoSiteEquiv
  left_inv u := funext fun k ↦ by fin_cases k <;> rfl
  right_inv u := funext fun k ↦ by fin_cases k <;> rfl

@[simp] theorem swapTwoSiteMatter_one {d : ℕ} :
    swapTwoSiteMatter (1 : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ) = 1 := by
  ext u' u
  change (1 : Matrix _ _ ℂ) (swapTwoSiteArrow d u') (swapTwoSiteArrow d u) = _
  simp [Matrix.one_apply, (swapTwoSiteArrow d).injective.eq_iff]

@[simp] theorem swapTwoSiteMatter_mul {d : ℕ} (A B : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ) :
    swapTwoSiteMatter (A * B) = swapTwoSiteMatter A * swapTwoSiteMatter B := by
  ext u' u; exact (Fintype.sum_equiv (swapTwoSiteArrow d) _ _ fun _ ↦ rfl).symm

@[simp] theorem swapTwoSiteMatter_star {d : ℕ} (A : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ) :
    swapTwoSiteMatter (star A) = star (swapTwoSiteMatter A) := rfl

theorem swapTwoSiteMatter_mem_unitaryGroup {d : ℕ} {U : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2 → Fin d) ℂ) :
    swapTwoSiteMatter U ∈ Matrix.unitaryGroup (Fin 2 → Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, ← swapTwoSiteMatter_star, ← swapTwoSiteMatter_mul,
    Matrix.mem_unitaryGroup_iff.mp hU, swapTwoSiteMatter_one]

variable {d : ℕ} {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- The `(h₀, h₁; g₀, g₁)` matter sector block of `|G|² P₁ P₀` on a periodic two-site chain,
summing over conjugators `k₀ ∈ G` with `k₀⁻¹ (g₀ g₁) k₀ = h₁ h₀` and `k₁ = k₀⁻¹ g₀ g₁`. -/
def wrappedSectorBlockRightLeft (R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ)
    (h₀ h₁ g₀ g₁ : G) : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ :=
  ∑ k₀ : G, if k₀⁻¹ * (g₀ * g₁) * k₀ = h₁ * h₀ then
    swapTwoSiteMatter
        (Matrix.unitaryFactorizationComparison R (k₀⁻¹ * g₀ * g₁) k₀ h₁ h₀).val *
      (Matrix.unitaryFactorizationComparison R g₀ g₁ k₀ (k₀⁻¹ * g₀ * g₁)).val
  else 0

/-- The `(h₀, h₁; g₀, g₁)` matter sector block of `|G|² P₀ P₁` on a periodic two-site chain,
summing over conjugators `l₁ ∈ G` with `l₁ (h₀ h₁) l₁⁻¹ = g₁ g₀` and `l₀ = h₀ h₁ l₁⁻¹`. -/
def wrappedSectorBlockLeftRight (R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ)
    (h₀ h₁ g₀ g₁ : G) : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ :=
  ∑ l₁ : G, if l₁ * (h₀ * h₁) * l₁⁻¹ = g₁ * g₀ then
    (Matrix.unitaryFactorizationComparison R (h₀ * h₁ * l₁⁻¹) l₁ h₀ h₁).val *
      swapTwoSiteMatter
        (Matrix.unitaryFactorizationComparison R g₁ g₀ l₁ (h₀ * h₁ * l₁⁻¹)).val
  else 0

private abbrev scaledTwoSite (d : ℕ) (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (M : MPOTensor.ChainOperator (Fintype.card (Fin d × G)) 2) :=
  (Fintype.card G : ℂ) • Matrix.reindexAlgEquiv ℂ ℂ (gaussLocalCoordinateEquiv d G).symm M

private theorem scaledTwoSite_zero_apply (R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ)
    (u' u : Fin 2 → Fin d) (a' b' a b : G) :
    scaledTwoSite d G (placedGaussProjector d G 2 le_rfl 0 R) (u', (a', b')) (u, (a, b)) =
      if a' * b' = a * b then (Matrix.unitaryFactorizationComparison R a b a' b').val u' u
      else 0 := by
  simp only [scaledTwoSite, placedGaussProjector, Matrix.smul_apply, Matrix.coe_reindexAlgEquiv,
    Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, ManyBody.placeAlong_apply,
    smul_eq_mul]
  rw [ite_eq_left fun v hv ↦ absurd (by fin_cases v <;> rfl) (hv v)]
  have hf (m : Fin 2 → Fin d) (x y : G) :
      (fun k ↦ gaussLocalCoordinateEquiv d G (m, (x, y)) (ManyBody.ringWindow (le_refl 2) 0 k)) =
        gaussLocalCoordinateEquiv d G (m, (x, y)) := funext fun k ↦ by fin_cases k <;> rfl
  rw [hf, hf, card_mul_gaussWindowProjector_apply]

private theorem scaledTwoSite_one_apply (R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ)
    (u' u : Fin 2 → Fin d) (a' b' a b : G) :
    scaledTwoSite d G (placedGaussProjector d G 2 le_rfl 1 R) (u', (a', b')) (u, (a, b)) =
      if b' * a' = b * a then
        swapTwoSiteMatter (Matrix.unitaryFactorizationComparison R b a b' a').val u' u
      else 0 := by
  simp only [scaledTwoSite, placedGaussProjector, Matrix.smul_apply, Matrix.coe_reindexAlgEquiv,
    Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, ManyBody.placeAlong_apply,
    smul_eq_mul]
  rw [ite_eq_left fun v hv ↦ by fin_cases v; exacts [absurd rfl (hv 1), absurd rfl (hv 0)]]
  have hf (m : Fin 2 → Fin d) (x y : G) :
      (fun k ↦ gaussLocalCoordinateEquiv d G (m, (x, y)) (ManyBody.ringWindow (le_refl 2) 1 k)) =
        gaussLocalCoordinateEquiv d G (m ∘ swapTwoSiteEquiv, (y, x)) :=
    funext fun k ↦ by fin_cases k <;> rfl
  rw [hf, hf, card_mul_gaussWindowProjector_apply]; rfl

private theorem scaledTwoSite_one_mul_zero_apply
    (R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ)
    (u' u : Fin 2 → Fin d) (h₀ h₁ g₀ g₁ : G) :
    (scaledTwoSite d G (placedGaussProjector d G 2 le_rfl 1 R) *
        scaledTwoSite d G (placedGaussProjector d G 2 le_rfl 0 R))
        (u', (h₀, h₁)) (u, (g₀, g₁)) =
      wrappedSectorBlockRightLeft R h₀ h₁ g₀ g₁ u' u := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type,
    wrappedSectorBlockRightLeft, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k₀ _ ↦ ?_
  rw [Fintype.sum_eq_single (k₀⁻¹ * g₀ * g₁)]
  · simp_rw [scaledTwoSite_one_apply, scaledTwoSite_zero_apply]
    have hcond : k₀ * (k₀⁻¹ * g₀ * g₁) = g₀ * g₁ := by group
    have hconj : (h₁ * h₀ = k₀⁻¹ * g₀ * g₁ * k₀) ↔ k₀⁻¹ * (g₀ * g₁) * k₀ = h₁ * h₀ := by
      rw [mul_assoc k₀⁻¹, eq_comm]
    by_cases hk : k₀⁻¹ * (g₀ * g₁) * k₀ = h₁ * h₀
    · simp only [hk, hcond, hconj.mpr hk, ite_true, Matrix.mul_apply]
    · simp only [hk, hconj.not.mpr hk, ite_false, zero_mul, Finset.sum_const_zero,
        Matrix.zero_apply]
  · intro k₁ hk₁
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [scaledTwoSite_zero_apply, ite_eq_right (fun heq ↦ hk₁ (by
      calc k₁ = k₀⁻¹ * (k₀ * k₁) := by group
        _ = k₀⁻¹ * g₀ * g₁ := by rw [heq, mul_assoc])), mul_zero]

private theorem scaledTwoSite_zero_mul_one_apply
    (R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ)
    (u' u : Fin 2 → Fin d) (h₀ h₁ g₀ g₁ : G) :
    (scaledTwoSite d G (placedGaussProjector d G 2 le_rfl 0 R) *
        scaledTwoSite d G (placedGaussProjector d G 2 le_rfl 1 R))
        (u', (h₀, h₁)) (u, (g₀, g₁)) =
      wrappedSectorBlockLeftRight R h₀ h₁ g₀ g₁ u' u := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type,
    Finset.sum_comm, wrappedSectorBlockLeftRight, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
  rw [Fintype.sum_eq_single (h₀ * h₁ * l₁⁻¹)]
  · simp_rw [scaledTwoSite_zero_apply, scaledTwoSite_one_apply]
    have hcond : h₀ * h₁ = h₀ * h₁ * l₁⁻¹ * l₁ := by group
    have hconj : (l₁ * (h₀ * h₁ * l₁⁻¹) = g₁ * g₀) ↔ l₁ * (h₀ * h₁) * l₁⁻¹ = g₁ * g₀ := by
      rw [mul_assoc l₁]
    by_cases hl : l₁ * (h₀ * h₁) * l₁⁻¹ = g₁ * g₀
    · simp only [hl, hconj.mpr hl, ite_eq_left hcond, ite_true, Matrix.mul_apply]
    · simp only [hl, hconj.not.mpr hl, ite_false, mul_zero, Finset.sum_const_zero,
        Matrix.zero_apply]
  · intro l₀ hl₀
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [scaledTwoSite_zero_apply, ite_eq_right (fun heq ↦ hl₀ (by
      calc l₀ = (l₀ * l₁) * l₁⁻¹ := by group
        _ = h₀ * h₁ * l₁⁻¹ := by rw [← heq])), zero_mul]

/-- Exact conjugator-sum sector criterion for the wrapped periodic chain `N = 2`: `P₁` and `P₀`
commute iff the two wrapped gauge-sector matter blocks coincide for every `(h₀, h₁, g₀, g₁)`. -/
theorem commute_placedGaussProjector_two_iff_sectorBlocks
    (R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ) :
    Commute (placedGaussProjector d G 2 le_rfl 1 R)
        (placedGaussProjector d G 2 le_rfl 0 R) ↔
      ∀ h₀ h₁ g₀ g₁ : G,
        wrappedSectorBlockRightLeft R h₀ h₁ g₀ g₁ =
          wrappedSectorBlockLeftRight R h₀ h₁ g₀ g₁ := by
  have hcard : (Fintype.card G : ℂ) ≠ 0 := by simp [Fintype.card_ne_zero (α := G)]
  rw [Commute, SemiconjBy, ← (Matrix.reindexAlgEquiv ℂ ℂ
        (gaussLocalCoordinateEquiv d G).symm).injective.eq_iff, map_mul, map_mul,
    ← smul_right_inj (mul_ne_zero hcard hcard), ← smul_smul, ← Matrix.mul_smul, ← Matrix.smul_mul,
    ← smul_smul, ← Matrix.mul_smul, ← Matrix.smul_mul]
  refine ⟨fun h h₀ h₁ g₀ g₁ ↦ ?_, fun h ↦ ?_⟩
  · ext u' u
    have hm := congrFun₂ h (u', (h₀, h₁)) (u, (g₀, g₁))
    rwa [scaledTwoSite_one_mul_zero_apply, scaledTwoSite_zero_mul_one_apply] at hm
  · ext ⟨u', h₀, h₁⟩ ⟨u, g₀, g₁⟩
    rw [scaledTwoSite_one_mul_zero_apply, scaledTwoSite_zero_mul_one_apply]
    exact congrFun₂ (h h₀ h₁ g₀ g₁) u' u

/-- A family of two elements commutes pairwise exactly when its two members commute. -/
theorem commute_all_fin2_iff {α : Type*} [Mul α] (f : Fin 2 → α) :
    (∀ j j' : Fin 2, Commute (f j) (f j')) ↔ Commute (f 1) (f 0) :=
  ⟨fun h ↦ h 1 0, fun h j j' ↦ by
    fin_cases j <;> fin_cases j'
    exacts [Commute.refl _, h.symm, h, Commute.refl _]⟩

end WrappedSectorExpansion

/-! ### Trace closing, three-site reduction, and wrapped eight-associator identity -/

section TraceClosingAndSufficiency

variable {d : ℕ}

private theorem leftTwoSiteMatter_apply (A : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ)
    (w' w : Fin 3 → Fin d) :
    leftTwoSiteMatter A w' w = if w' 2 = w 2 then A ![w' 0, w' 1] ![w 0, w 1] else 0 := by
  simp only [leftTwoSiteMatter, ManyBody.placeAlong_apply]
  have hout : (∀ v : Fin 3, (∀ u : Fin 2, ManyBody.chainWindow 0 (by omega : 0 + 2 ≤ 3) u ≠ v) →
      w' v = w v) ↔ w' 2 = w 2 :=
    ⟨fun h ↦ h 2 fun u hu ↦ by fin_cases u <;> simp [ManyBody.chainWindow] at hu,
      fun h2 v hv ↦ by fin_cases v; exacts [absurd rfl (hv 0), absurd rfl (hv 1), h2]⟩
  simp_rw [hout]; split_ifs
  · congr 1 <;> (ext k; fin_cases k <;> rfl)
  · rfl

private theorem rightTwoSiteMatter_apply (A : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ)
    (w' w : Fin 3 → Fin d) :
    rightTwoSiteMatter A w' w = if w' 0 = w 0 then A ![w' 1, w' 2] ![w 1, w 2] else 0 := by
  simp only [rightTwoSiteMatter, ManyBody.placeAlong_apply]
  have hout : (∀ v : Fin 3, (∀ u : Fin 2, ManyBody.chainWindow 1 (by omega : 1 + 2 ≤ 3) u ≠ v) →
      w' v = w v) ↔ w' 0 = w 0 :=
    ⟨fun h ↦ h 0 fun u hu ↦ by fin_cases u <;> simp [Fin.ext_iff] at hu,
      fun h0 v hv ↦ by fin_cases v; exacts [h0, absurd rfl (hv 0), absurd rfl (hv 1)]⟩
  simp_rw [hout]; split_ifs
  · congr 1 <;> (ext k; fin_cases k <;> rfl)
  · rfl

private theorem sum_fin3_eq_mid {α : Type*} [AddCommMonoid α] (a c : Fin d)
    (f : (Fin 3 → Fin d) → α) :
    (∑ w : Fin 3 → Fin d, if a = w 0 ∧ w 2 = c then f w else 0) =
      ∑ y : Fin d, f ![a, y, c] := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun w _ ↦ w 1) (fun _ _ ↦ Finset.mem_univ _) (fun w₁ hw₁ w₂ hw₂ hm ↦ ?_)
    (fun y _ ↦ ⟨![a, y, c], by simp, rfl⟩) (fun w hw ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
    ext k; fin_cases k <;> simp [← hw₁.1, ← hw₂.1, hw₁.2, hw₂.2, hm]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    congr 1; ext k; fin_cases k <;> simp [hw.1, hw.2]

private theorem sum_fin2_eq_prod {α : Type*} [AddCommMonoid α] (f : (Fin 2 → Fin d) → α) :
    (∑ v : Fin 2 → Fin d, f v) = ∑ x : Fin d, ∑ y : Fin d, f ![x, y] := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (finTwoArrowEquiv (Fin d)) _ _ fun v ↦ by
    congr 1; ext k; fin_cases k <;> rfl

/-- Trace-closing identity expressing `(swapTwoSiteMatter B * A)_{u', u}` as a partial trace of
`rightTwoSiteMatter B * leftTwoSiteMatter A` on three matter sites. -/
theorem swapTwoSiteMatter_mul_apply (B A : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ)
    (u' u : Fin 2 → Fin d) :
    (swapTwoSiteMatter B * A) u' u =
      ∑ x : Fin d, (rightTwoSiteMatter B * leftTwoSiteMatter A)
        ![x, u' 1, u' 0] ![u 0, u 1, x] := by
  rw [Matrix.mul_apply, sum_fin2_eq_prod]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Matrix.mul_apply]
  have hterm : ∀ w : Fin 3 → Fin d,
      rightTwoSiteMatter B ![x, u' 1, u' 0] w * leftTwoSiteMatter A w ![u 0, u 1, x] =
        if x = w 0 ∧ w 2 = x then B ![u' 1, u' 0] ![w 1, w 2] * A ![w 0, w 1] ![u 0, u 1]
        else 0 := fun w ↦ by
    rw [rightTwoSiteMatter_apply, leftTwoSiteMatter_apply]; split_ifs <;> simp_all
  simp_rw [hterm, sum_fin3_eq_mid]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  congr 1
  · simp only [swapTwoSiteMatter, Matrix.submatrix_apply]
    congr 1 <;> (ext k; fin_cases k <;> rfl)
  · congr 1; ext k; fin_cases k <;> rfl

/-- Trace-swap symmetry for `leftTwoSiteMatter C * rightTwoSiteMatter D`: closing the outer
sites exchanges `(C, D)` and swaps `(u', u)`. -/
theorem sum_leftTwoSiteMatter_mul_rightTwoSiteMatter_swap
    (C D : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ) (u' u : Fin 2 → Fin d) :
    (∑ x : Fin d, (leftTwoSiteMatter C * rightTwoSiteMatter D)
        ![x, u' 1, u' 0] ![u 0, u 1, x]) =
      ∑ y : Fin d, (leftTwoSiteMatter D * rightTwoSiteMatter C)
        ![y, u' 0, u' 1] ![u 1, u 0, y] := by
  have heval (P Q : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ) (a' b' a b : Fin d) :
      (∑ x : Fin d, (leftTwoSiteMatter P * rightTwoSiteMatter Q) ![x, b', a'] ![a, b, x]) =
        ∑ x : Fin d, ∑ y : Fin d, P ![x, b'] ![a, y] * Q ![y, a'] ![b, x] := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Matrix.mul_apply]
    have hterm : ∀ w : Fin 3 → Fin d,
        leftTwoSiteMatter P ![x, b', a'] w * rightTwoSiteMatter Q w ![a, b, x] =
          if a = w 0 ∧ w 2 = a' then P ![x, b'] ![w 0, w 1] * Q ![w 1, w 2] ![b, x]
          else 0 := fun w ↦ by
      rw [leftTwoSiteMatter_apply, rightTwoSiteMatter_apply]; split_ifs <;> simp_all
    simp_rw [hterm, sum_fin3_eq_mid]
    rfl
  rw [heval C D (u' 0) (u' 1) (u 0) (u 1), heval D C (u' 1) (u' 0) (u 1) (u 0), Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Trace-closing identity expressing `(E * swapTwoSiteMatter K)_{u', u}` as a partial trace of
`rightTwoSiteMatter E * leftTwoSiteMatter K` on three matter sites. -/
theorem mul_swapTwoSiteMatter_apply (E K : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ)
    (u' u : Fin 2 → Fin d) :
    (E * swapTwoSiteMatter K) u' u =
      ∑ y : Fin d, (rightTwoSiteMatter E * leftTwoSiteMatter K)
        ![y, u' 0, u' 1] ![u 1, u 0, y] := by
  have hswap : (E * swapTwoSiteMatter K) u' u =
      (swapTwoSiteMatter E * K) (u' ∘ swapTwoSiteEquiv) (u ∘ swapTwoSiteEquiv) := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine (Fintype.sum_equiv (Equiv.arrowCongr swapTwoSiteEquiv (Equiv.refl (Fin d))) _ _
      fun v ↦ ?_).symm
    have hinv (m : Fin 2 → Fin d) : (m ∘ swapTwoSiteEquiv) ∘ swapTwoSiteEquiv = m :=
      funext fun k ↦ by fin_cases k <;> rfl
    have hsymm : swapTwoSiteEquiv.symm = swapTwoSiteEquiv := rfl
    simp [swapTwoSiteMatter, Equiv.arrowCongr, hsymm, hinv]
  rw [hswap, swapTwoSiteMatter_mul_apply]
  rfl

variable {G : Type*} [Group G]

/-- Division-free three-site associator identity between the two adjacent sector blocks
(`arXiv:2308.05151v3`, lines 1745--1955; `arXiv:2502.20257`, lines 3647--3650). -/
theorem adjacentSectorBlock_smul_eq
    {R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ} {F : G → G → G → ℂ}
    (hF : HasThreeDefectAssociator R F) {h₁ h₂ h₃ g₁ g₂ g₃ : G}
    (hprod : h₁ * h₂ * h₃ = g₁ * g₂ * g₃) :
    (F g₁ g₂ g₃ * F h₁ h₂ h₃) • adjacentSectorBlockRightLeft R h₁ h₂ h₃ g₁ g₂ g₃ =
      (F h₁ (h₂ * h₃ * g₃⁻¹) g₃ * F g₁ (g₁⁻¹ * h₁ * h₂) h₃) •
        adjacentSectorBlockLeftRight R h₁ h₂ h₃ g₁ g₂ g₃ := by
  have hU : star (leftAssociatedFusion R h₁ h₂ h₃).val * (leftAssociatedFusion R h₁ h₂ h₃).val =
      1 :=
    Matrix.mem_unitaryGroup_iff'.mp (leftAssociatedFusion R h₁ h₂ h₃).property
  have hRL := congrArg (fun M ↦ F g₁ g₂ g₃ • (star (leftAssociatedFusion R h₁ h₂ h₃).val * M))
    (leftAssociatedFusion_mul_adjacentSectorBlockRightLeft hF hprod)
  have hLR := congrArg
    (fun M ↦ F h₁ (h₂ * h₃ * g₃⁻¹) g₃ • (star (leftAssociatedFusion R h₁ h₂ h₃).val * M))
    (leftAssociatedFusion_mul_adjacentSectorBlockLeftRight hF hprod)
  simp only [Matrix.mul_smul, ← Matrix.mul_assoc, hU, Matrix.one_mul, smul_smul] at hRL hLR
  rw [hRL, mul_comm (F g₁ g₂ g₃), ← hLR]

private theorem wrappedConjugator_identities {h₀ h₁ g₀ g₁ k₀ : G}
    (hk : k₀⁻¹ * (g₀ * g₁) * k₀ = h₁ * h₀) :
    h₁ * h₀ * k₀⁻¹ = k₀⁻¹ * g₀ * g₁ ∧ k₀ * h₁ * h₀ = g₀ * g₁ * k₀ ∧
    g₁⁻¹ * (g₀⁻¹ * k₀ * h₁) * h₀ = k₀ ∧
    (g₀⁻¹ * k₀ * h₁) * h₀ * h₁ = g₁ * g₀ * (g₀⁻¹ * k₀ * h₁) := by
  have hk₁ : h₁ * h₀ * k₀⁻¹ = k₀⁻¹ * g₀ * g₁ := by rw [← hk]; group
  have hprod₁ : k₀ * h₁ * h₀ = g₀ * g₁ * k₀ := by
    rw [mul_assoc, ← hk]; group
  have hl₁ : g₁⁻¹ * (g₀⁻¹ * k₀ * h₁) * h₀ = k₀ := by
    have h : g₀ * ((g₀⁻¹ * k₀ * h₁) * h₀) = g₀ * (g₁ * k₀) := by
      rw [show g₀ * (g₀⁻¹ * k₀ * h₁ * h₀) = k₀ * h₁ * h₀ by group, hprod₁, mul_assoc]
    rw [mul_assoc, mul_left_cancel h]; group
  refine ⟨hk₁, hprod₁, hl₁, ?_⟩
  rw [show g₀⁻¹ * k₀ * h₁ * h₀ * h₁ = g₁ * (g₁⁻¹ * (g₀⁻¹ * k₀ * h₁) * h₀) * h₁ by group, hl₁]
  group

private def wrappedConjugatorEquiv (g₀ h₁ : G) : G ≃ G where
  toFun k₀ := g₀⁻¹ * k₀ * h₁
  invFun l₁ := g₀ * l₁ * h₁⁻¹
  left_inv k₀ := by group
  right_inv l₁ := by group

private theorem wrappedConjugatorEquiv_cond {h₀ h₁ g₀ g₁ k₀ : G} :
    (wrappedConjugatorEquiv g₀ h₁ k₀) * (h₀ * h₁) * (wrappedConjugatorEquiv g₀ h₁ k₀)⁻¹ =
        g₁ * g₀ ↔
      k₀⁻¹ * (g₀ * g₁) * k₀ = h₁ * h₀ := by
  simp only [wrappedConjugatorEquiv, Equiv.coe_fn_mk]
  constructor <;> intro h
  · have h1 : k₀ * (h₁ * h₀) * k₀⁻¹ = g₀ * g₁ := by
      simpa [mul_assoc] using congrArg (fun x ↦ g₀ * x * g₀⁻¹) h
    rw [← h1]; group
  · have h1 : k₀ * (h₁ * h₀) * k₀⁻¹ = g₀ * g₁ := by rw [← h]; group
    rw [show g₀⁻¹ * k₀ * h₁ * (h₀ * h₁) * (g₀⁻¹ * k₀ * h₁)⁻¹ =
      g₀⁻¹ * (k₀ * (h₁ * h₀) * k₀⁻¹) * g₀ by group, h1]; group

/-- Exact term-by-term eight-associator identity on the wrapped two-site periodic chain under
`HasThreeDefectAssociator R F`, relating the `k₀` summand of `M^{(2)}_{10}` to the paired
`l₁ = g₀⁻¹ k₀ h₁` summand of `M^{(2)}_{01}`. -/
theorem wrappedTwoSiteTerm_associator_identity
    {R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ} {F : G → G → G → ℂ}
    (hF : HasThreeDefectAssociator R F) {h₀ h₁ g₀ g₁ k₀ : G}
    (hk : k₀⁻¹ * (g₀ * g₁) * k₀ = h₁ * h₀) :
    let k₁ := k₀⁻¹ * g₀ * g₁
    let l₁ := g₀⁻¹ * k₀ * h₁
    let l₀ := h₀ * h₁ * l₁⁻¹
    (F g₀ g₁ k₀ * F k₀ h₁ h₀ * F l₁ l₀ l₁ * F g₁ k₀ h₁) •
        (swapTwoSiteMatter
            (Matrix.unitaryFactorizationComparison R k₁ k₀ h₁ h₀).val *
          (Matrix.unitaryFactorizationComparison R g₀ g₁ k₀ k₁).val) =
      (F k₀ k₁ k₀ * F g₀ l₁ h₀ * F g₁ g₀ l₁ * F l₁ h₀ h₁) •
        ((Matrix.unitaryFactorizationComparison R l₀ l₁ h₀ h₁).val *
          swapTwoSiteMatter
            (Matrix.unitaryFactorizationComparison R g₁ g₀ l₁ l₀).val) := by
  intro k₁ l₁ l₀
  obtain ⟨hk₁, hprod₁, hl₁, hprod₂⟩ := wrappedConjugator_identities hk
  have hstep₁ := adjacentSectorBlock_smul_eq hF hprod₁
  have hstep₂ := adjacentSectorBlock_smul_eq hF hprod₂
  rw [hk₁] at hstep₁; rw [hl₁] at hstep₂
  ext u' u
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [swapTwoSiteMatter_mul_apply, mul_swapTwoSiteMatter_apply]
  have hRL₁ : rightTwoSiteMatter (Matrix.unitaryFactorizationComparison R k₁ k₀ h₁ h₀).val *
      leftTwoSiteMatter (Matrix.unitaryFactorizationComparison R g₀ g₁ k₀ k₁).val =
      adjacentSectorBlockRightLeft R k₀ h₁ h₀ g₀ g₁ k₀ := by
    simp only [adjacentSectorBlockRightLeft, hk₁, k₁]
  have hswapLR : (∑ x : Fin d, adjacentSectorBlockLeftRight R k₀ h₁ h₀ g₀ g₁ k₀
        ![x, u' 1, u' 0] ![u 0, u 1, x]) =
      ∑ y : Fin d, adjacentSectorBlockLeftRight R l₁ h₀ h₁ g₁ g₀ l₁
        ![y, u' 0, u' 1] ![u 1, u 0, y] := by
    simpa only [adjacentSectorBlockLeftRight, l₁, hl₁] using
      sum_leftTwoSiteMatter_mul_rightTwoSiteMatter_swap
        (Matrix.unitaryFactorizationComparison R g₀ l₁ k₀ h₁).val
        (Matrix.unitaryFactorizationComparison R g₁ k₀ l₁ h₀).val u' u
  calc (F g₀ g₁ k₀ * F k₀ h₁ h₀ * F l₁ l₀ l₁ * F g₁ k₀ h₁) *
        ∑ x : Fin d, (rightTwoSiteMatter (Matrix.unitaryFactorizationComparison R k₁ k₀ h₁ h₀).val *
          leftTwoSiteMatter (Matrix.unitaryFactorizationComparison R g₀ g₁ k₀ k₁).val)
            ![x, u' 1, u' 0] ![u 0, u 1, x]
      = (F l₁ l₀ l₁ * F g₁ k₀ h₁) * ∑ x : Fin d,
          ((F g₀ g₁ k₀ * F k₀ h₁ h₀) • adjacentSectorBlockRightLeft R k₀ h₁ h₀ g₀ g₁ k₀)
            ![x, u' 1, u' 0] ![u 0, u 1, x] := by
          rw [hRL₁, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ ?_
          simp only [Matrix.smul_apply, smul_eq_mul]; ring
    _ = (F k₀ k₁ k₀ * F g₀ l₁ h₀) * ∑ y : Fin d,
          ((F l₁ l₀ l₁ * F g₁ k₀ h₁) • adjacentSectorBlockLeftRight R l₁ h₀ h₁ g₁ g₀ l₁)
            ![y, u' 0, u' 1] ![u 1, u 0, y] := by
          rw [hstep₁]
          simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, l₁]
          rw [hswapLR]; ring
    _ = (F k₀ k₁ k₀ * F g₀ l₁ h₀ * F g₁ g₀ l₁ * F l₁ h₀ h₁) *
        ∑ y : Fin d, (rightTwoSiteMatter (Matrix.unitaryFactorizationComparison R l₀ l₁ h₀ h₁).val *
          leftTwoSiteMatter (Matrix.unitaryFactorizationComparison R g₁ g₀ l₁ l₀).val)
            ![y, u' 0, u' 1] ![u 1, u 0, y] := by
          rw [← hstep₂, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ ?_
          simp only [adjacentSectorBlockRightLeft, Matrix.smul_apply, smul_eq_mul]; ring

variable [Fintype G] [DecidableEq G]

/-- Unconditional trace-closing reduction: three-site adjacent Gauss-projector commutation
implies commutation on the wrapped periodic chain `N = 2` (with no `HasThreeDefectAssociator`
and no `0 < d` hypothesis). -/
theorem commute_placedGaussProjector_two_of_threeSite
    (R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ)
    (hcomm : Commute (threeSiteRightGaussProjector d G R)
      (threeSiteLeftGaussProjector d G R)) :
    ∀ j j' : Fin 2, Commute (placedGaussProjector d G 2 le_rfl j R)
      (placedGaussProjector d G 2 le_rfl j' R) := by
  rw [commute_all_fin2_iff, commute_placedGaussProjector_two_iff_sectorBlocks]
  have hblocks := (commute_threeSiteGaussProjector_iff_sectorBlocks R).mp hcomm
  intro h₀ h₁ g₀ g₁
  rw [wrappedSectorBlockRightLeft, wrappedSectorBlockLeftRight]
  refine Fintype.sum_equiv (wrappedConjugatorEquiv g₀ h₁) _ _ fun k₀ ↦ ?_
  simp_rw [wrappedConjugatorEquiv_cond]
  split_ifs with hk
  · set k₁ := k₀⁻¹ * g₀ * g₁; set l₁ := g₀⁻¹ * k₀ * h₁
    obtain ⟨hk₁, hprod₁, hl₁, hprod₂⟩ := wrappedConjugator_identities hk
    ext u' u; rw [swapTwoSiteMatter_mul_apply, mul_swapTwoSiteMatter_apply]
    calc _ = ∑ x : Fin d, adjacentSectorBlockRightLeft R k₀ h₁ h₀ g₀ g₁ k₀
            ![x, u' 1, u' 0] ![u 0, u 1, x] := by simp only [adjacentSectorBlockRightLeft, hk₁, k₁]
      _ = ∑ x : Fin d, adjacentSectorBlockLeftRight R k₀ h₁ h₀ g₀ g₁ k₀
            ![x, u' 1, u' 0] ![u 0, u 1, x] := by rw [hblocks k₀ h₁ h₀ g₀ g₁ k₀ hprod₁]
      _ = ∑ y : Fin d, adjacentSectorBlockLeftRight R l₁ h₀ h₁ g₁ g₀ l₁
            ![y, u' 0, u' 1] ![u 1, u 0, y] := by
            simpa only [adjacentSectorBlockLeftRight, l₁, hl₁] using
              sum_leftTwoSiteMatter_mul_rightTwoSiteMatter_swap
                (Matrix.unitaryFactorizationComparison R g₀ l₁ k₀ h₁).val
                (Matrix.unitaryFactorizationComparison R g₁ k₀ l₁ h₀).val u' u
      _ = _ := by rw [← hblocks l₁ h₀ h₁ g₁ g₀ l₁ hprod₂]; rfl
  · rfl

/-- Unified forward sufficiency on every periodic chain `N ≥ 2`: three-site adjacent commutation
implies all placed Gauss projectors pairwise commute. -/
theorem commute_placedGaussProjector_of_threeSite (N : ℕ) (hN : 2 ≤ N)
    (R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ)
    (hcomm : Commute (threeSiteRightGaussProjector d G R)
      (threeSiteLeftGaussProjector d G R)) :
    ∀ j j' : Fin N, Commute (placedGaussProjector d G N hN j R)
      (placedGaussProjector d G N hN j' R) := by
  by_cases hd : 0 < d
  · rcases eq_or_lt_of_le hN with rfl | h3
    · exact commute_placedGaussProjector_two_of_threeSite R hcomm
    · exact (commute_placedGaussProjector_iff_threeSite N h3 hd R).mpr hcomm
  · intro j j'; obtain rfl : d = 0 := by omega
    ext σ τ
    exact False.elim (Fin.elim0 (Fin.cast (by simp : Fintype.card (Fin 0 × G) = 0)
      (σ ⟨0, by omega⟩)))

/-- Term-by-term wrapped eight-associator equality implies commutation of placed Gauss projectors
on the periodic chain `N = 2` for `0 < d`. -/
theorem commute_placedGaussProjector_two_of_wrapped_associator_ratio
    {R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ} {F : G → G → G → ℂ}
    (hd : 0 < d) (hF : HasThreeDefectAssociator R F)
    (hratio : ∀ h₀ h₁ g₀ g₁ k₀ : G, k₀⁻¹ * (g₀ * g₁) * k₀ = h₁ * h₀ →
      let k₁ := k₀⁻¹ * g₀ * g₁
      let l₁ := g₀⁻¹ * k₀ * h₁
      let l₀ := h₀ * h₁ * l₁⁻¹
      F g₀ g₁ k₀ * F k₀ h₁ h₀ * F l₁ l₀ l₁ * F g₁ k₀ h₁ =
        F k₀ k₁ k₀ * F g₀ l₁ h₀ * F g₁ g₀ l₁ * F l₁ h₀ h₁) :
    ∀ j j' : Fin 2, Commute (placedGaussProjector d G 2 le_rfl j R)
      (placedGaussProjector d G 2 le_rfl j' R) := by
  rw [commute_all_fin2_iff, commute_placedGaussProjector_two_iff_sectorBlocks]
  intro h₀ h₁ g₀ g₁
  rw [wrappedSectorBlockRightLeft, wrappedSectorBlockLeftRight]
  refine Fintype.sum_equiv (wrappedConjugatorEquiv g₀ h₁) _ _ fun k₀ ↦ ?_
  simp_rw [wrappedConjugatorEquiv_cond]
  split_ifs with hk
  · have hid := wrappedTwoSiteTerm_associator_identity hF hk
    have hr := hratio h₀ h₁ g₀ g₁ k₀ hk
    dsimp only at hid hr
    rw [hr] at hid
    have hne : F k₀ (k₀⁻¹ * g₀ * g₁) k₀ * F g₀ (g₀⁻¹ * k₀ * h₁) h₀ *
        F g₁ g₀ (g₀⁻¹ * k₀ * h₁) * F (g₀⁻¹ * k₀ * h₁) h₀ h₁ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (hF.ne_zero hd _ _ _) (hF.ne_zero hd _ _ _))
        (hF.ne_zero hd _ _ _)) (hF.ne_zero hd _ _ _)
    exact smul_right_injective _ hne hid
  · rfl

/-- Unified forward sufficiency on `N ≥ 2`: Seifnashri's adjacent associator ratio condition
implies all placed Gauss projectors pairwise commute. -/
theorem commute_placedGaussProjector_of_associator_ratio (N : ℕ) (hN : 2 ≤ N)
    {R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ} {F : G → G → G → ℂ}
    (hd : 0 < d) (hF : HasThreeDefectAssociator R F)
    (hratio : ∀ h₁ h₂ h₃ g₁ g₂ g₃ : G, h₁ * h₂ * h₃ = g₁ * g₂ * g₃ →
      F h₁ (h₂ * h₃ * g₃⁻¹) g₃ / F g₁ g₂ g₃ = F h₁ h₂ h₃ / F g₁ (g₁⁻¹ * h₁ * h₂) h₃) :
    ∀ j j' : Fin N, Commute (placedGaussProjector d G N hN j R)
      (placedGaussProjector d G N hN j' R) :=
  commute_placedGaussProjector_of_threeSite N hN R <|
    (commute_threeSiteGaussProjector_iff_sectorBlocks R).mpr fun _ _ _ _ _ _ hp ↦
      (adjacentSectorBlock_eq_iff_associator_ratio hd hF hp).mpr (hratio _ _ _ _ _ _ hp)

/-- Unified forward sufficiency on `N ≥ 2`: pointwise trivial associator `F = 1` implies all
placed Gauss projectors pairwise commute. -/
theorem commute_placedGaussProjector_of_associator_eq_one (N : ℕ) (hN : 2 ≤ N)
    {R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ} {F : G → G → G → ℂ}
    (hd : 0 < d) (hF : HasThreeDefectAssociator R F) (hone : ∀ g₁ g₂ g₃ : G, F g₁ g₂ g₃ = 1) :
    ∀ j j' : Fin N, Commute (placedGaussProjector d G N hN j R)
      (placedGaussProjector d G N hN j' R) :=
  commute_placedGaussProjector_of_associator_ratio N hN hd hF fun _ _ _ _ _ _ _ ↦ by simp [hone]

/-- Unified forward sufficiency on `N ≥ 2`: if the normalized associator is a `ℂˣ`-coboundary,
there exists a normalized unitary phase regauging whose placed Gauss projectors commute. -/
theorem exists_normalized_phaseRegauge_commute_placedGaussProjector_of_isMulCoboundary₃
    {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ} {F : G → G → G → ℂ}
    (N : ℕ) (hN : 2 ≤ N) (hd : 0 < d) (hF : HasThreeDefectAssociator R F)
    (hF₁ : ∀ b c : G, F 1 b c = 1) (hF₂ : ∀ a c : G, F a 1 c = 1)
    (hcob : groupCohomology.IsMulCoboundary₃ (hF.toUnits hd)) :
    ∃ β : G × G → Circle, (∀ g : G, β (1, g) = 1) ∧ (∀ g : G, β (g, 1) = 1) ∧
      ∀ j j' : Fin N, Commute
        (placedGaussProjector d G N hN j (phaseRegaugeFusion R β))
        (placedGaussProjector d G N hN j' (phaseRegaugeFusion R β)) := by
  obtain ⟨β, hβ₁, hβ₂, hcomm3⟩ :=
    (exists_normalized_phaseRegauge_commute_placedGaussProjector_iff_isMulCoboundary₃
      3 le_rfl hd hF hF₁ hF₂).mpr hcob
  exact ⟨β, hβ₁, hβ₂, commute_placedGaussProjector_of_threeSite N hN _
    ((commute_placedGaussProjector_iff_threeSite 3 le_rfl hd _).mp hcomm3)⟩

end TraceClosingAndSufficiency

/-! ### Minimal-dimension and small-group sharpness converses at `N = 2` -/

section MinimalSharpnessConverses

private theorem smul_eq_smul_of_twoSite_unitary {d : ℕ} (hd : 0 < d)
    {U : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2 → Fin d) ℂ) {c₁ c₂ : ℂ} (h : c₁ • U = c₂ • U) :
    c₁ = c₂ := by
  have h1 := congrArg (· * star U) h
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mem_unitaryGroup_iff.mp hU] at h1
  simpa using congrFun₂ h1 (fun _ ↦ ⟨0, hd⟩) (fun _ ↦ ⟨0, hd⟩)

private theorem isNormalized₃_phaseRegauge {d : ℕ} {G : Type} [Group G] (hd : 0 < d)
    {R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ} {F : G → G → G → ℂ}
    (hF : HasThreeDefectAssociator R F) (hF_norm : ScalarCohomology.IsNormalized₃ (hF.toCircle hd))
    {β : G × G → Circle} (hβ₁ : ∀ g : G, β (1, g) = 1) (hβ₂ : ∀ g : G, β (g, 1) = 1) :
    ScalarCohomology.IsNormalized₃ ((hF.phaseRegauge_of_normalized_right hβ₂).toCircle hd) :=
  ⟨fun b c ↦ Circle.ext (by simp [hβ₁, show F 1 b c = 1 from congrArg Subtype.val (hF_norm.1 b c)]),
   fun a c ↦ Circle.ext
     (by simp [hβ₁, hβ₂, show F a 1 c = 1 from congrArg Subtype.val (hF_norm.2.1 a c)]),
   fun a b ↦ Circle.ext
     (by simp [hβ₂, show F a b 1 = 1 from congrArg Subtype.val (hF_norm.2.2 a b)])⟩

private theorem isMulCoboundary₃_of_phaseRegauge {d : ℕ} {G : Type} [Group G] (hd : 0 < d)
    {R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ} {F : G → G → G → ℂ}
    (hF : HasThreeDefectAssociator R F) {β : G × G → Circle} (hβ₂ : ∀ g : G, β (g, 1) = 1)
    (hcob : groupCohomology.IsMulCoboundary₃
      ((hF.phaseRegauge_of_normalized_right hβ₂).toUnits hd)) :
    groupCohomology.IsMulCoboundary₃ (hF.toUnits hd) := by
  rcases hcob with ⟨α, hα⟩; let b p := Circle.toUnits (β p)
  refine ⟨fun p ↦ (b p)⁻¹ * α p, fun a b' c ↦ ?_⟩
  have h : α (b', c) / α (a * b', c) * α (a, b' * c) / α (a, b') =
      b (b', c) / b (a * b', c) * b (a, b' * c) / b (a, b') * hF.toUnits hd (a, b', c) :=
    (hα a b' c).trans (Units.ext (by simp [b]))
  exact (show ((b (b', c))⁻¹ * α (b', c)) / ((b (a * b', c))⁻¹ * α (a * b', c)) *
      ((b (a, b' * c))⁻¹ * α (a, b' * c)) / ((b (a, b'))⁻¹ * α (a, b')) =
      (b (b', c) / b (a * b', c) * b (a, b' * c) / b (a, b'))⁻¹ *
        (α (b', c) / α (a * b', c) * α (a, b' * c) / α (a, b')) by
    simp only [div_eq_mul_inv, mul_inv, inv_inv]; ac_rfl).trans (by rw [h, inv_mul_cancel_left])

/-- At `d = 1`, any unitary fusion family whose associator obeys `F(a, b, 1) = 1` (equivalently, is
a three-cocycle by `HasThreeDefectAssociator.pentagon`) has a `ℂˣ`-coboundary associator. -/
theorem isMulCoboundary₃_of_dim_one {G : Type} [Group G]
    {R : G → G → Matrix.unitaryGroup (Fin 2 → Fin 1) ℂ} {F : G → G → G → ℂ}
    (hF : HasThreeDefectAssociator R F) (hF₃ : ∀ a b : G, F a b 1 = 1) :
    groupCohomology.IsMulCoboundary₃ (hF.toUnits Nat.one_pos) := by
  let u₀ : Fin 2 → Fin 1 := fun _ ↦ 0; let w₀ : Fin 3 → Fin 1 := fun _ ↦ 0
  let rVal (a b : G) : ℂ := (R a b).val u₀ u₀
  have hr_ne (a b : G) : rVal a b ≠ 0 := fun h0 ↦ by
    have hU := congrFun₂ (Matrix.mem_unitaryGroup_iff'.mp (R a b).property) u₀ u₀
    rw [Matrix.mul_apply, Fintype.sum_eq_single u₀ (fun v h ↦ absurd (Subsingleton.elim v u₀) h)]
      at hU; simp [rVal, h0] at hU
  have heval (a b c : G) :
      rVal a (b * c) * rVal a 1 * rVal b c = F a b c * (rVal (a * b) c * rVal a b) := by
    have hm (A B : Matrix (Fin 3 → Fin 1) _ ℂ) : (A * B) w₀ w₀ = A w₀ w₀ * B w₀ w₀ := by
      rw [Matrix.mul_apply, Fintype.sum_eq_single w₀ fun v h ↦ absurd (Subsingleton.elim v w₀) h]
    have hL (M : Matrix _ _ ℂ) : leftTwoSiteMatter M w₀ w₀ = M u₀ u₀ := by
      rw [leftTwoSiteMatter_apply, ite_eq_left rfl]; congr 1 <;> exact Subsingleton.elim _ _
    have hR (M : Matrix _ _ ℂ) : rightTwoSiteMatter M w₀ w₀ = M u₀ u₀ := by
      rw [rightTwoSiteMatter_apply, ite_eq_left rfl]; congr 1 <;> exact Subsingleton.elim _ _
    simpa only [rightAssociatedFusion_coe, leftAssociatedFusion_coe, Matrix.smul_apply, smul_eq_mul,
      hm, hL, hR] using congrFun₂ (hF a b c) w₀ w₀
  have hhom (a b : G) : rVal (a * b) 1 = rVal a 1 * rVal b 1 :=
    mul_right_cancel₀ (hr_ne a b) (by linear_combination (by simpa [hF₃ a b] using heval a b 1 :
      rVal a b * rVal a 1 * rVal b 1 = rVal (a * b) 1 * rVal a b).symm)
  let r (a b : G) : ℂˣ := Units.mk0 (rVal a b) (hr_ne a b)
  refine ⟨fun p ↦ r p.1 p.2 * (r p.1 1)⁻¹, fun a b c ↦ Units.ext ?_⟩
  change (((r b c * (r b 1)⁻¹) / (r (a * b) c * (r (a * b) 1)⁻¹) *
    (r a (b * c) * (r a 1)⁻¹) / (r a b * (r a 1)⁻¹) : ℂˣ) : ℂ) = F a b c
  simp only [r, Units.val_div_eq_div_val, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0,
    hhom a b]
  field_simp [hr_ne]; linear_combination heval a b c

/-- Sharpness at `G = Z/2Z` (`d > 0`): wrapped `N = 2` Gauss-projector commutation forces every
normalized three-defect associator to be pointwise `1`. -/
theorem associator_eq_one_of_commute_placedGaussProjector_two_zmodTwo {d : ℕ} (hd : 0 < d)
    {R : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ}
    {F : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → ℂ}
    (hF : HasThreeDefectAssociator R F) (hF_norm : ScalarCohomology.IsNormalized₃ (hF.toCircle hd))
    (hcomm : Commute (placedGaussProjector d (Multiplicative (ZMod 2)) 2 le_rfl 0 R)
      (placedGaussProjector d (Multiplicative (ZMod 2)) 2 le_rfl 1 R)) :
    ∀ a b c : Multiplicative (ZMod 2), F a b c = 1 := by
  let s : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hs_sq : s * s = 1 := by apply Multiplicative.toAdd.injective; decide
  have hsinv : s⁻¹ = s := by rw [inv_eq_iff_mul_eq_one, hs_sq]
  have hF1 (b c) : F 1 b c = 1 := congrArg Subtype.val (hF_norm.1 b c)
  have hF2 (a c) : F a 1 c = 1 := congrArg Subtype.val (hF_norm.2.1 a c)
  have hF3 (a b) : F a b 1 = 1 := congrArg Subtype.val (hF_norm.2.2 a b)
  have hblk := (commute_placedGaussProjector_two_iff_sectorBlocks R).mp hcomm.symm 1 s 1 s
  simp only [wrappedSectorBlockRightLeft, wrappedSectorBlockLeftRight,
    show (Finset.univ : Finset (Multiplicative (ZMod 2))) = {1, s} from by decide,
    Finset.sum_insert (Finset.notMem_singleton.mpr (by decide : (1 : Multiplicative (ZMod 2)) ≠ s)),
    Finset.sum_singleton, inv_one, one_mul, mul_one, hsinv, hs_sq, ite_true,
    Matrix.unitaryFactorizationComparison_self, Submonoid.coe_one, swapTwoSiteMatter_one] at hblk
  have hid := wrappedTwoSiteTerm_associator_identity hF (h₀ := 1) (h₁ := s) (g₀ := 1) (g₁ := s)
    (k₀ := s) (by simp [hsinv, hs_sq])
  simp only [hsinv, inv_one, one_mul, mul_one, hs_sq, hF1, hF2, hF3, one_smul,
    ← add_left_cancel (hblk.trans (add_comm _ _))] at hid
  have hFsss : F s s s = 1 := smul_eq_smul_of_twoSite_unitary hd (Submonoid.mul_mem _
    (swapTwoSiteMatter_mem_unitaryGroup (Matrix.unitaryFactorizationComparison R 1 s s 1).property)
    (Matrix.unitaryFactorizationComparison R 1 s s 1).property) (by simpa only [one_smul] using hid)
  have hcases : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = s := fun x ↦ by revert x; decide
  intro a b c
  rcases hcases a with rfl | rfl <;> rcases hcases b with rfl | rfl <;>
    rcases hcases c with rfl | rfl <;> simp [hF1, hF2, hF3, hFsss]

/-- Sharpness at `G = Z/2Z` (`d > 0`): normalized unitary phase regauging to commuting `N = 2`
Gauss projectors forces the normalized associator to be a `ℂˣ`-coboundary. -/
theorem isMulCoboundary₃_of_exists_normalized_phaseRegauge_commute_two_zmodTwo {d : ℕ} (hd : 0 < d)
    {R : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ}
    {F : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → ℂ}
    (hF : HasThreeDefectAssociator R F) (hF_norm : ScalarCohomology.IsNormalized₃ (hF.toCircle hd))
    (hreg : ∃ β : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) → Circle,
      (∀ g, β (1, g) = 1) ∧ (∀ g, β (g, 1) = 1) ∧
      Commute (placedGaussProjector d (Multiplicative (ZMod 2)) 2 le_rfl 0 (phaseRegaugeFusion R β))
        (placedGaussProjector d (Multiplicative (ZMod 2)) 2 le_rfl 1 (phaseRegaugeFusion R β))) :
    groupCohomology.IsMulCoboundary₃ (hF.toUnits hd) := by
  rcases hreg with ⟨β, hβ₁, hβ₂, hcomm⟩
  exact isMulCoboundary₃_of_phaseRegauge hd hF hβ₂ ⟨fun _ ↦ 1, fun a b c ↦ Units.ext (by
    have htriv := associator_eq_one_of_commute_placedGaussProjector_two_zmodTwo hd
      (hF.phaseRegauge_of_normalized_right hβ₂)
      (isNormalized₃_phaseRegauge hd hF hF_norm hβ₁ hβ₂) hcomm
    simpa using (htriv a b c).symm)⟩

/-- Sharpness at `G = Z/3Z` (`d > 0`): wrapped `N = 2` Gauss-projector commutation forces every
normalized three-defect associator to be a `ℂˣ`-coboundary (vanishing in `H³(Z/3Z, ℂˣ)`). -/
theorem isMulCoboundary₃_of_commute_placedGaussProjector_two_zmodThree {d : ℕ} (hd : 0 < d)
    {R : Multiplicative (ZMod 3) → Multiplicative (ZMod 3) → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ}
    {F : Multiplicative (ZMod 3) → Multiplicative (ZMod 3) → Multiplicative (ZMod 3) → ℂ}
    (hF : HasThreeDefectAssociator R F) (hF_norm : ScalarCohomology.IsNormalized₃ (hF.toCircle hd))
    (hcomm : Commute (placedGaussProjector d (Multiplicative (ZMod 3)) 2 le_rfl 0 R)
      (placedGaussProjector d (Multiplicative (ZMod 3)) 2 le_rfl 1 R)) :
    groupCohomology.IsMulCoboundary₃ (hF.toUnits hd) := by
  let g₁ : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1
  let g₂ : Multiplicative (ZMod 3) := Multiplicative.ofAdd 2
  have ⟨hg11, hg12, hg21, hg22, hg1_inv, hg2_inv⟩ : g₁ * g₁ = g₂ ∧ g₁ * g₂ = 1 ∧ g₂ * g₁ = 1 ∧
      g₂ * g₂ = g₁ ∧ g₁⁻¹ = g₂ ∧ g₂⁻¹ = g₁ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (apply Multiplicative.toAdd.injective; decide)
  have hF1 (b c) : F 1 b c = 1 := congrArg Subtype.val (hF_norm.1 b c)
  have hF2 (a c) : F a 1 c = 1 := congrArg Subtype.val (hF_norm.2.1 a c)
  have hF3 (a b) : F a b 1 = 1 := congrArg Subtype.val (hF_norm.2.2 a b)
  have hcoc (a b c e) := by simpa [hF3 a b] using hF.pentagon hd a b c e
  let ω : ℂ := F g₁ g₁ g₁ * F g₁ g₂ g₁
  have hc1111 : F g₂ g₁ g₁ * F g₁ g₁ g₂ = ω * F g₁ g₁ g₁ := by
    have h := hcoc g₁ g₁ g₁ g₁; rw [hg11] at h; dsimp only [ω]; linear_combination h
  have hc1211 := by simpa only [hg12, hg21, hg11, hF1, hF2, one_mul, mul_one] using hcoc g₁ g₂ g₁ g₁
  have hc1122 := by simpa only [hg11, hg22, hg12, hF2, mul_one] using hcoc g₁ g₁ g₂ g₂
  have hF222_mul : F g₂ g₂ g₂ * F g₁ g₁ g₁ = ω ^ 2 := by
    rw [hc1122, hc1211]; linear_combination F g₁ g₂ g₁ * hc1111
  have hc1112 : F g₂ g₁ g₂ = ω ^ 2 * F g₁ g₁ g₁ := by
    have h := hcoc g₁ g₁ g₁ g₂; simp only [hg11, hg12, hF3, mul_one] at h
    linear_combination h - F g₁ g₁ g₁ * hc1122 + F g₁ g₁ g₁ * hF222_mul
  have hω3 : ω ^ 3 = 1 := by
    have h := by simpa only [hg12, hg21, hF1, hF2, hF3, mul_one] using hcoc g₁ g₂ g₁ g₂
    linear_combination -h - F g₁ g₂ g₁ * hc1112
  have hc1121 := by simpa only [hg11, hg21, hg12, hF2, hF3, mul_one] using hcoc g₁ g₁ g₂ g₁
  let W (a b) := (R a b).val * star (swapTwoSiteMatter (R b a).val)
  have hW_unit (a b) : W a b ∈ Matrix.unitaryGroup (Fin 2 → Fin d) ℂ :=
    Submonoid.mul_mem _ (R a b).property
      (Unitary.star_mem (swapTwoSiteMatter_mem_unitaryGroup (R b a).property))
  have hW_RL (h₀ h₁ g₀ g₁' k₀ k₁) : (R h₀ h₁).val * (swapTwoSiteMatter
      (Matrix.unitaryFactorizationComparison R k₁ k₀ h₁ h₀).val *
      (Matrix.unitaryFactorizationComparison R g₀ g₁' k₀ k₁).val) *
      star (swapTwoSiteMatter (R g₁' g₀).val) = W h₀ h₁ * star (W k₀ k₁) * W g₀ g₁' := by
    simp only [W, Matrix.unitaryFactorizationComparison_coe, swapTwoSiteMatter_mul,
      swapTwoSiteMatter_star, star_mul, star_star, Matrix.mul_assoc]
  have hW_LR (h₀ h₁ g₀ g₁' l₀ l₁) : (R h₀ h₁).val * ((Matrix.unitaryFactorizationComparison R l₀ l₁
      h₀ h₁).val * swapTwoSiteMatter (Matrix.unitaryFactorizationComparison R g₁' g₀ l₁ l₀).val) *
      star (swapTwoSiteMatter (R g₁' g₀).val) = W l₀ l₁ := by
    simp only [W, Matrix.unitaryFactorizationComparison_coe, swapTwoSiteMatter_mul,
      swapTwoSiteMatter_star, ← Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff.mp (R h₀ h₁).property,
      Matrix.one_mul]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff.mp
      (swapTwoSiteMatter_mem_unitaryGroup (R g₁' g₀).property), Matrix.mul_one]
  let A := W 1 g₁; let B := W g₁ 1; let C := W g₂ g₂
  have hterm (h₀ h₁ g₀ g₁' k₀) (hk : k₀⁻¹ * (g₀ * g₁') * k₀ = h₁ * h₀) := by
    have hid := congrArg (fun M ↦ (R h₀ h₁).val * M * star (swapTwoSiteMatter (R g₁' g₀).val))
      (wrappedTwoSiteTerm_associator_identity hF hk)
    simp only [Matrix.mul_smul, Matrix.smul_mul] at hid; rwa [hW_RL, hW_LR] at hid
  have hABA : A * star B * A = ω • C := by
    simpa only [inv_one, one_mul, mul_one, hg1_inv, hg21, hg11, hg2_inv, hF1, hF2, hF3, hF222_mul,
      one_smul, smul_smul, show ω * ω ^ 2 = ω ^ 3 by ring, hω3] using
      congrArg (ω • ·) (hterm 1 g₁ 1 g₁ g₁ (by simp [hg1_inv, hg21]))
  have hACA : A * star C * A = ω • B := by
    have h := congrArg ((ω ^ 2 * F g₁ g₁ g₁) • ·)
      (hterm 1 g₁ 1 g₁ g₂ (by simp [hg2_inv, hg11, hg22]))
    simp only [inv_one, one_mul, mul_one, hg2_inv, hg11, hg21, hF1, hF2, hF3, smul_smul] at h
    rwa [show ω ^ 2 * F g₁ g₁ g₁ * F g₁ g₂ g₁ = ω ^ 3 by dsimp only [ω]; ring, hω3, one_smul,
      show ω ^ 2 * F g₁ g₁ g₁ * F g₂ g₂ g₂ = ω ^ 2 * (F g₂ g₂ g₂ * F g₁ g₁ g₁) by ring, hF222_mul,
      show ω ^ 2 * ω ^ 2 = ω ^ 3 * ω by ring, hω3, one_mul] at h
  have hBCB : B * star C * B = ω ^ 2 • A := by
    simpa only [mul_one, hg2_inv, hg1_inv, hg11, hg22, hg12, hF1, hF2, hF3, one_smul, hF222_mul]
      using hterm g₁ 1 g₁ 1 g₂ (by simp [hg2_inv, hg11, hg22])
  have hblk := congrArg (fun M ↦ (R 1 g₁).val * M * star (swapTwoSiteMatter (R g₁ 1).val))
    ((commute_placedGaussProjector_two_iff_sectorBlocks R).mp hcomm.symm 1 g₁ 1 g₁)
  simp only [wrappedSectorBlockRightLeft, wrappedSectorBlockLeftRight,
    show (Finset.univ : Finset (Multiplicative (ZMod 3))) = {1, g₁, g₂} from by decide,
    Finset.sum_insert (by decide : (1 : Multiplicative (ZMod 3)) ∉ ({g₁, g₂} : Finset _)),
    Finset.sum_insert (by decide : g₁ ∉ ({g₂} : Finset _)), Finset.sum_singleton, inv_one, one_mul,
    mul_one, hg1_inv, hg2_inv, hg11, hg12, hg21, hg22, ite_true, Matrix.mul_add, Matrix.add_mul,
    hW_RL, hW_LR] at hblk
  have hA_self : A * star A * A = A :=
    by rw [Matrix.mem_unitaryGroup_iff.mp (hW_unit 1 g₁), Matrix.one_mul]
  change A * star A * A + (A * star B * A + A * star C * A) = B + (A + C) at hblk
  rw [hA_self, hABA, hACA, add_left_comm B A C] at hblk
  have hω : ω = 1 := by
    by_contra hne
    have hC : C = -B := eq_neg_of_add_eq_zero_right <| (smul_eq_zero.mp (by
      rw [sub_smul, one_smul, smul_add, sub_eq_zero, add_comm (ω • B)]
      exact add_left_cancel hblk : (ω - 1) • (B + C) = 0)).resolve_left (sub_ne_zero.mpr hne)
    rw [hC, star_neg, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.mem_unitaryGroup_iff.mp (hW_unit g₁ 1), Matrix.one_mul] at hBCB
    have hB : B = (-ω ^ 2) • A := by rw [neg_smul, ← hBCB, neg_neg]
    have hω_star : star (ω ^ 2) = ω := mul_right_cancel₀
      (pow_ne_zero 2 (mul_ne_zero (hF.ne_zero hd _ _ _) (hF.ne_zero hd _ _ _)))
      ((by rw [Complex.star_def, Complex.conj_mul', norm_pow,
        show ‖ω‖ = 1 by simp [ω, hF.norm_eq_one hd]]; simp : star (ω ^ 2) * ω ^ 2 = 1).trans
        (show ω * ω ^ 2 = 1 by simpa [pow_succ'] using hω3).symm)
    rw [hC, hB, star_smul, star_neg, hω_star, Matrix.mul_smul, Matrix.smul_mul, hA_self, smul_neg,
      smul_smul, show ω * (-ω ^ 2) = -(ω ^ 3) by ring, hω3] at hABA
    have h := smul_eq_smul_of_twoSite_unitary hd (hW_unit 1 g₁)
      (by simpa only [neg_smul, neg_neg] using hABA : (-ω) • A = (1 : ℂ) • A)
    rw [show ω = -1 by linear_combination -h] at hω3; norm_num at hω3
  let x : ℂˣ := hF.toUnits hd (g₁, g₁, g₁); let y : ℂˣ := hF.toUnits hd (g₁, g₁, g₂)
  have hF121 : F g₁ g₂ g₁ = (F g₁ g₁ g₁)⁻¹ := eq_inv_of_mul_eq_one_right hω
  have hF211 : F g₂ g₁ g₁ = F g₁ g₁ g₁ * (F g₁ g₁ g₂)⁻¹ := by
    field_simp [hF.ne_zero hd _ _ _]; linear_combination (by simpa [hω] using hc1111 :
      F g₂ g₁ g₁ * F g₁ g₁ g₂ = F g₁ g₁ g₁)
  have hF122 : F g₁ g₂ g₂ = (F g₁ g₁ g₂)⁻¹ := by
    rw [hc1211, hF211, hF121]; field_simp [hF.ne_zero hd _ _ _]
  let β : Multiplicative (ZMod 3) × Multiplicative (ZMod 3) → ℂˣ := fun p ↦
    if p = (g₁, g₂) then x else if p = (g₂, g₂) then x * y⁻¹ else 1
  have hne : (1 : Multiplicative (ZMod 3)) ≠ g₁ ∧ (1 : Multiplicative (ZMod 3)) ≠ g₂ ∧
      g₁ ≠ g₂ ∧ g₂ ≠ g₁ := by decide
  have ⟨hβ₁, hβ₂, hβ11, hβ12, hβ21, hβ22⟩ : (∀ g, β (1, g) = 1) ∧ (∀ g, β (g, 1) = 1) ∧
      β (g₁, g₁) = 1 ∧ β (g₁, g₂) = x ∧ β (g₂, g₁) = 1 ∧ β (g₂, g₂) = x * y⁻¹ :=
    ⟨fun _ ↦ by simp [β, hne.1, hne.2.1], fun _ ↦ by simp [β, hne.2.1], by simp [β, hne.2.2.1],
     by simp [β], by simp [β, hne.2.2.2, hne.2.2.1], by simp [β, hne.2.2.2]⟩
  have hcases (z : Multiplicative (ZMod 3)) : z = 1 ∨ z = g₁ ∨ z = g₂ := by revert z; decide
  refine ⟨β, fun a b c ↦ Units.ext ?_⟩
  change ((β (b, c) / β (a * b, c) * β (a, b * c) / β (a, b) : ℂˣ) : ℂ) = F a b c
  rcases hcases a with rfl | rfl | rfl; · simp [hβ₁, hF1]
  all_goals rcases hcases b with rfl | rfl | rfl; · simp [hβ₁, hβ₂, hF2]
  all_goals rcases hcases c with rfl | rfl | rfl; · simp [hβ₂, hF3]
  exacts [by simp [hg11, hβ11, hβ12, hβ21, x], by simp [hg11, hg12, hβ₂, hβ11, hβ12, hβ22, x, y],
    by simp [hg21, hg12, hβ₁, hβ₂, hβ12, hβ21, x, hF121],
    by simp [hg12, hg22, hβ₁, hβ11, hβ12, hβ22, x, y, hF122],
    by simp [hg21, hg11, hβ₁, hβ11, hβ21, hβ22, x, y, hF211],
    by simp [hg21, hg12, hβ₁, hβ₂, hβ12, hβ21, x, show F g₂ g₁ g₂ = F g₁ g₁ g₁ by
      simpa [hω] using hc1112],
    by simp [hg22, hg21, hβ₂, hβ11, hβ21, hβ22, x, y, hc1121, hF121, mul_comm],
    by simp [hg22, hβ12, hβ21, hβ22, x,
      eq_inv_of_mul_eq_one_left (by simpa [hω] using hF222_mul : F g₂ g₂ g₂ * F g₁ g₁ g₁ = 1)]]

/-- Sharpness at `G = Z/3Z` (`d > 0`): normalized unitary phase regauging to commuting `N = 2`
Gauss projectors forces the normalized associator to be a `ℂˣ`-coboundary. -/
theorem isMulCoboundary₃_of_exists_normalized_phaseRegauge_commute_two_zmodThree {d : ℕ}
    (hd : 0 < d)
    {R : Multiplicative (ZMod 3) → Multiplicative (ZMod 3) → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ}
    {F : Multiplicative (ZMod 3) → Multiplicative (ZMod 3) → Multiplicative (ZMod 3) → ℂ}
    (hF : HasThreeDefectAssociator R F) (hF_norm : ScalarCohomology.IsNormalized₃ (hF.toCircle hd))
    (hreg : ∃ β : Multiplicative (ZMod 3) × Multiplicative (ZMod 3) → Circle,
      (∀ g, β (1, g) = 1) ∧ (∀ g, β (g, 1) = 1) ∧
      Commute (placedGaussProjector d (Multiplicative (ZMod 3)) 2 le_rfl 0 (phaseRegaugeFusion R β))
        (placedGaussProjector d (Multiplicative (ZMod 3)) 2 le_rfl 1 (phaseRegaugeFusion R β))) :
    groupCohomology.IsMulCoboundary₃ (hF.toUnits hd) := by
  rcases hreg with ⟨β, hβ₁, hβ₂, hcomm⟩
  exact isMulCoboundary₃_of_phaseRegauge hd hF hβ₂ <|
    isMulCoboundary₃_of_commute_placedGaussProjector_two_zmodThree hd
      (hF.phaseRegauge_of_normalized_right hβ₂)
      (isNormalized₃_phaseRegauge hd hF hF_norm hβ₁ hβ₂) hcomm

end MinimalSharpnessConverses

end MPOTensor
