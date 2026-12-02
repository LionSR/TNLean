/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.MPDO.GaussProjectorCommutation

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

Counterexamples refuting the `N ≥ 3` commuting-projector converses, the wrapped eight-associator
converse, and the unrestricted phase-regauging converse in `H³` at `N = 2` live in
`TNLean/MPS/MPDO/GaussProjectorCommutationTwoCounterexamples.lean`.

**Scope restriction (abstract associator):** Results invoking `HasThreeDefectAssociator R F`
assume the three-defect associator relation rather than deriving `F = ω` from raw MPU fusion
tensors (`arXiv:2502.20257`, Appendix `app:associativity`, lines 6040--6962), which is left to
QCALean per `docs/related_libraries.md`; see
`docs/paper-gaps/fbc25_gauss_law_commuting_projector_source_audit.tex`.
-/

noncomputable section

open scoped BigOperators Matrix ScalarCohomology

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

variable {d : ℕ} {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- The `(h₀, h₁; g₀, g₁)` matter sector block of `|G|² P₁ P₀` on a periodic two-site chain,
summing over conjugators `k₀ ∈ G` with `k₀⁻¹ (g₀ g₁) k₀ = h₁ h₀` and `k₁ = k₀⁻¹ g₀ g₁`. -/
def wrappedSectorBlockRightLeft (R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ)
    (h₀ h₁ g₀ g₁ : G) : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ :=
  ∑ k₀ : G, if k₀⁻¹ * (g₀ * g₁) * k₀ = h₁ * h₀ then
    swapTwoSiteMatter
        (Matrix.unitaryFactorizationComparison R (k₀⁻¹ * g₀ * g₁) k₀ h₁ h₀).1 *
      (Matrix.unitaryFactorizationComparison R g₀ g₁ k₀ (k₀⁻¹ * g₀ * g₁)).1
  else 0

/-- The `(h₀, h₁; g₀, g₁)` matter sector block of `|G|² P₀ P₁` on a periodic two-site chain,
summing over conjugators `l₁ ∈ G` with `l₁ (h₀ h₁) l₁⁻¹ = g₁ g₀` and `l₀ = h₀ h₁ l₁⁻¹`. -/
def wrappedSectorBlockLeftRight (R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ)
    (h₀ h₁ g₀ g₁ : G) : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ :=
  ∑ l₁ : G, if l₁ * (h₀ * h₁) * l₁⁻¹ = g₁ * g₀ then
    (Matrix.unitaryFactorizationComparison R (h₀ * h₁ * l₁⁻¹) l₁ h₀ h₁).1 *
      swapTwoSiteMatter
        (Matrix.unitaryFactorizationComparison R g₁ g₀ l₁ (h₀ * h₁ * l₁⁻¹)).1
  else 0

private abbrev scaledTwoSite (d : ℕ) (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (M : MPOTensor.ChainOperator (Fintype.card (Fin d × G)) 2) :=
  (Fintype.card G : ℂ) • Matrix.reindexAlgEquiv ℂ ℂ (gaussLocalCoordinateEquiv d G).symm M

private theorem scaledTwoSite_zero_apply (R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ)
    (u' u : Fin 2 → Fin d) (a' b' a b : G) :
    scaledTwoSite d G (placedGaussProjector d G 2 le_rfl 0 R) (u', (a', b')) (u, (a, b)) =
      if a' * b' = a * b then (Matrix.unitaryFactorizationComparison R a b a' b').1 u' u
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
        swapTwoSiteMatter (Matrix.unitaryFactorizationComparison R b a b' a').1 u' u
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

private theorem commute_all_fin2_iff {α : Type*} [Mul α] (f : Fin 2 → α) :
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
  have hU : star (leftAssociatedFusion R h₁ h₂ h₃).1 * (leftAssociatedFusion R h₁ h₂ h₃).1 = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (leftAssociatedFusion R h₁ h₂ h₃).2
  have hRL := congrArg (fun M ↦ F g₁ g₂ g₃ • (star (leftAssociatedFusion R h₁ h₂ h₃).1 * M))
    (leftAssociatedFusion_mul_adjacentSectorBlockRightLeft hF hprod)
  have hLR := congrArg
    (fun M ↦ F h₁ (h₂ * h₃ * g₃⁻¹) g₃ • (star (leftAssociatedFusion R h₁ h₂ h₃).1 * M))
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
            (Matrix.unitaryFactorizationComparison R k₁ k₀ h₁ h₀).1 *
          (Matrix.unitaryFactorizationComparison R g₀ g₁ k₀ k₁).1) =
      (F k₀ k₁ k₀ * F g₀ l₁ h₀ * F g₁ g₀ l₁ * F l₁ h₀ h₁) •
        ((Matrix.unitaryFactorizationComparison R l₀ l₁ h₀ h₁).1 *
          swapTwoSiteMatter
            (Matrix.unitaryFactorizationComparison R g₁ g₀ l₁ l₀).1) := by
  intro k₁ l₁ l₀
  obtain ⟨hk₁, hprod₁, hl₁, hprod₂⟩ := wrappedConjugator_identities hk
  have hstep₁ := adjacentSectorBlock_smul_eq hF hprod₁
  have hstep₂ := adjacentSectorBlock_smul_eq hF hprod₂
  rw [hk₁] at hstep₁; rw [hl₁] at hstep₂
  ext u' u
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [swapTwoSiteMatter_mul_apply, mul_swapTwoSiteMatter_apply]
  have hRL₁ : rightTwoSiteMatter (Matrix.unitaryFactorizationComparison R k₁ k₀ h₁ h₀).1 *
      leftTwoSiteMatter (Matrix.unitaryFactorizationComparison R g₀ g₁ k₀ k₁).1 =
      adjacentSectorBlockRightLeft R k₀ h₁ h₀ g₀ g₁ k₀ := by
    simp only [adjacentSectorBlockRightLeft, hk₁, k₁]
  have hswapLR : (∑ x : Fin d, adjacentSectorBlockLeftRight R k₀ h₁ h₀ g₀ g₁ k₀
        ![x, u' 1, u' 0] ![u 0, u 1, x]) =
      ∑ y : Fin d, adjacentSectorBlockLeftRight R l₁ h₀ h₁ g₁ g₀ l₁
        ![y, u' 0, u' 1] ![u 1, u 0, y] := by
    simpa only [adjacentSectorBlockLeftRight, l₁, hl₁] using
      sum_leftTwoSiteMatter_mul_rightTwoSiteMatter_swap
        (Matrix.unitaryFactorizationComparison R g₀ l₁ k₀ h₁).1
        (Matrix.unitaryFactorizationComparison R g₁ k₀ l₁ h₀).1 u' u
  calc (F g₀ g₁ k₀ * F k₀ h₁ h₀ * F l₁ l₀ l₁ * F g₁ k₀ h₁) *
        ∑ x : Fin d, (rightTwoSiteMatter (Matrix.unitaryFactorizationComparison R k₁ k₀ h₁ h₀).1 *
          leftTwoSiteMatter (Matrix.unitaryFactorizationComparison R g₀ g₁ k₀ k₁).1)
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
        ∑ y : Fin d, (rightTwoSiteMatter (Matrix.unitaryFactorizationComparison R l₀ l₁ h₀ h₁).1 *
          leftTwoSiteMatter (Matrix.unitaryFactorizationComparison R g₁ g₀ l₁ l₀).1)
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
                (Matrix.unitaryFactorizationComparison R g₀ l₁ k₀ h₁).1
                (Matrix.unitaryFactorizationComparison R g₁ k₀ l₁ h₀).1 u' u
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

end MPOTensor
