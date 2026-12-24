/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Injectivity.GInjective.GIsometric

/-!
# The two-site projector of a non-isometric G-injective matrix product state

**Source.** Schuch, Cirac, Pérez-García 2010 (arXiv:1001.3807), Section 6, "Commuting parent
Hamiltonians", `Papers/1001.3807/paper_v3.tex` lines 2126–2129: the operator of equation
`eq:iso:ham-proj-from-A`, "defined for non-isometric PEPS (with `A⁻¹` instead of `A†`) fails the
last condition: while it is a projector onto `𝒮_2`, it is not self-adjoint, i.e., not a
Hamiltonian." As in the lemma which it follows, the statement is read for matrix product states.

For a tensor `A : ι → End ℂ[G]`, `G`-injective for the left-regular representation, and a left
inverse `L` of `𝒫(A)`, `L 𝒫(A) = σ`, the operator has the matrix
`tr[A^{s₀} A^{s₁} L|w₁⟩ L|w₀⟩]` (`groundProjectorOfLeftInverse_single_apply`). It is idempotent
with range `𝒮_2 = {∑ tr[A^i A^j X] |ij⟩}` for every such `L`. It need not be self-adjoint: for
`G = ℤ/2`, with nontrivial element `s`, the tensor `A^0 = 1`, `A^1 = 1 + L_s` is `G`-injective, its
physical space is the range of `𝒫(A)`, so that the left inverse is unique, and the matrix entries at
`(00, 01)` and `(01, 00)` are `-1/2` and `0`.

## Main results

* `TNLean.PEPS.isIdempotentElem_groundProjectorOfLeftInverse`,
  `TNLean.PEPS.range_groundProjectorOfLeftInverse`: the operator is a projector onto `𝒮_2`.
* `TNLean.PEPS.exists_isGInjective_groundProjector_not_isHermitian`: it is not self-adjoint in
  general.

## References

- [arXiv:1001.3807](https://arxiv.org/abs/1001.3807) -- N. Schuch, J. I. Cirac,
  D. Pérez-García, *PEPS as ground states: degeneracy and topology*
-/

@[expose] public section

open Module LinearMap Representation

namespace TNLean
namespace PEPS

attribute [local instance] Representation.invertibleFintypeCardComplex

section Projector

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
  {A : ι → Module.End ℂ (MonoidAlgebra ℂ G)}
  {L : (ι → ℂ) →ₗ[ℂ] Module.End ℂ (MonoidAlgebra ℂ G)}

/-- Source: arXiv:1001.3807, `Papers/1001.3807/paper_v3.tex` lines 2126–2129. The operator of
equation `eq:iso:ham-proj-from-A` with a left inverse `L` of `𝒫(A)` in place of `𝒫(A†)`: the map
`𝒫(C) C⁻¹` of the two-site tensor `C^{ij} = A^i A^j`. -/
noncomputable def groundProjectorOfLeftInverse (A : ι → Module.End ℂ (MonoidAlgebra ℂ G))
    (L : (ι → ℂ) →ₗ[ℂ] Module.End ℂ (MonoidAlgebra ℂ G)) : Module.End ℂ (ι × ι → ℂ) :=
  mpsSiteMap (concatTensor A A) ∘ₗ concatLeftInverse (leftRegular ℂ G) L L

/-- The matrix entries `tr[A^{s₀} A^{s₁} L|w₁⟩ L|w₀⟩]` of the operator. -/
theorem groundProjectorOfLeftInverse_single_apply (s w : ι × ι) :
    groundProjectorOfLeftInverse A L (Pi.single w 1) s =
      LinearMap.trace ℂ _
        (A s.1 * A s.2 * (L (Pi.single w.2 1) * L (Pi.single w.1 1))) := by
  rw [groundProjectorOfLeftInverse, concatLeftInverse_leftRegular, LinearMap.comp_apply,
    mpsSiteMap_apply, concatTensor_apply]
  congr 2
  simp [Pi.single_apply]

variable (hA : ∀ g i, leftRegular ℂ G g * A i * leftRegular ℂ G g⁻¹ = A i)
  (hL : L ∘ₗ mpsSiteMap A = (linHom (leftRegular ℂ G) (leftRegular ℂ G)).averageMap)

include hA hL

/-- The operator fixes every vector `∑ tr[A^i A^j X] |ij⟩` of `𝒮_2`. -/
theorem groundProjectorOfLeftInverse_comp_mpsSiteMap :
    groundProjectorOfLeftInverse A L ∘ₗ mpsSiteMap (concatTensor A A) =
      mpsSiteMap (concatTensor A A) := by
  rw [groundProjectorOfLeftInverse, LinearMap.comp_assoc,
    concatLeftInverse_comp_mpsSiteMap (leftRegular ℂ G) hL hL]
  exact LinearMap.ext fun X => apply_averageMap_of_forall_comp_eq
    ((mpsSiteMap_comp_linHom_eq_iff _ _).2 (concatTensor_conj_eq hA hA)) X

/-- Source: arXiv:1001.3807, `Papers/1001.3807/paper_v3.tex` lines 2126–2129: with `A⁻¹` in place
of `A†`, the operator of equation `eq:iso:ham-proj-from-A` is idempotent. -/
theorem isIdempotentElem_groundProjectorOfLeftInverse :
    IsIdempotentElem (groundProjectorOfLeftInverse A L) := by
  have h := groundProjectorOfLeftInverse_comp_mpsSiteMap hA hL
  change groundProjectorOfLeftInverse A L ∘ₗ
    (mpsSiteMap (concatTensor A A) ∘ₗ concatLeftInverse (leftRegular ℂ G) L L) = _
  rw [← LinearMap.comp_assoc, h]
  rfl

/-- Source: arXiv:1001.3807, `Papers/1001.3807/paper_v3.tex` lines 2126–2129: with `A⁻¹` in place
of `A†`, the range of the operator of equation `eq:iso:ham-proj-from-A` is
`𝒮_2 = {∑ tr[A^i A^j X] |ij⟩}`. -/
theorem range_groundProjectorOfLeftInverse :
    LinearMap.range (groundProjectorOfLeftInverse A L) =
      LinearMap.range (mpsSiteMap (concatTensor A A)) := by
  refine le_antisymm (LinearMap.range_comp_le_range _ _) ?_
  conv_lhs => rw [← groundProjectorOfLeftInverse_comp_mpsSiteMap hA hL]
  exact LinearMap.range_comp_le_range _ _

end Projector

section Example

/-- The group `ℤ/2`, written multiplicatively. -/
local notation "Z₂" => Multiplicative (ZMod 2)

/-- The operator `L_s` of the nontrivial element `s` of `ℤ/2`. -/
private noncomputable def flip : Module.End ℂ (MonoidAlgebra ℂ Z₂) :=
  leftRegular ℂ Z₂ (Multiplicative.ofAdd 1)

private theorem flip_mul_flip : flip * flip = 1 := by
  rw [flip, ← map_mul, show (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 by
    decide, map_one]

private theorem sum_eq {M : Type*} [AddCommMonoid M] (f : Z₂ → M) :
    ∑ g, f g = f 1 + f (Multiplicative.ofAdd 1) :=
  Fin.sum_univ_two (f := fun i : Fin 2 => f (Multiplicative.ofAdd (show ZMod 2 from i)))

private theorem trace_eq (X : Module.End ℂ (MonoidAlgebra ℂ Z₂)) :
    LinearMap.trace ℂ _ X =
      (X (MonoidAlgebra.single 1 1)).coeff 1 +
        (X (MonoidAlgebra.single (Multiplicative.ofAdd 1) 1)).coeff (Multiplicative.ofAdd 1) := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (MonoidAlgebra.basis Z₂ ℂ), Matrix.trace, sum_eq]
  simp [LinearMap.toMatrix_apply, MonoidAlgebra.basis]

private theorem flip_single (g : Z₂) (r : ℂ) :
    flip (MonoidAlgebra.single g r) = MonoidAlgebra.single (Multiplicative.ofAdd 1 * g) r := by
  simp [flip, leftRegular, ofMulAction_single]

private theorem finrank_eq : Module.finrank ℂ (MonoidAlgebra ℂ Z₂) = 2 := by
  rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis Z₂ ℂ)]
  simp [ZMod.card]

private theorem trace_flip : LinearMap.trace ℂ (MonoidAlgebra ℂ Z₂) flip = 0 := by
  rw [trace_eq, flip_single, flip_single]
  simp [MonoidAlgebra.coeff_single]

/-- The tensor `A^0 = 1`, `A^1 = 1 + L_s`. -/
private noncomputable def flipTensor : Fin 2 → Module.End ℂ (MonoidAlgebra ℂ Z₂) :=
  ![1, 1 + flip]

/-- The left inverse `|0⟩ ↦ (1 - L_s) / 2`, `|1⟩ ↦ L_s / 2`. -/
private noncomputable def flipLeftInverse :
    (Fin 2 → ℂ) →ₗ[ℂ] Module.End ℂ (MonoidAlgebra ℂ Z₂) :=
  (LinearMap.proj 0).smulRight ((2 : ℂ)⁻¹ • (1 - flip)) +
    (LinearMap.proj 1).smulRight ((2 : ℂ)⁻¹ • flip)

private theorem flipTensor_invariant (g : Z₂) (i : Fin 2) :
    leftRegular ℂ Z₂ g * flipTensor i * leftRegular ℂ Z₂ g⁻¹ = flipTensor i := by
  have hg : Commute (leftRegular ℂ Z₂ g) (flipTensor i) := by
    have hf : Commute (leftRegular ℂ Z₂ g) flip := by
      rw [Commute, SemiconjBy, flip, ← map_mul, ← map_mul, mul_comm]
    fin_cases i
    · exact Commute.one_right _
    · exact (Commute.one_right _).add_right hf
  rw [hg.eq, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

private theorem coeff_flip (v : MonoidAlgebra ℂ Z₂) (k : Z₂) :
    (flip v).coeff k = v.coeff (Multiplicative.ofAdd 1 * k) := by
  have hk : Multiplicative.ofAdd (1 : ZMod 2) * (Multiplicative.ofAdd 1 * k) = k := by
    rw [← mul_assoc, show (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 by
      decide, one_mul]
  have h : (flip v).coeff =
      Finsupp.mapDomain (fun x => Multiplicative.ofAdd (1 : ZMod 2) * x) v.coeff := by
    simp [flip, leftRegular, ofMulAction_def]
  rw [h]
  conv_lhs => rw [← hk]
  exact Finsupp.mapDomain_apply_of_injective (mul_right_injective _) _ _

/-- `tr[X] 1 + tr[L_s X] L_s = X + L_s X L_s`. -/
private theorem trace_smul_add_trace_flip_smul (X : Module.End ℂ (MonoidAlgebra ℂ Z₂)) :
    LinearMap.trace ℂ _ X • (1 : Module.End ℂ (MonoidAlgebra ℂ Z₂)) +
      LinearMap.trace ℂ _ (flip * X) • flip = X + flip * X * flip := by
  have hss : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by decide
  have hne : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
  have h2 : ∀ g : Z₂, g = 1 ∨ g = Multiplicative.ofAdd 1 := by decide
  refine (MonoidAlgebra.basis Z₂ ℂ).ext fun h => ?_
  have hb : MonoidAlgebra.basis Z₂ ℂ h = MonoidAlgebra.single h 1 := by
    simp [MonoidAlgebra.basis]
  rw [hb]
  ext k
  simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
    mul_apply_eq_comp, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_smul, Finsupp.add_apply,
    Finsupp.smul_apply, trace_eq, coeff_flip, flip_single, smul_eq_mul, MonoidAlgebra.coeff_single]
  rcases h2 h with rfl | rfl <;> rcases h2 k with rfl | rfl <;>
    simp only [mul_one, hss, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne,
      Finsupp.single_eq_of_ne hne.symm] <;> ring

private theorem flipLeftInverse_comp :
    flipLeftInverse ∘ₗ mpsSiteMap flipTensor =
      (linHom (leftRegular ℂ Z₂) (leftRegular ℂ Z₂)).averageMap := by
  refine LinearMap.ext fun X => ?_
  rw [averageMap_linHom_apply_mul, sum_eq, invOf_eq_inv]
  have hs : (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ = Multiplicative.ofAdd 1 := by decide
  have hcard : (Fintype.card Z₂ : ℂ) = 2 := by simp [ZMod.card]
  rw [hcard, hs, inv_one, map_one, one_mul, mul_one]
  change _ = (2 : ℂ)⁻¹ • (X + flip * X * flip)
  rw [← trace_smul_add_trace_flip_smul]
  simp only [flipLeftInverse, flipTensor, LinearMap.comp_apply, LinearMap.add_apply,
    LinearMap.smulRight_apply, LinearMap.proj_apply, mpsSiteMap_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_mul, add_mul, map_add]
  module

/-- Source: arXiv:1001.3807, `Papers/1001.3807/paper_v3.tex` lines 2126–2129: with `A⁻¹` in place
of `A†`, the operator of equation `eq:iso:ham-proj-from-A` "is not self-adjoint". The witness has
`G = ℤ/2`, `A^0 = 1` and `A^1 = 1 + L_s`; since `𝒫(A)` is surjective, its left inverse is unique. -/
theorem exists_isGInjective_groundProjector_not_isHermitian :
    ∃ A : Fin 2 → Module.End ℂ (MonoidAlgebra ℂ Z₂),
      IsGInjective (linHom (leftRegular ℂ Z₂) (leftRegular ℂ Z₂)) (mpsSiteMap A) ∧
      Function.Surjective (mpsSiteMap A) ∧
      ∀ L : (Fin 2 → ℂ) →ₗ[ℂ] Module.End ℂ (MonoidAlgebra ℂ Z₂),
        L ∘ₗ mpsSiteMap A = (linHom (leftRegular ℂ Z₂) (leftRegular ℂ Z₂)).averageMap →
        ¬ (LinearMap.toMatrix' (groundProjectorOfLeftInverse A L)).IsHermitian := by
  have hsurj : Function.Surjective (mpsSiteMap flipTensor) := by
    intro y
    refine ⟨(y 0 / 2) • 1 + ((y 1 - y 0) / 2) • flip, funext fun i => ?_⟩
    fin_cases i <;>
      simp [flipTensor, mul_add, add_mul, flip_mul_flip, finrank_eq, trace_flip]
  refine ⟨flipTensor, (isGInjective_iff_exists_leftInverse _ _).2
    ⟨(mpsSiteMap_comp_linHom_eq_iff _ _).2 flipTensor_invariant, _, flipLeftInverse_comp⟩,
    hsurj, fun L hL hH => ?_⟩
  obtain rfl : L = flipLeftInverse :=
    (LinearMap.cancel_right hsurj).1 (hL.trans flipLeftInverse_comp.symm)
  have h := hH.apply (0, 0) (0, 1)
  simp [LinearMap.toMatrix'_apply, groundProjectorOfLeftInverse_single_apply, flipTensor,
    flipLeftInverse, mul_sub, sub_mul, add_mul, flip_mul_flip, finrank_eq, trace_flip] at h

end Example

end PEPS
end TNLean
