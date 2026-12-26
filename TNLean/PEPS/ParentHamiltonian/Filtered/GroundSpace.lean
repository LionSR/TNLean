/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Filtered.Bell
public import TNLean.PEPS.ParentHamiltonian.Filtered.Local

/-!
# The filtered Bell ground space

Ge, Molnár and Cirac, [arXiv:1508.00570v2](https://arxiv.org/pdf/1508.00570),
Eqs. (3), (5), (6). The amplitudes on the unpaired sites parametrize the entire
ground space, including the case of no free sites.
-/

@[expose] public section

open Matrix ManyBody

noncomputable section

namespace TNLean.PEPS.CommutingFilters

open Bell

variable {E U : Type} [Fintype E] [DecidableEq E] [Fintype U] [DecidableEq U]
  {I : Type*} [Fintype I] {S : I → Finset ((E × Bool) ⊕ U)} {d : ℕ}
  (Q : CommutingFilters (fun _ : (E × Bool) ⊕ U ↦ Fin d) S)

/-- Eq. (3), up to normalization, linear in the free-register state. -/
def filteredBell : ((U → Fin d) → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Registers E U d) :=
  (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap.comp
    ((Q.product Finset.univ).mulVecLin.comp (Bell.extend E))

variable [NeZero d]

theorem filteredBell_injective : Function.Injective Q.filteredBell :=
  (WithLp.linearEquiv 2 ℂ _).symm.injective.comp
    ((mulVec_injective_iff_isUnit.mpr (Q.product_unit Finset.univ)).comp extend_injective)

/-- Exact ground space of the sum of the local parent terms. -/
theorem bell_groundSpace :
    groundSpace (Q.parent (constraints E U d)).hamiltonian 0 =
      LinearMap.range Q.filteredBell := by
  have hp := Q.parent_positive (constraints E U d) constraints_positive
  rw [← Interaction.zeroSpace_eq_groundSpace hp]
  ext y
  rw [Interaction.mem_zeroSpace_iff_hamiltonian_mulVec_eq_zero hp, Q.parent_kernel _
    constraints_positive, LinearMap.mem_range]
  constructor
  · rintro ⟨x, hx, hxy⟩
    obtain ⟨c, rfl⟩ := (constraints_kernel x).mp hx
    exact ⟨c, (WithLp.linearEquiv 2 ℂ _).injective hxy⟩
  · rintro ⟨c, rfl⟩
    exact ⟨Bell.extend E c, (constraints_kernel _).mpr ⟨c, rfl⟩, rfl⟩

/-- All unpaired sites retain their full dimension. -/
theorem finrank_bell_groundSpace :
    Module.finrank ℂ (groundSpace (Q.parent (constraints E U d)).hamiltonian 0) =
      d ^ Fintype.card U := by
  rw [Q.bell_groundSpace, LinearMap.finrank_range_of_inj Q.filteredBell_injective,
    Module.finrank_pi, Fintype.card_fun, Fintype.card_fin]

/-- With every site paired, Eq. (3) spans the unique ground line. -/
theorem finrank_bell_groundSpace_eq_one [IsEmpty U] :
    Module.finrank ℂ (groundSpace (Q.parent (constraints E U d)).hamiltonian 0) = 1 := by
  simp [Q.finrank_bell_groundSpace]

theorem bell_frustrationFree : (Q.parent (constraints E U d)).IsFrustrationFree := by
  have hp := Q.parent_positive (constraints E U d) constraints_positive
  apply Interaction.isFrustrationFree_of_zeroSpace_ne_bot hp
  rw [Interaction.zeroSpace_eq_groundSpace hp]
  intro h
  have hdim := Q.finrank_bell_groundSpace
  rw [h, finrank_bot] at hdim
  exact (pow_ne_zero _ (NeZero.ne d)) hdim.symm

end TNLean.PEPS.CommutingFilters
