/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPDO.RFP.ReferenceCoordinates
public import TNLean.MPS.MPDO.RFP.ReferenceLog
public import TNLean.MPS.MPDO.RFP.ProperIntervalMarkov
public import TNLean.MPS.MPDO.RFP.WindowMarginal
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique

/-!
# From a two-site reference bond to the physical ring

One test on the two-site marginal suffices to put every normalized ring
in the support of the commuting product. The logarithm of the two-site
bond defines a fixed interaction, including in the singular case.

See `docs/new-results/exact-mpdo-rfp-markov-gibbs.tex`, Steps 3 and 6.
-/

@[expose] public section

open Matrix ManyBody NormedSpace
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace MPOTensor.CommutingBond

variable {N d D : ℕ} {M : MPOTensor d D} (B : CommutingBond d)

theorem bondAt_posSemidef (hN : 2 ≤ N) (i : Fin N) : (B.bondAt hN i).PosSemidef :=
  posSemidef_placeAlong _ B.bond_pos

/-- All members of the ordered list of translates are positive. -/
theorem list_pos (hN : 2 ≤ N) :
    ∀ A ∈ List.ofFn (B.bondAt hN), A.PosSemidef := by
  intro A hA
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hA
  exact B.bondAt_posSemidef hN i

/-- The ordered list of translates is pairwise commuting. -/
theorem list_comm (hN : 2 ≤ N) :
    (List.ofFn (B.bondAt hN)).Pairwise fun A C ↦ A * C = C * A := by
  rw [List.pairwise_ofFn]
  exact fun i j _ ↦ B.bondAt_comm hN i j

theorem product_posSemidef (hN : 2 ≤ N) : (B.product hN).PosSemidef :=
  posSemidef_list_prod (B.list_pos hN) (B.list_comm hN)

/-- Continuous functional calculus on a two-site Hermitian bond is compatible
with cyclic placement. Finiteness of the spectrum suffices for arbitrary functions. -/
theorem cfc_bondAt (hN : 2 ≤ N) (i : Fin N) (f : ℝ → ℝ) :
    placeAlong (X := fun _ ↦ Fin d) (ringWindow hN i) (cfc f B.bond) =
      cfc f (B.bondAt hN i) := by
  let φ := placeAlongHom (X := fun _ ↦ Fin d) (ringWindow hN i)
  have hc : Continuous φ := LinearMap.continuous_of_finiteDimensional φ.toLinearMap
  exact StarAlgHomClass.map_cfc φ f B.bond (B.bond.finite_real_spectrum.continuousOn f)
    hc B.bond_pos.isHermitian (B.bondAt_posSemidef hN i).isHermitian

/-- The state is supported on the ring product if the two-site marginal
of the three-site ring is supported on the local bond. -/
theorem product_support_normalizedMPO (h : IsRFPViaTS M) (hM : IsMPDO M)
    (hs : B.bond_pos.supportProj * M.reducedBlockState 3 2 (by decide) =
      M.reducedBlockState 3 2 (by decide)) (hN : 2 < N) :
    (B.product_posSemidef hN.le).supportProj * normalizedMPO M N = normalizedMPO M N := by
  apply (normalizedMPO_posSemidef M N (hM N (by omega))).supportProj_list_prod_mul_of_trace_eq_zero
    (B.list_pos hN.le) (B.list_comm hN.le)
  intro A hA
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hA
  have he : 1 - (B.bondAt_posSemidef hN.le i).supportProj =
      placeAlong (X := fun _ ↦ Fin d) (ringWindow hN.le i) (1 - B.bond_pos.supportProj) := by
    rw [placeAlong_sub, placeAlong_one, PosSemidef.supportProj, PosSemidef.supportProj,
      IsHermitian.supportProj_eq_cfc, IsHermitian.supportProj_eq_cfc, B.cfc_bondAt]
  rw [he, trace_placeAlong_mul_normalizedMPO, h.reducedBlockState_eq hN (by decide : 2 < 3),
    Matrix.sub_mul, Matrix.one_mul, hs, sub_self, trace_zero]

/-- Fixed two-site interaction. The logarithm vanishes on the kernel. -/
noncomputable def interaction : ChainOperator d 2 := -CFC.log B.bond

theorem interaction_isHermitian : B.interaction.IsHermitian :=
  isHermitian_iff_isSelfAdjoint.mpr IsSelfAdjoint.log.neg

/-- The sum of translates of the same interaction on the physical ring. -/
noncomputable def hamiltonian (hN : 2 ≤ N) : ChainOperator d N :=
  ∑ i : Fin N, placeAlong (X := fun _ ↦ Fin d) (ringWindow hN i) B.interaction

theorem hamiltonian_isHermitian (hN : 2 ≤ N) : (B.hamiltonian hN).IsHermitian :=
  Matrix.isHermitian_sum _ fun _ _ ↦ isHermitian_placeAlong _ B.interaction_isHermitian

private theorem interaction_eq (hN : 2 ≤ N) (i : Fin N) :
    placeAlong (X := fun _ ↦ Fin d) (ringWindow hN i) B.interaction =
      -CFC.log (B.bondAt hN i) := by
  rw [interaction, placeAlong_neg, CFC.log, CFC.log, B.cfc_bondAt]

/-- The interaction translates commute even on the kernel of the product. -/
theorem interaction_commute (hN : 2 ≤ N) (i j : Fin N) :
    Commute (placeAlong (X := fun _ ↦ Fin d) (ringWindow hN i) B.interaction)
      (placeAlong (X := fun _ ↦ Fin d) (ringWindow hN j) B.interaction) := by
  rw [B.interaction_eq, B.interaction_eq]
  have hc : Commute (B.bondAt hN i) (B.bondAt hN j) := B.bondAt_comm hN i j
  exact ((hc.cfc_real Real.log).symm.cfc_real Real.log).symm.neg_left.neg_right

/-- On a subspace where the commuting product is faithful, the Gibbs
operator acts by that product. -/
theorem exp_neg_hamiltonian_mul (hN : 2 ≤ N)
    {ι : Type*} [Fintype ι] {V : Matrix (Fin N → Fin d) ι ℂ}
    {G : Matrix ι ι ℂ} (hg : G.PosDef) (hv : B.product hN * V = V * G) :
    exp (-B.hamiltonian hN) * V = V * G := by
  have he : -B.hamiltonian hN = ((List.ofFn (B.bondAt hN)).map CFC.log).sum := by
    simp only [hamiltonian, B.interaction_eq, Finset.sum_neg_distrib, neg_neg,
      List.map_ofFn, List.sum_ofFn, Function.comp_def]
  rw [he]
  exact exp_sum_log_mul_of_prod_mul (B.list_pos hN) (B.list_comm hN) hg hv

end MPOTensor.CommutingBond
