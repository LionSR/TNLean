/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.LayerRefinement.Continuation
public import TNLean.MPS.FundamentalTheorem.Refinement.Prescribed
public import TNLean.MPS.Tensor.Physical.PhysicalRotation
import TNLean.MPS.Examples.LayerRefinement.ProbeBasis
import TNLean.MPS.FundamentalTheorem.Refinement.GridRefinement
import TNLean.MPS.CanonicalForm.Periodic.SectorNormalization
import TNLean.MPS.FundamentalTheorem.Refinement.RootIrreducibility
import TNLean.MPS.Tensor.Physical.PhysicalIndexMixing
import QICLean.Channel.KrausMap.KrausMap
import QICLean.Channel.KrausMap.CompletelyPositiveClosure
import QICLean.Channel.FixedPoint.MeanErgodic.MeanErgodicAdjoint
import QICLean.Channel.PSDConeAutomorphism.IrreduciblePositiveRoot

/-!
# Repeated physical refinement

For every first refining tensor, including nonminimal tensors, the
possible next steps are the same. Divisibility of the original
multiplicities by the product of the orders and the elementary
dimension condition for the second isometry are sufficient.

## References

* De las Cuevas, Schuch, Pérez-García, Cirac, *Continuum limits of matrix
  product states*, arXiv:1708.00880, Section II.
-/

@[expose] public section

open Matrix Finset

namespace MPSTensor.ReflectionShift

open Refinement

variable {ι : Type*} [Fintype ι]

local notation "Cfg" => (ι → Fin 4)
local notation "Bond" => Fin (4 ^ Fintype.card ι)
local notation "Mat" => Matrix Bond Bond ℂ
local notation "End" => Module.End ℂ Mat
local notation "code" => layerEquiv ι 4

open MPTensor

local notation "Letter" => Fin (2 ^ Fintype.card ι)

variable {t : ι → ℝ} {p q f D : ℕ}

private theorem periodic_root (ht : ∀ i, t i ∈ Set.Ioo 0 1) (hp : 0 < p)
    {R : MPSTensor f (4 ^ Fintype.card ι)}
    (h : Kraus.mapLM R ^ p = Kraus.mapLM (stack t)) : ∃ m, IsPeriodic m R := by
  have hi := isIrreducibleFamily_of_transferMap_eq_block (stack t) R p
    (isPeriodic_stack ht).irreducible (by rw [Kraus.transferMap_block, h])
  have htp := (Kraus.isPositiveMap_mapLM R).isTracePreservingMap_of_irreducible_pow hp
    (by rw [h]; exact (isChannel_stack ht).tp)
    (by rw [h]; exact isIrreducibleMap_stack ht)
  rw [isTracePreservingMap_iff_traceAdjointMap_one, Kraus.traceAdjointMap_mapLM] at htp
  apply exists_isPeriodic_of_irreducible_of_isLeftCanonical R hi
  simp only [Kraus.adjointMapLM_apply, Kraus.adjointMap_apply, Matrix.mul_one] at htp
  exact htp

/-- **No obstruction from the first choice.** For a given refining pair,
further refinement requires just space for the next isometry and divisibility
by the product of the two orders. No minimality or normalization is required
of the supplied fine tensor. -/
theorem refinement_extension_iff (ht : ∀ i, t i ∈ Set.Ioo 0 1) (hp : 0 < p) (hq : 0 < q)
    {A : MPSTensor f D} {W : Matrix (Fin p → Fin f) Letter ℂ} (hW : Wᴴ * W = 1)
    (h : SameMPV₂Pos (Kraus.block A p) (rotatePhysical W (stack t))) (g : ℕ) :
    (∃ V : Matrix (Fin q → Fin g) (Fin f) ℂ, IsRefinementIsometry A V) ↔
      f ≤ g ^ q ∧ ∀ u, p * q ∣ Nat.card {i // t i = u} := by
  obtain ⟨_, R, hA, hR⟩ :=
    exact_refinement_of_isPeriodic (isPeriodic_stack ht) A hp hW h
  have he : Kraus.mapLM R ^ p = Kraus.mapLM (stack t) := by
    rw [← Kraus.transferMap_block, hR, transferMap_kraus_isometry _ _ hW]
  obtain ⟨m, hm⟩ := periodic_root ht hp he
  have hc := cp_root_extension_iff ht hp hq (Kraus.isCPMap_mapLM R) he
  have hiff (V : Matrix (Fin q → Fin g) (Fin f) ℂ) :
      IsRefinementIsometry A V ↔ IsRefinementIsometry R V :=
    ⟨fun hV ↦ hV.of_sameMPV₂Pos hA, fun hV ↦ hV.of_sameMPV₂Pos hA.symm⟩
  simp_rw [hiff]
  classical
  have hg : LayerCut.HasProductGrid ι (Kraus.mapLM R * Kraus.mapLM R ^ (p - 1)) := by
    rw [← pow_succ', Nat.sub_add_cancel hp, he]
    exact hasProductGrid_stack ht
  obtain ⟨_, hr, _⟩ := hg.factors (Kraus.isCPMap_mapLM R) ((Kraus.isCPMap_mapLM R).pow _)
  rw [hr.refinement_iff hm hq, hc]

/-- On the same fine alphabet, the second step is possible precisely
when the product of the orders divides every original multiplicity. -/
theorem isPRefinable_fine_iff (ht : ∀ i, t i ∈ Set.Ioo 0 1) (hp : 0 < p) (hq : 0 < q)
    {A : MPSTensor f D} {W : Matrix (Fin p → Fin f) Letter ℂ} (hW : Wᴴ * W = 1)
    (h : SameMPV₂Pos (Kraus.block A p) (rotatePhysical W (stack t))) :
    IsPRefinable A q ↔ ∀ u, p * q ∣ Nat.card {i // t i = u} := by
  rw [isPRefinable_iff_exists_isometry, refinement_extension_iff ht hp hq hW h,
    and_iff_right (Nat.le_self_pow hq.ne' f)]

end MPSTensor.ReflectionShift
