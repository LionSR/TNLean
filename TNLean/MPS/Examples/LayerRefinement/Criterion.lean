/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.LayerRefinement.Stack
public import TNLean.MPS.FundamentalTheorem.Refinement.Defs
import TNLean.MPS.FundamentalTheorem.Refinement.DivisibleOfRefinable
import TNLean.MPS.FundamentalTheorem.Refinement.LayerCycles
import QICLean.Channel.FixedPoint.MeanErgodic.MeanErgodicAdjoint
import QICLean.Channel.Irreducible.AdjointFamily
import QICLean.Channel.Schwarz.Closure
import QICLean.Channel.Schwarz.TwoPositive
import QICLean.Channel.PSDConeAutomorphism.IrreduciblePositiveRoot

/-!
# Exact refinement orders of stacks of reflection and shift tensors

A stack is \(p\)-refinable precisely when each parameter has multiplicity divisible
by \(p\). This also characterizes roots of the transfer map among all positive maps.
The positive root used in the obstruction may couple arbitrary layers. The converse
uses cyclic permutations of layers with equal parameters.

The refinement and channel definitions are those of arXiv:1708.00029, Section 4.1.

## References

* De las Cuevas, Cirac, Schuch, Pérez-García, *Irreducible forms of matrix product
  states: theory and applications*, arXiv:1708.00029, Section 4.1.
-/

@[expose] public section

open Matrix Finset

namespace MPSTensor.ReflectionShift

open Refinement

variable {ι : Type*} [Fintype ι] {t : ι → ℝ} {p : ℕ}

local notation "Bond" => Fin (4 ^ Fintype.card ι)
local notation "Mat" => Matrix Bond Bond ℂ
local notation "End" => Module.End ℂ Mat

/-- A positive root of the transfer map fixes the identity. -/
theorem positive_root_unital (ht : ∀ i, t i ∈ Set.Ioo 0 1) (hp : 0 < p)
    {F : End} (hF : IsPositiveMap F) (hpow : F ^ p = Kraus.mapLM (stack t)) : F 1 = 1 := by
  have htadj : IsTracePreservingMap (traceAdjointMap F) := by
    apply hF.traceAdjointMap.isTracePreservingMap_of_irreducible_pow hp
    · rw [← traceAdjointMap_pow, hpow, isTracePreservingMap_iff_traceAdjointMap_one,
        traceAdjointMap_traceAdjointMap]
      exact stack_one ht
    · rw [← traceAdjointMap_pow, hpow]
      exact (isIrreducibleMap_stack ht).traceAdjointMap (isChannel_stack ht).pos
  simpa only [traceAdjointMap_traceAdjointMap] using
    isTracePreservingMap_iff_traceAdjointMap_one.mp htadj

/-- A positive root permutes the clocks within each parameter group, with
exactly one non-unit weight per \(p\) layers in that group. -/
theorem positive_root_clocks (ht : ∀ i, t i ∈ Set.Ioo 0 1) (hp : 0 < p)
    {F : End} (hF : IsPositiveMap F) (hpow : F ^ p = Kraus.mapLM (stack t)) :
    ∃ (σ : Equiv.Perm ι) (a : ι → ℂ), (∀ i, coordNorm (a i) = 1) ∧
      (∀ i, F (Z i) = a i • Z (σ i)) ∧ (∀ i, t (σ i) = t i) ∧
      σ ^ p = 1 ∧
      (∀ i, ∑ r ∈ range p, (if ‖a ((σ ^ r) i) ^ 2‖ = 1 then 0 else 1 : ℕ) = 1) ∧
      ∀ g : ℝ → ℕ, ∑ i, g (t i) = p * ∑ i, g (t i) * (if ‖a i ^ 2‖ = 1 then 0 else 1) := by
  have hc (u : ι → Fin 4) : ∃ x, ∀ i, coord i x = u i :=
    ⟨layerEquiv ι 4 u, fun i ↦ by simp [coord]⟩
  have hs (i : ι) (X : Mat) (he : (F ^ p) X = clockRate (t i) • X) :
      X ∈ Submodule.span ℂ (Set.range Z) := by
    rw [hpow] at he
    exact Submodule.span_mono (Set.image_subset_range Z _) (mem_clock_span ht (ht i) he)
  obtain ⟨σ, a, ha, he, htσ, hcσ, hwin, hg⟩ := count_of_clock_modes hF
    (positive_root_unital ht hp hF hpow) hp hc Z (fun _ ↦ rfl)
    (fun i ↦ coordNorm_clockRate (ht i)) (fun i ↦ norm_clockRate_sq_ne (ht i))
    (by rw [hpow]; exact stack_Z ht) hs
  refine ⟨σ, a, ha, he, fun i ↦ clockRate_injective (htσ i), hcσ, hwin, fun g ↦ ?_⟩
  simpa [clockRate] using hg fun z ↦ g z.im

/-- Even a positive root forces divisibility of each separate multiplicity. -/
theorem dvd_multiplicity_of_positive_root (ht : ∀ i, t i ∈ Set.Ioo 0 1) (hp : 0 < p)
    {F : End} (hF : IsPositiveMap F) (hpow : F ^ p = Kraus.mapLM (stack t)) (u : ℝ) :
    p ∣ Nat.card {i // t i = u} := by
  classical
  obtain ⟨_, _, _, _, _, _, _, hg⟩ := positive_root_clocks ht hp hF hpow
  specialize hg fun r ↦ if r = u then 1 else 0
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [sum_boole, Nat.cast_id] at hg
  exact ⟨_, hg⟩

/-- The exact refinement orders for this primitive family, with arbitrary bond
dimension allowed in the refining tensor as in arXiv:1708.00029, Eq. (13). -/
theorem isPRefinable_iff (ht : ∀ i, t i ∈ Set.Ioo 0 1) (hp : 0 < p) :
    IsPRefinable (stack t) p ↔ ∀ u, p ∣ Nat.card {i // t i = u} := by
  refine ⟨fun h ↦ ?_, isPRefinable_layerProduct_of_dvd_fibers hp tensor t⟩
  obtain ⟨F, hF, he⟩ := isPDivisibleChannel_of_isPRefinable_of_isPeriodic _
    (isPeriodic_stack ht) hp h
  exact dvd_multiplicity_of_positive_root ht hp hF.pos he.symm

/-- The same criterion governs channel roots. -/
theorem isPDivisibleChannel_iff (ht : ∀ i, t i ∈ Set.Ioo 0 1) (hp : 0 < p) :
    IsPDivisibleChannel (Kraus.mapLM (stack t)) p ↔ ∀ u, p ∣ Nat.card {i // t i = u} := by
  refine ⟨fun ⟨_, hF, he⟩ ↦ dvd_multiplicity_of_positive_root ht hp hF.pos he.symm, ?_⟩
  exact fun h ↦ isPDivisibleChannel_of_isPRefinable_of_isPeriodic _ (isPeriodic_stack ht) hp
    ((isPRefinable_iff ht hp).mpr h)

/-- Allowing positive roots without complete positivity or normalization
does not enlarge the set of possible orders. -/
theorem positive_root_iff (ht : ∀ i, t i ∈ Set.Ioo 0 1) (hp : 0 < p) :
    (∃ F : End, IsPositiveMap F ∧ F ^ p = Kraus.mapLM (stack t)) ↔
      ∀ u, p ∣ Nat.card {i // t i = u} := by
  refine ⟨fun ⟨_, hF, he⟩ ↦ dvd_multiplicity_of_positive_root ht hp hF he, fun h ↦ ?_⟩
  obtain ⟨F, hF, he⟩ := (isPDivisibleChannel_iff ht hp).mpr h
  exact ⟨F, hF.pos, he.symm⟩

/-- Stacking \(k\) identical copies permits exactly the refinement orders dividing \(k\). -/
theorem isPRefinable_copies_iff {u : ℝ} (hu : u ∈ Set.Ioo 0 1) (k : ℕ) (hp : 0 < p) :
    IsPRefinable (stack (fun _ : Fin k ↦ u)) p ↔ p ∣ k := by
  classical
  rw [isPRefinable_iff (fun _ ↦ hu) hp]
  constructor
  · intro h
    simpa using h u
  · intro h v
    by_cases he : u = v <;> simp [he, h]

end MPSTensor.ReflectionShift
