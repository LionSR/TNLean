/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Action.VacuumProjection
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Exterior records and enclosing pairs

The two exterior lists of unmatched brackets are read nearest first.
The difference of their skipped lengths is determined almost surely, since
the right list would otherwise be eventually periodic. Only absence
of atoms of the right list is needed. Independence of the two lists
would be incorrect.

Once the displacements agree, enclosing the field by a matched pair
uses the same dimension average as a closed line on a ring.
-/

@[expose] public section

noncomputable section

open Module MeasureTheory

namespace MPOTensor

namespace EnclosingPair

variable {α : Type*}

/-- The two exterior records agree on tails with displacement h.
The lengths skipped on the two sides can be different. -/
def offset (h : ℤ) : Set ((ℕ → α) × (ℕ → α)) :=
  ⋃ i : ℕ, ⋃ j : ℕ, {_p | (j : ℤ) - i = h} ∩
    ⋂ k : ℕ, {p | p.1 (i + k) = p.2 (j + k)}

theorem mem_offset (h : ℤ) (p : (ℕ → α) × (ℕ → α)) :
    p ∈ offset h ↔ ∃ i j : ℕ, (j : ℤ) - i = h ∧ ∀ k, p.1 (i + k) = p.2 (j + k) := by
  simp only [offset, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]

theorem measurableSet_offset [MeasurableSpace α] [MeasurableEq α] (h : ℤ) :
    MeasurableSet (offset (α := α) h) := by
  refine MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦
    MeasurableSet.inter ?_ (MeasurableSet.iInter fun k ↦ ?_)
  · by_cases eq : (j : ℤ) - i = h <;> simp [eq]
  · exact measurableSet_eq_fun ((measurable_pi_apply _).comp measurable_fst)
      ((measurable_pi_apply _).comp measurable_snd)

variable [Finite α]

private theorem repeated (i j : ℕ) (lt : i < j) :
    {r : ℕ → α | ∀ k, r (i+k) = r (j+k)}.Countable := by
  let S := {r : ℕ → α | ∀ k, r (i+k) = r (j+k)}
  let read (x : S) (t : Fin j) := x.val t.val
  have inj : Function.Injective read := by
    intro x y h
    apply Subtype.ext
    funext n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n < j
      · exact congrFun h ⟨n, hn⟩
      · have earlier := ih (i + (n - j)) (by omega)
        rw [x.property (n-j), y.property (n-j), Nat.add_sub_of_le (by omega : j ≤ n)] at earlier
        exact earlier
  let : Finite S := Finite.of_injective read inj
  exact Set.countable_coe_iff.mp inferInstance

private theorem ambiguous :
    {r : ℕ → α | ∃ l : ℕ → α, ∃ h g : ℤ, h ≠ g ∧ (l,r) ∈ offset h ∧
        (l,r) ∈ offset g}.Countable := by
  have cnt : (⋃ i : ℕ, ⋃ j : ℕ, ⋃ _ : i < j,
      {r : ℕ → α | ∀ k, r (i+k) = r (j+k)}).Countable :=
    Set.countable_iUnion fun i ↦ Set.countable_iUnion fun j ↦
      Set.countable_iUnion fun h ↦ repeated i j h
  apply cnt.mono
  rintro r ⟨l, h, g, ne, l1, l2⟩
  obtain ⟨i, j, h1, e1⟩ := (mem_offset _ _).mp l1
  obtain ⟨u, v, h2, e2⟩ := (mem_offset _ _).mp l2
  have eq (k : ℕ) : r (j + u + k) = r (v + i + k) := by
    simpa only [add_assoc, add_left_comm i u] using
      (e1 (u+k)).symm.trans ((show l (i+(u+k)) = l (u+(i+k)) by rw [add_left_comm]).trans
        (e2 (i+k)))
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  by_cases lt : j + u < v + i
  · exact ⟨j+u, v+i, lt, eq⟩
  · exact ⟨v+i, j+u, by omega, fun k ↦ (eq k).symm⟩

/-- Exterior offsets of distinct heights have zero overlap. The right
tail can be arbitrarily correlated with the left one. -/
theorem unique_offset [MeasurableSpace α] (μ : Measure ((ℕ → α) × (ℕ → α)))
    (atomless : ∀ r, μ {p | p.2 = r} = 0) :
    ∀ᵐ p ∂μ, ∀ h g, p ∈ offset h → p ∈ offset g → h = g := by
  let S := {r : ℕ → α | ∃ l : ℕ → α, ∃ h g : ℤ, h ≠ g ∧ (l,r) ∈ offset h ∧
    (l,r) ∈ offset g}
  have hS : S.Countable := ambiguous
  let : Countable S := Set.countable_coe_iff.mpr hS
  have zero : μ (⋃ r : S, {p | p.2 = r.val}) = 0 :=
    measure_iUnion_null fun r ↦ atomless _
  rw [ae_iff]
  refine measure_mono_null ?_ zero
  rintro ⟨l, r⟩ bad
  simp only [Set.mem_ofPred_eq] at bad
  push Not at bad
  obtain ⟨h, g, h1, h2, ne⟩ := bad
  exact Set.mem_iUnion.mpr ⟨⟨r, l, h, g, ne, h1, h2⟩, rfl⟩

end EnclosingPair

variable {ι H K : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {N : ι → ι → ι → ℕ} {e : ι} {dual : ι → ι}
  {O : ι → End ℂ H} {L R : ι → H →ₗ[ℂ] K}

/-- A matched pair in the regular distribution annihilates every line
precisely when there is no nonzero vector which passes every simple. -/
theorem IsOpenPairing.enclosing_zero_iff
    (h : IsOpenPairing N O L R) (hN : IsFusionRing N e dual)
    (ho : ∀ a b, O a * O b = ∑ c, (N a b c : ℂ) • O c) :
    fusionAverage N O = 0 ↔ ∀ x, (∀ a, R a x = L a x) → x = 0 := by
  constructor
  · intro eq x inv
    have hfix := (h.invariant_iff hN ho x).mpr inv
    simpa [eq] using hfix.symm
  · intro only
    exact LinearMap.ext fun x ↦ only _ ((h.invariant_iff hN ho _).mp
      (LinearMap.congr_fun (hN.fusionAverage_idempotent ho).eq x))

end MPOTensor
