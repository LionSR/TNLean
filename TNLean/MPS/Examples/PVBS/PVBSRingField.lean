/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.PVBSRingThresholds
public import TNLean.MPS.Examples.PVBS.PVBSRingSectorGap
public import TNLean.MPS.Examples.PVBS.DickeField
public import TNLean.MPS.ParentHamiltonian.Gap.Fermion.Commutator
public import TNLean.MPS.ParentHamiltonian.Gap.Fermion.NumberPotential

/-!
# Exact finite-volume field response of the PVBS ring

A uniform field charging each hole shifts all energy levels in a fixed
particle sector by the same amount. Counting the addition thresholds
below and at the field identifies the full interval of minimizing
particle counts. The gap and multiplicity formulas include degenerate
sector minima, coincident thresholds, and the two-site ring.

These are project consequences of the quadratic spectrum.
-/

@[expose] public section

noncomputable section

open Matrix ManyBody ManyBody.Fermion Finset Real
open scoped ComplexOrder MatrixOrder Fin.NatCast

namespace MPSTensor

variable {N l u k : ℕ} {q : ℂ} {μ δ : ℝ}

/-- Lowest energy at particle number `k` after charging `μ` per hole. -/
def pvbsFieldCost (q : ℂ) (N : ℕ) (μ : ℝ) (k : ℕ) : ℝ :=
  pvbsRingSectorEnergy q N k + μ * ((N : ℝ) - k)

theorem pvbsFieldCost_sub (q : ℂ) (hN : 2 ≤ N) (μ : ℝ) (k : ℕ) :
    pvbsFieldCost q N μ (k + 1) - pvbsFieldCost q N μ k = pvbsRingThreshold q N k - μ := by
  rw [pvbsFieldCost, pvbsFieldCost, pvbsRingThreshold_eq_sub q hN, Nat.cast_add, Nat.cast_one]
  ring

/-- **Magnetization staircase.** All counts from the number of
thresholds strictly below the field to the number at or below the
field are minimizing, and no other counts minimize. -/
theorem pvbsFieldCost_minimumInterval (q : ℂ) (hN : 2 ≤ N) (μ : ℝ) :
    IsMinimumInterval (pvbsFieldCost q N μ) N
      ((range N).filter fun i ↦ pvbsRingThreshold q N i < μ).card
      ((range N).filter fun i ↦ pvbsRingThreshold q N i ≤ μ).card :=
  IsMinimumInterval.of_count (monotoneOn_pvbsRingThreshold q hN)
    (fun i _ ↦ pvbsFieldCost_sub q hN μ i)

/-- The interval can also be certified by the two bounding thresholds
and the thresholds between the endpoints. -/
theorem pvbsFieldCost_minimumInterval_iff (hN : 2 ≤ N) (hl : l ≤ u) (hu : u ≤ N) :
    IsMinimumInterval (pvbsFieldCost q N μ) N l u ↔
      (0 < l → pvbsRingThreshold q N (l - 1) < μ) ∧
      (∀ i, l ≤ i → i < u → pvbsRingThreshold q N i = μ) ∧
      (u < N → μ < pvbsRingThreshold q N u) := by
  have hb (h : 0 < l) : pvbsFieldCost q N μ l - pvbsFieldCost q N μ (l - 1) =
      pvbsRingThreshold q N (l - 1) - μ := by
    simpa only [Nat.sub_add_cancel h] using pvbsFieldCost_sub q hN μ (l - 1)
  constructor
  · intro hm
    refine ⟨fun h ↦ ?_, fun i hi hi' ↦ ?_, fun h ↦ ?_⟩
    · rw [← sub_neg, ← hb h]
      exact sub_neg.mpr (hm.lt_left h)
    · rw [← sub_eq_zero, ← pvbsFieldCost_sub q hN, hm.within i hi hi', sub_self]
    rw [← sub_pos, ← pvbsFieldCost_sub q hN]
    exact sub_pos.mpr (hm.after _ le_rfl h)
  rintro ⟨hb', hc, ha⟩
  refine IsMinimumInterval.of_monotone ?_ hl hu ?_ ?_ ?_
  · intro i hi j hj hij
    dsimp only
    rw [pvbsFieldCost_sub q hN, pvbsFieldCost_sub q hN]
    exact sub_le_sub (monotoneOn_pvbsRingThreshold q hN hi hj hij) le_rfl
  · intro h
    rw [← sub_neg, hb h]
    exact sub_neg.mpr (hb' h)
  · intro i hi hi'
    rw [← sub_eq_zero, pvbsFieldCost_sub q hN, hc _ hi hi', sub_self]
  intro h
  rw [← sub_pos, pvbsFieldCost_sub q hN]
  exact sub_pos.mpr (ha h)

variable [NeZero N]

/-- The original nearest-neighbour interaction and a uniform single-site
field. The energy convention keeps all terms positive for nonnegative field. -/
def pvbsRingWithField (q : ℂ) (N : ℕ) [NeZero N] (μ : ℝ) :
    Interaction (fun _ : Fin N ↦ Fin 2)
      (Sum.elim (fun i : Fin N ↦ (range 2).image fun j : ℕ ↦ i + (j : Fin N))
        (fun i : Fin N ↦ {i})) :=
  (parentRingInteraction (pvbsTensor q) 2 N).append (Dicke.uniformField _ false μ)

theorem pvbsRingWithField_term_bounds (q : ℂ) (hμ : 0 ≤ μ) (hμ' : μ ≤ 1) (i : Fin N ⊕ Fin N) :
    0 ≤ (pvbsRingWithField q N μ).term i ∧ (pvbsRingWithField q N μ).term i ≤ 1 := by
  cases i with
  | inl i =>
    have h := isStarProjection_parentRingInteraction_term (pvbsTensor q) 2 i
    exact ⟨h.nonneg, h.le_one⟩
  | inr i => exact ⟨Dicke.uniformField_nonneg false hμ i, Dicke.uniformField_le_one false hμ' i⟩

theorem hamiltonian_pvbsRingWithField (q : ℂ) (N : ℕ) [NeZero N] (μ : ℝ) :
    (pvbsRingWithField q N μ).hamiltonian =
      addNumberPotential (parentRingInteraction (pvbsTensor q) 2 N).hamiltonian
        (fun j ↦ μ * ((N : ℝ) - j)) := by
  rw [pvbsRingWithField, Interaction.hamiltonian_append, Dicke.hamiltonian_uniformField,
    addNumberPotential, Fintype.card_fin]
  congr 2
  funext σ
  have hs : (occupied σ).card ≤ N := (card_le_univ _).trans_eq (Fintype.card_fin N)
  change (μ : ℂ) * ↑(N - (occupied σ).card) = ↑(μ * ((N : ℝ) - (occupied σ).card))
  rw [Nat.cast_sub hs, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_natCast,
    Complex.ofReal_natCast]

/-- A periodic PVBS interaction preserves the exact particle count,
despite the change of boundary twist between the two parities. -/
theorem blockTriangular_hamiltonian_parentRingInteraction_pvbs (q : ℂ) (hN : 2 ≤ N) :
    (parentRingInteraction (pvbsTensor q) 2 N).hamiltonian.BlockTriangular
      (fun σ ↦ (occupied σ).card) := by
  intro σ τ h
  exact eq_zero_of_parity_quadratic (fun _ hp ↦
    ⟨_, fun _ hx ↦ hamiltonian_parentRingInteraction_pvbs_eq_quadratic q hN hp hx⟩) h.ne'

private theorem least_sector (q : ℂ) (hN : 2 ≤ N) (j : ℕ) (hj : j ≤ Fintype.card (Fin N)) :
    IsLeast {r : ℝ | Module.End.HasEigenvalue (toEuclideanLin
      (numberSector (parentRingInteraction (pvbsTensor q) 2 N).hamiltonian j)) (r : ℂ)}
        (pvbsRingSectorEnergy q N j) :=
  isLeast_numberSector_parentRingInteraction_pvbs q hN (by simpa using hj)

/-- **Full multiplicity in a uniform field.** At crossings all
minimizing particle counts contribute, with the degeneracies of the
individual sectors. -/
theorem finrank_groundSpace_pvbsRingWithField (hN : 2 ≤ N)
    (hm : IsMinimumInterval (pvbsFieldCost q N μ) N l u) :
    Module.finrank ℂ (ManyBody.groundSpace (pvbsRingWithField q N μ).hamiltonian
      (pvbsFieldCost q N μ l)) = ∑ j ∈ Icc l u, pvbsRingSectorMultiplicity q N j := by
  have hh := (posSemidef_hamiltonian_parentRingInteraction (pvbsTensor q) 2 N).isHermitian
  have hb := blockTriangular_hamiltonian_parentRingInteraction_pvbs q hN
  rw [hamiltonian_pvbsRingWithField, pvbsFieldCost,
    finrank_groundSpace_addNumberPotential_of_interval (f := fun j ↦ μ * ((N : ℝ) - j))
      hh hb (least_sector q hN) (l := l) (u := u) (by rw [Fintype.card_fin]; exact hm)]
  exact sum_congr rfl fun j hj ↦ finrank_groundSpace_numberSector_parentRingInteraction_pvbs
    q hN ((mem_Icc.mp hj).2.trans hm.upper)

/-- **Exact full gap in a uniform field.** Check at most two
neighbouring particle counts and the excitation gaps in the minimizing
sectors, even at coincident thresholds. -/
theorem isGapped_pvbsRingWithField_iff (hN : 2 ≤ N)
    (hm : IsMinimumInterval (pvbsFieldCost q N μ) N l u) :
    IsGapped (pvbsRingWithField q N μ).hamiltonian (pvbsFieldCost q N μ l) δ ↔
      (0 < l → δ ≤ μ - pvbsRingThreshold q N (l - 1)) ∧
      (u < N → δ ≤ pvbsRingThreshold q N u - μ) ∧
      ∀ j, l ≤ j → j ≤ u → IsGapped
        (numberSector (parentRingInteraction (pvbsTensor q) 2 N).hamiltonian j)
          (pvbsRingSectorEnergy q N j) δ := by
  have hh := (posSemidef_hamiltonian_parentRingInteraction (pvbsTensor q) 2 N).isHermitian
  have hb := blockTriangular_hamiltonian_parentRingInteraction_pvbs q hN
  rw [hamiltonian_pvbsRingWithField, pvbsFieldCost,
    isGapped_addNumberPotential_iff_of_interval (f := fun j ↦ μ * ((N : ℝ) - j))
      hh hb (least_sector q hN) (l := l) (u := u) (by rw [Fintype.card_fin]; exact hm),
    Fintype.card_fin]
  refine and_congr (forall_congr' fun h ↦ ?_) (and_congr (forall_congr' fun _ ↦ ?_) Iff.rfl)
  · have ht := pvbsFieldCost_sub q hN μ (l - 1)
    rw [Nat.sub_add_cancel h] at ht
    simp only [pvbsFieldCost] at ht
    constructor <;> intro <;> linarith
  exact iff_of_eq (congrArg (δ ≤ ·) (pvbsFieldCost_sub q hN μ u))

/-- If the energy of sector `k` is a simple ground level then the
field lies strictly between its two bounding thresholds. -/
theorem pvbsFieldCost_singleton_of_unique (hk : k ≤ N) (hN : 2 ≤ N) (hδ : 0 < δ)
    (hg : IsGapped (pvbsRingWithField q N μ).hamiltonian (pvbsFieldCost q N μ k) δ)
    (hr : Module.finrank ℂ (ManyBody.groundSpace (pvbsRingWithField q N μ).hamiltonian
      (pvbsFieldCost q N μ k)) = 1) :
    IsMinimumInterval (pvbsFieldCost q N μ) N k k := by
  have hh := (posSemidef_hamiltonian_parentRingInteraction (pvbsTensor q) 2 N).isHermitian
  have hb := blockTriangular_hamiltonian_parentRingInteraction_pvbs q hN
  have h (j : ℕ) (hj : j ≤ N) (hne : j ≠ k) : pvbsFieldCost q N μ k < pvbsFieldCost q N μ j := by
    rw [hamiltonian_pvbsRingWithField] at hg hr
    exact (lt_add_of_pos_right _ hδ).trans_le
      (le_cost_of_finrank_groundSpace_addNumberPotential_eq_one hh hb (least_sector q hN)
        (k := k) (by simpa using hk) (fun i ↦ μ * ((N : ℝ) - i))
        hg hr (j := j) (by simpa using hj) hne)
  rw [pvbsFieldCost_minimumInterval_iff hN le_rfl hk]
  refine ⟨fun h₀ ↦ ?_, fun i hi hi' ↦ (hi.not_gt hi').elim, fun hkN ↦ ?_⟩
  · have ht := pvbsFieldCost_sub q hN μ (k - 1)
    rw [Nat.sub_add_cancel h₀] at ht
    linarith [h (k - 1) (by omega) (by omega)]
  linarith [h (k + 1) hkN (by omega), pvbsFieldCost_sub q hN μ k]

end MPSTensor
