/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.DickeSectors
public import TNLean.MPS.ParentHamiltonian.Interaction.SchmidtParent
import QICLean.ManyBody.Hamiltonian.KernelGap

/-!
# Locality and degeneracy for frustration-free Dicke states

Let `N` be the number of sites and `L` the largest size of a support.
If every term annihilates the weight-`k` Dicke state, all smaller weights
are forced when `L ≤ N - k` and all larger weights are forced when `L ≤ k`.
For a unique nontrivial Dicke ground state one therefore needs
`L > max k (N - k)`. In particular a W state cannot be the unique
frustration-free ground state using any family of proper subsystems.

These project results hold on arbitrary support families, without spatial
symmetry, connectedness or a one-dimensional geometry.
-/

@[expose] public section

noncomputable section

open ManyBody Matrix
open scoped ComplexOrder

namespace MPSTensor.Dicke

/-- Weights forced by the weight-`k` local supports on at most `L` of `N` sites. -/
def forcedWeights (N k L : ℕ) : Finset ℕ :=
  Finset.Icc (if L ≤ N - k then 0 else k) (if L ≤ k then N else k)

variable {N L R j k : ℕ}

/-- Local support containment is equivalent to the two endpoint conditions
on excitation and hole counts. -/
theorem sectors_subset_iff_mem_forcedWeights (hk : k ≤ N) (hj : j ≤ N) (hR : R ≤ N) :
    sectors R (N - R) j ⊆ sectors R (N - R) k ↔ j ∈ forcedWeights N k R := by
  simp only [forcedWeights, Finset.mem_Icc, Finset.subset_iff, mem_sectors]
  constructor
  · intro h
    have h₁ := h (x := j - (N - R)) (by omega)
    have h₂ := h (x := min R j) (by omega)
    split_ifs <;> omega
  · intro h a ha
    split_ifs at h <;> omega

/-- More allowed sites can only remove forced weights. -/
theorem forcedWeights_antitone (hk : k ≤ N) : Antitone (forcedWeights N k) := by
  intro L R hLR a ha
  simp only [forcedWeights, Finset.mem_Icc] at ha ⊢
  split_ifs at * <;> omega

/-- Exact size of the unavoidable Dicke multiplet, displaying separately
the lower and upper weights that must also be present. -/
theorem card_forcedWeights (hk : k ≤ N) (L : ℕ) :
    (forcedWeights N k L).card =
      1 + (if L ≤ N - k then k else 0) + (if L ≤ k then N - k else 0) := by
  rw [forcedWeights, Nat.card_Icc]
  split_ifs <;> omega

variable {V ι : Type*} [Fintype V]

/-- A vector of definite, attainable weight belongs to a sum of Dicke lines
exactly when its own weight occurs. -/
theorem amplitude_mem_span_iff (V : Type*) [Fintype V] (hj : j ≤ Fintype.card V)
    (t : Finset ℕ) :
    amplitude V j ∈ Submodule.span ℂ (amplitude V '' ↑t) ↔ j ∈ t := by
  refine ⟨fun h ↦ ?_, fun hjt ↦ Submodule.subset_span ⟨j, hjt, rfl⟩⟩
  by_contra hjt
  obtain ⟨σ, hσ⟩ := exists_weight_eq V hj
  have hle : Submodule.span ℂ (amplitude V '' ↑t) ≤
      LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : V → Fin 2 ↦ ℂ) σ) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨l, hl, rfl⟩
    exact LinearMap.mem_ker.mpr (show amplitude V l σ = 0 by
      simp [amplitude, hσ, show j ≠ l from fun e ↦ hjt (e.symm ▸ hl)])
  have hzero : amplitude V j σ = 0 := LinearMap.mem_ker.mp (hle h)
  simp [amplitude, hσ] at hzero

variable [DecidableEq V] {T : ι → Finset V}

/-- Exact criterion for inclusion of the reduced supports at one region. -/
theorem span_cutMatrix_col_le_iff (D : Finset V)
    (hk : k ≤ Fintype.card V) (hj : j ≤ Fintype.card V) :
    Submodule.span ℂ (Set.range (cutMatrix D (amplitude V j)).col) ≤
        Submodule.span ℂ (Set.range (cutMatrix D (amplitude V k)).col) ↔
      j ∈ forcedWeights (Fintype.card V) k D.card := by
  rw [span_cutMatrix_col, span_cutMatrix_col,
    ← sectors_subset_iff_mem_forcedWeights hk hj (Finset.card_le_univ _)]
  refine ⟨fun h a ha ↦ ?_, fun h ↦ Submodule.span_mono (Set.image_mono h)⟩
  have haD : a ≤ Fintype.card D := by
    rw [Fintype.card_coe]
    exact (mem_sectors.mp ha).1
  exact (amplitude_mem_span_iff _ haD _).mp (h (Submodule.subset_span ⟨a, ha, rfl⟩))

/-- Exact test for a second Dicke vector to satisfy the same canonical
parent constraints, including on disconnected sets of sites. -/
theorem state_mem_zeroSpace_schmidtParent_iff (T : ι → Finset V)
    (hk : k ≤ Fintype.card V) (hj : j ≤ Fintype.card V) :
    state V j ∈ (Interaction.schmidtParent T (amplitude V k)).zeroSpace ↔
      ∀ i, j ∈ forcedWeights (Fintype.card V) k (T i).card := by
  rw [Interaction.mem_zeroSpace_schmidtParent_iff]
  exact forall_congr' fun i ↦ span_cutMatrix_col_le_iff _ hk hj

/-- An interaction annihilating one Dicke vector term by term must annihilate
the entire forced multiplet, irrespective of positivity. -/
theorem state_mem_zeroSpace_of_mem_forcedWeights (Φ : Interaction (fun _ : V ↦ Fin 2) T)
    (hk : k ≤ Fintype.card V) (hL : ∀ i, (T i).card ≤ L)
    (hψ : state V k ∈ Φ.zeroSpace) (hj : j ∈ forcedWeights (Fintype.card V) k L) :
    state V j ∈ Φ.zeroSpace := by
  have hjN : j ≤ Fintype.card V := by
    simp only [forcedWeights, Finset.mem_Icc] at hj
    split_ifs at hj <;> omega
  exact Interaction.zeroSpace_schmidtParent_le T (amplitude V k) Φ hψ
    ((state_mem_zeroSpace_schmidtParent_iff T hk hjN).mpr
      fun i ↦ forcedWeights_antitone hk (hL i) hj)

/-- A dimension lower bound on the common zero space, sharp for a connected
family of canonical local supports. -/
theorem card_forcedWeights_le_finrank_zeroSpace (Φ : Interaction (fun _ : V ↦ Fin 2) T)
    (hk : k ≤ Fintype.card V) (hL : ∀ i, (T i).card ≤ L)
    (hψ : state V k ∈ Φ.zeroSpace) :
    (forcedWeights (Fintype.card V) k L).card ≤ Module.finrank ℂ Φ.zeroSpace := by
  let e := (WithLp.linearEquiv 2 ℂ ((V → Fin 2) → ℂ)).symm
  have ht (j) (hj : j ∈ forcedWeights (Fintype.card V) k L) : j ≤ Fintype.card V := by
    simp only [forcedWeights, Finset.mem_Icc] at hj
    split_ifs at hj <;> omega
  rw [← finrank_span_amplitude V _ ht, ← LinearEquiv.finrank_map_eq e]
  apply Submodule.finrank_mono
  rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
  rintro _ ⟨j, hj, rfl⟩
  exact state_mem_zeroSpace_of_mem_forcedWeights Φ hk hL hψ hj

/-- Sharp necessary locality for uniqueness. With `k = 1` some term must act
on the entire system, even if the supports can be chosen arbitrarily. -/
theorem exists_large_support_of_finrank_zeroSpace_eq_one
    (Φ : Interaction (fun _ : V ↦ Fin 2) T) (hk : 0 < k) (hkN : k < Fintype.card V)
    (hψ : state V k ∈ Φ.zeroSpace) (huniq : Module.finrank ℂ Φ.zeroSpace = 1) :
    ∃ i, max k (Fintype.card V - k) < (T i).card := by
  by_contra! h
  have hbound := card_forcedWeights_le_finrank_zeroSpace Φ hkN.le h hψ
  rw [huniq, card_forcedWeights hkN.le] at hbound
  split_ifs at hbound <;> omega

/-- For a sum of positive terms the same obstruction follows just from the
global zero eigenvector and a one-dimensional kernel. -/
theorem exists_large_support_of_unique_zero_energy [Fintype ι]
    (Φ : Interaction (fun _ : V ↦ Fin 2) T) (hk : 0 < k) (hkN : k < Fintype.card V)
    (hpos : ∀ i, (Φ.term i).PosSemidef)
    (hψ : Φ.hamiltonian *ᵥ amplitude V k = 0)
    (huniq : Module.finrank ℂ (LinearMap.ker (toEuclideanLin Φ.hamiltonian)) = 1) :
    ∃ i, max k (Fintype.card V - k) < (T i).card := by
  refine exists_large_support_of_finrank_zeroSpace_eq_one Φ hk hkN
    ((Interaction.mem_zeroSpace_iff_hamiltonian_mulVec_eq_zero hpos).mpr hψ) ?_
  rw [Interaction.zeroSpace_eq_groundSpace hpos, groundSpace_zero]
  exact huniq

end MPSTensor.Dicke
