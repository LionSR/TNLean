/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WState
public import QICLean.ManyBody.Sites.CutMatrix
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Fin

/-!
# Excitation sectors on arbitrary finite sets of sites

A Dicke vector is the equal-amplitude sum over configurations of a given
Hamming weight. Its squared norm is the corresponding binomial coefficient.
Fixing the configuration on the complement of a region selects a single
local weight. The feasible local weights form an interval and the
corresponding columns give the full Schmidt support.

The one-excitation sector specializes to the W state of the RMP review,
arXiv:2011.12127, Appendix A. The arbitrary-weight statements are project results.
-/

@[expose] public section

noncomputable section

open ManyBody
open scoped BigOperators

namespace MPSTensor.Dicke

variable {V : Type*} [Fintype V]

/-- Number of occupied sites. -/
def weight (σ : V → Fin 2) : ℕ := (Finset.univ.filter fun i ↦ σ i = 1).card

/-- Computational-basis amplitudes of weight `k` on `V`. -/
def amplitude (V : Type*) [Fintype V] (k : ℕ) (σ : V → Fin 2) : ℂ :=
  if weight σ = k then 1 else 0

/-- The unnormalized vector of equal amplitudes on a fixed-weight sector. -/
def state (V : Type*) [Fintype V] (k : ℕ) : EuclideanSpace ℂ (V → Fin 2) :=
  WithLp.toLp 2 (amplitude V k)

/-- Consecutive numbering identifies these amplitudes with the chain convention. -/
theorem amplitude_fin (N k : ℕ) : amplitude (Fin N) k = weightIndicator N k := by
  funext σ
  simp only [amplitude, weight, weightIndicator, List.count_ofFn]
  rfl

/-- The occupation number is a sum of single-site indicators. -/
theorem weight_eq_sum (σ : V → Fin 2) : weight σ = ∑ i, if σ i = 1 then 1 else 0 := by
  simp [weight]

/-- There cannot be more excitations than sites. -/
theorem weight_le_card (σ : V → Fin 2) : weight σ ≤ Fintype.card V :=
  Finset.card_filter_le _ _

/-- The weights compatible with a cut into `R` and `S` sites at total weight `k`. -/
def sectors (R S k : ℕ) : Finset ℕ := Finset.Icc (k - S) (min R k)

/-- A weight is feasible precisely when both it and its complement fit. -/
theorem mem_sectors {R S k a : ℕ} :
    a ∈ sectors R S k ↔ a ≤ R ∧ a ≤ k ∧ k - a ≤ S := by
  rw [sectors, Finset.mem_Icc]
  omega

/-- The number of nonempty Schmidt sectors for any admissible total weight. -/
theorem card_sectors {R S k : ℕ} (hk : k ≤ R + S) :
    (sectors R S k).card = min (min R S) (min k (R + S - k)) + 1 := by
  rw [sectors, Nat.card_Icc]
  omega

variable [DecidableEq V]

/-- Counting binary configurations by their sets of occupied sites. -/
theorem card_weight (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) :
    (Finset.univ.filter fun σ : V → Fin 2 ↦ weight σ = k).card = (Fintype.card V).choose k := by
  rw [← Finset.card_univ, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun σ _ ↦ Finset.univ.filter fun i ↦ σ i = 1) ?_ ?_ ?_
  · intro σ hσ
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hσ).2⟩
  · intro σ _ τ _ h
    funext i
    have hf : σ i = 1 ↔ τ i = 1 := by
      simpa using (Finset.ext_iff.mp h i)
    omega
  · intro s hs
    let σ : V → Fin 2 := fun i ↦ if i ∈ s then 1 else 0
    have he : (Finset.univ.filter fun i ↦ σ i = 1) = s := by ext i; simp [σ]
    refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, he⟩
    exact congrArg Finset.card he |>.trans (Finset.mem_powersetCard.mp hs).2

/-- Every feasible weight is attained by some configuration. -/
theorem exists_weight_eq (V : Type*) [Fintype V] {k : ℕ} (hk : k ≤ Fintype.card V) :
    ∃ σ : V → Fin 2, weight σ = k := by
  classical
  obtain ⟨σ, hσ⟩ := Finset.card_pos.mp ((card_weight V k).symm ▸ Nat.choose_pos hk)
  exact ⟨σ, (Finset.mem_filter.mp hσ).2⟩

/-- The exact squared norm of the unnormalized Dicke vector. -/
theorem norm_state_sq (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) :
    ‖state V k‖ ^ 2 = ((Fintype.card V).choose k : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [state, amplitude, ite_pow, apply_ite, card_weight]

/-- Excitation counts add across an arbitrary cut. -/
theorem weight_cutEquiv_symm (D : Finset V)
    (σ : RegionConfig (fun _ : V ↦ Fin 2) D) (τ : ComplConfig (fun _ : V ↦ Fin 2) D) :
    weight ((cutEquiv (fun _ : V ↦ Fin 2) D).symm (σ, τ)) = weight σ + weight τ := by
  rw [weight_eq_sum, weight_eq_sum σ, weight_eq_sum τ,
    ← Fintype.sum_subtype_add_sum_subtype (fun i ↦ i ∈ D)]
  congr 1
  · exact Finset.sum_congr (by ext; simp) fun i _ ↦ by
      rw [cutEquiv_symm_apply_mem _ _ i.property]
  · exact Finset.sum_congr (by ext; simp) fun i _ ↦ by
      rw [cutEquiv_symm_apply_not_mem _ _ i.property]

/-- The coefficient of a cut is determined by the two local weights, on
arbitrary subsets of a finite set of qubits. -/
theorem cutMatrix_amplitude (D : Finset V) (k : ℕ)
    (σ : RegionConfig (fun _ : V ↦ Fin 2) D) (τ : ComplConfig (fun _ : V ↦ Fin 2) D) :
    cutMatrix D (amplitude V k) σ τ = if weight σ + weight τ = k then 1 else 0 := by
  rw [cutMatrix_apply, amplitude, weight_cutEquiv_symm]

/-- A feasible right configuration selects the corresponding local vector. -/
theorem cutMatrix_col_eq (D : Finset V) {k a : ℕ} (hak : a ≤ k)
    {τ : ComplConfig (fun _ : V ↦ Fin 2) D} (hτ : weight τ = k - a) :
    (cutMatrix D (amplitude V k)).col τ = amplitude D a := by
  funext σ
  rw [Matrix.col_apply, cutMatrix_amplitude, amplitude, hτ]
  exact if_congr (by omega) rfl rfl

/-- Exact support on an arbitrary subsystem, including empty cuts and weights
outside the physical range. -/
theorem span_cutMatrix_col (D : Finset V) (k : ℕ) :
    Submodule.span ℂ (Set.range (cutMatrix D (amplitude V k)).col) =
      Submodule.span ℂ (amplitude D '' ↑(sectors D.card (Fintype.card V - D.card) k)) := by
  have he : Fintype.card {i : V // i ∉ D} = Fintype.card V - D.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨τ, rfl⟩
    rw [SetLike.mem_coe]
    by_cases h : weight τ ≤ k ∧ k - weight τ ≤ D.card
    · have ht := weight_le_card τ
      rw [he] at ht
      exact Submodule.subset_span ⟨k - weight τ, mem_sectors.mpr (by omega),
        (cutMatrix_col_eq D (Nat.sub_le _ _) (by omega : weight τ = k - (k - weight τ))).symm⟩
    · have hz : (cutMatrix D (amplitude V k)).col τ = 0 := by
        funext σ
        have hs := weight_le_card σ
        rw [Fintype.card_coe] at hs
        rw [Matrix.col_apply, cutMatrix_amplitude, ite_eq_right (by omega)]
        rfl
      rw [hz]
      exact Submodule.zero_mem _
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨-, hak, has⟩ := mem_sectors.mp ha
    rw [← he] at has
    obtain ⟨τ, hτ⟩ := exists_weight_eq _ has
    exact Submodule.subset_span ⟨τ, cutMatrix_col_eq D hak hτ⟩

/-- Different attainable weights give linearly independent vectors. -/
theorem linearIndependent_amplitude (V : Type*) [Fintype V] (t : Finset ℕ)
    (ht : ∀ a ∈ t, a ≤ Fintype.card V) :
    LinearIndependent ℂ (fun a : t ↦ amplitude V a.val) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc a
  obtain ⟨σ, hσ⟩ := exists_weight_eq V (ht _ a.property)
  have h := congrFun hc σ
  rw [Finset.sum_apply, Finset.sum_eq_single a] at h
  · simpa [amplitude, hσ] using h
  · intro b _ hba
    simp [amplitude, hσ, show a.val ≠ b.val from fun e ↦ hba (Subtype.ext e.symm)]
  · simp

/-- The exact dimension of the space of Dicke amplitudes with weights in
a prescribed finite set. -/
theorem finrank_span_amplitude (V : Type*) [Fintype V] (t : Finset ℕ)
    (ht : ∀ a ∈ t, a ≤ Fintype.card V) :
    Module.finrank ℂ (Submodule.span ℂ (amplitude V '' ↑t)) = t.card := by
  rw [← Set.range_domRestrict]
  exact (finrank_span_eq_card (linearIndependent_amplitude V t ht)).trans (Fintype.card_coe t)

/-- Across every cut the Schmidt rank equals the number of feasible local
weights. The formula includes the zero vector when `k` exceeds the site count. -/
theorem cutRank_eq_card_sectors (D : Finset V) (k : ℕ) :
    cutRank D (amplitude V k) = (sectors D.card (Fintype.card V - D.card) k).card := by
  rw [cutRank, ← Matrix.finrank_span_range_col, span_cutMatrix_col, finrank_span_amplitude]
  intro a ha
  rw [Fintype.card_coe]
  exact (mem_sectors.mp ha).1

/-- Exact Schmidt rank, symmetric under exchanging the two sides or
exchanging excitations and holes. -/
theorem cutRank_eq_min (D : Finset V) {k : ℕ} (hk : k ≤ Fintype.card V) :
    cutRank D (amplitude V k) =
      min (min D.card (Fintype.card V - D.card)) (min k (Fintype.card V - k)) + 1 := by
  have he := Nat.add_sub_of_le (Finset.card_le_univ D)
  rw [cutRank_eq_card_sectors, card_sectors (by omega), he]

end MPSTensor.Dicke
