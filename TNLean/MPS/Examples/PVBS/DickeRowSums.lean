/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.DickeSectors
public import TNLean.MPS.ParentHamiltonian.Gap.Fermion.Parity
public import TNLean.Algebra.SparseLayers
public import QICLean.ManyBody.Hamiltonian.KernelGap

/-!
# Local row sums on a fixed-weight sector

Restrict a matrix row to columns with the same occupation count, and
take the real part of its sum. This set function inherits the support
of the matrix even if the matrix does not conserve particle number.
Summing it over a local Hamming layer is a quadratic form, so a bound
on its average needs only the operator norm.
-/

@[expose] public section

noncomputable section

open Matrix ManyBody Finset
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace MPSTensor.Dicke

variable {V : Type*} [Fintype V] [DecidableEq V] {D A B : Finset V}
  {H : Matrix (V → Fin 2) (V → Fin 2) ℂ}

/-- Mark particles for `true`, holes for `false`. -/
def sectorConfig (b : Bool) : Finset V ≃ (V → Fin 2) :=
  if b then Fermion.occupiedEquiv.symm else
    (Equiv.mk (fun S : Finset V ↦ Sᶜ) (fun S ↦ Sᶜ) compl_compl compl_compl).trans
      Fermion.occupiedEquiv.symm

/-- Occupation count of a configuration with `j` marked sites. -/
def sectorWeight (b : Bool) (N j : ℕ) : ℕ := if b then j else N - j

theorem weight_sectorConfig (b : Bool) (A : Finset V) :
    weight (sectorConfig b A) = sectorWeight b (Fintype.card V) A.card := by
  have h (S : Finset V) : weight (Fermion.occupiedEquiv.symm S) = S.card :=
    congrArg Finset.card (Fermion.occupiedEquiv.apply_symm_apply S)
  cases b
  · exact (h Aᶜ).trans (card_compl A)
  · exact h A

omit [Fintype V] in
theorem sectorWeight_inj (b : Bool) {m n N : ℕ} (hm : m ≤ N) (hn : n ≤ N) :
    sectorWeight b N m = sectorWeight b N n ↔ m = n := by
  cases b <;> simp [sectorWeight]; omega

/-- The marked set records whether the bit agrees at a given site. -/
theorem sectorConfig_eq (b : Bool) (i : V) :
    sectorConfig b A i = sectorConfig b B i ↔ (i ∈ A ↔ i ∈ B) := by
  cases b <;> by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;>
    simp [sectorConfig, Fermion.occupiedEquiv, ha, hb]

/-- Real row sum restricted to columns of the same weight, with the
marked sites specified as a set. -/
def sectorRow (H : Matrix (V → Fin 2) (V → Fin 2) ℂ) (b : Bool) (A : Finset V) : ℝ :=
  ∑ B ∈ (univ : Finset V).powersetCard A.card,
    (H (sectorConfig b A) (sectorConfig b B)).re

/-- A supported row reduces to a sum over the support alone. -/
theorem sectorRow_eq_local (hH : H ∈ supportedOperators (fun _ : V ↦ Fin 2) D)
    (b : Bool) (A : Finset V) :
    sectorRow H b A = ∑ B ∈ D.powersetCard (A ∩ D).card,
      (H (sectorConfig b (A ∩ D)) (sectorConfig b B)).re := by
  let S := D.powersetCard (A ∩ D).card
  let g (B : Finset V) := B ∪ (A \ D)
  have hi : Set.InjOn g S := by
    have h (B : Finset V) (hb : B ∈ S) : g B ∩ D = B := by
      have hs := (mem_powersetCard.mp hb).1
      ext i
      simp only [g, mem_inter, mem_union, mem_sdiff]
      exact ⟨fun h ↦ h.1.resolve_right fun h' ↦ h'.2 h.2, fun h ↦ ⟨Or.inl h, hs h⟩⟩
    exact fun B hB C hC he ↦ (h B hB).symm.trans ((congrArg (· ∩ D) he).trans (h C hC))
  have hs : S.image g ⊆ (univ : Finset V).powersetCard A.card := by
    intro B hB
    obtain ⟨C, hC, rfl⟩ := mem_image.mp hB
    obtain ⟨ht, he⟩ := mem_powersetCard.mp hC
    refine mem_powersetCard.mpr ⟨subset_univ _, ?_⟩
    rw [show g C = _ from rfl, card_union_of_disjoint (disjoint_sdiff_self_right.mono_left ht), he]
    exact card_inter_add_card_sdiff A D
  have hz (B : Finset V) (hB : B ∈ (univ : Finset V).powersetCard A.card)
      (hb : B ∉ S.image g) : (H (sectorConfig b A) (sectorConfig b B)).re = 0 := by
    suffices ∃ i ∉ D, sectorConfig b A i ≠ sectorConfig b B i by
      rw [(mem_supportedOperators_iff.mp hH).1 _ _ this, Complex.zero_re]
    by_contra! hc
    have he : B \ D = A \ D := by
      ext i
      by_cases hd : i ∈ D
      · simp [hd]
      · simp [hd, (sectorConfig_eq b i).mp (hc i hd)]
    apply hb
    refine mem_image.mpr ⟨B ∩ D, mem_powersetCard.mpr ⟨inter_subset_right, ?_⟩, ?_⟩
    · have h := card_inter_add_card_sdiff B D
      rw [he, (mem_powersetCard.mp hB).2] at h
      exact Nat.add_right_cancel (h.trans (card_inter_add_card_sdiff A D).symm)
    · unfold g
      rw [← he]
      ext i
      simp only [mem_union, mem_inter, mem_sdiff]
      tauto
  rw [sectorRow, ← sum_subset hs hz, sum_image hi]
  refine sum_congr rfl fun B hb ↦ congrArg Complex.re ?_
  have hsB := (mem_powersetCard.mp hb).1
  apply (mem_supportedOperators_iff.mp hH).2
  all_goals
    intro i h
    rw [sectorConfig_eq]
    simp only [g, mem_inter, mem_union, mem_sdiff]
    grind

/-- The row sums are local functions on the Boolean lattice. -/
theorem isLocalOn_sectorRow (hH : H ∈ supportedOperators (fun _ : V ↦ Fin 2) D) (b : Bool) :
    IsLocalOn (sectorRow H b) D := by
  intro A B he
  have h : A ∩ D = B ∩ D := by
    ext i
    by_cases hi : i ∈ D
    · simp [hi, he i hi]
    · simp [hi]
  rw [sectorRow_eq_local hH, sectorRow_eq_local hH b B, h]

/-- The equal-amplitude vector of configurations with exactly `j` marked
sites, all drawn from `D`. -/
def markedLayer (D : Finset V) (b : Bool) (j : ℕ) :
    EuclideanSpace ℂ (V → Fin 2) :=
  WithLp.toLp 2 fun σ ↦ if (sectorConfig b).symm σ ∈ D.powersetCard j then 1 else 0

/-- Allowing marks anywhere recovers the Dicke vector for the sector. -/
theorem markedLayer_univ (b : Bool) {j : ℕ} (hj : j ≤ Fintype.card V) :
    markedLayer (univ : Finset V) b j = state V (sectorWeight b (Fintype.card V) j) := by
  ext σ
  obtain ⟨A, rfl⟩ := (sectorConfig b).surjective σ
  simp [markedLayer, state, amplitude, weight_sectorConfig,
    sectorWeight_inj b (card_le_univ A) hj]

/-- The squared norm counts allowed marked sets. -/
theorem norm_markedLayer_sq (D : Finset V) (b : Bool) (j : ℕ) :
    ‖markedLayer D b j‖ ^ 2 = (D.card.choose j : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq, ← (sectorConfig b).sum_comp]
  simp [markedLayer, ite_pow, apply_ite, -mem_powersetCard]

/-- The layer sum is the expectation of a supported operator with
all exterior sites unmarked. -/
theorem sum_sectorRow_local (hH : H ∈ supportedOperators (fun _ : V ↦ Fin 2) D)
    (b : Bool) (j : ℕ) :
    ∑ A ∈ D.powersetCard j, sectorRow H b A =
      (⟪markedLayer D b j, toEuclideanLin H (markedLayer D b j)⟫_ℂ).re := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change _ = (∑ σ, (H *ᵥ (markedLayer D b j).ofLp) σ * star (markedLayer D b j σ)).re
  rw [← (sectorConfig b).sum_comp, Complex.re_sum]
  simp only [markedLayer, WithLp.ofLp_toLp, Equiv.symm_apply_apply, star_ite, star_zero,
    star_one, mul_ite, mul_zero, mul_one, apply_ite Complex.re, Complex.zero_re,
    ← sum_filter, filter_mem_eq_inter, univ_inter]
  refine sum_congr rfl fun A ha ↦ ?_
  obtain ⟨hA, hc⟩ := mem_powersetCard.mp ha
  rw [sectorRow_eq_local hH, inter_eq_left.mpr hA, hc]
  unfold mulVec dotProduct
  rw [← (sectorConfig b).sum_comp, Complex.re_sum]
  simp only [Equiv.symm_apply_apply, mul_ite, mul_zero, mul_one,
    apply_ite Complex.re, Complex.zero_re, ← sum_filter, filter_mem_eq_inter, univ_inter]

/-- No factor depending on the Hilbert space dimension is lost when
controlling the local layer average by the operator norm. -/
theorem abs_sum_sectorRow_le (hH : H ∈ supportedOperators (fun _ : V ↦ Fin 2) D)
    (b : Bool) (j : ℕ) :
    |∑ A ∈ D.powersetCard j, sectorRow H b A| ≤ (D.card.choose j : ℝ) * ‖H‖ := by
  rw [sum_sectorRow_local hH, ← norm_markedLayer_sq D b j]
  let u := markedLayer D b j
  calc
    _ ≤ ‖⟪u, toEuclideanLin H u⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖u‖ * (‖H‖ * ‖u‖) :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        (l2_opNorm_mulVec H u.ofLp) (norm_nonneg _))
    _ = _ := by unfold u; ring

/-- The global layer sum is the energy of the unnormalized Dicke
state. The operator need not preserve the layer. -/
theorem sum_sectorRow (H : Matrix (V → Fin 2) (V → Fin 2) ℂ) (b : Bool)
    {j : ℕ} (hj : j ≤ Fintype.card V) :
    ∑ A ∈ (univ : Finset V).powersetCard j, sectorRow H b A =
      let u := state V (sectorWeight b (Fintype.card V) j)
      (⟪u, toEuclideanLin H u⟫_ℂ).re := by
  have hH : H ∈ supportedOperators (fun _ : V ↦ Fin 2) univ := by
    rw [supportedOperators_univ]
    trivial
  rw [sum_sectorRow_local hH, markedLayer_univ b hj]

/-- Row sums record the component of the eigenvector equation on
each individual configuration. -/
theorem sectorRow_of_mem_groundSpace {E : ℝ} (b : Bool) {k : ℕ}
    (hψ : state V (sectorWeight b (Fintype.card V) k) ∈ groundSpace H E)
    (A : Finset V) (hA : A.card = k) : sectorRow H b A = E := by
  have h := congrFun (mem_groundSpace_iff_mulVec.mp hψ) (sectorConfig b A)
  change (H *ᵥ (state V (sectorWeight b (Fintype.card V) k)).ofLp) (sectorConfig b A) =
    (E : ℂ) * state V (sectorWeight b (Fintype.card V) k) (sectorConfig b A) at h
  have hk := hA ▸ card_le_univ A
  unfold mulVec dotProduct at h
  rw [← (sectorConfig b).sum_comp] at h
  simp only [state, WithLp.ofLp_toLp, amplitude, weight_sectorConfig, hA,
    sectorWeight_inj b (card_le_univ _) hk, ↓reduceIte, mul_ite, mul_one, mul_zero,
    ← sum_filter] at h
  rw [sectorRow, powersetCard_eq_filter, powerset_univ, hA, ← Complex.re_sum, h, Complex.ofReal_re]

/-- Scalar shifts change every row sum by the same real amount. -/
theorem sectorRow_sub_smul_one (H : Matrix (V → Fin 2) (V → Fin 2) ℂ)
    (c : ℂ) (b : Bool) (A : Finset V) :
    sectorRow (H - c • 1) b A = sectorRow H b A - c.re := by
  simp [sectorRow, Matrix.one_apply, mul_ite, apply_ite Complex.re, sum_sub_distrib]

/-- Row sums commute with summing the local terms. -/
theorem sectorRow_sum {ι : Type*} [Fintype ι] (H : ι → Matrix (V → Fin 2) (V → Fin 2) ℂ)
    (b : Bool) (A : Finset V) :
    sectorRow (∑ t, H t) b A = ∑ t, sectorRow (H t) b A := by
  simp only [sectorRow, Matrix.sum_apply, Complex.re_sum]
  rw [sum_comm]

end MPSTensor.Dicke
