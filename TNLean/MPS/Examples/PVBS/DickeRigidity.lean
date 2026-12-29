/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.DickeRowSums
public import TNLean.Algebra.CyclicLayers
public import TNLean.Algebra.PairedLayers
public import QICLean.ManyBody.Dynamics.InteractionOperations

/-!
# Rigidity of interior Dicke ground states without frustration freeness

Let every interaction support be contained in a cyclic interval of
length `L`. If a Dicke ground state has at least `L`
particles and `L` holes, the entire symmetric subspace is ground.
This project result assumes neither translation invariance nor number
conservation nor that the individual terms are Hermitian. We require
positivity only of the total operator after shifting the ground energy.

The proof uses Boolean differences of local same-weight row sums. It
works on arbitrary sparse hypergraphs. The ring theorem removes all
extra size restrictions by descending in pair separation and by a
separate antipodal pairing argument at exactly half the ring length.
-/

@[expose] public section

noncomputable section

open Matrix ManyBody Finset
open scoped InnerProductSpace ComplexOrder

namespace MPSTensor.Dicke

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
  {T : ι → Finset V} {Φ : Interaction (fun _ : V ↦ Fin 2) T}
  {k L N : ℕ} {E : ℝ}

/-- The same-weight row sums through the selected layer are affine
in the number of marked spins, with one slope for the whole system. -/
theorem exists_affine_sectorRow (hs : SparseSupports T L) (b : Bool)
    (hk₀ : 0 < k) (hk' : k < Fintype.card V) (hk : k + L ≤ Fintype.card V)
    (hψ : state V (sectorWeight b (Fintype.card V) k) ∈ groundSpace Φ.hamiltonian E) :
    ∃ a : ℝ, ∀ A : Finset V, A.card ≤ k ∨ L ≤ k →
      sectorRow Φ.hamiltonian b A = E + ((A.card : ℝ) - k) * a := by
  simp only [LocalInteraction.hamiltonian, sectorRow_sum]
  refine hs.exists_affine (fun t ↦ isLocalOn_sectorRow (Φ.mem t) b) hk₀ hk' hk ?_
  intro A hA
  rw [← sectorRow_sum]
  exact sectorRow_of_mem_groundSpace b hψ A hA

omit [Fintype ι] in
/-- Convert affine row sums to a quadratic form on a whole weight
layer after subtracting the reference energy. -/
theorem inner_state_shift_of_sectorRow
    {H : Matrix (V → Fin 2) (V → Fin 2) ℂ} {b : Bool} {j : ℕ} {c : ℝ}
    (hj : j ≤ Fintype.card V)
    (h : ∀ A : Finset V, A.card = j → sectorRow H b A = E + c) :
    let u := state V (sectorWeight b (Fintype.card V) j)
    (⟪u, toEuclideanLin (H - (E : ℂ) • 1) u⟫_ℂ).re = ((Fintype.card V).choose j : ℝ) * c := by
  refine (sum_sectorRow (H - (E : ℂ) • 1) b hj).symm.trans ?_
  have he (A) (hA : A ∈ (univ : Finset V).powersetCard j) :
      sectorRow (H - (E : ℂ) • 1) b A = c := by
    rw [sectorRow_sub_smul_one, Complex.ofReal_re, h A (mem_powersetCard.mp hA).2]
    ring
  rw [sum_congr rfl he, sum_const, nsmul_eq_mul, card_powersetCard, card_univ]

private theorem ground_of_re_inner_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} {x : EuclideanSpace ℂ n} (hH : (H - (E : ℂ) • 1).PosSemidef)
    (hx : (⟪x, toEuclideanLin (H - (E : ℂ) • 1) x⟫_ℂ).re = 0) : x ∈ groundSpace H E := by
  rw [groundSpace_eq_ker, LinearMap.mem_ker]
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hx
  have he := hH.dotProduct_mulVec_nonneg x.ofLp
  apply WithLp.ofLp_injective
  exact hH.dotProduct_mulVec_zero_iff.mp
    (Complex.ext hx (Complex.nonneg_iff.mp he).2.symm)

omit [Fintype ι] in
private theorem all_states_of_affine {H : Matrix (V → Fin 2) (V → Fin 2) ℂ} {a : ℝ}
    (hk₀ : 0 < k) (hk' : k < Fintype.card V)
    (hH : (H - (E : ℂ) • 1).PosSemidef)
    (ha : ∀ A : Finset V, sectorRow H true A = E + ((A.card : ℝ) - k) * a)
    (j : ℕ) (hj : j ≤ Fintype.card V) : state V j ∈ groundSpace H E := by
  have h (m : ℕ) (hm : m ≤ Fintype.card V) :
      (⟪state V m, toEuclideanLin (H - (E : ℂ) • 1) (state V m)⟫_ℂ).re =
        ((Fintype.card V).choose m : ℝ) * (((m : ℝ) - k) * a) :=
    inner_state_shift_of_sectorRow (b := true) hm (fun A hA ↦ (ha A).trans
      (by rw [hA]))
  have hnonneg (m : ℕ) (hm : m ≤ Fintype.card V) : 0 ≤ ((m : ℝ) - k) * a := by
    have he := (isPositive_toEuclideanLin_iff.mpr hH).re_inner_nonneg_right (state V m)
    rw [RCLike.re_eq_complex_re, h m hm] at he
    exact nonneg_of_mul_nonneg_right he (Nat.cast_pos.mpr (Nat.choose_pos hm))
  have h₀ := hnonneg 0 (Nat.zero_le _)
  rw [Nat.cast_zero, zero_sub, neg_mul] at h₀
  have h₁ := hnonneg (Fintype.card V) le_rfl
  have ha₀ : a = 0 := le_antisymm
    (nonpos_of_mul_nonpos_right (neg_nonneg.mp h₀) (Nat.cast_pos.mpr hk₀))
    (nonneg_of_mul_nonneg_right h₁ (sub_pos.mpr (Nat.cast_lt.mpr hk')))
  exact ground_of_re_inner_eq_zero hH (by rw [h j hj, ha₀, mul_zero, mul_zero])

/-- **Rigidity at interior filling.** If every term is at most as large
as the minority population and the support family is sparse, one Dicke
ground vector forces all weights to be ground vectors. -/
theorem all_states_mem_groundSpace (hs : SparseSupports T L)
    (hk₀ : 0 < k) (hk' : k < Fintype.card V) (hl : L ≤ k) (hu : k + L ≤ Fintype.card V)
    (hH : (Φ.hamiltonian - (E : ℂ) • 1).PosSemidef)
    (hψ : state V k ∈ groundSpace Φ.hamiltonian E)
    (j : ℕ) (hj : j ≤ Fintype.card V) : state V j ∈ groundSpace Φ.hamiltonian E := by
  obtain ⟨a, ha⟩ := exists_affine_sectorRow hs true hk₀ hk' hu hψ
  exact all_states_of_affine (a := a) hk₀ hk' hH (fun A ↦ ha A (Or.inr hl)) j hj

omit [Fintype ι] in
private theorem finrank_of_all_states {H : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (h : ∀ j, j ≤ Fintype.card V → state V j ∈ groundSpace H E) :
    Fintype.card V + 1 ≤ Module.finrank ℂ (groundSpace H E) := by
  let e := (WithLp.linearEquiv 2 ℂ ((V → Fin 2) → ℂ)).symm
  have ht (j) (hj : j ∈ range (Fintype.card V + 1)) : j ≤ Fintype.card V :=
    Nat.le_of_lt_succ (mem_range.mp hj)
  rw [← card_range (Fintype.card V + 1), ← finrank_span_amplitude V _ ht,
    ← LinearEquiv.finrank_map_eq e]
  apply Submodule.finrank_mono
  rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
  rintro _ ⟨j, hj, rfl⟩
  exact h j (ht j hj)

/-- The symmetric ground space has dimension at least `N+1`. -/
theorem card_add_one_le_finrank_groundSpace (hs : SparseSupports T L)
    (hk₀ : 0 < k) (hk' : k < Fintype.card V) (hl : L ≤ k) (hu : k + L ≤ Fintype.card V)
    (hH : (Φ.hamiltonian - (E : ℂ) • 1).PosSemidef)
    (hψ : state V k ∈ groundSpace Φ.hamiltonian E) :
    Fintype.card V + 1 ≤ Module.finrank ℂ (groundSpace Φ.hamiltonian E) := by
  exact finrank_of_all_states (all_states_mem_groundSpace hs hk₀ hk' hl hu hH hψ)

omit [Fintype ι] in
private theorem all_states_of_mean {H : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hH : (H - (E : ℂ) • 1).PosSemidef)
    (hs : (∑ A, sectorRow H true A) = Fintype.card (Finset V) * E)
    (j : ℕ) (hj : j ≤ Fintype.card V) : state V j ∈ groundSpace H E := by
  let K := H - (E : ℂ) • 1
  have hz : (∑ A, sectorRow K true A) = 0 := by
    simp only [K, sectorRow_sub_smul_one, Complex.ofReal_re, sum_sub_distrib, sum_const,
      card_univ, nsmul_eq_mul, hs, sub_self]
  rw [← powerset_univ, sum_powerset, card_univ] at hz
  have hp (m : ℕ) (hm : m ∈ range (Fintype.card V + 1)) :
      0 ≤ ∑ A ∈ (univ : Finset V).powersetCard m, sectorRow K true A := by
    rw [sum_sectorRow _ true (Nat.le_of_lt_succ (mem_range.mp hm))]
    exact (isPositive_toEuclideanLin_iff.mpr hH).re_inner_nonneg_right _
  have he := (sum_eq_zero_iff_of_nonneg hp).mp hz j (mem_range.mpr (Nat.lt_succ_of_le hj))
  rw [sum_sectorRow _ true hj] at he
  exact ground_of_re_inner_eq_zero hH he

/-- An arbitrary perfect matching avoided by every interaction support
already rules out an isolated Dicke ground state at half filling. -/
theorem all_states_mem_groundSpace_of_pairing {p : Equiv.Perm V}
    (hp : Function.Involutive p) (hfix : ∀ i, p i ≠ i)
    (hT : ∀ t, ∀ i ∈ T t, p i ∉ T t) (hk : Fintype.card V = 2 * k)
    (hH : (Φ.hamiltonian - (E : ℂ) • 1).PosSemidef)
    (hψ : state V k ∈ groundSpace Φ.hamiltonian E)
    (j : ℕ) (hj : j ≤ Fintype.card V) : state V j ∈ groundSpace Φ.hamiltonian E := by
  refine all_states_of_mean hH ?_ j hj
  simp only [LocalInteraction.hamiltonian, sectorRow_sum]
  apply sum_eq_of_paired_layer hp hfix hT (fun t ↦ isLocalOn_sectorRow (Φ.mem t) true) hk
  intro A hA
  rw [← sectorRow_sum]
  exact sectorRow_of_mem_groundSpace true hψ A hA

variable [NeZero N]

/-- On a ring, all same-weight row sums are affine through the chosen
layer for any interaction with range strictly below half the volume. -/
theorem exists_affine_sectorRow_ring (e : V ≃ ZMod N) (hN : 2 * L < N)
    (hT : ∀ t, ZMod.FitsCyclicInterval e (T t) L) (b : Bool)
    (hk₀ : 0 < k) (hk' : k < N) (hk : k + L ≤ N)
    (hψ : state V (sectorWeight b (Fintype.card V) k) ∈ groundSpace Φ.hamiltonian E) :
    ∃ a : ℝ, ∀ A : Finset V, A.card ≤ k ∨ L ≤ k →
      sectorRow Φ.hamiltonian b A = E + ((A.card : ℝ) - k) * a := by
  simp only [LocalInteraction.hamiltonian, sectorRow_sum]
  refine ZMod.FitsCyclicInterval.exists_affine hN hT
    (fun t ↦ isLocalOn_sectorRow (Φ.mem t) b) hk₀ hk' hk ?_
  intro A hA
  rw [← sectorRow_sum]
  exact sectorRow_of_mem_groundSpace b hψ A hA

/-- **Ring rigidity at every volume.** One ground state of weight
`L ≤ k ≤ N-L` forces all Dicke weights to be ground states. The
interaction may be frustrated and need not preserve particle number. -/
theorem all_states_mem_groundSpace_ring (e : V ≃ ZMod N)
    (hT : ∀ t, ZMod.FitsCyclicInterval e (T t) L)
    (hk₀ : 0 < k) (hk' : k < N) (hl : L ≤ k) (hu : k + L ≤ N)
    (hH : (Φ.hamiltonian - (E : ℂ) • 1).PosSemidef)
    (hψ : state V k ∈ groundSpace Φ.hamiltonian E)
    (j : ℕ) (hj : j ≤ N) : state V j ∈ groundSpace Φ.hamiltonian E := by
  have he := (Fintype.card_congr e).trans (ZMod.card N)
  by_cases hN : 2 * L < N
  · obtain ⟨a, ha⟩ := exists_affine_sectorRow_ring e hN hT true hk₀ hk' hu hψ
    exact all_states_of_affine (a := a) hk₀ (by omega) hH (fun A ↦ ha A (Or.inr hl)) j (by omega)
  have hkl : k = L := by omega
  subst k
  refine all_states_of_mean hH ?_ j (by omega)
  simp only [LocalInteraction.hamiltonian, sectorRow_sum]
  refine ZMod.FitsCyclicInterval.sum_eq_half (by omega) hT
    (fun t ↦ isLocalOn_sectorRow (Φ.mem t) true) ?_
  intro A hA
  rw [← sectorRow_sum]
  exact sectorRow_of_mem_groundSpace true hψ A hA

/-- **No unique interior Dicke ground state.** The entire symmetric
subspace contributes to the ground degeneracy, including at half range. -/
theorem ring_card_add_one_le_finrank_groundSpace (e : V ≃ ZMod N)
    (hT : ∀ t, ZMod.FitsCyclicInterval e (T t) L)
    (hk₀ : 0 < k) (hk' : k < N) (hl : L ≤ k) (hu : k + L ≤ N)
    (hH : (Φ.hamiltonian - (E : ℂ) • 1).PosSemidef)
    (hψ : state V k ∈ groundSpace Φ.hamiltonian E) :
    N + 1 ≤ Module.finrank ℂ (groundSpace Φ.hamiltonian E) := by
  have he := (Fintype.card_congr e).trans (ZMod.card N)
  rw [← he]
  exact finrank_of_all_states fun j hj ↦
    all_states_mem_groundSpace_ring e hT hk₀ hk' hl hu hH hψ j (by omega)

end MPSTensor.Dicke
