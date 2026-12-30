/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.DickeFluctuations
public import TNLean.MPS.ParentHamiltonian.Gap.GraphVariationalBound

/-!
# A locality bound on the spectral gap above Dicke states

The energy of a density fluctuation is controlled by the ordinary graph
Dirichlet form on the sites. Each interaction contributes a clique, weighted
by its operator norm after an arbitrary scalar shift. The estimate is
uniform in the filling. For one excitation, one hole, or interactions on
at most three sites the coefficient improves by a factor of two.

Only the total Hamiltonian has to be Hermitian. The terms need not be
positive, conserve particle number or annihilate the Dicke vector. Ground
state degeneracy is allowed within the permutation-invariant subspace.

These are project results.
-/

@[expose] public section

noncomputable section

open Matrix ManyBody
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator

namespace MPSTensor.Dicke

variable {V ι : Type*} [Fintype V] [DecidableEq V] {D : Finset V} {i j : V} {k : ℕ}
  {H : Matrix (V → Fin 2) (V → Fin 2) ℂ} {E Δ : ℝ}

private theorem inner_pinPair_eq_zero_of_support
    (hH : H ∈ supportedOperators (fun _ : V ↦ Fin 2) D) {a b c d : Fin 2}
    (h : ∀ σ τ : V → Fin 2, weight σ = k → weight τ = k →
      σ i = a → σ j = b → τ i = c → τ j = d → (∀ v, v ∉ D → σ v = τ v) → False) :
    ⟪pinPair k i j a b, toEuclideanLin H (pinPair k i j c d)⟫_ℂ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change (H *ᵥ (pinPair k i j c d).ofLp) ⬝ᵥ star (pinPair k i j a b).ofLp = 0
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  by_cases hσ : σ i = a ∧ σ j = b ∧ weight σ = k
  · apply mul_eq_zero_of_left
    refine Finset.sum_eq_zero fun τ _ ↦ ?_
    by_cases hτ : τ i = c ∧ τ j = d ∧ weight τ = k
    · apply mul_eq_zero_of_left
      by_contra hne
      exact h σ τ hσ.2.2 hτ.2.2 hσ.1 hσ.2.1 hτ.1 hτ.2.1 fun v hv ↦
        by_contra fun hdiff ↦ hne (apply_eq_zero_of_mem_supportedOperators hH hv hdiff)
    · simp only [pinPair, WithLp.ofLp_toLp, amplitude]
      split_ifs <;> simp
      grind
  · suffices pinPair k i j a b σ = 0 by simp [this]
    simp only [pinPair, WithLp.ofLp_toLp, amplitude]
    split_ifs <;> grind

omit [DecidableEq V] in
private theorem two_changes {σ τ : V → Fin 2}
    (hij : i ≠ j) (hσ : weight σ = k) (hτ : weight τ = k)
    (hi : σ i = 0) (hj : σ j = 0) (hi' : τ i = 1) (hj' : τ j = 1)
    (he : ∀ v, v ∉ D → σ v = τ v) :
    2 ≤ k ∧ k + 2 ≤ Fintype.card V ∧ 4 ≤ D.card := by
  classical
  let A := Finset.univ.filter fun v ↦ σ v = 1
  let B := Finset.univ.filter fun v ↦ τ v = 1
  have ha : A.card = k := hσ
  have hb : B.card = k := hτ
  have hl : 2 ≤ (B \ A).card := by
    rw [← Finset.card_pair hij]
    apply Finset.card_le_card
    simp [Finset.insert_subset_iff, A, B, hi, hj, hi', hj']
  have hu : (B \ A).card + A.card ≤ Fintype.card V := by
    rw [← Finset.card_union_of_disjoint (Finset.sdiff_disjoint)]
    exact Finset.card_le_univ _
  have hd : (B \ A).card + (A \ B).card ≤ D.card := by
    rw [← Finset.card_union_of_disjoint (Finset.sdiff_disjoint.mono_right Finset.sdiff_subset)]
    refine Finset.card_le_card fun v hv ↦ by_contra fun h ↦ ?_
    simp [A, B, he v h] at hv
  have := Finset.card_le_card (Finset.sdiff_subset (s := B) (t := A))
  have := Finset.card_sdiff_comm (ha.trans hb.symm)
  omega

private theorem inner_shift {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (c : ℂ) {x y : EuclideanSpace ℂ n} (h : ⟪x, y⟫_ℂ = 0) :
    ⟪x, toEuclideanLin (A - c • 1) y⟫_ℂ = ⟪x, toEuclideanLin A y⟫_ℂ := by
  have he : toEuclideanLin (1 : Matrix n n ℂ) y = y := by
    change WithLp.toLp 2 ((1 : Matrix n n ℂ) *ᵥ y.ofLp) = y
    simp
  rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, he,
    inner_sub_right, inner_smul_right, h, mul_zero, sub_zero]

/-- Subtracting one use of the eigenvector equation cancels every matrix
element except transitions between complementary assignments. -/
theorem inner_occupiedAt_sub (hH : H.IsHermitian) (hψ : state V k ∈ groundSpace H E)
    (i j : V) :
    (⟪occupiedAt k i, toEuclideanLin (H - (E : ℂ) • 1) (occupiedAt k j)⟫_ℂ).re =
      (⟪pinPair k i j 1 0, toEuclideanLin H (pinPair k i j 0 1)⟫_ℂ).re -
      (⟪pinPair k i j 0 0, toEuclideanLin H (pinPair k i j 1 1)⟫_ℂ).re := by
  let K := H - (E : ℂ) • 1
  let A := toEuclideanLin K
  have hK : K.IsHermitian := hH.sub (isHermitian_one.smul (by simp [IsSelfAdjoint]))
  have hS := isSymmetric_toEuclideanLin_iff.mpr hK
  have hψ' : A (state V k) = 0 := by rwa [groundSpace_eq_ker, LinearMap.mem_ker] at hψ
  have hz : (⟪state V k, A (pinPair k i j 1 1)⟫_ℂ).re = 0 := by
    rw [← hS, hψ', inner_zero_left, Complex.zero_re]
  have he : (⟪pinPair k i j 1 1, A (pinPair k i j 0 1)⟫_ℂ).re =
      (⟪pinPair k i j 0 1, A (pinPair k i j 1 1)⟫_ℂ).re := by
    rw [← hS]
    exact inner_re_symm (𝕜 := ℂ) (A (pinPair k i j 1 1)) (pinPair k i j 0 1)
  rw [← inner_shift H (E : ℂ) (inner_pinPair_eq_zero (by decide : (1 : Fin 2) ≠ 0 ∨
    (0 : Fin 2) ≠ 1)), ← inner_shift H (E : ℂ)
    (inner_pinPair_eq_zero (by decide : (0 : Fin 2) ≠ 1 ∨ (0 : Fin 2) ≠ 1))]
  rw [state_eq_sum_pinPair k i j] at hz
  rw [occupiedAt_left k i j, occupiedAt_right k i j]
  simp only [inner_add_left, map_add, inner_add_right, Complex.add_re] at hz ⊢
  dsimp only [A, K] at hz he
  linarith only [hz, he]

/-- A term can couple occupations `00` and `11` only if there are two
particles, two holes and at least four sites available to move them. -/
def pairFactor (N k r : ℕ) : ℝ :=
  if 2 ≤ k ∧ k + 2 ≤ N ∧ 4 ≤ r then 2 else 1

private theorem norm_inner_le_shift {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (c : ℂ) {x y : EuclideanSpace ℂ n} (h : ⟪x, y⟫_ℂ = 0) :
    ‖⟪x, toEuclideanLin A y⟫_ℂ‖ ≤ ‖x‖ * ‖y‖ * ‖A - c • 1‖ := by
  rw [← inner_shift A c h, mul_assoc, mul_comm ‖y‖]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (l2_opNorm_mulVec _ y.ofLp) (norm_nonneg _))

private theorem pair_energy_le (hH : H ∈ supportedOperators (fun _ : V ↦ Fin 2) D)
    (c : ℂ) (hij : i ≠ j) (hk : 0 < k) :
    -((⟪pinPair k i j 1 0, toEuclideanLin H (pinPair k i j 0 1)⟫_ℂ).re -
      (⟪pinPair k i j 0 0, toEuclideanLin H (pinPair k i j 1 1)⟫_ℂ).re) ≤
      pairCount (Fintype.card V) k *
        (if i ∈ D ∧ j ∈ D then pairFactor (Fintype.card V) k D.card * ‖H - c • 1‖ else 0) := by
  split
  · have h₁ : -(⟪pinPair k i j 1 0, toEuclideanLin H (pinPair k i j 0 1)⟫_ℂ).re ≤
        pairCount (Fintype.card V) k * ‖H - c • 1‖ := by
      rw [← Complex.neg_re, ← norm_pinPair_mul_eq hij hk]
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_neg]
      exact norm_inner_le_shift H c (inner_pinPair_eq_zero (by decide))
    unfold pairFactor
    split
    · have h₂ : (⟪pinPair k i j 0 0, toEuclideanLin H (pinPair k i j 1 1)⟫_ℂ).re ≤
          pairCount (Fintype.card V) k * ‖H - c • 1‖ := by
        refine (Complex.re_le_norm _).trans ?_
        refine (norm_inner_le_shift H c (inner_pinPair_eq_zero (by decide))).trans ?_
        exact mul_le_mul_of_nonneg_right (norm_pinPair_mul_le k hij) (norm_nonneg _)
      linarith only [h₁, h₂]
    · rename_i hnot
      have hz : ⟪pinPair k i j 0 0, toEuclideanLin H (pinPair k i j 1 1)⟫_ℂ = 0 :=
        inner_pinPair_eq_zero_of_support hH fun _ _ e f g h u v w ↦
          hnot (two_changes hij e f g h u v w)
      rwa [hz, Complex.zero_re, sub_zero, one_mul]
  · rename_i hnot
    have hz {a b x y : Fin 2} (ha : a ≠ x) (hb : b ≠ y) :
        ⟪pinPair k i j a b, toEuclideanLin H (pinPair k i j x y)⟫_ℂ = 0 := by
      apply inner_pinPair_eq_zero_of_support hH
      intro σ τ _ _ e f g h he
      exact hnot ⟨by_contra fun hi ↦ ha (e.symm.trans ((he i hi).trans g)),
        by_contra fun hj ↦ hb (f.symm.trans ((he j hj).trans h))⟩
    rw [hz (by decide : (1 : Fin 2) ≠ 0) (by decide : (0 : Fin 2) ≠ 1),
      hz (by decide : (0 : Fin 2) ≠ 1) (by decide : (0 : Fin 2) ≠ 1)]
    simp

variable [Fintype ι] {T : ι → Finset V} {Φ : Interaction (fun _ : V ↦ Fin 2) T}

private theorem sum_cliques (T : ι → Finset V) (w : ι → ℝ) (f : V → V → ℝ) :
    ∑ i, ∑ j, f i j * (∑ t, if i ∈ T t ∧ j ∈ T t then w t else 0) =
      ∑ t, w t * ∑ i ∈ T t, ∑ j ∈ T t, f i j := by
  simp_rw [Finset.mul_sum]
  conv_lhs =>
    arg 2; ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hfilter : Finset.univ.filter (fun i ↦ i ∈ T t) = T t := by ext; simp
  simp only [ite_and, mul_ite, mul_zero, ← Finset.ite_sum_zero, ← Finset.sum_filter, hfilter,
    mul_comm (w t)]

/-- A weighted Dirichlet bound on arbitrary finite sites. If the ground
space is permutation invariant pointwise and contains a Dicke vector
of nontrivial weight, any mean-zero profile tests the spectral gap.
The scalars `c t` allow independent centering of each local term. -/
theorem gap_le_cliques (hk : 0 < k) (hkN : k < Fintype.card V)
    (hH : Φ.hamiltonian.IsHermitian) (hgap : IsGapped Φ.hamiltonian E Δ)
    (hψ : state V k ∈ groundSpace Φ.hamiltonian E)
    (hsymm : ∀ ψ ∈ groundSpace Φ.hamiltonian E, Function.FactorsThrough (WithLp.ofLp ψ) weight)
    (c : ι → ℂ) (z : V → ℂ) (hz : ∑ i, z i = 0) :
    2 * Δ * (∑ i, ‖z i‖ ^ 2) ≤
      ∑ t, pairFactor (Fintype.card V) k (T t).card * ‖Φ.term t - c t • 1‖ *
        ∑ i ∈ T t, ∑ j ∈ T t, ‖z i - z j‖ ^ 2 := by
  rw [← sum_cliques T (fun t ↦ pairFactor (Fintype.card V) k (T t).card *
    ‖Φ.term t - c t • 1‖) (fun i j ↦ ‖z i - z j‖ ^ 2)]
  refine hgap.graph_variational_bound hH (occupiedAt k) _ (pairCount_pos hk hkN)
    (fun _ _ hij ↦ inner_occupiedAt_of_ne hij hk) ?_ ?_ ?_ z hz
  · rw [sum_occupiedAt]
    exact Submodule.smul_mem _ _ hψ
  · intro ψ hψ'
    obtain ⟨j⟩ := Fintype.card_pos_iff.mp (hk.trans hkN)
    exact ⟨_, fun i ↦ inner_occupiedAt_eq (hsymm ψ hψ') k i j⟩
  · intro i j hij
    rw [inner_occupiedAt_sub hH hψ]
    simp only [LocalInteraction.hamiltonian, map_sum, LinearMap.sum_apply, inner_sum,
      Complex.re_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ ↦ pair_energy_le (Φ.mem t) (c t) hij hk

omit [DecidableEq V] in
/-- A state proportional to a Dicke vector is permutation invariant. -/
theorem factorsThrough_weight_of_mem_span_state {ψ : EuclideanSpace ℂ (V → Fin 2)}
    (hψ : ψ ∈ Submodule.span ℂ {state V k}) : Function.FactorsThrough ψ.ofLp weight := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hψ
  intro σ τ he
  simp [state, amplitude, he]

/-- The bound applies in particular to an arbitrary Hamiltonian with a
unique Dicke ground state. No symmetry is assumed on the operator. -/
theorem gap_le_cliques_of_unique (hk : 0 < k) (hkN : k < Fintype.card V)
    (hH : Φ.hamiltonian.IsHermitian) (hgap : IsGapped Φ.hamiltonian E Δ)
    (hgs : groundSpace Φ.hamiltonian E = Submodule.span ℂ {state V k})
    (c : ι → ℂ) (z : V → ℂ) (hz : ∑ i, z i = 0) :
    2 * Δ * (∑ i, ‖z i‖ ^ 2) ≤
      ∑ t, pairFactor (Fintype.card V) k (T t).card * ‖Φ.term t - c t • 1‖ *
        ∑ i ∈ T t, ∑ j ∈ T t, ‖z i - z j‖ ^ 2 := by
  apply gap_le_cliques hk hkN hH hgap _ _ c z hz
  · rw [hgs]
    exact Submodule.mem_span_singleton_self _
  · rw [hgs]
    exact fun _ ↦ factorsThrough_weight_of_mem_span_state

end MPSTensor.Dicke
