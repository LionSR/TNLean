/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.DickeSchmidt
public import TNLean.MPS.Examples.PVBS.DickeParent
public import TNLean.MPS.ParentHamiltonian.Interaction.RingAverage
public import TNLean.Algebra.CycleDirichlet

/-!
# Homogeneous, reflection-invariant and number-preserving representatives

The Dicke projection is invariant under permutations of the sites and
supported in a single charge block. When testing whether a gap can be
attained it therefore suffices to consider a single repeated positive
term that respects reflection and conserves the number of particles.
The supports and the centred term norms of the initial interaction can
be very nonuniform.
-/

@[expose] public section

noncomputable section

open Matrix Finset ManyBody
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace MPSTensor.Dicke

variable {V W : Type*} [Fintype V] [Fintype W] {k : ℕ} {E δ : ℝ}

/-- Orthogonal projection onto the Dicke line, or zero for an empty layer. -/
def stateProjection (V : Type*) [Fintype V] (k : ℕ) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  vecMulVec (normalizedState V k).ofLp (star (normalizedState V k).ofLp)

theorem stateProjection_apply (σ τ : V → Fin 2) :
    stateProjection V k σ τ =
      if weight σ = k ∧ weight τ = k then (((Fintype.card V).choose k : ℂ))⁻¹ else 0 := by
  by_cases hσ : weight σ = k
  · by_cases hτ : weight τ = k
    · simp [stateProjection, vecMulVec, normalizedState, state, amplitude, hσ, hτ, ← mul_inv,
        ← Complex.ofReal_mul]
    · simp [stateProjection, vecMulVec, normalizedState, state, amplitude, hτ]
  simp [stateProjection, vecMulVec, normalizedState, state, amplitude, hσ]

theorem permuteSites_stateProjection (e : Equiv.Perm V) (k : ℕ) :
    permuteSites e (stateProjection V k) = stateProjection V k := by
  ext σ τ
  simp only [permuteSites, submatrix_apply, stateProjection_apply, weight_comp_equiv]

variable [DecidableEq V]

theorem gapBounds_stateProjection_iff {H : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hk : k ≤ Fintype.card V) (hδ : 0 < δ) :
    GapBounds H (stateProjection V k) E δ ↔ H.IsHermitian ∧ IsGapped H E δ ∧
      ManyBody.groundSpace H E = Submodule.span ℂ {state V k} := by
  have hp := Nat.choose_pos hk
  rw [stateProjection, gapBounds_vecMulVec_iff (norm_normalizedState hk) hδ, normalizedState,
    Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero (by positivity)))]

omit [DecidableEq V] in
/-- Equal particle counts can be checked locally when the outside
configurations agree. -/
theorem weight_eq_iff_comp (w : W ↪ V) {σ τ : V → Fin 2}
    (h : ∀ v, (∀ u, w u ≠ v) → σ v = τ v) :
    weight σ = weight τ ↔ weight (σ ∘ w) = weight (τ ∘ w) := by
  classical
  have he (σ : V → Fin 2) :
      weight σ = weight (σ ∘ w) +
        ∑ v ∈ (univ.map w)ᶜ, if σ v = 1 then 1 else 0 := by
    rw [weight_eq_sum, ← Finset.sum_add_sum_compl (univ.map w), sum_map, weight_eq_sum]
    rfl
  have ho : (∑ v ∈ (univ.map w)ᶜ, if σ v = 1 then 1 else 0) =
      ∑ v ∈ (univ.map w)ᶜ, if τ v = 1 then 1 else 0 := by
    refine sum_congr rfl fun v hv ↦ ?_
    rw [h v (by simpa using hv)]
  rw [he σ, he τ, ho, add_left_inj]

/-- Pinching by the total charge commutes with placement on any set of sites. -/
theorem coordinateBlockPinch_weight_placeAlong (w : W ↪ V)
    (A : Matrix (W → Fin 2) (W → Fin 2) ℂ) :
    coordinateBlockPinch weight (placeAlong (X := fun _ ↦ Fin 2) w A) =
      placeAlong (X := fun _ ↦ Fin 2) w (coordinateBlockPinch weight A) := by
  ext σ τ
  rw [coordinateBlockPinch, placeAlong_apply, placeAlong_apply]
  by_cases h : ∀ v, (∀ u, w u ≠ v) → σ v = τ v
  · simp only [ite_eq_left h, coordinateBlockPinch, weight_eq_iff_comp w h]
    rfl
  simp [h]

open Fin.CommRing

variable {N R : ℕ} [NeZero N]

theorem coordinateBlockPinch_weight_translationInvariant (hR : R ≤ N)
    (A : Matrix (Fin R → Fin 2) (Fin R → Fin 2) ℂ) :
    coordinateBlockPinch weight (Interaction.translationInvariant N A).hamiltonian =
      (Interaction.translationInvariant N (coordinateBlockPinch weight A)).hamiltonian := by
  simp only [Interaction.hamiltonian_translationInvariant_of_le _ hR,
    coordinateBlockPinch_sum, coordinateBlockPinch_weight_placeAlong]

theorem fitsCyclicInterval_iff_ringWindow {T : Finset (Fin N)} (hR : R ≤ N) :
    ZMod.FitsCyclicInterval (ZMod.finEquiv N).toEquiv T R ↔
      ∃ a : Fin N, T ⊆ univ.map (ringWindow hR a) := by
  simp only [ZMod.FitsCyclicInterval, map_ringWindow]
  refine (ZMod.finEquiv N).symm.toEquiv.exists_congr_left.trans ?_
  refine exists_congr fun a ↦ ?_
  have he (i : ℕ) : (ZMod.finEquiv N).symm ((ZMod.finEquiv N) a + i) = a + i := by simp
  exact iff_of_eq (congrArg (fun f ↦ T ⊆ (range R).image f) (funext he))

/-- **Symmetry reduction at fixed gap.** The upper bound on the sum of
the distances from scalar matrices gives a bound on the spectral width
of one representative window term. -/
theorem exists_symmetric_of_gapBounds {ι : Type*} [Fintype ι] {S : ι → Finset (Fin N)}
    (Φ : Interaction (fun _ : Fin N ↦ Fin 2) S) (hR : R ≤ N)
    (hS : ∀ t, ZMod.FitsCyclicInterval (ZMod.finEquiv N).toEquiv (S t) R)
    (hH : Φ.hamiltonian.IsHermitian) (hg : GapBounds Φ.hamiltonian (stateProjection (Fin N) k) E δ)
    (c : ι → ℂ) {b : ℝ} (hc : 2 * ∑ t, ‖Φ.term t - c t • 1‖ ≤ N * b) :
    ∃ (A : Matrix (Fin R → Fin 2) (Fin R → Fin 2) ℂ) (F : ℝ),
      0 ≤ A ∧ A ≤ b • 1 ∧ permuteSites Fin.revPerm A = A ∧
      (∀ σ τ, weight σ ≠ weight τ → A σ τ = 0) ∧
      GapBounds (Interaction.translationInvariant N A).hamiltonian
        (stateProjection (Fin N) k) F δ := by
  obtain ⟨A, F, h₀, h₁, hr, h⟩ := Φ.exists_reversalInvariant_of_gapBounds hR
    (fun t ↦ (fitsCyclicInterval_iff_ringWindow hR).mp (hS t)) hH hg
    (fun _ ↦ permuteSites_stateProjection _ _) (permuteSites_stateProjection _ _) c hc
  refine ⟨coordinateBlockPinch weight A, F,
    (Matrix.nonneg_iff_posSemidef.mp h₀).coordinateBlockPinch weight |>.nonneg, ?_, ?_, ?_, ?_⟩
  · simpa only [coordinateBlockPinch_smul, coordinateBlockPinch_one] using
      coordinateBlockPinch_mono weight h₁
  · ext σ τ
    have he := congrArg (fun M ↦ M σ τ) hr
    simp only [permuteSites, submatrix_apply] at he
    simp only [permuteSites, submatrix_apply, coordinateBlockPinch, weight_comp_equiv, he]
  · intro σ τ hn
    simp [coordinateBlockPinch, hn]
  rw [← coordinateBlockPinch_weight_translationInvariant hR]
  refine h.pinch _ fun σ τ hn ↦ ?_
  rw [stateProjection_apply, ite_eq_right (fun e ↦ hn (e.1.trans e.2.symm))]


theorem trace_stateProjection (hk : k ≤ Fintype.card V) :
    (stateProjection V k).trace = 1 := by
  rw [stateProjection, trace_vecMulVec, ← EuclideanSpace.inner_eq_star_dotProduct,
    inner_self_eq_norm_sq_to_K, norm_normalizedState hk]
  simp

theorem isStarProjection_stateProjection (hk : k ≤ Fintype.card V) :
    IsStarProjection (stateProjection V k) :=
  Matrix.isStarProjection_vecMulVec_of_norm_eq_one (norm_normalizedState hk)

theorem stateProjection_mul_ne {j : ℕ} (h : j ≠ k) :
    stateProjection V j * stateProjection V k = 0 := by
  ext σ τ
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine sum_eq_zero fun u _ ↦ ?_
  by_cases hu : weight u = j
  · simp [stateProjection_apply, hu, h]
  simp [stateProjection_apply, hu]

variable {H K : Matrix (V → Fin 2) (V → Fin 2) ℂ}

theorem mul_stateProjection_of_mem_groundSpace (h : state V k ∈ ManyBody.groundSpace H E) :
    H * stateProjection V k = E • stateProjection V k := by
  rw [mem_groundSpace_iff_mulVec] at h
  rw [stateProjection, Matrix.mul_vecMulVec, ← Complex.coe_smul,
    ← Matrix.smul_vecMulVec]
  congr 1
  rw [normalizedState, WithLp.ofLp_smul, mulVec_smul, h, smul_comm]

/-- Compare the eigenvalues of two ordered operators on a common Dicke vector. -/
theorem le_of_mul_stateProjection (hk : k ≤ Fintype.card V) (h : H ≤ K)
    (he : H * stateProjection V k = E • stateProjection V k)
    (hf : K * stateProjection V k = δ • stateProjection V k) : E ≤ δ := by
  have hp := isStarProjection_stateProjection hk
  have ht := (Matrix.le_iff.mp (star_left_conjugate_le_conjugate h
    (stateProjection V k))).trace_nonneg
  rw [hp.isSelfAdjoint.star_eq, Matrix.mul_assoc, hf, Matrix.mul_assoc, he,
    Matrix.mul_smul, Matrix.mul_smul, hp.isIdempotentElem.eq,
    trace_sub, trace_smul, trace_smul, trace_stateProjection hk, ← Complex.coe_smul,
    ← Complex.coe_smul, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    sub_nonneg, Complex.le_def] at ht
  exact ht.1

/-- Full permutation symmetry and charge conservation diagonalize a
positive matrix on the Dicke lines, with nonnegative eigenvalues. -/
theorem exists_mul_stateProjection_of_symmetric (hk : k ≤ Fintype.card V) (hH : 0 ≤ H)
    (hp : ∀ e : Equiv.Perm V, permuteSites e H = H)
    (hc : ∀ σ τ, weight σ ≠ weight τ → H σ τ = 0) :
    ∃ x : ℝ, 0 ≤ x ∧ H * stateProjection V k = x • stateProjection V k := by
  obtain ⟨a, ha⟩ := exists_weight_eq V hk
  let z := (H *ᵥ amplitude V k) a
  have he : H *ᵥ amplitude V k = z • amplitude V k := by
    funext σ
    by_cases hσ : weight σ = k
    · obtain ⟨e, he⟩ := exists_perm_of_weight_eq (hσ.trans ha.symm)
      rw [Pi.smul_apply, amplitude, ite_eq_left hσ, smul_eq_mul, mul_one, ← he]
      refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl (Fin 2))) _ _ fun τ ↦ ?_
      change H (a ∘ e) τ * amplitude _ _ τ =
        H a (τ ∘ e.symm) * amplitude _ _ (τ ∘ e.symm)
      have hm := congrArg (fun M ↦ M a (τ ∘ e.symm)) (hp e)
      simp only [permuteSites, submatrix_apply, Function.comp_assoc, Equiv.symm_comp_self,
        Function.comp_id] at hm
      rw [hm, amplitude, amplitude, weight_comp_equiv]
    rw [Pi.smul_apply, amplitude, ite_eq_right hσ, smul_zero]
    refine sum_eq_zero fun τ _ ↦ ?_
    by_cases hτ : weight τ = k
    · exact mul_eq_zero_of_left (hc σ τ (fun e ↦ hσ (e.trans hτ))) _
    simp [amplitude, hτ]
  have hd : H *ᵥ (normalizedState V k).ofLp = z • (normalizedState V k).ofLp := by
    simp only [normalizedState, WithLp.ofLp_smul, state, mulVec_smul, he]
    rw [smul_comm]
  have hn := (Matrix.nonneg_iff_posSemidef.mp hH).dotProduct_mulVec_nonneg
    (normalizedState V k).ofLp
  rw [hd, dotProduct_smul, dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
    inner_self_eq_norm_sq_to_K, norm_normalizedState hk, RCLike.ofReal_one, one_pow, smul_eq_mul,
    mul_one, Complex.nonneg_iff] at hn
  refine ⟨z.re, hn.1, ?_⟩
  rw [stateProjection, Matrix.mul_vecMulVec, hd, Matrix.smul_vecMulVec, ← Complex.coe_smul,
    show (z.re : ℂ) = z by exact Complex.ext rfl hn.2]

end MPSTensor.Dicke
