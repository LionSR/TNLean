/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.QuasiLocalFlow.ArcEdgeFamily
public import TNLean.MPS.Symmetry.QuasiLocalFlow.EdgeOperatorEstimates
public import TNLean.MPS.Symmetry.QuasiLocalFlow.GroundStateFlow
import QICLean.Analysis.Metric.ShortChains
import QICLean.Analysis.Norm.MatrixToEuclidean
import QICLean.ManyBody.Hamiltonian.SpectralFlow.GroundProjection
import TNLean.MPS.Symmetry.QuasiLocalFlow.GroundStateEdgeOperators

/-!
# Factor systems of gapped symmetric ground states on a ring

Let `ψ` be the unique ground state of a gapped nearest-neighbour Hamiltonian on a ring that commutes
with an on-site symmetry `u` of a group `G`. The product of `u g` over an arc acts on `ψ` by
contractions near the two ends of the arc, and those at the first end multiply on `ψ` with a factor
system `ω : G × G → U(1)`, up to an error that decays exponentially in the radius of the
neighbourhoods. No matrix product form of `ψ` is assumed.

Along a continuous path of gapped symmetric interactions these factor systems change by a
coboundary, up to an error that is a stretched exponential in the radius times a power of the length
of the ring. The path may have infinite length. On a ring of `N` sites it is replaced by a chain of
points with consecutive distances of order `1 / N`; the number of points is bounded by a power of
`N`, and the spectral flow of each short segment carries the edge operators of one ground state to
those of the next.

## Main definitions

* `MPSTensor.arcSymmetry`: the product of the symmetry over an arc.
* `MPSTensor.IsEdgeFactor`: a factor system of the edge operators of a state on a ring.

## Main results

* `MPSTensor.exists_isEdgeFactor`: every gapped symmetric ground state has a factor system.
* `MPSTensor.exists_factorClose_of_continuousOn`: its invariance along a continuous path.
-/

@[expose] public section

open scoped Matrix InnerProductSpace Matrix.Norms.L2Operator
open MPTensor Matrix ManyBody Set

namespace MPSTensor

universe w

variable {d N : ℕ} {G : Type*} [Group G]

/-- The product of the on-site symmetry over the arc `[a, b]`, as an operator on the Hilbert space
of the ring. -/
noncomputable def arcSymmetry (u : G →* unitaryGroup (Fin d) ℂ) (a b : Fin N) (g : G) :
    MPVSpace (Fin d) N →L[ℂ] MPVSpace (Fin d) N :=
  toEuclideanCLM (n := Fin N → Fin d) (𝕜 := ℂ)
    (regionOp (u g : Matrix (Fin d) (Fin d) ℂ) (Finset.Icc a b))

theorem arcSymmetry_mem_unitary (u : G →* unitaryGroup (Fin d) ℂ) (a b : Fin N) (g : G) :
    arcSymmetry u a b g ∈ unitary (MPVSpace (Fin d) N →L[ℂ] MPVSpace (Fin d) N) :=
  toEuclideanCLM_mem_unitary (regionOp_mem_unitaryGroup (u g).property _)

theorem arcSymmetry_mul (u : G →* unitaryGroup (Fin d) ℂ) (a b : Fin N) (g k : G) :
    arcSymmetry u a b (g * k) = arcSymmetry u a b g * arcSymmetry u a b k := by
  rw [arcSymmetry, map_mul u, Submonoid.coe_mul, regionOp_mul, map_mul]
  rfl

/-- Conjugation by the product of the symmetry over an arc preserves the algebra of a ball. -/
theorem arcSymmetry_conj_mem_ballAlgebra (u : G →* unitaryGroup (Fin d) ℂ) (a b x : Fin N)
    (r : ℕ) (g : G) {P : MPVSpace (Fin d) N →L[ℂ] MPVSpace (Fin d) N}
    (hP : P ∈ ballAlgebra d x r) :
    arcSymmetry u a b g * P * star (arcSymmetry u a b g) ∈ ballAlgebra d x r := by
  obtain ⟨P, hP', rfl⟩ := mem_ballAlgebra.mp hP
  rw [arcSymmetry, ← map_star, ← map_mul, ← map_mul]
  exact toEuclideanCLM_mem_ballAlgebra
    (regionOp_conj_mem_supportedOperators (u g).property (Finset.Icc a b) _ hP')

theorem ballAlgebra_mono (x : Fin N) {r r' : ℕ} (h : r ≤ r') :
    ballAlgebra d x r ≤ ballAlgebra d x r' := by
  rintro _ ⟨P, hP, rfl⟩
  refine ⟨P, supportedOperators_mono (X := fun _ : Fin N ↦ Fin d) (fun y hy ↦ ?_) hP, rfl⟩
  rw [mem_graphBall] at hy ⊢
  exact hy.trans (by exact_mod_cast h)

/-- The function `ω` is a factor system of the state `ψ` for the symmetry `u` at the first end of
the arc `[a, b]`, up to the error `ε`: contractions `L g` and `R g` supported on the balls of radius
`r` about `a` and `b` satisfy `u_{[a,b]}(g) ψ ≈ L g R g ψ` and
`u_{[a,b]}(g) L h u_{[a,b]}(g)* L g ψ ≈ ω g h L (g h) ψ`, and `|ω g h| = 1`. -/
def IsEdgeFactor (u : G →* unitaryGroup (Fin d) ℂ) (ψ : MPVSpace (Fin d) N) (a b : Fin N) (r : ℕ)
    (ε : ℝ) (ω : G → G → ℂ) : Prop :=
  ∃ L R, IsEdgeFamily ψ (ballAlgebra d a r) (ballAlgebra d b r) (arcSymmetry u a b) ω ε ε L R

/-- The unique ground state of a Hamiltonian that commutes with a unitary is an eigenvector of
it. -/
theorem IsGappedRingState.exists_symmetry_apply_eq_smul [NeZero N] {J δ : ℝ}
    {h : MPOTensor.ChainOperator d 2} {ψ : EuclideanSpace ℂ (Fin N → Fin d)}
    (hψ : IsGappedRingState J δ h ψ) {V : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ}
    (hV : Commute (Interaction.translationInvariant N h).hamiltonian V) :
    ∃ χ : ℂ, toEuclideanLin V ψ = χ • ψ := by
  obtain ⟨E, -, hline⟩ := hψ.gapped
  have h1 : ψ ∈ ManyBody.groundSpace (Interaction.translationInvariant N h).hamiltonian E :=
    hline ▸ Submodule.mem_span_singleton_self ψ
  have h2 : toEuclideanLin V ψ ∈
      ManyBody.groundSpace (Interaction.translationInvariant N h).hamiltonian E := by
    rw [mem_groundSpace_iff_mulVec] at h1 ⊢
    change _ *ᵥ (V *ᵥ WithLp.ofLp ψ) = _ • (V *ᵥ WithLp.ofLp ψ)
    rw [mulVec_mulVec, hV.eq, ← mulVec_mulVec, h1, mulVec_smul]
  rw [hline] at h2
  obtain ⟨χ, hχ⟩ := Submodule.mem_span_singleton.mp h2
  exact ⟨χ, hχ.symm⟩

/-- The unit vectors that span the ground space of the same Hamiltonian differ by a phase. -/
theorem IsGappedRingState.exists_eq_smul [NeZero N] {J δ : ℝ} (hδ : 0 ≤ δ)
    {h : MPOTensor.ChainOperator d 2} {ψ φ : EuclideanSpace ℂ (Fin N → Fin d)}
    (hψ : IsGappedRingState J δ h ψ) (hφ : IsGappedRingState J δ h φ) :
    ∃ θ : ℂ, ‖θ‖ = 1 ∧ ψ = θ • φ := by
  obtain ⟨E, hE, hline⟩ := hψ.gapped
  obtain ⟨E', hE', hline'⟩ := hφ.gapped
  have hH := Interaction.isHermitian_hamiltonian
    (Interaction.isHermitian_translationInvariant_term (N := N) hψ.isHermitian)
  have h1 := abs_sub_le_of_isGapped hH hH hδ hE hE'
  rw [sub_self, norm_zero] at h1
  have h2 : E = E' := by linarith [abs_nonpos_iff.mp h1]
  have h3 : ψ ∈ Submodule.span ℂ {φ} := by
    rw [← hline', ← h2, hline]
    exact Submodule.mem_span_singleton_self ψ
  obtain ⟨θ, hθ⟩ := Submodule.mem_span_singleton.mp h3
  refine ⟨θ, ?_, hθ.symm⟩
  have h4 := hψ.norm_eq_one
  rwa [← hθ, norm_smul, hφ.norm_eq_one, mul_one] at h4

/-- A factor system does not depend on the phase of the state. -/
private theorem IsEdgeFactor.smul {u : G →* unitaryGroup (Fin d) ℂ} {ψ : MPVSpace (Fin d) N}
    {a b : Fin N} {r : ℕ} {ε : ℝ} {ω : G → G → ℂ} {θ : ℂ} (hθ : ‖θ‖ = 1)
    (h : IsEdgeFactor u ψ a b r ε ω) : IsEdgeFactor u (θ • ψ) a b r ε ω := by
  obtain ⟨L, R, h⟩ := h
  refine ⟨L, R, h.left_mem, h.right_mem, h.norm_left_le, h.norm_right_le, h.norm_factor,
    fun g ↦ ?_, fun g k ↦ ?_⟩
  · simp only [map_smul]
    rw [← smul_sub, norm_smul, hθ, one_mul]
    exact h.apply_le g
  · simp only [map_smul]
    rw [smul_comm (ω g k), ← smul_sub, norm_smul, hθ, one_mul]
    exact h.mul_le g k

/-- **Correlations between the two ends of an arc.** -/
theorem exists_hasCorrelations_ballAlgebra (d : ℕ) {J δ : ℝ} (hδ : 0 < δ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {N : ℕ} [NeZero N] {h : MPOTensor.ChainOperator d 2}
      {ψ : EuclideanSpace ℂ (Fin N → Fin d)}, IsGappedRingState J δ h ψ →
      ∀ (a b : Fin N) (r : ℕ), a.val + 8 * (r + 1) ≤ b.val → b.val + 8 * (r + 1) ≤ a.val + N →
        HasCorrelations ψ (ballAlgebra d a (2 * r)) (ballAlgebra d b (2 * r))
          (C * (N + 1) * Real.exp (-(c * r))) := by
  obtain ⟨C, c, hC, hc, hcor⟩ := exists_hasCorrelationsLE d (J := J) hδ
  refine ⟨C, c, hC, hc, fun {N _ h ψ} hψ a b r hab hba ↦ ⟨hψ.norm_eq_one, fun P hP Q hQ ↦
    commute_of_mem_ballAlgebra (by omega) (by omega) hP hQ, by positivity, ?_⟩⟩
  rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩
  have h1 := hcor hψ (S := graphBall (SimpleGraph.cycleGraph N) a (2 * r))
    (S' := graphBall (SimpleGraph.cycleGraph N) b (2 * r)) (r := r) (fun x hx y hy ↦ by
      by_contra hlt
      have h2 : y ∈ graphBall (SimpleGraph.cycleGraph N) x r := mem_graphBall.mpr (not_le.mp hlt).le
      rw [mem_graphBall_cycleGraph_iff_val] at hx hy h2
      have := x.isLt
      have := y.isLt
      have := a.isLt
      have := b.isLt
      omega) P hP Q hQ
  rw [← norm_toEuclideanCLM P, ← norm_toEuclideanCLM Q, toEuclideanLin_mul_apply] at h1
  exact h1

/-- **The factor system of a gapped symmetric ground state.** For every gapped symmetric
nearest-neighbour Hamiltonian on an even ring with a unique ground state, and every arc whose two
ends are at distance at least `K (r + 1)` on both sides, the product of the symmetry over the arc
acts on the ground state by edge operators on the balls of radius `r` about the ends, with a factor
system in `U(1)`, up to the error `C (N + 1) e^{-c r}`. The constants depend only on the local
dimension, on a bound `J` for the norm of the two-site term and on the gap. -/
theorem exists_isEdgeFactor (d : ℕ) [NeZero d] {J δ : ℝ} (hJ : 0 ≤ J) (hδ : 0 < δ) :
    ∃ (C c : ℝ) (K : ℕ), 0 < C ∧ 0 < c ∧ 8 ≤ K ∧ ∀ {N : ℕ} [NeZero N], Even N → 2 ≤ N →
      ∀ {h : MPOTensor.ChainOperator d 2} {ψ : EuclideanSpace ℂ (Fin N → Fin d)},
      IsGappedRingState J δ h ψ → ∀ {G : Type*} [Group G] {u : G →* unitaryGroup (Fin d) ℂ},
      IsSymmetricInteraction u h → ∀ (a b : Fin N) (r : ℕ), a.val + K * (r + 1) ≤ b.val →
        b.val + K * (r + 1) ≤ a.val + N → b.val + r < N →
        ∃ ω : G → G → ℂ, IsEdgeFactor u ψ a b r (C * (N + 1) * Real.exp (-(c * r))) ω := by
  obtain ⟨C₁, c₁, hC₁, hc₁, hcor⟩ := exists_hasCorrelations_ballAlgebra d (J := J) hδ
  obtain ⟨C₂, c₂, K, hC₂, hc₂, hedge⟩ := exists_edgeOperators d hJ hδ
  set c := min c₁ c₂ / 2
  have hc : 0 < c := half_pos (lt_min hc₁ hc₂)
  set M := C₁ + 4 * C₂
  have hM : 0 < M := by positivity
  refine ⟨C₂ + 9 * (M + 1), c, max K 8, by positivity, hc, le_max_right _ _, ?_⟩
  intro N _ hN hN2 h ψ hψ G _ u hu a b r hab hba hb
  have hK : K * (r + 1) ≤ max K 8 * (r + 1) := Nat.mul_le_mul_right _ (le_max_left _ _)
  have h8 : 8 * (r + 1) ≤ max K 8 * (r + 1) := Nat.mul_le_mul_right _ (le_max_right _ _)
  have hcorr := hcor hψ a b r (by omega) (by omega)
  choose χ hχ using fun g ↦ hψ.exists_symmetry_apply_eq_smul (hu g N hN2)
  choose A hA B hB hA1 hB1 hAB using fun g ↦
    hedge hN hψ (u g).property (hχ g) a b r (by omega) (by omega) hb
  set e₁ := C₁ * (N + 1) * Real.exp (-(c₁ * r))
  set e₂ := C₂ * (N + 1) * Real.exp (-(c₂ * r))
  have hcorr' : HasCorrelations ψ (ballAlgebra d a r) (ballAlgebra d b r) e₁ :=
    ⟨hcorr.norm_eq_one, fun P hP Q hQ ↦ hcorr.commute P (ballAlgebra_mono a (by omega) hP) Q
      (ballAlgebra_mono b (by omega) hQ), hcorr.nonneg,
      fun P hP Q hQ ↦ hcorr.le P (ballAlgebra_mono a (by omega) hP) Q
        (ballAlgebra_mono b (by omega) hQ)⟩
  obtain ⟨ω, hω⟩ := hcorr'.exists_factor (u := arcSymmetry u a b) (ε := e₂)
    (L := fun g ↦ toEuclideanCLM (n := Fin N → Fin d) (𝕜 := ℂ) (A g))
    (R := fun g ↦ toEuclideanCLM (n := Fin N → Fin d) (𝕜 := ℂ) (B g))
    (arcSymmetry_mem_unitary u a b) (arcSymmetry_mul u a b)
    (fun g P hP ↦ arcSymmetry_conj_mem_ballAlgebra u a b a r g hP)
    (fun g P hP ↦ arcSymmetry_conj_mem_ballAlgebra u a b b r g hP)
    (fun g ↦ toEuclideanCLM_mem_ballAlgebra (hA g)) (fun g ↦ toEuclideanCLM_mem_ballAlgebra (hB g))
    (fun g ↦ (norm_toEuclideanCLM _).trans_le (hA1 g))
    (fun g ↦ (norm_toEuclideanCLM _).trans_le (hB1 g)) (fun g ↦ by
      have := hAB g
      rw [toEuclideanLin_mul_apply] at this
      exact this)
  refine ⟨ω, _, _, hω.mono le_rfl le_rfl ?_ ?_⟩
  · have h1 : c * r ≤ c₂ * r := by
      gcongr
      exact (half_le_self (lt_min hc₁ hc₂).le).trans (min_le_right _ _)
    calc e₂ ≤ C₂ * (N + 1) * Real.exp (-(c * r)) := by simp only [e₂]; gcongr
      _ ≤ _ := by gcongr; linarith
  · have h1 : e₁ + 4 * e₂ ≤ ((M + 1) * (N + 1) * Real.exp (-(c * r))) ^ 2 := by
      have h2 : Real.exp (-(c * r)) ^ 2 = Real.exp (-(min c₁ c₂ * r)) := by
        rw [← Real.exp_natCast_mul]; congr 1; simp only [c]; push_cast; ring
      have h3 : e₁ ≤ C₁ * (N + 1) * Real.exp (-(min c₁ c₂ * r)) := by
        simp only [e₁]; gcongr; exact min_le_left _ _
      have h4 : e₂ ≤ C₂ * (N + 1) * Real.exp (-(min c₁ c₂ * r)) := by
        simp only [e₂]; gcongr; exact min_le_right _ _
      have h5 : M * (N + 1) ≤ ((M + 1) * (N + 1)) ^ 2 := by
        have : (0 : ℝ) ≤ N := N.cast_nonneg
        have h6 : M ≤ (M + 1) ^ 2 := by nlinarith
        have h7 : (N : ℝ) + 1 ≤ (N + 1) ^ 2 := by nlinarith
        rw [mul_pow]
        gcongr
      rw [mul_pow _ (Real.exp _), h2]
      calc _ ≤ M * (N + 1) * Real.exp (-(min c₁ c₂ * r)) := by simp only [M]; linarith
        _ ≤ _ := by gcongr
    have h2 := Real.sqrt_le_iff.mpr ⟨by positivity, h1⟩
    have h3 : 0 ≤ C₂ * (N + 1) * Real.exp (-(c * r)) := by positivity
    calc _ ≤ 9 * ((M + 1) * (N + 1) * Real.exp (-(c * r))) := by gcongr
      _ ≤ _ := by linarith

/-- An operator close to a contraction is close to a multiple of itself that is a contraction. -/
private theorem exists_contraction_norm_sub_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {A : Submodule ℂ E} {X Y : E} {β : ℝ} (hX : ‖X‖ ≤ 1) (hY : Y ∈ A)
    (h : ‖X - Y‖ ≤ β) : ∃ Z ∈ A, ‖Z‖ ≤ 1 ∧ ‖X - Z‖ ≤ 2 * β := by
  have hβ : 0 ≤ β := (norm_nonneg _).trans h
  rcases le_or_gt ‖Y‖ 1 with h1 | h1
  · exact ⟨Y, hY, h1, by linarith⟩
  have h0 : ‖Y‖ ≠ 0 := by positivity
  refine ⟨((‖Y‖⁻¹ : ℝ) : ℂ) • Y, A.smul_mem _ hY, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ h0]
  · have h2 : ‖Y - ((‖Y‖⁻¹ : ℝ) : ℂ) • Y‖ = ‖Y‖ - 1 := by
      have : Y - ((‖Y‖⁻¹ : ℝ) : ℂ) • Y = ((1 - ‖Y‖⁻¹ : ℝ) : ℂ) • Y := by
        rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
      rw [this, norm_smul, Complex.norm_real, Real.norm_of_nonneg
        (sub_nonneg.mpr (inv_le_one_of_one_le₀ h1.le)), sub_mul, one_mul, inv_mul_cancel₀ h0]
    have h3 : ‖Y‖ - 1 ≤ β := by
      have := norm_sub_norm_le Y X
      rw [norm_sub_rev] at this
      linarith
    calc _ ≤ ‖X - Y‖ + ‖Y - ((‖Y‖⁻¹ : ℝ) : ℂ) • Y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by rw [h2]; linarith

/-- **Transport of a factor system by a factorized unitary.** A unitary that factorizes at the ends
of the arc into symmetric factors carries a factor system of the edge operators of `ψ` to one of the
edge operators of the image `ψ'`, on balls of twice the radius. -/
private theorem IsEdgeFactor.transport {u : G →* unitaryGroup (Fin d) ℂ}
    {ψ ψ' : MPVSpace (Fin d) N} {a b : Fin N} {r : ℕ} {ε β : ℝ} {ω : G → G → ℂ}
    (h : IsEdgeFactor u ψ a b r ε ω) (hψ : ‖ψ‖ = 1) (hab : a.val + 1 + 2 * r ≤ b.val)
    (hba : b.val + 1 + 2 * r ≤ a.val + N)
    {U U' K₁ K₂ : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ} {θ : ℂ} (hθ : ‖θ‖ = 1)
    (hcut : IsSymmetricCutFactorization (fun g ↦ (u g : Matrix (Fin d) (Fin d) ℂ)) a b r (2 * r) β
      U U' K₁ K₂)
    (hU : ‖toEuclideanLin (U * U' * (K₁ * K₂)) ψ - θ • ψ'‖ ≤ β) :
    IsEdgeFactor u ψ' a b (2 * r) (ε + 10 * β) ω := by
  obtain ⟨L, R, hLR⟩ := h
  have hβ : 0 ≤ β := (norm_nonneg _).trans hU
  have hUU : U * U' ∈ unitaryGroup (Fin N → Fin d) ℂ := mul_mem hcut.arc_unitary hcut.compl_unitary
  have approx : ∀ x : Fin N, (∀ O ∈ supportedOperators (fun _ : Fin N ↦ Fin d)
      (graphBall (SimpleGraph.cycleGraph N) x r), ∃ O' ∈ supportedOperators (fun _ : Fin N ↦ Fin d)
        (graphBall (SimpleGraph.cycleGraph N) x (2 * r)),
          ‖U * U' * O * (U * U')ᴴ - O'‖ ≤ β * ‖O‖) →
      ∀ X ∈ ballAlgebra d x r, ‖X‖ ≤ 1 → ∃ X' ∈ ballAlgebra d x (2 * r), ‖X'‖ ≤ 1 ∧
        ‖toEuclideanCLM (n := Fin N → Fin d) (𝕜 := ℂ) (U * U') * X *
          star (toEuclideanCLM (n := Fin N → Fin d) (𝕜 := ℂ) (U * U')) - X'‖ ≤ 2 * β := by
    intro x hx X hX hX1
    obtain ⟨P, hP, rfl⟩ := mem_ballAlgebra.mp hX
    obtain ⟨O, hO, hPO⟩ := hx P hP
    rw [norm_toEuclideanCLM] at hX1
    have hn := CStarRing.norm_le_one_of_mem_unitary hUU
    refine exists_contraction_norm_sub_le (A := (ballAlgebra d x (2 * r)).toSubmodule)
      (Y := toEuclideanCLM (n := Fin N → Fin d) (𝕜 := ℂ) O) ?_
      (toEuclideanCLM_mem_ballAlgebra hO) ?_
    · rw [← map_star, ← map_mul, ← map_mul, norm_toEuclideanCLM]
      have hn' := CStarRing.norm_le_one_of_mem_unitary (Unitary.star_mem hUU)
      calc _ ≤ ‖U * U'‖ * ‖P‖ * ‖star (U * U')‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ 1 * 1 * 1 := by gcongr
        _ = 1 := by ring
    · rw [← map_star, ← map_mul, ← map_mul, ← map_sub, norm_toEuclideanCLM]
      exact hPO.trans (mul_le_of_le_one_right hβ hX1)
  obtain ⟨L', R', hfam⟩ := hLR.transport (φ := ψ') (β := 2 * β) (θ := θ)
    (K₁ := toEuclideanCLM (n := Fin N → Fin d) (𝕜 := ℂ) K₁)
    (K₂ := toEuclideanCLM (n := Fin N → Fin d) (𝕜 := ℂ) K₂)
    (W := toEuclideanCLM (n := Fin N → Fin d) (𝕜 := ℂ) (U * U'))
    (fun P hP Q hQ ↦ commute_of_mem_ballAlgebra hab hba hP hQ)
    (arcSymmetry_mem_unitary u a b) (arcSymmetry_mul u a b)
    (fun g P hP ↦ arcSymmetry_conj_mem_ballAlgebra u a b a r g hP)
    (fun g P hP ↦ arcSymmetry_conj_mem_ballAlgebra u a b b r g hP)
    (toEuclideanCLM_mem_ballAlgebra hcut.left_mem) (toEuclideanCLM_mem_ballAlgebra hcut.right_mem)
    (toEuclideanCLM_mem_unitary hcut.left_unitary) (toEuclideanCLM_mem_unitary hcut.right_unitary)
    (toEuclideanCLM_mem_unitary hUU)
    (fun g ↦ (hcut.commute_regionOp (u g).property).map
      (toEuclideanCLM (n := Fin N → Fin d) (𝕜 := ℂ)).toStarAlgHom)
    (approx a hcut.conj_left) (approx b hcut.conj_right) hψ.le hθ (by
      rw [← map_mul, ← mul_apply_eq_comp, ← map_mul]
      exact hU.trans (by linarith))
  exact ⟨L', R', hfam.mono le_rfl le_rfl (by linarith) (by linarith)⟩

/-- Two factor systems of the same ground state differ by a coboundary, up to an error. -/
private theorem IsEdgeFactor.factorClose {u : G →* unitaryGroup (Fin d) ℂ}
    {ψ : MPVSpace (Fin d) N} {a b : Fin N} {r : ℕ} {ε η : ℝ} {ω ω' : G → G → ℂ}
    (hψ : HasCorrelations ψ (ballAlgebra d a r) (ballAlgebra d b r) η)
    (h : IsEdgeFactor u ψ a b r ε ω) (h' : IsEdgeFactor u ψ a b r ε ω') :
    FactorClose (58 * √(η + 2 * ε)) ω ω' := by
  obtain ⟨L, R, hL⟩ := h
  obtain ⟨L', R', hL'⟩ := h'
  exact IsEdgeFamily.factorClose hψ (arcSymmetry_mem_unitary u a b)
    (fun g P hP ↦ arcSymmetry_conj_mem_ballAlgebra u a b a r g hP) hL hL'

/-- A factor system for larger balls and a larger error. -/
theorem IsEdgeFactor.mono {u : G →* unitaryGroup (Fin d) ℂ}
    {ψ : MPVSpace (Fin d) N} {a b : Fin N} {r r' : ℕ} {ε ε' : ℝ} {ω : G → G → ℂ}
    (h : IsEdgeFactor u ψ a b r ε ω) (hr : r ≤ r') (hε : ε ≤ ε') :
    IsEdgeFactor u ψ a b r' ε' ω :=
  let ⟨L, R, h⟩ := h
  ⟨L, R, h.mono (ballAlgebra_mono a hr) (ballAlgebra_mono b hr) hε hε⟩

private theorem exp_neg_mul_le {c c' α : ℝ} (hc : 0 ≤ c) (hcc : c ≤ c') (hα : 0 < α) (hα1 : α ≤ 1)
    (r : ℕ) : Real.exp (-(c' * r)) ≤ Real.exp (-(c * (r : ℝ) ^ α)) := by
  have h1 : (r : ℝ) ^ α ≤ r := by
    rcases r.eq_zero_or_pos with rfl | hr
    · rw [Nat.cast_zero, Real.zero_rpow hα.ne']
    · exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hr) hα1).trans_eq
        (Real.rpow_one _)
  have h2 : c * (r : ℝ) ^ α ≤ c' * r :=
    (mul_le_mul_of_nonneg_left h1 hc).trans (mul_le_mul_of_nonneg_right hcc r.cast_nonneg)
  exact Real.exp_le_exp.mpr (neg_le_neg h2)

/-- **Factor systems at two nearby interactions.** -/
private theorem exists_factorClose_step (d : ℕ) {J δ : ℝ} (hδ : 0 < δ) :
    ∃ C c α : ℝ, 0 < C ∧ 0 < c ∧ 0 < α ∧ α ≤ 1 ∧ ∀ {N : ℕ} [NeZero N]
      {h h' : MPOTensor.ChainOperator d 2} {ψ : EuclideanSpace ℂ (Fin N → Fin d)},
      IsGappedRingState J δ h ψ → h'.IsHermitian → ‖h'‖ ≤ J →
      (∃ E, IsGapped (Interaction.translationInvariant N h').hamiltonian E δ) →
      4 * N * ‖h' - h‖ ≤ δ →
      ∃ ψ' : EuclideanSpace ℂ (Fin N → Fin d), IsGappedRingState J δ h' ψ' ∧
        ∀ {G : Type w} [Group G] {u : G →* unitaryGroup (Fin d) ℂ}, IsSymmetricInteraction u h →
          IsSymmetricInteraction u h' → ∀ (a b : Fin N) (r : ℕ), a.val + 8 * (r + 1) ≤ b.val →
          b.val + 8 * (r + 1) ≤ a.val + N → ∀ {ω ω' : G → G → ℂ} {ε : ℝ},
          IsEdgeFactor u ψ a b r ε ω → IsEdgeFactor u ψ' a b r ε ω' →
          FactorClose (58 * √(2 * ε + C * (N + 1) * Real.exp (-(c * (r : ℝ) ^ α)))) ω ω' := by
  obtain ⟨C₁, c₁, α, hC₁, hc₁, hα, hα1, hflow⟩ :=
    exists_isSymmetricCutFactorization_of_norm_sub_le d (J := J) hδ
  obtain ⟨C₂, c₂, hC₂, hc₂, hcor⟩ := exists_hasCorrelations_ballAlgebra d (J := J) hδ
  refine ⟨40 * C₁ + C₂, min c₁ c₂, α, by positivity, lt_min hc₁ hc₂, hα, hα1, ?_⟩
  intro N _ h h' ψ hψ hherm hJ hgap hnear
  obtain ⟨ψ', hψ', hfac⟩ := hflow hψ hherm hJ hgap hnear
  refine ⟨ψ', hψ', fun {G _ u} hu hu' a b r hab hba {ω ω' ε} hω hω' ↦ ?_⟩
  obtain ⟨U, U', K₁, K₂, θ, hθ, hcut, hU⟩ := hfac hu hu' a b r (by omega) (by omega)
  set β := (2 * r + 1) * (C₁ * Real.exp (-(c₁ * (r : ℝ) ^ α)))
  have hβ : 0 ≤ β := by positivity
  have h1 := hω.transport hψ.norm_eq_one (by omega) (by omega) hθ hcut hU
  refine ((h1.factorClose (hcor hψ' a b r hab hba)
    (hω'.mono (by omega) (by linarith))).mono ?_)
  have hr : (r : ℝ) ≤ N := by
    have := b.isLt
    exact_mod_cast (by omega : r ≤ N)
  have hr0 : (0 : ℝ) ≤ r := r.cast_nonneg
  have h2 : β ≤ 2 * (N + 1) * (C₁ * Real.exp (-(min c₁ c₂ * (r : ℝ) ^ α))) := by
    have := min_le_left c₁ c₂
    simp only [β]
    gcongr
    linarith
  have h3 := exp_neg_mul_le (lt_min hc₁ hc₂).le (min_le_right c₁ c₂) hα hα1 r
  have h4 : C₂ * (N + 1) * Real.exp (-(c₂ * r)) ≤
      C₂ * (N + 1) * Real.exp (-(min c₁ c₂ * (r : ℝ) ^ α)) := by gcongr
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
  linarith

/-- **Factor systems of ground states along a continuous gapped symmetric path.** On an even ring of
`N` sites let `h s`, `0 ≤ s ≤ 1`, be a continuous path of two-site interactions of norm at most `J`
whose Hamiltonians have a gap at least `δ`, and let `ψ` be the unique ground state at `s = 0`. Then
the ground state at `s = 1` is unique. If it is `ψ'`, then for every on-site symmetry of the path
the factor systems of the edge operators of `ψ` and `ψ'` on balls of radius `r` differ by a
coboundary up to `C (N + 1)^m √(ε + e^{-c r^α})`, if the edge operators are given up to the error
`ε`. The constants depend only on `d`, `J` and `δ`, and not on the path or on its length.

This is a quantitative form, on a finite ring, of the invariance stated in arXiv:1010.3732,
Section II.F, for the paths of Section II.C.1. -/
theorem exists_factorClose_of_continuousOn (d : ℕ) [NeZero d] {J δ : ℝ} (hJ : 0 ≤ J)
    (hδ : 0 < δ) :
    ∃ (C c α : ℝ) (m K : ℕ), 0 < C ∧ 0 < c ∧ 0 < α ∧ α ≤ 1 ∧ ∀ {N : ℕ} [NeZero N], Even N →
      2 ≤ N → ∀ {h : ℝ → MPOTensor.ChainOperator d 2}, ContinuousOn h (Icc 0 1) →
      (∀ s ∈ Icc (0 : ℝ) 1, (h s).IsHermitian) → (∀ s ∈ Icc (0 : ℝ) 1, ‖h s‖ ≤ J) →
      (∀ s ∈ Icc (0 : ℝ) 1, ∃ E,
        IsGapped (Interaction.translationInvariant N (h s)).hamiltonian E δ) →
      ∀ {ψ : EuclideanSpace ℂ (Fin N → Fin d)}, IsGappedRingState J δ (h 0) ψ →
      (∃ ψ' : EuclideanSpace ℂ (Fin N → Fin d), IsGappedRingState J δ (h 1) ψ') ∧
        ∀ {ψ' : EuclideanSpace ℂ (Fin N → Fin d)}, IsGappedRingState J δ (h 1) ψ' →
          ∀ {G : Type w} [Group G] {u : G →* unitaryGroup (Fin d) ℂ},
          (∀ s ∈ Icc (0 : ℝ) 1, IsSymmetricInteraction u (h s)) → ∀ (a b : Fin N) (r : ℕ),
          a.val + K * (r + 1) ≤ b.val → b.val + K * (r + 1) ≤ a.val + N → b.val + r < N →
          ∀ {ω ω' : G → G → ℂ} {ε : ℝ}, IsEdgeFactor u ψ a b r ε ω →
            IsEdgeFactor u ψ' a b r ε ω' →
            FactorClose (C * (N + 1) ^ m * √(ε + Real.exp (-(c * (r : ℝ) ^ α)))) ω ω' := by
  obtain ⟨C₀, hC₀, hchain⟩ := exists_chain_of_continuousOn J
  obtain ⟨C₁, c₁, α, hC₁, hc₁, hα, hα1, hstep⟩ := exists_factorClose_step d (J := J) hδ
  obtain ⟨C₂, c₂, K, hC₂, hc₂, hK8, hedge⟩ := exists_isEdgeFactor d hJ hδ
  obtain ⟨C₃, c₃, hC₃, hc₃, hcor⟩ := exists_hasCorrelations_ballAlgebra d (J := J) hδ
  set m := Module.finrank ℝ (MPOTensor.ChainOperator d 2)
  set c := min c₁ (min c₂ c₃)
  have hc : 0 < c := lt_min hc₁ (lt_min hc₂ hc₃)
  set A := C₀ * (1 + 4 / δ)
  have hA : 1 ≤ A := by
    have : 0 < 4 / δ := by positivity
    nlinarith
  set Q := 2 + 2 * C₂ + C₁ + C₃
  have hQ : 0 < Q := by positivity
  refine ⟨2 * A ^ m * (58 * √Q), c, α, m + 1, K, by positivity, hc, hα, hα1, ?_⟩
  intro N _ hN hN2 h hh hherm hJh hgap ψ hψ
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set ε₀ := min 1 (δ / (4 * N))
  have hε₀ : 0 < ε₀ := lt_min one_pos (by positivity)
  obtain ⟨k, t, hk, ht0, htk, ht, hdist⟩ := hchain hh hJh hε₀ (min_le_left _ _)
  -- the factor systems at the points of the chain
  set B : ℕ → ℝ → ℝ := fun r ε ↦
    58 * √(2 * ε + (C₁ + C₃) * (N + 1) * Real.exp (-(c * (r : ℝ) ^ α))) with hB
  have hind : ∀ i ≤ k, ∃ φ : EuclideanSpace ℂ (Fin N → Fin d), IsGappedRingState J δ (h (t i)) φ ∧
      ∀ {G : Type w} [Group G] {u : G →* unitaryGroup (Fin d) ℂ},
        (∀ s ∈ Icc (0 : ℝ) 1, IsSymmetricInteraction u (h s)) → ∀ (a b : Fin N) (r : ℕ),
        a.val + K * (r + 1) ≤ b.val → b.val + K * (r + 1) ≤ a.val + N → b.val + r < N →
        ∀ {ω ω' : G → G → ℂ} {ε : ℝ}, C₂ * (N + 1) * Real.exp (-(c₂ * r)) ≤ ε →
          IsEdgeFactor u ψ a b r ε ω → IsEdgeFactor u φ a b r ε ω' →
          FactorClose ((i + 1 : ℕ) * B r ε) ω ω' := by
    intro i
    induction i with
    | zero =>
      refine fun _ ↦ ⟨ψ, by rwa [ht0], fun {G _ u} hu a b r hab hba hb {ω ω' ε} hε hω hω' ↦ ?_⟩
      have h8 : 8 * (r + 1) ≤ K * (r + 1) := Nat.mul_le_mul_right _ hK8
      refine ((hω.mono (by omega) le_rfl).factorClose (hcor hψ a b r (by omega) (by omega))
        (hω'.mono (by omega) le_rfl)).mono ?_
      have h1 : C₃ * (N + 1) * Real.exp (-(c₃ * r)) ≤
          (C₁ + C₃) * (N + 1) * Real.exp (-(c * (r : ℝ) ^ α)) := by
        have := exp_neg_mul_le hc.le ((min_le_right _ _).trans (min_le_right _ _)) hα hα1 r
          (c := c) (c' := c₃)
        gcongr
        linarith
      rw [zero_add, Nat.cast_one, one_mul]
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
      linarith
    | succ i ih =>
      intro hi
      obtain ⟨φ, hφ, hprev⟩ := ih (by omega)
      have hnear : 4 * N * ‖h (t (i + 1)) - h (t i)‖ ≤ δ := by
        rw [norm_sub_rev]
        have h1 := (hdist i (by omega)).trans (min_le_right _ _)
        rw [le_div_iff₀ (by positivity)] at h1
        linarith
      obtain ⟨φ', hφ', hnext⟩ := hstep hφ (hherm _ (ht _)) (hJh _ (ht _)) (hgap _ (ht _)) hnear
      refine ⟨φ', hφ', fun {G _ u} hu a b r hab hba hb {ω ω' ε} hε hω hω' ↦ ?_⟩
      have h8 : 8 * (r + 1) ≤ K * (r + 1) := Nat.mul_le_mul_right _ hK8
      obtain ⟨ω₁, hω₁⟩ := hedge hN hN2 hφ (hu _ (ht i)) a b r hab hba hb
      have hω₁' := hω₁.mono le_rfl hε
      have h1 := (hprev hu a b r hab hba hb hε hω hω₁').trans
        (hnext (hu _ (ht _)) (hu _ (ht _)) a b r (by omega) (by omega) hω₁' hω')
      refine h1.mono ?_
      have h2 : 58 * √(2 * ε + C₁ * (N + 1) * Real.exp (-(c₁ * (r : ℝ) ^ α))) ≤ B r ε := by
        simp only [B]
        have : c ≤ c₁ := min_le_left _ _
        gcongr
        linarith
      push_cast
      linarith
  obtain ⟨φ, hφ, hfin⟩ := hind k le_rfl
  rw [htk] at hφ
  refine ⟨⟨φ, hφ⟩, fun {ψ'} hψ' {G _ u} hu a b r hab hba hb {ω ω' ε} hω hω'' ↦ ?_⟩
  obtain ⟨θ, hθ, rfl⟩ := hφ.exists_eq_smul hδ.le hψ'
  have hω' := hω''.smul hθ
  have hε : 0 ≤ ε := by
    obtain ⟨L, R, hLR⟩ := hω
    exact (norm_nonneg _).trans (hLR.apply_le 1)
  set e := Real.exp (-(c * (r : ℝ) ^ α))
  have he : 0 < e := Real.exp_pos _
  have hE0 : 0 ≤ C₂ * (N + 1) * Real.exp (-(c₂ * r)) := by positivity
  refine (hfin hu a b r hab hba hb (le_add_of_nonneg_left hε)
    (hω.mono le_rfl (le_add_of_nonneg_right hE0)) (hω'.mono le_rfl
      (le_add_of_nonneg_right hE0))).mono ?_
  -- the number of steps
  have hk1 : ((k + 1 : ℕ) : ℝ) ≤ 2 * (A * (N + 1)) ^ m := by
    have h1 : 1 / ε₀ ≤ (1 + 4 / δ) * (N + 1) := by
      have h2 : 1 / ε₀ ≤ 1 + 4 * N / δ := by
        rw [div_le_iff₀ hε₀]
        rcases min_choice 1 (δ / (4 * (N : ℝ))) with h3 | h3
        · have : 0 ≤ 4 * N / δ := by positivity
          simp only [ε₀, h3]; linarith
        · have : 4 * N / δ * (δ / (4 * N)) = 1 := by field_simp
          simp only [ε₀, h3]
          have : 0 ≤ δ / (4 * N) := by positivity
          linarith
      refine h2.trans ?_
      have : 0 < 4 / δ := by positivity
      rw [mul_div_right_comm]
      nlinarith
    have h2 : C₀ / ε₀ ≤ A * (N + 1) := by
      rw [div_eq_mul_one_div]
      calc _ ≤ C₀ * ((1 + 4 / δ) * (N + 1)) := by gcongr
        _ = _ := by simp only [A]; ring
    have h3 : (k : ℝ) ≤ (A * (N + 1)) ^ m := hk.trans (by gcongr)
    have h4 : 1 ≤ (A * (N + 1)) ^ m := one_le_pow₀ (by nlinarith)
    push_cast
    linarith
  -- the error of one step
  have hB1 : B r (ε + C₂ * (N + 1) * Real.exp (-(c₂ * r))) ≤ 58 * √Q * (N + 1) * √(ε + e) := by
    have h1 : C₂ * (N + 1) * Real.exp (-(c₂ * r)) ≤ C₂ * (N + 1) * e := by
      have := exp_neg_mul_le hc.le ((min_le_right _ _).trans (min_le_left _ _)) hα hα1 r
        (c := c) (c' := c₂)
      gcongr
    have h2 : 2 * (ε + C₂ * (N + 1) * Real.exp (-(c₂ * r))) + (C₁ + C₃) * (N + 1) * e ≤
        Q * (N + 1) ^ 2 * (ε + e) := by
      have h3 : (N : ℝ) + 1 ≤ (N + 1) ^ 2 := by nlinarith
      have h4 : 2 * ε ≤ Q * (N + 1) ^ 2 * ε := by
        have : 2 * 1 ≤ Q * (N + 1) ^ 2 := by
          gcongr
          · simp only [Q]; linarith
          · linarith
        gcongr
        linarith
      have h5 : (2 * C₂ + C₁ + C₃) * (N + 1) * e ≤ Q * (N + 1) ^ 2 * e := by
        gcongr
        simp only [Q]; linarith
      linarith
    calc _ ≤ 58 * √(Q * (N + 1) ^ 2 * (ε + e)) := by simp only [B]; gcongr
      _ = _ := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hQ.le, Real.sqrt_sq (by positivity)]
          ring
  calc _ ≤ 2 * (A * (N + 1)) ^ m * (58 * √Q * (N + 1) * √(ε + e)) := by gcongr
    _ = _ := by rw [mul_pow]; ring

end MPSTensor
