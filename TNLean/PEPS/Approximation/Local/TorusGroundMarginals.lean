/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Local.TorusBlockEnergy
public import TNLean.PEPS.Approximation.Local.TorusFieldSlopes
public import QICLean.ManyBody.Hamiltonian.GroundSpace
public import QICLean.ManyBody.Sites.RegionState
import QICLean.Analysis.Isometry.UnitaryMulVecInner
import QICLean.Analysis.Order.DensityMatrix
import QICLean.Analysis.Norm.MatrixToEuclidean
import QICLean.Spectral.Eigenvalue.Diamagnetic

/-!
# Regional states as slopes of a periodic ground energy

A test region is any finite set of labelled offsets in a square containing the interaction.
A field on those sites is repeated at every torus translate, so its expectation per site is
a pairing with the *spatial average* of the regional states. Uniqueness of the ground line
makes that average equal to the actual regional state at every anchor. The variational
inequality for the average does not require uniqueness or a spectral gap.
-/

@[expose] public section

open Matrix ManyBody Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace TNLean.PEPS.TorusEnergy

variable {W : Type*} [Fintype W] [DecidableEq W] {n r q : ℕ} [NeZero n]

/-- The reduced state at the specified anchor, in the common coordinates of the test region. -/
noncomputable def patchState (p : W ↪ Fin r × Fin r) (hr : r ≤ n) (v : TorusVertex n n)
    (Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q)) : Matrix (W → Fin q) (W → Fin q) ℂ :=
  let w := p.trans (patch hr v)
  let e := windowConfigEquiv (X := fun _ ↦ Fin q) w
  (regionState (X := fun _ ↦ Fin q) Ω (univ.map w)).submatrix e e

/-- Average the regional density matrices in fixed offset coordinates. -/
noncomputable def meanState (p : W ↪ Fin r × Fin r) (hr : r ≤ n)
    (Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q)) : Matrix (W → Fin q) (W → Fin q) ℂ :=
  ((n : ℂ) ^ 2)⁻¹ • ∑ v, patchState p hr v Ω

theorem trace_patchState_mul (p : W ↪ Fin r × Fin r) (hr : r ≤ n) (v : TorusVertex n n)
    (Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q)) (K : Matrix (W → Fin q) (W → Fin q) ℂ) :
    (patchState p hr v Ω * K).trace =
      ⟪Ω, toEuclideanLin (placeAlong (X := fun _ ↦ Fin q) (p.trans (patch hr v)) K) Ω⟫_ℂ := by
  exact trace_regionState_submatrix_mul
    (windowConfigEquiv (X := fun _ ↦ Fin q) (p.trans (patch hr v))).symm Ω K

/-- A field paired with the averaged state is its translated expectation per site. -/
theorem trace_meanState_mul (p : W ↪ Fin r × Fin r) (hr : r ≤ n)
    (Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q)) (K : Matrix (W → Fin q) (W → Fin q) ℂ) :
    (meanState p hr Ω * K).trace =
      ⟪Ω, toEuclideanLin (hamiltonian hr (placeAlong (X := fun _ ↦ Fin q) p K)) Ω⟫_ℂ /
        (n : ℂ) ^ 2 := by
  unfold meanState hamiltonian
  rw [smul_mul_assoc, Matrix.sum_mul, trace_smul, trace_sum, smul_eq_mul, div_eq_inv_mul,
    map_sum, LinearMap.sum_apply, inner_sum]
  exact congrArg (_ * ·) (sum_congr rfl fun v _ ↦ by
    rw [trace_patchState_mul, placeAlong_placeAlong])

private theorem reindex_expectation {α : Type*} [Fintype α] [DecidableEq α]
    (e : α ≃ α) {H : Matrix α α ℂ} {E : ℝ} {Ω : EuclideanSpace ℂ α}
    (hfix : reindex e e H = H) (hΩ : ‖Ω‖ = 1) (hspan : groundSpace H E = ℂ ∙ Ω)
    (K : Matrix α α ℂ) :
    ⟪Ω, toEuclideanLin (reindex e e K) Ω⟫_ℂ = ⟪Ω, toEuclideanLin K Ω⟫_ℂ := by
  let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  have he : ℂ ∙ Ω = ℂ ∙ U Ω := by
    simpa only [hfix, hspan] using groundSpace_reindex_eq_span e hspan
  have hmem : U Ω ∈ ℂ ∙ Ω := by
    rw [he]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hu : ⟪U Ω, toEuclideanLin (reindex e e K) (U Ω)⟫_ℂ = ⟪Ω, toEuclideanLin K Ω⟫_ℂ :=
    inner_toEuclideanLin_reindex e K Ω
  have hn : ⟪U Ω, U Ω⟫_ℂ = (1 : ℂ) := by
    rw [U.inner_map_map, inner_self_eq_norm_sq_to_K, hΩ]
    simp
  rw [← hc, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hΩ] at hn
  simp only [Complex.coe_algebraMap, Complex.ofReal_one, one_pow, mul_one] at hn
  rwa [← hc, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, hn, one_mul] at hu

omit [NeZero n] in
private theorem translate_patch (hr : r ≤ n) (v t : TorusVertex n n) :
    (patch hr v).trans (Equiv.addLeft t).toEmbedding = patch hr (t + v) := by
  ext a
  · exact (congrArg Prod.fst (add_assoc t v
      ((a.1.val : ZMod n), (a.2.val : ZMod n)))).symm
  · exact (congrArg Prod.snd (add_assoc t v
      ((a.1.val : ZMod n), (a.2.val : ZMod n)))).symm

omit [DecidableEq W] in
/-- A unique ground line forces all translates of the region to have the same state.
The ground vector itself may acquire a phase. -/
theorem patchState_eq_of_unique (p : W ↪ Fin r × Fin r) (hr : r ≤ n)
    {h : Matrix (Fin r × Fin r → Fin q) (Fin r × Fin r → Fin q) ℂ} {E : ℝ}
    {Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q)} (hΩ : ‖Ω‖ = 1)
    (hspan : groundSpace (hamiltonian hr h) E = ℂ ∙ Ω) (v w : TorusVertex n n) :
    patchState p hr v Ω = patchState p hr w Ω := by
  classical
  let t := v - w
  let e := Equiv.addLeft t
  let f := siteConfigurationEquiv (X := fun _ ↦ Fin q) (X' := fun _ ↦ Fin q) e
    fun _ ↦ Equiv.refl (Fin q)
  have hfix : reindex f f (hamiltonian hr h) = hamiltonian hr h := by
    unfold f
    rw [← placeAlong_equiv (X := fun _ ↦ Fin q) e, hamiltonian, placeAlong_sum]
    refine Fintype.sum_equiv e _ _ fun i ↦ ?_
    rw [placeAlong_placeAlong, translate_patch]
    rfl
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro K
  rw [trace_patchState_mul, trace_patchState_mul,
    ← reindex_expectation f hfix hΩ hspan (placeAlong (X := fun _ ↦ Fin q)
      (p.trans (patch hr w)) K)]
  unfold f
  rw [← placeAlong_equiv (X := fun _ ↦ Fin q) e, placeAlong_placeAlong]
  have hcomp : (p.trans (patch hr w)).trans e.toEmbedding = p.trans (patch hr v) := by
    change p.trans ((patch hr w).trans (Equiv.addLeft t).toEmbedding) = _
    rw [translate_patch, show t + w = v from sub_add_cancel _ _]
  rw [hcomp]

omit [DecidableEq W] in
theorem meanState_eq_patchState (p : W ↪ Fin r × Fin r) (hr : r ≤ n)
    {h : Matrix (Fin r × Fin r → Fin q) (Fin r × Fin r → Fin q) ℂ} {E : ℝ}
    {Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q)} (hΩ : ‖Ω‖ = 1)
    (hspan : groundSpace (hamiltonian hr h) E = ℂ ∙ Ω) (v : TorusVertex n n) :
    meanState p hr Ω = patchState p hr v Ω := by
  have hsum := sum_congr (s₁ := univ) rfl fun w _ ↦ patchState_eq_of_unique p hr hΩ hspan w v
  unfold meanState
  rw [hsum, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
  have hcard : (Fintype.card (TorusVertex n n) : ℂ) = (n : ℂ) ^ 2 := by
    simp [TorusVertex, ZMod.card, sq]
  rw [hcard, inv_smul_smul₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne n)))]

theorem re_trace_meanState_mul (p : W ↪ Fin r × Fin r) (hr : r ≤ n)
    (Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q)) (K : Matrix (W → Fin q) (W → Fin q) ℂ) :
    (meanState p hr Ω * K).trace.re =
      (star Ω.ofLp ⬝ᵥ (hamiltonian hr
        (placeAlong (X := fun _ ↦ Fin q) p K) *ᵥ Ω.ofLp)).re / (n : ℝ) ^ 2 := by
  rw [trace_meanState_mul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm,
    ← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.div_ofReal_re]
  rfl

omit [DecidableEq W] in
open scoped ComplexOrder in
theorem meanState_posSemidef (p : W ↪ Fin r × Fin r) (hr : r ≤ n)
    (Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q)) :
    (meanState p hr Ω).PosSemidef := by
  unfold meanState
  apply PosSemidef.smul
  · apply posSemidef_sum
    intro v _
    exact (regionState_posSemidef (X := fun _ ↦ Fin q) _ Ω).submatrix _
  · exact inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg n) _)

theorem trace_meanState (p : W ↪ Fin r × Fin r) (hr : r ≤ n)
    {Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q)} (hΩ : ‖Ω‖ = 1) :
    (meanState p hr Ω).trace = 1 := by
  have h (v : TorusVertex n n) : (patchState p hr v Ω).trace = 1 := by
    unfold patchState
    rw [trace_submatrix_equiv, trace_regionState_eq_one hΩ]
  have hcard : (Fintype.card (TorusVertex n n) : ℂ) = (n : ℂ) ^ 2 := by
    simp [TorusVertex, ZMod.card, sq]
  rw [meanState, trace_smul, trace_sum]
  simp only [h, sum_const, card_univ, nsmul_eq_mul, mul_one, smul_eq_mul, hcard]
  exact inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne n)))

theorem abs_re_trace_meanState_mul_le (p : W ↪ Fin r × Fin r) (hr : r ≤ n)
    {Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q)} (hΩ : ‖Ω‖ = 1)
    (K : Matrix (W → Fin q) (W → Fin q) ℂ) :
    |(meanState p hr Ω * K).trace.re| ≤ ‖K‖ := by
  have h := (meanState_posSemidef p hr Ω).norm_trace_mul_le K
  rw [trace_meanState p hr hΩ, Complex.one_re, one_mul] at h
  exact (Complex.abs_re_le_norm _).trans h

variable [NeZero q] {h : Matrix (Fin r × Fin r → Fin q) (Fin r × Fin r → Fin q) ℂ}

/-- A normalized minimizing vector exists at every admissible volume, also at a crossing. -/
theorem exists_minimizer (hr : r ≤ n) (hh : h.IsHermitian) :
    ∃ Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q), ‖Ω‖ = 1 ∧
      Ω ∈ groundSpace (hamiltonian hr h) (minEigenvalue (isHermitian_hamiltonian hr hh)) := by
  let H := isHermitian_hamiltonian hr hh
  obtain ⟨i, hi⟩ := minEigenvalue_achieved H
  refine ⟨H.eigenvectorBasis i, H.eigenvectorBasis.orthonormal.1 i, ?_⟩
  rw [mem_groundSpace_iff_mulVec, H.mulVec_eigenvectorBasis, hi, Complex.coe_smul]

omit [NeZero q] in
private theorem translated_add_smul (hr : r ≤ n)
    (h k : Matrix (Fin r × Fin r → Fin q) (Fin r × Fin r → Fin q) ℂ) (t : ℝ) :
    hamiltonian hr (h + t • k) = hamiltonian hr h + (t : ℂ) • hamiltonian hr k := by
  simp only [← Complex.coe_smul t k, hamiltonian, placeAlong_add, placeAlong_smul,
    sum_add_distrib, Finset.smul_sum]

/-- Rayleigh's inequality applied at the original minimizer after changing the field. -/
theorem supports_meanState {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : W ↪ Fin r × Fin r) (hr : r ≤ n)
    {H : X → Matrix (Fin r × Fin r → Fin q) (Fin r × Fin r → Fin q) ℂ}
    (hH : ∀ x, (H x).IsHermitian) (x v : X) (K : Matrix (W → Fin q) (W → Fin q) ℂ)
    (hv : ∀ t : ℝ, H (x + t • v) = H x + t • placeAlong (X := fun _ ↦ Fin q) p K)
    {Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q)} (hΩ : ‖Ω‖ = 1)
    (hmin : Ω ∈ groundSpace (hamiltonian hr (H x))
      (minEigenvalue (isHermitian_hamiltonian hr (hH x)))) :
    Supports (fieldLine (fun n y ↦ energyDensity (hH y) n) x v n) 0
      (meanState p hr Ω * K).trace.re := by
  intro t
  have hu := EuclideanSpace.star_dotProduct_self_eq_one_of_norm_eq_one hΩ
  have hle := minEigenvalue_mul_le_re_star_dotProduct_mulVec
    (isHermitian_hamiltonian hr (hH (x + t • v))) Ω.ofLp
  rw [hu, Complex.one_re, mul_one] at hle
  simp only [fieldLine, zero_smul, add_zero, sub_zero]
  rw [energyDensity_eq (hH (x + t • v)) hr, energyDensity_eq (hH x) hr,
    re_trace_meanState_mul, ← mul_div_assoc, ← add_div]
  refine div_le_div_of_nonneg_right (hle.trans ?_) (sq_nonneg _)
  rw [hv, translated_add_smul, add_mulVec, smul_mulVec, mem_groundSpace_iff_mulVec.mp hmin,
    dotProduct_add, dotProduct_smul, dotProduct_smul, hu, smul_eq_mul, smul_eq_mul,
    mul_one, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]

section Parameters

open MeasureTheory

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {H : X → Matrix (Fin r × Fin r → Fin q) (Fin r × Fin r → Fin q) ℂ}

omit [NormedSpace ℝ X] in
private theorem continuous_density (hH : ∀ x, (H x).IsHermitian) (hc : Continuous H)
    (N : ℕ) : Continuous (fun x ↦ energyDensity (hH x) N) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := x)) ε hε
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  rw [Real.dist_eq]
  exact (energyDensity_lipschitz (hH y) (hH x) N).trans_lt
    (by simpa only [dist_eq_norm] using h hy)

/-- A single constant works for every pair of volumes and all choices of minimizing
states for almost every parameter. The field need only act on the chosen offsets,
regardless of the support of the background interaction. -/
theorem ae_observable_discrepancy [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ : Measure X) [SFinite μ] [μ.IsAddRightInvariant] (p : W ↪ Fin r × Fin r)
    (hr : 0 < r) (hH : ∀ x, (H x).IsHermitian) (hc : Continuous H) (v : X)
    (K : Matrix (W → Fin q) (W → Fin q) ℂ)
    (hv : ∀ (x : X) (t : ℝ), H (x + t • v) = H x + t • placeAlong (X := fun _ ↦ Fin q) p K) :
    ∀ᵐ x ∂μ, ∃ C : ℕ, ∀ (n m : ℕ) [NeZero n] [NeZero m] (hn : r ≤ n) (hm : n ≤ m)
      (Ω : EuclideanSpace ℂ (TorusVertex n n → Fin q))
      (Ψ : EuclideanSpace ℂ (TorusVertex m m → Fin q)),
      ‖Ω‖ = 1 → ‖Ψ‖ = 1 →
      Ω ∈ groundSpace (hamiltonian hn (H x)) (minEigenvalue (isHermitian_hamiltonian hn (hH x))) →
      Ψ ∈ groundSpace (hamiltonian (hn.trans hm) (H x))
        (minEigenvalue (isHermitian_hamiltonian (hn.trans hm) (hH x))) →
      n * |(meanState p hn Ω * K).trace.re - (meanState p (hn.trans hm) Ψ * K).trace.re| ^ 2 ≤
        (C : ℝ) := by
  let e (N : ℕ) (x : X) := energyDensity (hH x) N
  have hs (x : X) (T : ℕ) : ∃ C > 0, SurfaceBound (fieldLine e x v) r (T + 1) C := by
    refine ⟨8 * r * (‖H x‖ + (T + 1) * ‖K‖) + 1, by positivity, ?_⟩
    intro n m hn hm t ht
    refine (energyDensity_sub_le (hr.trans_le hn) hn hm (hH (x + t • v))).trans ?_
    have hnorm : ‖H (x + t • v)‖ ≤ ‖H x‖ + (T + 1) * ‖K‖ := by
      rw [hv]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul ht (norm_placeAlong_le (X := fun _ ↦ Fin q) p K)
        (norm_nonneg _) (by positivity)
    exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hnorm
      (by positivity : (0 : ℝ) ≤ 8 * r)).trans (le_add_of_nonneg_right zero_le_one))
      (Nat.cast_nonneg _)
  have hp (x : X) (N : ℕ) (hN : r ≤ N) :
      ∃ a, Supports (fieldLine e x v N) 0 a ∧ |a| ≤ ‖K‖ := by
    have : NeZero N := ⟨(hr.trans_le hN).ne'⟩
    obtain ⟨Ω, hΩ, hmin⟩ := exists_minimizer hN (hH x)
    exact ⟨_, supports_meanState p hN hH x v K (hv x) hΩ hmin,
      abs_re_trace_meanState_mul_le p hN hΩ K⟩
  filter_upwards [ae_field_discrepancy μ v (continuous_density hH hc) hr hs hp] with x hx
  obtain ⟨C, hC⟩ := hx
  refine ⟨C, ?_⟩
  intro n m _ _ hn hm Ω Ψ hΩ hΨ hmin hmin'
  by_contra! h
  exact hC ⟨n, m, _, _, hn, hm, supports_meanState p hn hH x v K (hv x) hΩ hmin,
    supports_meanState p (hn.trans hm) hH x v K (hv x) hΨ hmin',
    abs_re_trace_meanState_mul_le p hn hΩ K,
    abs_re_trace_meanState_mul_le p (hn.trans hm) hΨ K, h.le⟩

end Parameters

end TNLean.PEPS.TorusEnergy
