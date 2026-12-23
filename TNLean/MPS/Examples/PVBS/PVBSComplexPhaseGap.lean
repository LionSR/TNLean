/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Examples.PVBS.PVBSEnergyGap
import QICLean.ManyBody.Sites.OneMagnon

/-!
# Complex-phase periodic PVBS gap, one-particle dispersion, and open-chain one-particle spectrum

Extends the one-species PVBS spectral analysis to an arbitrary complex parameter `q = μ e^{iθ}`:
1. **Periodic ring decomposition and uniform gap bound (`N ≥ 2`):** for nonzero `q : ℂ` with
   `μ = ‖q‖` and `q₀ = q / ‖q‖`, `H_q = (2μ / (1 + μ²)) H_{q₀} + ((μ - 1)² / (1 + μ²)) 𝒩`,
   giving the uniform finite-ring gap lower bound `(‖q‖ - 1)² / (1 + ‖q‖²)` for all `q : ℂ`.
2. **Periodic one-particle dispersion and asymptotic tightness:** the Fourier modes
   `ψ_m = ∑_j e^{-i (2π m / N) j} |0⋯1_j⋯0⟩` have eigenvalues
   `ε_N(m) = 1 - (2μ / (1 + μ²)) cos(2π m / N + θ)`, attaining the bound when `(q / ‖q‖)^N = 1`
   (in particular at zero phase `θ = 0` for all `N ≥ 2` and positive `μ ≠ 1`) and satisfying
   `min_m ε_N(m) → (μ - 1)² / (1 + μ²)` as `N → ∞` for every phase `θ : ℝ`.
3. **Open-chain one-particle exact spectrum (`N ≥ 2`):** on the one-particle sector, the canonical
   open-chain parent `parentChainInteraction (pvbsTensor q) 2 N` restricts to `B_qᴴ * B_q`, where
   `U_θᴴ (B_q B_qᴴ) U_θ` is the `(N - 1) × (N - 1)` real Dirichlet tridiagonal Toeplitz matrix with
   eigenvalues `1 - (2‖q‖ / (1 + ‖q‖²)) cos(π m / N)` (`m = 1, ..., N - 1`), independent of `θ`,
   giving the exact one-particle gap `1 - (2‖q‖ / (1 + ‖q‖²)) cos(π / N)`.

**Scope restriction (one species; open chain restricted to one-particle sector):** this module
treats the one-species model and restricts its open-chain spectrum to the one-particle sector; the
multi-particle open-chain and general multi-species analyses are recorded in
`docs/paper-gaps/bn12_pvbs_periodic_gap.tex`.

## References

- Bachmann and Nachtergaele, arXiv:1112.4097, Section II, equations (4)–(8) and the one-particle
  dispersion following equation (8).
-/

open scoped Matrix BigOperators InnerProductSpace ComplexOrder ComplexConjugate Topology

namespace MPSTensor

/-- A cached instance: `map_sum` and `map_zero` for a linear equivalence otherwise repeat a slow
search for this instance at every use. -/
private local instance (priority := high) addMonoidHomClass_linearEquiv {E F : Type*}
    [AddCommMonoid E] [AddCommMonoid F] [Module ℂ E] [Module ℂ F] :
    AddMonoidHomClass (E ≃ₗ[ℂ] F) E F where
  map_add f := f.map_add
  map_zero f := f.map_zero

/-! ### Section 1: Complex-phase local projector, periodic decomposition, and uniform gap bound -/

private theorem bulkGap_eq_one_sub (μ : ℝ) :
    (μ - 1) ^ 2 / (1 + μ ^ 2) = 1 - 2 * μ / (1 + μ ^ 2) := by
  have hd : 1 + μ ^ 2 ≠ 0 := by positivity
  field_simp [hd]; ring

private theorem mul_star_eq_norm_sq (q : ℂ) : q * star q = (‖q‖ : ℂ) ^ 2 := by
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl

private theorem norm_sq_ofReal_mul_exp (μ θ : ℝ) :
    ‖(μ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 = μ ^ 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one, sq_abs]

private theorem star_ofReal_mul_exp (μ θ : ℝ) :
    star ((μ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      (μ : ℂ) * Complex.exp ((-(θ : ℂ)) * Complex.I) := by
  simp [RCLike.star_def, ← Complex.exp_conj]

/-- Explicit normalized occupation/hopping formula for the canonical two-site PVBS parent
projector at an arbitrary complex parameter `q : ℂ`.
Source: Bachmann--Nachtergaele, arXiv:1112.4097, Section II, equations (4)--(7). -/
theorem parentInteraction_pvbs_complex_two_apply (q : ℂ) (v : NSiteSpace (Fin 2) 2)
    (σ : Cfg 2 2) :
    parentInteraction (pvbsTensor q) 2 v σ =
      ((((‖q‖ ^ 2 : ℝ) : ℂ) * (σ 0).val + (σ 1).val) * v σ -
        (if σ 0 = σ 1 then 0
          else (if σ 0 = 0 then q else star q) * v (σ ∘ Equiv.swap 0 1))) /
        (1 + (‖q‖ ^ 2 : ℝ) : ℂ) := by
  classical
  have hd : (1 + (‖q‖ : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 1 + ‖q‖ ^ 2).ne'
  let z := (v ![0, 1] - q * v ![1, 0]) / (1 + (‖q‖ : ℂ) ^ 2)
  let w : NSiteSpace (Fin 2) 2 := fun τ =>
    if τ 0 = 0 then (if τ 1 = 0 then 0 else z)
    else if τ 1 = 0 then -(star q) * z else v ![1, 1]
  let e := WithLp.linearEquiv 2 ℂ (NSiteSpace (Fin 2) 2)
  let G := (groundSpace (pvbsTensor q) 2).map e.symm.toLinearMap
  have hw : w = parentInteraction (pvbsTensor q) 2 v := by
    change w = e (Gᗮ.starProjection (e.symm v))
    rw [Submodule.eq_starProjection_of_mem_orthogonal ?_ (Submodule.le_orthogonal_orthogonal G ?_),
      e.apply_symm_apply]
    · rw [Submodule.mem_orthogonal]; intro u hu
      obtain ⟨a, b, hab⟩ := (mem_groundSpace_pvbsTensor_iff q 2 (e u)).mp
        ((mem_map_groundSpace_iff _ _ u).mp hu)
      have hsum (f : Cfg 2 2 → ℂ) : ∑ τ, f τ = ∑ a, ∑ b, f ![a, b] :=
        (Fintype.sum_equiv (piFinTwoEquiv fun _ => Fin 2) _ _ fun τ => by
          simpa only [piFinTwoEquiv_apply] using congrArg f (Matrix.eq_vecCons_fin_two τ)).trans
          (Fintype.sum_prod_type' _)
      rw [← e.symm_apply_apply u, inner_withLpLinearEquiv_symm, hab]
      simp only [hsum, Fin.sum_univ_two]
      simp [w, pvbsVacuum, pvbsEdge, Pi.single_apply, funext_iff, Fin.forall_fin_succ,
        Fin.tail, map_mul]; ring
    · rw [mem_map_groundSpace_iff]; apply (mem_groundSpace_pvbs_two_iff q (v - w)).mpr
      refine ⟨by simp [w], ?_⟩
      simp only [Pi.sub_apply, w, Fin.cons_zero, Fin.cons_one, one_ne_zero, ↓reduceIte, z]
      rw [show (Fin.cons 0 (Fin.cons 1 (0 : Cfg 2 0)) : Cfg 2 2) = ![0, 1] by decide,
        show (Fin.cons 1 (Fin.cons 0 (0 : Cfg 2 0)) : Cfg 2 2) = ![1, 0] by decide]
      field_simp [hd]; rw [← mul_star_eq_norm_sq q]; ring
  have hswap (a b : Fin 2) : (![a, b] : Cfg 2 2) ∘ Equiv.swap 0 1 = ![b, a] := by
    ext k; fin_cases k <;> simp
  rw [← hw]
  obtain ⟨a, b, rfl⟩ : ∃ a b : Fin 2, σ = ![a, b] := ⟨σ 0, σ 1, Matrix.eq_vecCons_fin_two σ⟩
  fin_cases a <;> fin_cases b <;> simp [w, z, hswap] <;> field_simp [hd]
  · rw [← RCLike.star_def, ← mul_star_eq_norm_sq q]; ring
  · ring

/-- The translated complex-phase PVBS parent interaction term at cyclic bond `i`, including both
orientations on a two-site ring. -/
theorem toEuclideanLin_parentRingInteraction_term_pvbs_complex_apply (q : ℂ) {N : ℕ}
    (hN : 2 ≤ N) (i : Fin N) (v : EuclideanSpace ℂ (Cfg 2 N)) (σ : Cfg 2 N) :
    haveI : NeZero N := ⟨by omega⟩;
    Matrix.toEuclideanLin ((parentRingInteraction (pvbsTensor q) 2 N).term i) v σ =
      ((((‖q‖ ^ 2 : ℝ) : ℂ) * (σ i).val + (σ (cyclicForwardSite i 1)).val) * v σ -
        (if σ i = σ (cyclicForwardSite i 1) then 0
          else (if σ i = 0 then q else star q) *
            v (σ ∘ Equiv.swap i (cyclicForwardSite i 1)))) /
        (1 + (‖q‖ ^ 2 : ℝ) : ℂ) := by
  have : NeZero N := ⟨by omega⟩
  rw [toEuclideanLin_parentRingInteraction_term_apply _ hN,
    toEuclideanLin_toMatrix'_parentInteraction]
  change parentInteraction (pvbsTensor q) 2
    (fun τ => v (cyclicCfg (Fin.pos i) 2 i τ σ)) (extractWindow 2 i σ) = _
  rw [parentInteraction_pvbs_complex_two_apply, cyclicCfg_extractWindow (Fin.pos i) hN,
    cyclicCfg_extractWindow_comp_swap_of_le (Fin.pos i) hN]
  simp [extractWindow, cyclicForwardSite, Nat.mod_eq_of_lt i.isLt]

private theorem sum_cyclicForwardSite_val {N : ℕ} [NeZero N] (σ : Cfg 2 N) :
    ∑ i : Fin N, ((σ (cyclicForwardSite i 1)).val : ℂ) = ∑ i : Fin N, ((σ i).val : ℂ) := by
  simpa only [cyclicSuccessorEquiv_apply] using
    Equiv.sum_comp (cyclicSuccessorEquiv N) (fun i => ((σ i).val : ℂ))

/-- Exact periodic ring Hamiltonian decomposition for any nonzero complex PVBS parameter `q`:
with `μ = ‖q‖` and unit-modulus phase `q₀ = q / ‖q‖`,
`H_q = (2μ / (1 + μ²)) H_{q₀} + ((μ - 1)² / (1 + μ²)) 𝒩` on every ring of length `N ≥ 2`.
Source: Bachmann--Nachtergaele, arXiv:1112.4097, Section II, equations (4)--(8). -/
theorem toEuclideanLin_hamiltonian_parentRingInteraction_pvbs_complex_decomposition
    (q : ℂ) (hq : q ≠ 0) {N : ℕ} (hN : 2 ≤ N) (v : EuclideanSpace ℂ (Cfg 2 N)) (σ : Cfg 2 N) :
    haveI : NeZero N := ⟨by omega⟩;
    Matrix.toEuclideanLin (parentRingInteraction (pvbsTensor q) 2 N).hamiltonian v σ =
      ((2 * ‖q‖ / (1 + ‖q‖ ^ 2) : ℝ) : ℂ) *
        Matrix.toEuclideanLin
          (parentRingInteraction (pvbsTensor (q / (‖q‖ : ℂ))) 2 N).hamiltonian v σ +
      ((((‖q‖ - 1) ^ 2 / (1 + ‖q‖ ^ 2) : ℝ) : ℂ) * (∑ i : Fin N, ((σ i).val : ℂ))) * v σ := by
  let : NeZero N := ⟨by omega⟩
  have hnpos : (0 : ℝ) < ‖q‖ := norm_pos_iff.mpr hq
  have hnc : ((‖q‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnpos.ne'
  have hd : (1 + (‖q‖ : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 1 + ‖q‖ ^ 2).ne'
  have hq0norm : ‖q / (‖q‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg q), div_self hnpos.ne']
  have hterm (i : Fin N) :
      Matrix.toEuclideanLin ((parentRingInteraction (pvbsTensor q) 2 N).term i) v σ =
        ((2 * ‖q‖ / (1 + ‖q‖ ^ 2) : ℝ) : ℂ) *
            Matrix.toEuclideanLin
              ((parentRingInteraction (pvbsTensor (q / (‖q‖ : ℂ))) 2 N).term i) v σ +
          ((((‖q‖ ^ 2 - ‖q‖) / (1 + ‖q‖ ^ 2) : ℝ) : ℂ) * (σ i).val +
            (((1 - ‖q‖) / (1 + ‖q‖ ^ 2) : ℝ) : ℂ) * (σ (cyclicForwardSite i 1)).val) * v σ := by
    rw [toEuclideanLin_parentRingInteraction_term_pvbs_complex_apply q hN,
      toEuclideanLin_parentRingInteraction_term_pvbs_complex_apply (q / (‖q‖ : ℂ)) hN,
      hq0norm, show star (q / (‖q‖ : ℂ)) = star q / (‖q‖ : ℂ) by simp [RCLike.star_def]]
    norm_num only [one_pow, one_mul]; push_cast
    split_ifs <;> field_simp [hd, hnc] <;> ring
  rw [ManyBody.Interaction.hamiltonian, ManyBody.Interaction.hamiltonian, map_sum, map_sum]
  simp only [LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply, hterm,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sum_cyclicForwardSite_val]
  push_cast; ring

/-- Uniform finite-ring spectral gap lower bound for the one-species PVBS parent Hamiltonian at an
arbitrary complex parameter `q : ℂ` and every `N ≥ 2`.
Source: Bachmann--Nachtergaele, arXiv:1112.4097, Section II, equations (4)--(8). -/
theorem isGapped_hamiltonian_parentRingInteraction_pvbs_complex (q : ℂ) {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    ManyBody.IsGapped (parentRingInteraction (pvbsTensor q) 2 N).hamiltonian 0
      ((‖q‖ - 1) ^ 2 / (1 + ‖q‖ ^ 2)) := by
  let : NeZero N := ⟨by omega⟩
  rw [ManyBody.isGapped_zero_iff_inner
    (posSemidef_hamiltonian_parentRingInteraction (pvbsTensor q) 2 N), ManyBody.groundSpace_zero]
  refine ⟨fun hbot => one_ne_zero ((pvbsVacuum_zero N).symm.trans
    (pvbs_zero_of_mem_orthogonal_parent_kernel q hN (v := WithLp.toLp 2 (pvbsVacuum N))
      (by rw [hbot, Submodule.bot_orthogonal_eq_top]; exact Submodule.mem_top))), fun v hv => ?_⟩
  let w : EuclideanSpace ℂ (Cfg 2 N) := WithLp.toLp 2 fun σ => (∑ i : Fin N, ((σ i).val : ℂ)) * v σ
  have hw : (⟪v, w⟫_ℂ).re = ∑ σ : Cfg 2 N, (∑ i : Fin N, ((σ i).val : ℝ)) * ‖v σ‖ ^ 2 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    change (((∑ i : Fin N, ((σ i).val : ℂ)) * v σ) * conj (v σ)).re = _
    rw [mul_assoc, Complex.mul_conj]; simp [Complex.sq_norm]
  have hnum := pvbs_particle_number_ge_norm_sq v (pvbs_zero_of_mem_orthogonal_parent_kernel q hN hv)
  by_cases hq : q = 0
  · subst hq
    rw [show Matrix.toEuclideanLin (parentRingInteraction (pvbsTensor 0) 2 N).hamiltonian v = w by
      ext σ; rw [ManyBody.Interaction.hamiltonian, map_sum]
      simp only [LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
        toEuclideanLin_parentRingInteraction_term_pvbs_complex_apply 0 hN]
      simp [← Finset.sum_mul, sum_cyclicForwardSite_val, w], hw]
    simpa using hnum
  · rw [show Matrix.toEuclideanLin (parentRingInteraction (pvbsTensor q) 2 N).hamiltonian v =
        ((2 * ‖q‖ / (1 + ‖q‖ ^ 2) : ℝ) : ℂ) • Matrix.toEuclideanLin
          (parentRingInteraction (pvbsTensor (q / (‖q‖ : ℂ))) 2 N).hamiltonian v +
        (((‖q‖ - 1) ^ 2 / (1 + ‖q‖ ^ 2) : ℝ) : ℂ) • w by
      ext σ; simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_assoc] using
        toEuclideanLin_hamiltonian_parentRingInteraction_pvbs_complex_decomposition q hq hN v σ,
      inner_add_right, inner_smul_right, inner_smul_right]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, hw]
    have hcrit := (Matrix.isPositive_toEuclideanLin_iff.mpr
      (posSemidef_hamiltonian_parentRingInteraction
        (pvbsTensor (q / (‖q‖ : ℂ))) 2 N)).re_inner_nonneg_right v
    exact (mul_le_mul_of_nonneg_left hnum (by positivity)).trans
      (le_add_of_nonneg_left (mul_nonneg (by positivity) hcrit))

/-! ### Section 2: Exact periodic one-particle dispersion and asymptotic tightness -/

/-- Exact periodic one-particle dispersion `1 - (2μ / (1 + μ²)) cos(2π m / N + θ)`.
Source: Bachmann--Nachtergaele, arXiv:1112.4097, Section II, following equation (8). -/
noncomputable def pvbsPeriodicDispersion (μ θ : ℝ) (N : ℕ) (m : Fin N) : ℝ :=
  1 - (2 * μ / (1 + μ ^ 2)) * Real.cos (2 * Real.pi * m.val / N + θ)

/-- The `m`-th periodic one-particle Fourier mode `ψ_m = ∑_j e^{-i (2π m / N) j} |0⋯1_j⋯0⟩`. -/
noncomputable def pvbsFourierMode (N : ℕ) (m : Fin N) : EuclideanSpace ℂ (Cfg 2 N) :=
  WithLp.toLp 2 (SpinChain.oneMagnon fun j : Fin N =>
    Complex.exp (-(2 * Real.pi * (m.val : ℝ) * (j.val : ℝ) / (N : ℝ)) * Complex.I))

/-- Every periodic one-particle Fourier mode is nonzero (its amplitude at site `0` is `1`). -/
theorem pvbsFourierMode_ne_zero (N : ℕ) (m : Fin N) : pvbsFourierMode N m ≠ 0 := fun h => by
  simpa [pvbsFourierMode] using congrArg
    (fun v : EuclideanSpace ℂ (Cfg 2 N) => v (SpinChain.singleDown (⟨0, m.pos⟩ : Fin N))) h

/-- Action of the complex-phase periodic PVBS parent Hamiltonian on the full one-particle sector. -/
theorem toEuclideanLin_hamiltonian_parentRingInteraction_pvbs_oneMagnon (q : ℂ) {N : ℕ}
    (hN : 2 ≤ N) (f : Fin N → ℂ) :
    haveI : NeZero N := ⟨by omega⟩;
    Matrix.toEuclideanLin (parentRingInteraction (pvbsTensor q) 2 N).hamiltonian
        (WithLp.toLp 2 (SpinChain.oneMagnon f)) =
      WithLp.toLp 2 (SpinChain.oneMagnon fun j =>
        f j - (star q * f (cyclicSuccessorEquiv N j) +
          q * f ((cyclicSuccessorEquiv N).symm j)) / (1 + (‖q‖ ^ 2 : ℝ) : ℂ)) := by
  let : NeZero N := ⟨by omega⟩
  have he := cyclicSuccessorEquiv_ne hN
  have hd : (1 + (‖q‖ : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 1 + ‖q‖ ^ 2).ne'
  rw [ManyBody.Interaction.hamiltonian, map_sum]; ext σ
  simp only [LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
    toEuclideanLin_parentRingInteraction_term_pvbs_complex_apply q hN]
  by_cases hσ : ∃ j, σ = SpinChain.singleDown j
  · obtain ⟨j, rfl⟩ := hσ
    have hprev : j ≠ (cyclicSuccessorEquiv N).symm j := fun h =>
      he j ((congrArg _ h).trans ((cyclicSuccessorEquiv N).apply_symm_apply j))
    change ∑ i : Fin N, _ = SpinChain.oneMagnon _ (SpinChain.singleDown j)
    rw [Finset.sum_congr rfl (g := fun i : Fin N =>
        (if i = j then (((‖q‖ ^ 2 : ℝ) : ℂ) * f j - star q * f (cyclicSuccessorEquiv N j)) /
            (1 + (‖q‖ ^ 2 : ℝ) : ℂ) else 0) +
        (if i = (cyclicSuccessorEquiv N).symm j then
            (f j - q * f ((cyclicSuccessorEquiv N).symm j)) /
              (1 + (‖q‖ ^ 2 : ℝ) : ℂ) else 0)) fun i _ => by
      rw [← cyclicSuccessorEquiv_apply, SpinChain.oneMagnon_comp_swap]
      simp only [SpinChain.oneMagnon_singleDown, Function.comp_apply]
      by_cases hi : i = j
      · subst hi; simp [SpinChain.singleDown, he i, hprev]
      · by_cases hp : i = (cyclicSuccessorEquiv N).symm j
        · subst hp; simp [SpinChain.singleDown, hi]
        · have hji : cyclicSuccessorEquiv N i ≠ j := fun h =>
            hp (((cyclicSuccessorEquiv N).symm_apply_apply i).symm.trans (congrArg _ h))
          simp [SpinChain.singleDown, hi, hji, hp]]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, SpinChain.oneMagnon_singleDown]
    push_cast; field_simp [hd]; ring
  · simp [SpinChain.oneMagnon_comp_swap,
      fun g : Fin N → ℂ => SpinChain.oneMagnon_eq_zero_of_not_singleDown g (by simpa using hσ)]

/-- Exact periodic one-particle eigenstate equation for every mode `m : Fin N` and complex
parameter `q = μ e^{iθ}` on any ring of length `N ≥ 2`.
Source: Bachmann--Nachtergaele, arXiv:1112.4097, Section II, following equation (8). -/
theorem toEuclideanLin_hamiltonian_parentRingInteraction_pvbs_fourierMode (μ θ : ℝ) {N : ℕ}
    (hN : 2 ≤ N) (m : Fin N) :
    haveI : NeZero N := ⟨by omega⟩;
    Matrix.toEuclideanLin
        (parentRingInteraction
          (pvbsTensor ((μ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) 2 N).hamiltonian
        (pvbsFourierMode N m) =
      (pvbsPeriodicDispersion μ θ N m : ℂ) • pvbsFourierMode N m := by
  let : NeZero N := ⟨by omega⟩
  let q : ℂ := (μ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  let ω : ℂ := Complex.exp ((2 * Real.pi * (m.val : ℝ) / (N : ℝ)) * Complex.I)
  let ω' : ℂ := Complex.exp (-(2 * Real.pi * (m.val : ℝ) / (N : ℝ)) * Complex.I)
  let amp : Fin N → ℂ := fun j =>
    Complex.exp (-(2 * Real.pi * (m.val : ℝ) * (j.val : ℝ) / (N : ℝ)) * Complex.I)
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsucc (x : Fin N) : amp (cyclicSuccessorEquiv N x) = ω' * amp x := by
    have hval : ((cyclicSuccessorEquiv N x).val : ℂ) =
        (x.val : ℂ) + 1 - (N : ℂ) * (((x.val + 1) / N : ℕ) : ℂ) := by
      have hcast : (((x.val + 1) % N : ℕ) : ℂ) + (N : ℂ) * (((x.val + 1) / N : ℕ) : ℂ) =
          (x.val : ℂ) + 1 := by exact_mod_cast Nat.mod_add_div (x.val + 1) N
      rw [cyclicSuccessorEquiv_apply]; simp only [cyclicForwardSite]; linear_combination hcast
    dsimp only [amp, ω']; push_cast; rw [hval, ← Complex.exp_add]
    have hper := Complex.exp_nat_mul_two_pi_mul_I (m.val * ((x.val + 1) / N))
    rw [show -(2 * (Real.pi : ℂ) * (m.val : ℂ) *
          ((x.val : ℂ) + 1 - (N : ℂ) * (((x.val + 1) / N : ℕ) : ℂ)) / (N : ℂ)) * Complex.I =
        (-(2 * (Real.pi : ℂ) * (m.val : ℂ) / (N : ℂ)) * Complex.I +
          -(2 * (Real.pi : ℂ) * (m.val : ℂ) * (x.val : ℂ) / (N : ℂ)) * Complex.I) +
        ((m.val * ((x.val + 1) / N) : ℕ) : ℂ) * (2 * Real.pi * Complex.I) by
          push_cast; field_simp [hN0]; ring, Complex.exp_add, hper, mul_one]
  have hpred (j : Fin N) : amp ((cyclicSuccessorEquiv N).symm j) = ω * amp j := by
    have h := hsucc ((cyclicSuccessorEquiv N).symm j)
    rw [(cyclicSuccessorEquiv N).apply_symm_apply] at h
    have h1 : ω * ω' = 1 := by
      dsimp only [ω, ω']; rw [← Complex.exp_add, show _ + _ = (0 : ℂ) by ring, Complex.exp_zero]
    rw [h, ← mul_assoc, h1, one_mul]
  have hcos : star q * ω' + q * ω =
      ((2 * μ * Real.cos (2 * Real.pi * (m.val : ℝ) / (N : ℝ) + θ) : ℝ) : ℂ) := by
    rw [star_ofReal_mul_exp]; dsimp only [q, ω, ω']; simp_rw [mul_assoc, ← Complex.exp_add]
    push_cast; rw [Complex.cos]; set α : ℂ := 2 * (Real.pi * m.val) / N
    rw [show -(θ : ℂ) * Complex.I + -α * Complex.I = -(α + θ) * Complex.I by ring,
      show (θ : ℂ) * Complex.I + α * Complex.I = (α + θ) * Complex.I by ring]; ring
  rw [pvbsFourierMode, toEuclideanLin_hamiltonian_parentRingInteraction_pvbs_oneMagnon q hN]
  ext σ; simp only [PiLp.smul_apply, smul_eq_mul]
  change SpinChain.oneMagnon _ σ = _ * SpinChain.oneMagnon amp σ
  rw [← SpinChain.oneMagnon_smul]; congr 1; funext j
  change amp j - (star q * amp (cyclicSuccessorEquiv N j) +
      q * amp ((cyclicSuccessorEquiv N).symm j)) / (1 + (‖q‖ ^ 2 : ℝ) : ℂ) = _
  rw [hsucc, hpred, norm_sq_ofReal_mul_exp, pvbsPeriodicDispersion]; push_cast at hcos ⊢
  linear_combination -(amp j / (1 + (μ : ℂ) ^ 2)) * hcos

/-- Under phase resonance `e^{i N θ} = 1`, some periodic one-particle Fourier mode attains the
exact bulk gap `(μ - 1)² / (1 + μ²)` already at finite ring size `N`. -/
theorem exists_pvbsPeriodicDispersion_eq_gap_of_exp_eq_one (μ θ : ℝ) {N : ℕ} (hN : 0 < N)
    (hres : Complex.exp (((N : ℝ) * θ : ℝ) * Complex.I) = 1) :
    ∃ m : Fin N, pvbsPeriodicDispersion μ θ N m = (μ - 1) ^ 2 / (1 + μ ^ 2) := by
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hres
  have hθ : (N : ℝ) * θ = k * (2 * Real.pi) := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using congrArg Complex.im hk
  let m : Fin N := ⟨((-k : ZMod N).val), ZMod.val_lt _⟩
  refine ⟨m, ?_⟩
  obtain ⟨r, hr⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((m.val : ℤ) + k) N).mp (by simp [m])
  have hangle : 2 * Real.pi * (m.val : ℝ) / (N : ℝ) + θ = 0 + (r : ℝ) * (2 * Real.pi) := by
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hmk : (m.val : ℝ) + (k : ℝ) = (N : ℝ) * (r : ℝ) := by exact_mod_cast hr
    field_simp [hN0]; linear_combination 2 * Real.pi * hmk + hθ
  rw [pvbsPeriodicDispersion, hangle, Real.cos_add_int_mul_two_pi, Real.cos_zero, mul_one,
    bulkGap_eq_one_sub]

private theorem gap_le_pvbsPeriodicDispersion (q : ℂ) {N : ℕ} (hN : 2 ≤ N) (m : Fin N)
    (hpos : 0 < pvbsPeriodicDispersion ‖q‖ q.arg N m) {γ : ℝ}
    (hgap : haveI : NeZero N := ⟨by omega⟩;
      ManyBody.IsGapped (parentRingInteraction (pvbsTensor q) 2 N).hamiltonian 0 γ) :
    γ ≤ pvbsPeriodicDispersion ‖q‖ q.arg N m := by
  have : NeZero N := ⟨by omega⟩
  have heig := toEuclideanLin_hamiltonian_parentRingInteraction_pvbs_fourierMode ‖q‖ q.arg hN m
  rw [Complex.norm_mul_exp_arg_mul_I q] at heig
  rcases hgap.right _ (Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr heig, pvbsFourierMode_ne_zero N m⟩) with h0 | hle
  · exact absurd (Complex.ofReal_injective h0) hpos.ne'
  · simpa only [zero_add] using Complex.real_le_real.mp hle

/-- Exact finite-ring spectral gap for noncritical complex `q` with `(q / ‖q‖)^N = 1`. -/
theorem hamiltonian_parentRingInteraction_pvbs_complex_gap_exact_of_phase_pow_eq_one
    (q : ℂ) (hq : q ≠ 0) (hnorm : ‖q‖ ≠ 1) {N : ℕ} (hN : 2 ≤ N)
    (hres : (q / (‖q‖ : ℂ)) ^ N = 1) :
    haveI : NeZero N := ⟨by omega⟩;
    ManyBody.IsGapped (parentRingInteraction (pvbsTensor q) 2 N).hamiltonian 0
      ((‖q‖ - 1) ^ 2 / (1 + ‖q‖ ^ 2)) ∧
    ∀ γ : ℝ, ManyBody.IsGapped (parentRingInteraction (pvbsTensor q) 2 N).hamiltonian 0 γ →
      γ ≤ (‖q‖ - 1) ^ 2 / (1 + ‖q‖ ^ 2) := by
  have : NeZero N := ⟨by omega⟩
  refine ⟨isGapped_hamiltonian_parentRingInteraction_pvbs_complex q hN, fun γ hgap => ?_⟩
  have hexp : Complex.exp (((N : ℝ) * q.arg : ℝ) * Complex.I) = 1 := by
    have hq0 : q / (‖q‖ : ℂ) = Complex.exp ((q.arg : ℂ) * Complex.I) := by
      nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I q]
      exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hq).ne')
    rw [hq0, ← Complex.exp_natCast_mul] at hres; simpa [mul_assoc] using hres
  obtain ⟨m, hm⟩ := exists_pvbsPeriodicDispersion_eq_gap_of_exp_eq_one ‖q‖ q.arg (by omega) hexp
  have hc : 0 < (‖q‖ - 1) ^ 2 / (1 + ‖q‖ ^ 2) :=
    div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hnorm)) (by positivity)
  exact hm ▸ gap_le_pvbsPeriodicDispersion q hN m (hm.symm ▸ hc) hgap

/-- Zero-phase (`θ = 0`) specialization: the finite periodic one-species PVBS gap is exactly
`(μ - 1)² / (1 + μ²)` for every positive noncritical hopping `μ` and every ring of `N ≥ 2` sites. -/
theorem hamiltonian_parentRingInteraction_pvbs_gap_exact (μ : ℝ) (hμ : 0 < μ) (hμne : μ ≠ 1) :
    0 < (μ - 1) ^ 2 / (1 + μ ^ 2) ∧ ∀ (N : ℕ) (hN : 2 ≤ N),
      haveI : NeZero N := ⟨by omega⟩;
      ManyBody.IsGapped (parentRingInteraction (pvbsTensor (μ : ℂ)) 2 N).hamiltonian 0
        ((μ - 1) ^ 2 / (1 + μ ^ 2)) ∧
      ∀ γ : ℝ, ManyBody.IsGapped (parentRingInteraction (pvbsTensor (μ : ℂ)) 2 N).hamiltonian 0 γ →
        γ ≤ (μ - 1) ^ 2 / (1 + μ ^ 2) := by
  have hnorm : ‖(μ : ℂ)‖ = μ := by rw [Complex.norm_real, Real.norm_of_nonneg hμ.le]
  have hq : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
  refine ⟨div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hμne)) (by positivity), fun N hN => ?_⟩
  simpa only [hnorm] using
    hamiltonian_parentRingInteraction_pvbs_complex_gap_exact_of_phase_pow_eq_one
      (μ : ℂ) hq (by rwa [hnorm]) hN (by rw [hnorm, div_self hq, one_pow])

/-- Minimum periodic one-particle Fourier energy on a ring of `N` sites (zero for `N = 0`). -/
noncomputable def pvbsPeriodicMinDispersion (μ θ : ℝ) (N : ℕ) : ℝ :=
  if hN : 0 < N then
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) (pvbsPeriodicDispersion μ θ N)
  else 0

/-- Finite-ring two-sided sandwich bound for `pvbsPeriodicMinDispersion` at any `μ ≥ 0`, `θ : ℝ`. -/
theorem pvbsPeriodicMinDispersion_bounds (μ : ℝ) (hμ : 0 ≤ μ) (θ : ℝ) {N : ℕ} (hN : 0 < N) :
    (μ - 1) ^ 2 / (1 + μ ^ 2) ≤ pvbsPeriodicMinDispersion μ θ N ∧
      pvbsPeriodicMinDispersion μ θ N ≤ 1 - (2 * μ / (1 + μ ^ 2)) * Real.cos (Real.pi / N) := by
  have : NeZero N := ⟨hN.ne'⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have ha : 0 ≤ 2 * μ / (1 + μ ^ 2) := by positivity
  rw [pvbsPeriodicMinDispersion, dite_eq_left hN]
  constructor
  · rw [Finset.le_inf'_iff]; intro m _; rw [bulkGap_eq_one_sub, pvbsPeriodicDispersion]
    nlinarith only [Real.cos_le_one (2 * Real.pi * (m.val : ℝ) / (N : ℝ) + θ), ha]
  · let k : ℤ := round (-(N : ℝ) * θ / (2 * Real.pi))
    let m : Fin N := ⟨(k : ZMod N).val, ZMod.val_lt _⟩
    refine (Finset.inf'_le (pvbsPeriodicDispersion μ θ N) (Finset.mem_univ m)).trans ?_
    obtain ⟨r, hr⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((m.val : ℤ) - k) N).mp (by simp [m])
    have hshift : 2 * Real.pi * (m.val : ℝ) / (N : ℝ) + θ =
        (2 * Real.pi * (k : ℝ) / (N : ℝ) + θ) + (r : ℝ) * (2 * Real.pi) := by
      have hmk : (m.val : ℝ) - (k : ℝ) = (N : ℝ) * (r : ℝ) := by exact_mod_cast hr
      field_simp [hNpos.ne']; linear_combination 2 * Real.pi * hmk
    have habs : |2 * Real.pi * (k : ℝ) / (N : ℝ) + θ| ≤ Real.pi / (N : ℝ) := by
      rw [show 2 * Real.pi * (k : ℝ) / (N : ℝ) + θ =
          -(2 * Real.pi / (N : ℝ)) * (-(N : ℝ) * θ / (2 * Real.pi) - (k : ℝ)) by
            field_simp [Real.two_pi_pos.ne', hNpos.ne']; ring,
        abs_mul, abs_neg, abs_of_pos (div_pos Real.two_pi_pos hNpos)]
      exact (mul_le_mul_of_nonneg_left (abs_sub_round _)
        (div_pos Real.two_pi_pos hNpos).le).trans_eq (by ring)
    have hcos_ge : Real.cos (Real.pi / (N : ℝ)) ≤
        Real.cos (2 * Real.pi * (m.val : ℝ) / (N : ℝ) + θ) := by
      rw [hshift, Real.cos_add_int_mul_two_pi, ← Real.cos_abs (2 * Real.pi * (k : ℝ) / (N : ℝ) + θ)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
        (div_le_self Real.pi_pos.le (by exact_mod_cast (show 1 ≤ N by omega))) habs
    rw [pvbsPeriodicDispersion]; nlinarith only [ha, hcos_ge]

private theorem tendsto_one_sub_cos_pi_div (μ : ℝ) :
    Filter.Tendsto (fun N : ℕ => 1 - (2 * μ / (1 + μ ^ 2)) * Real.cos (Real.pi / (N : ℝ)))
      Filter.atTop (𝓝 ((μ - 1) ^ 2 / (1 + μ ^ 2))) := by
  have hcos : Filter.Tendsto (fun N : ℕ => Real.cos (Real.pi / (N : ℝ))) Filter.atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.cos_zero] using (Real.continuous_cos.tendsto 0).comp
      (Filter.Tendsto.div_atTop tendsto_const_nhds tendsto_natCast_atTop_atTop)
  simpa only [mul_one, bulkGap_eq_one_sub] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub (hcos.const_mul (2 * μ / (1 + μ ^ 2)))

/-- For every `μ ≥ 0` and `θ : ℝ`, `pvbsPeriodicMinDispersion μ θ N → (μ - 1)² / (1 + μ²)`. -/
theorem tendsto_pvbsPeriodicMinDispersion (μ : ℝ) (hμ : 0 ≤ μ) (θ : ℝ) :
    Filter.Tendsto (pvbsPeriodicMinDispersion μ θ) Filter.atTop
      (𝓝 ((μ - 1) ^ 2 / (1 + μ ^ 2))) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_one_sub_cos_pi_div μ)
    (by filter_upwards [Filter.eventually_ge_atTop 1] with N hN
        exact (pvbsPeriodicMinDispersion_bounds μ hμ θ hN).left)
    (by filter_upwards [Filter.eventually_ge_atTop 1] with N hN
        exact (pvbsPeriodicMinDispersion_bounds μ hμ θ hN).right)

/-- Asymptotic exactness of the periodic gap lower bound for every noncritical complex `q : ℂ`:
any eventual uniform gap lower bound satisfies `γ ≤ (‖q‖ - 1)² / (1 + ‖q‖²)`. -/
theorem hamiltonian_parentRingInteraction_pvbs_complex_eventual_gap_le (q : ℂ) (hnorm : ‖q‖ ≠ 1)
    {γ : ℝ} (hgap : ∃ N₀ : ℕ, ∀ (N : ℕ) (hN : 2 ≤ N), N₀ ≤ N →
      haveI : NeZero N := ⟨by omega⟩;
      ManyBody.IsGapped (parentRingInteraction (pvbsTensor q) 2 N).hamiltonian 0 γ) :
    γ ≤ (‖q‖ - 1) ^ 2 / (1 + ‖q‖ ^ 2) := by
  obtain ⟨N₀, hN₀⟩ := hgap
  refine ge_of_tendsto (tendsto_pvbsPeriodicMinDispersion ‖q‖ (norm_nonneg q) q.arg) ?_
  filter_upwards [Filter.eventually_ge_atTop (max N₀ 2)] with N hN
  have hN2 : 2 ≤ N := (le_max_right N₀ 2).trans hN
  rw [pvbsPeriodicMinDispersion, dite_eq_left (by omega : 0 < N), Finset.le_inf'_iff]; intro m _
  have hpos : 0 < pvbsPeriodicDispersion ‖q‖ q.arg N m := by
    have hc : 0 < (‖q‖ - 1) ^ 2 / (1 + ‖q‖ ^ 2) :=
      div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hnorm)) (by positivity)
    rw [bulkGap_eq_one_sub] at hc; rw [pvbsPeriodicDispersion]
    have ha : 0 ≤ 2 * ‖q‖ / (1 + ‖q‖ ^ 2) := by positivity
    nlinarith only [Real.cos_le_one (2 * Real.pi * (m.val : ℝ) / (N : ℝ) + q.arg), hc, ha]
  exact gap_le_pvbsPeriodicDispersion q hN2 m hpos (hN₀ N hN2 ((le_max_left N₀ 2).trans hN))

/-! ### Section 3: Open-chain one-particle exact spectrum -/

/-- The `(N - 1) × N` bidiagonal factor matrix `B_q` with entries
`(B_q)_{i, j} = (1 + ‖q‖²)^{-1/2} (δ_{j, i+1} - q δ_{j, i})`, whose product `B_qᴴ * B_q` is the
one-particle restriction of the canonical open-chain PVBS parent Hamiltonian. -/
noncomputable def pvbsOpenOneParticleFactor (q : ℂ) (N : ℕ) : Matrix (Fin (N - 1)) (Fin N) ℂ :=
  Matrix.of fun i j =>
    ((Real.sqrt (1 + ‖q‖ ^ 2) : ℝ) : ℂ)⁻¹ *
      ((if j.val = i.val + 1 then (1 : ℂ) else 0) - if j.val = i.val then q else 0)

/-- Diagonal phase gauge matrix `U_θ = diag(e^{i j θ})` of size `M × M`. -/
noncomputable def pvbsPhaseGauge (θ : ℝ) (M : ℕ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.diagonal fun i : Fin M => Complex.exp (((i.val : ℝ) * θ : ℝ) * Complex.I)

/-- The `M × M` real symmetric Dirichlet tridiagonal Toeplitz matrix with diagonal `1` and
off-diagonal `-(μ / (1 + μ²))`. -/
noncomputable def pvbsDirichletToeplitz (μ : ℝ) (M : ℕ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun i k =>
    (if i = k then (1 : ℂ) else 0) -
      ((μ / (1 + μ ^ 2) : ℝ) : ℂ) *
        ((if k.val = i.val + 1 then (1 : ℂ) else 0) +
          if i.val = k.val + 1 then (1 : ℂ) else 0)

/-- Exact open-chain one-particle eigenvalues `1 - (2μ / (1 + μ²)) cos(π (m + 1) / N)` for
`m : Fin (N - 1)` (indexing `m + 1 ∈ {1, ..., N - 1}`). -/
noncomputable def pvbsOpenDispersion (μ : ℝ) (N : ℕ) (m : Fin (N - 1)) : ℝ :=
  1 - (2 * μ / (1 + μ ^ 2)) * Real.cos (Real.pi * (m.val + 1 : ℝ) / N)

/-- The `m`-th Dirichlet standing-wave sine vector `s_i^{(m)} = sin(π (m + 1) (i + 1) / N)`. -/
noncomputable def pvbsDirichletSine (N : ℕ) (m : Fin (N - 1)) : Fin (N - 1) → ℂ :=
  fun i => (Real.sin (Real.pi * (m.val + 1 : ℝ) * (i.val + 1 : ℝ) / N) : ℂ)

/-- The diagonal phase gauge matrix `U_θ` is unitary. -/
theorem pvbsPhaseGauge_mem_unitaryGroup (θ : ℝ) (M : ℕ) :
    pvbsPhaseGauge θ M ∈ Matrix.unitaryGroup (Fin M) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, pvbsPhaseGauge,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext i
  simp only [Pi.star_apply, RCLike.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, mul_neg, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

private theorem sum_fin_ite_val {M : ℕ} (a : ℕ) (ha : a < M) (g : Fin M → ℂ) :
    (∑ j : Fin M, if j.val = a then g j else 0) = g ⟨a, ha⟩ :=
  Finset.sum_eq_single ⟨a, ha⟩ (fun _ _ hb => ite_eq_right fun h => absurd (Fin.ext h) hb)
    (fun h => absurd (Finset.mem_univ _) h) |>.trans (by simp)

private theorem sum_pvbsFactor_row (q : ℂ) {N : ℕ} (hN : 2 ≤ N) (i : Fin (N - 1))
    (g : Fin N → ℂ) :
    (∑ j : Fin N, pvbsOpenOneParticleFactor q N i j * g j) =
      ((Real.sqrt (1 + ‖q‖ ^ 2) : ℝ) : ℂ)⁻¹ *
        (g ⟨i.val + 1, by omega⟩ - q * g ⟨i.val, by omega⟩) := by
  simp only [pvbsOpenOneParticleFactor, Matrix.of_apply, mul_assoc, ← Finset.mul_sum]
  congr 1; simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
  rw [sum_fin_ite_val (i.val + 1) (by omega) g,
    sum_fin_ite_val i.val (by omega) (fun j => q * g j)]

/-- Factorization of the canonical open-chain PVBS parent Hamiltonian on the one-particle sector:
`H^{open}_{q, N} W(f) = W((B_qᴴ * B_q) f)` for every `q : ℂ`, `N ≥ 2`, and `f : Fin N → ℂ`.
Source: Bachmann--Nachtergaele, arXiv:1112.4097, Section II, equations (4)--(8). -/
theorem toEuclideanLin_hamiltonian_parentChainInteraction_pvbs_oneMagnon (q : ℂ) {N : ℕ}
    (hN : 2 ≤ N) (f : Fin N → ℂ) :
    Matrix.toEuclideanLin (parentChainInteraction (pvbsTensor q) 2 N).hamiltonian
        (WithLp.toLp 2 (SpinChain.oneMagnon f)) =
      WithLp.toLp 2 (SpinChain.oneMagnon
        (((pvbsOpenOneParticleFactor q N)ᴴ * pvbsOpenOneParticleFactor q N) *ᵥ f)) := by
  let : NeZero N := ⟨by omega⟩
  have hsq : (((Real.sqrt (1 + ‖q‖ ^ 2) : ℝ) : ℂ)⁻¹) ^ 2 = (1 + (‖q‖ : ℂ) ^ 2)⁻¹ := by
    rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl
  have hterm (i : Fin (N + 1 - 2)) (σ : Cfg 2 N) :
      Matrix.toEuclideanLin ((parentChainInteraction (pvbsTensor q) 2 N).term i)
          (WithLp.toLp 2 (SpinChain.oneMagnon f)) σ =
        ((((‖q‖ ^ 2 : ℝ) : ℂ) * (σ ⟨i.val, by omega⟩).val + (σ ⟨i.val + 1, by omega⟩).val) *
            SpinChain.oneMagnon f σ -
          (if σ ⟨i.val, by omega⟩ = σ ⟨i.val + 1, by omega⟩ then 0
            else (if σ ⟨i.val, by omega⟩ = 0 then q else star q) *
              SpinChain.oneMagnon f (σ ∘ Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩))) /
          (1 + (‖q‖ ^ 2 : ℝ) : ℂ) := by
    rw [ManyBody.Interaction.chainTranslates_term_eq_translationInvariant_term _ (by omega : 0 < 2),
      toEuclideanLin_parentRingInteraction_term_pvbs_complex_apply q hN,
      show cyclicForwardSite (⟨i.val, by omega⟩ : Fin N) 1 = ⟨i.val + 1, by omega⟩ from
        Fin.ext (by simp only [cyclicForwardSite]; exact Nat.mod_eq_of_lt (by omega))]
  rw [ManyBody.Interaction.hamiltonian, map_sum]; ext σ
  simp only [LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply, hterm]
  simp_rw [SpinChain.oneMagnon_comp_swap]
  by_cases hσ : ∃ j, σ = SpinChain.singleDown j
  · obtain ⟨j, rfl⟩ := hσ
    change ∑ i : Fin (N + 1 - 2), _ =
      SpinChain.oneMagnon (((pvbsOpenOneParticleFactor q N)ᴴ *
        pvbsOpenOneParticleFactor q N) *ᵥ f) (SpinChain.singleDown j)
    simp only [SpinChain.oneMagnon_singleDown]; rw [← Matrix.mulVec_mulVec]
    change ∑ i : Fin (N + 1 - 2), _ = ∑ i : Fin (N - 1),
      star (pvbsOpenOneParticleFactor q N i j) * (pvbsOpenOneParticleFactor q N *ᵥ f) i
    simp_rw [show ∀ i : Fin (N - 1), (pvbsOpenOneParticleFactor q N *ᵥ f) i = _ from
      fun i => sum_pvbsFactor_row q hN i f]
    refine Finset.sum_equiv (finCongr (by omega : N + 1 - 2 = N - 1)) (by simp) fun i _ => ?_
    have hne : (⟨i.val, by omega⟩ : Fin N) ≠ ⟨i.val + 1, by omega⟩ := fun h =>
      absurd (congrArg Fin.val h) (by simp)
    simp only [Function.comp_apply, pvbsOpenOneParticleFactor, Matrix.of_apply, finCongr_apply,
      Fin.val_cast, RCLike.star_def, map_mul, map_inv₀, map_sub, apply_ite (starRingEnd ℂ),
      map_one, map_zero, Complex.conj_ofReal]
    by_cases hj0 : j.val = i.val
    · rw [show j = ⟨i.val, by omega⟩ from Fin.ext hj0]
      simp only [SpinChain.singleDown, ↓reduceIte, hne.symm, Fin.val_one, Fin.val_zero,
        Nat.cast_one, Nat.cast_zero, mul_one, add_zero, one_ne_zero, Equiv.swap_apply_left,
        show i.val ≠ i.val + 1 by omega, zero_sub, div_eq_inv_mul]
      rw [← RCLike.star_def]; push_cast
      linear_combination (star q * f ⟨i.val + 1, by omega⟩ -
        (‖q‖ : ℂ) ^ 2 * f ⟨i.val, by omega⟩) * hsq -
        ((Real.sqrt (1 + ‖q‖ ^ 2) : ℝ) : ℂ)⁻¹ ^ 2 * f ⟨i.val, by omega⟩ * mul_star_eq_norm_sq q
    · by_cases hj1 : j.val = i.val + 1
      · rw [show j = ⟨i.val + 1, by omega⟩ from Fin.ext hj1]
        simp [SpinChain.singleDown, hne, div_eq_inv_mul]
        linear_combination (q * f ⟨i.val, by omega⟩ - f ⟨i.val + 1, by omega⟩) * hsq
      · simp [SpinChain.singleDown, show (⟨i.val, by omega⟩ : Fin N) ≠ j from fun h =>
            hj0 (congrArg Fin.val h).symm,
          show (⟨i.val + 1, by omega⟩ : Fin N) ≠ j from fun h => hj1 (congrArg Fin.val h).symm,
          hj0, hj1]
  · simp [fun g : Fin N → ℂ => SpinChain.oneMagnon_eq_zero_of_not_singleDown g (by simpa using hσ)]

/-- Gauge equivalence of `B_q * B_qᴴ` with the phase-independent Dirichlet tridiagonal Toeplitz
matrix `T_{Dir}(μ)`: for `q = μ e^{iθ}` and `N ≥ 2`, `U_θᴴ (B_q B_qᴴ) U_θ = T_{Dir}(μ)`. -/
theorem pvbsPhaseGauge_conj_pvbsOpenOneParticleFactor_mul_conjTranspose (μ θ : ℝ) {N : ℕ}
    (hN : 2 ≤ N) :
    (pvbsPhaseGauge θ (N - 1))ᴴ *
      (pvbsOpenOneParticleFactor ((μ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) N *
        (pvbsOpenOneParticleFactor ((μ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) N)ᴴ) *
      pvbsPhaseGauge θ (N - 1) =
    pvbsDirichletToeplitz μ (N - 1) := by
  let q : ℂ := (μ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hnorm : ‖q‖ ^ 2 = μ ^ 2 := norm_sq_ofReal_mul_exp μ θ
  have hd : (1 + (μ : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 1 + μ ^ 2).ne'
  have hsq : (((Real.sqrt (1 + ‖q‖ ^ 2) : ℝ) : ℂ)⁻¹) *
      star (((Real.sqrt (1 + ‖q‖ ^ 2) : ℝ) : ℂ)⁻¹) = ((1 + μ ^ 2 : ℝ) : ℂ)⁻¹ := by
    rw [hnorm, RCLike.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  have hexp (i k : Fin (N - 1)) (s : ℂ) (hs : (k.val : ℂ) - (i.val : ℂ) = s) :
      Complex.exp (-((i.val : ℂ) * (θ : ℂ) * Complex.I)) *
        Complex.exp (-(s * (θ : ℂ)) * Complex.I) *
        Complex.exp ((k.val : ℂ) * (θ : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_add]; convert Complex.exp_zero; rw [← hs]; ring
  ext i k
  rw [pvbsPhaseGauge, Matrix.diagonal_conjTranspose, Matrix.mul_assoc,
    Matrix.diagonal_mul, Matrix.mul_diagonal, pvbsDirichletToeplitz, Matrix.of_apply]
  change star (Complex.exp (((i.val : ℝ) * θ : ℝ) * Complex.I)) *
      ((∑ j : Fin N, pvbsOpenOneParticleFactor q N i j *
        star (pvbsOpenOneParticleFactor q N k j)) *
        Complex.exp (((k.val : ℝ) * θ : ℝ) * Complex.I)) = _
  rw [sum_pvbsFactor_row q hN]
  simp only [pvbsOpenOneParticleFactor, Matrix.of_apply, star_mul', star_sub, apply_ite star,
    star_one, star_zero, RCLike.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, mul_neg]
  rw [show ∀ s a b : ℂ, s * ((starRingEnd ℂ) s * a - q * ((starRingEnd ℂ) s * b)) =
      (s * star s) * (a - q * b) from fun _ _ _ => by rw [RCLike.star_def]; ring, hsq]
  by_cases hik : i = k
  · subst hik
    simp only [↓reduceIte, ite_eq_right (show i.val ≠ i.val + 1 by omega),
      ite_eq_right (show i.val + 1 ≠ i.val by omega), sub_zero, zero_sub, mul_neg,
      sub_neg_eq_add, add_zero, mul_zero]
    rw [← RCLike.star_def, mul_star_eq_norm_sq q, ← Complex.ofReal_pow, hnorm]; push_cast
    rw [inv_mul_cancel₀ hd, one_mul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  · have hne : i.val ≠ k.val := Fin.val_ne_of_ne hik
    have hne' : i.val + 1 ≠ k.val + 1 := by omega
    by_cases hup : k.val = i.val + 1
    · simp only [ite_eq_right hik, ite_eq_right hne', ite_eq_left hup.symm, ite_eq_left hup,
        ite_eq_right (show i.val ≠ k.val + 1 by omega), ite_eq_right hne, zero_sub, sub_zero,
        add_zero, mul_zero, mul_one]
      rw [← RCLike.star_def, star_ofReal_mul_exp]; push_cast; rw [div_eq_inv_mul]
      have h1 := hexp i k 1 (by rw [hup]; push_cast; ring); simp only [one_mul] at h1
      linear_combination (-(1 + (μ : ℂ) ^ 2)⁻¹ * (μ : ℂ)) * h1
    · by_cases hdn : i.val = k.val + 1
      · simp only [ite_eq_right hik, ite_eq_right hne',
          ite_eq_right (show i.val + 1 ≠ k.val by omega), ite_eq_left hdn, ite_eq_right hup,
          ite_eq_right hne, sub_zero, zero_sub, zero_add, mul_one]
        dsimp only [q]; push_cast; rw [div_eq_inv_mul]
        have h1 := hexp i k (-1) (by rw [hdn]; push_cast; ring)
        simp only [neg_mul, one_mul, neg_neg] at h1
        linear_combination (-(1 + (μ : ℂ) ^ 2)⁻¹ * (μ : ℂ)) * h1
      · simp [hik, hne, hup, hdn, show i.val + 1 ≠ k.val by omega]

/-- Exact Dirichlet standing-wave eigenproblem for the tridiagonal Toeplitz matrix `T_{Dir}(μ)`. -/
theorem pvbsDirichletToeplitz_mulVec_sine (μ : ℝ) {N : ℕ} (hN : 2 ≤ N) (m : Fin (N - 1)) :
    pvbsDirichletToeplitz μ (N - 1) *ᵥ pvbsDirichletSine N m =
      (pvbsOpenDispersion μ N m : ℂ) • pvbsDirichletSine N m := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  funext i
  simp only [Matrix.mulVec, dotProduct, pvbsDirichletToeplitz, Matrix.of_apply, Pi.smul_apply,
    smul_eq_mul, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, ite_mul,
    one_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  have hup : (∑ k : Fin (N - 1), if k.val = i.val + 1 then pvbsDirichletSine N m k else 0) =
      (Real.sin (Real.pi * (m.val + 1 : ℝ) * (i.val + 2 : ℝ) / N) : ℂ) := by
    by_cases hi : i.val + 1 < N - 1
    · rw [sum_fin_ite_val (i.val + 1) hi (pvbsDirichletSine N m)]
      simp only [pvbsDirichletSine, Nat.cast_add, Nat.cast_one]; congr 2; ring
    · rw [Finset.sum_eq_zero fun b _ => ite_eq_right (by omega),
        show Real.pi * (m.val + 1 : ℝ) * (i.val + 2 : ℝ) / (N : ℝ) =
          ((m.val + 1 : ℕ) : ℝ) * Real.pi by
            rw [show (i.val + 2 : ℝ) = (N : ℝ) by exact_mod_cast (by omega : i.val + 2 = N)]
            push_cast; field_simp [hN0], Real.sin_nat_mul_pi, Complex.ofReal_zero]
  have hdn : (∑ k : Fin (N - 1), if i.val = k.val + 1 then pvbsDirichletSine N m k else 0) =
      (Real.sin (Real.pi * (m.val + 1 : ℝ) * (i.val : ℝ) / N) : ℂ) := by
    by_cases hi : 0 < i.val
    · simp_rw [show ∀ b : Fin (N - 1), (i.val = b.val + 1) ↔ (b.val = i.val - 1) by omega]
      rw [sum_fin_ite_val (i.val - 1) (by omega) (pvbsDirichletSine N m)]
      have hsub : ((i.val - 1 : ℕ) : ℝ) + 1 = (i.val : ℝ) := by
        exact_mod_cast (by omega : i.val - 1 + 1 = i.val)
      simp only [pvbsDirichletSine, hsub]
    · rw [Finset.sum_eq_zero fun b _ => ite_eq_right (by omega)]; simp [show i.val = 0 by omega]
  rw [hup, hdn, pvbsDirichletSine, pvbsOpenDispersion, ← Complex.ofReal_add]
  set a := Real.pi * (m.val + 1 : ℝ) * (i.val + 1 : ℝ) / N
  set b := Real.pi * (m.val + 1 : ℝ) / N
  rw [show Real.pi * (m.val + 1 : ℝ) * (i.val + 2 : ℝ) / N = a + b by dsimp [a, b]; ring,
    show Real.pi * (m.val + 1 : ℝ) * (i.val : ℝ) / N = a - b by dsimp [a, b]; ring,
    Real.sin_add, Real.sin_sub]
  push_cast; ring

private theorem pi_mul_succ_div_lt_pi {N : ℕ} (hN : 2 ≤ N) (m : Fin (N - 1)) :
    Real.pi * (m.val + 1 : ℝ) / N < Real.pi := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rw [div_lt_iff₀ hNpos]
  nlinarith only [Real.pi_pos,
    (by exact_mod_cast (show m.val + 1 < N by omega) : (m.val + 1 : ℝ) < N), hN]

private theorem pvbsDirichletSine_ne_zero {N : ℕ} (hN : 2 ≤ N) (m : Fin (N - 1)) :
    WithLp.toLp 2 (pvbsDirichletSine N m) ≠ (0 : EuclideanSpace ℂ (Fin (N - 1))) := fun h => by
  have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin (N - 1)) => v ⟨0, by omega⟩) h
  simp only [pvbsDirichletSine, Nat.cast_zero, zero_add, mul_one, PiLp.zero_apply,
    Complex.ofReal_eq_zero] at h0
  exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (pi_mul_succ_div_lt_pi hN m)).ne' h0

private theorem pvbsOpenDispersion_pos (μ : ℝ) (hμ : 0 ≤ μ) {N : ℕ} (hN : 2 ≤ N)
    (m : Fin (N - 1)) : 0 < pvbsOpenDispersion μ N m := by
  have hcos : Real.cos (Real.pi * (m.val + 1 : ℝ) / N) < 1 := by
    simpa only [Real.cos_zero] using
      Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (pi_mul_succ_div_lt_pi hN m).le (by positivity)
  have ha1 : 2 * μ / (1 + μ ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith only [sq_nonneg (μ - 1)]
  rw [pvbsOpenDispersion]
  rcases eq_or_lt_of_le (show 0 ≤ 2 * μ / (1 + μ ^ 2) by positivity) with h0 | _
  · rw [← h0, zero_mul, sub_zero]; exact zero_lt_one
  · nlinarith

private theorem hasEigenvalue_mem_of_orthogonal_eigenvectors
    {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {v : ι → EuclideanSpace ℂ n} {ev : ι → ℝ}
    (hcard : Fintype.card ι = Fintype.card n) (hne : ∀ i, v i ≠ 0)
    (horth : Pairwise fun i j => ⟪v i, v j⟫_ℂ = 0)
    (heig : ∀ i, Matrix.toEuclideanLin A (v i) = (ev i : ℂ) • v i)
    {c : ℂ} (hc : Module.End.HasEigenvalue (Matrix.toEuclideanLin A) c) : ∃ i, c = (ev i : ℂ) := by
  classical
  have hli : LinearIndependent ℂ v := Fintype.linearIndependent_iff.mpr fun a ha i => by
    have hi := congrArg (⟪v i, ·⟫_ℂ) ha
    simp only [inner_zero_right, inner_sum, inner_smul_right] at hi
    rw [Finset.sum_eq_single i (fun j _ hji => by simp [horth (Ne.symm hji)])
      (fun h => absurd (Finset.mem_univ i) h)] at hi
    exact (mul_eq_zero.mp hi).resolve_right ((inner_self_ne_zero (𝕜 := ℂ)).mpr (hne i))
  have hspan : Submodule.span ℂ (Set.range v) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by rw [hcard, finrank_euclideanSpace])
  obtain ⟨w, hw⟩ := hc.exists_hasEigenvector
  obtain ⟨i, hi⟩ : ∃ i, ⟪v i, w⟫_ℂ ≠ 0 := by
    by_contra h; push Not at h
    have hw_orth : w ∈ (Submodule.span ℂ (Set.range v))ᗮ := by
      rw [Submodule.mem_orthogonal]; intro u hu
      exact Submodule.span_induction (by rintro _ ⟨i, rfl⟩; exact h i) (by simp)
        (fun _ _ _ _ hx hy => by simp [inner_add_left, hx, hy])
        (fun _ _ _ hx => by simp [inner_smul_left, hx]) hu
    rw [hspan, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hw_orth
    exact hw.right hw_orth
  have hsym := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA) (v i) w
  rw [heig i, hw.apply_eq_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at hsym
  exact ⟨i, mul_right_cancel₀ hi hsym.symm⟩

private noncomputable abbrev pvbsOpenU (q : ℂ) (N : ℕ) (m : Fin (N - 1)) :
    EuclideanSpace ℂ (Fin (N - 1)) :=
  WithLp.toLp 2 (pvbsPhaseGauge q.arg (N - 1) *ᵥ pvbsDirichletSine N m)

private theorem pvbsOpenU_props (q : ℂ) {N : ℕ} (hN : 2 ≤ N) :
    (∀ m, Matrix.toEuclideanLin
        (pvbsOpenOneParticleFactor q N * (pvbsOpenOneParticleFactor q N)ᴴ) (pvbsOpenU q N m) =
      (pvbsOpenDispersion ‖q‖ N m : ℂ) • pvbsOpenU q N m) ∧
    (∀ m, pvbsOpenU q N m ≠ 0) ∧
    Pairwise fun m₁ m₂ : Fin (N - 1) => ⟪pvbsOpenU q N m₁, pvbsOpenU q N m₂⟫_ℂ = 0 := by
  have hU := Matrix.mem_unitaryGroup_iff.mp (pvbsPhaseGauge_mem_unitaryGroup q.arg (N - 1))
  rw [Matrix.star_eq_conjTranspose] at hU
  have hinner (x y : Fin (N - 1) → ℂ) :
      ⟪WithLp.toLp 2 (pvbsPhaseGauge q.arg (N - 1) *ᵥ x),
        WithLp.toLp 2 (pvbsPhaseGauge q.arg (N - 1) *ᵥ y)⟫_ℂ =
      ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫_ℂ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, pvbsPhaseGauge, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hu : (starRingEnd ℂ) (Complex.exp (((i.val : ℝ) * q.arg : ℝ) * Complex.I)) *
        Complex.exp (((i.val : ℝ) * q.arg : ℝ) * Complex.I) = 1 := by
      rw [← Complex.exp_conj]; simp [← Complex.exp_add]
    rw [map_mul]; linear_combination (y i * (starRingEnd ℂ) (x i)) * hu
  have hconj := pvbsPhaseGauge_conj_pvbsOpenOneParticleFactor_mul_conjTranspose ‖q‖ q.arg hN
  rw [Complex.norm_mul_exp_arg_mul_I q] at hconj
  refine ⟨fun m => by
    ext i
    change ((pvbsOpenOneParticleFactor q N * (pvbsOpenOneParticleFactor q N)ᴴ) *ᵥ
        (pvbsPhaseGauge q.arg (N - 1) *ᵥ pvbsDirichletSine N m)) i = _
    rw [Matrix.mulVec_mulVec,
      show pvbsOpenOneParticleFactor q N * (pvbsOpenOneParticleFactor q N)ᴴ *
          pvbsPhaseGauge q.arg (N - 1) =
          pvbsPhaseGauge q.arg (N - 1) * pvbsDirichletToeplitz ‖q‖ (N - 1) by
        rw [← hconj, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul],
      ← Matrix.mulVec_mulVec, pvbsDirichletToeplitz_mulVec_sine ‖q‖ hN m, Matrix.mulVec_smul]; rfl,
    fun m h => pvbsDirichletSine_ne_zero hN m ((inner_self_eq_zero (𝕜 := ℂ)).mp (by
      have h0 : ⟪pvbsOpenU q N m, pvbsOpenU q N m⟫_ℂ = 0 := by rw [h, inner_zero_left]
      rwa [hinner] at h0)),
    fun m₁ m₂ hne => by
      change ⟪WithLp.toLp 2 (pvbsPhaseGauge q.arg (N - 1) *ᵥ pvbsDirichletSine N m₁),
        WithLp.toLp 2 (pvbsPhaseGauge q.arg (N - 1) *ᵥ pvbsDirichletSine N m₂)⟫_ℂ = 0
      rw [hinner]
      have hHerm : (pvbsDirichletToeplitz 1 (N - 1)).IsHermitian := by
        ext i k; by_cases hik : i = k <;> simp [pvbsDirichletToeplitz, hik, eq_comm, add_comm]
      have hsym := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hHerm)
        (WithLp.toLp 2 (pvbsDirichletSine N m₁)) (WithLp.toLp 2 (pvbsDirichletSine N m₂))
      have heig (m : Fin (N - 1)) : Matrix.toEuclideanLin (pvbsDirichletToeplitz 1 (N - 1))
          (WithLp.toLp 2 (pvbsDirichletSine N m)) =
          (pvbsOpenDispersion 1 N m : ℂ) • WithLp.toLp 2 (pvbsDirichletSine N m) :=
        PiLp.ext fun i => congrFun (pvbsDirichletToeplitz_mulVec_sine 1 hN m) i
      rw [heig m₁, heig m₂, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at hsym
      have hdiff : pvbsOpenDispersion 1 N m₁ ≠ pvbsOpenDispersion 1 N m₂ := fun heq => by
        rw [pvbsOpenDispersion, pvbsOpenDispersion] at heq
        have harg := Real.strictAntiOn_cos.injOn
          ⟨by positivity, (pi_mul_succ_div_lt_pi hN m₁).le⟩
          ⟨by positivity, (pi_mul_succ_div_lt_pi hN m₂).le⟩ (by linarith only [heq])
        have hval := mul_left_cancel₀ Real.pi_pos.ne'
          ((div_left_inj₀ (Nat.cast_ne_zero.mpr (by omega) : (N : ℝ) ≠ 0)).mp harg)
        exact hne (Fin.ext (by exact_mod_cast (show (m₁.val : ℝ) = m₂.val by linarith only [hval])))
      exact (mul_eq_zero.mp (show ((pvbsOpenDispersion 1 N m₁ - pvbsOpenDispersion 1 N m₂ : ℝ) : ℂ)
          * _ = 0 by push_cast; linear_combination hsym)).resolve_left
        (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hdiff))⟩

private theorem pvbsOpenMode_BHB_props (q : ℂ) {N : ℕ} (hN : 2 ≤ N) :
    let B := pvbsOpenOneParticleFactor q N
    (∀ m, Matrix.toEuclideanLin (Bᴴ * B) (Matrix.toEuclideanLin Bᴴ (pvbsOpenU q N m)) =
      (pvbsOpenDispersion ‖q‖ N m : ℂ) • Matrix.toEuclideanLin Bᴴ (pvbsOpenU q N m)) ∧
    (∀ m, Matrix.toEuclideanLin Bᴴ (pvbsOpenU q N m) ≠ 0) ∧
    (∀ m₁ m₂, ⟪Matrix.toEuclideanLin Bᴴ (pvbsOpenU q N m₁),
      Matrix.toEuclideanLin Bᴴ (pvbsOpenU q N m₂)⟫_ℂ =
        (pvbsOpenDispersion ‖q‖ N m₁ : ℂ) * ⟪pvbsOpenU q N m₁, pvbsOpenU q N m₂⟫_ℂ) := by
  let B := pvbsOpenOneParticleFactor q N
  obtain ⟨hBB, hune, _⟩ := pvbsOpenU_props q hN
  have hinner (m₁ m₂ : Fin (N - 1)) :
      ⟪Matrix.toEuclideanLin Bᴴ (pvbsOpenU q N m₁),
        Matrix.toEuclideanLin Bᴴ (pvbsOpenU q N m₂)⟫_ℂ =
        (pvbsOpenDispersion ‖q‖ N m₁ : ℂ) * ⟪pvbsOpenU q N m₁, pvbsOpenU q N m₂⟫_ℂ := by
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      show Matrix.toEuclideanLin B (Matrix.toEuclideanLin Bᴴ (pvbsOpenU q N m₁)) =
        Matrix.toEuclideanLin (B * Bᴴ) (pvbsOpenU q N m₁) by
          simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply],
      hBB m₁, inner_smul_left, Complex.conj_ofReal]
  refine ⟨fun m => by
    rw [show Matrix.toEuclideanLin (Bᴴ * B) (Matrix.toEuclideanLin Bᴴ (pvbsOpenU q N m)) =
        Matrix.toEuclideanLin Bᴴ (Matrix.toEuclideanLin (B * Bᴴ) (pvbsOpenU q N m)) by
          simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply],
      hBB m, map_smul],
    fun m h => by
      have h0 := hinner m m; rw [h, inner_zero_left] at h0
      rcases mul_eq_zero.mp h0.symm with hlam | hsn
      · exact (pvbsOpenDispersion_pos ‖q‖ (norm_nonneg q) hN m).ne' (Complex.ofReal_eq_zero.mp hlam)
      · exact hune m ((inner_self_eq_zero (𝕜 := ℂ)).mp hsn),
    hinner⟩

/-- Complete exact spectrum of the `(N - 1) × (N - 1)` matrix `B_q * B_qᴴ`: its eigenvalues are
precisely `1 - (2‖q‖ / (1 + ‖q‖²)) cos(π (m + 1) / N)` for `m : Fin (N - 1)`, independent of the
complex phase of `q`. -/
theorem hasEigenvalue_pvbsOpenOneParticleFactor_mul_conjTranspose_iff (q : ℂ) {N : ℕ}
    (hN : 2 ≤ N) (c : ℂ) :
    Module.End.HasEigenvalue
        (Matrix.toEuclideanLin
          (pvbsOpenOneParticleFactor q N * (pvbsOpenOneParticleFactor q N)ᴴ)) c ↔
      ∃ m : Fin (N - 1), c = (pvbsOpenDispersion ‖q‖ N m : ℂ) := by
  obtain ⟨hBB, hune, horth⟩ := pvbsOpenU_props q hN
  exact ⟨hasEigenvalue_mem_of_orthogonal_eigenvectors
      (Matrix.isHermitian_mul_conjTranspose_self _) rfl hune horth hBB,
    fun ⟨m, hm⟩ => hm ▸ Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr (hBB m), hune m⟩⟩

/-- Complete exact spectrum of the open-chain PVBS one-particle restriction `B_qᴴ * B_q`:
its eigenvalues are `0` (geometric boundary state) together with
`1 - (2‖q‖ / (1 + ‖q‖²)) cos(π (m + 1) / N)` for `m : Fin (N - 1)`, independent of the phase
of `q`. -/
theorem hasEigenvalue_pvbsOpenOneParticle_iff (q : ℂ) {N : ℕ} (hN : 2 ≤ N) (c : ℂ) :
    Module.End.HasEigenvalue
        (Matrix.toEuclideanLin
          ((pvbsOpenOneParticleFactor q N)ᴴ * pvbsOpenOneParticleFactor q N)) c ↔
      c = 0 ∨ ∃ m : Fin (N - 1), c = (pvbsOpenDispersion ‖q‖ N m : ℂ) := by
  let B := pvbsOpenOneParticleFactor q N
  let g : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 (fun j : Fin N => q ^ j.val)
  let v : Option (Fin (N - 1)) → EuclideanSpace ℂ (Fin N) :=
    Option.elim' g fun m => Matrix.toEuclideanLin Bᴴ (pvbsOpenU q N m)
  let ev : Option (Fin (N - 1)) → ℝ := Option.elim' 0 (pvbsOpenDispersion ‖q‖ N)
  obtain ⟨_, _, horthU⟩ := pvbsOpenU_props q hN
  obtain ⟨hveig, hvne, hvinner⟩ := pvbsOpenMode_BHB_props q hN
  have hBg : Matrix.toEuclideanLin B g = 0 := by
    ext i; change ∑ j : Fin N, pvbsOpenOneParticleFactor q N i j * q ^ j.val = 0
    rw [sum_pvbsFactor_row q hN]; simp only [pow_succ', sub_self, mul_zero]
  have hgne : g ≠ 0 := fun h => by
    simpa [g] using congrArg (fun w : EuclideanSpace ℂ (Fin N) => w ⟨0, by omega⟩) h
  have hgeig : Matrix.toEuclideanLin (Bᴴ * B) g = (0 : ℂ) • g := by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
      show Matrix.toLpLin 2 2 B g = 0 from hBg, map_zero, zero_smul]
  have hgv (m : Fin (N - 1)) : ⟪g, Matrix.toEuclideanLin Bᴴ (pvbsOpenU q N m)⟫_ℂ = 0 := by
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
      hBg, inner_zero_left]
  constructor
  · intro hc
    have hcard : Fintype.card (Option (Fin (N - 1))) = Fintype.card (Fin N) := by
      simp only [Fintype.card_option, Fintype.card_fin]; omega
    have horth : Pairwise fun x y => ⟪v x, v y⟫_ℂ = 0 := fun x y hxy => by
      rcases x with _ | m₁ <;> rcases y with _ | m₂
      · exact absurd rfl hxy
      · exact hgv m₂
      · dsimp only [v, Option.elim']; rw [← inner_conj_symm, hgv m₁, map_zero]
      · exact (hvinner m₁ m₂).trans (by rw [horthU ((Option.some_injective _).ne_iff.mp hxy),
          mul_zero])
    obtain ⟨x, hx⟩ := hasEigenvalue_mem_of_orthogonal_eigenvectors (ev := ev)
      (Matrix.isHermitian_conjTranspose_mul_self _) hcard
      (fun x => Option.casesOn x hgne hvne) horth
      (fun x => Option.casesOn x (by simpa [v, ev] using hgeig) hveig) hc
    cases x with
    | none => exact Or.inl (by simpa [ev] using hx)
    | some m => exact Or.inr ⟨m, by simpa [ev] using hx⟩
  · rintro (rfl | ⟨m, rfl⟩)
    · exact Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr (by simpa using hgeig), hgne⟩
    · exact Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr (hveig m), hvne m⟩

/-- Explicit nonzero one-particle eigenvectors of the full canonical open-chain PVBS parent
Hamiltonian `parentChainInteraction (pvbsTensor q) 2 N` with exact Dirichlet eigenvalues. -/
theorem toEuclideanLin_hamiltonian_parentChainInteraction_pvbs_openMode (q : ℂ) {N : ℕ}
    (hN : 2 ≤ N) (m : Fin (N - 1)) :
    let ψ : EuclideanSpace ℂ (Cfg 2 N) := WithLp.toLp 2 (SpinChain.oneMagnon
      ((pvbsOpenOneParticleFactor q N)ᴴ *ᵥ
        (pvbsPhaseGauge q.arg (N - 1) *ᵥ pvbsDirichletSine N m)))
    ψ ≠ 0 ∧ Matrix.toEuclideanLin (parentChainInteraction (pvbsTensor q) 2 N).hamiltonian ψ =
      (pvbsOpenDispersion ‖q‖ N m : ℂ) • ψ := by
  obtain ⟨hveig, hvne, _⟩ := pvbsOpenMode_BHB_props q hN
  let f : Fin N → ℂ := (pvbsOpenOneParticleFactor q N)ᴴ *ᵥ
    (pvbsPhaseGauge q.arg (N - 1) *ᵥ pvbsDirichletSine N m)
  refine ⟨fun h => hvne m (PiLp.ext fun j => by
    change f j = 0
    simpa only [SpinChain.oneMagnon_singleDown, PiLp.zero_apply] using
      congrArg (fun w : EuclideanSpace ℂ (Cfg 2 N) => w (SpinChain.singleDown j)) h), ?_⟩
  have hfeig : ((pvbsOpenOneParticleFactor q N)ᴴ * pvbsOpenOneParticleFactor q N) *ᵥ f =
      fun j => (pvbsOpenDispersion ‖q‖ N m : ℂ) * f j :=
    funext fun j => congrArg (fun w : EuclideanSpace ℂ (Fin N) => w j) (hveig m)
  rw [toEuclideanLin_hamiltonian_parentChainInteraction_pvbs_oneMagnon q hN f, hfeig]
  ext σ; exact SpinChain.oneMagnon_smul _ _ σ

/-- Exact spectral gap of the open-chain PVBS one-particle restriction `B_qᴴ * B_q`: for every
complex `q : ℂ` and `N ≥ 2`, the exact gap above `0` is `1 - (2‖q‖ / (1 + ‖q‖²)) cos(π / N)`. -/
theorem isGapped_pvbsOpenOneParticle_exact (q : ℂ) {N : ℕ} (hN : 2 ≤ N) :
    ManyBody.IsGapped ((pvbsOpenOneParticleFactor q N)ᴴ * pvbsOpenOneParticleFactor q N) 0
      (1 - (2 * ‖q‖ / (1 + ‖q‖ ^ 2)) * Real.cos (Real.pi / N)) ∧
    ∀ γ : ℝ,
      ManyBody.IsGapped ((pvbsOpenOneParticleFactor q N)ᴴ * pvbsOpenOneParticleFactor q N) 0 γ →
        γ ≤ 1 - (2 * ‖q‖ / (1 + ‖q‖ ^ 2)) * Real.cos (Real.pi / N) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hm0 : pvbsOpenDispersion ‖q‖ N ⟨0, by omega⟩ =
      1 - (2 * ‖q‖ / (1 + ‖q‖ ^ 2)) * Real.cos (Real.pi / N) := by simp [pvbsOpenDispersion]
  refine ⟨ManyBody.isGapped_zero_iff.mpr ⟨fun hbot => ?_, fun c hc => ?_⟩, fun γ hgap => ?_⟩
  · obtain ⟨w, hw⟩ :=
      ((hasEigenvalue_pvbsOpenOneParticle_iff q hN 0).mpr (Or.inl rfl)).exists_hasEigenvector
    exact hw.right ((Submodule.mem_bot ℂ).mp (hbot ▸ by simpa [ManyBody.groundSpace] using hw.left))
  · rcases (hasEigenvalue_pvbsOpenOneParticle_iff q hN c).mp hc with rfl | ⟨m, rfl⟩
    · exact Or.inl rfl
    · right; rw [Complex.real_le_real, pvbsOpenDispersion]
      have ha : 0 ≤ 2 * ‖q‖ / (1 + ‖q‖ ^ 2) := by positivity
      have hle1 : Real.pi / (N : ℝ) ≤ Real.pi * (m.val + 1 : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right (by nlinarith only [Real.pi_pos, Nat.cast_nonneg (α := ℝ) m.val])
          hNpos.le
      nlinarith only [Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
        (pi_mul_succ_div_lt_pi hN m).le hle1, hN, ha, hle1]
  · rcases hgap.right _ ((hasEigenvalue_pvbsOpenOneParticle_iff q hN
      (pvbsOpenDispersion ‖q‖ N ⟨0, by omega⟩ : ℂ)).mpr (Or.inr ⟨⟨0, by omega⟩, rfl⟩)) with h0 | hle
    · exact absurd (Complex.ofReal_injective h0)
        (pvbsOpenDispersion_pos ‖q‖ (norm_nonneg q) hN ⟨0, by omega⟩).ne'
    · rw [← hm0]; simpa only [zero_add] using Complex.real_le_real.mp hle

/-- Every finite-volume spectral gap of the full open-chain PVBS parent Hamiltonian is bounded
above by the exact one-particle Dirichlet gap `1 - (2‖q‖ / (1 + ‖q‖²)) cos(π / N)`. -/
theorem hamiltonian_parentChainInteraction_pvbs_gap_le_open_oneParticle (q : ℂ) {N : ℕ}
    (hN : 2 ≤ N) {γ : ℝ}
    (hgap : ManyBody.IsGapped (parentChainInteraction (pvbsTensor q) 2 N).hamiltonian 0 γ) :
    γ ≤ 1 - (2 * ‖q‖ / (1 + ‖q‖ ^ 2)) * Real.cos (Real.pi / N) := by
  obtain ⟨hne, heig⟩ :=
    toEuclideanLin_hamiltonian_parentChainInteraction_pvbs_openMode q hN ⟨0, by omega⟩
  rcases hgap.right _ (Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr heig, hne⟩) with h0 | hle
  · exact absurd (Complex.ofReal_injective h0)
      (pvbsOpenDispersion_pos ‖q‖ (norm_nonneg q) hN ⟨0, by omega⟩).ne'
  · simpa [pvbsOpenDispersion] using Complex.real_le_real.mp hle

/-- For every nonzero `q : ℂ` and `N ≥ 2`, the open-chain one-particle gap exceeds the bulk gap. -/
theorem pvbs_bulk_gap_lt_open_oneParticle_gap (q : ℂ) (hq : q ≠ 0) {N : ℕ} (hN : 2 ≤ N) :
    (‖q‖ - 1) ^ 2 / (1 + ‖q‖ ^ 2) <
      1 - (2 * ‖q‖ / (1 + ‖q‖ ^ 2)) * Real.cos (Real.pi / N) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hapos : 0 < 2 * ‖q‖ / (1 + ‖q‖ ^ 2) :=
    div_pos (mul_pos zero_lt_two (norm_pos_iff.mpr hq)) (by positivity)
  have hcos : Real.cos (Real.pi / (N : ℝ)) < 1 := by
    have hle : Real.pi / (N : ℝ) ≤ Real.pi :=
      div_le_self Real.pi_pos.le (by exact_mod_cast (by omega : 1 ≤ N))
    simpa only [Real.cos_zero] using
      Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hle (div_pos Real.pi_pos hNpos)
  rw [bulkGap_eq_one_sub]; nlinarith only [hapos, hcos]

/-- As `N → ∞`, the exact open-chain one-particle gap converges to `(‖q‖ - 1)² / (1 + ‖q‖²)` for
every complex parameter `q : ℂ`. -/
theorem tendsto_pvbsOpenOneParticleGap (q : ℂ) :
    Filter.Tendsto
      (fun N : ℕ => 1 - (2 * ‖q‖ / (1 + ‖q‖ ^ 2)) * Real.cos (Real.pi / (N : ℝ)))
      Filter.atTop (𝓝 ((‖q‖ - 1) ^ 2 / (1 + ‖q‖ ^ 2))) :=
  tendsto_one_sub_cos_pi_div ‖q‖

end MPSTensor
