/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Sites.OneMagnon
public import TNLean.MPS.Examples.PVBS.PVBS
public import TNLean.MPS.Tensor.GroundSpace.ParentHamiltonian
public import QICLean.ManyBody.Hamiltonian.GroundSpace
import QICLean.ManyBody.Hamiltonian.LocalTermTranslates
import TNLean.MPS.Examples.PVBS.PVBSHamiltonian
import TNLean.MPS.Examples.PVBS.PVBSPeriodicDispersion
import TNLean.Algebra.InstanceShortcuts
import QICLean.ManyBody.Hamiltonian.KernelGap

/-!
# Open-chain one-particle spectrum of the one-species PVBS model

On the one-particle sector of an open chain of `N ≥ 2` sites, the canonical parent Hamiltonian
`parentChainInteraction (pvbsTensor q) 2 N` restricts to `B_qᴴ * B_q`, where
`U_θᴴ (B_q B_qᴴ) U_θ` is the `(N - 1) × (N - 1)` real Dirichlet tridiagonal Toeplitz matrix with
eigenvalues `1 - (2‖q‖ / (1 + ‖q‖²)) cos(π m / N)` (`m = 1, ..., N - 1`), independent of the phase
`θ`. The exact one-particle gap is therefore `1 - (2‖q‖ / (1 + ‖q‖²)) cos(π / N)`. The gap over all
particle numbers is in `TNLean.MPS.Examples.PVBS.PVBSOpenChainGap`.

## References

Bachmann–Nachtergaele, arXiv:1112.4097, Section II, equations (4)–(8).
-/

@[expose] public section

open scoped Matrix BigOperators InnerProductSpace ComplexOrder ComplexConjugate Topology

namespace MPSTensor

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
      toEuclideanLin_parentRingInteraction_term_pvbs_apply q hN,
      show cyclicForwardSite (⟨i.val, by omega⟩ : Fin N) 1 = ⟨i.val + 1, by omega⟩ from
        Fin.ext (by simp only [cyclicForwardSite]; exact Nat.mod_eq_of_lt (by omega))]
  rw [ManyBody.LocalInteraction.hamiltonian, map_sum]; ext σ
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
  rw [pvbsBulkGap_eq_one_sub]; nlinarith only [hapos, hcos]

/-- As `N → ∞`, the exact open-chain one-particle gap converges to `(‖q‖ - 1)² / (1 + ‖q‖²)` for
every complex parameter `q : ℂ`. -/
theorem tendsto_pvbsOpenOneParticleGap (q : ℂ) :
    Filter.Tendsto
      (fun N : ℕ => 1 - (2 * ‖q‖ / (1 + ‖q‖ ^ 2)) * Real.cos (Real.pi / (N : ℝ)))
      Filter.atTop (𝓝 ((‖q‖ - 1) ^ 2 / (1 + ‖q‖ ^ 2))) :=
  tendsto_one_sub_cos_pi_div ‖q‖

end MPSTensor
