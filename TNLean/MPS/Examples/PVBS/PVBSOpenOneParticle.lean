/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Sites.OneMagnon
public import TNLean.MPS.Examples.PVBS.PVBSOpenQuadratic
public import TNLean.MPS.ParentHamiltonian.Gap.Fermion.OneParticle
public import TNLean.Algebra.FiniteSpectrum
public import TNLean.MPS.Tensor.GroundSpace.ParentHamiltonian
public import QICLean.ManyBody.Hamiltonian.GroundSpace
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

open Polynomial

namespace MPSTensor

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
  rw [hamiltonian_parentChainInteraction_pvbs_eq_quadratic q hN, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, WithLp.ofLp_toLp, ManyBody.Fermion.quadratic_oneMagnon]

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
    pvbsDirichletSine N m ≠ 0 := fun h => by
  have h0 := congrFun h ⟨0, by omega⟩
  simp only [pvbsDirichletSine, Nat.cast_zero, zero_add, mul_one, Pi.zero_apply,
    Complex.ofReal_eq_zero] at h0
  exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (pi_mul_succ_div_lt_pi hN m)).ne' h0

/-- Every Dirichlet mode has positive energy at finite volume. -/
theorem pvbsOpenDispersion_pos (μ : ℝ) (hμ : 0 ≤ μ) {N : ℕ} (hN : 2 ≤ N)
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

/-- The Dirichlet waves are independent even when all energies coincide.
Use the same waves at hopping parameter one, where the spectrum is simple. -/
theorem linearIndependent_pvbsDirichletSine {N : ℕ} (hN : 2 ≤ N) :
    LinearIndependent ℂ (pvbsDirichletSine N) := by
  refine Module.End.eigenvectors_linearIndependent'
    (Matrix.toLin' (pvbsDirichletToeplitz 1 (N - 1)))
    (fun i ↦ (pvbsOpenDispersion 1 N i : ℂ)) ?_ _ fun m ↦
    ⟨Module.End.mem_eigenspace_iff.mpr (pvbsDirichletToeplitz_mulVec_sine 1 hN m),
      pvbsDirichletSine_ne_zero hN m⟩
  intro i j hij
  have heq := Complex.ofReal_injective hij
  rw [pvbsOpenDispersion, pvbsOpenDispersion] at heq
  have harg := Real.strictAntiOn_cos.injOn
    ⟨by positivity, (pi_mul_succ_div_lt_pi hN i).le⟩
    ⟨by positivity, (pi_mul_succ_div_lt_pi hN j).le⟩ (by linarith only [heq])
  have hval := mul_left_cancel₀ Real.pi_pos.ne'
    ((div_left_inj₀ (Nat.cast_ne_zero.mpr (by omega) : (N : ℝ) ≠ 0)).mp harg)
  exact Fin.ext (by exact_mod_cast (show (i.val : ℝ) = j.val by linarith only [hval]))

private theorem pvbsOpen_intertwine (q : ℂ) {N : ℕ} (hN : 2 ≤ N) :
    let B := pvbsOpenOneParticleFactor q N
    let U := pvbsPhaseGauge q.arg (N - 1)
    B * Bᴴ * U = U * pvbsDirichletToeplitz ‖q‖ (N - 1) := by
  have hU := Matrix.mem_unitaryGroup_iff.mp (pvbsPhaseGauge_mem_unitaryGroup q.arg (N - 1))
  rw [Matrix.star_eq_conjTranspose] at hU
  have hc := pvbsPhaseGauge_conj_pvbsOpenOneParticleFactor_mul_conjTranspose ‖q‖ q.arg hN
  rw [Complex.norm_mul_exp_arg_mul_I q] at hc
  dsimp
  rw [← hc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul]

/-- The Dirichlet polynomial, with one factor per wave. -/
theorem charpoly_pvbsOpenOneParticleFactor_mul_conjTranspose (q : ℂ) {N : ℕ}
    (hN : 2 ≤ N) :
    (pvbsOpenOneParticleFactor q N * (pvbsOpenOneParticleFactor q N)ᴴ).charpoly =
      ∏ m, (X - C (pvbsOpenDispersion ‖q‖ N m : ℂ)) := by
  let U : Matrix.unitaryGroup (Fin (N - 1)) ℂ :=
    ⟨_, pvbsPhaseGauge_mem_unitaryGroup q.arg (N - 1)⟩
  rw [Matrix.charpoly_eq_of_mul_eq_mul
    ((Matrix.isUnit_iff_isUnit_det _).mp (Unitary.isUnit_coe (U := U))).ne_zero
    (pvbsOpen_intertwine q hN)]
  exact Matrix.charpoly_eq_of_mulVec_eq_smul (linearIndependent_pvbsDirichletSine hN)
    (pvbsDirichletToeplitz_mulVec_sine ‖q‖ hN)

/-- The open chain adds one zero mode to the Dirichlet spectrum.
This factorization keeps the multiplicities at zero hopping. -/
theorem charpoly_pvbsOpenOneParticle (q : ℂ) {N : ℕ} (hN : 2 ≤ N) :
    ((pvbsOpenOneParticleFactor q N)ᴴ * pvbsOpenOneParticleFactor q N).charpoly =
      ∏ i : Option (Fin (N - 1)), (X - C (i.elim 0 fun m ↦
        (pvbsOpenDispersion ‖q‖ N m : ℂ))) := by
  rw [Matrix.charpoly_mul_comm_of_le _ _ (by simp),
    charpoly_pvbsOpenOneParticleFactor_mul_conjTranspose q hN, Fintype.prod_option]
  simp [show N - (N - 1) = 1 by omega]

/-- Complete exact spectrum of the `(N - 1) × (N - 1)` matrix `B_q * B_qᴴ`: its eigenvalues are
precisely `1 - (2‖q‖ / (1 + ‖q‖²)) cos(π (m + 1) / N)` for `m : Fin (N - 1)`, independent of the
complex phase of `q`. -/
theorem hasEigenvalue_pvbsOpenOneParticleFactor_mul_conjTranspose_iff (q : ℂ) {N : ℕ}
    (hN : 2 ≤ N) (c : ℂ) :
    Module.End.HasEigenvalue
        (Matrix.toEuclideanLin
          (pvbsOpenOneParticleFactor q N * (pvbsOpenOneParticleFactor q N)ᴴ)) c ↔
      ∃ m : Fin (N - 1), c = (pvbsOpenDispersion ‖q‖ N m : ℂ) := by
  exact Matrix.hasEigenvalue_iff_of_charpoly
    (charpoly_pvbsOpenOneParticleFactor_mul_conjTranspose q hN)

/-- Complete exact spectrum of the open-chain PVBS one-particle restriction `B_qᴴ * B_q`:
its eigenvalues are `0` (geometric boundary state) together with
`1 - (2‖q‖ / (1 + ‖q‖²)) cos(π (m + 1) / N)` for `m : Fin (N - 1)`, independent of the phase
of `q`. -/
theorem hasEigenvalue_pvbsOpenOneParticle_iff (q : ℂ) {N : ℕ} (hN : 2 ≤ N) (c : ℂ) :
    Module.End.HasEigenvalue
        (Matrix.toEuclideanLin
          ((pvbsOpenOneParticleFactor q N)ᴴ * pvbsOpenOneParticleFactor q N)) c ↔
      c = 0 ∨ ∃ m : Fin (N - 1), c = (pvbsOpenDispersion ‖q‖ N m : ℂ) := by
  rw [Matrix.hasEigenvalue_iff_of_charpoly (charpoly_pvbsOpenOneParticle q hN)]
  simp [Option.exists]

/-- Explicit nonzero one-particle eigenvectors of the full canonical open-chain PVBS parent
Hamiltonian `parentChainInteraction (pvbsTensor q) 2 N` with exact Dirichlet eigenvalues. -/
theorem toEuclideanLin_hamiltonian_parentChainInteraction_pvbs_openMode (q : ℂ) {N : ℕ}
    (hN : 2 ≤ N) (m : Fin (N - 1)) :
    let ψ : EuclideanSpace ℂ (Cfg 2 N) := WithLp.toLp 2 (SpinChain.oneMagnon
      ((pvbsOpenOneParticleFactor q N)ᴴ *ᵥ
        (pvbsPhaseGauge q.arg (N - 1) *ᵥ pvbsDirichletSine N m)))
    ψ ≠ 0 ∧ Matrix.toEuclideanLin (parentChainInteraction (pvbsTensor q) 2 N).hamiltonian ψ =
      (pvbsOpenDispersion ‖q‖ N m : ℂ) • ψ := by
  let U : Matrix.unitaryGroup (Fin (N - 1)) ℂ :=
    ⟨_, pvbsPhaseGauge_mem_unitaryGroup q.arg (N - 1)⟩
  let B := pvbsOpenOneParticleFactor q N
  let u := U.val *ᵥ pvbsDirichletSine N m
  let f := Bᴴ *ᵥ u
  have hu : B *ᵥ f = (pvbsOpenDispersion ‖q‖ N m : ℂ) • u := by
    unfold f u
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, pvbsOpen_intertwine q hN,
      ← Matrix.mulVec_mulVec, pvbsDirichletToeplitz_mulVec_sine ‖q‖ hN m,
      Matrix.mulVec_smul]
  have hf : f ≠ 0 := by
    intro h
    rw [h, Matrix.mulVec_zero] at hu
    have hz := (smul_eq_zero.mp hu.symm).resolve_left (Complex.ofReal_ne_zero.mpr
      (pvbsOpenDispersion_pos ‖q‖ (norm_nonneg q) hN m).ne')
    exact pvbsDirichletSine_ne_zero hN m
      (Matrix.mulVec_injective_of_isUnit (Unitary.isUnit_coe (U := U))
      (hz.trans (Matrix.mulVec_zero _).symm))
  refine ⟨fun h ↦ hf (funext fun j ↦ by
    change f j = 0
    simpa only [SpinChain.oneMagnon_singleDown, PiLp.zero_apply] using
      congrArg (fun w : EuclideanSpace ℂ (Cfg 2 N) ↦ w (SpinChain.singleDown j)) h), ?_⟩
  have hfeig : (Bᴴ * B) *ᵥ f = (pvbsOpenDispersion ‖q‖ N m : ℂ) • f := by
    rw [← Matrix.mulVec_mulVec, hu, Matrix.mulVec_smul]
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
