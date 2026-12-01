/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.UnitInterval
import QICLean.Analysis.Topology.ContinuousEigenline
import QICLean.ManyBody.Hamiltonian.GroundSpace

/-!
# Ground-line limits and symmetry eigenvalues of continuous Hermitian paths

In finite dimension, the Rayleigh-quotient variational principle implies that the
least-energy eigenspace of a Hermitian matrix is closed under taking limits of
both the matrix and a ground vector: if `H_n → H_0` are Hermitian, `E_n` and `E_0`
are their least spectral values, and `u_n → u_0` with `(H_n - E_n I) u_n = 0`,
then `(H_0 - E_0 I) u_0 = 0`.

Two consequences eliminate the need to assume a continuous ambient choice of
ground vectors (such as a continuous ambient MPS tensor family) along a
continuous Hermitian path with unique ground lines:

1. **Line convergence (`span_eq_of_tendsto_groundSpace`):** any nonzero limit of
   ground vectors along `H_n → H_0` spans the unique ground line of `H_0`.
2. **Constancy of symmetry eigenvalues
   (`eigenvalue_constant_of_continuous_unique_groundLine` and
   `exists_constant_character_of_continuous_unique_groundLine`):** if a fixed
   operator `W` (or unitary group representation `V`) commutes with every `H(t)`
   along a continuous Hermitian path on `[0, 1]` whose least-energy eigenspace
   is one-dimensional at each `t`, then compactness of the unit sphere makes the
   symmetry eigenvalue continuous in `t`; since `spectrum ℂ W` is finite, the
   eigenvalue is constant on `[0, 1]`.

## References

* Schuch–Pérez-García–Cirac, arXiv:1010.3732, Section II.F.2, lines 938–991, and
  Appendix B, lines 2614–2632 (continuity of the unique ground line from
  continuity of `H_γ`).
* Fechisin–Bultinck–Cirac, arXiv:2502.20257, Section `sec:CZ`, line 3970.
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

noncomputable section

open Filter
open scoped BigOperators Matrix ComplexConjugate Topology InnerProductSpace

namespace TNLean.MPS.HermitianGroundLineLimit

/-! ### Variational characterization of the least-energy eigenspace -/

private theorem toEuclideanLin_eigenvectorBasis {α : Type*} [Fintype α] [DecidableEq α]
    {H : Matrix α α ℂ} (hH : H.IsHermitian) (k : α) :
    Matrix.toEuclideanLin H (hH.eigenvectorBasis k) =
      (hH.eigenvalues k : ℂ) • hH.eigenvectorBasis k := by
  ext i
  have h := congrFun (hH.mulVec_eigenvectorBasis k) i
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Complex.real_smul] using h

private theorem eigenvalues_mem_spectrum_complex {α : Type*} [Fintype α] [DecidableEq α]
    {H : Matrix α α ℂ} (hH : H.IsHermitian) (k : α) :
    (hH.eigenvalues k : ℂ) ∈ spectrum ℂ H := by
  rw [← Matrix.hasEigenvalue_toEuclideanLin_iff_mem_spectrum]
  exact Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr (toEuclideanLin_eigenvectorBasis hH k),
      hH.eigenvectorBasis.orthonormal.ne_zero k⟩

private theorem re_inner_toEuclideanLin_eq_sum_eigenvalues {α : Type*} [Fintype α] [DecidableEq α]
    {H : Matrix α α ℂ} (hH : H.IsHermitian) (u : EuclideanSpace ℂ α) :
    (⟪u, Matrix.toEuclideanLin H u⟫_ℂ).re =
      ∑ k : α, hH.eigenvalues k * ‖⟪hH.eigenvectorBasis k, u⟫_ℂ‖ ^ 2 := by
  let b := hH.eigenvectorBasis
  have hu : u = ∑ k, ⟪b k, u⟫_ℂ • b k := (b.sum_repr' u).symm
  have hHu : Matrix.toEuclideanLin H u =
      ∑ k, ((hH.eigenvalues k : ℂ) * ⟪b k, u⟫_ℂ) • b k := by
    conv_lhs => rw [hu]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, toEuclideanLin_eigenvectorBasis hH k, smul_smul, mul_comm]
  have hinner : ⟪u, Matrix.toEuclideanLin H u⟫_ℂ =
      ∑ k, (hH.eigenvalues k : ℂ) * (‖⟪b k, u⟫_ℂ‖ ^ 2 : ℂ) := by
    rw [hHu, inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_smul_right, ← inner_conj_symm u (b k), mul_assoc, Complex.mul_conj']
  rw [hinner, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Variational lower bound for a Hermitian matrix: every vector has Rayleigh expectation
at least the least spectral value `E`. -/
theorem mul_norm_sq_le_re_inner_of_isHermitian {α : Type*} [Fintype α] [DecidableEq α]
    {H : Matrix α α ℂ} (hH : H.IsHermitian) {E : ℝ}
    (hEmin : ∀ z ∈ spectrum ℂ H, E ≤ z.re) (u : EuclideanSpace ℂ α) :
    E * ‖u‖ ^ 2 ≤ (⟪u, Matrix.toEuclideanLin H u⟫_ℂ).re := by
  let b := hH.eigenvectorBasis
  rw [re_inner_toEuclideanLin_eq_sum_eigenvalues hH u, ← b.sum_sq_norm_inner_right u,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hk : E ≤ hH.eigenvalues k := by
    simpa only [Complex.ofReal_re] using hEmin _ (eigenvalues_mem_spectrum_complex hH k)
  exact mul_le_mul_of_nonneg_right hk (sq_nonneg _)

/-- Saturation of the variational lower bound characterizes the least-energy eigenspace
of a Hermitian matrix. -/
theorem mem_ker_of_re_inner_le_groundEnergy {α : Type*} [Fintype α] [DecidableEq α]
    {H : Matrix α α ℂ} (hH : H.IsHermitian) {E : ℝ}
    (hEmin : ∀ z ∈ spectrum ℂ H, E ≤ z.re) {u : EuclideanSpace ℂ α}
    (hle : (⟪u, Matrix.toEuclideanLin H u⟫_ℂ).re ≤ E * ‖u‖ ^ 2) :
    u ∈ LinearMap.ker (Matrix.toEuclideanLin (H - (E : ℂ) • 1)) := by
  let b := hH.eigenvectorBasis
  have hge : E * ‖u‖ ^ 2 ≤ (⟪u, Matrix.toEuclideanLin H u⟫_ℂ).re :=
    mul_norm_sq_le_re_inner_of_isHermitian hH hEmin u
  have hdiff : ∑ k : α, (hH.eigenvalues k - E) * ‖⟪b k, u⟫_ℂ‖ ^ 2 = 0 := by
    have hsum :
        ∑ k : α, (hH.eigenvalues k - E) * ‖⟪b k, u⟫_ℂ‖ ^ 2 =
          (⟪u, Matrix.toEuclideanLin H u⟫_ℂ).re - E * ‖u‖ ^ 2 := by
      rw [re_inner_toEuclideanLin_eq_sum_eigenvalues hH u, ← b.sum_sq_norm_inner_right u,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    linarith
  have hnonneg : ∀ k : α, 0 ≤ (hH.eigenvalues k - E) * ‖⟪b k, u⟫_ℂ‖ ^ 2 := fun k ↦ by
    have hk : E ≤ hH.eigenvalues k := by
      simpa only [Complex.ofReal_re] using hEmin _ (eigenvalues_mem_spectrum_complex hH k)
    exact mul_nonneg (sub_nonneg.mpr hk) (sq_nonneg _)
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ hnonneg k)).mp hdiff
  rw [LinearMap.mem_ker, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    Matrix.toLpLin_one, LinearMap.id_apply, sub_eq_zero]
  have hu : u = ∑ k, ⟪b k, u⟫_ℂ • b k := (b.sum_repr' u).symm
  conv_lhs => rw [hu]
  conv_rhs => rw [hu]
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, toEuclideanLin_eigenvectorBasis hH k, smul_smul, smul_smul]
  rcases mul_eq_zero.mp (hterm k (Finset.mem_univ k)) with hEk | hck
  · have hEq : hH.eigenvalues k = E := sub_eq_zero.mp hEk
    rw [hEq, mul_comm]
  · have hinner0 : ⟪b k, u⟫_ℂ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hck)
    simp [hinner0]

/-! ### Closedness of the ground space under matrix and vector limits -/

private theorem re_inner_toEuclideanLin_eq_sum_entries {α : Type*} [Fintype α] [DecidableEq α]
    (H : Matrix α α ℂ) (u : EuclideanSpace ℂ α) :
    (⟪u, Matrix.toEuclideanLin H u⟫_ℂ).re =
      (∑ i : α, star (u.ofLp i) * ∑ j : α, H i j * u.ofLp j).re := by
  congr 1
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

private theorem tendsto_re_inner_toEuclideanLin {α : Type*} [Fintype α] [DecidableEq α]
    {H : ℕ → Matrix α α ℂ} {H₀ : Matrix α α ℂ} (hTendH : Tendsto H atTop (𝓝 H₀))
    {u : ℕ → EuclideanSpace ℂ α} {u₀ : EuclideanSpace ℂ α} (hTendu : Tendsto u atTop (𝓝 u₀)) :
    Tendsto (fun n ↦ (⟪u n, Matrix.toEuclideanLin (H n) (u n)⟫_ℂ).re)
      atTop (𝓝 (⟪u₀, Matrix.toEuclideanLin H₀ u₀⟫_ℂ).re) := by
  simp_rw [re_inner_toEuclideanLin_eq_sum_entries]
  have hEntry : ∀ i j : α, Tendsto (fun n ↦ H n i j) atTop (𝓝 (H₀ i j)) := fun i j ↦
    (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hTendH) i)) j
  have hVec : ∀ j : α, Tendsto (fun n ↦ (u n).ofLp j) atTop (𝓝 (u₀.ofLp j)) := fun j ↦
    (tendsto_pi_nhds.mp ((EuclideanSpace.equiv α ℂ).continuous.continuousAt.tendsto.comp hTendu)) j
  refine Complex.continuous_re.continuousAt.tendsto.comp ?_
  refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
  refine (Complex.continuous_conj.continuousAt.tendsto.comp (hVec i)).mul ?_
  exact tendsto_finsetSum Finset.univ fun j _ ↦ (hEntry i j).mul (hVec j)

private theorem exists_unit_groundVector_of_isHermitian {α : Type*} [Fintype α] [DecidableEq α]
    {H : Matrix α α ℂ} (hH : H.IsHermitian) {E : ℝ} (hEmem : (E : ℂ) ∈ spectrum ℂ H) :
    ∃ w : EuclideanSpace ℂ α, ‖w‖ = 1 ∧ Matrix.toEuclideanLin H w = (E : ℂ) • w := by
  have hEig : Module.End.HasEigenvalue (Matrix.toEuclideanLin H) (E : ℂ) :=
    Matrix.hasEigenvalue_toEuclideanLin_iff_mem_spectrum.mpr hEmem
  obtain ⟨k, hk⟩ := hH.hasEigenvalue_toEuclideanLin_iff.mp hEig
  refine ⟨hH.eigenvectorBasis k, hH.eigenvectorBasis.orthonormal.1 k, ?_⟩
  rw [toEuclideanLin_eigenvectorBasis hH k, ← hk]

/-- **Closedness of finite-dimensional Hermitian ground spaces:** if Hermitian matrices
`H n → H₀` have least spectral values `E n` and `E₀`, and ground vectors
`u n ∈ ker (H n - E n • 1)` converge to `u₀`, then `u₀ ∈ ker (H₀ - E₀ • 1)`.
Source context: arXiv:1010.3732, Section II.F.2, lines 961–991. -/
theorem mem_groundSpace_of_tendsto_isHermitian {α : Type*} [Fintype α] [DecidableEq α]
    {H : ℕ → Matrix α α ℂ} {H₀ : Matrix α α ℂ} (hTendH : Tendsto H atTop (𝓝 H₀))
    (hHn : ∀ n, (H n).IsHermitian) (hH₀ : H₀.IsHermitian)
    {E : ℕ → ℝ} {E₀ : ℝ}
    (hEmin : ∀ n, ∀ z ∈ spectrum ℂ (H n), E n ≤ z.re)
    (hE₀mem : (E₀ : ℂ) ∈ spectrum ℂ H₀)
    (hE₀min : ∀ z ∈ spectrum ℂ H₀, E₀ ≤ z.re)
    {u : ℕ → EuclideanSpace ℂ α} {u₀ : EuclideanSpace ℂ α} (hTendu : Tendsto u atTop (𝓝 u₀))
    (hu : ∀ n, u n ∈ LinearMap.ker (Matrix.toEuclideanLin (H n - (E n : ℂ) • 1))) :
    u₀ ∈ LinearMap.ker (Matrix.toEuclideanLin (H₀ - (E₀ : ℂ) • 1)) := by
  obtain ⟨w₀, hw₀norm, hw₀eig⟩ := exists_unit_groundVector_of_isHermitian hH₀ hE₀mem
  have hle : ∀ n, (⟪u n, Matrix.toEuclideanLin (H n) (u n)⟫_ℂ).re ≤
      (⟪w₀, Matrix.toEuclideanLin (H n) w₀⟫_ℂ).re * ‖u n‖ ^ 2 := by
    intro n
    have hun : Matrix.toEuclideanLin (H n) (u n) = (E n : ℂ) • u n := by
      have hker := LinearMap.mem_ker.mp (hu n)
      rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Matrix.toLpLin_one,
        LinearMap.id_apply, sub_eq_zero] at hker
      exact hker
    have hlhs : (⟪u n, Matrix.toEuclideanLin (H n) (u n)⟫_ℂ).re = E n * ‖u n‖ ^ 2 := by
      rw [hun, inner_smul_right, inner_self_eq_norm_sq_to_K]
      simp [← Complex.ofReal_pow, ← Complex.ofReal_mul]
    have hvar : E n ≤ (⟪w₀, Matrix.toEuclideanLin (H n) w₀⟫_ℂ).re := by
      simpa only [hw₀norm, one_pow, mul_one] using
        mul_norm_sq_le_re_inner_of_isHermitian (hHn n) (hEmin n) w₀
    rw [hlhs]
    exact mul_le_mul_of_nonneg_right hvar (sq_nonneg _)
  have hTendL : Tendsto (fun n ↦ (⟪u n, Matrix.toEuclideanLin (H n) (u n)⟫_ℂ).re)
      atTop (𝓝 (⟪u₀, Matrix.toEuclideanLin H₀ u₀⟫_ℂ).re) :=
    tendsto_re_inner_toEuclideanLin hTendH hTendu
  have hTendW : Tendsto (fun n ↦ (⟪w₀, Matrix.toEuclideanLin (H n) w₀⟫_ℂ).re)
      atTop (𝓝 (⟪w₀, Matrix.toEuclideanLin H₀ w₀⟫_ℂ).re) :=
    tendsto_re_inner_toEuclideanLin hTendH tendsto_const_nhds
  have hTendR : Tendsto (fun n ↦ (⟪w₀, Matrix.toEuclideanLin (H n) w₀⟫_ℂ).re * ‖u n‖ ^ 2)
      atTop (𝓝 ((⟪w₀, Matrix.toEuclideanLin H₀ w₀⟫_ℂ).re * ‖u₀‖ ^ 2)) :=
    hTendW.mul ((hTendu.norm).pow 2)
  have hLim := le_of_tendsto_of_tendsto hTendL hTendR (Eventually.of_forall hle)
  have hWval : (⟪w₀, Matrix.toEuclideanLin H₀ w₀⟫_ℂ).re = E₀ := by
    rw [hw₀eig, inner_smul_right, inner_self_eq_norm_sq_to_K, hw₀norm]
    simp
  rw [hWval] at hLim
  exact mem_ker_of_re_inner_le_groundEnergy hH₀ hE₀min hLim

/-- Any nonzero limit of ground vectors along `H n → H₀` spans the unique ground line of `H₀`.
Source context: arXiv:1010.3732, Section II.F.2, lines 961–991. -/
theorem span_eq_of_tendsto_groundSpace {α : Type*} [Fintype α] [DecidableEq α]
    {H : ℕ → Matrix α α ℂ} {H₀ : Matrix α α ℂ} (hTendH : Tendsto H atTop (𝓝 H₀))
    (hHn : ∀ n, (H n).IsHermitian) (hH₀ : H₀.IsHermitian)
    {E : ℕ → ℝ} {E₀ : ℝ}
    (hEmin : ∀ n, ∀ z ∈ spectrum ℂ (H n), E n ≤ z.re)
    (hE₀mem : (E₀ : ℂ) ∈ spectrum ℂ H₀)
    (hE₀min : ∀ z ∈ spectrum ℂ H₀, E₀ ≤ z.re)
    {u : ℕ → EuclideanSpace ℂ α} {u₀ w₀ : EuclideanSpace ℂ α}
    (hTendu : Tendsto u atTop (𝓝 u₀)) (hu₀ : u₀ ≠ 0)
    (hu : ∀ n, u n ∈ LinearMap.ker (Matrix.toEuclideanLin (H n - (E n : ℂ) • 1)))
    (hline : LinearMap.ker (Matrix.toEuclideanLin (H₀ - (E₀ : ℂ) • 1)) =
      Submodule.span ℂ {w₀}) :
    Submodule.span ℂ {w₀} = Submodule.span ℂ {u₀} := by
  have hmem : u₀ ∈ Submodule.span ℂ {w₀} := by
    rw [← hline]
    exact mem_groundSpace_of_tendsto_isHermitian hTendH hHn hH₀ hEmin hE₀mem hE₀min hTendu hu
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hcne : c ≠ 0 := by
    intro hzero
    apply hu₀
    rw [← hc, hzero, zero_smul]
  rw [← hc]
  ext x
  simp only [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a * c⁻¹, by rw [smul_smul, mul_assoc, inv_mul_cancel₀ hcne, mul_one]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a * c, by rw [smul_smul]⟩

/-! ### Constancy of symmetry eigenvalues on pointwise unique ground lines -/

/-- Along a continuous path of Hermitian matrices on `[0, 1]` whose least-energy eigenspace is
one-dimensional at every parameter (with no continuity assumed on the spanning vectors `v t`),
the eigenvalue of any commuting matrix `W` on the ground line is constant on `[0, 1]`.
Source context: arXiv:1010.3732, Section II.F.2, lines 938–991, and Appendix B,
lines 2614–2632. -/
theorem eigenvalue_constant_of_continuous_unique_groundLine {α : Type*} [Fintype α] [DecidableEq α]
    (H : unitInterval → Matrix α α ℂ) (hHcont : Continuous H)
    (hHerm : ∀ t, (H t).IsHermitian)
    (E : unitInterval → ℝ)
    (hEmem : ∀ t, (E t : ℂ) ∈ spectrum ℂ (H t))
    (hEmin : ∀ t, ∀ z ∈ spectrum ℂ (H t), E t ≤ z.re)
    (v : unitInterval → EuclideanSpace ℂ α)
    (hline : ∀ t, LinearMap.ker (Matrix.toEuclideanLin (H t - (E t : ℂ) • 1)) =
      Submodule.span ℂ {v t})
    (W : Matrix α α ℂ) (hComm : ∀ t, Commute (H t) W) :
    ∃ lam : ℂ, lam ∈ spectrum ℂ W ∧ ∀ t, Matrix.toEuclideanLin W (v t) = lam • v t := by
  have hvne : ∀ t, v t ≠ 0 := by
    intro t hv0
    obtain ⟨x, hxnorm, hxeig⟩ := exists_unit_groundVector_of_isHermitian (hHerm t) (hEmem t)
    have hxker : x ∈ LinearMap.ker (Matrix.toEuclideanLin (H t - (E t : ℂ) • 1)) := by
      rw [LinearMap.mem_ker, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        Matrix.toLpLin_one, LinearMap.id_apply, sub_eq_zero]
      exact hxeig
    rw [hline t, hv0] at hxker
    have hx0 : x = 0 := by simpa using hxker
    simp [hx0] at hxnorm
  have hInv : ∀ t, Matrix.toEuclideanLin W (v t) ∈ Submodule.span ℂ {v t} := by
    intro t
    have hvker : Matrix.toEuclideanLin (H t - (E t : ℂ) • 1) (v t) = 0 := by
      apply LinearMap.mem_ker.mp
      rw [hline t]
      exact Submodule.mem_span_singleton_self (v t)
    have hCommE : Commute (H t - (E t : ℂ) • 1) W :=
      (hComm t).sub_left (by
        change ((E t : ℂ) • 1) * W = W * ((E t : ℂ) • 1)
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one])
    rw [← hline t, LinearMap.mem_ker]
    have h := congrArg (fun M ↦ Matrix.toEuclideanLin M (v t)) hCommE.eq
    simpa only [Matrix.toLpLin_mul_same, LinearMap.comp_apply, hvker, map_zero] using h
  let f : unitInterval → ℂ := fun t ↦
    ⟪v t, Matrix.toEuclideanLin W (v t)⟫_ℂ / ⟪v t, v t⟫_ℂ
  have hf_eig : ∀ t, Matrix.toEuclideanLin W (v t) = f t • v t := fun t ↦
    Matrix.eigenvector_of_mem_span_singleton W (v t) (hvne t) (hInv t)
  have hf_mem : ∀ t, f t ∈ spectrum ℂ W := by
    intro t
    rw [← Matrix.hasEigenvalue_toEuclideanLin_iff_mem_spectrum]
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr (hf_eig t), hvne t⟩
  have hf_cont : Continuous f := by
    rw [continuous_iff_seqContinuous]
    intro seq t₀ hseq
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    choose φ hφ_ge hφ_far using fun n ↦ hfreq n
    -- Build a strictly increasing subsequence on which `f (seq _)` stays `ε`-far from `f t₀`.
    let idx : ℕ → ℕ := Nat.rec (φ 0) (fun _ k ↦ φ (k + 1))
    have hidx_mono : StrictMono idx :=
      strictMono_nat_of_lt_succ fun n ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hφ_ge (idx n + 1))
    have hidx_far : ∀ n, ε ≤ dist (f (seq (idx n))) (f t₀) := fun n ↦ by
      cases n with
      | zero => exact hφ_far 0
      | succ n => exact hφ_far (idx n + 1)
    let u : ℕ → EuclideanSpace ℂ α := fun n ↦
      (‖v (seq (idx n))‖ : ℂ)⁻¹ • v (seq (idx n))
    have hu_sphere : ∀ n, u n ∈ Metric.sphere (0 : EuclideanSpace ℂ α) 1 := by
      intro n
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hvne _))]
    obtain ⟨u₀, hu₀_sphere, ψ, hψ_mono, hu_tend⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℂ α) 1).tendsto_subseq hu_sphere
    have hsub_seq : Tendsto (fun n ↦ seq (idx (ψ n))) atTop (𝓝 t₀) :=
      hseq.comp (hidx_mono.comp hψ_mono).tendsto_atTop
    have hu_ker : ∀ n, u (ψ n) ∈ LinearMap.ker
        (Matrix.toEuclideanLin (H (seq (idx (ψ n))) - (E (seq (idx (ψ n))) : ℂ) • 1)) := by
      intro n
      rw [hline]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    have hu₀_mem : u₀ ∈ Submodule.span ℂ {v t₀} := by
      rw [← hline t₀]
      exact mem_groundSpace_of_tendsto_isHermitian (hHcont.continuousAt.tendsto.comp hsub_seq)
        (fun n ↦ hHerm _) (hHerm t₀) (fun n ↦ hEmin _) (hEmem t₀) (hEmin t₀) hu_tend hu_ker
    have hu₀_norm : ‖u₀‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using hu₀_sphere
    have hWu₀ : Matrix.toEuclideanLin W u₀ = f t₀ • u₀ := by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu₀_mem
      rw [map_smul, hf_eig t₀, smul_comm]
    have hinner_u₀ : ⟪u₀, Matrix.toEuclideanLin W u₀⟫_ℂ = f t₀ := by
      rw [hWu₀, inner_smul_right, inner_self_eq_norm_sq_to_K, hu₀_norm]
      simp
    have hf_eq : ∀ n, f (seq (idx (ψ n))) = ⟪u (ψ n), Matrix.toEuclideanLin W (u (ψ n))⟫_ℂ := by
      intro n
      have hWun : Matrix.toEuclideanLin W (u (ψ n)) = f (seq (idx (ψ n))) • u (ψ n) := by
        dsimp only [u]
        rw [map_smul, hf_eig, smul_comm]
      have hun_norm : ‖u (ψ n)‖ = 1 := by
        simpa only [Metric.mem_sphere, dist_zero_right] using hu_sphere (ψ n)
      rw [hWun, inner_smul_right, inner_self_eq_norm_sq_to_K, hun_norm]
      simp
    have hWcont : Continuous fun x : EuclideanSpace ℂ α ↦ ⟪x, Matrix.toEuclideanLin W x⟫_ℂ :=
      continuous_id.inner (Matrix.toEuclideanLin W).continuous_of_finiteDimensional
    have hftend : Tendsto (fun n ↦ f (seq (idx (ψ n)))) atTop (𝓝 (f t₀)) := by
      simp_rw [hf_eq]
      rw [← hinner_u₀]
      exact hWcont.continuousAt.tendsto.comp hu_tend
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hftend) ε hε
    exact not_lt.mpr (hidx_far (ψ N)) (hN N le_rfl)
  let g : unitInterval → spectrum ℂ W := fun t ↦ ⟨f t, hf_mem t⟩
  have hg_cont : Continuous g := hf_cont.subtype_mk hf_mem
  refine ⟨f 0, hf_mem 0, fun t ↦ ?_⟩
  have hconst : f t = f 0 :=
    congrArg Subtype.val (TotallyDisconnectedSpace.eq_of_continuous g hg_cont t 0)
  rw [← hconst]
  exact hf_eig t

/-- Along a continuous path of Hermitian matrices on `[0, 1]` commuting with a unitary
representation `V` and having a one-dimensional least-energy eigenspace at every parameter
(with no continuity assumed on the spanning vectors `v t`), the ground lines carry a single
constant unit-modulus character of `G`.
Source context: arXiv:1010.3732, Section II.F.2, lines 938–991, and Appendix B,
lines 2614–2632. -/
theorem exists_constant_character_of_continuous_unique_groundLine
    {G α : Type*} [Group G] [Fintype α] [DecidableEq α]
    (H : unitInterval → Matrix α α ℂ) (hHcont : Continuous H)
    (hHerm : ∀ t, (H t).IsHermitian)
    (E : unitInterval → ℝ)
    (hEmem : ∀ t, (E t : ℂ) ∈ spectrum ℂ (H t))
    (hEmin : ∀ t, ∀ z ∈ spectrum ℂ (H t), E t ≤ z.re)
    (v : unitInterval → EuclideanSpace ℂ α)
    (hline : ∀ t, LinearMap.ker (Matrix.toEuclideanLin (H t - (E t : ℂ) • 1)) =
      Submodule.span ℂ {v t})
    (V : G →* Matrix α α ℂ) (hV : ∀ g, V g ∈ Matrix.unitaryGroup α ℂ)
    (hComm : ∀ t g, Commute (H t) (V g)) :
    ∃ χ : G →* ℂ, (∀ g, ‖χ g‖ = 1) ∧
      ∀ t g, Matrix.toEuclideanLin (V g) (v t) = χ g • v t := by
  classical
  have hConst : ∀ g, ∃ lam : ℂ, lam ∈ spectrum ℂ (V g) ∧
      ∀ t, Matrix.toEuclideanLin (V g) (v t) = lam • v t := fun g ↦
    eigenvalue_constant_of_continuous_unique_groundLine H hHcont hHerm E hEmem hEmin v hline
      (V g) (fun t ↦ hComm t g)
  choose lam hlamSpec hlam using hConst
  have hv0ne : v 0 ≠ 0 := by
    intro hv0
    obtain ⟨x, hxnorm, hxeig⟩ := exists_unit_groundVector_of_isHermitian (hHerm 0) (hEmem 0)
    have hxker : x ∈ LinearMap.ker (Matrix.toEuclideanLin (H 0 - (E 0 : ℂ) • 1)) := by
      rw [LinearMap.mem_ker, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        Matrix.toLpLin_one, LinearMap.id_apply, sub_eq_zero]
      exact hxeig
    rw [hline 0, hv0] at hxker
    have hx0 : x = 0 := by simpa using hxker
    simp [hx0] at hxnorm
  let χ : G →* ℂ :=
    { toFun := lam
      map_one' := by
        apply smul_left_injective ℂ hv0ne
        simpa only [map_one, Matrix.toLpLin_one, LinearMap.id_apply, one_smul] using (hlam 1 0).symm
      map_mul' := fun g h ↦ by
        apply smul_left_injective ℂ hv0ne
        calc lam (g * h) • v 0
            = Matrix.toEuclideanLin (V (g * h)) (v 0) := (hlam (g * h) 0).symm
          _ = Matrix.toEuclideanLin (V g) (Matrix.toEuclideanLin (V h) (v 0)) := by
              rw [map_mul, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
          _ = Matrix.toEuclideanLin (V g) (lam h • v 0) := by rw [hlam h 0]
          _ = lam h • Matrix.toEuclideanLin (V g) (v 0) := map_smul _ _ _
          _ = lam h • (lam g • v 0) := by rw [hlam g 0]
          _ = (lam g * lam h) • v 0 := by rw [smul_smul, mul_comm] }
  refine ⟨χ, fun g ↦ ?_, fun t g ↦ hlam g t⟩
  have hunit : (V g)ᴴ * V g = 1 := Matrix.mem_unitaryGroup_iff'.mp (hV g)
  have hnorm_eq : ‖Matrix.toEuclideanLin (V g) (v 0)‖ ^ 2 = ‖v 0‖ ^ 2 := by
    have hinner : ⟪Matrix.toEuclideanLin (V g) (v 0), Matrix.toEuclideanLin (V g) (v 0)⟫_ℂ =
        ⟪v 0, v 0⟫_ℂ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct_comm _ (star _), dotProduct_comm _ (star _)]
      change star (V g *ᵥ (v 0).ofLp) ⬝ᵥ (V g *ᵥ (v 0).ofLp) = star (v 0).ofLp ⬝ᵥ (v 0).ofLp
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hunit,
        Matrix.vecMul_one]
    have hre := congrArg Complex.re hinner
    simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using hre
  rw [hlam g 0, norm_smul, mul_pow] at hnorm_eq
  have hvpos : 0 < ‖v 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv0ne)
  have hsq : ‖lam g‖ ^ 2 = 1 := by
    nlinarith only [hnorm_eq, hvpos]
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith only [norm_nonneg (lam g)])

end TNLean.MPS.HermitianGroundLineLimit
