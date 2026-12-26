/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.Calculus.LinearEvolution
public import QICLean.Spectral.Adiabatic.NearGround
public import TNLean.PEPS.ParentHamiltonian.MarkovMixing

/-!
# Monte Carlo algorithms as adiabatic algorithms

Ge, Molnár and Cirac, [arXiv:1508.00570v2](https://arxiv.org/pdf/1508.00570), main text: "any
classical Monte Carlo algorithm can be realised as an adiabatic algorithm". Let the generators
`S(s)`, `0 ≤ s ≤ 1`, satisfy detailed balance for the Gibbs distributions of `H` at the inverse
temperatures `sβ`, and let all of them have the spectral gap `Δ`. The Hamiltonians
`G(s) = -e^{sβH/2} S(s) e^{-sβH/2}` have the gap `Δ`, and the evolution of the uniform superposition
with `τ G(s)` ends near `∑ √π(i) |i⟩`, whose measurement statistics is the Gibbs distribution `π`.
The map `|i⟩ ↦ |ii⟩` turns this state into a purification of the thermal state, and `G` into a
parent Hamiltonian that acts as `G` on the span of the vectors `|ii⟩`.

## Main results

* `MarkovGenerator.isGroundVector` — the ground vector and the gap of `G`.
* `MarkovGenerator.exists_phase_norm_sub_gibbsVector_le` — the adiabatic algorithm.
* `MarkovGenerator.sum_abs_sub_gibbs_le_of_evolution` — the measurement statistics.
* `MarkovGenerator.copy_mulVec_gibbsVector_marginal`, `MarkovGenerator.copy_intertwines` — the
  purified thermal state.
-/

@[expose] public section

open Matrix Set
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace TNLean.PEPS.MarkovGenerator

local notation "J" => Icc (0 : ℝ) 1

variable {n : Type*} [Fintype n] [DecidableEq n] {β : ℝ} {H : n → ℝ} {S : Matrix n n ℝ} {Δ : ℝ}

variable (β H S) in
/-- The parent Hamiltonian `G` as an operator on the complex Hilbert space. -/
def parentOperator : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n :=
  toEuclideanCLM (𝕜 := ℂ) ((hamiltonian β H S).map Complex.ofReal)

variable (β H) in
/-- The vector `∑ √π(i) |i⟩` of the Gibbs distribution `π`. -/
def gibbsVector : EuclideanSpace ℂ n := WithLp.toLp 2 fun i ↦ ((√(gibbs β H i) : ℝ) : ℂ)

omit [DecidableEq n] in
theorem sum_gibbs [Nonempty n] : ∑ i, gibbs β H i = 1 := by
  simp only [gibbs]
  rw [← Finset.sum_div, div_self]
  exact (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'

omit [DecidableEq n] in
theorem norm_gibbsVector [Nonempty n] : ‖gibbsVector β H‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
    ← sum_gibbs (β := β) (H := H)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [gibbsVector, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (gibbs_pos i).le]

omit [DecidableEq n] in
theorem sqrt_gibbs (i : n) :
    √(gibbs β H i) = (√(∑ j, groundVector β H j ^ 2))⁻¹ * groundVector β H i := by
  rw [gibbs_eq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (groundVector_pos i).le, div_eq_inv_mul]

omit [DecidableEq n] in
private theorem re_map_mulVec (G : Matrix n n ℝ) (y : n → ℂ) (i : n) :
    ((G.map Complex.ofReal *ᵥ y) i).re = (G *ᵥ fun j ↦ (y j).re) i ∧
      ((G.map Complex.ofReal *ᵥ y) i).im = (G *ᵥ fun j ↦ (y j).im) i := by
  simp [mulVec, dotProduct, Complex.re_sum, Complex.im_sum]

/-- **The ground vector and the gap.** If `S` satisfies detailed balance and has the spectral gap
`Δ`, then `G` annihilates `∑ √π(i) |i⟩` and is at least `Δ` on the orthogonal complement. -/
theorem isGroundVector [Nonempty n] (hΔ : 0 ≤ Δ) (hgap : HasSpectralGap S Δ)
    (h : DetailedBalance β H S) (h0 : ∀ j, ∑ i, S i j = 0) :
    Adiabatic.IsGroundVector (parentOperator β H S) Δ (gibbsVector β H) := by
  set c := (√(∑ j, groundVector β H j ^ 2))⁻¹ with hc
  have hc0 : c ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (Finset.sum_pos
    (fun i _ ↦ pow_pos (groundVector_pos i) 2) Finset.univ_nonempty)).ne'
  have hv : ∀ i, gibbsVector β H i = ((c * groundVector β H i : ℝ) : ℂ) := fun i ↦ by
    rw [hc, ← sqrt_gibbs]; rfl
  refine ⟨norm_gibbsVector, ?_, fun y hy ↦ ?_⟩
  · refine WithLp.ofLp_injective 2 (funext fun i ↦ ?_)
    change ((hamiltonian β H S).map Complex.ofReal *ᵥ (gibbsVector β H).ofLp) i = 0
    have h1 := re_map_mulVec (hamiltonian β H S) (gibbsVector β H).ofLp i
    have h2 : (fun j ↦ ((gibbsVector β H).ofLp j).re) = c • groundVector β H :=
      funext fun j ↦ by rw [hv, Complex.ofReal_re]; rfl
    have h3 : (fun j ↦ ((gibbsVector β H).ofLp j).im) = 0 :=
      funext fun j ↦ by rw [hv, Complex.ofReal_im]; rfl
    rw [h2, h3, mulVec_smul, hamiltonian_mulVec_groundVector h h0, smul_zero, mulVec_zero] at h1
    exact Complex.ext h1.1 h1.2
  · have h1 : ∑ i, (c * groundVector β H i : ℝ) * (y i) = 0 := by
      rw [← hy, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.star_apply, hv, mul_comm, Complex.star_def, Complex.conj_ofReal]
    have hre : groundVector β H ⬝ᵥ (fun i ↦ (y i).re) = 0 := by
      have h2 := congrArg Complex.re h1
      simp only [Complex.re_sum, Complex.re_ofReal_mul, Complex.zero_re, mul_assoc] at h2
      rw [← Finset.mul_sum] at h2
      exact (mul_eq_zero.mp h2).resolve_left hc0
    have him : groundVector β H ⬝ᵥ (fun i ↦ (y i).im) = 0 := by
      have h2 := congrArg Complex.im h1
      simp only [Complex.im_sum, Complex.im_ofReal_mul, Complex.zero_im, mul_assoc] at h2
      rw [← Finset.mul_sum] at h2
      exact (mul_eq_zero.mp h2).resolve_left hc0
    have h3 := sum_sq_hamiltonian_ge hΔ hgap h h0 hre
    have h4 := sum_sq_hamiltonian_ge hΔ hgap h h0 him
    have hn : ∀ z : EuclideanSpace ℂ n,
        ‖z‖ ^ 2 = ∑ i, (z i).re ^ 2 + ∑ i, (z i).im ^ 2 := fun z ↦ by
      rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    have h5 : ‖parentOperator β H S y‖ ^ 2 = ∑ i, (hamiltonian β H S *ᵥ fun j ↦ (y j).re) i ^ 2 +
        ∑ i, (hamiltonian β H S *ᵥ fun j ↦ (y j).im) i ^ 2 := by
      rw [hn]
      congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ by rw [← (re_map_mulVec _ _ i).1]; rfl
      · exact Finset.sum_congr rfl fun i _ ↦ by rw [← (re_map_mulVec _ _ i).2]; rfl
    rw [mul_pow, hn, h5, mul_add]
    exact add_le_add h3 h4

theorem isSelfAdjoint_parentOperator (h : DetailedBalance β H S) :
    IsSelfAdjoint (parentOperator β H S) := by
  have h1 : ((hamiltonian β H S).map Complex.ofReal).IsHermitian :=
    (hamiltonian_isHermitian h).map _ fun _ ↦ (Complex.conj_ofReal _).symm
  exact h1.isSelfAdjoint.map (toEuclideanCLM (𝕜 := ℂ))

/-- **Monte Carlo algorithms as adiabatic algorithms**, arXiv:1508.00570v2, main text. Let the
generators `S(s)` satisfy detailed balance for the inverse temperatures `sβ` and have the spectral
gap `Δ`, and let the first two derivatives of the parent Hamiltonians `G(s)` be bounded by `B₁` and
`B₂`. The evolution of the uniform superposition with `τ G(s)` ends within
`2 ((8 B₁ + 4 B₂)/Δ² + 56 B₁²/Δ³)/τ` of the vector of the Gibbs distribution, up to a phase. -/
theorem exists_phase_norm_sub_gibbsVector_le [Nonempty n] {S : ℝ → Matrix n n ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ s ∈ J, HasSpectralGap (S s) Δ) (h : ∀ s ∈ J, DetailedBalance (s * β) H (S s))
    (h0 : ∀ s ∈ J, ∀ j, ∑ i, S s i j = 0)
    {G₁ G₂ : ℝ → EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n} {B₁ B₂ τ : ℝ}
    (hd : ∀ s ∈ J, HasDerivWithinAt (fun s ↦ parentOperator (s * β) H (S s)) (G₁ s) J s)
    (hd₁ : ∀ s ∈ J, HasDerivWithinAt G₁ (G₂ s) J s) (hc : ContinuousOn G₂ J)
    (hB₁ : ∀ s ∈ J, ‖G₁ s‖ ≤ B₁) (hB₂ : ∀ s ∈ J, ‖G₂ s‖ ≤ B₂) (hτ : 0 < τ)
    (hsmall : ((8 * B₁ + 4 * B₂) / Δ ^ 2 + 56 * B₁ ^ 2 / Δ ^ 3) / τ ≤ 1)
    {ψ : ℝ → EuclideanSpace ℂ n} (hψ0 : ψ 0 = gibbsVector 0 H)
    (hψ : ∀ s ∈ J, HasDerivWithinAt ψ
      (-Complex.I • (τ : ℂ) • parentOperator (s * β) H (S s) (ψ s)) J s) :
    ∃ θ : ℝ, ‖ψ 1 - Complex.exp (θ * Complex.I) • gibbsVector β H‖ ≤
      2 * (((8 * B₁ + 4 * B₂) / Δ ^ 2 + 56 * B₁ ^ 2 / Δ ^ 3) / τ) := by
  have hv : ∀ s ∈ J, Adiabatic.IsGroundVector (parentOperator (s * β) H (S s)) Δ
      (gibbsVector (s * β) H) := fun s hs ↦ isGroundVector hΔ.le (hgap s hs) (h s hs) (h0 s hs)
  have h1 := hv 0 ⟨le_rfl, zero_le_one⟩
  rw [zero_mul] at h1
  have h2 := Adiabatic.exists_phase_norm_sub_le_of_near
    (G := fun s ↦ parentOperator (s * β) H (S s)) (v := fun s ↦ gibbsVector (s * β) H) (η := 0)
    hv hΔ (by linarith) (fun s hs ↦ isSelfAdjoint_parentOperator (h s hs))
    (fun s _ ↦ by rw [sub_self, norm_zero]) hd hd₁ hc hB₁ hB₂ hτ h1.norm_eq
    (by simpa using h1.apply_eq) hψ0 hψ (by simpa using hsmall)
  simpa using h2

omit [DecidableEq n] in
/-- **The measurement statistics.** If a unit vector `φ` is within `r` of the vector of the Gibbs
distribution `π` up to a phase, then the distribution `|φ(i)|²` is within `2 r` of `π` in the
`ℓ¹` norm. -/
theorem sum_abs_sub_gibbs_le [Nonempty n] {φ : EuclideanSpace ℂ n} (hφ : ‖φ‖ = 1) {θ r : ℝ}
    (hr : ‖φ - Complex.exp (θ * Complex.I) • gibbsVector β H‖ ≤ r) :
    ∑ i, |‖φ i‖ ^ 2 - gibbs β H i| ≤ 2 * r := by
  set w := Complex.exp (θ * Complex.I) • gibbsVector β H with hw
  have hw1 : ‖w‖ = 1 := by
    rw [hw, norm_smul, Complex.norm_exp_ofReal_mul_I, norm_gibbsVector, mul_one]
  have hwi : ∀ i, ‖w i‖ ^ 2 = gibbs β H i := fun i ↦ by
    change ‖Complex.exp (θ * Complex.I) * ((√(gibbs β H i) : ℝ) : ℂ)‖ ^ 2 = _
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Real.sq_sqrt (gibbs_pos i).le]
  have hterm : ∀ i, |‖φ i‖ ^ 2 - gibbs β H i| ≤ ‖(φ - w) i‖ * ‖φ i‖ + ‖(φ - w) i‖ * ‖w i‖ := by
    intro i
    rw [← hwi, sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖φ i‖ + ‖w i‖), mul_comm,
      ← mul_add]
    exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) (by positivity)
  have hcs : ∀ x y : EuclideanSpace ℂ n, ∑ i, ‖x i‖ * ‖y i‖ ≤ ‖x‖ * ‖y‖ := fun x y ↦ by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_
  rw [Finset.sum_add_distrib]
  refine (add_le_add (hcs _ _) (hcs _ _)).trans ?_
  rw [hφ, hw1]
  linarith

/-- **Sampling from the Gibbs distribution by adiabatic evolution.** In the situation of
`exists_phase_norm_sub_gibbsVector_le` a measurement of the final state in the computational basis
samples from the Gibbs distribution within `4 ((8 B₁ + 4 B₂)/Δ² + 56 B₁²/Δ³)/τ` in the `ℓ¹` norm. -/
theorem sum_abs_sub_gibbs_le_of_evolution [Nonempty n] {S : ℝ → Matrix n n ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ s ∈ J, HasSpectralGap (S s) Δ) (h : ∀ s ∈ J, DetailedBalance (s * β) H (S s))
    (h0 : ∀ s ∈ J, ∀ j, ∑ i, S s i j = 0)
    {G₁ G₂ : ℝ → EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n} {B₁ B₂ τ : ℝ}
    (hd : ∀ s ∈ J, HasDerivWithinAt (fun s ↦ parentOperator (s * β) H (S s)) (G₁ s) J s)
    (hd₁ : ∀ s ∈ J, HasDerivWithinAt G₁ (G₂ s) J s) (hc : ContinuousOn G₂ J)
    (hB₁ : ∀ s ∈ J, ‖G₁ s‖ ≤ B₁) (hB₂ : ∀ s ∈ J, ‖G₂ s‖ ≤ B₂) (hτ : 0 < τ)
    (hsmall : ((8 * B₁ + 4 * B₂) / Δ ^ 2 + 56 * B₁ ^ 2 / Δ ^ 3) / τ ≤ 1)
    {ψ : ℝ → EuclideanSpace ℂ n} (hψ0 : ψ 0 = gibbsVector 0 H)
    (hψ : ∀ s ∈ J, HasDerivWithinAt ψ
      (-Complex.I • (τ : ℂ) • parentOperator (s * β) H (S s) (ψ s)) J s) :
    ∑ i, |‖ψ 1 i‖ ^ 2 - gibbs β H i| ≤
      4 * (((8 * B₁ + 4 * B₂) / Δ ^ 2 + 56 * B₁ ^ 2 / Δ ^ 3) / τ) := by
  obtain ⟨θ, hθ⟩ := exists_phase_norm_sub_gibbsVector_le hΔ hgap h h0 hd hd₁ hc hB₁ hB₂ hτ hsmall
    hψ0 hψ
  have hsym : ∀ s ∈ J, (((τ : ℂ) • parentOperator (s * β) H (S s) :
      EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :
        EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n).IsSymmetric := fun s hs ↦ by
    refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp ?_
    change star _ = _
    rw [star_smul, (isSelfAdjoint_parentOperator (h s hs)).star_eq]
    simp
  have hn := LinearEvolution.norm_eq_of_selfAdjoint hsym hψ ⟨zero_le_one, le_rfl⟩
  rw [hψ0, norm_gibbsVector] at hn
  exact (sum_abs_sub_gibbs_le hn hθ).trans_eq (by ring)

/-! ### The purified thermal state -/

variable (n) in
/-- The isometry `|i⟩ ↦ |ii⟩`. -/
def copy : Matrix (n × n) n ℂ := Matrix.of fun p i ↦ if p = (i, i) then 1 else 0

omit [Fintype n] in
theorem copy_apply (p : n × n) (i : n) : copy n p i = if p = (i, i) then 1 else 0 := rfl

/-- The map `|i⟩ ↦ |ii⟩` is an isometry. -/
theorem copy_conjTranspose_mul_copy : (copy n)ᴴ * copy n = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [conjTranspose_apply, copy_apply, apply_ite star, star_one, star_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Prod.mk.injEq, and_self]

theorem copy_mulVec_apply (x : n → ℂ) (i j : n) :
    (copy n *ᵥ x) (i, j) = if i = j then x i else 0 := by
  simp only [mulVec, dotProduct, copy_apply, Prod.mk.injEq, ite_mul, one_mul, zero_mul]
  by_cases hij : i = j
  · subst hij; simp
  · rw [ite_eq_right hij]
    exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun h ↦ hij (h.1.trans h.2.symm)

/-- **The purified thermal state**: the reduced density matrix of the image of `∑ √π(i) |i⟩` under
`|i⟩ ↦ |ii⟩` is the thermal state `∑ π(i) |i⟩⟨i|`. -/
theorem copy_mulVec_gibbsVector_marginal (i i' : n) :
    ∑ j, (copy n *ᵥ (gibbsVector β H).ofLp) (i, j) *
      star ((copy n *ᵥ (gibbsVector β H).ofLp) (i', j)) =
        diagonal (fun i ↦ (gibbs β H i : ℂ)) i i' := by
  simp only [copy_mulVec_apply, diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  by_cases h : i = i'
  · subst h
    simp only [ite_true, gibbsVector, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (gibbs_pos i).le]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), star_zero, mul_zero]

/-- The parent Hamiltonian `V G V†` of the purified state, `V : |i⟩ ↦ |ii⟩`, acts as `G` on the
span of the vectors `|ii⟩`; there it has the same spectrum as `G`, hence as `-S`. -/
theorem copy_intertwines (G : Matrix n n ℂ) :
    copy n * G * (copy n)ᴴ * copy n = copy n * G ∧
      (copy n)ᴴ * (copy n * G * (copy n)ᴴ) * copy n = G := by
  constructor
  · rw [Matrix.mul_assoc, copy_conjTranspose_mul_copy, Matrix.mul_one]
  · rw [Matrix.mul_assoc, Matrix.mul_assoc (copy n * G), copy_conjTranspose_mul_copy,
      Matrix.mul_one, ← Matrix.mul_assoc, copy_conjTranspose_mul_copy, Matrix.one_mul]

end TNLean.PEPS.MarkovGenerator
