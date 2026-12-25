/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Sites.OneMagnon
public import QICLean.Analysis.Real.CycleLaplacianFourier
public import TNLean.MPS.ParentHamiltonian.ParentInteraction.CyclicWindowPermutation
public import TNLean.MPS.Examples.PVBS.PVBS
public import QICLean.ManyBody.Hamiltonian.GroundSpace
import TNLean.MPS.Examples.PVBS.PVBSHamiltonian
import TNLean.MPS.Examples.PVBS.PVBSEnergyGap
import TNLean.Algebra.InstanceShortcuts

/-!
# Periodic one-particle dispersion of the one-species PVBS model

On a ring of `N ≥ 2` sites the Fourier modes `ψ_m = ∑_j e^{-i (2π m / N) j} |0⋯1_j⋯0⟩` are
eigenvectors of the PVBS parent Hamiltonian at `q = μ e^{iθ}`, with eigenvalues
`ε_N(m) = 1 - (2μ / (1 + μ²)) cos(2π m / N + θ)`. Hence, with `c(μ) = (μ - 1)² / (1 + μ²)` the gap
bound of `TNLean.MPS.Examples.PVBS.PVBSEnergyGap`:

* for `|q| ≠ 1` the finite-ring gap is exactly `c(|q|)` whenever `(q / |q|)^N = 1`, in particular
  at zero phase for every `N`;
* `min_m ε_N(m) → c(μ)` for every phase, so `c(|q|)` is the best eventual gap bound;
* for `|q| = 1` there is no eventual uniform gap.

## References

Bachmann–Nachtergaele, arXiv:1112.4097, Section II, the one-particle dispersion following
equation (8).
-/

@[expose] public section

open scoped Matrix BigOperators InnerProductSpace ComplexOrder ComplexConjugate Topology

namespace MPSTensor

/-- The gap bound is the smallest value of the dispersion. -/
theorem pvbsBulkGap_eq_one_sub (μ : ℝ) :
    (μ - 1) ^ 2 / (1 + μ ^ 2) = 1 - 2 * μ / (1 + μ ^ 2) := by
  have hd : 1 + μ ^ 2 ≠ 0 := by positivity
  field_simp [hd]; ring

theorem norm_sq_ofReal_mul_exp (μ θ : ℝ) :
    ‖(μ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 = μ ^ 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one, sq_abs]

theorem star_ofReal_mul_exp (μ θ : ℝ) :
    star ((μ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      (μ : ℂ) * Complex.exp ((-(θ : ℂ)) * Complex.I) := by
  simp [RCLike.star_def, ← Complex.exp_conj]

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
  rw [ManyBody.LocalInteraction.hamiltonian, map_sum]; ext σ
  simp only [LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
    toEuclideanLin_parentRingInteraction_term_pvbs_apply q hN]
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
    pvbsBulkGap_eq_one_sub]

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
theorem hamiltonian_parentRingInteraction_pvbs_gap_exact_of_phase_pow_eq_one
    (q : ℂ) (hq : q ≠ 0) (hnorm : ‖q‖ ≠ 1) {N : ℕ} (hN : 2 ≤ N)
    (hres : (q / (‖q‖ : ℂ)) ^ N = 1) :
    haveI : NeZero N := ⟨by omega⟩;
    ManyBody.IsGapped (parentRingInteraction (pvbsTensor q) 2 N).hamiltonian 0
      ((‖q‖ - 1) ^ 2 / (1 + ‖q‖ ^ 2)) ∧
    ∀ γ : ℝ, ManyBody.IsGapped (parentRingInteraction (pvbsTensor q) 2 N).hamiltonian 0 γ →
      γ ≤ (‖q‖ - 1) ^ 2 / (1 + ‖q‖ ^ 2) := by
  have : NeZero N := ⟨by omega⟩
  refine ⟨isGapped_hamiltonian_parentRingInteraction_pvbs q hN, fun γ hgap => ?_⟩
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
    hamiltonian_parentRingInteraction_pvbs_gap_exact_of_phase_pow_eq_one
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
  · rw [Finset.le_inf'_iff]; intro m _; rw [pvbsBulkGap_eq_one_sub, pvbsPeriodicDispersion]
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

theorem tendsto_one_sub_cos_pi_div (μ : ℝ) :
    Filter.Tendsto (fun N : ℕ => 1 - (2 * μ / (1 + μ ^ 2)) * Real.cos (Real.pi / (N : ℝ)))
      Filter.atTop (𝓝 ((μ - 1) ^ 2 / (1 + μ ^ 2))) := by
  have hcos : Filter.Tendsto (fun N : ℕ => Real.cos (Real.pi / (N : ℝ))) Filter.atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.cos_zero] using (Real.continuous_cos.tendsto 0).comp
      (Filter.Tendsto.div_atTop tendsto_const_nhds tendsto_natCast_atTop_atTop)
  simpa only [mul_one, pvbsBulkGap_eq_one_sub] using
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
theorem hamiltonian_parentRingInteraction_pvbs_eventual_gap_le (q : ℂ) (hnorm : ‖q‖ ≠ 1)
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
    rw [pvbsBulkGap_eq_one_sub] at hc; rw [pvbsPeriodicDispersion]
    have ha : 0 ≤ 2 * ‖q‖ / (1 + ‖q‖ ^ 2) := by positivity
    nlinarith only [Real.cos_le_one (2 * Real.pi * (m.val : ℝ) / (N : ℝ) + q.arg), hc, ha]
  exact gap_le_pvbsPeriodicDispersion q hN2 m hpos (hN₀ N hN2 ((le_max_left N₀ 2).trans hN))

/-- At unit modulus `μ = 1`, some periodic one-particle mode has a positive energy at most
`1 - cos (2π / N)`, for every phase and every ring of `N ≥ 2` sites. -/
theorem exists_pvbsPeriodicDispersion_one_pos_le (θ : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    ∃ m : Fin N, 0 < pvbsPeriodicDispersion 1 θ N m ∧
      pvbsPeriodicDispersion 1 θ N m ≤ ZMod.cycleFourierGap N := by
  have : NeZero N := ⟨by omega⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  set t : ℝ := -θ * N / (2 * Real.pi); set k : ℤ := ⌊t⌋ + 1
  set φ : ℝ := 2 * Real.pi * k / N + θ
  have hφ : 0 < φ ∧ φ ≤ 2 * Real.pi / N := by
    rw [show φ = 2 * Real.pi / N * ((k : ℝ) - t) by
      dsimp only [φ, t]; field_simp [Real.pi_ne_zero, hNpos.ne']; ring]
    exact ⟨mul_pos (div_pos Real.two_pi_pos hNpos)
        (by push_cast [k]; linarith only [Int.lt_floor_add_one t]),
      mul_le_of_le_one_right (div_nonneg Real.two_pi_pos.le hNpos.le)
        (by push_cast [k]; linarith only [Int.floor_le t])⟩
  have h2pi : 2 * Real.pi / N ≤ Real.pi := by
    rw [div_le_iff₀ hNpos]
    nlinarith only [Real.pi_pos, show (2 : ℝ) ≤ N by exact_mod_cast hN]
  let m : Fin N := ⟨(k : ZMod N).val, ZMod.val_lt _⟩
  have hcos : Real.cos (2 * Real.pi * m.val / N + θ) = Real.cos φ := by
    obtain ⟨r, hr⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((m.val : ℤ) - k) N).mp (by simp [m])
    have hmk : (m.val : ℝ) - k = (N : ℝ) * r := by exact_mod_cast hr
    rw [show 2 * Real.pi * m.val / N + θ = φ + r * (2 * Real.pi) by
      dsimp only [φ]; field_simp [hNpos.ne']; linear_combination 2 * Real.pi * hmk,
      Real.cos_add_int_mul_two_pi]
  have hlt1 : Real.cos φ < 1 := by
    simpa only [Real.cos_zero] using
      Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (hφ.2.trans h2pi) hφ.1
  have hle : Real.cos (2 * Real.pi / N) ≤ Real.cos φ :=
    Real.cos_le_cos_of_nonneg_of_le_pi hφ.1.le h2pi hφ.2
  refine ⟨m, ?_, ?_⟩ <;> rw [pvbsPeriodicDispersion, hcos]
  · norm_num; exact hlt1
  · rw [ZMod.cycleFourierGap]; norm_num; linarith only [hle]

/-- **Critical gaplessness on rings.** For `‖q‖ = 1` no positive constant bounds the nonzero
eigenvalues of the periodic PVBS Hamiltonian from below on all sufficiently long rings. No zero gap
on a fixed finite ring is asserted. -/
theorem not_exists_eventual_uniform_gap_pvbs_critical (q : ℂ) (hq : ‖q‖ = 1) :
    ¬ ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
      ∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toEuclideanLin (parentRingInteraction (pvbsTensor q) 2 N).hamiltonian) μ →
          μ = 0 ∨ (δ : ℂ) ≤ μ := by
  rintro ⟨δ, hδ, N₀, hgap⟩
  obtain ⟨N, hN₀, hN, -, hsmall⟩ := ZMod.exists_large_cycleFourierGap_pos_lt hδ N₀
  have : NeZero N := ⟨by omega⟩
  obtain ⟨m, hpos, hle⟩ := exists_pvbsPeriodicDispersion_one_pos_le q.arg hN
  have heig := toEuclideanLin_hamiltonian_parentRingInteraction_pvbs_fourierMode ‖q‖ q.arg hN m
  rw [Complex.norm_mul_exp_arg_mul_I q, hq] at heig
  rcases hgap N hN₀ _ (Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr heig, pvbsFourierMode_ne_zero N m⟩) with h0 | h
  · exact hpos.ne' (Complex.ofReal_injective h0)
  · exact (hle.trans_lt hsmall).not_ge (Complex.real_le_real.mp h)

end MPSTensor
