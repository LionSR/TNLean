/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.FieldTheory.RootsOfUnityConjugation
public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.MomentumSector
public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.StrictFusion
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The global dimension is an eigenvalue at every phase

For a symmetry whose fusion involves translations, the Casimir element `∑_a Λ_a Λ_a†` of the
fusion algebra at the phase one has the eigenvalue `Dim = ∑_a d_a²`. Along the momentum sectors
`ζ_n = exp (2πi / 2 ^ n)` of chains of length `2 ^ n` there are eigenvalues that tend to `Dim`.
Field endomorphisms of `ℂ` that fix the entries of the tensors move `ζ_n` to a sequence of sectors
that tends to an arbitrary phase `ω`, and they change the inverses of the eigenvalues by a defect
that tends to zero. Hence `Dim` is an eigenvalue at every phase.

## Main results

* `MPOTensor.IsMPOFusionUpToTranslation.sum_sq_mem_casimirNodes_phaseMatrix`.
* `MPOTensor.IsMPOFusionUpToTranslation.norm_phaseMatrix_le`: `‖Λ_a‖ ≤ d_a` at every phase.
-/

@[expose] public section

open MPTensor MPSTensor Filter Topology Polynomial

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

/-! ### Linear algebra -/

/-- Some eigenvalue `f` of a square matrix of size `n` satisfies `|z - f| ^ n ≤ |det (z - M)|`. -/
theorem Matrix.exists_mem_roots_charpoly_norm_sub_pow_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    [Nonempty κ] (M : Matrix κ κ ℂ) (z : ℂ) :
    ∃ f ∈ M.charpoly.roots, ‖z - f‖ ^ Fintype.card κ ≤ ‖M.charpoly.eval z‖ := by
  have hcard : M.charpoly.roots.card = Fintype.card κ := by
    rw [← (IsAlgClosed.splits M.charpoly).natDegree_eq_card_roots, M.charpoly_natDegree_eq_dim]
  have hne : M.charpoly.roots.toFinset.Nonempty := by
    rw [Multiset.toFinset_nonempty, ← Multiset.card_pos, hcard]
    exact Fintype.card_pos
  obtain ⟨f, hf, hmin⟩ := M.charpoly.roots.toFinset.exists_min_image (fun f => ‖z - f‖) hne
  refine ⟨f, Multiset.mem_toFinset.1 hf, ?_⟩
  rw [(IsAlgClosed.splits M.charpoly).eval_eq_prod_roots_of_monic M.charpoly_monic, ← hcard]
  have key : ∀ s : Multiset ℂ, (∀ g ∈ s, ‖z - f‖ ≤ ‖z - g‖) →
      ‖z - f‖ ^ s.card ≤ ‖(s.map (z - ·)).prod‖ := fun s => by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons g s ih =>
      intro h
      rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons, norm_mul]
      exact mul_le_mul (h g (Multiset.mem_cons_self g s))
        (ih fun g hg => h g (Multiset.mem_cons_of_mem hg)) (by positivity) (norm_nonneg _)
  exact key _ fun g hg => hmin g (Multiset.mem_toFinset.2 hg)

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Equality in the triangle inequality: if `‖x_j‖ ≤ t_j ‖v‖` and `∑_j x_j = (∑_j t_j) v`, then
`x_j = t_j v` for every `j`. -/
theorem eq_smul_of_sum_eq_of_norm_le {J : Type*} [Fintype J] {x : J → E} {t : J → ℝ} {v : E}
    (hx : ∀ j, ‖x j‖ ≤ t j * ‖v‖) (hsum : ∑ j, x j = ((∑ j, t j : ℝ) : ℂ) • v) (j : J) :
    x j = (t j : ℂ) • v := by
  have hle : ∀ j, RCLike.re (inner ℂ v (x j)) ≤ t j * ‖v‖ ^ 2 := fun j =>
    (re_inner_le_norm _ _).trans <| by
      have := mul_le_mul_of_nonneg_left (hx j) (norm_nonneg v)
      nlinarith
  have hre : ∀ r : ℝ, RCLike.re (inner ℂ v ((r : ℂ) • v)) = r * ‖v‖ ^ 2 := fun r => by
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, RCLike.re_eq_complex_re,
      Complex.re_ofReal_mul]
    norm_cast
  have heq : ∑ j, RCLike.re (inner ℂ v (x j)) = ∑ j, t j * ‖v‖ ^ 2 := by
    rw [← map_sum, ← inner_sum, hsum, hre, Finset.sum_mul]
  have hj := (Finset.sum_eq_sum_iff_of_le fun j _ => hle j).1 heq j (Finset.mem_univ j)
  have hsq : ‖x j - (t j : ℂ) • v‖ ^ 2 ≤ 0 := by
    rw [@norm_sub_sq ℂ, inner_smul_right, norm_smul]
    have h1 : RCLike.re ((t j : ℂ) * inner ℂ (x j) v) = t j * (t j * ‖v‖ ^ 2) := by
      rw [← hj, ← inner_conj_symm, RCLike.re_eq_complex_re, Complex.re_ofReal_mul,
        Complex.conj_re]
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (hx j) 2
    rw [h1, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
    nlinarith
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm hsq (sq_nonneg _))))

end InnerProduct

/-- Every complex phase is a limit of roots of unity of order `2 ^ j`. -/
theorem Circle.exists_tendsto_pow_two_pow_eq_one (ω : Circle) :
    ∃ u : ℕ → Circle, (∀ j, u j ^ 2 ^ j = 1) ∧ Tendsto u atTop (𝓝 ω) := by
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  set a : ℝ := (Complex.arg ω + 2 * Real.pi) / (2 * Real.pi) with ha
  have ha0 : 0 ≤ a := div_nonneg (by linarith [Complex.neg_pi_lt_arg ω, Real.pi_pos]) hπ.le
  have hω : Circle.exp (2 * Real.pi * a) = ω := by
    rw [ha, mul_div_cancel₀ _ hπ.ne', Circle.exp_add, Circle.exp_two_pi, mul_one,
      Circle.exp_arg]
  refine ⟨fun j => Circle.exp (2 * Real.pi * (⌊a * (2 : ℝ) ^ j⌋₊ / (2 : ℝ) ^ j)), fun j => ?_, ?_⟩
  · rw [← Circle.exp_natCast_mul, ← Circle.exp_int_mul_two_pi ⌊a * (2 : ℝ) ^ j⌋₊]
    congr 1
    push_cast
    field_simp
  · have h1 := (tendsto_nat_floor_mul_div_atTop ha0).comp
      (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))
    have h2 := (Circle.exp.continuous.tendsto _).comp (h1.const_mul (2 * Real.pi))
    rw [hω] at h2
    exact h2

namespace MPOTensor

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ} {χ : ι → ℕ} {O : ∀ a, MPOTensor d (χ a)}
  {N : ι → ι → ι → ℕ} {e : ι} {dual : ι → ι} {s : ∀ a b c, Fin (N a b c) → ℤ} {r : ι → ℤ}

theorem continuous_eval_charpoly_casimir_phaseMatrix :
    Continuous fun p : Circle × ℂ => (casimir (phaseMatrix s p.1)).charpoly.eval p.2 := by
  simp only [Matrix.eval_charpoly]
  have hcoe : Continuous fun z : Circle => (z : ℂ) := by fun_prop
  have h1 : ∀ a, Continuous fun p : Circle × ℂ => phaseMatrix s p.1 a := fun a =>
    continuous_matrix fun c b => by
      simp only [phaseMatrix, Matrix.of_apply]
      exact continuous_finsetSum _ fun j _ =>
        hcoe.comp (continuous_fst.zpow (s a b c j))
  refine Continuous.matrix_det (Continuous.sub ?_ ?_)
  · exact continuous_matrix fun i j => by
      simp only [Matrix.scalar_apply, Matrix.diagonal_apply]
      split_ifs <;> fun_prop
  · exact continuous_finsetSum _ fun a _ => (h1 a).matrix_mul (h1 a).matrix_conjTranspose

namespace IsMPOFusionUpToTranslation

/-- **The global dimension at every phase.** The number `∑_a d_a²` is an eigenvalue of the Casimir
element of the fusion algebra in which translations act as the phase `ω`, for every `ω`. -/
theorem sum_sq_mem_casimirNodes_phaseMatrix (h : IsMPOFusionUpToTranslation O N e dual s r)
    (hd : 1 < d) (ω : Circle) :
    ((∑ a, perronFrobeniusDim N a ^ 2 : ℝ) : ℂ) ∈ casimirNodes (phaseMatrix s ω) := by
  have : Nonempty ι := ⟨e⟩
  set z : ℂ := ((∑ a, perronFrobeniusDim N a ^ 2 : ℝ) : ℂ) with hz
  have hz0 : z ≠ 0 := Complex.ofReal_ne_zero.2 (Finset.sum_pos (fun a _ =>
    pow_pos (h.isFusionRing.perronFrobeniusDim_pos a) 2) Finset.univ_nonempty).ne'
  have hone : z ∈ casimirNodes (phaseMatrix s 1) := by
    have : phaseMatrix s 1 = leftMulMatrix N := by
      ext a c b
      simp [phaseMatrix, leftMulMatrix]
    rw [this]
    exact h.isFusionRing.sum_sq_mem_casimirNodes
  obtain ⟨m, hm⟩ := Complex.exists_ringHom_map_dyadicRoot
    (S := ⋃ a, Set.range fun x : (Fin d × Fin d) × Fin (χ a) × Fin (χ a) => O a x.1 x.2.1 x.2.2)
    (Set.finite_iUnion fun a => Set.finite_range _)
  obtain ⟨u, hu1, hu⟩ := Circle.exists_tendsto_pow_two_pow_eq_one ω
  let ζ : ℕ → Circle := fun j => Circle.exp (2 * Real.pi * (1 / 2 : ℝ) ^ (m + j))
  have hζcoe : ∀ j, (ζ j : ℂ) = Complex.dyadicRoot (m + j) := fun j => by
    simp only [ζ, Circle.coe_exp, Complex.dyadicRoot]
    congr 1
    push_cast
    rw [one_div, inv_pow]
    ring
  have hζ1 : ∀ j, ζ j ^ 2 ^ (m + j) = 1 := fun j => Circle.ext (by
    rw [Circle.coe_pow, hζcoe, (Complex.isPrimitiveRoot_dyadicRoot _).pow_eq_one, Circle.coe_one])
  have hζ : Tendsto ζ atTop (𝓝 1) := by
    have h1 := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).comp (tendsto_add_atTop_nat m)).const_mul (2 * Real.pi)
    have h2 := (Circle.exp.continuous.tendsto _).comp h1
    rw [mul_zero, Circle.exp_zero] at h2
    simpa only [ζ, add_comm m, Function.comp_def] using h2
  -- eigenvalues in the sectors `ζ_j` that tend to the global dimension
  choose f hf hfle using fun j =>
    (casimir (phaseMatrix s (ζ j))).exists_mem_roots_charpoly_norm_sub_pow_le z
  have hflim : Tendsto f atTop (𝓝 z) := by
    have h1 : Tendsto (fun j => ‖(casimir (phaseMatrix s (ζ j))).charpoly.eval z‖) atTop (𝓝 0) := by
      have := ((continuous_eval_charpoly_casimir_phaseMatrix (s := s)).tendsto (1, z)).comp
        (hζ.prodMk_nhds tendsto_const_nhds)
      rw [mem_casimirNodes, IsRoot] at hone
      simpa [hone, Function.comp_def] using this.norm
    rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.1 h1 (ε ^ Fintype.card ι) (pow_pos hε _)
    refine ⟨J, fun j hj => ?_⟩
    have h2 := (hfle j).trans_lt (by simpa using hJ j hj)
    rw [Real.dist_eq, sub_zero, abs_norm, norm_sub_rev]
    exact lt_of_pow_lt_pow_left₀ _ hε.le h2
  -- their conjugates in the sectors `ζ_j u_j`
  have hconj : ∀ j, ∃ f' ∈ casimirNodes (phaseMatrix s (ζ j * u j)),
      ‖(f j)⁻¹ - f'⁻¹‖ ≤ 2 * traceDefect O e (2 ^ (m + j)) := fun j => by
    obtain ⟨σ, hσ, hσζ⟩ := hm (m + j) (Nat.le_add_right m j) (u j) (by
      rw [Nat.add_sub_cancel_left, ← Circle.coe_pow, hu1, Circle.coe_one])
    exact h.norm_inv_sub_inv_le hd (by positivity) (hζ1 j)
      (fun a p i k => hσ _ (Set.mem_iUnion.2 ⟨a, (p, i, k), rfl⟩))
      (by rw [hζcoe, hσζ, Circle.coe_mul, hζcoe]) (mem_casimirNodes.2 (isRoot_of_mem_roots (hf j)))
  choose f' hf' hf'le using hconj
  have hdefect : Tendsto (fun j => 2 * traceDefect O e (2 ^ (m + j))) atTop (𝓝 0) := by
    have := ((h.tendsto_traceDefect hd).comp ((tendsto_pow_atTop_atTop_of_one_lt
      (one_lt_two (α := ℕ))).comp (tendsto_add_atTop_nat m))).const_mul 2
    simpa only [mul_zero, Function.comp_def, add_comm m] using this
  have hf'lim : Tendsto f' atTop (𝓝 z) := by
    have h1 : Tendsto (fun j => (f' j)⁻¹) atTop (𝓝 z⁻¹) := by
      have h2 := (hflim.inv₀ hz0).sub (squeeze_zero_norm hf'le hdefect)
      simpa using h2
    simpa using h1.inv₀ (inv_ne_zero hz0)
  rw [mem_casimirNodes, IsRoot]
  have hζu := hζ.mul hu
  rw [one_mul] at hζu
  have hlim := ((continuous_eval_charpoly_casimir_phaseMatrix (s := s)).tendsto (ω, z)).comp
    (hζu.prodMk_nhds hf'lim)
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun j => ?_)
  exact (mem_casimirNodes.1 (hf' j)).symm

/-- The matrix of left multiplication by `a` at any phase has norm at most `d_a`. -/
theorem norm_phaseMatrix_le (h : IsMPOFusionUpToTranslation O N e dual s r) (hd : 1 < d)
    (ω : Circle) (a : ι) : ‖phaseMatrix s ω a‖ ≤ perronFrobeniusDim N a := by
  have hR := h.isRegularFamily_phaseMatrix hd ω
  refine h.isFusionRing.le_perronFrobeniusDim_of_sq_le (t := fun a => ‖phaseMatrix s ω a‖)
    (fun _ => norm_nonneg _) (fun a => ?_) a
  rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, hR.conjTranspose, Matrix.smul_mul, norm_smul,
    Circle.norm_coe, one_mul, hR.mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  rw [norm_smul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [phaseMatrix, Matrix.of_apply]
  exact (norm_sum_le _ _).trans (by simp)

/-- `‖Λ_a v‖ ≤ d_a ‖v‖` at every phase. -/
theorem norm_phaseMatrix_mulVec_le (h : IsMPOFusionUpToTranslation O N e dual s r) (hd : 1 < d)
    (ω : Circle) (a : ι) (v : ι → ℂ) :
    ‖WithLp.toLp 2 (phaseMatrix s ω a *ᵥ v)‖ ≤ perronFrobeniusDim N a * ‖WithLp.toLp 2 v‖ :=
  (Matrix.l2_opNorm_mulVec _ (WithLp.toLp 2 v)).trans
    (mul_le_mul_of_nonneg_right (h.norm_phaseMatrix_le hd ω a) (norm_nonneg _))

end IsMPOFusionUpToTranslation

end MPOTensor
