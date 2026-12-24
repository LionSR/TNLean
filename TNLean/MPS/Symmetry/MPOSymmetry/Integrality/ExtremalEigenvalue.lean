/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.SimpleMPO.SimpleScaling
public import TNLean.MPS.FundamentalTheorem.Arbitrary.WeightedStates
public import TNLean.MPS.FundamentalTheorem.Compression.IrreducibleTensor
public import TNLean.MPS.Transfer.Irreducible.PerronGauge
public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.TracePowers

/-!
# Extremal eigenvalues of the partial trace of an admissible operator tensor

The traces of the periodic operators of an operator tensor `A` with on-site dimension `d` are
`tr M ^ L` with `M = ∑_i A^{ii}`. Suppose that `A` is admissible and that the squared entries of
its operators sum to at most `K d ^ L`, as they do for operators of bounded norm. Then every
eigenvalue of `M` has modulus at most `d`, and an eigenvalue `ω d` with `|ω| = 1` occurs only if
the operators of `A` are the scalars `ω ^ L`.

In the left-canonical gauge `∑_{ij} (A^{ij})† A^{ij} = r ≤ d`, so the Cauchy–Schwarz inequality for
`M v = ∑_i A^{ii} v` bounds `|M v|` by `d |v|`. Equality forces `A^{ij} v = δ_{ij} ω v`, a common
eigenvector, which spans the whole bond space by irreducibility.

## Main results

* `MPOTensor.trace_mpo_eq_trace_pow`.
* `MPOTensor.one_mem_roots_charpoly_mixedTransfer`.
* `MPOTensor.exists_leftCanonical_gauge`.
* `MPOTensor.exists_mpo_eq_smul_one_of_le_norm_eigenvalue`.
-/

@[expose] public section

open MPTensor MPSTensor

open scoped Matrix Kronecker

namespace MPOTensor

/-- The partial trace `∑_i A^{ii}` of an operator tensor over the physical indices. -/
def physicalTrace {d D : ℕ} (A : MPOTensor d D) : Matrix (Fin D) (Fin D) ℂ := ∑ i, A (i, i)

/-- The trace of the periodic operator of length `L` is `tr (∑_i A^{ii}) ^ L`. -/
theorem trace_mpo_eq_trace_pow {d D : ℕ} (A : MPOTensor d D) (L : ℕ) :
    (mpo A L).trace = (physicalTrace A ^ L).trace := by
  rw [physicalTrace, sum_pow_eq_sum_evalWord, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Matrix.diag_apply, mpo_apply_eq_trace_kraus_evalWord]
  congr 1
  rw [show (List.ofFn fun k => (σ k, σ k)) = (List.ofFn σ).map fun i => (i, i) by
    rw [List.map_ofFn]; rfl]
  generalize List.ofFn σ = w
  induction w with
  | nil => rfl
  | cons i w ih => simp only [List.map_cons, Kraus.evalWord_cons, ih]

/-- The transfer matrix of a left-canonical tensor has the eigenvalue one. -/
theorem one_mem_roots_charpoly_mixedTransfer {α : Type*} [Fintype α] {D : ℕ} [NeZero D]
    {B : MPTensor α (Fin D)} (hB : ∑ i, (B i)ᴴ * B i = 1) :
    (1 : ℂ) ∈ (mixedTransfer B B).charpoly.roots := by
  rw [Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, ← Matrix.charpoly_transpose,
    ← Matrix.mem_spectrum_iff_isRoot_charpoly, ← Matrix.spectrum_mulVecLin,
    ← Module.End.hasEigenvalue_iff_mem_spectrum]
  refine Module.End.hasEigenvalue_of_hasEigenvector
    (x := fun p => if (finProdFinEquiv.symm p).1 = (finProdFinEquiv.symm p).2 then 1 else 0)
    ⟨Module.End.mem_eigenspace_iff.2 ?_, fun h => ?_⟩
  · ext p
    obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective p
    have h := congrFun (congrFun hB a) b
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] at h
    rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Matrix.transpose_apply, mixedTransfer, Matrix.sum_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.map_apply,
      one_smul]
    rw [Finset.sum_comm, h, Matrix.one_apply]
  · have := congrFun h (finProdFinEquiv (0, 0))
    simp at this

/-- **Equality in the Cauchy–Schwarz inequality.** If `∑_{ij} |w_{ij}|² = |v|²`,
`∑_i w_{ii} = t v` and `|t|² ≥ d`, then `w_{ij} = δ_{ij} (t / d) v`. -/
theorem eq_smul_of_sum_norm_sq_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {d : ℕ} [NeZero d] {w : Fin d × Fin d → E} {v : E} {t : ℂ}
    (hw : ∑ p, ‖w p‖ ^ 2 = ‖v‖ ^ 2) (ht : ∑ i, w (i, i) = t • v) (hle : (d : ℝ) ≤ ‖t‖ ^ 2)
    (p : Fin d × Fin d) : w p = if p.1 = p.2 then (t / d) • v else 0 := by
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_neZero d
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  set m := (t / d) • v
  have hm : t • v = (d : ℂ) • m := by rw [smul_smul, mul_div_cancel₀ _ hdC]
  have hnm : (d : ℝ) * ‖m‖ ^ 2 = ‖t‖ ^ 2 / d * ‖v‖ ^ 2 := by
    rw [norm_smul, norm_div, Complex.norm_natCast]; field_simp
  have hinner : ∑ p : Fin d × Fin d, RCLike.re (inner ℂ (w p) (if p.1 = p.2 then m else 0)) =
      d * ‖m‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp only [apply_ite (inner ℂ (w _)), inner_zero_right, apply_ite RCLike.re, map_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← map_sum, ← sum_inner, ht, hm, inner_smul_left, inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  have hsq : ∑ p : Fin d × Fin d, ‖(if p.1 = p.2 then m else 0 : E)‖ ^ 2 = d * ‖m‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp [apply_ite norm, ite_pow]
  have hsum : ∑ p : Fin d × Fin d, ‖w p - if p.1 = p.2 then m else 0‖ ^ 2 ≤ 0 := by
    simp only [norm_sub_sq (𝕜 := ℂ)]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hinner, hsq, hw]
    have h1 : 1 ≤ ‖t‖ ^ 2 / d := (one_le_div hd).2 hle
    nlinarith [sq_nonneg ‖v‖]
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun p _ => sq_nonneg _).1
    (le_antisymm hsum (Finset.sum_nonneg fun p _ => sq_nonneg _)) p (Finset.mem_univ p)
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0))

/-- **The canonical gauge of an operator tensor of bounded growth.** Let `A` be admissible with
`∑_{σ,τ} |O_L(A)_{στ}|² ≤ K d ^ L` at every positive length. After a gauge transformation and
a rescaling by some `c` with `|c|² d ≥ 1`, the tensor satisfies `∑_p (B^p)† B^p = 1`. -/
theorem exists_leftCanonical_gauge {d D : ℕ} {A : MPOTensor d D} (hA : A.IsAdmissible) {K : ℝ}
    (hK : ∀ L, 0 < L → ∑ σ, ∑ τ, ‖mpo A L σ τ‖ ^ 2 ≤ K * (d : ℝ) ^ L) :
    ∃ (B : MPOTensor d D) (X : GL (Fin D) ℂ) (c : ℂ), ∑ p, (B p)ᴴ * B p = 1 ∧
      (∀ p, B p = X * (c • A p) * ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)) ∧
      c ≠ 0 ∧ 1 ≤ ‖c‖ ^ 2 * d := by
  have : NeZero D := ⟨(dim_pos_of_exists_ne_zero hA.exists_ne_zero).ne'⟩
  obtain ⟨B, r, -, -, hr, -, hB, ⟨X, hX⟩⟩ := exists_tp_data_of_irreducible A
    ((Kraus.isIrreducibleAction_iff_isIrreducibleFamily A).1 hA.isIrreducibleAction)
    hA.exists_ne_zero
  set c : ℂ := (((Real.sqrt r)⁻¹ : ℝ) : ℂ)
  have hc : ‖c‖ ^ 2 = r⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow, Real.sq_sqrt hr.le]
  have hc0 : c ≠ 0 := fun h0 => by
    rw [h0] at hc; simp at hc; exact hr.ne' hc.symm
  refine ⟨B, X, c, hB, hX, hc0, ?_⟩
  have hmpv : ∀ L (w : Fin L → Fin d × Fin d), mpv B w = c ^ L * mpv A w := fun L w => by
    simp only [mpv, coeff]
    rw [evalWord_gauge X hX, Matrix.trace_units_conj, Kraus.evalWord_smul, Matrix.trace_smul,
      List.length_ofFn, smul_eq_mul]
  have hd : (0 : ℝ) < d := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · obtain ⟨p, -⟩ := hA.exists_ne_zero
      exact p.1.elim0
    · exact_mod_cast h
  rw [hc, ← div_eq_inv_mul]
  have h := Matrix.norm_le_of_forall_norm_trace_pow_le (C := K) (R := d / r) (by positivity)
    (fun L hL => ?_) (one_mem_roots_charpoly_mixedTransfer hB)
  · rwa [norm_one] at h
  · rw [trace_mixedTransfer_pow]
    have heq : ∀ w : Fin L → Fin d × Fin d, star (mpv B w) * mpv B w =
        ((r⁻¹ ^ L * ‖mpv A w‖ ^ 2 : ℝ) : ℂ) := fun w => by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, hmpv, norm_mul, norm_pow,
        mul_pow, ← pow_mul, mul_comm L, pow_mul, hc]
    simp only [heq, ← Complex.ofReal_sum, ← Finset.mul_sum]
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow, inv_pow,
      div_eq_inv_mul, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ((le_of_eq ?_).trans (hK L hL)) (by positivity)
    rw [← Fintype.sum_prod_type', ← (Equiv.arrowProdEquivProdArrow _ _ _).sum_comp]
    exact Finset.sum_congr rfl fun w _ => by
      rw [mpo_apply_eq_trace_kraus_evalWord]; rfl

/-- **Extremal eigenvalues.** Let `A` be admissible with `∑_{σ,τ} |O_L(A)_{στ}|² ≤ K d ^ L` at
every positive length. If the partial trace `∑_i A^{ii}` has an eigenvalue `μ` with `|μ| ≥ d`,
then `μ = ω d` and `O_L(A) = ω ^ L` at every length. -/
theorem exists_mpo_eq_smul_one_of_le_norm_eigenvalue {d D : ℕ} [NeZero d] {A : MPOTensor d D}
    (hA : A.IsAdmissible) {K : ℝ}
    (hK : ∀ L, 0 < L → ∑ σ, ∑ τ, ‖mpo A L σ τ‖ ^ 2 ≤ K * (d : ℝ) ^ L) {μ : ℂ}
    (hμ : μ ∈ (physicalTrace A).charpoly.roots) (hle : (d : ℝ) ≤ ‖μ‖) :
    ∃ ω : ℂ, μ = ω * d ∧ ∀ L, mpo A L = ω ^ L • 1 := by
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_neZero d
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  obtain ⟨B, X, c, hB, hX, hc0, hc⟩ := exists_leftCanonical_gauge hA hK
  -- an eigenvector `u` of the partial trace and its image `v` in the canonical gauge
  rw [Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,
    ← Matrix.mem_spectrum_iff_isRoot_charpoly, ← Matrix.spectrum_mulVecLin,
    ← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ
  obtain ⟨u, hu⟩ := hμ.exists_hasEigenvector
  have huM : physicalTrace A *ᵥ u = μ • u := hu.apply_eq_smul
  set v : EuclideanSpace ℂ (Fin D) := WithLp.toLp 2 ((X : Matrix (Fin D) (Fin D) ℂ) *ᵥ u)
  have hXX : ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) * X = 1 := X.inv_mul
  have hBX : ∀ p, B p *ᵥ ((X : Matrix (Fin D) (Fin D) ℂ) *ᵥ u) =
      (X : Matrix (Fin D) (Fin D) ℂ) *ᵥ (c • (A p *ᵥ u)) := fun p => by
    rw [hX, Matrix.mulVec_mulVec, Matrix.mul_assoc, hXX, Matrix.mul_one, ← Matrix.mulVec_mulVec,
      Matrix.smul_mulVec]
  have hw : ∑ p, ‖(WithLp.toLp 2 (B p *ᵥ v.ofLp) : EuclideanSpace ℂ (Fin D))‖ ^ 2 =
      ‖v‖ ^ 2 := by
    have h := congrArg (fun M => (star v.ofLp ⬝ᵥ (M *ᵥ v.ofLp)).re) hB
    simp only [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec _ (B _)ᴴ, ← Matrix.star_mulVec, Matrix.one_mulVec] at h
    simpa only [EuclideanSpace.norm_sq_eq, dotProduct, Pi.star_apply, Complex.star_def,
      Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum, Complex.ofReal_re] using h
  have ht : ∑ i, (WithLp.toLp 2 (B (i, i) *ᵥ v.ofLp) : EuclideanSpace ℂ (Fin D)) =
      (c * μ) • v := by
    simp only [v, hBX]
    rw [← WithLp.toLp_sum, ← Matrix.mulVec_sum, ← Finset.smul_sum, ← Matrix.sum_mulVec]
    rw [show ∑ i, A (i, i) = physicalTrace A from rfl, huM, smul_smul, Matrix.mulVec_smul]
    rfl
  have hnorm : (d : ℝ) ≤ ‖c * μ‖ ^ 2 := by
    rw [norm_mul, mul_pow]
    nlinarith [mul_le_mul hle hle hd.le (norm_nonneg μ), sq_nonneg ‖c‖,
      mul_le_mul_of_nonneg_left (mul_le_mul hle hle hd.le (norm_nonneg μ)) (sq_nonneg ‖c‖)]
  have hAu : ∀ p : Fin d × Fin d, A p *ᵥ u = (if p.1 = p.2 then μ / d else 0) • u := fun p => by
    have h := congrArg WithLp.ofLp (eq_smul_of_sum_norm_sq_eq hw ht hnorm p)
    have hinj := congrArg (fun x => c⁻¹ • ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) *ᵥ x) h
    simp only [v, hBX, Matrix.mulVec_mulVec, hXX, Matrix.one_mulVec, inv_smul_smul₀ hc0] at hinj
    rw [hinj]
    split_ifs
    · simp only [WithLp.ofLp_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hXX,
        Matrix.one_mulVec, smul_smul]
      congr 1; field_simp
    · simp
  -- the eigenvector spans the bond space
  have hspan : Submodule.span ℂ {u} = ⊤ :=
    (hA.isIrreducibleAction (Submodule.span ℂ {u}) fun p x hx => by
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
      rw [Matrix.mulVec_smul, hAu]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u))
      ).resolve_left (by simpa using hu.2)
  have hD : D = 1 := by
    have := finrank_span_singleton (K := ℂ) hu.2
    rwa [hspan, finrank_top, Module.finrank_fin_fun] at this
  subst hD
  have hAid : A = fun p => (μ / d) • idTensor d p := by
    ext p a b
    have h := congrFun (hAu p) 0
    have hu0 : u 0 ≠ 0 := fun h0 => hu.2 (by ext i; rw [Subsingleton.elim i 0, h0]; rfl)
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul] at h
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0, mul_right_cancel₀ hu0 h]
    obtain ⟨i, j⟩ := p
    by_cases hij : i = j <;> simp [idTensor, hij]
  refine ⟨μ / d, (div_mul_cancel₀ μ hdC).symm, fun L => ?_⟩
  rw [hAid, show (fun p => (μ / d) • idTensor d p) = (μ / d) • idTensor d from rfl, mpo_smul,
    mpo_idTensor]

end MPOTensor
