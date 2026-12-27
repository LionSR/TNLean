/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.Majorization.MultiplicativeNormInequalities
public import QICLean.Entropy.Renyi.SchmidtRankMixture
import QICLean.Analysis.Majorization.CompoundMatrix
import QICLean.Entropy.Classical.TailEntropy
import QICLean.Channel.Schmidt.MaximalOverlap

/-!
# Entropy of a cyclic product from low-rank approximations

The reduced density matrix of the vectorized ground projector has a weighted
representative with the same spectrum. It is the representative, which need
not be normal, for which a low operator-Schmidt-rank filter gives a good
Frobenius approximation. Control small positive powers of its singular values
via the approximation tails, then return to the density matrix using exterior
powers. Ordinary weak majorization alone would give the wrong direction for
concave powers.
-/

@[expose] public section

open Matrix Finset Majorization
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw.MixedProjector

variable {d : ℕ}

private theorem prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) (p : ℝ) :
    ∏ i ∈ s, f i ^ p = (∏ i ∈ s, f i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, ih, Real.mul_rpow (hf i) (prod_nonneg fun j _ ↦ hf j)]

private theorem decreasingSort_rpow (f : Fin d → ℝ) (hf : ∀ i, 0 ≤ f i)
    {p : ℝ} (hp : 0 ≤ p) :
    decreasingSort (fun i ↦ f i ^ p) = fun i ↦ decreasingSort f i ^ p := by
  have ha : Antitone (fun i ↦ decreasingSort f i ^ p) :=
    fun i j hij ↦ Real.rpow_le_rpow (hf _) (antitone_decreasingSort f hij) hp
  rw [← decreasingSort_eq_self ha]
  exact decreasingSort_comp_perm _ _ |>.symm

private theorem cyclic_compound_norm {A B : Matrix (Fin d) (Fin d) ℂ}
    (h : (A * B).PosSemidef) (k : ℕ) :
    ‖compoundMatrix k (A * B)‖ ≤ ‖compoundMatrix k (B * A)‖ := by
  have : IsStarNormal (compoundMatrix k (A * B)) :=
    (compoundMatrix_posSemidef k h).isHermitian.isSelfAdjoint.isStarNormal
  have hspec : quasispectrum ℂ (compoundMatrix k (A * B)) =
      quasispectrum ℂ (compoundMatrix k (B * A)) := by
    rw [compoundMatrix_mul, compoundMatrix_mul, quasispectrum.mul_comm]
  have hrad : spectralRadius ℂ (compoundMatrix k (A * B)) =
      spectralRadius ℂ (compoundMatrix k (B * A)) := by
    simp only [spectralRadius, hspec]
  have hle : (‖compoundMatrix k (A * B)‖₊ : ENNReal) ≤ ‖compoundMatrix k (B * A)‖₊ := by
    rw [← IsStarNormal.spectralRadius_eq_nnNorm (compoundMatrix k (A * B)), hrad]
    simpa only [eNorm_eq_nnNorm] using spectralRadius_le_eNorm ℂ (compoundMatrix k (B * A))
  exact_mod_cast hle

/-- A positive cyclic product has its eigenvalue moments bounded by the singular-value
moments of the other product, even at exponents below one. -/
theorem sum_eigenvalues_rpow_le_cyclic {A B : Matrix (Fin d) (Fin d) ℂ}
    (h : (A * B).PosSemidef) {p : ℝ} (hp : 0 ≤ p) :
    ∑ i, h.isHermitian.eigenvalues i ^ p ≤ ∑ i, (B * A).singularValues i ^ p := by
  have hw : VectorSubmajorized (fun i ↦ h.isHermitian.eigenvalues i ^ p)
      (fun i ↦ (B * A).singularValues i ^ p) := by
    refine vectorSubmajorized_of_prod_decreasingSort_le
      (fun i ↦ Real.rpow_nonneg (h.eigenvalues_nonneg i) _)
      (fun i ↦ Real.rpow_nonneg (singularValues_nonneg _ i) _) ?_
    intro k hk
    have hc := cyclic_compound_norm h k
    rw [l2_opNorm_compoundMatrix _ hk, l2_opNorm_compoundMatrix _ hk,
      h.decreasingSort_singularValues_eq_eigenvalues] at hc
    rw [decreasingSort_rpow _ h.eigenvalues_nonneg hp,
      decreasingSort_rpow _ (singularValues_nonneg _) hp]
    have hpow {x y : Fin k → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
        (hxy : ∏ i, x i ≤ ∏ i, y i) : ∏ i, x i ^ p ≤ ∏ i, y i ^ p := by
      rw [prod_rpow _ _ hx, prod_rpow _ _ hy]
      exact Real.rpow_le_rpow (prod_nonneg fun i _ ↦ hx i) hxy hp
    exact hpow (x := fun r ↦ decreasingSort h.isHermitian.eigenvalues ⟨r.val, r.isLt.trans_le hk⟩)
      (y := fun r ↦ decreasingSort (B * A).singularValues ⟨r.val, r.isLt.trans_le hk⟩)
      (fun _ ↦ h.eigenvalues_nonneg _) (fun _ ↦ singularValues_nonneg _ _) hc
  simpa only [vectorPrefix_dim, sum_decreasingSort] using hw d le_rfl

/-- The squared Frobenius error of a rank-`k` approximant controls the sum
of the squared singular values beyond `k`. -/
theorem sum_tail_le_trace_error {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L Z : Matrix ι ι ℂ) {k : ℕ} (hr : Z.rank ≤ k) :
    ∑ i ∈ univ.filter (fun i ↦ k ≤ i.val),
        (posSemidef_conjTranspose_mul_self L).isHermitian.eigenvalues₀ i ≤
      (((L - Z)ᴴ * (L - Z)).trace).re := by
  have hc := normSq_trace_conjTranspose_mul_le_kyFanNorm_mul_trace Lᴴ Zᴴ
    ((rank_conjTranspose Z).le.trans hr)
  simp only [conjTranspose_conjTranspose, trace_mul_comm L Zᴴ, trace_mul_comm Z Zᴴ] at hc
  have hL := posSemidef_conjTranspose_mul_self L
  have hZ := (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self Z).trace_nonneg).1
  have hbound : 2 * ‖(Zᴴ * L).trace‖ ≤ hL.isHermitian.kyFanNorm k + (Zᴴ * Z).trace.re := by
    nlinarith [hL.kyFanNorm_nonneg k, sq_nonneg (hL.isHermitian.kyFanNorm k - (Zᴴ * Z).trace.re)]
  have heq : (Lᴴ * Z).trace.re = (Zᴴ * L).trace.re := by
    simpa using congrArg Complex.re (trace_conjTranspose (Zᴴ * L))
  rw [hL.isHermitian.sum_eigenvalues₀_filter_le, conjTranspose_sub, sub_mul, mul_sub,
    mul_sub, trace_sub, trace_sub, trace_sub, Complex.sub_re, Complex.sub_re, Complex.sub_re, heq]
  linarith [Complex.re_le_norm (Zᴴ * L).trace]

/-- Geometrically improving Frobenius approximations imply a small positive
Schatten moment. The approximants may be chosen independently at each scale. -/
theorem sum_singularValues_rpow_le_of_approximations
    {L : Matrix (Fin d) (Fin d) ℂ} (ht : (Lᴴ * L).trace.re ≤ 1) {D : ℕ} (hD : 2 ≤ D)
    {δ p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hu : ((D : ℝ) ^ 2) ^ (1 - p) * δ ^ p < 1)
    (happrox : ∀ n : ℕ, ∃ Z : Matrix (Fin d) (Fin d) ℂ,
      Z.rank ≤ D ^ (2 * (n + 1)) ∧ ((L - Z)ᴴ * (L - Z)).trace.re ≤ δ ^ (n + 1)) :
    ∑ i, L.singularValues i ^ (2 * p) ≤
      ((D : ℝ) ^ 2) ^ (1 - p) / (1 - ((D : ℝ) ^ 2) ^ (1 - p) * δ ^ p) := by
  have hL := posSemidef_conjTranspose_mul_self L
  let f := hL.isHermitian.eigenvalues₀
  have hf : ∀ a, 0 ≤ f a := by
    intro a
    have h := hL.eigenvalues_nonneg ((Fintype.equivOfCardEq (Fintype.card_fin _)) a)
    unfold Matrix.IsHermitian.eigenvalues at h
    simpa [f] using h
  have hsum : ∑ i, f i ≤ 1 := by
    have h := hL.isHermitian.sum_eigenvalues₀_filter_le 0
    simp only [zero_le, filter_true, IsHermitian.kyFanNorm_zero, sub_zero] at h
    exact h.le.trans ht
  have htail : ∀ n : ℕ, ∑ i ∈ univ.filter (fun i ↦ D ^ 2 * D ^ (2 * n) ≤ i.val),
      f i ≤ δ ^ (n + 1) := by
    intro n
    obtain ⟨Z, hr, he⟩ := happrox n
    rw [← pow_add, show 2 + 2 * n = 2 * (n + 1) by omega]
    exact (sum_tail_le_trace_error L Z hr).trans he
  calc
    _ = ∑ i, hL.isHermitian.eigenvalues i ^ p := by
      refine sum_congr rfl fun i _ ↦ ?_
      unfold singularValues
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (hL.eigenvalues_nonneg i),
        show (1 / 2 : ℝ) * (2 * p) = p by ring]
    _ = ∑ i, f i ^ p := Equiv.sum_comp _ (fun i ↦ f i ^ p)
    _ ≤ _ := by
      have h := Entropy.sum_rpow_le_of_geometric_tails f hf hsum
        (show 1 ≤ D ^ 2 by exact one_le_pow₀ (by omega)) hD hp hp' hu htail
      simpa only [Nat.cast_pow] using h

private theorem entropy_le_log_moment {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hs : ∑ i, f i = 1) {p Z : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hZ : 0 < Z) (hm : ∑ i, f i ^ p ≤ Z) :
    ∑ i, Real.negMulLog (f i) ≤ Real.log Z / (1 - p) := by
  have haux (x : ℝ) (hx : 0 ≤ x) :
      Real.negMulLog x * (1 - p) ≤ x * Real.log Z + x ^ p / Z - x := by
    rcases hx.eq_or_lt with he | hx
    · simp [← he, Real.zero_rpow hp.ne']
    have h := Real.log_le_sub_one_of_pos (show 0 < x ^ p / (x * Z) by positivity)
    rw [Real.log_div (by positivity) (by positivity), Real.log_rpow hx, Real.log_mul hx.ne' hZ.ne']
      at h
    rw [Real.negMulLog_def]
    field_simp at h ⊢
    linarith
  rw [le_div_iff₀ (by linarith : 0 < 1 - p), sum_mul]
  refine (sum_le_sum (fun i _ ↦ haux (f i) (hf i))).trans ?_
  rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← sum_div, hs]
  linarith [(div_le_one hZ).mpr hm]

/-- If `A * B` is a density matrix while `B * A` is approximable, its entropy
is bounded without a factor depending on the ambient dimension. -/
private theorem entropy_le_of_cyclic_approximations_fin
    {A B : Matrix (Fin d) (Fin d) ℂ} (h : (A * B).PosSemidef) (ht : (A * B).trace = 1)
    (hs : ((B * A)ᴴ * (B * A)).trace.re ≤ 1) {D : ℕ} (hD : 2 ≤ D)
    {δ p : ℝ} (hp : 0 < p) (hp' : 2 * p < 1)
    (hu : ((D : ℝ) ^ 2) ^ (1 - p) * δ ^ p < 1)
    (happrox : ∀ n : ℕ, ∃ Z : Matrix (Fin d) (Fin d) ℂ, Z.rank ≤ D ^ (2 * (n + 1)) ∧
      (((B * A) - Z)ᴴ * ((B * A) - Z)).trace.re ≤ δ ^ (n + 1)) :
    vonNeumannEntropy (A * B) h.isHermitian ≤
      Real.log (((D : ℝ) ^ 2) ^ (1 - p) / (1 - ((D : ℝ) ^ 2) ^ (1 - p) * δ ^ p)) /
        (1 - 2 * p) := by
  have hm := (sum_eigenvalues_rpow_le_cyclic h (show 0 ≤ 2 * p by positivity)).trans
    (sum_singularValues_rpow_le_of_approximations hs hD hp (by linarith) hu happrox)
  have he : ∑ i, h.isHermitian.eigenvalues i = 1 := by
    have he := congrArg RCLike.re h.isHermitian.trace_eq_sum_eigenvalues
    rw [ht] at he
    simpa using he.symm
  have hd : 0 < D := by omega
  exact entropy_le_log_moment _ h.eigenvalues_nonneg he (by positivity) hp'
    (div_pos (by positivity) (sub_pos.mpr hu)) hm

/-- Change a matrix description without carrying its Hermitian proof through a rewrite. -/
theorem entropy_congr {ι : Type*} [Fintype ι] [DecidableEq ι] {M N : Matrix ι ι ℂ}
    {hM : M.IsHermitian} {hN : N.IsHermitian} (e : M = N) :
    vonNeumannEntropy M hM = vonNeumannEntropy N hN := by
  subst N
  rfl

/-- Cyclic entropy estimate in arbitrary finite bases. `A * B` is the state,
`B * A` is its approximable representative, and `δ` bounds the squared error
per scale. Only the squared Frobenius norm is required of the representative. -/
theorem entropy_le_of_cyclic_approximations
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ}
    (h : (A * B).PosSemidef) (ht : (A * B).trace = 1)
    (hs : ((B * A)ᴴ * (B * A)).trace.re ≤ 1) {D : ℕ} (hD : 2 ≤ D)
    {δ p : ℝ} (hp : 0 < p) (hp' : 2 * p < 1)
    (hu : ((D : ℝ) ^ 2) ^ (1 - p) * δ ^ p < 1)
    (happrox : ∀ n : ℕ, ∃ Z : Matrix ι ι ℂ, Z.rank ≤ D ^ (2 * (n + 1)) ∧
      (((B * A) - Z)ᴴ * ((B * A) - Z)).trace.re ≤ δ ^ (n + 1)) :
    vonNeumannEntropy (A * B) h.isHermitian ≤
      Real.log (((D : ℝ) ^ 2) ^ (1 - p) / (1 - ((D : ℝ) ^ 2) ^ (1 - p) * δ ^ p)) /
        (1 - 2 * p) := by
  let e := (Fintype.equivFin ι).symm
  have he : (A.submatrix e e * B.submatrix e e).PosSemidef := by
    rw [submatrix_mul_equiv]
    exact h.submatrix e
  have heq : vonNeumannEntropy _ he.isHermitian = vonNeumannEntropy _ h.isHermitian := by
    exact (entropy_congr (submatrix_mul_equiv A B e e e)).trans
      (vonNeumannEntropy_submatrix_equiv e _ h.isHermitian)
  rw [← heq]
  refine entropy_le_of_cyclic_approximations_fin he ?_ ?_ hD hp hp' hu ?_
  · rw [submatrix_mul_equiv, trace_submatrix_equiv, ht]
  · rwa [submatrix_mul_equiv, conjTranspose_submatrix, submatrix_mul_equiv,
      trace_submatrix_equiv]
  · intro n
    obtain ⟨Z, hr, herr⟩ := happrox n
    refine ⟨Z.submatrix e e, (rank_submatrix Z e e).le.trans hr, ?_⟩
    rw [submatrix_mul_equiv]
    have hsub : (B * A).submatrix e e - Z.submatrix e e = (B * A - Z).submatrix e e := rfl
    rwa [hsub, conjTranspose_submatrix, submatrix_mul_equiv, trace_submatrix_equiv]

end TNLean.MPS.AreaLaw.MixedProjector
