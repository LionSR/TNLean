/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.SimpleMPO.SimpleScaling
public import TNLean.MPS.FundamentalTheorem.Arbitrary.Proportional
public import TNLean.MPS.FundamentalTheorem.Arbitrary.WeightedStates
public import TNLean.MPS.FundamentalTheorem.Compression.IrreducibleTensor
public import TNLean.MPS.Transfer.Irreducible.PerronGauge
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import QICLean.Kraus.IrreducibleAction
import TNLean.Algebra.TracePowers
import TNLean.MPS.Operator.PairAlphabet

/-!
# The canonical gauge of an operator tensor of bounded growth

Let `A` be an admissible operator tensor with on-site dimension `d` whose operators have squared
entries that sum to at most `K d ^ L`, as is the case for operators of bounded norm. In the
left-canonical gauge `∑_p (B^p)† B^p = 1`, with `B = c X A X⁻¹`, the transfer matrix has the
eigenvalue one. The traces of its powers are `|c| ^ (2L) ∑_{σ,τ} |O_L(A)_{στ}|²`, and an eigenvalue
is bounded by the growth of the traces of the powers, so `|c|² d ≥ 1`.

## Main results

* `Matrix.norm_le_of_forall_norm_trace_pow_le`.
* `MPOTensor.exists_leftCanonical_gauge`.
-/

@[expose] public section

namespace Matrix

open Polynomial Filter

/-- The trace of a polynomial in a matrix is the sum of its values at the eigenvalues. -/
theorem trace_aeval_eq_sum_roots_charpoly {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (p : ℂ[X]) :
    (aeval M p).trace = (M.charpoly.roots.map fun x => p.eval x).sum := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, Multiset.sum_map_add]
  | monomial k a =>
    simp [aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.trace_pow_eq_sum_roots_charpoly,
      Multiset.sum_map_mul_left]

/-- **Isolating one eigenvalue.** For a matrix `M` and a number `μ` there is a polynomial `g` that
vanishes at every eigenvalue other than `μ`, so that `tr (M ^ L g(M))` is `μ ^ L` times the
multiplicity of `μ` in `M`. -/
theorem exists_isolating_polynomial {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) :
    ∃ g : ℂ[X], ∀ L, ∑ j ∈ Finset.range (g.natDegree + 1), g.coeff j * (M ^ (L + j)).trace =
      M.charpoly.rootMultiplicity μ * μ ^ L := by
  classical
  let s : Finset ℂ := insert μ M.charpoly.roots.toFinset
  have hs : Set.InjOn (id : ℂ → ℂ) s := Function.injective_id.injOn
  refine ⟨Lagrange.basis s id μ, fun L => ?_⟩
  set g := Lagrange.basis s id μ
  have hg : ∑ j ∈ Finset.range (g.natDegree + 1), g.coeff j * (M ^ (L + j)).trace =
      (aeval M (X ^ L * g)).trace := by
    conv_rhs => rw [map_mul, map_pow, aeval_X, aeval_eq_sum_range, Finset.mul_sum, trace_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Matrix.mul_smul, trace_smul, pow_add, smul_eq_mul]
  rw [hg, trace_aeval_eq_sum_roots_charpoly, Finset.sum_multiset_map_count,
    ← count_roots]
  have h0 : ∀ x ∈ M.charpoly.roots.toFinset, x ≠ μ →
      M.charpoly.roots.count x • (X ^ L * g).eval x = 0 := fun x hx hne => by
    have : g.eval x = 0 :=
      Lagrange.eval_basis_of_ne (v := id) hne.symm (Finset.mem_insert_of_mem hx)
    simp [this]
  by_cases hμ : μ ∈ M.charpoly.roots.toFinset
  · rw [Finset.sum_eq_single_of_mem μ hμ h0]
    have : g.eval μ = 1 := Lagrange.eval_basis_self hs (Finset.mem_insert_self _ _)
    simp [this]
  · rw [Finset.sum_eq_zero fun x hx => h0 x hx fun h => hμ (h ▸ hx),
      Multiset.count_eq_zero.2 (by simpa using hμ)]
    simp

/-- If `|tr M ^ L| ≤ C R ^ L` at every positive length, every eigenvalue of `M` has modulus at most
`R`. -/
theorem norm_le_of_forall_norm_trace_pow_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} {C R : ℝ}
    (hR : 0 < R) (h : ∀ L, 0 < L → ‖(M ^ L).trace‖ ≤ C * R ^ L) {μ : ℂ}
    (hμ : μ ∈ M.charpoly.roots) : ‖μ‖ ≤ R := by
  obtain ⟨g, hg⟩ := exists_isolating_polynomial M μ
  set C' := ∑ j ∈ Finset.range (g.natDegree + 1), ‖g.coeff j‖ * (C * R ^ j)
  have hm : (1 : ℝ) ≤ M.charpoly.rootMultiplicity μ := by
    rw [← count_roots]
    exact_mod_cast Multiset.one_le_count_iff_mem.2 hμ
  have hbound : ∀ L : ℕ, 0 < L → (‖μ‖ / R) ^ L ≤ C' := fun L hL => by
    rw [div_pow, div_le_iff₀ (by positivity)]
    calc ‖μ‖ ^ L ≤ M.charpoly.rootMultiplicity μ * ‖μ‖ ^ L :=
          le_mul_of_one_le_left (by positivity) hm
      _ = ‖∑ j ∈ Finset.range (g.natDegree + 1), g.coeff j * (M ^ (L + j)).trace‖ := by
          rw [hg L]; simp
      _ ≤ ∑ j ∈ Finset.range (g.natDegree + 1), ‖g.coeff j‖ * (C * R ^ (L + j)) :=
          (norm_sum_le _ _).trans <| Finset.sum_le_sum fun j _ => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (h _ (by lia)) (norm_nonneg _)
      _ = C' * R ^ L := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by ring
  by_contra! hlt
  have hone : 1 < ‖μ‖ / R := (one_lt_div hR).2 hlt
  obtain ⟨L, hL⟩ :=
    ((tendsto_pow_atTop_atTop_of_one_lt hone).eventually_gt_atTop C').exists_forall_of_atTop
  exact absurd (hbound (L + 1) L.succ_pos) (not_le.2 (hL (L + 1) (Nat.le_succ L)))

end Matrix

namespace MPOTensor

open MPTensor MPSTensor

open scoped Matrix Kronecker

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

end MPOTensor
