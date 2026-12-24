/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Trace

/-!
# The regular representation of a fusion algebra and its Casimir element

Let `Λ_a` be the matrices of left multiplication by the labels `a` of a fusion algebra on the
algebra itself, `Λ_a b = ∑_c n_{ab}^c c`, where the constants `n_{ab}^c` may carry phases. Assume
that the coefficient of the unit is a trace and that the span of the `Λ_a` is closed under
adjoints. The *Casimir element* `Z = ∑_a Λ_a Λ_a†` satisfies `tr M = (M Z)_{ee}` for every `M` in
the span. For a spectral projection `P = ∑_a x_a Λ_a` of `Z` at the eigenvalue `f` this gives
`tr P = f x_e`: the coefficient of the unit in `P` is the rank of `P` divided by `f`.

In any representation of the algebra, `P` acts as an idempotent, so `∑_a x_a tr Q_a` is a natural
number.

## Main definitions

* `MPOTensor.IsRegularFamily`, `MPOTensor.casimir`, `MPOTensor.casimirProjection`.

## Main results

* `MPOTensor.IsRegularFamily.trace_eq_mul_casimir_apply`.
* `MPOTensor.IsRegularFamily.trace_casimirProjection`.
* `MPOTensor.IsRegularFamily.exists_nat_eq_sum_trace`.
-/

@[expose] public section

open Polynomial

open scoped Matrix

namespace MPOTensor

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Left multiplication matrices of a fusion algebra with trace and adjoint.** The matrix `Λ_a`
has the coefficient of `c` in `a × b` as its entry `(c, b)`. The label `e` is the unit, the span of
the matrices is closed under multiplication and adjoints, and the coefficient of `e` is a trace. -/
structure IsRegularFamily (Λ : ι → Matrix ι ι ℂ) (e : ι) (dual : ι → ι) (u : ι → ℂ) : Prop where
  /-- `a × e = a` -/
  apply_unit : ∀ a c, Λ a c e = if c = a then 1 else 0
  /-- `e × b = b` -/
  unit : Λ e = 1
  /-- associativity -/
  mul : ∀ a b, Λ a * Λ b = ∑ c, Λ a c b • Λ c
  /-- the adjoint of `a` is a multiple of `a*` -/
  conjTranspose : ∀ a, (Λ a)ᴴ = u a • Λ (dual a)
  /-- the coefficient of the unit in `a × b` and `b × a` agree -/
  unit_comm : ∀ a b, Λ a e b = Λ b e a

/-- The Casimir element `∑_a Λ_a Λ_a†`. -/
def casimir (Λ : ι → Matrix ι ι ℂ) : Matrix ι ι ℂ := ∑ a, Λ a * (Λ a)ᴴ

omit [DecidableEq ι] in
theorem isHermitian_casimir (Λ : ι → Matrix ι ι ℂ) : (casimir Λ).IsHermitian := by
  simp [Matrix.IsHermitian, casimir, Matrix.conjTranspose_sum]

/-- The eigenvalues of the Casimir element. -/
noncomputable def casimirNodes (Λ : ι → Matrix ι ι ℂ) : Finset ℂ :=
  (casimir Λ).charpoly.roots.toFinset

/-- The spectral projection of the Casimir element at the eigenvalue `f`: the interpolation
polynomial that is `1` at `f` and `0` at the other eigenvalues, evaluated at the Casimir
element. -/
noncomputable def casimirProjection (Λ : ι → Matrix ι ι ℂ) (f : ℂ) : Matrix ι ι ℂ :=
  aeval (casimir Λ) (Lagrange.basis (casimirNodes Λ) id f)

/-- The trace of an idempotent matrix is a natural number. -/
theorem exists_nat_eq_trace_of_isIdempotentElem {H : Type*} [Fintype H]
    {P : Matrix H H ℂ} (hP : P * P = P) : ∃ k : ℕ, P.trace = k := by
  have h : IsIdempotentElem P.mulVecLin := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, hP]
  exact ⟨_, by
    rw [← Matrix.trace_mulVecLin_eq]
    exact ((LinearMap.isProj_range_iff_isIdempotentElem _).2 h).trace⟩

namespace IsRegularFamily

variable {Λ : ι → Matrix ι ι ℂ} {e : ι} {dual : ι → ι} {u : ι → ℂ}

/-- The span of the left multiplication matrices, a subalgebra. A member is determined by its
column at the unit. -/
def subalgebra (h : IsRegularFamily Λ e dual u) : Subalgebra ℂ (Matrix ι ι ℂ) where
  carrier := {M | M = ∑ a, M a e • Λ a}
  mul_mem' {M N} hM hN := by
    simp only [Set.mem_ofPred_eq] at hM hN ⊢
    conv_lhs => rw [hM, hN, Finset.sum_mul_sum]
    simp only [Matrix.smul_mul, Matrix.mul_smul, h.mul, Finset.smul_sum]
    have key : ∀ c, (M * N) c e = ∑ a, ∑ b, M a e * (N b e * Λ a c b) := fun c => by
      rw [Matrix.mul_apply, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      conv_lhs => rw [hM]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by ring
    simp only [key, Finset.sum_smul, smul_smul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by
      rw [← mul_assoc, ← mul_assoc, mul_comm (N b e)]
  add_mem' {M N} hM hN := by
    simp only [Set.mem_ofPred_eq] at hM hN ⊢
    conv_lhs => rw [hM, hN]
    simp [add_smul, Finset.sum_add_distrib]
  algebraMap_mem' r := by
    simp [h.unit, Algebra.algebraMap_eq_smul_one, Matrix.one_apply,
      ite_smul]

theorem mem_subalgebra (h : IsRegularFamily Λ e dual u) {M : Matrix ι ι ℂ} :
    M ∈ h.subalgebra ↔ M = ∑ a, M a e • Λ a := Iff.rfl

theorem apply_mem (h : IsRegularFamily Λ e dual u) (a : ι) : Λ a ∈ h.subalgebra := by
  simp [h.mem_subalgebra, h.apply_unit, ite_smul]

theorem conjTranspose_apply_mem (h : IsRegularFamily Λ e dual u) (a : ι) :
    (Λ a)ᴴ ∈ h.subalgebra :=
  h.conjTranspose a ▸ h.subalgebra.smul_mem (h.apply_mem _) _

theorem casimir_mem (h : IsRegularFamily Λ e dual u) : casimir Λ ∈ h.subalgebra :=
  h.subalgebra.sum_mem fun a _ => h.subalgebra.mul_mem (h.apply_mem a) (h.conjTranspose_apply_mem a)

/-- The coefficient of the unit is a trace on the algebra. -/
theorem mul_apply_unit_comm (h : IsRegularFamily Λ e dual u) {M N : Matrix ι ι ℂ}
    (hM : M ∈ h.subalgebra) (hN : N ∈ h.subalgebra) : (M * N) e e = (N * M) e e := by
  have key : ∀ {M N : Matrix ι ι ℂ}, M ∈ h.subalgebra →
      (M * N) e e = ∑ a, ∑ b, M a e * (N b e * Λ a e b) := fun {M N} hM => by
    rw [Matrix.mul_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    conv_lhs => rw [h.mem_subalgebra.1 hM]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [key hM, key hN, Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
    rw [h.unit_comm]; ring

/-- **The trace in terms of the Casimir element**: `tr M = (M Z)_{ee}` for `M` in the algebra. -/
theorem trace_eq_mul_casimir_apply (h : IsRegularFamily Λ e dual u) {M : Matrix ι ι ℂ}
    (hM : M ∈ h.subalgebra) : M.trace = (M * casimir Λ) e e := by
  rw [casimir, Finset.mul_sum, Matrix.sum_apply, Matrix.trace]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Matrix.mul_assoc, h.mul_apply_unit_comm (h.subalgebra.mul_mem hM (h.apply_mem a))
    (h.conjTranspose_apply_mem a)]
  simp [Matrix.mul_apply, h.apply_unit, Matrix.diag_apply]

/-- A representation of the fusion algebra sends an idempotent `P = ∑_a x_a Λ_a` to an idempotent,
so `∑_a x_a tr Q_a` is a natural number. -/
theorem exists_nat_eq_sum_trace (h : IsRegularFamily Λ e dual u) {H : Type*} [Fintype H]
    {Q : ι → Matrix H H ℂ} (hQ : ∀ a b, Q a * Q b = ∑ c, Λ a c b • Q c)
    {P : Matrix ι ι ℂ} (hP : P ∈ h.subalgebra) (hPP : P * P = P) :
    ∃ k : ℕ, ∑ a, P a e * (Q a).trace = k := by
  obtain ⟨k, hk⟩ := exists_nat_eq_trace_of_isIdempotentElem (P := ∑ a, P a e • Q a) (by
    have key : ∀ c, P c e = ∑ a, ∑ b, P a e * (P b e * Λ a c b) := fun c => by
      conv_lhs => rw [← hPP]
      rw [Matrix.mul_apply, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [show P c b = ∑ a, P a e * Λ a c b by
        conv_lhs => rw [h.mem_subalgebra.1 hP]
        simp [Matrix.sum_apply], Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [Finset.sum_mul_sum]
    simp only [Matrix.smul_mul, Matrix.mul_smul, hQ, Finset.smul_sum]
    conv_rhs => enter [2, c]; rw [key c, Finset.sum_smul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Finset.sum_smul, smul_smul]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by
      rw [← mul_assoc, ← mul_assoc, mul_comm (P b e)])
  exact ⟨k, by simpa [Matrix.trace_sum] using hk⟩

end IsRegularFamily

/-! ### Spectral projections -/

section Projection

variable {Λ : ι → Matrix ι ι ℂ} {f : ℂ}

theorem mem_casimirNodes : f ∈ casimirNodes Λ ↔ (casimir Λ).charpoly.IsRoot f := by
  simp [casimirNodes, (casimir Λ).charpoly_monic.ne_zero]

/-- The eigenvalues of the Casimir element are real. -/
theorem star_eq_of_mem_casimirNodes (hf : f ∈ casimirNodes Λ) : star f = f := by
  rw [casimirNodes, (isHermitian_casimir Λ).roots_charpoly_eq_eigenvalues] at hf
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_toFinset.1 hf)
  simp

/-- Polynomials that agree at the eigenvalues of the Casimir element agree at the element. -/
theorem aeval_casimir_eq_of_eval_eq {p q : ℂ[X]}
    (h : ∀ x ∈ casimirNodes Λ, p.eval x = q.eval x) :
    aeval (casimir Λ) p = aeval (casimir Λ) q := by
  have hH := isHermitian_casimir Λ
  have hv : ∀ r : ℂ[X], aeval (casimir Λ) r = Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary
      (Matrix.diagonal fun i => r.eval (hH.eigenvalues i : ℂ)) := fun r => by
    have hd : aeval (Matrix.diagonal fun i => (hH.eigenvalues i : ℂ)) r =
        Matrix.diagonal fun i => r.eval (hH.eigenvalues i : ℂ) := by
      induction r using Polynomial.induction_on' with
      | add r s hr hs => simp [hr, hs]
      | monomial k a =>
        simp [aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.diagonal_pow,
          ← Matrix.diagonal_smul, Pi.smul_def, Pi.pow_def]
    conv_lhs => rw [hH.spectral_theorem]
    rw [← hd]
    exact aeval_algHom_apply (Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary) _ r
  rw [hv, hv]
  congr 2
  exact funext fun i => h _ (mem_casimirNodes.2 (by
    rw [← mem_roots (casimir Λ).charpoly_monic.ne_zero, hH.roots_charpoly_eq_eigenvalues]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)))

/-- The values of the interpolation polynomial of an eigenvalue. -/
theorem eval_basis {x : ℂ} (hx : x ∈ casimirNodes Λ) :
    (Lagrange.basis (casimirNodes Λ) id f).eval x = if x = f then 1 else 0 := by
  split_ifs with h
  · exact h ▸ Lagrange.eval_basis_self (v := (id : ℂ → ℂ)) Function.injective_id.injOn (h ▸ hx)
  · exact Lagrange.eval_basis_of_ne (v := (id : ℂ → ℂ)) (Ne.symm h) hx

theorem casimirProjection_mul_self :
    casimirProjection Λ f * casimirProjection Λ f = casimirProjection Λ f := by
  rw [casimirProjection, ← map_mul]
  exact aeval_casimir_eq_of_eval_eq fun x hx => by simp [eval_basis hx]

theorem casimirProjection_mul_casimir :
    casimirProjection Λ f * casimir Λ = f • casimirProjection Λ f := by
  have h := aeval_casimir_eq_of_eval_eq (Λ := Λ) (p := Lagrange.basis (casimirNodes Λ) id f * X)
    (q := f • Lagrange.basis (casimirNodes Λ) id f) fun x hx => by
      simp only [eval_mul, eval_basis hx, eval_smul]
      split_ifs with h <;> simp [h]
  rwa [map_mul, aeval_X, map_smul] at h

theorem casimirProjection_ne_zero (hf : f ∈ casimirNodes Λ) : casimirProjection Λ f ≠ 0 := by
  intro h0
  have hspec : f ∈ spectrum ℂ (casimir Λ) :=
    Matrix.mem_spectrum_iff_isRoot_charpoly.2 (mem_casimirNodes.1 hf)
  have h1 := spectrum.subset_polynomial_aeval (casimir Λ) (Lagrange.basis (casimirNodes Λ) id f)
    ⟨f, hspec, rfl⟩
  rw [← casimirProjection, h0] at h1
  simp only [eval_basis hf, ite_true, spectrum.mem_iff] at h1
  simp at h1

/-- The trace of the spectral projection at an eigenvalue is a positive integer. -/
theorem exists_nat_eq_trace_casimirProjection (hf : f ∈ casimirNodes Λ) :
    ∃ k : ℕ, k ≠ 0 ∧ (casimirProjection Λ f).trace = k := by
  obtain ⟨k, hk⟩ := exists_nat_eq_trace_of_isIdempotentElem (casimirProjection_mul_self (Λ := Λ))
  refine ⟨k, ?_, hk⟩
  rintro rfl
  have h : IsIdempotentElem (casimirProjection Λ f).mulVecLin := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul,
      casimirProjection_mul_self]
  have h0 := (LinearMap.IsIdempotentElem.trace_eq_zero_iff h).1 (by
    rw [Matrix.trace_mulVecLin_eq, hk, Nat.cast_zero])
  exact casimirProjection_ne_zero hf (Matrix.ext_of_mulVec_single fun i => by
    simpa using LinearMap.congr_fun h0 (Pi.single i 1))

/-- The spectral projection is Hermitian. -/
theorem isHermitian_casimirProjection (hf : f ∈ casimirNodes Λ) :
    (casimirProjection Λ f).IsHermitian := by
  have key : ∀ y ∈ casimirNodes Λ, (aeval (casimir Λ) (Lagrange.basisDivisor f y))ᴴ =
      aeval (casimir Λ) (Lagrange.basisDivisor f y) := fun y hy => by
    simp [Lagrange.basisDivisor, Algebra.algebraMap_eq_smul_one, Matrix.conjTranspose_smul,
      (isHermitian_casimir Λ).eq, star_eq_of_mem_casimirNodes hf, star_eq_of_mem_casimirNodes hy]
  rw [Matrix.IsHermitian, casimirProjection, Lagrange.basis]
  have hmem : ∀ t : Finset ℂ, t ⊆ casimirNodes Λ →
      (aeval (casimir Λ) (∏ j ∈ t, Lagrange.basisDivisor (id f) (id j)))ᴴ =
        aeval (casimir Λ) (∏ j ∈ t, Lagrange.basisDivisor (id f) (id j)) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert j t hj ih =>
      intro ht
      rw [Finset.prod_insert hj, map_mul, Matrix.conjTranspose_mul,
        ih ((Finset.subset_insert _ _).trans ht), id, id,
        key j (ht (Finset.mem_insert_self _ _)), ← map_mul, ← map_mul, mul_comm]
  exact hmem _ (Finset.erase_subset _ _)

/-- The entries of a Hermitian idempotent have modulus at most one. -/
theorem norm_casimirProjection_apply_le_one (hf : f ∈ casimirNodes Λ) (a b : ι) :
    ‖casimirProjection Λ f a b‖ ≤ 1 := by
  set P := casimirProjection Λ f
  have hP : P * P = P := casimirProjection_mul_self
  have hH : ∀ x y, star (P y x) = P x y := fun x y =>
    congrFun (congrFun (isHermitian_casimirProjection hf) x) y
  have hbb : P b b = ((∑ x, ‖P x b‖ ^ 2 : ℝ) : ℂ) := by
    conv_lhs => rw [← hP, Matrix.mul_apply]
    push_cast
    exact Finset.sum_congr rfl fun x _ => by
      rw [← hH b x, ← Complex.conj_mul']; rfl
  have h1 : ‖P b b‖ = ∑ x, ‖P x b‖ ^ 2 := by
    rw [hbb, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hle : ∀ x, ‖P x b‖ ^ 2 ≤ ‖P b b‖ := fun x => h1 ▸
    Finset.single_le_sum (f := fun x => ‖P x b‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ x)
  have hbb1 : ‖P b b‖ ≤ 1 := by
    have := hle b
    nlinarith [norm_nonneg (P b b)]
  have := hle a
  nlinarith [norm_nonneg (P a b)]

theorem IsRegularFamily.casimirProjection_mem {e : ι} {dual : ι → ι} {u : ι → ℂ}
    (h : IsRegularFamily Λ e dual u) (f : ℂ) : casimirProjection Λ f ∈ h.subalgebra := by
  have := (aeval (⟨casimir Λ, h.casimir_mem⟩ : h.subalgebra)
    (Lagrange.basis (casimirNodes Λ) id f)).property
  rwa [← Subalgebra.val_apply, ← Polynomial.aeval_algHom_apply] at this

/-- **Rank of a spectral projection**: `tr P = f P_{ee}`. -/
theorem IsRegularFamily.trace_casimirProjection {e : ι} {dual : ι → ι} {u : ι → ℂ}
    (h : IsRegularFamily Λ e dual u) :
    (casimirProjection Λ f).trace = f * casimirProjection Λ f e e := by
  rw [h.trace_eq_mul_casimir_apply (h.casimirProjection_mem f), casimirProjection_mul_casimir]
  rfl

end Projection

end MPOTensor
