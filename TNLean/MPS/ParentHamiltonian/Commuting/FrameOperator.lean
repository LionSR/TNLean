/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.ParentHamiltonian.Commuting.LocalSupportTransport
import TNLean.MPS.ParentHamiltonian.Commuting.OverlapReduction
import QICLean.Algebra.Combinatorics.FinSumPermutation
import QICLean.Algebra.Combinatorics.TupleEquiv

/-!
# The frame operator of the local ground space

For an MPS tensor \(A\) the local ground space \(G_n(A)\) on \(n\) sites is the range of the
boundary parametrization \(\Gamma_n(X)(\sigma) = \operatorname{tr}[A^\sigma X]\). Its adjoint
for the Hilbert--Schmidt inner product is
\(\Gamma_n^\dagger \psi = \sum_\tau \psi(\tau) (A^\tau)^\dagger\), and the operator
\(\Gamma_n \Gamma_n^\dagger\) on the \(n\)-site space has the matrix
\(\operatorname{tr}[A^\sigma (A^\tau)^\dagger]\). This operator is Hermitian for every tensor.
When \(\Gamma_n \Gamma_n^\dagger \Gamma_n = c \Gamma_n\) for a positive \(c\), it is \(c\) times
the orthogonal projector onto \(G_n(A)\), so the parent interaction is
\(1 - c^{-1} \Gamma_n \Gamma_n^\dagger\).

On three sites, if the two lifts of \(\Gamma_2 \Gamma_2^\dagger\) to the overlapping pairs of
sites multiply in either order to the same multiple of \(\Gamma_3 \Gamma_3^\dagger\), then the
translated two-site parent terms commute on every ring of at least three sites.

These are the steps of the proofs of Lemma 6.11 and Theorem 6.12 of Schuch, Cirac, and
Pérez-García (arXiv:1001.3807, `Papers/1001.3807/paper_v3.tex` lines 2098–2153) that do not use
\(G\)-isometry; the \(G\)-isometric input is supplied in
`TNLean.PEPS.ParentHamiltonian.GInjective.GIsometricParentHamiltonian`.

## Main definitions

* `MPSTensor.groundSpaceMapAdjoint A n`: the map
  \(\psi \mapsto \sum_\tau \psi(\tau) (A^\tau)^\dagger\).
* `MPSTensor.groundSpaceFrame A n`: the operator \(\Gamma_n \Gamma_n^\dagger\).

## Main results

* `MPSTensor.groundSpaceFrame_isHermitian`: the matrix of \(\Gamma_n \Gamma_n^\dagger\) is
  Hermitian.
* `MPSTensor.parentInteraction_eq_one_sub_smul_groundSpaceFrame`: if
  \(\Gamma_n \Gamma_n^\dagger \Gamma_n = c \Gamma_n\) with \(c > 0\), then the parent
  interaction is \(1 - c^{-1} \Gamma_n \Gamma_n^\dagger\).
* `MPSTensor.isNNCPH_of_pairLift_groundSpaceFrame`: commutation of the two-site parent terms
  on every ring of at least three sites from the three-site identities.

## References

- [arXiv:1001.3807](https://arxiv.org/abs/1001.3807) -- N. Schuch, J. I. Cirac,
  D. Pérez-García, *PEPS as ground states: degeneracy and topology*
-/

open scoped Matrix

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

section Sums

variable {M : Type*} [AddCommMonoid M]

omit [DecidableEq α] in
/-- A sum over two-site configurations is a double sum over the two letters. -/
theorem sum_cfg_two (f : (Fin 2 → α) → M) : ∑ σ, f σ = ∑ a, ∑ b, f ![a, b] := by
  rw [← (finTwoArrowEquiv α).symm.sum_comp, Fintype.sum_prod_type]
  rfl

omit [DecidableEq α] in
/-- A sum over three-site configurations is a triple sum over the three letters. -/
theorem sum_cfg_three (f : (Fin 3 → α) → M) : ∑ σ, f σ = ∑ a, ∑ b, ∑ c, f ![a, b, c] := by
  classical
  rw [← (Fin.consEquiv fun _ : Fin 3 => α).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_cfg_two]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  congr 1

end Sums

/-- The adjoint of the boundary parametrization \(\Gamma_n\) for the Hilbert--Schmidt inner product:
\(\psi \mapsto \sum_\tau \psi(\tau) (A^\tau)^\dagger\). -/
noncomputable def groundSpaceMapAdjoint (A : MPTensor α (Fin D)) (n : ℕ) :
    NSiteSpace α n →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ :=
  ∑ τ : (Fin n → α), (LinearMap.proj τ).smulRight (Kraus.evalWord A (List.ofFn τ))ᴴ

omit [DecidableEq α] in
theorem groundSpaceMapAdjoint_apply (A : MPTensor α (Fin D)) (n : ℕ) (ψ : NSiteSpace α n) :
    groundSpaceMapAdjoint A n ψ = ∑ τ, ψ τ • (Kraus.evalWord A (List.ofFn τ))ᴴ := by
  simp [groundSpaceMapAdjoint]

/-- The operator \(\Gamma_n \Gamma_n^\dagger\) on the \(n\)-site space, with matrix
\(\operatorname{tr}[A^\sigma (A^\tau)^\dagger]\). For \(n = 2\) it is the operator of
arXiv:1001.3807, equation "eq:iso:ham-proj-from-A" (`Papers/1001.3807/paper_v3.tex`
lines 2103–2107, figure `figs4/ham-proj-from-A.pdf`), in which the tensors \(A^\dagger\) are
the adjoint matrices. -/
noncomputable def groundSpaceFrame (A : MPTensor α (Fin D)) (n : ℕ) :
    Module.End ℂ (NSiteSpace α n) :=
  groundSpaceMap A n ∘ₗ groundSpaceMapAdjoint A n

omit [DecidableEq α] in
theorem groundSpaceFrame_apply (A : MPTensor α (Fin D)) (n : ℕ) (ψ : NSiteSpace α n)
    (σ : (Fin n → α)) :
    groundSpaceFrame A n ψ σ = ∑ τ, ψ τ *
      Matrix.trace (Kraus.evalWord A (List.ofFn σ) * (Kraus.evalWord A (List.ofFn τ))ᴴ) := by
  classical
  simp [groundSpaceFrame, groundSpaceMapAdjoint_apply, Matrix.mul_sum, Matrix.trace_sum]

/-- The matrix of \(\Gamma_n \Gamma_n^\dagger\) is Hermitian. -/
theorem groundSpaceFrame_isHermitian (A : MPTensor α (Fin D)) (n : ℕ) :
    (LinearMap.toMatrix' (groundSpaceFrame A n)).IsHermitian := by
  classical
  ext σ τ
  simp only [Matrix.conjTranspose_apply, LinearMap.toMatrix'_apply, groundSpaceFrame_apply,
    Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

omit [DecidableEq α] in
/-- If \(\Gamma_n \Gamma_n^\dagger \Gamma_n = c \Gamma_n\) with \(c \neq 0\), then
\(c^{-1} \Gamma_n \Gamma_n^\dagger\) is idempotent. -/
theorem isIdempotentElem_smul_groundSpaceFrame {A : MPTensor α (Fin D)} {n : ℕ} {c : ℂ}
    (hc : c ≠ 0)
    (h : groundSpaceMap A n ∘ₗ groundSpaceMapAdjoint A n ∘ₗ groundSpaceMap A n =
      c • groundSpaceMap A n) :
    IsIdempotentElem (c⁻¹ • groundSpaceFrame A n) := by
  have h' : groundSpaceFrame A n * groundSpaceFrame A n = c • groundSpaceFrame A n := by
    simp only [groundSpaceFrame, Module.End.mul_eq_comp]
    rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc (groundSpaceMapAdjoint A n), ←
      LinearMap.comp_assoc, h, LinearMap.smul_comp]
  rw [IsIdempotentElem, smul_mul_smul_comm, h', smul_smul, mul_assoc, inv_mul_cancel₀ hc,
    mul_one]

omit [DecidableEq α] in
/-- If \(\Gamma_n \Gamma_n^\dagger \Gamma_n = c \Gamma_n\) with \(c \neq 0\), then the range of
\(\Gamma_n \Gamma_n^\dagger\) is the local ground space \(G_n(A)\). -/
theorem range_groundSpaceFrame {A : MPTensor α (Fin D)} {n : ℕ} {c : ℂ} (hc : c ≠ 0)
    (h : groundSpaceMap A n ∘ₗ groundSpaceMapAdjoint A n ∘ₗ groundSpaceMap A n =
      c • groundSpaceMap A n) :
    LinearMap.range (groundSpaceFrame A n) = groundSpace A n := by
  refine le_antisymm (LinearMap.range_comp_le_range _ _) ?_
  rintro _ ⟨X, rfl⟩
  refine ⟨c⁻¹ • groundSpaceMap A n X, ?_⟩
  have hX := LinearMap.congr_fun h X
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hX
  rw [map_smul, groundSpaceFrame, LinearMap.comp_apply, hX, smul_smul, inv_mul_cancel₀ hc,
    one_smul]

omit [DecidableEq α] in
/-- If \(\Gamma_n \Gamma_n^\dagger \Gamma_n = c \Gamma_n\) with \(c > 0\), then
\(c^{-1} \Gamma_n \Gamma_n^\dagger\) is the orthogonal projector onto the local ground space, so
the parent interaction \(1 - \Pi_{G_n(A)}\) is \(1 - c^{-1} \Gamma_n \Gamma_n^\dagger\). -/
theorem parentInteraction_eq_one_sub_smul_groundSpaceFrame {A : MPTensor α (Fin D)} {n : ℕ}
    {c : ℝ} (hc : 0 < c)
    (h : groundSpaceMap A n ∘ₗ groundSpaceMapAdjoint A n ∘ₗ groundSpaceMap A n =
      (c : ℂ) • groundSpaceMap A n) :
    parentInteraction A n = 1 - ((c : ℂ)⁻¹ • groundSpaceFrame A n) := by
  classical
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  set P := (c : ℂ)⁻¹ • groundSpaceFrame A n with hP
  let e := WithLp.linearEquiv 2 ℂ (NSiteSpace α n)
  -- The Euclidean form of \(P\) is a symmetric projection with range \(G_n(A)\).
  let PES : EuclideanSpace ℂ (Fin n → α) →ₗ[ℂ] EuclideanSpace ℂ (Fin n → α) :=
    e.symm.toLinearMap ∘ₗ P ∘ₗ e.toLinearMap
  have hPES : PES = Matrix.toEuclideanLin (LinearMap.toMatrix' P) := by
    refine LinearMap.ext fun v => ?_
    simp [PES, e, Matrix.toLpLin_apply, ← Matrix.mulVecLin_apply]
  have hsym : PES.IsSymmetric := by
    rw [hPES, Matrix.isSymmetric_toEuclideanLin_iff, hP, map_smul]
    refine (groundSpaceFrame_isHermitian A n).smul ?_
    rw [IsSelfAdjoint, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hidem : IsIdempotentElem PES := by
    have hP2 := isIdempotentElem_smul_groundSpaceFrame hc' h
    refine LinearMap.ext fun v => ?_
    have := LinearMap.congr_fun hP2 (e v)
    simp only [mul_apply_eq_comp] at this
    have := congrArg e.symm this
    simpa [PES, hP] using this
  have hrange : LinearMap.range PES = ((groundSpace A n).map (WithLp.linearEquiv 2 ℂ
      _).symm.toLinearMap) := by
    rw [← range_groundSpaceFrame hc' h]
    simp only [PES, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
    rw [hP, LinearMap.range_smul _ _ (inv_ne_zero hc')]
  obtain ⟨_, hPES'⟩ :=
    (LinearMap.isSymmetricProjection_iff_eq_coe_starProjection_range).1 ⟨hidem, hsym⟩
  refine LinearMap.ext fun ψ => ?_
  have hψ := LinearMap.congr_fun hPES' (e.symm ψ)
  simp only [hrange] at hψ
  have hψ' : P ψ = e (((groundSpace A n).map (WithLp.linearEquiv 2 ℂ
      _).symm.toLinearMap).starProjection (e.symm ψ)) := by
    have := congrArg e hψ
    simpa [PES] using this
  rw [LinearMap.sub_apply, one_apply_eq_self, hψ']
  simp only [parentInteraction, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Submodule.starProjection_orthogonal']
  simp [e]

/-! ### Three sites -/

omit [DecidableEq α] [Fintype α] in
/-- The lift to the first pair of sites is linear. -/
theorem leftPairLift_smul [Finite α] (k : ℂ) (Q : NSiteSpace α 2 →ₗ[ℂ] NSiteSpace α 2) :
    leftPairLift (k • Q) = k • leftPairLift Q := by
  classical
  have : Fintype α := Fintype.ofFinite α
  ext ψ σ
  simp

omit [DecidableEq α] [Fintype α] in
/-- The lift to the second pair of sites is linear. -/
theorem rightPairLift_smul [Finite α] (k : ℂ) (Q : NSiteSpace α 2 →ₗ[ℂ] NSiteSpace α 2) :
    rightPairLift (k • Q) = k • rightPairLift Q := by
  classical
  have : Fintype α := Fintype.ofFinite α
  ext ψ σ
  simp

omit [DecidableEq α] [Fintype α] in
/-- Replacing the first pair of sites of \((s_0, s_1, s_2)\). -/
@[simp] theorem replaceAXCfg_vecCons (s₀ s₁ s₂ a b : α) :
    replaceAXCfg ![s₀, s₁, s₂] ![a, b] = ![a, b, s₂] := by
  funext k
  fin_cases k <;> rfl

omit [DecidableEq α] [Fintype α] in
/-- Replacing the second pair of sites of \((s_0, s_1, s_2)\). -/
@[simp] theorem replaceXBCfg_vecCons (s₀ s₁ s₂ a b : α) :
    replaceXBCfg ![s₀, s₁, s₂] ![a, b] = ![s₀, a, b] := by
  funext k
  fin_cases k <;> rfl

omit [DecidableEq α] [Fintype α] in
/-- The first pair of sites of \((s_0, s_1, s_2)\). -/
@[simp] theorem axPairCfg_vecCons (s₀ s₁ s₂ : α) :
    axPairCfg ![s₀, s₁, s₂] = ![s₀, s₁] := by
  funext k
  fin_cases k <;> rfl

omit [DecidableEq α] [Fintype α] in
/-- The second pair of sites of \((s_0, s_1, s_2)\). -/
@[simp] theorem xbPairCfg_vecCons (s₀ s₁ s₂ : α) :
    xbPairCfg ![s₀, s₁, s₂] = ![s₁, s₂] := by
  funext k
  fin_cases k <;> rfl

omit [DecidableEq α] [Fintype α] in
/-- The word of a two-letter configuration. -/
theorem evalWord_ofFn_two (A : MPTensor α (Fin D)) (a b : α) :
    Kraus.evalWord A (List.ofFn ![a, b]) = A a * A b := by
  simp [List.ofFn_succ]

omit [DecidableEq α] [Fintype α] in
/-- The word of a three-letter configuration. -/
theorem evalWord_ofFn_three (A : MPTensor α (Fin D)) (a b c : α) :
    Kraus.evalWord A (List.ofFn ![a, b, c]) = A a * A b * A c := by
  simp [List.ofFn_succ, Matrix.mul_assoc]

omit [DecidableEq α] in
/-- The product of the lift of \(\Gamma_2 \Gamma_2^\dagger\) to the first pair of sites with its
lift to the second pair has the matrix \(\sum_b t_b t'_b\), with
\(t_b = \operatorname{tr}[A^{s_0} A^{s_1} (A^{w_0} A^b)^\dagger]\) and
\(t'_b = \operatorname{tr}[A^b A^{s_2} (A^{w_1} A^{w_2})^\dagger]\); if this sum is
\(c \operatorname{tr}[A^{s_0 s_1 s_2} (A^{w_0 w_1 w_2})^\dagger]\), the product is
\(c \Gamma_3 \Gamma_3^\dagger\). -/
theorem leftPairLift_mul_rightPairLift_groundSpaceFrame (A : MPTensor α (Fin D)) (c : ℂ)
    (h : ∀ s₀ s₁ s₂ w₀ w₁ w₂ : α,
      ∑ b, Matrix.trace (A s₀ * A s₁ * (A w₀ * A b)ᴴ) *
          Matrix.trace (A b * A s₂ * (A w₁ * A w₂)ᴴ) =
        c * Matrix.trace (A s₀ * A s₁ * A s₂ * (A w₀ * A w₁ * A w₂)ᴴ)) :
    leftPairLift (groundSpaceFrame A 2) * rightPairLift (groundSpaceFrame A 2) =
      c • groundSpaceFrame A 3 := by
  classical
  refine LinearMap.ext fun ψ => funext fun σ => ?_
  rw [Matrix.eq_vecCons_fin_three σ]
  simp only [mul_apply_eq_comp, leftPairLift_apply, rightPairLift_apply, groundSpaceFrame_apply,
    LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
  rw [sum_cfg_two, sum_cfg_three, Finset.mul_sum]
  simp only [replaceAXCfg_vecCons, replaceXBCfg_vecCons, axPairCfg_vecCons, xbPairCfg_vecCons,
    evalWord_ofFn_two, evalWord_ofFn_three, sum_cfg_two, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [mul_left_comm, ← h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

omit [DecidableEq α] in
/-- The product of the lift of \(\Gamma_2 \Gamma_2^\dagger\) to the second pair of sites with its
lift to the first pair has the matrix \(\sum_b t_b t'_b\), with
\(t_b = \operatorname{tr}[A^{s_0} A^b (A^{w_0} A^{w_1})^\dagger]\) and
\(t'_b = \operatorname{tr}[A^{s_1} A^{s_2} (A^b A^{w_2})^\dagger]\); if this sum is
\(c \operatorname{tr}[A^{s_0 s_1 s_2} (A^{w_0 w_1 w_2})^\dagger]\), the product is
\(c \Gamma_3 \Gamma_3^\dagger\). -/
theorem rightPairLift_mul_leftPairLift_groundSpaceFrame (A : MPTensor α (Fin D)) (c : ℂ)
    (h : ∀ s₀ s₁ s₂ w₀ w₁ w₂ : α,
      ∑ b, Matrix.trace (A s₀ * A b * (A w₀ * A w₁)ᴴ) *
          Matrix.trace (A s₁ * A s₂ * (A b * A w₂)ᴴ) =
        c * Matrix.trace (A s₀ * A s₁ * A s₂ * (A w₀ * A w₁ * A w₂)ᴴ)) :
    rightPairLift (groundSpaceFrame A 2) * leftPairLift (groundSpaceFrame A 2) =
      c • groundSpaceFrame A 3 := by
  classical
  refine LinearMap.ext fun ψ => funext fun σ => ?_
  rw [Matrix.eq_vecCons_fin_three σ]
  simp only [mul_apply_eq_comp, leftPairLift_apply, rightPairLift_apply, groundSpaceFrame_apply,
    LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
  rw [sum_cfg_two, sum_cfg_three, Finset.mul_sum]
  simp only [replaceAXCfg_vecCons, replaceXBCfg_vecCons, axPairCfg_vecCons, xbPairCfg_vecCons,
    evalWord_ofFn_two, evalWord_ofFn_three, sum_cfg_two, Finset.sum_mul, Finset.mul_sum]
  rw [Fintype.sum_last_two_first_four]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [mul_left_comm, ← h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- If \(\Gamma_2 \Gamma_2^\dagger \Gamma_2 = c \Gamma_2\) with \(c > 0\) and the lifts of
\(\Gamma_2 \Gamma_2^\dagger\) to the two overlapping pairs of three sites commute, then the
translated two-site parent terms commute on every ring of at least three sites. -/
theorem isNNCPH_of_pairLift_groundSpaceFrame {A : MPTensor α (Fin D)} {c : ℝ} (hc : 0 < c)
    (h : groundSpaceMap A 2 ∘ₗ groundSpaceMapAdjoint A 2 ∘ₗ groundSpaceMap A 2 =
      (c : ℂ) • groundSpaceMap A 2)
    (hcomm : leftPairLift (groundSpaceFrame A 2) * rightPairLift (groundSpaceFrame A 2) =
      rightPairLift (groundSpaceFrame A 2) * leftPairLift (groundSpaceFrame A 2))
    {N : ℕ} (hN : 3 ≤ N) : IsNNCPH A N := by
  have hC : Commute (leftPairLift (groundSpaceFrame A 2))
      (rightPairLift (groundSpaceFrame A 2)) := hcomm
  have h₃ : Matrix.toLin' ((parentRingInteraction A 2 3).term (0 : Fin 3)) *
      Matrix.toLin' ((parentRingInteraction A 2 3).term (1 : Fin 3)) =
      Matrix.toLin' ((parentRingInteraction A 2 3).term (1 : Fin 3)) *
          Matrix.toLin' ((parentRingInteraction A 2 3).term (0 : Fin 3)) := by
    rw [term_two_three_zero_eq_leftPairLift_parentInteraction,
      term_two_three_one_eq_rightPairLift_parentInteraction,
      parentInteraction_eq_one_sub_smul_groundSpaceFrame hc h, leftPairLift_one_sub,
      rightPairLift_one_sub, leftPairLift_smul, rightPairLift_smul]
    set k := ((c : ℂ)⁻¹)
    exact ((Commute.one_left _).sub_left (((Commute.one_right _)).sub_right
      ((hC.smul_left k).smul_right k))).eq
  exact isNNCPH_of_adjacent_twoSite_commute (by omega) fun i =>
    parentRingInteraction_term_adjacent_twoSite_commute_of_threeSite_zero_one_commute h₃ hN i

end MPSTensor
