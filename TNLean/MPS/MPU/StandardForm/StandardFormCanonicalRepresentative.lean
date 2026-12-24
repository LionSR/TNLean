/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.StandardForm.StandardFormFromGates
public import TNLean.MPS.MPU.CanonicalForm.MPUCanonicalForm
import TNLean.MPS.MPU.StandardForm.StandardFormInterpolation
import TNLean.MPS.MPU.CanonicalForm.CanonicalFormAncillaBlocking
import TNLean.MPS.CanonicalForm.NormalBlocks.ProjectorClosureSpectral
import QICLean.Algebra.Matrix.MatrixSingleSpan
import QICLean.Channel.Schmidt.Rank
import QICLean.Channel.Irreducible.SpectralRadius
import TNLean.MPS.MPU.Simple.VirtualSandwichBlocking
import TNLean.MPS.Tensor.DirectSum.IrreducibleDecomposition
import TNLean.MPS.Transfer.Scaling
import QICLean.Channel.KrausMap.KrausMap
import QICLean.Kraus.Transfer

/-!
# A tensor in canonical form for given standard-form gates

Given unitary gates `u : ℂ^d ⊗ ℂ^d → ℂ^ℓ ⊗ ℂ^r` and `v : ℂ^r ⊗ ℂ^ℓ → ℂ^d ⊗ ℂ^d`, the two-layer
circuit of `u` on unshifted pairs and `v` on shifted pairs is a matrix product unitary on the
chain of pairs (arXiv:1703.09188, equation `StandardForm`, lines 603--617). This file constructs
a tensor on pairs, in canonical form (lines 258--267), whose standard form has exactly the gates
`u, v` and whose periodic operators are those of the circuit.

The bond of the tensor is the operator-Schmidt rank `K` of `v` across the cut separating
`(i₁, s)` from `(i₂, t)`. A full-rank factorization of `v` into half factors `X₁, X₂` gives the
tensor `tensorOfHalves X₁ X₂ u`. Its letters are
`W^{(i₁,i₂), j} = ∑_{t,s} u((t,s), j) · x_{i₁,t} y_{i₂,s}ᵀ`, where the vectors `x` (columns of
`X₂`) span `ℂ^K` and the vectors `y` (rows of `X₁`) span its dual, because the factorization has
full rank. Since `u` is invertible, the letters span all `K × K` matrices. The tensor is therefore
injective, hence irreducible, and rescaling by the square root of the Perron eigenvalue of its
transfer map gives a canonical block.

## Main results

* `MPSTensor.isMPUCanonicalForm_of_isIrreducibleFamily`: a nonzero irreducible tensor is in
  canonical form, with one block.
* `MPOTensor.exists_isMPUCanonicalForm_twoSiteStandardFormData`: for unitary gates `u, v`, a tensor
  in canonical form with standard form `(u, v)` and the periodic operators of
  `standardFormTensorOfGates u v`.
* `MPOTensor.TwoSiteStandardFormData.virtualSandwich`: virtual similarity preserves two-site
  standard-form data with the same gates `(u, v)`.
* `MPOTensor.exists_isMPUCanonicalFormII_twoSiteStandardFormData`: upgrades the canonical
  representative on pairs to canonical form II while preserving `(u, v)` and all periodic
  operators.
* `MPOTensor.exists_standardFormGates_not_mpo_blockOp_two`: one-site translation obstruction
  showing that `standardFormTensorOfGates u v` cannot in general be presented as `𝒰.blockOp 2` for
  any one-site tensor `𝒰`.
-/

@[expose] public section

open MPTensor

open scoped Matrix
open Matrix

namespace MPSTensor

variable {d D : ℕ}

/-- **A nonzero irreducible tensor is in canonical form**, with one block. The transfer map has a
positive Perron eigenvalue `r` with a positive-definite eigenvector, and `r^{-1/2} A` is an
irreducible block with transfer spectral radius one; `A` is that block with weight `r^{1/2}`.

Source: arXiv:1703.09188, canonical form, lines 258--267, with the normalization of the blocks;
the Perron eigenvalue is Wolf, Theorem 6.3. -/
theorem isMPUCanonicalForm_of_isIrreducibleFamily [NeZero D] {α : Type*} [Fintype α]
    (A : MPTensor α (Fin D))
    (hIrr : Kraus.IsIrreducibleFamily A) (hA : ∃ i, A i ≠ 0) : IsMPUCanonicalForm A := by
  obtain ⟨ρ, r, hρ, hr, hEig⟩ := exists_posDef_transferMap_eigenvector_of_irreducible A hIrr hA
  set c : ℂ := ((Real.sqrt r : ℝ) : ℂ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr).ne'
  have hr_ne : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hcc : c⁻¹ * starRingEnd ℂ c⁻¹ = (r : ℂ)⁻¹ := by
    rw [map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hr.le]
  have hfix : Kraus.mapLM (ι := α) (n := Fin D) (fun i => c⁻¹ • A i) ρ = ρ := by
    rw [transferMap_smul, hcc, hEig, smul_smul, inv_mul_cancel₀ hr_ne, one_smul]
  have hIrrScaled : Kraus.IsIrreducibleFamily (fun i => c⁻¹ • A i) :=
    isIrreducibleFamily_smul (inv_ne_zero hc) A hIrr
  have hblock : IsMPUCanonicalBlock (fun i => c⁻¹ • A i) := by
    refine ⟨hIrrScaled, ?_⟩
    simpa using
      (spectralRadius_eq_of_posDef_eigenvector_of_positive
        (Kraus.mapLM (ι := α) (n := Fin D) (fun i => c⁻¹ • A i))
        (Kraus.isPositiveMap_mapLM _)
        ρ 1 hρ (by norm_num) (by simpa using hfix))
  obtain ⟨data⟩ := hblock.isMPUCanonicalForm
  have hA' : (fun i => c • (c⁻¹ • A i)) = A := by
    funext i
    rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
  exact hA' ▸ ⟨data.smul c hc⟩

end MPSTensor

namespace MPOTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {ℓ r : ℕ}

/-- The shifted gate as a matrix across the cut separating `(i₁, s)` from `(i₂, t)`. -/
def shiftedGateCut (v : Matrix (α × α) (Fin r × Fin ℓ) ℂ) :
    Matrix (α × Fin r) (α × Fin ℓ) ℂ :=
  fun p q => v (p.1, q.1) (p.2, q.2)

omit [Fintype α] [DecidableEq α] in
/-- The letters of the tensor of half factors, as sums of outer products. -/
private theorem tensorOfHalves_apply_finTwo {K : ℕ} (X₁ : Matrix (α × Fin K) (Fin r) ℂ)
    (X₂ : Matrix (Fin K × α) (Fin ℓ) ℂ) (u : Matrix (Fin ℓ × Fin r) (α × α) ℂ)
    (i₁ i₂ : α) (j : α × α) :
    tensorOfHalves X₁ X₂ u ((finTwoArrowEquiv α).symm (i₁, i₂), (finTwoArrowEquiv α).symm j) =
      ∑ t : Fin ℓ, ∑ s : Fin r, u (t, s) j •
        Matrix.vecMulVec (fun a => X₂ (a, i₁) t) (fun c => X₁ (i₂, c) s) := by
  ext a c
  simp only [tensorOfHalves, finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

omit [DecidableEq α] in
/-- Pairing the letters with the conjugate row `(t, s)` of the coisometric gate `u` isolates one
outer product of half-factor columns. -/
private theorem sum_star_smul_tensorOfHalves {K : ℕ} (X₁ : Matrix (α × Fin K) (Fin r) ℂ)
    (X₂ : Matrix (Fin K × α) (Fin ℓ) ℂ) (u : Matrix (Fin ℓ × Fin r) (α × α) ℂ)
    (hu : u * uᴴ = 1) (i₁ i₂ : α) (t : Fin ℓ) (s : Fin r) :
    (∑ j : α × α, star (u (t, s) j) •
        tensorOfHalves X₁ X₂ u
          ((finTwoArrowEquiv α).symm (i₁, i₂), (finTwoArrowEquiv α).symm j)) =
      Matrix.vecMulVec (fun a => X₂ (a, i₁) t) (fun c => X₁ (i₂, c) s) := by
  have hδ : ∀ (t' : Fin ℓ) (s' : Fin r),
      (∑ j : α × α, star (u (t, s) j) * u (t', s') j) =
        if (t', s') = (t, s) then 1 else 0 := fun t' s' ↦ by
    have h := congrFun (congrFun hu (t', s')) (t, s)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
    rw [← h]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  ext a c
  simp only [tensorOfHalves_apply_finTwo, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]
  calc (∑ j : α × α, star (u (t, s) j) *
        ∑ t' : Fin ℓ, ∑ s' : Fin r, u (t', s') j * (X₂ (a, i₁) t' * X₁ (i₂, c) s'))
      = ∑ t' : Fin ℓ, ∑ s' : Fin r,
          (∑ j : α × α, star (u (t, s) j) * u (t', s') j) *
            (X₂ (a, i₁) t' * X₁ (i₂, c) s') := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t' _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = X₂ (a, i₁) t * X₁ (i₂, c) s := by
        simp_rw [hδ, Prod.mk.injEq, ite_and, ite_mul, one_mul, zero_mul]
        simp [Finset.sum_ite_eq']

/-- A full-rank matrix `C : K × n` has a right inverse column for every coordinate. -/
private theorem exists_mulVec_eq_single {n : Type*} [Fintype n] {K : ℕ}
    (C : Matrix (Fin K) n ℂ) (hC : K ≤ C.rank) (a : Fin K) :
    ∃ w : n → ℂ, C *ᵥ w = Pi.single a 1 := by
  have htop : LinearMap.range C.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    apply le_antisymm (Submodule.finrank_le _)
    simpa [← Matrix.finrank_range_mulVecLin] using hC
  obtain ⟨w, hw⟩ := (LinearMap.range_eq_top.mp htop) (Pi.single a 1)
  exact ⟨w, hw⟩

/-- **A tensor in canonical form with given standard-form gates.** For unitary gates `u, v`, there
is a tensor `W` on pairs of sites, in canonical form, with a standard form whose gates are exactly
`u, v`, and with the periodic operators of the circuit of `u` on unshifted and `v` on shifted
pairs, that is, of `standardFormTensorOfGates u v`, at every positive length. Its bond dimension
is the operator-Schmidt rank of `v` across the cut separating `(i₁, s)` from `(i₂, t)`.

Source: arXiv:1703.09188, equation `StandardForm` and Definition `SF`, lines 603--622, and the
canonical form, lines 258--267. -/
theorem exists_isMPUCanonicalForm_twoSiteStandardFormData [Nonempty α] [NeZero ℓ] [NeZero r]
    (u : Matrix (Fin ℓ × Fin r) (α × α) ℂ) (v : Matrix (α × α) (Fin r × Fin ℓ) ℂ)
    (hu : u.IsUnitaryBetween) (hv : v.IsUnitaryBetween) :
    ∃ (K : ℕ) (W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin K)),
      MPTensor.IsMPUCanonicalForm W ∧ Nonempty (TwoSiteStandardFormData W u v) ∧
        ∀ N : ℕ, 0 < N → mpo W N = mpo (standardFormTensorOfGates u v) N := by
  classical
  set V := shiftedGateCut v
  set K := V.rank
  obtain ⟨B, C, hBC⟩ := Matrix.exists_mul_eq_of_rank_le V (le_refl K)
  set X₁ : Matrix (α × Fin K) (Fin r) ℂ := fun p s => B (p.1, s) p.2
  set X₂ : Matrix (Fin K × α) (Fin ℓ) ℂ := fun p t => C p.1 (p.2, t)
  set W := tensorOfHalves X₁ X₂ u
  -- The shifted gate is not zero, so its rank is positive.
  have hv0 : v ≠ 0 := by
    intro h0
    have h1 : vᴴ * v = 1 := hv.1
    rw [h0, Matrix.mul_zero] at h1
    have := congrFun (congrFun h1 (0, 0)) (0, 0)
    simp at this
  have hK : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · exfalso
      apply hv0
      have hV0 : V = 0 := by
        rw [← hBC]
        ext p q
        simp only [Matrix.mul_apply, Matrix.zero_apply]
        exact Finset.sum_eq_zero fun k _ ↦ absurd k.isLt (by omega)
      ext p q
      have := congrFun (congrFun hV0 (p.1, q.1)) (p.2, q.2)
      simpa [V, shiftedGateCut] using this
    · exact h
  have : NeZero K := ⟨hK.ne'⟩
  -- The standard form.
  have hvapply : ∀ (i₁ i₂ : α) (s : Fin r) (t : Fin ℓ),
      v (i₁, i₂) (s, t) = ∑ β : Fin K, X₁ (i₁, β) s * X₂ (β, i₂) t := fun i₁ i₂ s t ↦ by
    have := congrFun (congrFun hBC (i₁, s)) (i₂, t)
    simp only [Matrix.mul_apply] at this
    simpa [V, shiftedGateCut, X₁, X₂] using this.symm
  let S : TwoSiteStandardFormData W u v :=
    { phys_nonempty := inferInstance
      bond_pos := hK
      left_pos := NeZero.pos ℓ
      right_pos := NeZero.pos r
      X₁ := X₁
      X₂ := X₂
      u_unitary := hu
      v_unitary := hv
      v_apply := hvapply
      W_apply := fun _ _ _ _ ↦ rfl }
  refine ⟨K, W, ?_, ⟨S⟩, fun N hN ↦
    TwoSiteStandardFormData.mpo_eq_of_same_gates S
      (standardFormTensorOfGatesData u v hu hv) N hN⟩
  -- Full rank of the two factors.
  have hrankC : K ≤ C.rank := by
    calc K = (B * C).rank := by rw [hBC]
      _ ≤ C.rank := Matrix.rank_mul_le_right B C
  have hrankB : K ≤ Bᵀ.rank := by
    calc K = (B * C).rank := by rw [hBC]
      _ ≤ B.rank := Matrix.rank_mul_le_left B C
      _ = Bᵀ.rank := (Matrix.rank_transpose B).symm
  -- The letters span every matrix unit.
  have hinj : Kraus.IsInjective W := by
    refine Submodule.eq_top_of_forall_single_mem _ fun a b ↦ ?_
    set T := Submodule.span ℂ (Set.range W)
    have hletter : ∀ (i₁ i₂ : α) (j : α × α),
        W ((finTwoArrowEquiv α).symm (i₁, i₂), (finTwoArrowEquiv α).symm j) ∈ T := fun _ _ _ ↦
      Submodule.subset_span ⟨_, rfl⟩
    -- Each outer product of a column of `X₂` with a row of `X₁` is in the span.
    have houter : ∀ (i₁ i₂ : α) (t : Fin ℓ) (s : Fin r),
        Matrix.vecMulVec (fun a₀ => X₂ (a₀, i₁) t) (fun c₀ => X₁ (i₂, c₀) s) ∈ T := by
      intro i₁ i₂ t s
      have hsum := sum_star_smul_tensorOfHalves X₁ X₂ u hu.2 i₁ i₂ t s
      rw [← hsum]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hletter i₁ i₂ j)
    obtain ⟨w, hw⟩ := exists_mulVec_eq_single C hrankC a
    obtain ⟨w', hw'⟩ := exists_mulVec_eq_single Bᵀ hrankB b
    have hunit : Matrix.single a b (1 : ℂ) = ∑ p : α × Fin ℓ, ∑ q : α × Fin r,
        (w p * w' q) • Matrix.vecMulVec (fun a₀ => X₂ (a₀, p.1) p.2)
          (fun c₀ => X₁ (q.1, c₀) q.2) := by
      ext a₀ c₀
      have hsingle : Matrix.single a b (1 : ℂ) a₀ c₀ =
          (Pi.single a (1 : ℂ) : Fin K → ℂ) a₀ * (Pi.single b (1 : ℂ) : Fin K → ℂ) c₀ := by
        rcases eq_or_ne a₀ a with rfl | h₁
        · rcases eq_or_ne c₀ b with rfl | h₂
          · simp
          · simp [h₂, h₂.symm]
        · simp [h₁, h₁.symm]
      have h1 := congrFun hw a₀
      have h2 := congrFun hw' c₀
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at h1 h2
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
        X₁, X₂]
      calc Matrix.single a b (1 : ℂ) a₀ c₀
          = (Pi.single a (1 : ℂ) : Fin K → ℂ) a₀ * (Pi.single b (1 : ℂ) : Fin K → ℂ) c₀ := hsingle
        _ = (∑ p, C a₀ p * w p) * (∑ q, B q c₀ * w' q) := by rw [← h1, ← h2]
        _ = _ := by
            rw [Finset.sum_mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hunit]
    exact Submodule.sum_mem _ fun p _ ↦ Submodule.sum_mem _ fun q _ ↦
      Submodule.smul_mem _ _ (houter p.1 q.1 p.2 q.2)
  have hne : ∃ i, W i ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    have hspan : Submodule.span ℂ (Set.range W) = ⊥ := by
      rw [Submodule.span_eq_bot]
      rintro _ ⟨i, rfl⟩
      exact h i
    have h1 : (1 : Matrix (Fin K) (Fin K) ℂ) ∈ Submodule.span ℂ (Set.range W) := by
      rw [hinj.span_eq_top]
      exact Submodule.mem_top
    rw [hspan, Submodule.mem_bot] at h1
    exact one_ne_zero h1
  exact MPSTensor.isMPUCanonicalForm_of_isIrreducibleFamily _
    (Kraus.isIrreducibleFamily_of_isIrreducibleMap_mapLM _
      (Kraus.injective_implies_irreducibleCP _ hinj)) hne

/-- Conjugating a tensor on pairs by an invertible bond matrix `X` preserves its two-site
standard-form gates `(u, v)`, transforming the half factors as `X₁ ↦ X₁ · X⁻¹` and
`X₂ ↦ X · X₂`. Auxiliary to arXiv:1703.09188, lines 294, 356, and 603–622. -/
noncomputable def TwoSiteStandardFormData.virtualSandwich {K : ℕ}
    {W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin K)}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ}
    {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v) (X : GL (Fin K) ℂ) :
    TwoSiteStandardFormData
      (MPOTensor.virtualSandwich (X : Matrix (Fin K) (Fin K) ℂ) W
        ((X⁻¹ : GL (Fin K) ℂ) : Matrix (Fin K) (Fin K) ℂ)) u v where
  phys_nonempty := S.phys_nonempty
  bond_pos := S.bond_pos
  left_pos := S.left_pos
  right_pos := S.right_pos
  X₁ := fun p s ↦ ∑ c' : Fin K, S.X₁ (p.1, c') s *
    ((X⁻¹ : GL (Fin K) ℂ) : Matrix (Fin K) (Fin K) ℂ) c' p.2
  X₂ := fun p t ↦ ∑ a' : Fin K, (X : Matrix (Fin K) (Fin K) ℂ) p.1 a' * S.X₂ (a', p.2) t
  u_unitary := S.u_unitary
  v_unitary := S.v_unitary
  v_apply := fun i₁ i₂ s t ↦ by
    have hinv : ((X⁻¹ : GL (Fin K) ℂ) : Matrix (Fin K) (Fin K) ℂ) *
        (X : Matrix (Fin K) (Fin K) ℂ) = 1 := Units.inv_mul X
    symm
    calc ∑ β : Fin K, (∑ c' : Fin K, S.X₁ (i₁, c') s *
              ((X⁻¹ : GL (Fin K) ℂ) : Matrix (Fin K) (Fin K) ℂ) c' β) *
            (∑ a' : Fin K, (X : Matrix (Fin K) (Fin K) ℂ) β a' * S.X₂ (a', i₂) t)
        = ∑ β : Fin K, ∑ c' : Fin K, ∑ a' : Fin K,
            S.X₁ (i₁, c') s * ((X⁻¹ : GL (Fin K) ℂ) : Matrix (Fin K) (Fin K) ℂ) c' β *
              ((X : Matrix (Fin K) (Fin K) ℂ) β a' * S.X₂ (a', i₂) t) := by
            refine Finset.sum_congr rfl fun β _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun c' _ ↦ ?_
            rw [Finset.mul_sum]
      _ = ∑ c' : Fin K, ∑ a' : Fin K, S.X₁ (i₁, c') s *
            (∑ β : Fin K, ((X⁻¹ : GL (Fin K) ℂ) : Matrix (Fin K) (Fin K) ℂ) c' β *
              (X : Matrix (Fin K) (Fin K) ℂ) β a') * S.X₂ (a', i₂) t := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c' _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a' _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun β _ ↦ ?_
            ring
      _ = ∑ c' : Fin K, ∑ a' : Fin K, S.X₁ (i₁, c') s *
            (1 : Matrix (Fin K) (Fin K) ℂ) c' a' * S.X₂ (a', i₂) t := by
            refine Finset.sum_congr rfl fun c' _ ↦ Finset.sum_congr rfl fun a' _ ↦ ?_
            have h := congrFun (congrFun hinv c') a'
            simp only [Matrix.mul_apply] at h
            rw [h]
      _ = ∑ c' : Fin K, S.X₁ (i₁, c') s * S.X₂ (c', i₂) t := by
            refine Finset.sum_congr rfl fun c' _ ↦ ?_
            simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
            rw [Finset.sum_ite_eq]
            simp
      _ = v (i₁, i₂) (s, t) := (S.v_apply i₁ i₂ s t).symm
  W_apply := fun i j a c ↦ by
    simp only [MPOTensor.virtualSandwich_apply, Matrix.mul_apply]
    calc ∑ c' : Fin K, (∑ a' : Fin K, (X : Matrix (Fin K) (Fin K) ℂ) a a' * W (i, j) a' c') *
            ((X⁻¹ : GL (Fin K) ℂ) : Matrix (Fin K) (Fin K) ℂ) c' c
        = ∑ c' : Fin K, ∑ a' : Fin K, ∑ t : Fin ℓ, ∑ s : Fin r,
            (X : Matrix (Fin K) (Fin K) ℂ) a a' *
              (S.X₂ (a', i 0) t * u (t, s) (j 0, j 1) * S.X₁ (i 1, c') s) *
              ((X⁻¹ : GL (Fin K) ℂ) : Matrix (Fin K) (Fin K) ℂ) c' c := by
            refine Finset.sum_congr rfl fun c' _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a' _ ↦ ?_
            rw [S.W_apply]
            simp_rw [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ a' : Fin K, ∑ c' : Fin K, ∑ t : Fin ℓ, ∑ s : Fin r,
            (X : Matrix (Fin K) (Fin K) ℂ) a a' *
              (S.X₂ (a', i 0) t * u (t, s) (j 0, j 1) * S.X₁ (i 1, c') s) *
              ((X⁻¹ : GL (Fin K) ℂ) : Matrix (Fin K) (Fin K) ℂ) c' c := Finset.sum_comm
      _ = ∑ a' : Fin K, ∑ t : Fin ℓ, ∑ c' : Fin K, ∑ s : Fin r,
            (X : Matrix (Fin K) (Fin K) ℂ) a a' *
              (S.X₂ (a', i 0) t * u (t, s) (j 0, j 1) * S.X₁ (i 1, c') s) *
              ((X⁻¹ : GL (Fin K) ℂ) : Matrix (Fin K) (Fin K) ℂ) c' c :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ t : Fin ℓ, ∑ a' : Fin K, ∑ c' : Fin K, ∑ s : Fin r,
            (X : Matrix (Fin K) (Fin K) ℂ) a a' *
              (S.X₂ (a', i 0) t * u (t, s) (j 0, j 1) * S.X₁ (i 1, c') s) *
              ((X⁻¹ : GL (Fin K) ℂ) : Matrix (Fin K) (Fin K) ℂ) c' c := Finset.sum_comm
      _ = ∑ t : Fin ℓ, ∑ a' : Fin K, ∑ s : Fin r, ∑ c' : Fin K,
            (X : Matrix (Fin K) (Fin K) ℂ) a a' *
              (S.X₂ (a', i 0) t * u (t, s) (j 0, j 1) * S.X₁ (i 1, c') s) *
              ((X⁻¹ : GL (Fin K) ℂ) : Matrix (Fin K) (Fin K) ℂ) c' c :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ t : Fin ℓ, ∑ s : Fin r, ∑ a' : Fin K, ∑ c' : Fin K,
            (X : Matrix (Fin K) (Fin K) ℂ) a a' *
              (S.X₂ (a', i 0) t * u (t, s) (j 0, j 1) * S.X₁ (i 1, c') s) *
              ((X⁻¹ : GL (Fin K) ℂ) : Matrix (Fin K) (Fin K) ℂ) c' c :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ t : Fin ℓ, ∑ s : Fin r,
            (∑ a' : Fin K, (X : Matrix (Fin K) (Fin K) ℂ) a a' * S.X₂ (a', i 0) t) *
              u (t, s) (j 0, j 1) *
              (∑ c' : Fin K, S.X₁ (i 1, c') s *
                ((X⁻¹ : GL (Fin K) ℂ) : Matrix (Fin K) (Fin K) ℂ) c' c) := by
            refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
            symm
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a' _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c' _ ↦ ?_
            ring

/-- **A tensor on pairs in canonical form II with given standard-form gates.** Upgrades
`exists_isMPUCanonicalForm_twoSiteStandardFormData` via virtual similarity to canonical form II,
preserving both the standard-form gates `(u, v)` and all positive-length periodic operators of
`standardFormTensorOfGates u v`.

Source: arXiv:1703.09188, canonical form II (lines 294, 356) and equation `StandardForm` /
Definition `SF` (lines 603–622). -/
theorem exists_isMPUCanonicalFormII_twoSiteStandardFormData [Nonempty α] [NeZero ℓ] [NeZero r]
    (u : Matrix (Fin ℓ × Fin r) (α × α) ℂ) (v : Matrix (α × α) (Fin r × Fin ℓ) ℂ)
    (hu : u.IsUnitaryBetween) (hv : v.IsUnitaryBetween) :
    ∃ (K : ℕ) (W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin K)),
      Nonempty (IsMPUCanonicalFormII W) ∧ Nonempty (TwoSiteStandardFormData W u v) ∧
        ∀ N : ℕ, 0 < N → mpo W N = mpo (standardFormTensorOfGates u v) N := by
  obtain ⟨K, W, hcf, ⟨S⟩, hmpo⟩ :=
    exists_isMPUCanonicalForm_twoSiteStandardFormData u v hu hv
  have : NeZero K := ⟨S.bond_pos.ne'⟩
  have hMPU : IsMPU W := TwoSiteStandardFormData.isMPU W u v S
  obtain ⟨X, hCFII⟩ := hMPU.exists_gauge_isMPUCanonicalFormII_of_isMPUCanonicalForm hcf
  refine ⟨K, MPOTensor.virtualSandwich (X : Matrix (Fin K) (Fin K) ℂ) W
    ((X⁻¹ : GL (Fin K) ℂ) : Matrix (Fin K) (Fin K) ℂ), hCFII, ⟨S.virtualSandwich X⟩, ?_⟩
  intro N hN
  exact (mpo_virtualSandwich _ W _ (Units.inv_mul X) N).trans (hmpo N hN)

/-- **One-site translation obstruction to presenting `standardFormTensorOfGates u v` as `blockOp 2`
of a one-site tensor.** For any one-site tensor `𝒰`, the periodic operator of `𝒰.blockOp 2` on
two pairs (four sites) is invariant under cyclic translation by one site. With `u = 1` and the
diagonal phase-flip gate `v = diag(-1, 1, 1, 1)` on two qubits, `standardFormTensorOfGates u v`
acts as `+1` on `|0, 0, 1, 1⟩` and as `-1` on its one-site shift `|1, 0, 0, 1⟩`, so no one-site
tensor `𝒰` of any bond dimension can realize the same periodic operators via `𝒰.blockOp 2`.
Conversely, `exists_isMPUCanonicalFormII_twoSiteStandardFormData` realizes `(u, v)` directly by a
canonical-form-II tensor on pairs. -/
theorem exists_standardFormGates_not_mpo_blockOp_two :
    ∃ (u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
      (v : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      u.IsUnitaryBetween ∧ v.IsUnitaryBetween ∧
      ¬ ∃ (D : ℕ) (𝒰 : MPTensor (Fin 2 × Fin 2) (Fin D)),
        ∀ N : ℕ, 0 < N → mpo (𝒰.blockOp 2) N = mpo (standardFormTensorOfGates u v) N := by
  let u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := 1
  let phase : Fin 2 × Fin 2 → ℂ := fun p ↦ if p = (0, 0) then (-1 : ℂ) else 1
  let v : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := Matrix.diagonal phase
  have hu : u.IsUnitaryBetween := by
    refine ⟨?_, ?_⟩
    · change uᴴ * u = 1; simp [u]
    · change u * uᴴ = 1; simp [u]
  have hv : v.IsUnitaryBetween := by
    have hv_herm : vᴴ = v := by
      ext p q
      simp only [Matrix.conjTranspose_apply, v, Matrix.diagonal_apply, phase]
      by_cases hpq : q = p
      · subst hpq
        split_ifs <;> norm_num
      · simp [hpq, Ne.symm hpq]
    have hmul : v * v = 1 := by
      ext p q
      simp only [v, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply, phase]
      by_cases hpq : p = q
      · subst hpq
        split_ifs <;> norm_num
      · simp [hpq]
    refine ⟨?_, ?_⟩
    · change vᴴ * v = 1; rw [hv_herm, hmul]
    · change v * vᴴ = 1; rw [hv_herm, hmul]
  refine ⟨u, v, hu, hv, ?_⟩
  rintro ⟨D, 𝒰, hmpo⟩
  -- Two 4-site configurations related by a 1-site cyclic shift:
  -- `σ₁ = [(0, 0), (1, 1)]` and `σ₂ = [(1, 0), (0, 1)]`.
  let σ₁ : Fin 2 → Fin 2 → Fin 2 := fun k _ ↦ if k = 0 then 0 else 1
  let σ₂ : Fin 2 → Fin 2 → Fin 2 := fun k j ↦ if k = j then 1 else 0
  -- For any 1-site tensor `𝒰`, `mpo (𝒰.blockOp 2) 2 σ₁ σ₁ = mpo (𝒰.blockOp 2) 2 σ₂ σ₂`
  -- by cyclicity of trace on the four single-site matrices.
  have hshift : mpo (𝒰.blockOp 2) 2 σ₁ σ₁ = mpo (𝒰.blockOp 2) 2 σ₂ σ₂ := by
    have hflat1 : List.ofFn (Kraus.blockConfigEquiv (Fin 2) 2 2 σ₁) = [0, 0, 1, 1] := by
      decide
    have hflat2 : List.ofFn (Kraus.blockConfigEquiv (Fin 2) 2 2 σ₂) = [1, 0, 0, 1] := by
      decide
    have h1 : mpo (𝒰.blockOp 2) 2 σ₁ σ₁ =
        Matrix.trace (𝒰 (0, 0) * 𝒰 (0, 0) * 𝒰 (1, 1) * 𝒰 (1, 1)) := by
      simp only [mpo_apply, mpoMatrixEntry, evalWord_blockOp_ofFn, hflat1]
      simp [evalWord, Matrix.mul_assoc]
    have h2 : mpo (𝒰.blockOp 2) 2 σ₂ σ₂ =
        Matrix.trace (𝒰 (1, 1) * 𝒰 (0, 0) * 𝒰 (0, 0) * 𝒰 (1, 1)) := by
      simp only [mpo_apply, mpoMatrixEntry, evalWord_blockOp_ofFn, hflat2]
      simp [evalWord, Matrix.mul_assoc]
    rw [h1, h2]
    simpa only [Matrix.mul_assoc] using
      Matrix.trace_mul_comm (𝒰 (0, 0) * 𝒰 (0, 0) * 𝒰 (1, 1)) (𝒰 (1, 1))
  -- Compute `mpo (standardFormTensorOfGates u v) 2` on `σ₁` and `σ₂` via the alternating circuit.
  have hcircuit := mpo_standardFormTensorOfGates u v hu hv 2
  have heval : ∀ σ : Fin 2 → Fin 2 → Fin 2,
      mpo (standardFormTensorOfGates u v) 2 σ σ =
        phase (σ 0 1, σ 1 0) * phase (σ 1 1, σ 0 0) := by
    intro σ
    let a : Fin 2 → Fin 2 × Fin 2 := fun k ↦ (σ k 0, σ k 1)
    have ha : (twoSitePairConfigEquiv (Fin 2) 2) a = σ := by
      ext k j
      fin_cases j <;> simp [twoSitePairConfigEquiv, a]
    have hEntry := congrFun (congrFun hcircuit a) a
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, ha] at hEntry
    rw [hEntry]
    have hunshift : twoSiteUnshiftedLayer (N := 2) u = 1 := by
      ext x y
      simp only [twoSiteUnshiftedLayer, Matrix.one_apply, u]
      by_cases hxy : x = y
      · subst hxy
        simp
      · simp only [hxy, ↓reduceIte]
        obtain ⟨k, hk⟩ : ∃ k : Fin 2, x k ≠ y k := Function.ne_iff.mp hxy
        exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
    rw [hunshift, Matrix.mul_one]
    simp only [twoSiteShiftedLayer, v, Matrix.diagonal_apply, Fin.prod_univ_two, a]
    simp
  have hEq2 := hmpo 2 (by omega)
  have h1 : mpo (𝒰.blockOp 2) 2 σ₁ σ₁ = 1 := by
    rw [hEq2, heval σ₁]
    simp [σ₁, phase]
  have h2 : mpo (𝒰.blockOp 2) 2 σ₂ σ₂ = -1 := by
    rw [hEq2, heval σ₂]
    simp [σ₂, phase]
  rw [h1, h2] at hshift
  norm_num at hshift

end MPOTensor
