/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.Ising.IsingDimension
public import TNLean.MPS.Examples.Ising.IsingFusionIsometries
public import TNLean.MPS.MPDO.Fusion.RegisterBoundaryTensor
import TNLean.MPS.MPDO.RFP.RFPViaTSGlobal

/-!
# The full Ising boundary tensors

For positive weights `λ_1, λ_ψ, λ_σ` let `B = λ_1 A_1 ⊕ λ_ψ A_ψ ⊕ λ_σ A_σ` be the weighted sum of
the Ising operator tensors, embedded in `ℂ⁴ ⊗ ℂ⁴`. The boundary tensor of the label `f` has the
site space `ℂ⁴ ⊗ P_f ⊗ ℂ⁴`, of dimension `48, 48, 64` for `f = 1, ψ, σ`, horizontal labels
`(h, r, t)` with `h < 10` and `r, t < 4`, and matrices

`M_f^{(h,r,t),(h',r',t')} = X_f^{h,r,t,h'} ⊗ E_{r't'}`,
`X_f^{h,r,t,h'} = ∑_k B^{hk}_{(r,·),(t,·)} ⊗ A_f^{k,h'}`.

The following is proved for these explicit tensors.

* `O_L(M_f) O_L(M_{f'}) = ∑_{b,c} λ_b^L N_{fbf'}^c O_L(M_c)` for every `L ≥ 1`, where `N_{fbf'}^c`
  is the multiplicity of `c` in `f ⊗ b ⊗ f'`.
* Let `d` be the quantum dimensions and `μ_f = d_f / (4 ∑_b λ_b d_b)`. The tensor with vertical
  tensor `⨁_f μ_f M_f`, of physical and bond dimension `160`, generates positive semidefinite
  operators of trace one at every length `L ≥ 1`, and trace-preserving completely positive maps
  exchange its one-site and two-site physical operators.

The letters and the embedding are determined by the F-symbols of arXiv:1511.08090, Appendix D.2:
a basis vector of `P_f` is a pair `(x, y)` of Ising labels with `N_{xy}^f > 0`, and it is sent to
the basis vector `(x, y)` of `ℂ⁴ ⊗ ℂ⁴`, except that the vector `(σ, σ)` of `P_ψ` is sent to
`(3, 3)`, because `(σ, σ)` is already used by `P_1`.

This is a project construction motivated by the question following Theorem 4.14 of
arXiv:1606.00608, lines 995--1010. It is described in
`docs/paper-gaps/tnlean_ising_three_object_twist_scope.tex`.

## Main definitions

* `IsingTwist.isingRegister`: the embedding of `P_1 ⊕ P_ψ ⊕ P_σ` in `ℂ⁴ ⊗ ℂ⁴`.
* `IsingTwist.isingBoundaryTensor`: the tensors `M_f`.
* `IsingTwist.isingBoundaryState`: the tensor with vertical tensor `⨁_f μ_f M_f`.

## Main results

* `IsingTwist.mpo_isingBoundaryTensor_mul`: the fusion of the boundary tensors.
* `IsingTwist.isRFPViaTS_isingBoundaryState`: the renormalization fixed point.
* `IsingTwist.isMPDO_isingBoundaryState`, `IsingTwist.trace_mpo_isingBoundaryState`: positivity
  and normalization.

## References

- [arXiv:1511.08090](https://arxiv.org/abs/1511.08090) -- N. Bultinck, M. Mariën,
  D. J. Williamson, M. B. Sahinoglu, J. Haegeman, F. Verstraete, *Anyons and matrix product
  operator algebras*
- [arXiv:1606.00608](https://arxiv.org/abs/1606.00608) -- J. I. Cirac, D. Pérez-García,
  N. Schuch, F. Verstraete, *Matrix product density operators: Renormalization fixed points and
  boundary theories*
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators ComplexOrder Kronecker

namespace IsingTwist

open MPOTensor

/-! ### The tensors -/

/-- The basis vector of `ℂ⁴ ⊗ ℂ⁴` assigned to a basis vector of `P_b`: its bond letters `(x, y)`,
except that the vector `(σ, σ)` of `P_ψ` is sent to `(3, 3)`. -/
def isingRegisterLabel (b : Fin 3) (z : Fin (isingDim b)) : Fin 4 × Fin 4 :=
  if b = 1 ∧ isingBondLetter b z = (2, 2) then (3, 3)
  else ((isingBondLetter b z).1.castSucc, (isingBondLetter b z).2.castSucc)

private theorem isingRegisterLabel_injective : ∀ (b b' : Fin 3) (z : Fin (isingDim b))
    (z' : Fin (isingDim b')), isingRegisterLabel b z = isingRegisterLabel b' z' →
      b = b' ∧ z.val = z'.val := by
  decide +kernel

/-- The embedding of the bond space `P_b` in `ℂ⁴ ⊗ ℂ⁴`. -/
def isingRegister (b : Fin 3) : Matrix (Fin 4 × Fin 4) (Fin (isingDim b)) ℂ :=
  Matrix.of fun s z ↦ if s = isingRegisterLabel b z then 1 else 0

theorem isingRegister_conjTranspose_mul_self (b : Fin 3) :
    (isingRegister b)ᴴ * isingRegister b = 1 := by
  ext z z'
  have h : isingRegisterLabel b z = isingRegisterLabel b z' ↔ z = z' :=
    ⟨fun h ↦ Fin.ext (isingRegisterLabel_injective _ _ _ _ h).2, fun h ↦ h ▸ rfl⟩
  simp [isingRegister, Matrix.mul_apply, Matrix.one_apply, apply_ite, h, eq_comm]

theorem isingRegister_conjTranspose_mul_of_ne (b b' : Fin 3) (hb : b ≠ b') :
    (isingRegister b)ᴴ * isingRegister b' = 0 := by
  ext z z'
  have h : isingRegisterLabel b' z' ≠ isingRegisterLabel b z := fun h ↦
    hb (isingRegisterLabel_injective _ _ _ _ h).1.symm
  simp [isingRegister, Matrix.mul_apply, apply_ite, h]

/-- The site space `ℂ⁴ ⊗ P_f ⊗ ℂ⁴`, enumerated lexicographically. -/
def isingSiteEquiv (f : Fin 3) : Fin (4 * isingDim f * 4) ≃ (Fin 4 × Fin (isingDim f)) × Fin 4 :=
  finProdFinEquiv.symm.trans (finProdFinEquiv.symm.prodCongr (Equiv.refl _))

/-- **The Ising boundary tensor** `M_f`, of bond dimension `48, 48, 64` for `f = 1, ψ, σ`, on the
horizontal labels `(h, r, t)`. -/
def isingBoundaryTensor (lam : Fin 3 → ℝ) (f : Fin 3) :
    MPTensor ((Fin 10 × Fin 4 × Fin 4) × (Fin 10 × Fin 4 × Fin 4)) (Fin (4 * isingDim f * 4)) :=
  fun v ↦ (boundaryTensor isingBlock isingRegister lam f v).submatrix
    (isingSiteEquiv f) (isingSiteEquiv f)

/-- The fusion decomposition of the Ising boundary tensors. -/
def isingBoundaryFusion {lam : Fin 3 → ℝ} (hlam : ∀ b, 0 < lam b) :
    FusionIsometries (isingBoundaryTensor lam) fun f f' c ↦
      Σ b : Fin 3, Σ e : Fin 3, Fin (isingFusion f b e) × Fin (isingFusion e f' c) :=
  (isingFusionIsometries.boundary hlam isingRegister_conjTranspose_mul_self
    isingRegister_conjTranspose_mul_of_ne).reindex isingSiteEquiv

/-- The multiplicity `N_{fbf'}^c` of `c` in `f ⊗ b ⊗ f'`. -/
def isingTripleFusion (f b f' c : Fin 3) : ℕ := ∑ e, isingFusion f b e * isingFusion e f' c

/-- **The fusion of the Ising boundary tensors.** At every positive length,
`O_L(M_f) O_L(M_{f'}) = ∑_{b,c} λ_b^L N_{fbf'}^c O_L(M_c)`. -/
theorem mpo_isingBoundaryTensor_mul {lam : Fin 3 → ℝ} (hlam : ∀ b, 0 < lam b) {L : ℕ}
    (hL : 0 < L) (f f' : Fin 3) :
    mpo (isingBoundaryTensor lam f) L * mpo (isingBoundaryTensor lam f') L =
      ∑ b, ∑ c, ((lam b : ℂ) ^ L * isingTripleFusion f b f' c) •
        mpo (isingBoundaryTensor lam c) L := by
  rw [(isingBoundaryFusion hlam).mpo_mul_mpo hL, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  simp [isingBoundaryFusion, FusionIsometries.reindex, FusionIsometries.boundary,
    isingFusionIsometries, IsMultiplicityFreeFSymbol.fusionIsometries, Fintype.sum_sigma,
    isingTripleFusion, Finset.mul_sum, mul_comm]

/-! ### The density operators -/

/-- The scale `4 ∑_b λ_b d_b` of the weights. -/
def isingBoundaryScale (lam : Fin 3 → ℝ) : ℝ := 4 * ∑ b, lam b * isingDimension b

/-- The weights `μ_f = d_f / (4 ∑_b λ_b d_b)`. -/
def isingBoundaryWeight (lam : Fin 3 → ℝ) (f : Fin 3) : ℝ :=
  isingDimension f / isingBoundaryScale lam

theorem isingBoundaryScale_pos {lam : Fin 3 → ℝ} (hlam : ∀ b, 0 < lam b) :
    0 < isingBoundaryScale lam :=
  mul_pos (by norm_num) (Finset.sum_pos (fun b _ ↦ mul_pos (hlam b) (isingDimension_pos b))
    Finset.univ_nonempty)

theorem isingBoundaryWeight_pos {lam : Fin 3 → ℝ} (hlam : ∀ b, 0 < lam b) (f : Fin 3) :
    0 < isingBoundaryWeight lam f :=
  div_pos (isingDimension_pos f) (isingBoundaryScale_pos hlam)

/-- The enumeration of the horizontal labels `(h, r, t)`. -/
def isingHorizontalEquiv : Fin 160 ≃ Fin 10 × Fin 4 × Fin 4 :=
  (finProdFinEquiv (m := 10) (n := 16)).symm.trans
    ((Equiv.refl _).prodCongr (finProdFinEquiv (m := 4) (n := 4)).symm)

/-- The enumeration of the sum of the site spaces, `160 = 48 + 48 + 64`. -/
def isingTotalSiteEquiv : Fin 160 ≃ Σ f : Fin 3, Fin (4 * isingDim f * 4) :=
  (finCongr (by decide)).trans (finSigmaFinEquiv (n := fun f : Fin 3 ↦ 4 * isingDim f * 4)).symm

/-- **The Ising boundary state**: the tensor of physical and bond dimension `160` whose vertical
tensor is `⨁_f μ_f M_f`. -/
def isingBoundaryState (lam : Fin 3 → ℝ) : MPOTensor 160 160 :=
  ofVerticalSum (isingBoundaryTensor lam) (isingBoundaryWeight lam) isingTotalSiteEquiv
    isingHorizontalEquiv

/-- The weights are reproduced by the fusion of two boundary tensors: the quantum dimensions are a
character of the fusion ring, and `∑_e d_e² = 4`. -/
private theorem sum_isingBoundaryWeight {lam : Fin 3 → ℝ} (hlam : ∀ b, 0 < lam b) (c : Fin 3) :
    ∑ f, ∑ f', ∑ x : Σ b : Fin 3, Σ e : Fin 3, Fin (isingFusion f b e) × Fin (isingFusion e f' c),
      isingBoundaryWeight lam f * isingBoundaryWeight lam f' *
        (isingBoundaryFusion hlam).weight x = isingBoundaryWeight lam c := by
  have hcomm : ∀ a b c : Fin 3, isingFusion a b c = isingFusion b a c := by decide +kernel
  have hd : ∑ e, isingDimension e * isingDimension e = 4 := by
    simp [Fin.sum_univ_three, isingDimension]
    norm_num
  have hs := (isingBoundaryScale_pos hlam).ne'
  have hleft : ∀ b e, ∑ f, isingDimension f * (isingFusion f b e : ℝ) =
      isingDimension b * isingDimension e := fun b e ↦ by
    rw [← isingFusion_dimension_relation]
    exact Finset.sum_congr rfl fun f _ ↦ by rw [hcomm f b e, mul_comm]
  have hright : ∀ e, ∑ f', isingDimension f' * (isingFusion e f' c : ℝ) =
      isingDimension e * isingDimension c := fun e ↦ by
    rw [← isingFusion_dimension_relation]
    exact Finset.sum_congr rfl fun f' _ ↦ mul_comm _ _
  have hsum : ∀ f f', ∑ x : Σ b : Fin 3, Σ e : Fin 3,
        Fin (isingFusion f b e) × Fin (isingFusion e f' c),
      isingBoundaryWeight lam f * isingBoundaryWeight lam f' *
        (isingBoundaryFusion hlam).weight x =
      ∑ b, ∑ e, (isingBoundaryScale lam ^ 2)⁻¹ * (lam b *
        ((isingDimension f * isingFusion f b e) * (isingDimension f' * isingFusion e f' c))) :=
    fun f f' ↦ by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp only [isingBoundaryFusion, FusionIsometries.reindex, FusionIsometries.boundary,
        isingFusionIsometries, IsMultiplicityFreeFSymbol.fusionIsometries, isingBoundaryWeight,
        mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
      field_simp
  simp only [hsum]
  calc _ = (isingBoundaryScale lam ^ 2)⁻¹ * ∑ b, lam b * ∑ e,
        (∑ f, isingDimension f * (isingFusion f b e : ℝ)) *
          ∑ f', isingDimension f' * (isingFusion e f' c : ℝ) := by
        simp only [Fin.sum_univ_three]
        ring
    _ = _ := by
        have h : ∀ b, lam b * ∑ e, isingDimension b * isingDimension e *
            (isingDimension e * isingDimension c) = 4 * (lam b * isingDimension b) *
              isingDimension c := fun b ↦ by
          rw [← hd, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun e _ ↦ by ring
        simp only [hleft, hright, h]
        rw [← Finset.sum_mul, ← Finset.mul_sum, isingBoundaryWeight]
        change _ * (isingBoundaryScale lam * _) = _
        field_simp

/-- **The Ising boundary state is a renormalization fixed point**: trace-preserving completely
positive maps exchange its one-site and two-site physical operators, as in arXiv:1606.00608,
Definition 4.1, lines 645--660. -/
theorem isRFPViaTS_isingBoundaryState {lam : Fin 3 → ℝ} (hlam : ∀ b, 0 < lam b) :
    IsRFPViaTS (isingBoundaryState lam) :=
  (isingBoundaryFusion hlam).isRFPViaTS (isingBoundaryWeight_pos hlam)
    (sum_isingBoundaryWeight hlam) isingTotalSiteEquiv isingHorizontalEquiv

private theorem sum_isingBlockLetterZ_diag : ∀ (c : Fin 3) (p q : Fin (isingDim c)),
    ∑ h, isingBlockLetterZ c (h, h) p q =
      if c = 0 then (if p.val = 2 ∧ q.val = 2 then 2 else 1) else 0 := by
  decide +kernel

/-- The one-site operators of the three Ising tensors: a positive matrix for the unit, and zero for
`ψ` and `σ`. -/
private theorem sum_isingBlock_diag_one :
    ∑ h, isingBlock 0 (h, h) = !![1, 1, 1; 1, 1, 1; 1, 1, 2] := by
  ext p q
  have h := congrArg zsqrt2ToComplex (sum_isingBlockLetterZ_diag 0 p q)
  rw [map_sum] at h
  rw [Matrix.sum_apply]
  refine Eq.trans h ?_
  fin_cases p <;> fin_cases q <;>
    first | exact map_one zsqrt2ToComplex | exact map_ofNat zsqrt2ToComplex 2

private theorem sum_isingBlock_diag_of_ne (c : Fin 3) (hc : c ≠ 0) :
    ∑ h, isingBlock c (h, h) = 0 := by
  ext p q
  have h := congrArg zsqrt2ToComplex (sum_isingBlockLetterZ_diag c p q)
  rw [map_sum, ite_eq_right hc, map_zero] at h
  rw [Matrix.sum_apply, Matrix.zero_apply]
  fin_cases c
  · exact absurd rfl hc
  · exact h
  · refine Eq.trans (Finset.mul_sum _ _ _).symm (mul_eq_zero_of_right _ h)

private theorem sum_isingBlock_diag_posSemidef (c : Fin 3) :
    (∑ h, isingBlock c (h, h)).PosSemidef := by
  by_cases hc : c = 0
  · subst hc
    rw [sum_isingBlock_diag_one]
    have h : (!![1, 1, 1; 1, 1, 1; 1, 1, 2] : Matrix (Fin 3) (Fin 3) ℂ) =
        Matrix.vecMulVec ![1, 1, 1] (star ![1, 1, 1]) +
          Matrix.vecMulVec ![0, 0, 1] (star ![0, 0, 1]) := by
      ext i j
      rw [Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.vecMulVec_apply]
      fin_cases i <;> fin_cases j <;> norm_num
    rw [h]
    exact (Matrix.posSemidef_vecMulVec_self_star _).add (Matrix.posSemidef_vecMulVec_self_star _)
  · rw [sum_isingBlock_diag_of_ne c hc]
    exact Matrix.PosSemidef.zero

private theorem sum_isingBoundaryTensor_diag (lam : Fin 3 → ℝ) (f : Fin 3) :
    ∑ i, isingBoundaryTensor lam f (i, i) =
      (∑ i, boundaryTensor isingBlock isingRegister lam f (i, i)).submatrix
        (isingSiteEquiv f) (isingSiteEquiv f) := by
  ext
  simp [isingBoundaryTensor, Matrix.sum_apply]

/-- **The Ising boundary state generates density operators**: its periodic operators are positive
semidefinite at every positive length. -/
theorem isMPDO_isingBoundaryState {lam : Fin 3 → ℝ} (hlam : ∀ b, 0 < lam b) :
    IsMPDO (isingBoundaryState lam) := by
  refine (isRFPViaTS_isingBoundaryState hlam).isMPDO_of_mpo_one_posSemidef
    (mpo_ofVerticalSum_one_posSemidef (fun f ↦ (isingBoundaryWeight_pos hlam f).le) (fun f ↦ ?_)
      _ _)
  rw [sum_isingBoundaryTensor_diag]
  exact (isingFusionIsometries.sum_boundaryTensor_diag_posSemidef (fun b ↦ (hlam b).le)
    sum_isingBlock_diag_posSemidef f).submatrix _

/-- **Normalization**: the periodic operators of the Ising boundary state have trace one at every
positive length. -/
theorem trace_mpo_isingBoundaryState {lam : Fin 3 → ℝ} (hlam : ∀ b, 0 < lam b) {L : ℕ}
    (hL : 0 < L) : (mpo (isingBoundaryState lam) L).trace = 1 := by
  have htr : ∀ c, (∑ h, isingBlock c (h, h)).trace = if c = 0 then 4 else 0 := fun c ↦ by
    by_cases hc : c = 0
    · subst hc
      rw [sum_isingBlock_diag_one, ite_eq_left rfl]
      exact (Matrix.trace_fin_three _).trans (by norm_num)
    · rw [sum_isingBlock_diag_of_ne c hc, ite_eq_right hc, Matrix.trace_zero]
  have hunit : ∀ b f : Fin 3, isingFusion b f 0 = if b = f then 1 else 0 := by decide +kernel
  have hf : ∀ f, (∑ i, isingBoundaryTensor lam f (i, i)).trace = 4 * (lam f : ℂ) := fun f ↦ by
    rw [sum_isingBoundaryTensor_diag, Matrix.trace_submatrix_equiv,
      isingFusionIsometries.trace_sum_boundaryTensor_diag isingRegister_conjTranspose_mul_self]
    simp only [htr, isingFusionIsometries, IsMultiplicityFreeFSymbol.fusionIsometries, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, nsmul_eq_mul, smul_ite, hunit]
    simp [mul_comm]
  rw [(isRFPViaTS_isingBoundaryState hlam).trace_mpo_eq hL, isingBoundaryState,
    trace_mpo_ofVerticalSum_one]
  simp only [hf]
  have hs := (isingBoundaryScale_pos hlam).ne'
  have h : ∑ f, isingBoundaryWeight lam f * (4 * lam f) = 1 := by
    calc _ = (4 * ∑ f, lam f * isingDimension f) / isingBoundaryScale lam := by
          rw [Finset.mul_sum, Finset.sum_div]
          exact Finset.sum_congr rfl fun f _ ↦ by rw [isingBoundaryWeight]; ring
      _ = 1 := div_self hs
  exact_mod_cast congrArg (fun x : ℝ ↦ (x : ℂ)) h

end IsingTwist
