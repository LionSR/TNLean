/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.StandardForm.RawBlockedSourceFactorTransport
import QICLean.Analysis.FunctionalCalculus.CfcUnitaryConjugation
import QICLean.Analysis.Isometry.UnitaryKronecker
import TNLean.MPS.CanonicalForm.SimpleMPU.SimpleBlocking
import TNLean.MPS.MPU.CanonicalForm.ReducedCanonicalRepresentative
import TNLean.MPS.MPU.CanonicalForm.TransferStabilizationConverse
import TNLean.MPS.MPU.Simple.CanonicalFormBlocking
import TNLean.MPS.MPU.Simple.SourceVCompleteNetwork
import TNLean.MPS.MPU.StandardForm.RawBlockedReducedCFII

/-!
# Unconditional two-site standard form, cross-bond gate transport, and composition transport

This module develops the direct structural consequences of the raw blocked two-sided
$(L, R)$-weighted source-factor transport theorem (`RawBlockedSourceFactorTransport.lean`)
for arbitrary, possibly nonminimal, matrix product unitaries:

1. **Unconditional gate unitarity and literal two-site standard form:** for every
   arbitrary MPU `U` (physical dimension $d > 0$, bond dimension $D \ge 1$) and every
   blocking length $k \ge 3 D^2$ or $k = D^4$, both raw two-sided gates
   $u^{(L, R)}(U_k)$ and $v^{(L, R)}(U_k)$ are strictly unitary and furnish a literal
   `TwoSiteStandardFormData` for `(U.blockOp k).blockOp 2` without first passing to a
   canonical-form-II representative.
2. **Cross-bond unitary gate transport across unequal bond dimensions:** any two
   arbitrary (possibly nonminimal) MPUs `U₁` (bond dimension $D_1$) and `U₂` (bond
   dimension $D_2$) generating the same positive-length periodic MPOs have unitarily
   intertwined raw two-sided gates at every $k \ge \max(3 D_1^2, 3 D_2^2)$ and at
   $k = (\max(D_1, D_2))^4$:
   $$
     u_2 = (x \otimes y)\,\operatorname{reindex}_{e_\ell \times e_r}(u_1), \qquad
     v_2 = \operatorname{reindex}_{e_r \times e_\ell}(v_1)\,(y^\dagger \otimes x^\dagger).
   $$
3. **Nonminimal composition transport:** for arbitrary (possibly nonminimal) MPUs `U₁`
   and `U₂`, the raw two-sided factors of `(MPOTensor.mulTensor U₁ U₂).blockOp k` at
   $k \ge 3 (D_1 D_2)^2$ and at $k = (D_1 D_2)^4$ both furnish a literal two-site
   standard form and transport unitarily onto the selected canonical-form-II factors of
   any canonical-form-II representative `V` of `MPOTensor.mulTensor U₁ U₂`.

## Main results

* `MPOTensor.TwoSidedSourceFactorTransport.sourceU_isUnitaryBetween`,
  `MPOTensor.TwoSidedSourceFactorTransport.sourceV_isUnitaryBetween`
* `MPOTensor.IsMPU.twoSided_sourceGates_blockOp_isUnitary_of_three_sq_le`,
  `MPOTensor.IsMPU.twoSided_sourceGates_blockOp_isUnitary_pow_four`
* `MPOTensor.IsMPU.exists_raw_twoSided_twoSiteStandardFormData_of_three_sq_le`,
  `MPOTensor.IsMPU.exists_raw_twoSided_twoSiteStandardFormData_pow_four`
* `MPOTensor.IsMPU.exists_twoSided_sourceGate_unitary_gauges_of_mpo_eq_of_three_sq_le`,
  `MPOTensor.IsMPU.exists_twoSided_sourceGate_unitary_gauges_of_mpo_eq_pow_four`
* `MPOTensor.IsMPU.exists_twoSided_mulTensor_sourceFactor_transport_of_three_sq_le`,
  `MPOTensor.IsMPU.exists_twoSided_mulTensor_sourceFactor_transport_pow_four`

## References

* Cirac--Pérez-García--Schuch--Verstraete, arXiv:1703.09188, Section III--IV
  (`StandardForm`, Theorem `FundamentalMPU`).
* `docs/paper-gaps/mpu_canonical_form_full_support.tex`.
-/

@[expose] public section

open scoped Matrix Kronecker ComplexOrder

namespace MPOTensor

/-! ### Unitarity transfer and gate-gauge composition -/

section UnitarityTransfer

private theorem compose_twoSided_gate_transport
    {β : Type*} [Fintype β] [DecidableEq β] {D₁ D₂ E : ℕ}
    {W₁ : MPTensor (β × β) (Fin D₁)} {L₁ R₁ Q₁ : Matrix (Fin D₁) (Fin D₁) ℂ}
    {F₁ : TwoSidedSourceFactors W₁ L₁ R₁}
    {W₂ : MPTensor (β × β) (Fin D₂)} {L₂ R₂ Q₂ : Matrix (Fin D₂) (Fin D₂) ℂ}
    {F₂ : TwoSidedSourceFactors W₂ L₂ R₂}
    {V : MPTensor (β × β) (Fin E)} {ρ : Matrix (Fin E) (Fin E) ℂ}
    {SV : SourceFactors V ρ}
    (tr₁ : TwoSidedSourceFactorTransport F₁ Q₁ SV)
    (tr₂ : TwoSidedSourceFactorTransport F₂ Q₂ SV) :
    ∃ (er : Fin r[W₁] ≃ Fin r[W₂]) (el : Fin ℓ[W₁] ≃ Fin ℓ[W₂])
      (x : Matrix.unitaryGroup (Fin ℓ[W₂]) ℂ) (y : Matrix.unitaryGroup (Fin r[W₂]) ℂ),
      F₂.sourceU = ((x : Matrix (Fin ℓ[W₂]) (Fin ℓ[W₂]) ℂ) ⊗ₖ
          (y : Matrix (Fin r[W₂]) (Fin r[W₂]) ℂ)) *
        Matrix.reindex (Equiv.prodCongr el er) (Equiv.refl _) F₁.sourceU ∧
      F₂.sourceV =
        Matrix.reindex (Equiv.refl _) (Equiv.prodCongr er el) F₁.sourceV *
          ((y : Matrix (Fin r[W₂]) (Fin r[W₂]) ℂ)ᴴ ⊗ₖ
            (x : Matrix (Fin ℓ[W₂]) (Fin ℓ[W₂]) ℂ)ᴴ) := by
  let er : Fin r[W₁] ≃ Fin r[W₂] := tr₁.er.trans tr₂.er.symm
  let el : Fin ℓ[W₁] ≃ Fin ℓ[W₂] := tr₁.el.trans tr₂.el.symm
  let x : Matrix.unitaryGroup (Fin ℓ[W₂]) ℂ :=
    ⟨Matrix.reindex tr₂.el.symm tr₂.el.symm
        ((tr₂.W₂ * tr₁.W₂⁻¹ : Matrix.unitaryGroup (Fin ℓ[V]) ℂ) :
          Matrix (Fin ℓ[V]) (Fin ℓ[V]) ℂ),
      Matrix.reindex_mem_unitaryGroup tr₂.el.symm _ (tr₂.W₂ * tr₁.W₂⁻¹).property⟩
  let y : Matrix.unitaryGroup (Fin r[W₂]) ℂ :=
    ⟨Matrix.reindex tr₂.er.symm tr₂.er.symm
        ((tr₂.W₁ * tr₁.W₁⁻¹ : Matrix.unitaryGroup (Fin r[V]) ℂ) :
          Matrix (Fin r[V]) (Fin r[V]) ℂ),
      Matrix.reindex_mem_unitaryGroup tr₂.er.symm _ (tr₂.W₁ * tr₁.W₁⁻¹).property⟩
  have huV : SourceFactors.sourceU V SV =
      ((tr₁.W₂ : Matrix (Fin ℓ[V]) (Fin ℓ[V]) ℂ)ᴴ ⊗ₖ
        (tr₁.W₁ : Matrix (Fin r[V]) (Fin r[V]) ℂ)ᴴ) *
        Matrix.reindex (Equiv.prodCongr tr₁.el tr₁.er) (Equiv.refl _) F₁.sourceU := by
    rw [tr₁.sourceU_eq, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
      Matrix.conjTranspose_mul_unitary, Matrix.conjTranspose_mul_unitary,
      Matrix.one_kronecker_one, Matrix.one_mul]
  have hvV : SourceFactors.sourceV V SV =
      Matrix.reindex (Equiv.refl _) (Equiv.prodCongr tr₁.er tr₁.el) F₁.sourceV *
        ((tr₁.W₁ : Matrix (Fin r[V]) (Fin r[V]) ℂ) ⊗ₖ
          (tr₁.W₂ : Matrix (Fin ℓ[V]) (Fin ℓ[V]) ℂ)) := by
    rw [tr₁.sourceV_eq, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
      Matrix.conjTranspose_mul_unitary, Matrix.conjTranspose_mul_unitary,
      Matrix.one_kronecker_one, Matrix.mul_one]
  refine ⟨er, el, x, y, ?_, ?_⟩
  · have hu2 : Matrix.reindex (Equiv.prodCongr tr₂.el tr₂.er) (Equiv.refl _) F₂.sourceU =
        (((tr₂.W₂ * tr₁.W₂⁻¹ : Matrix.unitaryGroup (Fin ℓ[V]) ℂ) :
            Matrix (Fin ℓ[V]) (Fin ℓ[V]) ℂ) ⊗ₖ
          ((tr₂.W₁ * tr₁.W₁⁻¹ : Matrix.unitaryGroup (Fin r[V]) ℂ) :
            Matrix (Fin r[V]) (Fin r[V]) ℂ)) *
          Matrix.reindex (Equiv.prodCongr tr₁.el tr₁.er) (Equiv.refl _) F₁.sourceU := by
      rw [tr₂.sourceU_eq, huV, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul]
      simp [Matrix.UnitaryGroup.inv_val, Matrix.star_eq_conjTranspose]
    ext ⟨l, q⟩ ij
    have h := congrArg (fun M => M (tr₂.el l, tr₂.er q) ij) hu2
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodCongr_symm,
      Equiv.prodCongr_apply, Prod.map_apply, Equiv.symm_apply_apply, Equiv.refl_symm,
      Equiv.refl_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply] at h
    rw [h]
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
      Prod.map_apply, Equiv.refl_symm, Equiv.refl_apply, x, y]
    refine (Fintype.sum_equiv tr₂.el _ _ fun l' => Fintype.sum_equiv tr₂.er _ _ fun q' => ?_).symm
    simp [el, er]
  · have hv2 : Matrix.reindex (Equiv.refl _) (Equiv.prodCongr tr₂.er tr₂.el) F₂.sourceV =
        Matrix.reindex (Equiv.refl _) (Equiv.prodCongr tr₁.er tr₁.el) F₁.sourceV *
          (((tr₂.W₁ * tr₁.W₁⁻¹ : Matrix.unitaryGroup (Fin r[V]) ℂ) :
              Matrix (Fin r[V]) (Fin r[V]) ℂ)ᴴ ⊗ₖ
            ((tr₂.W₂ * tr₁.W₂⁻¹ : Matrix.unitaryGroup (Fin ℓ[V]) ℂ) :
              Matrix (Fin ℓ[V]) (Fin ℓ[V]) ℂ)ᴴ) := by
      rw [tr₂.sourceV_eq, hvV, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul]
      simp [Matrix.UnitaryGroup.inv_val, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul]
    ext ij ⟨q, l⟩
    have h := congrArg (fun M => M ij (tr₂.er q, tr₂.el l)) hv2
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodCongr_symm,
      Equiv.prodCongr_apply, Prod.map_apply, Equiv.symm_apply_apply, Equiv.refl_symm,
      Equiv.refl_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply] at h
    rw [h]
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
      Prod.map_apply, Equiv.refl_symm, Equiv.refl_apply, Matrix.conjTranspose_apply, x, y]
    refine (Fintype.sum_equiv tr₂.er _ _ fun q' => Fintype.sum_equiv tr₂.el _ _ fun l' => ?_).symm
    simp [el, er]

end UnitarityTransfer

/-! ### Unitarity transfer from `TwoSidedSourceFactorTransport` -/

/-- If `tr` transports raw two-sided source factors onto canonical factors whose gate `u`
is unitary, then the raw two-sided gate `F.sourceU` is strictly unitary. -/
theorem TwoSidedSourceFactorTransport.sourceU_isUnitaryBetween
    {β : Type*} [Fintype β] [DecidableEq β] {D E : ℕ}
    {W : MPTensor (β × β) (Fin D)} {L R Q : Matrix (Fin D) (Fin D) ℂ}
    {F : TwoSidedSourceFactors W L R}
    {V : MPTensor (β × β) (Fin E)} {ρ : Matrix (Fin E) (Fin E) ℂ}
    {SV : SourceFactors V ρ}
    (tr : TwoSidedSourceFactorTransport F Q SV)
    (huV : (SourceFactors.sourceU V SV).IsUnitaryBetween) :
    F.sourceU.IsUnitaryBetween := by
  have hW : ((tr.W₂ : Matrix (Fin ℓ[V]) (Fin ℓ[V]) ℂ) ⊗ₖ
      (tr.W₁ : Matrix (Fin r[V]) (Fin r[V]) ℂ)).IsUnitaryBetween :=
    (Matrix.isUnitaryBetween_coe_unitaryGroup tr.W₂).kronecker _ _
      (Matrix.isUnitaryBetween_coe_unitaryGroup tr.W₁)
  have hre : (Matrix.reindex (Equiv.prodCongr tr.el tr.er) (Equiv.refl _)
      F.sourceU).IsUnitaryBetween := tr.sourceU_eq ▸ hW.mul _ _ huV
  simpa only [Matrix.reindex_apply, Matrix.submatrix_submatrix, Equiv.symm_symm,
    Equiv.symm_comp_self, Equiv.refl_symm, Equiv.coe_refl, Function.id_comp,
    Matrix.submatrix_id_id] using
    hre.reindex _ (Equiv.prodCongr tr.el tr.er).symm (Equiv.refl _)

/-- If `tr` transports raw two-sided source factors onto canonical factors whose gate `v`
is unitary, then the raw two-sided gate `F.sourceV` is strictly unitary. -/
theorem TwoSidedSourceFactorTransport.sourceV_isUnitaryBetween
    {β : Type*} [Fintype β] [DecidableEq β] {D E : ℕ}
    {W : MPTensor (β × β) (Fin D)} {L R Q : Matrix (Fin D) (Fin D) ℂ}
    {F : TwoSidedSourceFactors W L R}
    {V : MPTensor (β × β) (Fin E)} {ρ : Matrix (Fin E) (Fin E) ℂ}
    {SV : SourceFactors V ρ}
    (tr : TwoSidedSourceFactorTransport F Q SV)
    (hvV : (SourceFactors.sourceV V SV).IsUnitaryBetween) :
    F.sourceV.IsUnitaryBetween := by
  have hW : ((tr.W₁ : Matrix (Fin r[V]) (Fin r[V]) ℂ)ᴴ ⊗ₖ
      (tr.W₂ : Matrix (Fin ℓ[V]) (Fin ℓ[V]) ℂ)ᴴ).IsUnitaryBetween :=
    (Matrix.isUnitaryBetween_star_coe_unitaryGroup tr.W₁).kronecker _ _
      (Matrix.isUnitaryBetween_star_coe_unitaryGroup tr.W₂)
  have hre : (Matrix.reindex (Equiv.refl _) (Equiv.prodCongr tr.er tr.el)
      F.sourceV).IsUnitaryBetween := tr.sourceV_eq ▸ hvV.mul _ _ hW
  simpa only [Matrix.reindex_apply, Matrix.submatrix_submatrix, Equiv.symm_symm,
    Equiv.symm_comp_self, Equiv.refl_symm, Equiv.coe_refl, Function.id_comp,
    Matrix.submatrix_id_id] using
    hre.reindex _ (Equiv.refl _) (Equiv.prodCongr tr.er tr.el).symm

/-! ### Unconditional gate unitarity and raw two-site standard form -/

section RawGatesAndStandardForm

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-- **Unconditional unitarity of raw two-sided blocked source gates ($k \ge 3 D^2$).** -/
theorem IsMPU.twoSided_sourceGates_blockOp_isUnitary_of_three_sq_le [Nonempty α]
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPU U) {k : ℕ} (hk : 3 * D * D ≤ k)
    {L R : Matrix (Fin D) (Fin D) ℂ} (hL : L.PosSemidef) (hR : R.PosSemidef)
    (hT : ∀ X, Kraus.mapLM (normalizedFlattening (U.blockOp k)) X =
      Matrix.trace (L * X) • R)
    (S₁ : SourceCutSVD (sourceCutM₁ (U.blockOp k)) r[U.blockOp k])
    (S₂ : SourceCutSVD (sourceCutM₂ (U.blockOp k)) ℓ[U.blockOp k])
    (hG₁ : (twoSidedSourceGram₁Of S₁ R).PosDef)
    (hG₂ : (twoSidedSourceGram₂Of S₂ L).PosDef) :
    (twoSidedSourceFactorsOf S₁ S₂ L R hG₁ hG₂).sourceU.IsUnitaryBetween ∧
      (twoSidedSourceFactorsOf S₁ S₂ L R hG₁ hG₂).sourceV.IsUnitaryBetween := by
  have : NeZero D := hU.neZero_bond
  have hk0 : 0 < k := by nlinarith [NeZero.pos D]
  obtain ⟨E, _, V, hV, hEle, hmpo⟩ := hU.exists_reduced_cfii_representative
  have : NeZero E := hV.isMPU.neZero_bond
  obtain ⟨tr⟩ :=
    hU.exists_twoSided_raw_sourceFactor_transport_to_canonicalFormII_of_three_sq_le
      hk hL hR hT S₁ S₂ hG₁ hG₂ hV hmpo
  let hVk := hV.blockOp k hk0
  have hSimpleVk : IsMPUSimple (V.blockOp k) :=
    hV.isMPU.blockOp_isMPUSimple_of_sq_le (by nlinarith)
  have huV : (SourceFactors.sourceU (V.blockOp k)
      (sourceFactors (V.blockOp k) hV.ρ hV.ρ_posDef)).IsUnitaryBetween := by
    simpa only [sourceFactors_sourceU] using (hVk.isMPUSimple_tfae.out 1 3).mp hSimpleVk
  have hvV : (SourceFactors.sourceV (V.blockOp k)
      (sourceFactors (V.blockOp k) hV.ρ hV.ρ_posDef)).IsUnitaryBetween := by
    simpa only [sourceFactors_sourceV] using (hVk.isMPUSimple_tfae.out 1 4).mp hSimpleVk
  exact ⟨tr.sourceU_isUnitaryBetween huV, tr.sourceV_isUnitaryBetween hvV⟩

/-- **Unconditional unitarity of raw two-sided blocked source gates at $k = D^4$.** -/
theorem IsMPU.twoSided_sourceGates_blockOp_isUnitary_pow_four [Nonempty α]
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPU U)
    {L R : Matrix (Fin D) (Fin D) ℂ} (hL : L.PosSemidef) (hR : R.PosSemidef)
    (hT : ∀ X, Kraus.mapLM (normalizedFlattening (U.blockOp (D ^ 4))) X =
      Matrix.trace (L * X) • R)
    (S₁ : SourceCutSVD (sourceCutM₁ (U.blockOp (D ^ 4))) r[U.blockOp (D ^ 4)])
    (S₂ : SourceCutSVD (sourceCutM₂ (U.blockOp (D ^ 4))) ℓ[U.blockOp (D ^ 4)])
    (hG₁ : (twoSidedSourceGram₁Of S₁ R).PosDef)
    (hG₂ : (twoSidedSourceGram₂Of S₂ L).PosDef) :
    (twoSidedSourceFactorsOf S₁ S₂ L R hG₁ hG₂).sourceU.IsUnitaryBetween ∧
      (twoSidedSourceFactorsOf S₁ S₂ L R hG₁ hG₂).sourceV.IsUnitaryBetween := by
  have : NeZero D := hU.neZero_bond
  have hk0 : 0 < D ^ 4 := pow_pos (NeZero.pos D) 4
  obtain ⟨E, _, V, hV, hEle, hmpo⟩ := hU.exists_reduced_cfii_representative
  have : NeZero E := hV.isMPU.neZero_bond
  obtain ⟨tr⟩ :=
    hU.exists_twoSided_raw_sourceFactor_transport_to_canonicalFormII_pow_four
      hL hR hT S₁ S₂ hG₁ hG₂ hV hmpo
  let hVk := hV.blockOp (D ^ 4) hk0
  have hEsq : E * E ≤ D ^ 4 := by
    have hDsq : D * D ≤ D ^ 4 := by
      rw [show D ^ 4 = (D * D) * (D * D) by ring]
      exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (NeZero.pos D) (NeZero.pos D))
    exact (Nat.mul_le_mul hEle hEle).trans hDsq
  have hSimpleVk : IsMPUSimple (V.blockOp (D ^ 4)) :=
    hV.isMPU.blockOp_isMPUSimple_of_sq_le hEsq
  have huV : (SourceFactors.sourceU (V.blockOp (D ^ 4))
      (sourceFactors (V.blockOp (D ^ 4)) hV.ρ hV.ρ_posDef)).IsUnitaryBetween := by
    simpa only [sourceFactors_sourceU] using (hVk.isMPUSimple_tfae.out 1 3).mp hSimpleVk
  have hvV : (SourceFactors.sourceV (V.blockOp (D ^ 4))
      (sourceFactors (V.blockOp (D ^ 4)) hV.ρ hV.ρ_posDef)).IsUnitaryBetween := by
    simpa only [sourceFactors_sourceV] using (hVk.isMPUSimple_tfae.out 1 4).mp hSimpleVk
  exact ⟨tr.sourceU_isUnitaryBetween huV, tr.sourceV_isUnitaryBetween hvV⟩

/-- **Unconditional raw two-sided two-site standard form ($k \ge 3 D^2$).**
For any arbitrary (possibly nonminimal) MPU `U` and every $k \ge 3 D^2$, the raw blocked
tensor `U.blockOp k` admits a PSD trace pair `(L, R)` whose two-sided source factors
furnish a literal `TwoSiteStandardFormData` for `(U.blockOp k).blockOp 2`. -/
theorem IsMPU.exists_raw_twoSided_twoSiteStandardFormData_of_three_sq_le [Nonempty α]
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPU U) {k : ℕ} (hk : 3 * D * D ≤ k) :
    ∃ (L R : Matrix (Fin D) (Fin D) ℂ) (_ : L.PosSemidef) (_ : R.PosSemidef)
      (hG₁ : (twoSidedSourceGram₁Of (sourceSVD₁ (U.blockOp k)) R).PosDef)
      (hG₂ : (twoSidedSourceGram₂Of (sourceSVD₂ (U.blockOp k)) L).PosDef),
      (∀ X, Kraus.mapLM (normalizedFlattening (U.blockOp k)) X =
        Matrix.trace (L * X) • R) ∧
      Nonempty (TwoSiteStandardFormData ((U.blockOp k).blockOp 2)
        (twoSidedSourceFactors (U.blockOp k) L R hG₁ hG₂).sourceU
        (twoSidedSourceFactors (U.blockOp k) L R hG₁ hG₂).sourceV) := by
  have : NeZero D := hU.neZero_bond
  have hk' : D * D ≤ k := by linarith
  obtain ⟨L, R, hL, hR, hT⟩ := hU.exists_posSemidef_trace_pair_blockOp_of_sq_le hk'
  obtain ⟨hG₁, hG₂⟩ := hU.twoSidedSourceGrams_blockOp_posDef_of_three_sq_le hk hL hR hT
    (sourceSVD₁ (U.blockOp k)) (sourceSVD₂ (U.blockOp k))
  obtain ⟨hu, hv⟩ := hU.twoSided_sourceGates_blockOp_isUnitary_of_three_sq_le hk hL hR hT
    (sourceSVD₁ (U.blockOp k)) (sourceSVD₂ (U.blockOp k)) hG₁ hG₂
  exact ⟨L, R, hL, hR, hG₁, hG₂, hT,
    ⟨(twoSidedSourceFactors (U.blockOp k) L R hG₁ hG₂).toTwoSiteStandardFormData
      (NeZero.pos D) hu hv⟩⟩

/-- **Unconditional raw two-sided two-site standard form at $k = D^4$.** -/
theorem IsMPU.exists_raw_twoSided_twoSiteStandardFormData_pow_four [Nonempty α]
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPU U) :
    ∃ (L R : Matrix (Fin D) (Fin D) ℂ) (_ : L.PosSemidef) (_ : R.PosSemidef)
      (hG₁ : (twoSidedSourceGram₁Of (sourceSVD₁ (U.blockOp (D ^ 4))) R).PosDef)
      (hG₂ : (twoSidedSourceGram₂Of (sourceSVD₂ (U.blockOp (D ^ 4))) L).PosDef),
      (∀ X, Kraus.mapLM (normalizedFlattening (U.blockOp (D ^ 4))) X =
        Matrix.trace (L * X) • R) ∧
      Nonempty (TwoSiteStandardFormData ((U.blockOp (D ^ 4)).blockOp 2)
        (twoSidedSourceFactors (U.blockOp (D ^ 4)) L R hG₁ hG₂).sourceU
        (twoSidedSourceFactors (U.blockOp (D ^ 4)) L R hG₁ hG₂).sourceV) := by
  have : NeZero D := hU.neZero_bond
  have hDsq : D * D ≤ D ^ 4 := by
    rw [show D ^ 4 = (D * D) * (D * D) by ring]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (NeZero.pos D) (NeZero.pos D))
  obtain ⟨L, R, hL, hR, hT⟩ := hU.exists_posSemidef_trace_pair_blockOp_of_sq_le hDsq
  obtain ⟨hG₁, hG₂⟩ := hU.twoSidedSourceGrams_blockOp_posDef_pow_four hL hR hT
    (sourceSVD₁ (U.blockOp (D ^ 4))) (sourceSVD₂ (U.blockOp (D ^ 4)))
  obtain ⟨hu, hv⟩ := hU.twoSided_sourceGates_blockOp_isUnitary_pow_four hL hR hT
    (sourceSVD₁ (U.blockOp (D ^ 4))) (sourceSVD₂ (U.blockOp (D ^ 4))) hG₁ hG₂
  exact ⟨L, R, hL, hR, hG₁, hG₂, hT,
    ⟨(twoSidedSourceFactors (U.blockOp (D ^ 4)) L R hG₁ hG₂).toTwoSiteStandardFormData
      (NeZero.pos D) hu hv⟩⟩

end RawGatesAndStandardForm

/-! ### Cross-bond gate transport and nonminimal composition transport -/

section CrossBondAndComposition

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **Cross-bond unitary gate transport across unequal bond dimensions
($k \ge \max(3 D_1^2, 3 D_2^2)$).**
Any two arbitrary (possibly nonminimal) MPUs `U₁` (bond `D₁`) and `U₂` (bond `D₂`)
generating the same positive-length periodic MPOs have unitarily intertwined raw two-sided
gates for every choice of PSD trace pairs and compact SVDs. -/
theorem IsMPU.exists_twoSided_sourceGate_unitary_gauges_of_mpo_eq_of_three_sq_le [Nonempty α]
    {D₁ D₂ : ℕ} {U₁ : MPTensor (α × α) (Fin D₁)} {U₂ : MPTensor (α × α) (Fin D₂)}
    (hU₁ : IsMPU U₁) (hU₂ : IsMPU U₂)
    (hmpo : ∀ N, 0 < N → mpo U₁ N = mpo U₂ N)
    {k : ℕ} (hk : max (3 * D₁ * D₁) (3 * D₂ * D₂) ≤ k)
    {L₁ R₁ : Matrix (Fin D₁) (Fin D₁) ℂ} (hL₁ : L₁.PosSemidef) (hR₁ : R₁.PosSemidef)
    (hT₁ : ∀ X, Kraus.mapLM (normalizedFlattening (U₁.blockOp k)) X =
      Matrix.trace (L₁ * X) • R₁)
    {L₂ R₂ : Matrix (Fin D₂) (Fin D₂) ℂ} (hL₂ : L₂.PosSemidef) (hR₂ : R₂.PosSemidef)
    (hT₂ : ∀ X, Kraus.mapLM (normalizedFlattening (U₂.blockOp k)) X =
      Matrix.trace (L₂ * X) • R₂)
    (S₁₁ : SourceCutSVD (sourceCutM₁ (U₁.blockOp k)) r[U₁.blockOp k])
    (S₁₂ : SourceCutSVD (sourceCutM₂ (U₁.blockOp k)) ℓ[U₁.blockOp k])
    (S₂₁ : SourceCutSVD (sourceCutM₁ (U₂.blockOp k)) r[U₂.blockOp k])
    (S₂₂ : SourceCutSVD (sourceCutM₂ (U₂.blockOp k)) ℓ[U₂.blockOp k])
    (hG₁₁ : (twoSidedSourceGram₁Of S₁₁ R₁).PosDef)
    (hG₁₂ : (twoSidedSourceGram₂Of S₁₂ L₁).PosDef)
    (hG₂₁ : (twoSidedSourceGram₁Of S₂₁ R₂).PosDef)
    (hG₂₂ : (twoSidedSourceGram₂Of S₂₂ L₂).PosDef) :
    ∃ (er : Fin r[U₁.blockOp k] ≃ Fin r[U₂.blockOp k])
      (el : Fin ℓ[U₁.blockOp k] ≃ Fin ℓ[U₂.blockOp k])
      (x : Matrix.unitaryGroup (Fin ℓ[U₂.blockOp k]) ℂ)
      (y : Matrix.unitaryGroup (Fin r[U₂.blockOp k]) ℂ),
      (twoSidedSourceFactorsOf S₂₁ S₂₂ L₂ R₂ hG₂₁ hG₂₂).sourceU =
        ((x : Matrix (Fin ℓ[U₂.blockOp k]) (Fin ℓ[U₂.blockOp k]) ℂ) ⊗ₖ
          (y : Matrix (Fin r[U₂.blockOp k]) (Fin r[U₂.blockOp k]) ℂ)) *
        Matrix.reindex (Equiv.prodCongr el er) (Equiv.refl _)
          (twoSidedSourceFactorsOf S₁₁ S₁₂ L₁ R₁ hG₁₁ hG₁₂).sourceU ∧
      (twoSidedSourceFactorsOf S₂₁ S₂₂ L₂ R₂ hG₂₁ hG₂₂).sourceV =
        Matrix.reindex (Equiv.refl _) (Equiv.prodCongr er el)
          (twoSidedSourceFactorsOf S₁₁ S₁₂ L₁ R₁ hG₁₁ hG₁₂).sourceV *
          ((y : Matrix (Fin r[U₂.blockOp k]) (Fin r[U₂.blockOp k]) ℂ)ᴴ ⊗ₖ
            (x : Matrix (Fin ℓ[U₂.blockOp k]) (Fin ℓ[U₂.blockOp k]) ℂ)ᴴ) := by
  have : NeZero D₁ := hU₁.neZero_bond
  obtain ⟨E, _, V, hV, _, hmpoV₁⟩ := hU₁.exists_reduced_cfii_representative
  have hmpoV₂ : ∀ N, 0 < N → mpo V N = mpo U₂ N := fun N hN =>
    (hmpoV₁ N hN).trans (hmpo N hN)
  obtain ⟨tr₁⟩ :=
    hU₁.exists_twoSided_raw_sourceFactor_transport_to_canonicalFormII_of_three_sq_le
      (le_of_max_le_left hk) hL₁ hR₁ hT₁ S₁₁ S₁₂ hG₁₁ hG₁₂ hV hmpoV₁
  obtain ⟨tr₂⟩ :=
    hU₂.exists_twoSided_raw_sourceFactor_transport_to_canonicalFormII_of_three_sq_le
      (le_of_max_le_right hk) hL₂ hR₂ hT₂ S₂₁ S₂₂ hG₂₁ hG₂₂ hV hmpoV₂
  exact compose_twoSided_gate_transport tr₁ tr₂

/-- **Cross-bond unitary gate transport at $k = (\max(D_1, D_2))^4$.**
Holds for all bond dimensions $D_1, D_2 \ge 1$ (including $D_1 = D_2 = 1$). -/
theorem IsMPU.exists_twoSided_sourceGate_unitary_gauges_of_mpo_eq_pow_four [Nonempty α]
    {D₁ D₂ : ℕ} {U₁ : MPTensor (α × α) (Fin D₁)} {U₂ : MPTensor (α × α) (Fin D₂)}
    (hU₁ : IsMPU U₁) (hU₂ : IsMPU U₂)
    (hmpo : ∀ N, 0 < N → mpo U₁ N = mpo U₂ N)
    {L₁ R₁ : Matrix (Fin D₁) (Fin D₁) ℂ} (hL₁ : L₁.PosSemidef) (hR₁ : R₁.PosSemidef)
    (hT₁ : ∀ X, Kraus.mapLM (normalizedFlattening (U₁.blockOp ((max D₁ D₂) ^ 4))) X =
      Matrix.trace (L₁ * X) • R₁)
    {L₂ R₂ : Matrix (Fin D₂) (Fin D₂) ℂ} (hL₂ : L₂.PosSemidef) (hR₂ : R₂.PosSemidef)
    (hT₂ : ∀ X, Kraus.mapLM (normalizedFlattening (U₂.blockOp ((max D₁ D₂) ^ 4))) X =
      Matrix.trace (L₂ * X) • R₂)
    (S₁₁ : SourceCutSVD (sourceCutM₁ (U₁.blockOp ((max D₁ D₂) ^ 4)))
      r[U₁.blockOp ((max D₁ D₂) ^ 4)])
    (S₁₂ : SourceCutSVD (sourceCutM₂ (U₁.blockOp ((max D₁ D₂) ^ 4)))
      ℓ[U₁.blockOp ((max D₁ D₂) ^ 4)])
    (S₂₁ : SourceCutSVD (sourceCutM₁ (U₂.blockOp ((max D₁ D₂) ^ 4)))
      r[U₂.blockOp ((max D₁ D₂) ^ 4)])
    (S₂₂ : SourceCutSVD (sourceCutM₂ (U₂.blockOp ((max D₁ D₂) ^ 4)))
      ℓ[U₂.blockOp ((max D₁ D₂) ^ 4)])
    (hG₁₁ : (twoSidedSourceGram₁Of S₁₁ R₁).PosDef)
    (hG₁₂ : (twoSidedSourceGram₂Of S₁₂ L₁).PosDef)
    (hG₂₁ : (twoSidedSourceGram₁Of S₂₁ R₂).PosDef)
    (hG₂₂ : (twoSidedSourceGram₂Of S₂₂ L₂).PosDef) :
    let k := (max D₁ D₂) ^ 4
    ∃ (er : Fin r[U₁.blockOp k] ≃ Fin r[U₂.blockOp k])
      (el : Fin ℓ[U₁.blockOp k] ≃ Fin ℓ[U₂.blockOp k])
      (x : Matrix.unitaryGroup (Fin ℓ[U₂.blockOp k]) ℂ)
      (y : Matrix.unitaryGroup (Fin r[U₂.blockOp k]) ℂ),
      (twoSidedSourceFactorsOf S₂₁ S₂₂ L₂ R₂ hG₂₁ hG₂₂).sourceU =
        ((x : Matrix (Fin ℓ[U₂.blockOp k]) (Fin ℓ[U₂.blockOp k]) ℂ) ⊗ₖ
          (y : Matrix (Fin r[U₂.blockOp k]) (Fin r[U₂.blockOp k]) ℂ)) *
        Matrix.reindex (Equiv.prodCongr el er) (Equiv.refl _)
          (twoSidedSourceFactorsOf S₁₁ S₁₂ L₁ R₁ hG₁₁ hG₁₂).sourceU ∧
      (twoSidedSourceFactorsOf S₂₁ S₂₂ L₂ R₂ hG₂₁ hG₂₂).sourceV =
        Matrix.reindex (Equiv.refl _) (Equiv.prodCongr er el)
          (twoSidedSourceFactorsOf S₁₁ S₁₂ L₁ R₁ hG₁₁ hG₁₂).sourceV *
          ((y : Matrix (Fin r[U₂.blockOp k]) (Fin r[U₂.blockOp k]) ℂ)ᴴ ⊗ₖ
            (x : Matrix (Fin ℓ[U₂.blockOp k]) (Fin ℓ[U₂.blockOp k]) ℂ)ᴴ) := by
  have : NeZero D₁ := hU₁.neZero_bond
  have : NeZero D₂ := hU₂.neZero_bond
  by_cases hM : max D₁ D₂ = 1
  · have hD₁ : D₁ = 1 := le_antisymm (hM ▸ le_max_left D₁ D₂) (NeZero.pos D₁)
    have hD₂ : D₂ = 1 := le_antisymm (hM ▸ le_max_right D₁ D₂) (NeZero.pos D₂)
    subst hD₁; subst hD₂
    obtain ⟨E, _, V, hV, _, hmpoV₁⟩ := hU₁.exists_reduced_cfii_representative
    have hmpoV₂ : ∀ N, 0 < N → mpo V N = mpo U₂ N := fun N hN =>
      (hmpoV₁ N hN).trans (hmpo N hN)
    obtain ⟨tr₁⟩ :=
      hU₁.exists_twoSided_raw_sourceFactor_transport_to_canonicalFormII_pow_four
        hL₁ hR₁ hT₁ S₁₁ S₁₂ hG₁₁ hG₁₂ hV hmpoV₁
    obtain ⟨tr₂⟩ :=
      hU₂.exists_twoSided_raw_sourceFactor_transport_to_canonicalFormII_pow_four
        hL₂ hR₂ hT₂ S₂₁ S₂₂ hG₂₁ hG₂₂ hV hmpoV₂
    exact compose_twoSided_gate_transport tr₁ tr₂
  · have hM2 : 2 ≤ max D₁ D₂ := by
      have hpos : 1 ≤ max D₁ D₂ := le_trans (NeZero.pos D₁) (le_max_left D₁ D₂)
      omega
    have hk : max (3 * D₁ * D₁) (3 * D₂ * D₂) ≤ (max D₁ D₂) ^ 4 := by
      have h1 : 3 * (max D₁ D₂) * (max D₁ D₂) ≤ (max D₁ D₂) ^ 4 := by
        have h4 : 4 * (max D₁ D₂ * max D₁ D₂) ≤ (max D₁ D₂) ^ 4 := by
          have hsq : 4 ≤ max D₁ D₂ * max D₁ D₂ := Nat.mul_le_mul hM2 hM2
          rw [show (max D₁ D₂) ^ 4 = (max D₁ D₂ * max D₁ D₂) * (max D₁ D₂ * max D₁ D₂) by ring]
          exact Nat.mul_le_mul_right _ hsq
        nlinarith
      exact max_le
        (le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (le_max_left D₁ D₂)) (le_max_left D₁ D₂))
          h1)
        (le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (le_max_right D₁ D₂))
          (le_max_right D₁ D₂)) h1)
    exact hU₁.exists_twoSided_sourceGate_unitary_gauges_of_mpo_eq_of_three_sq_le
      hU₂ hmpo hk hL₁ hR₁ hT₁ hL₂ hR₂ hT₂ S₁₁ S₁₂ S₂₁ S₂₂ hG₁₁ hG₁₂ hG₂₁ hG₂₂

/-- **Unconditional raw two-sided factor, gate, and standard-form transport for nonminimal
compositions ($k \ge 3 (D_1 D_2)^2$).** -/
theorem IsMPU.exists_twoSided_mulTensor_sourceFactor_transport_of_three_sq_le [Nonempty α]
    {D₁ D₂ E : ℕ}
    {U₁ : MPTensor (α × α) (Fin D₁)} {U₂ : MPTensor (α × α) (Fin D₂)}
    (hU₁ : IsMPU U₁) (hU₂ : IsMPU U₂)
    {V : MPTensor (α × α) (Fin E)} (hV : IsMPUCanonicalFormII V)
    (hmpo : ∀ N, 0 < N → mpo V N = mpo (MPOTensor.mulTensor U₁ U₂) N)
    {k : ℕ} (hk : 3 * (D₁ * D₂) * (D₁ * D₂) ≤ k) :
    let W := (MPOTensor.mulTensor U₁ U₂).blockOp k
    ∃ (L R : Matrix (Fin (D₁ * D₂)) (Fin (D₁ * D₂)) ℂ)
      (_ : L.PosSemidef) (hR : R.PosSemidef)
      (hG₁ : (twoSidedSourceGram₁Of (sourceSVD₁ W) R).PosDef)
      (hG₂ : (twoSidedSourceGram₂Of (sourceSVD₂ W) L).PosDef),
      (∀ X, Kraus.mapLM (normalizedFlattening W) X = Matrix.trace (L * X) • R) ∧
      Nonempty (TwoSiteStandardFormData (W.blockOp 2)
        (twoSidedSourceFactors W L R hG₁ hG₂).sourceU
        (twoSidedSourceFactors W L R hG₁ hG₂).sourceV) ∧
      Nonempty (TwoSidedSourceFactorTransport
        (twoSidedSourceFactors W L R hG₁ hG₂) hR.supportProj
        (sourceFactors (V.blockOp k) hV.ρ hV.ρ_posDef)) := by
  have hU := hU₁.mulTensor hU₂
  obtain ⟨L, R, hL, hR, hG₁, hG₂, hT, hSF⟩ :=
    hU.exists_raw_twoSided_twoSiteStandardFormData_of_three_sq_le hk
  have htr := hU.exists_twoSided_raw_sourceFactor_transport_to_canonicalFormII_of_three_sq_le
    hk hL hR hT (sourceSVD₁ _) (sourceSVD₂ _) hG₁ hG₂ hV hmpo
  exact ⟨L, R, hL, hR, hG₁, hG₂, hT, hSF, htr⟩

/-- **Unconditional raw two-sided factor, gate, and standard-form transport for nonminimal
compositions at $k = (D_1 D_2)^4$.** -/
theorem IsMPU.exists_twoSided_mulTensor_sourceFactor_transport_pow_four [Nonempty α]
    {D₁ D₂ E : ℕ}
    {U₁ : MPTensor (α × α) (Fin D₁)} {U₂ : MPTensor (α × α) (Fin D₂)}
    (hU₁ : IsMPU U₁) (hU₂ : IsMPU U₂)
    {V : MPTensor (α × α) (Fin E)} (hV : IsMPUCanonicalFormII V)
    (hmpo : ∀ N, 0 < N → mpo V N = mpo (MPOTensor.mulTensor U₁ U₂) N) :
    let k := (D₁ * D₂) ^ 4
    let W := (MPOTensor.mulTensor U₁ U₂).blockOp k
    ∃ (L R : Matrix (Fin (D₁ * D₂)) (Fin (D₁ * D₂)) ℂ)
      (_ : L.PosSemidef) (hR : R.PosSemidef)
      (hG₁ : (twoSidedSourceGram₁Of (sourceSVD₁ W) R).PosDef)
      (hG₂ : (twoSidedSourceGram₂Of (sourceSVD₂ W) L).PosDef),
      (∀ X, Kraus.mapLM (normalizedFlattening W) X = Matrix.trace (L * X) • R) ∧
      Nonempty (TwoSiteStandardFormData (W.blockOp 2)
        (twoSidedSourceFactors W L R hG₁ hG₂).sourceU
        (twoSidedSourceFactors W L R hG₁ hG₂).sourceV) ∧
      Nonempty (TwoSidedSourceFactorTransport
        (twoSidedSourceFactors W L R hG₁ hG₂) hR.supportProj
        (sourceFactors (V.blockOp k) hV.ρ hV.ρ_posDef)) := by
  have hU := hU₁.mulTensor hU₂
  obtain ⟨L, R, hL, hR, hG₁, hG₂, hT, hSF⟩ :=
    hU.exists_raw_twoSided_twoSiteStandardFormData_pow_four
  have htr := hU.exists_twoSided_raw_sourceFactor_transport_to_canonicalFormII_pow_four
    hL hR hT (sourceSVD₁ _) (sourceSVD₂ _) hG₁ hG₂ hV hmpo
  exact ⟨L, R, hL, hR, hG₁, hG₂, hT, hSF, htr⟩

end CrossBondAndComposition

end MPOTensor
