/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Examples.Shift.ShiftConjugationPhases
import TNLean.MPS.Operator.Unitary.StaircaseGates

/-!
# Source-cut identification for the unblocked and swap-transformed shift families

Resolves the remaining open items of `docs/paper-gaps/mpu_shift_supplied_standard_forms.tex`
for CPSV17 (`arXiv:1703.09188`, Section VII, lines 2002--2034 and 2087--2099) against
Definition `SF` (lines 603--622).

* **Output-leg unitary transport (`ketLeftMul`):** preserves the double layer, `IsMPUSimple`,
  `IsMPUCanonicalFormII` (with the same fixed matrix `ρ`), source ranks, and `SourceFactors U ρ`,
  leaving `sourceU` fixed and left-multiplying `sourceV` by `Q ⊗ₖ Q`.
* **`U₁`, `U₂`, `U₃`:** identifies `reindexPhysical (shiftPairPhysicalEquiv d) (shiftExampleU₁ d)`
  with `(identityMPUTensor d).blockOp 2`, matches `shiftExampleU₁StandardForm d` (and
  `shiftExampleU₁BlockedStandardForm d`) entrywise with `identitySourceFactors d` (and
  `shiftExampleU₁SourceFactors d`), and exhibits CFII witnesses for `U₂` and `U₃` with fixed
  matrix `shiftPaperWeightSquared d`.
* **$\widetilde U_1$, $\widetilde U_2$:** proves `IsMPUCanonicalFormII` and `IsMPUSimple`,
  constructs trace-normalized `SourceFactors` via `SourceFactors.ketLeftMul`, and builds
  Definition-SF blocked standard forms on `(shiftExampleTildeU₁ d).blockOp 2` and
  `(shiftExampleTildeU₂ d).blockOp 2` with source gates `(𝕊 ⊗ 𝕊, 1 ⊗ 1)` and
  `(1 ⊗ 𝕊 ⊗ 1, 1 ⊗ 𝕊 ⊗ 1)`.
* **One-site translation obstruction:** for `1 < d`, none of unblocked `U₃`, $\widetilde U_1$,
  $\widetilde U_2$ shares periodic operators with `W.blockOp 2` for any single-spin `W`, so
  blocking once is forced by Definition `SF`; the resulting four-spin source gates match the
  two-block gates `(v₂₃(u ⊗ u), v₂₃)` of `(𝕊, 𝕊)`, `(𝕊, 1)`, and `(1, 𝕊)`.
-/

open scoped Matrix Kronecker BigOperators

namespace MPOTensor

/-! ### Physical-output unitary transport (`ketLeftMul`) -/

section KetLeftMulSource

variable {α : Type*} [Fintype α] {D : ℕ}

private theorem ketLeftMul_apply_entry (U : MPTensor (α × α) (Fin D))
    (Q : Matrix α α ℂ) (i j : α) (a b : Fin D) :
    ketLeftMul U Q (i, j) a b = ∑ k : α, Q i k * U (k, j) a b := by
  simp [ketLeftMul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- Left multiplication on the physical output leg by a unitary preserves the double layer:
`(Q U)† (Q U) = U† U`. Source: arXiv:1703.09188, Definition III.2 (lines 363--374). -/
theorem doubleLayerTensor_ketLeftMul [DecidableEq α] (U : MPTensor (α × α) (Fin D))
    {Q : Matrix α α ℂ} (hQ : Q ∈ Matrix.unitaryGroup α ℂ) :
    doubleLayerTensor (ketLeftMul U Q) = doubleLayerTensor U := by
  have hQ' : Qᴴ * Q = 1 := Matrix.mem_unitaryGroup_iff'.mp hQ
  funext ⟨i, k⟩
  ext x y
  obtain ⟨⟨a₁, a₂⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨b₁, b₂⟩, rfl⟩ := finProdFinEquiv.surjective y
  simp only [doubleLayerTensor_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.sum_apply, Matrix.kroneckerMap_apply, physicalAdjointTensor_apply,
    ketLeftMul_apply_entry, star_sum, star_mul]
  calc
    ∑ j : α, (∑ n : α, star (U (n, i) a₁ b₁) * star (Q j n)) *
        (∑ m : α, Q j m * U (m, k) a₂ b₂)
      = ∑ j : α, ∑ n : α, ∑ m : α,
          (Qᴴ n j * Q j m) * (star (U (n, i) a₁ b₁) * U (m, k) a₂ b₂) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [Matrix.conjTranspose_apply]; ring
    _ = ∑ n : α, ∑ m : α, (∑ j : α, Qᴴ n j * Q j m) *
          (star (U (n, i) a₁ b₁) * U (m, k) a₂ b₂) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_mul]
    _ = ∑ n : α, ∑ m : α, (if n = m then (1 : ℂ) else 0) *
          (star (U (n, i) a₁ b₁) * U (m, k) a₂ b₂) := by
        refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
        have hnm : (∑ j : α, Qᴴ n j * Q j m) = (1 : Matrix α α ℂ) n m := by
          simpa only [Matrix.mul_apply] using congrFun (congrFun hQ' n) m
        rw [hnm, Matrix.one_apply]
    _ = ∑ m : α, star (U (m, i) a₁ b₁) * U (m, k) a₂ b₂ := by simp [ite_mul]

/-- Left multiplication on the physical output leg by a unitary preserves simplicity.
Source: arXiv:1703.09188, Definition III.2 (lines 363--374). -/
theorem IsMPUSimple.ketLeftMul [DecidableEq α] {U : MPTensor (α × α) (Fin D)} (hU : IsMPUSimple U)
    {Q : Matrix α α ℂ} (hQ : Q ∈ Matrix.unitaryGroup α ℂ) :
    IsMPUSimple (ketLeftMul U Q) := by
  simpa only [IsMPUSimple, doubleLayerTensor_ketLeftMul U hQ] using hU

private theorem normalizedFlattening_ketLeftMul [DecidableEq α] (U : MPTensor (α × α) (Fin D))
    (Q : Matrix α α ℂ) :
    normalizedFlattening (ketLeftMul U Q) =
      MPSTensor.rotatePhysical (Q ⊗ₖ (1 : Matrix α α ℂ)) (normalizedFlattening U) := by
  funext ⟨i, j⟩
  symm
  change ∑ q : α × α, (Q ⊗ₖ (1 : Matrix α α ℂ)) (i, j) q • normalizedFlattening U q =
    (Real.sqrt (Fintype.card α) : ℂ)⁻¹ • ∑ k : α, Q i k • U (k, j)
  rw [Fintype.sum_prod_type, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply, normalizedFlattening, smul_smul, mul_comm]

private noncomputable def rotateCanonicalFormIIData {β : Type*} [Fintype β] [DecidableEq β]
    {A : MPTensor β (Fin D)} (data : MPSTensor.CanonicalFormIIData A)
    (P : Matrix β β ℂ) (hP : P ∈ Matrix.unitaryGroup β ℂ) :
    MPSTensor.CanonicalFormIIData (MPSTensor.rotatePhysical P A) := by
  have hPu : P * Pᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hP
  refine {
    r := data.r, dim := data.dim, dim_pos := data.dim_pos,
    weights := data.weights, weights_ne_zero := data.weights_ne_zero,
    blocks := fun k ↦ MPSTensor.rotatePhysical P (data.blocks k),
    blocks_normal := fun k ↦
      { no_invariant_proj := MPSTensor.isIrreducibleFamily_rotatePhysical _ _ hPu
          (data.blocks_normal k).no_invariant_proj
        spectral_radius_one := by
          rw [MPSTensor.transferMap_rotatePhysical _ _ hPu]
          exact (data.blocks_normal k).spectral_radius_one
        primitive_transfer := by
          rw [MPSTensor.transferMap_rotatePhysical _ _ hPu]
          exact (data.blocks_normal k).primitive_transfer },
    total_dim_le := data.total_dim_le,
    ambient_coisometry := data.ambient_coisometry, coisometric := data.coisometric,
    reconstruct := ?_,
    blocks_left_canonical := fun k ↦
      MPSTensor.isLeftCanonical_rotatePhysical _ _ hPu (data.blocks_left_canonical k),
    blocks_fixed_point := fun k ↦ by
      rw [MPSTensor.transferMap_rotatePhysical _ _ hPu]
      exact data.blocks_fixed_point k }
  intro i
  rw [← MPSTensor.rotatePhysical_toTensorFromBlocks]
  simp only [MPSTensor.rotatePhysical_apply]
  simp_rw [data.reconstruct]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

private theorem fullSupport_cast_cfii {β : Type*} [Fintype β] {A B : MPTensor β (Fin D)}
    (h : A = B) (data : MPSTensor.CanonicalFormIIData B)
    (hfull : ∑ k, data.toCanonicalFormData.dim k = D) :
    ∑ k, (h ▸ data : MPSTensor.CanonicalFormIIData A).toCanonicalFormData.dim k = D := by
  subst h; exact hfull

/-- Left multiplication on the physical output leg by a unitary preserves canonical form II,
retaining the exact same positive diagonal trace-one fixed matrix `ρ`.
Source: arXiv:1703.09188, `Erightleft` (lines 269--281) and `othersymmetries` (1295--1332). -/
noncomputable def IsMPUCanonicalFormII.ketLeftMul [DecidableEq α] {U : MPTensor (α × α) (Fin D)}
    (hU : IsMPUCanonicalFormII U) {Q : Matrix α α ℂ} (hQ : Q ∈ Matrix.unitaryGroup α ℂ) :
    IsMPUCanonicalFormII (ketLeftMul U Q) := by
  let P : Matrix (α × α) (α × α) ℂ := Q ⊗ₖ (1 : Matrix α α ℂ)
  have hP : P ∈ Matrix.unitaryGroup (α × α) ℂ := Matrix.kronecker_mem_unitary hQ (one_mem _)
  have hPu : P * Pᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hP
  exact {
    isMPU := hU.isMPU.ketLeftMul hQ,
    cfii := normalizedFlattening_ketLeftMul U Q ▸ rotateCanonicalFormIIData hU.cfii P hP,
    fullSupport_eq := fullSupport_cast_cfii (normalizedFlattening_ketLeftMul U Q)
      (rotateCanonicalFormIIData hU.cfii P hP) hU.fullSupport_eq,
    ρ := hU.ρ, ρ_posDef := hU.ρ_posDef, ρ_isDiag := hU.ρ_isDiag, ρ_trace := hU.ρ_trace,
    ρ_fixed := by
      rw [normalizedFlattening_ketLeftMul, MPSTensor.transferMap_rotatePhysical _ _ hPu]
      exact hU.ρ_fixed }

private theorem sourceCutM₁_ketLeftMul (U : MPTensor (α × α) (Fin D)) (Q : Matrix α α ℂ) :
    sourceCutM₁ (ketLeftMul U Q) =
      (Q ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ)) * sourceCutM₁ U := by
  ext ⟨i, b⟩ ⟨a, j⟩
  simp [sourceCutM₁_apply, ketLeftMul_apply_entry, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply]

private theorem sourceCutM₂_ketLeftMul (U : MPTensor (α × α) (Fin D)) (Q : Matrix α α ℂ) :
    sourceCutM₂ (ketLeftMul U Q) =
      ((1 : Matrix (Fin D) (Fin D) ℂ) ⊗ₖ Q) * sourceCutM₂ U := by
  ext ⟨a, i⟩ ⟨j, b⟩
  rw [sourceCutM₂_apply, ketLeftMul_apply_entry, Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_eq_single a]
  · simp [sourceCutM₂_apply]
  · intro x _ hx
    exact Finset.sum_eq_zero fun y _ ↦ by
      simp [Matrix.kroneckerMap_apply, Ne.symm hx]
  · simp

private theorem rank_mul_of_unitary_left {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (P : Matrix m m ℂ) (hP : P ∈ Matrix.unitaryGroup m ℂ) (M : Matrix m n ℂ) :
    (P * M).rank = M.rank := by
  have hP' : Pᴴ * P = 1 := Matrix.mem_unitaryGroup_iff'.mp hP
  refine le_antisymm (Matrix.rank_mul_le_right P M) ?_
  simpa only [← Matrix.mul_assoc, hP', Matrix.one_mul] using Matrix.rank_mul_le_right Pᴴ (P * M)

/-- Left multiplication on the physical output leg by a unitary preserves the right source rank.
Source: arXiv:1703.09188, `defnrl` (lines 450--477). -/
theorem rightRank_ketLeftMul [DecidableEq α] (U : MPTensor (α × α) (Fin D))
    {Q : Matrix α α ℂ} (hQ : Q ∈ Matrix.unitaryGroup α ℂ) : r[ketLeftMul U Q] = r[U] := by
  rw [rightRank_eq, rightRank_eq, sourceCutM₁_ketLeftMul]
  exact rank_mul_of_unitary_left _ (Matrix.kronecker_mem_unitary hQ (one_mem _)) _

/-- Left multiplication on the physical output leg by a unitary preserves the left source rank.
Source: arXiv:1703.09188, `defnrl` (lines 450--477). -/
theorem leftRank_ketLeftMul [DecidableEq α] (U : MPTensor (α × α) (Fin D))
    {Q : Matrix α α ℂ} (hQ : Q ∈ Matrix.unitaryGroup α ℂ) : ℓ[ketLeftMul U Q] = ℓ[U] := by
  rw [leftRank_eq, leftRank_eq, sourceCutM₂_ketLeftMul]
  exact rank_mul_of_unitary_left _ (Matrix.kronecker_mem_unitary (one_mem _) hQ) _

/-- Transport an explicit source-cut factorization through physical-output left multiplication by
a unitary `Q`: `X₁ ↦ (Q ⊗ I) X₁`, `X₂ ↦ (I ⊗ Q) X₂`, with `Y₁, Y₂, Z₁, Z₂` and `ρ` unchanged.
Source: arXiv:1703.09188, `eq:sf-svd`--`YZ=1` (lines 479--506) and `threeMPU2` (2046--2062). -/
noncomputable def SourceFactors.ketLeftMul [DecidableEq α] {U : MPTensor (α × α) (Fin D)}
    {ρ : Matrix (Fin D) (Fin D) ℂ} (S : SourceFactors U ρ)
    {Q : Matrix α α ℂ} (hQ : Q ∈ Matrix.unitaryGroup α ℂ) :
    SourceFactors (MPOTensor.ketLeftMul U Q) ρ := by
  let eR : Fin r[U] ≃ Fin r[MPOTensor.ketLeftMul U Q] := finCongr (rightRank_ketLeftMul U hQ).symm
  let eL : Fin ℓ[U] ≃ Fin ℓ[MPOTensor.ketLeftMul U Q] := finCongr (leftRank_ketLeftMul U hQ).symm
  let P₁ : Matrix (α × Fin D) (α × Fin D) ℂ := Q ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ)
  let P₂ : Matrix (Fin D × α) (Fin D × α) ℂ := (1 : Matrix (Fin D) (Fin D) ℂ) ⊗ₖ Q
  have hQ' : Qᴴ * Q = 1 := Matrix.mem_unitaryGroup_iff'.mp hQ
  have hP₂ : P₂ᴴ * P₂ = 1 := by
    simp [P₂, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hQ']
  have hP₁w : P₁ᴴ * sourceWeight (α := α) ρ * P₁ = sourceWeight (α := α) ρ := by
    simp [P₁, sourceWeight, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hQ']
  refine {
    X₁ := Matrix.reindex (Equiv.refl _) eR (P₁ * S.X₁),
    Y₁ := Matrix.reindex eR (Equiv.refl _) S.Y₁, Z₁ := Matrix.reindex (Equiv.refl _) eR S.Z₁,
    X₂ := Matrix.reindex (Equiv.refl _) eL (P₂ * S.X₂),
    Y₂ := Matrix.reindex eL (Equiv.refl _) S.Y₂, Z₂ := Matrix.reindex (Equiv.refl _) eL S.Z₂,
    sourceCutM₁_eq := ?_, sourceCutM₂_eq := ?_,
    X₁_weighted_isometry := ?_, X₂_isometry := ?_, Y₁_mul_Z₁ := ?_, Y₂_mul_Z₂ := ?_ }
  · rw [sourceCutM₁_ketLeftMul, S.sourceCutM₁_eq, ← Matrix.mul_assoc]
    simpa only [Matrix.coe_reindexLinearEquiv, Matrix.reindex_refl_refl] using
      (Matrix.reindexLinearEquiv_mul ℂ ℂ (Equiv.refl _) eR (Equiv.refl _) (P₁ * S.X₁) S.Y₁).symm
  · rw [sourceCutM₂_ketLeftMul, S.sourceCutM₂_eq, ← Matrix.mul_assoc]
    simpa only [Matrix.coe_reindexLinearEquiv, Matrix.reindex_refl_refl] using
      (Matrix.reindexLinearEquiv_mul ℂ ℂ (Equiv.refl _) eL (Equiv.refl _) (P₂ * S.X₂) S.Y₂).symm
  · rw [Matrix.conjTranspose_reindex]
    have h1 : Matrix.reindex eR (Equiv.refl _) (P₁ * S.X₁)ᴴ * sourceWeight (α := α) ρ =
        Matrix.reindex eR (Equiv.refl _) ((P₁ * S.X₁)ᴴ * sourceWeight (α := α) ρ) := by
      simpa only [Matrix.coe_reindexLinearEquiv, Matrix.reindex_refl_refl] using
        Matrix.reindexLinearEquiv_mul ℂ ℂ eR (Equiv.refl _) (Equiv.refl _)
          (P₁ * S.X₁)ᴴ (sourceWeight (α := α) ρ)
    rw [h1]
    have h2 : Matrix.reindex eR (Equiv.refl _) ((P₁ * S.X₁)ᴴ * sourceWeight (α := α) ρ) *
        Matrix.reindex (Equiv.refl _) eR (P₁ * S.X₁) =
        Matrix.reindex eR eR ((P₁ * S.X₁)ᴴ * sourceWeight (α := α) ρ * (P₁ * S.X₁)) :=
      Matrix.reindexLinearEquiv_mul ℂ ℂ eR (Equiv.refl _) eR _ _
    rw [h2, show (P₁ * S.X₁)ᴴ * sourceWeight (α := α) ρ * (P₁ * S.X₁) = 1 by
      calc _ = S.X₁ᴴ * (P₁ᴴ * sourceWeight (α := α) ρ * P₁) * S.X₁ := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hP₁w, S.X₁_weighted_isometry]]
    simp
  · rw [Matrix.IsIsometry, Matrix.conjTranspose_reindex]
    have h2 : Matrix.reindex eL (Equiv.refl _) (P₂ * S.X₂)ᴴ *
        Matrix.reindex (Equiv.refl _) eL (P₂ * S.X₂) =
        Matrix.reindex eL eL ((P₂ * S.X₂)ᴴ * (P₂ * S.X₂)) :=
      Matrix.reindexLinearEquiv_mul ℂ ℂ eL (Equiv.refl _) eL _ _
    rw [h2, show (P₂ * S.X₂)ᴴ * (P₂ * S.X₂) = 1 by
      calc _ = S.X₂ᴴ * (P₂ᴴ * P₂) * S.X₂ := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by simpa only [hP₂, Matrix.mul_one, Matrix.IsIsometry] using S.X₂_isometry]
    simp
  · calc
      Matrix.reindex eR (Equiv.refl _) S.Y₁ * Matrix.reindex (Equiv.refl _) eR S.Z₁
        = Matrix.reindex eR eR (S.Y₁ * S.Z₁) :=
          Matrix.reindexLinearEquiv_mul ℂ ℂ eR (Equiv.refl _) eR S.Y₁ S.Z₁
      _ = 1 := by rw [S.Y₁_mul_Z₁]; simp
  · calc
      Matrix.reindex eL (Equiv.refl _) S.Y₂ * Matrix.reindex (Equiv.refl _) eL S.Z₂
        = Matrix.reindex eL eL (S.Y₂ * S.Z₂) :=
          Matrix.reindexLinearEquiv_mul ℂ ℂ eL (Equiv.refl _) eL S.Y₂ S.Z₂
      _ = 1 := by rw [S.Y₂_mul_Z₂]; simp

/-- Under `SourceFactors.ketLeftMul`, the source gate `u = Y₂ - Y₁` is unchanged.
Source: arXiv:1703.09188, `uu` (lines 532--543) and `threeMPU2` (2046--2062). -/
theorem SourceFactors.sourceU_ketLeftMul_apply [DecidableEq α] {U : MPTensor (α × α) (Fin D)}
    {ρ : Matrix (Fin D) (Fin D) ℂ} (S : SourceFactors U ρ)
    {Q : Matrix α α ℂ} (hQ : Q ∈ Matrix.unitaryGroup α ℂ)
    (l : Fin ℓ[U]) (r : Fin r[U]) (j₁ j₂ : α) :
    SourceFactors.sourceU (MPOTensor.ketLeftMul U Q) (S.ketLeftMul hQ)
        (finCongr (leftRank_ketLeftMul U hQ).symm l,
          finCongr (rightRank_ketLeftMul U hQ).symm r) (j₁, j₂) =
      SourceFactors.sourceU U S (l, r) (j₁, j₂) := by
  simp [SourceFactors.sourceU_apply, SourceFactors.ketLeftMul, Matrix.reindex_apply]

/-- Under `SourceFactors.ketLeftMul`, the source gate `v = X₁ - X₂` is left-multiplied by
`Q ⊗ₖ Q`. Source: arXiv:1703.09188, `vdagger` (lines 532--543) and `threeMPU2` (2046--2062). -/
theorem SourceFactors.sourceV_ketLeftMul_apply [DecidableEq α] {U : MPTensor (α × α) (Fin D)}
    {ρ : Matrix (Fin D) (Fin D) ℂ} (S : SourceFactors U ρ)
    {Q : Matrix α α ℂ} (hQ : Q ∈ Matrix.unitaryGroup α ℂ)
    (i₁ i₂ : α) (r : Fin r[U]) (l : Fin ℓ[U]) :
    SourceFactors.sourceV (MPOTensor.ketLeftMul U Q) (S.ketLeftMul hQ) (i₁, i₂)
        (finCongr (rightRank_ketLeftMul U hQ).symm r,
          finCongr (leftRank_ketLeftMul U hQ).symm l) =
      ((Q ⊗ₖ Q) * SourceFactors.sourceV U S) (i₁, i₂) (r, l) := by
  have hX₁ (a : Fin D) :
      ((Q ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ)) * S.X₁) (i₁, a) r =
        ∑ k₁ : α, Q i₁ k₁ * S.X₁ (k₁, a) r := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hX₂ (a : Fin D) :
      (((1 : Matrix (Fin D) (Fin D) ℂ) ⊗ₖ Q) * S.X₂) (a, i₂) l =
        ∑ k₂ : α, Q i₂ k₂ * S.X₂ (a, k₂) l := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [SourceFactors.sourceV_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [SourceFactors.ketLeftMul, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_apply_apply, hX₁, hX₂,
    Matrix.kroneckerMap_apply, SourceFactors.sourceV_apply]
  calc
    ∑ a : Fin D, (∑ k₁ : α, Q i₁ k₁ * S.X₁ (k₁, a) r) * (∑ k₂ : α, Q i₂ k₂ * S.X₂ (a, k₂) l)
      = ∑ a : Fin D, ∑ k₁ : α, ∑ k₂ : α,
          Q i₁ k₁ * Q i₂ k₂ * (S.X₁ (k₁, a) r * S.X₂ (a, k₂) l) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ by ring
    _ = ∑ k₁ : α, ∑ k₂ : α, Q i₁ k₁ * Q i₂ k₂ *
          ∑ a : Fin D, S.X₁ (k₁, a) r * S.X₂ (a, k₂) l := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
        rw [Finset.mul_sum]

end KetLeftMulSource

/-! ### Source-cut identification for `U₁` and canonical-form-II weights for `U₂`, `U₃` -/

private theorem eq_one_of_trace_one_fin_one {M : Matrix (Fin 1) (Fin 1) ℂ}
    (h : M.trace = 1) : M = 1 := by
  ext i j; fin_cases i; fin_cases j; simpa [Matrix.trace] using h

/-- Reading `shiftExampleU₁ d` as a tensor on pairs of `d`-dimensional spins identifies it
literally with `(identityMPUTensor d).blockOp 2`.
Source: arXiv:1703.09188, Definition `SF` (lines 603--622) and `eq:SF_u1_u3` (2009--2016). -/
theorem reindexPhysical_shiftPairPhysicalEquiv_shiftExampleU₁ (d : ℕ) :
    reindexPhysical (shiftPairPhysicalEquiv d) (shiftExampleU₁ d) =
      (identityMPUTensor d).blockOp 2 := by
  funext ⟨i, j⟩
  ext α β
  have hα : α = 0 := Subsingleton.elim _ _
  have hβ : β = 0 := Subsingleton.elim _ _
  subst hα hβ
  simp only [reindexPhysical, shiftPairPhysicalEquiv, Equiv.trans_apply, finTwoArrowEquiv_apply,
    shiftExampleU₁_apply, MPTensor.blockOp_two_apply, identityMPUTensor, idTensor,
    EmbeddingLike.apply_eq_iff_eq]
  by_cases h₀ : i 0 = j 0 <;> by_cases h₁ : i 1 = j 1 <;> simp [h₀, h₁]

/-- Every component of `shiftExampleU₁StandardForm d` (CFII weight `ρ = 1`, half factors
`X₁, X₂`, and gates `u₁ = v₁ = 1 ⊗ 1`) matches `identitySourceFactors d` entrywise.
Source: arXiv:1703.09188, Definition `SF` (lines 603--622) and `eq:SF_u1_u3` (2009--2016). -/
theorem shiftExampleU₁StandardForm_eq_identitySourceFactors (d : ℕ) [NeZero d] :
    (identityMPUTensorCanonicalFormII d).ρ = 1 ∧
      (∀ p r, (shiftExampleU₁StandardForm d).X₁ p r =
        (identitySourceFactors d).X₁ p (identityRightRankEquiv d r)) ∧
      (∀ p l, (shiftExampleU₁StandardForm d).X₂ p l =
        (identitySourceFactors d).X₂ p (identityLeftRankEquiv d l)) ∧
      (∀ l r i₁ i₂, SourceFactors.sourceU (identityMPUTensor d) (identitySourceFactors d)
          (identityLeftRankEquiv d l, identityRightRankEquiv d r) (i₁, i₂) =
        (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (l, r) (i₁, i₂)) ∧
      (∀ i₁ i₂ r l, SourceFactors.sourceV (identityMPUTensor d) (identitySourceFactors d)
          (i₁, i₂) (identityRightRankEquiv d r, identityLeftRankEquiv d l) =
        (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (i₁, i₂) (r, l)) := by
  refine ⟨eq_one_of_trace_one_fin_one (identityMPUTensorCanonicalFormII d).ρ_trace,
    fun ⟨i, a⟩ r ↦ ?_, fun ⟨a, i⟩ l ↦ ?_, fun l r i₁ i₂ ↦ ?_, fun i₁ i₂ r l ↦ ?_⟩
  · simp [shiftExampleU₁StandardForm, identitySourceFactors, Matrix.reindex_apply, Matrix.one_apply]
  · simp [shiftExampleU₁StandardForm, identitySourceFactors, Matrix.reindex_apply, Matrix.one_apply]
  · rw [sourceU_identitySourceFactors_apply]; simp [Matrix.one_apply]
  · rw [sourceV_identitySourceFactors_apply]; simp [Matrix.one_apply, eq_comm]

/-- At `(shiftExampleU₁ d).blockOp 2`, every component of `shiftExampleU₁BlockedStandardForm d`
matches `shiftExampleU₁SourceFactors d` entrywise.
Source: arXiv:1703.09188, Definition `SF` (lines 603--622) and `eq:SF_u1_u3` (2009--2016). -/
theorem shiftExampleU₁BlockedStandardForm_eq_sourceFactors (d : ℕ) [NeZero d] :
    (shiftExampleU₁CanonicalFormII d).ρ = 1 ∧
      (∀ p r, (shiftExampleU₁BlockedStandardForm d).X₁ p r =
        (shiftExampleU₁SourceFactors d).X₁ p
          (shiftExampleU₁RightRankEquiv d (finProdFinEquiv.symm r))) ∧
      (∀ p l, (shiftExampleU₁BlockedStandardForm d).X₂ p l =
        (shiftExampleU₁SourceFactors d).X₂ p
          (shiftExampleU₁LeftRankEquiv d (finProdFinEquiv.symm l))) ∧
      (∀ l r i₁ i₂, SourceFactors.sourceU (shiftExampleU₁ d) (shiftExampleU₁SourceFactors d)
          (shiftExampleU₁LeftRankEquiv d (finProdFinEquiv.symm l),
            shiftExampleU₁RightRankEquiv d (finProdFinEquiv.symm r)) (i₁, i₂) =
        (1 : Matrix (Fin (d * d) × Fin (d * d)) (Fin (d * d) × Fin (d * d)) ℂ) (l, r) (i₁, i₂)) ∧
      (∀ i₁ i₂ r l, SourceFactors.sourceV (shiftExampleU₁ d) (shiftExampleU₁SourceFactors d)
          (i₁, i₂) (shiftExampleU₁RightRankEquiv d (finProdFinEquiv.symm r),
            shiftExampleU₁LeftRankEquiv d (finProdFinEquiv.symm l)) =
        (1 : Matrix (Fin (d * d) × Fin (d * d)) (Fin (d * d) × Fin (d * d)) ℂ)
          (i₁, i₂) (r, l)) := by
  have hdecode (x : Fin (d * d)) : finProdFinEquiv (x.divNat, x.modNat) = x :=
    finProdFinEquiv.apply_symm_apply x
  refine ⟨eq_one_of_trace_one_fin_one (shiftExampleU₁CanonicalFormII d).ρ_trace,
    ?_, ?_, ?_, ?_⟩
  · intro ⟨p, a⟩ r
    obtain ⟨⟨p₁, p₂⟩, rfl⟩ := finProdFinEquiv.surjective p
    obtain ⟨⟨r₁, r₂⟩, rfl⟩ := finProdFinEquiv.surjective r
    have ha : a = finProdFinEquiv ((0 : Fin 1), (0 : Fin 1)) := Subsingleton.elim _ _
    subst ha
    have hsh : (tensorProductCutShuffle d 1 d 1).symm
        (finProdFinEquiv (p₁, p₂), finProdFinEquiv ((0 : Fin 1), (0 : Fin 1))) =
        ((p₁, (0 : Fin 1)), (p₂, (0 : Fin 1))) :=
      (tensorProductCutShuffle d 1 d 1).symm_apply_apply ((p₁, 0), (p₂, 0))
    have hrk : (tensorProductRightRankEquiv (identityMPUTensor d) (identityMPUTensor d)).symm
        (shiftExampleU₁RightRankEquiv d (r₁, r₂)) =
        (identityRightRankEquiv d r₁, identityRightRankEquiv d r₂) :=
      (tensorProductRightRankEquiv (identityMPUTensor d) (identityMPUTensor d)).symm_apply_apply _
    rw [Equiv.symm_apply_apply]
    change (if finProdFinEquiv (p₁, p₂) = finProdFinEquiv (r₁, r₂) then (1 : ℂ) else 0) =
      ((identitySourceFactors d).X₁ ⊗ₖ (identitySourceFactors d).X₁)
        ((tensorProductCutShuffle d 1 d 1).symm
          (finProdFinEquiv (p₁, p₂), finProdFinEquiv ((0 : Fin 1), (0 : Fin 1))))
        ((tensorProductRightRankEquiv (identityMPUTensor d) (identityMPUTensor d)).symm
          (shiftExampleU₁RightRankEquiv d (r₁, r₂)))
    rw [hsh, hrk]
    simp only [Matrix.kroneckerMap_apply, identitySourceFactors, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.one_apply,
      EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
    by_cases h₁ : p₁ = r₁ <;> by_cases h₂ : p₂ = r₂ <;> simp [h₁, h₂]
  · intro ⟨a, p⟩ l
    obtain ⟨⟨p₁, p₂⟩, rfl⟩ := finProdFinEquiv.surjective p
    obtain ⟨⟨l₁, l₂⟩, rfl⟩ := finProdFinEquiv.surjective l
    have ha : a = finProdFinEquiv ((0 : Fin 1), (0 : Fin 1)) := Subsingleton.elim _ _
    subst ha
    have hsh : (tensorProductCutShuffle 1 d 1 d).symm
        (finProdFinEquiv ((0 : Fin 1), (0 : Fin 1)), finProdFinEquiv (p₁, p₂)) =
        (((0 : Fin 1), p₁), ((0 : Fin 1), p₂)) :=
      (tensorProductCutShuffle 1 d 1 d).symm_apply_apply ((0, p₁), (0, p₂))
    have hlk : (tensorProductLeftRankEquiv (identityMPUTensor d) (identityMPUTensor d)).symm
        (shiftExampleU₁LeftRankEquiv d (l₁, l₂)) =
        (identityLeftRankEquiv d l₁, identityLeftRankEquiv d l₂) :=
      (tensorProductLeftRankEquiv (identityMPUTensor d) (identityMPUTensor d)).symm_apply_apply _
    rw [Equiv.symm_apply_apply]
    change (if finProdFinEquiv (p₁, p₂) = finProdFinEquiv (l₁, l₂) then (1 : ℂ) else 0) =
      ((identitySourceFactors d).X₂ ⊗ₖ (identitySourceFactors d).X₂)
        ((tensorProductCutShuffle 1 d 1 d).symm
          (finProdFinEquiv ((0 : Fin 1), (0 : Fin 1)), finProdFinEquiv (p₁, p₂)))
        ((tensorProductLeftRankEquiv (identityMPUTensor d) (identityMPUTensor d)).symm
          (shiftExampleU₁LeftRankEquiv d (l₁, l₂)))
    rw [hsh, hlk]
    simp only [Matrix.kroneckerMap_apply, identitySourceFactors, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.one_apply,
      EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
    by_cases h₁ : p₁ = l₁ <;> by_cases h₂ : p₂ = l₂ <;> simp [h₁, h₂]
  · intro l r i₁ i₂
    have h := shiftExampleU₁_sourceU_fourSpin_apply d l.divNat l.modNat r.divNat r.modNat
      i₁.divNat i₁.modNat i₂.divNat i₂.modNat
    rw [show shiftExampleU₁SourceURowEquiv d ((l.divNat, l.modNat), (r.divNat, r.modNat)) =
        (shiftExampleU₁LeftRankEquiv d (finProdFinEquiv.symm l),
          shiftExampleU₁RightRankEquiv d (finProdFinEquiv.symm r)) by rfl,
      show shiftTwoSitePhysicalEquiv d ((i₁.divNat, i₁.modNat), (i₂.divNat, i₂.modNat)) =
        (i₁, i₂) by simp [shiftTwoSitePhysicalEquiv, hdecode]] at h
    rw [h, identityTensorIdentityMatrix_apply]
    simp [Matrix.one_apply, ← finProdFinEquiv.symm.injective.eq_iff,
      Fin.ext_iff, Prod.ext_iff, and_assoc]
  · intro i₁ i₂ r l
    have h := shiftExampleU₁_sourceV_fourSpin_apply d i₁.divNat i₁.modNat i₂.divNat i₂.modNat
      r.divNat r.modNat l.divNat l.modNat
    rw [show shiftTwoSitePhysicalEquiv d ((i₁.divNat, i₁.modNat), (i₂.divNat, i₂.modNat)) =
        (i₁, i₂) by simp [shiftTwoSitePhysicalEquiv, hdecode],
      show shiftExampleU₁SourceVColumnEquiv d ((r.divNat, r.modNat), (l.divNat, l.modNat)) =
        (shiftExampleU₁RightRankEquiv d (finProdFinEquiv.symm r),
          shiftExampleU₁LeftRankEquiv d (finProdFinEquiv.symm l)) by rfl] at h
    rw [h, identityTensorIdentityMatrix_apply]
    simp [Matrix.one_apply, ← finProdFinEquiv.symm.injective.eq_iff,
      Fin.ext_iff, Prod.ext_iff, and_assoc]

private theorem reindex_shiftPaperWeight_kronecker (d : ℕ) :
    Matrix.reindex finProdFinEquiv finProdFinEquiv
        (shiftPaperWeight d ⊗ₖ shiftPaperWeight d) = shiftPaperWeightSquared d := by
  ext a b
  obtain ⟨⟨a₁, a₂⟩, rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨b₁, b₂⟩, rfl⟩ := finProdFinEquiv.surjective b
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.kroneckerMap_apply, shiftPaperWeightSquared_eq, shiftPaperWeight, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, mul_inv]
  by_cases h₁ : a₁ = b₁ <;> by_cases h₂ : a₂ = b₂ <;> simp [h₁, h₂]

/-- `U₂ = T† ⊗ T` admits canonical-form-II data with fixed matrix `shiftPaperWeightSquared d`.
Source: arXiv:1703.09188, `Erightleft`, `Y1Y1X1X1`, and `eq:uv2_U2` (lines 2018--2027). -/
theorem shiftExampleU₂_exists_canonicalFormII_weight (d : ℕ) [NeZero d] :
    ∃ h : IsMPUCanonicalFormII (shiftExampleU₂ d), h.ρ = shiftPaperWeightSquared d := by
  obtain ⟨h, hρ⟩ := rightShiftTensor_exists_canonicalFormII d
  exact ⟨h.physicalAdjointTensor.tensorProduct h, by
    change Matrix.reindex finProdFinEquiv finProdFinEquiv (h.ρ ⊗ₖ h.ρ) = _
    rw [hρ, reindex_shiftPaperWeight_kronecker]⟩

/-- `U₃ = T ⊗ T†` admits canonical-form-II data with fixed matrix `shiftPaperWeightSquared d`.
Source: arXiv:1703.09188, `Erightleft`, `Y1Y1X1X1`, and `eq:uv2_U3` (lines 2028--2034). -/
theorem shiftExampleU₃_exists_canonicalFormII_weight (d : ℕ) [NeZero d] :
    ∃ h : IsMPUCanonicalFormII (shiftExampleU₃ d), h.ρ = shiftPaperWeightSquared d := by
  obtain ⟨h, hρ⟩ := rightShiftTensor_exists_canonicalFormII d
  exact ⟨h.tensorProduct h.physicalAdjointTensor, by
    change Matrix.reindex finProdFinEquiv finProdFinEquiv (h.ρ ⊗ₖ h.ρ) = _
    rw [hρ, reindex_shiftPaperWeight_kronecker]⟩

/-! ### Canonical form II, simplicity, source factors, and blocked standard forms of
$\widetilde U_1$, $\widetilde U_2$ -/

/-- $\widetilde U_1 = \mathbb S U_1$ is in canonical form II with trace-one fixed matrix `1`.
Source: arXiv:1703.09188, `Erightleft`, `threeMPU2`, and `SFu1u3` (lines 2046--2099). -/
noncomputable def shiftExampleTildeU₁CanonicalFormII (d : ℕ) [NeZero d] :
    IsMPUCanonicalFormII (shiftExampleTildeU₁ d) :=
  (shiftExampleU₁CanonicalFormII d).ketLeftMul (shiftPhysicalSwap_mem_unitaryGroup d)

/-- The canonical-form-II fixed matrix of $\widetilde U_1$ is the one-by-one identity.
Source: arXiv:1703.09188, `Erightleft` and `threeMPU2` (lines 269--281 and 2046--2062). -/
theorem shiftExampleTildeU₁CanonicalFormII_rho (d : ℕ) [NeZero d] :
    (shiftExampleTildeU₁CanonicalFormII d).ρ = 1 :=
  eq_one_of_trace_one_fin_one (shiftExampleTildeU₁CanonicalFormII d).ρ_trace

/-- $\widetilde U_1 = \mathbb S U_1$ is simple.
Source: arXiv:1703.09188, Definition III.2 and `threeMPU2`. -/
theorem shiftExampleTildeU₁_isMPUSimple (d : ℕ) : IsMPUSimple (shiftExampleTildeU₁ d) :=
  (shiftExampleU₁_isMPUSimple d).ketLeftMul (shiftPhysicalSwap_mem_unitaryGroup d)

/-- $\widetilde U_2 = \mathbb S U_2$ admits canonical-form-II data with fixed matrix
`shiftPaperWeightSquared d`.
Source: arXiv:1703.09188, `Erightleft`, `threeMPU2`, and `SFu1u3` (lines 2046--2099). -/
theorem shiftExampleTildeU₂_exists_canonicalFormII_weight (d : ℕ) [NeZero d] :
    ∃ h : IsMPUCanonicalFormII (shiftExampleTildeU₂ d), h.ρ = shiftPaperWeightSquared d := by
  obtain ⟨h, hρ⟩ := shiftExampleU₂_exists_canonicalFormII_weight d
  exact ⟨h.ketLeftMul (shiftPhysicalSwap_mem_unitaryGroup d), hρ⟩

/-- $\widetilde U_2 = \mathbb S U_2$ is simple.
Source: arXiv:1703.09188, Definition III.2 and `threeMPU2`. -/
theorem shiftExampleTildeU₂_isMPUSimple (d : ℕ) [NeZero d] :
    IsMPUSimple (shiftExampleTildeU₂ d) :=
  (shiftExampleU₂_isMPUSimple d).ketLeftMul (shiftPhysicalSwap_mem_unitaryGroup d)

/-- Trace-normalized source factors for $\widetilde U_1 = \mathbb S U_1$ (bond dimension one,
weight `1`). Source: arXiv:1703.09188, `Y1Y1X1X1`, `threeMPU2`, and `SFu1u3` (2046--2099). -/
noncomputable def shiftExampleTildeU₁PaperSourceFactors (d : ℕ) :
    SourceFactors (shiftExampleTildeU₁ d) (1 : Matrix (Fin 1) (Fin 1) ℂ) :=
  (shiftExampleU₁SourceFactors d).ketLeftMul (shiftPhysicalSwap_mem_unitaryGroup d)

/-- Trace-normalized source factors for $\widetilde U_2 = \mathbb S U_2$ (weight
`shiftPaperWeightSquared d`).
Source: arXiv:1703.09188, `Y1Y1X1X1`, `threeMPU2`, and `SFu1u3` (lines 2046--2099). -/
noncomputable def shiftExampleTildeU₂PaperSourceFactors (d : ℕ) [NeZero d] :
    SourceFactors (shiftExampleTildeU₂ d) (shiftPaperWeightSquared d) :=
  (shiftExampleU₂PaperSourceFactors d).ketLeftMul (shiftPhysicalSwap_mem_unitaryGroup d)

/-- Left source-rank coordinates for $\widetilde U_1$ (swapped pair order matching
$(\mathbb S \otimes \mathbb S, I \otimes I)$).
Source: arXiv:1703.09188, `SFu1u3` (lines 2090--2099). -/
noncomputable def shiftExampleTildeU₁LeftRankEquiv (d : ℕ) :
    Fin d × Fin d ≃ Fin ℓ[shiftExampleTildeU₁ d] :=
  (Equiv.prodComm (Fin d) (Fin d)).trans <| (shiftExampleU₁LeftRankEquiv d).trans <|
    finCongr (leftRank_ketLeftMul (shiftExampleU₁ d) (shiftPhysicalSwap_mem_unitaryGroup d)).symm

/-- Right source-rank coordinates for $\widetilde U_1$ (swapped pair order matching
$(\mathbb S \otimes \mathbb S, I \otimes I)$).
Source: arXiv:1703.09188, `SFu1u3` (lines 2090--2099). -/
noncomputable def shiftExampleTildeU₁RightRankEquiv (d : ℕ) :
    Fin d × Fin d ≃ Fin r[shiftExampleTildeU₁ d] :=
  (Equiv.prodComm (Fin d) (Fin d)).trans <| (shiftExampleU₁RightRankEquiv d).trans <|
    finCongr (rightRank_ketLeftMul (shiftExampleU₁ d) (shiftPhysicalSwap_mem_unitaryGroup d)).symm

/-- Left source-rank coordinates for $\widetilde U_2$.
Source: arXiv:1703.09188, `SFu1u3` (lines 2090--2099). -/
noncomputable def shiftExampleTildeU₂LeftRankEquiv (d : ℕ) [NeZero d] :
    Fin d × Fin d ≃ Fin ℓ[shiftExampleTildeU₂ d] :=
  (shiftExampleU₂LeftRankEquiv d).trans <|
    finCongr (leftRank_ketLeftMul (shiftExampleU₂ d) (shiftPhysicalSwap_mem_unitaryGroup d)).symm

/-- Right source-rank coordinates for $\widetilde U_2$.
Source: arXiv:1703.09188, `SFu1u3` (lines 2090--2099). -/
noncomputable def shiftExampleTildeU₂RightRankEquiv (d : ℕ) [NeZero d] :
    Fin d × Fin d ≃ Fin r[shiftExampleTildeU₂ d] :=
  (shiftExampleU₂RightRankEquiv d).trans <|
    finCongr (rightRank_ketLeftMul (shiftExampleU₂ d) (shiftPhysicalSwap_mem_unitaryGroup d)).symm

private theorem kronecker_shiftPhysicalSwap_mul_apply {d : ℕ} {β : Type*}
    (M : Matrix (Fin (d * d) × Fin (d * d)) β ℂ) (i j k l : Fin d) (col : β) :
    ((shiftPhysicalSwap d ⊗ₖ shiftPhysicalSwap d) * M)
        (finProdFinEquiv (i, j), finProdFinEquiv (k, l)) col =
      M (finProdFinEquiv (j, i), finProdFinEquiv (l, k)) col := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp_rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, shiftPhysicalSwap_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single j (fun x _ hx ↦ by simp [Ne.symm hx]) (by simp),
    Finset.sum_eq_single i (fun x _ hx ↦ by simp [Ne.symm hx]) (by simp),
    Finset.sum_eq_single l (fun x _ hx ↦ by simp [Ne.symm hx]) (by simp),
    Finset.sum_eq_single k (fun x _ hx ↦ by simp [Ne.symm hx]) (by simp)]
  simp

/-- The trace-normalized first source gate of $\widetilde U_1$ is $\mathbb S \otimes \mathbb S$.
Source: arXiv:1703.09188, `SFu1u3` (lines 2090--2099). -/
theorem shiftExampleTildeU₁Paper_sourceU_fourSpin_apply (d : ℕ) (a b c e i j k l : Fin d) :
    SourceFactors.sourceU (shiftExampleTildeU₁ d) (shiftExampleTildeU₁PaperSourceFactors d)
        (shiftExampleTildeU₁LeftRankEquiv d (a, b),
          shiftExampleTildeU₁RightRankEquiv d (c, e))
        (shiftTwoSitePhysicalEquiv d ((i, j), (k, l))) =
      swapTensorSwapMatrix d ((a, b), (c, e)) ((i, j), (k, l)) := by
  have h := SourceFactors.sourceU_ketLeftMul_apply (shiftExampleU₁SourceFactors d)
    (shiftPhysicalSwap_mem_unitaryGroup d)
    (shiftExampleU₁LeftRankEquiv d (b, a)) (shiftExampleU₁RightRankEquiv d (e, c))
    (finProdFinEquiv (i, j)) (finProdFinEquiv (k, l))
  change SourceFactors.sourceU (shiftExampleTildeU₁ d) (shiftExampleTildeU₁PaperSourceFactors d)
      (shiftExampleTildeU₁LeftRankEquiv d (a, b), shiftExampleTildeU₁RightRankEquiv d (c, e))
      (shiftTwoSitePhysicalEquiv d ((i, j), (k, l))) = _ at h
  rw [h]
  simpa [shiftExampleU₁SourceURowEquiv, shiftTwoSitePhysicalEquiv, swapTensorSwapMatrix_apply,
    identityTensorIdentityMatrix_apply, and_assoc, and_left_comm, and_comm] using
    shiftExampleU₁_sourceU_fourSpin_apply d b a e c i j k l

/-- The trace-normalized second source gate of $\widetilde U_1$ is $I \otimes I$.
Source: arXiv:1703.09188, `SFu1u3` (lines 2090--2099). -/
theorem shiftExampleTildeU₁Paper_sourceV_fourSpin_apply (d : ℕ) (i j k l a b c e : Fin d) :
    SourceFactors.sourceV (shiftExampleTildeU₁ d) (shiftExampleTildeU₁PaperSourceFactors d)
        (shiftTwoSitePhysicalEquiv d ((i, j), (k, l)))
        (shiftExampleTildeU₁RightRankEquiv d (a, b),
          shiftExampleTildeU₁LeftRankEquiv d (c, e)) =
      identityTensorIdentityMatrix d ((i, j), (k, l)) ((a, b), (c, e)) := by
  have h := SourceFactors.sourceV_ketLeftMul_apply (shiftExampleU₁SourceFactors d)
    (shiftPhysicalSwap_mem_unitaryGroup d)
    (finProdFinEquiv (i, j)) (finProdFinEquiv (k, l))
    (shiftExampleU₁RightRankEquiv d (b, a)) (shiftExampleU₁LeftRankEquiv d (e, c))
  change SourceFactors.sourceV (shiftExampleTildeU₁ d) (shiftExampleTildeU₁PaperSourceFactors d)
      (shiftTwoSitePhysicalEquiv d ((i, j), (k, l)))
      (shiftExampleTildeU₁RightRankEquiv d (a, b), shiftExampleTildeU₁LeftRankEquiv d (c, e)) =
    _ at h
  rw [h, kronecker_shiftPhysicalSwap_mul_apply]
  simpa [shiftTwoSitePhysicalEquiv, shiftExampleU₁SourceVColumnEquiv,
    identityTensorIdentityMatrix_apply, and_assoc, and_left_comm, and_comm] using
    shiftExampleU₁_sourceV_fourSpin_apply d j i l k b a e c

/-- The trace-normalized first source gate of $\widetilde U_2$ is $I \otimes \mathbb S \otimes I$.
Source: arXiv:1703.09188, `eq:uv2_U2` and `SFu1u3` (lines 2018--2026 and 2090--2099). -/
theorem shiftExampleTildeU₂Paper_sourceU_fourSpin_apply (d : ℕ) [NeZero d]
    (a b c e i j k l : Fin d) :
    SourceFactors.sourceU (shiftExampleTildeU₂ d) (shiftExampleTildeU₂PaperSourceFactors d)
        (shiftExampleTildeU₂LeftRankEquiv d (a, b),
          shiftExampleTildeU₂RightRankEquiv d (c, e))
        (shiftTwoSitePhysicalEquiv d ((i, j), (k, l))) =
      identitySwapIdentityMatrix d ((a, b), (c, e)) ((i, j), (k, l)) := by
  have h := SourceFactors.sourceU_ketLeftMul_apply (shiftExampleU₂PaperSourceFactors d)
    (shiftPhysicalSwap_mem_unitaryGroup d)
    (shiftExampleU₂LeftRankEquiv d (a, b)) (shiftExampleU₂RightRankEquiv d (c, e))
    (finProdFinEquiv (i, j)) (finProdFinEquiv (k, l))
  change SourceFactors.sourceU (shiftExampleTildeU₂ d) (shiftExampleTildeU₂PaperSourceFactors d)
      (shiftExampleTildeU₂LeftRankEquiv d (a, b), shiftExampleTildeU₂RightRankEquiv d (c, e))
      (shiftTwoSitePhysicalEquiv d ((i, j), (k, l))) = _ at h
  rw [h]
  exact shiftExampleU₂Paper_sourceU_fourSpin_apply d a b c e i j k l

/-- The trace-normalized second source gate of $\widetilde U_2$ is
$(\mathbb S \otimes \mathbb S)(\mathbb S \otimes \mathbb S)(I \otimes \mathbb S \otimes I) =
I \otimes \mathbb S \otimes I$.
Source: arXiv:1703.09188, `eq:uv2_U2` and `SFu1u3` (lines 2018--2026 and 2090--2099). -/
theorem shiftExampleTildeU₂Paper_sourceV_fourSpin_apply (d : ℕ) [NeZero d]
    (i j k l a b c e : Fin d) :
    SourceFactors.sourceV (shiftExampleTildeU₂ d) (shiftExampleTildeU₂PaperSourceFactors d)
        (shiftTwoSitePhysicalEquiv d ((i, j), (k, l)))
        (shiftExampleTildeU₂RightRankEquiv d (a, b),
          shiftExampleTildeU₂LeftRankEquiv d (c, e)) =
      identitySwapIdentityMatrix d ((i, j), (k, l)) ((a, b), (c, e)) := by
  have h := SourceFactors.sourceV_ketLeftMul_apply (shiftExampleU₂PaperSourceFactors d)
    (shiftPhysicalSwap_mem_unitaryGroup d)
    (finProdFinEquiv (i, j)) (finProdFinEquiv (k, l))
    (shiftExampleU₂RightRankEquiv d (a, b)) (shiftExampleU₂LeftRankEquiv d (c, e))
  change SourceFactors.sourceV (shiftExampleTildeU₂ d) (shiftExampleTildeU₂PaperSourceFactors d)
      (shiftTwoSitePhysicalEquiv d ((i, j), (k, l)))
      (shiftExampleTildeU₂RightRankEquiv d (a, b), shiftExampleTildeU₂LeftRankEquiv d (c, e)) =
    _ at h
  rw [h, kronecker_shiftPhysicalSwap_mul_apply]
  simpa [shiftTwoSitePhysicalEquiv, shiftExampleU₂SourceVColumnEquiv,
    swapTensorSwapMatrix_mul_identitySwapIdentityMatrix_apply,
    identitySwapIdentityMatrix_apply, and_assoc, and_left_comm, and_comm] using
    shiftExampleU₂Paper_sourceV_fourSpin_apply d j i l k a b c e

private noncomputable def blockedStandardFormOfSourceFactors {d D : ℕ} [NeZero d] (hD : 0 < D)
    {U : MPOTensor (d * d) D} {ρ : Matrix (Fin D) (Fin D) ℂ} (S : SourceFactors U ρ)
    (eL : Fin d × Fin d ≃ Fin ℓ[U]) (eR : Fin d × Fin d ≃ Fin r[U])
    (uM vM : Matrix ((Fin d × Fin d) × (Fin d × Fin d)) ((Fin d × Fin d) × (Fin d × Fin d)) ℂ)
    (huM : uM.IsUnitaryBetween) (hvM : vM.IsUnitaryBetween)
    (hu : ∀ a b c e i j k l, SourceFactors.sourceU U S (eL (a, b), eR (c, e))
        (shiftTwoSitePhysicalEquiv d ((i, j), (k, l))) = uM ((a, b), (c, e)) ((i, j), (k, l)))
    (hv : ∀ i j k l a b c e, SourceFactors.sourceV U S
        (shiftTwoSitePhysicalEquiv d ((i, j), (k, l))) (eR (a, b), eL (c, e)) =
        vM ((i, j), (k, l)) ((a, b), (c, e))) :
    TwoSiteStandardFormData (U.blockOp 2)
      (Matrix.reindex (shiftTwoSitePhysicalEquiv d) (shiftTwoSitePhysicalEquiv d) uM)
      (Matrix.reindex (shiftTwoSitePhysicalEquiv d) (shiftTwoSitePhysicalEquiv d) vM) := by
  classical
  let fL := finProdFinEquiv.symm.trans eL
  let fR := finProdFinEquiv.symm.trans eR
  have hdecode (x : Fin (d * d)) : finProdFinEquiv (x.divNat, x.modNat) = x :=
    finProdFinEquiv.apply_symm_apply x
  have hu' (l r i j : Fin (d * d)) :
      SourceFactors.sourceU U S (fL l, fR r) (i, j) =
        Matrix.reindex (shiftTwoSitePhysicalEquiv d) (shiftTwoSitePhysicalEquiv d) uM
          (l, r) (i, j) := by
    simpa [fL, fR, shiftTwoSitePhysicalEquiv, Matrix.reindex_apply, hdecode] using
      hu l.divNat l.modNat r.divNat r.modNat i.divNat i.modNat j.divNat j.modNat
  have hv' (i j r l : Fin (d * d)) :
      Matrix.reindex (shiftTwoSitePhysicalEquiv d) (shiftTwoSitePhysicalEquiv d) vM
          (i, j) (r, l) =
        SourceFactors.sourceV U S (i, j) (fR r, fL l) := by
    simpa [fL, fR, shiftTwoSitePhysicalEquiv, Matrix.reindex_apply, hdecode] using
      (hv i.divNat i.modNat j.divNat j.modNat r.divNat r.modNat l.divNat l.modNat).symm
  refine {
    phys_nonempty := inferInstance, bond_pos := hD,
    left_pos := Nat.mul_pos (NeZero.pos d) (NeZero.pos d),
    right_pos := Nat.mul_pos (NeZero.pos d) (NeZero.pos d),
    X₁ := fun i r ↦ S.X₁ i (fR r), X₂ := fun i l ↦ S.X₂ i (fL l),
    u_unitary := huM.reindex _ _ _, v_unitary := hvM.reindex _ _ _,
    v_apply := hv', W_apply := ?_ }
  intro i j α γ
  rw [SourceFactors.blockOp_two_apply_eq_sum_X₂_mul_sourceU_mul_X₁ U S, ← Equiv.sum_comp fL]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Equiv.sum_comp fR]
  simp only [hu']

private theorem blockedStandardFormOfSourceFactors_normalized {d D : ℕ} [NeZero d] (hD : 0 < D)
    {U : MPOTensor (d * d) D} {ρ : Matrix (Fin D) (Fin D) ℂ} (S : SourceFactors U ρ)
    (eL : Fin d × Fin d ≃ Fin ℓ[U]) (eR : Fin d × Fin d ≃ Fin r[U])
    (uM vM : Matrix ((Fin d × Fin d) × (Fin d × Fin d)) ((Fin d × Fin d) × (Fin d × Fin d)) ℂ)
    (huM : uM.IsUnitaryBetween) (hvM : vM.IsUnitaryBetween) (hu hv) :
    let T := blockedStandardFormOfSourceFactors hD S eL eR uM vM huM hvM hu hv
    T.X₁ᴴ * sourceWeight (α := Fin (d * d)) ρ * T.X₁ = 1 ∧ T.X₂.IsIsometry := by
  let fR := finProdFinEquiv.symm.trans eR
  let fL := finProdFinEquiv.symm.trans eL
  constructor
  · ext r t
    change (S.X₁ᴴ * sourceWeight (α := Fin (d * d)) ρ * S.X₁) (fR r) (fR t) =
      (1 : Matrix (Fin (d * d)) (Fin (d * d)) ℂ) r t
    rw [S.X₁_weighted_isometry]; simp [Matrix.one_apply]
  · exact S.X₂_isometry.reindex S.X₂ (Equiv.refl _) fL.symm

/-- Definition-SF standard form of `(shiftExampleTildeU₁ d).blockOp 2` with gates
`(𝕊 ⊗ 𝕊, 1 ⊗ 1)`, pulled back from `shiftExampleTildeU₁PaperSourceFactors d`.
Source: arXiv:1703.09188, Definition `SF` (lines 603--622) and `SFu1u3` (2090--2099). -/
noncomputable def shiftExampleTildeU₁BlockedStandardForm (d : ℕ) [NeZero d] :
    TwoSiteStandardFormData ((shiftExampleTildeU₁ d).blockOp 2)
      (Matrix.reindex (shiftTwoSitePhysicalEquiv d) (shiftTwoSitePhysicalEquiv d)
        (swapTensorSwapMatrix d))
      (Matrix.reindex (shiftTwoSitePhysicalEquiv d) (shiftTwoSitePhysicalEquiv d)
        (identityTensorIdentityMatrix d)) :=
  blockedStandardFormOfSourceFactors Nat.one_pos (shiftExampleTildeU₁PaperSourceFactors d)
    (shiftExampleTildeU₁LeftRankEquiv d) (shiftExampleTildeU₁RightRankEquiv d)
    (swapTensorSwapMatrix d) (identityTensorIdentityMatrix d)
    (swapTensorSwapMatrix_isUnitaryBetween d)
    (by
      have h1 : (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ).IsIsometry := by
        simp [Matrix.IsIsometry]
      exact (Matrix.IsIsometry.kronecker _ _ h1 h1).isUnitaryBetween_of_card_eq _ rfl)
    (shiftExampleTildeU₁Paper_sourceU_fourSpin_apply d)
    (shiftExampleTildeU₁Paper_sourceV_fourSpin_apply d)

/-- The blocked standard form of $\widetilde U_1$ retains the trace-normalized source-factor
identities. Source: arXiv:1703.09188, `Y1Y1X1X1` and `SFu1u3` (lines 2090--2099). -/
theorem shiftExampleTildeU₁BlockedStandardForm_normalized (d : ℕ) [NeZero d] :
    let T := shiftExampleTildeU₁BlockedStandardForm d
    T.X₁ᴴ * sourceWeight (α := Fin (d * d)) (1 : Matrix (Fin 1) (Fin 1) ℂ) * T.X₁ = 1 ∧
      T.X₂.IsIsometry :=
  blockedStandardFormOfSourceFactors_normalized Nat.one_pos
    (shiftExampleTildeU₁PaperSourceFactors d)
    (shiftExampleTildeU₁LeftRankEquiv d) (shiftExampleTildeU₁RightRankEquiv d)
    _ _ _ _ _ _

/-- Definition-SF standard form of `(shiftExampleTildeU₂ d).blockOp 2` with gates
`(1 ⊗ 𝕊 ⊗ 1, 1 ⊗ 𝕊 ⊗ 1)`, pulled back from `shiftExampleTildeU₂PaperSourceFactors d`.
Source: arXiv:1703.09188, Definition `SF` (lines 603--622) and `SFu1u3` (2090--2099). -/
noncomputable def shiftExampleTildeU₂BlockedStandardForm (d : ℕ) [NeZero d] :
    TwoSiteStandardFormData ((shiftExampleTildeU₂ d).blockOp 2)
      (Matrix.reindex (shiftTwoSitePhysicalEquiv d) (shiftTwoSitePhysicalEquiv d)
        (identitySwapIdentityMatrix d))
      (Matrix.reindex (shiftTwoSitePhysicalEquiv d) (shiftTwoSitePhysicalEquiv d)
        (identitySwapIdentityMatrix d)) :=
  blockedStandardFormOfSourceFactors (Nat.mul_pos (NeZero.pos d) (NeZero.pos d))
    (shiftExampleTildeU₂PaperSourceFactors d)
    (shiftExampleTildeU₂LeftRankEquiv d) (shiftExampleTildeU₂RightRankEquiv d)
    (identitySwapIdentityMatrix d) (identitySwapIdentityMatrix d)
    (identitySwapIdentityMatrix_isUnitaryBetween d)
    (identitySwapIdentityMatrix_isUnitaryBetween d)
    (shiftExampleTildeU₂Paper_sourceU_fourSpin_apply d)
    (shiftExampleTildeU₂Paper_sourceV_fourSpin_apply d)

/-- The blocked standard form of $\widetilde U_2$ retains the trace-normalized source-factor
identities. Source: arXiv:1703.09188, `Y1Y1X1X1` and `SFu1u3` (lines 2090--2099). -/
theorem shiftExampleTildeU₂BlockedStandardForm_normalized (d : ℕ) [NeZero d] :
    let T := shiftExampleTildeU₂BlockedStandardForm d
    T.X₁ᴴ * sourceWeight (α := Fin (d * d)) (shiftPaperWeightSquared d) * T.X₁ = 1 ∧
      T.X₂.IsIsometry :=
  blockedStandardFormOfSourceFactors_normalized (Nat.mul_pos (NeZero.pos d) (NeZero.pos d))
    (shiftExampleTildeU₂PaperSourceFactors d)
    (shiftExampleTildeU₂LeftRankEquiv d) (shiftExampleTildeU₂RightRankEquiv d)
    _ _ _ _ _ _

/-! ### Two-block gate matching and one-site translation obstruction -/

private theorem staircaseMiddle_swapMatrix_eq (d : ℕ) :
    staircaseMiddle (A := Fin d) (E := Fin d) (Matrix.swapMatrix d) =
      identitySwapIdentityMatrix d := by
  ext ⟨⟨a, b⟩, c, e⟩ ⟨⟨i, j⟩, k, l⟩
  simp only [staircaseMiddle, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.swapMatrix_apply, identitySwapIdentityMatrix_apply]
  by_cases ha : a = i <;> by_cases hb : b = k <;> by_cases hc : c = j <;> by_cases he : e = l <;>
    simp [ha, hb, hc, he]

/-- The four-spin source gates of $(U_3)_2$, $(\widetilde U_1)_2$, and $(\widetilde U_2)_2$
coincide with the two-block gates $(v_{23}(u \otimes u), v_{23})$ of
$(u_3, v_3) = (\mathbb S, \mathbb S)$,
$(\widetilde u_1, \widetilde v_1) = (\mathbb S, I \otimes I)$, and
$(\widetilde u_2, \widetilde v_2) = (I \otimes I, \mathbb S)$.
Source: arXiv:1703.09188, lines 1657--1674, 2009--2034, 2090--2099. -/
theorem shiftBlockedSourceGates_eq_twoBlockGates (d : ℕ) :
    (staircaseMiddle (A := Fin d) (E := Fin d) (Matrix.swapMatrix d) *
        (Matrix.swapMatrix d ⊗ₖ Matrix.swapMatrix d) =
      identitySwapIdentityMatrix d * swapTensorSwapMatrix d ∧
      staircaseMiddle (A := Fin d) (E := Fin d) (Matrix.swapMatrix d) =
        identitySwapIdentityMatrix d) ∧
    (staircaseMiddle (A := Fin d) (E := Fin d) (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) *
        (Matrix.swapMatrix d ⊗ₖ Matrix.swapMatrix d) = swapTensorSwapMatrix d ∧
      staircaseMiddle (A := Fin d) (E := Fin d) (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) =
        identityTensorIdentityMatrix d) ∧
    (staircaseMiddle (A := Fin d) (E := Fin d) (Matrix.swapMatrix d) *
        ((1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ 1) =
      identitySwapIdentityMatrix d ∧
      staircaseMiddle (A := Fin d) (E := Fin d) (Matrix.swapMatrix d) =
        identitySwapIdentityMatrix d) := by
  have hId : (1 : Matrix ((Fin d × Fin d) × (Fin d × Fin d)) _ ℂ) =
      identityTensorIdentityMatrix d := by
    rw [identityTensorIdentityMatrix, Matrix.one_kronecker_one]
  refine ⟨⟨?_, staircaseMiddle_swapMatrix_eq d⟩, ⟨?_, ?_⟩, ⟨?_, staircaseMiddle_swapMatrix_eq d⟩⟩
  · rw [staircaseMiddle_swapMatrix_eq, swapTensorSwapMatrix]
  · rw [staircaseMiddle_one, Matrix.one_mul, swapTensorSwapMatrix]
  · rw [staircaseMiddle_one, hId]
  · rw [staircaseMiddle_swapMatrix_eq, Matrix.one_kronecker_one, Matrix.mul_one]

private def flatToPairs {d N : ℕ} (g : Fin (N * 2) → Fin d) : Fin N → Fin (d * d) :=
  fun n ↦ finProdFinEquiv (g (finProdFinEquiv (n, (0 : Fin 2))),
    g (finProdFinEquiv (n, (1 : Fin 2))))

private theorem not_mpo_blockOp_two_of_shift_ne {d D₀ N : ℕ} (hN : 0 < N)
    (U : MPOTensor (d * d) D₀) (fσ fτ : Fin (N * 2) → Fin d)
    (hne : mpo U N (flatToPairs (rotateConfig (N * 2) d fσ))
        (flatToPairs (rotateConfig (N * 2) d fτ)) ≠
      mpo U N (flatToPairs fσ) (flatToPairs fτ)) :
    ¬ ∃ (D : ℕ) (W : MPOTensor d D), ∀ M : ℕ, 0 < M →
      mpo (W.blockOp 2) M = mpo (reindexPhysical (shiftPairPhysicalEquiv d) U) M := by
  rintro ⟨D, W, hW⟩
  apply hne
  let e := Kraus.blockConfigEquiv (Fin d) N 2
  have hshift : mpo (W.blockOp 2) N (e.symm (rotateConfig (N * 2) d fσ))
      (e.symm (rotateConfig (N * 2) d fτ)) = mpo (W.blockOp 2) N (e.symm fσ) (e.symm fτ) := by
    rw [mpo_blockOp]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      show ∀ x, Kraus.blockConfigEquiv (Fin d) N 2 (e.symm x) = x from e.apply_symm_apply]
    exact congrFun (congrFun (mpo_submatrix_rotateConfig W (N * 2)) fσ) fτ
  rw [hW N hN, mpo_reindexPhysical] at hshift
  exact hshift

private theorem finTupleProdEquiv_flatToPairs {d N : ℕ} (g : Fin (N * 2) → Fin d) :
    finTupleProdEquiv N d d (flatToPairs g) =
      (fun n : Fin N ↦ g (finProdFinEquiv (n, (0 : Fin 2))),
        fun n : Fin N ↦ g (finProdFinEquiv (n, (1 : Fin 2)))) := by
  ext n <;> simp [finTupleProdEquiv, flatToPairs]

/-- **One-site translation obstruction for unblocked `U₃`:** for `1 < d`, no single-spin tensor `W`
realizes `shiftExampleU₃ d` (read on pairs of spins) via `W.blockOp 2`.
Source: arXiv:1703.09188, Definition `SF` (lines 603--622) and `eq:SF_u1_u3`, `eq:uv2_U3`. -/
theorem shiftExampleU₃_not_mpo_blockOp_two {d : ℕ} (hd : 1 < d) :
    ¬ ∃ (D : ℕ) (W : MPOTensor d D), ∀ N : ℕ, 0 < N →
      mpo (W.blockOp 2) N =
        mpo (reindexPhysical (shiftPairPhysicalEquiv d) (shiftExampleU₃ d)) N := by
  let z0 : Fin d := ⟨0, by omega⟩; let z1 : Fin d := ⟨1, hd⟩
  have h01 : z1 ≠ z0 := by simp [z0, z1, Fin.ext_iff]
  let fσ : Fin (3 * 2) → Fin d := fun k ↦ if k = (0 : Fin 6) then z1 else z0
  let fτ : Fin (3 * 2) → Fin d := fun k ↦ if k = (4 : Fin 6) then z1 else z0
  refine not_mpo_blockOp_two_of_shift_ne (by omega : 0 < 3) (shiftExampleU₃ d) fσ fτ ?_
  rw [mpo_shiftExampleU₃]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    finTupleProdEquiv_flatToPairs, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply,
    Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
    Option.some.injEq]
  have hr1 : rotateConfig 3 d (fun n : Fin 3 ↦ fσ (finProdFinEquiv (n, (0 : Fin 2)))) =
      fun n : Fin 3 ↦ fτ (finProdFinEquiv (n, (0 : Fin 2))) := by
    funext n; fin_cases n <;>
      simp [rotateConfig_apply, finRotate_apply, fσ, fτ, finProdFinEquiv]
  have hr2 : rotateConfig 3 d (fun n : Fin 3 ↦ fτ (finProdFinEquiv (n, (1 : Fin 2)))) =
      fun n : Fin 3 ↦ fσ (finProdFinEquiv (n, (1 : Fin 2))) := by
    funext n; fin_cases n <;>
      simp [rotateConfig_apply, finRotate_apply, fσ, fτ, finProdFinEquiv]
  have hlne : rotateConfig 3 d
      (fun n : Fin 3 ↦ rotateConfig (3 * 2) d fτ (finProdFinEquiv (n, (1 : Fin 2)))) ≠
      fun n : Fin 3 ↦ rotateConfig (3 * 2) d fσ (finProdFinEquiv (n, (1 : Fin 2))) := by
    intro heq
    have hval := congrFun heq (0 : Fin 3)
    simp only [rotateConfig_apply, Function.comp_apply, finRotate_apply, fσ, fτ] at hval
    have hL : finProdFinEquiv ((0 : Fin 3) + 1, (1 : Fin 2)) + 1 = (4 : Fin 6) := by decide
    have hR : finProdFinEquiv ((0 : Fin 3), (1 : Fin 2)) + 1 ≠ (0 : Fin 6) := by decide
    simp only [hL, hR, ↓reduceIte] at hval
    exact h01 hval
  simp only [hr1, hr2, hlne, ↓reduceIte, star_zero, star_one, mul_zero, mul_one]
  exact zero_ne_one

/-- **One-site translation obstruction for unblocked $\widetilde U_1$:** for `1 < d`, no
single-spin tensor `W` realizes `shiftExampleTildeU₁ d` (read on pairs of spins) via `W.blockOp 2`.
Source: arXiv:1703.09188, Definition `SF` (lines 603--622) and `SFu1u3` (lines 2090--2099). -/
theorem shiftExampleTildeU₁_not_mpo_blockOp_two {d : ℕ} (hd : 1 < d) :
    ¬ ∃ (D : ℕ) (W : MPOTensor d D), ∀ N : ℕ, 0 < N →
      mpo (W.blockOp 2) N =
        mpo (reindexPhysical (shiftPairPhysicalEquiv d) (shiftExampleTildeU₁ d)) N := by
  let z0 : Fin d := ⟨0, by omega⟩; let z1 : Fin d := ⟨1, hd⟩
  have h01 : z0 ≠ z1 := by simp [z0, z1, Fin.ext_iff]
  let fσ : Fin (2 * 2) → Fin d := fun k ↦ if k = (0 : Fin 4) then z1 else z0
  let fτ : Fin (2 * 2) → Fin d := fun k ↦ if k = (1 : Fin 4) then z1 else z0
  refine not_mpo_blockOp_two_of_shift_ne (by omega : 0 < 2) (shiftExampleTildeU₁ d) fσ fτ ?_
  rw [mpo_shiftExampleTildeU₁]
  simp only [Matrix.piKronecker_apply, flatToPairs, shiftPhysicalSwap_apply, Fin.prod_univ_two,
    rotateConfig_apply, Function.comp_apply, finRotate_apply, fσ, fτ]
  have h00 : finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)) = (0 : Fin 4) := by decide
  have h01' : finProdFinEquiv ((0 : Fin 2), (1 : Fin 2)) = (1 : Fin 4) := by decide
  have h10 : finProdFinEquiv ((1 : Fin 2), (0 : Fin 2)) = (2 : Fin 4) := by decide
  have h11 : finProdFinEquiv ((1 : Fin 2), (1 : Fin 2)) = (3 : Fin 4) := by decide
  simp [h00, h01', h10, h11, h01]

/-- **One-site translation obstruction for unblocked $\widetilde U_2$:** for `1 < d`, no
single-spin tensor `W` realizes `shiftExampleTildeU₂ d` (read on pairs of spins) via `W.blockOp 2`.
Source: arXiv:1703.09188, Definition `SF` (lines 603--622) and `SFu1u3` (lines 2090--2099). -/
theorem shiftExampleTildeU₂_not_mpo_blockOp_two {d : ℕ} (hd : 1 < d) :
    ¬ ∃ (D : ℕ) (W : MPOTensor d D), ∀ N : ℕ, 0 < N →
      mpo (W.blockOp 2) N =
        mpo (reindexPhysical (shiftPairPhysicalEquiv d) (shiftExampleTildeU₂ d)) N := by
  let z0 : Fin d := ⟨0, by omega⟩; let z1 : Fin d := ⟨1, hd⟩
  have h01 : z1 ≠ z0 := by simp [z0, z1, Fin.ext_iff]
  let fσ : Fin (2 * 2) → Fin d := fun k ↦ if k = (0 : Fin 4) then z1 else z0
  let fτ : Fin (2 * 2) → Fin d := fun k ↦ if k = (3 : Fin 4) then z1 else z0
  refine not_mpo_blockOp_two_of_shift_ne (by omega : 0 < 2) (shiftExampleTildeU₂ d) fσ fτ ?_
  rw [mpo_shiftExampleTildeU₂]
  have hmul (g h : Fin (2 * 2) → Fin d) :
      ((Matrix.piKronecker fun _ : Fin 2 ↦ shiftPhysicalSwap d) *
          Matrix.reindex (finTupleProdEquiv 2 d d).symm (finTupleProdEquiv 2 d d).symm
            ((Equiv.Perm.permMatrix ℂ (rotateConfig 2 d))ᴴ ⊗ₖ
              Equiv.Perm.permMatrix ℂ (rotateConfig 2 d)))
        (flatToPairs g) (flatToPairs h) =
      (if rotateConfig 2 d (fun n : Fin 2 ↦ h (finProdFinEquiv (n, (0 : Fin 2)))) =
            fun n : Fin 2 ↦ g (finProdFinEquiv (n, (1 : Fin 2))) then (1 : ℂ) else 0) *
        (if rotateConfig 2 d (fun n : Fin 2 ↦ g (finProdFinEquiv (n, (0 : Fin 2)))) =
            fun n : Fin 2 ↦ h (finProdFinEquiv (n, (1 : Fin 2))) then (1 : ℂ) else 0) := by
    rw [Matrix.mul_apply]
    let mid : Fin 2 → Fin (d * d) := fun n ↦
      finProdFinEquiv (g (finProdFinEquiv (n, (1 : Fin 2))), g (finProdFinEquiv (n, (0 : Fin 2))))
    rw [Finset.sum_eq_single mid]
    · have hswap : (Matrix.piKronecker fun _ : Fin 2 ↦ shiftPhysicalSwap d)
          (flatToPairs g) mid = 1 := by
        simp [Matrix.piKronecker_apply, flatToPairs, mid]
      rw [hswap, one_mul]
      have hmid : finTupleProdEquiv 2 d d mid =
          (fun n : Fin 2 ↦ g (finProdFinEquiv (n, (1 : Fin 2))),
            fun n : Fin 2 ↦ g (finProdFinEquiv (n, (0 : Fin 2)))) := by
        ext n <;> simp [finTupleProdEquiv, mid]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, hmid,
        finTupleProdEquiv_flatToPairs, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply,
        Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
        Option.some.injEq]
      split_ifs <;> simp
    · intro x _ hx
      obtain ⟨n, hn⟩ := Function.ne_iff.mp hx
      have hzero : (Matrix.piKronecker fun _ : Fin 2 ↦ shiftPhysicalSwap d)
          (flatToPairs g) x = 0 := by
        rw [Matrix.piKronecker_apply]
        refine Finset.prod_eq_zero (Finset.mem_univ n) ?_
        obtain ⟨⟨a, b⟩, hab⟩ := finProdFinEquiv.surjective (x n)
        rw [← hab] at hn ⊢
        simp only [flatToPairs, shiftPhysicalSwap_apply]
        split_ifs with hc
        · exact absurd (by simp [mid, hc.1, hc.2]) hn
        · rfl
      rw [hzero, zero_mul]
    · simp
  rw [hmul, hmul]
  have hr1 : rotateConfig 2 d (fun n : Fin 2 ↦ fτ (finProdFinEquiv (n, (0 : Fin 2)))) =
      fun n : Fin 2 ↦ fσ (finProdFinEquiv (n, (1 : Fin 2))) := by
    funext n; fin_cases n <;>
      simp [rotateConfig_apply, finRotate_apply, fσ, fτ, finProdFinEquiv]
  have hr2 : rotateConfig 2 d (fun n : Fin 2 ↦ fσ (finProdFinEquiv (n, (0 : Fin 2)))) =
      fun n : Fin 2 ↦ fτ (finProdFinEquiv (n, (1 : Fin 2))) := by
    funext n; fin_cases n <;>
      simp [rotateConfig_apply, finRotate_apply, fσ, fτ, finProdFinEquiv]
  have hlne : rotateConfig 2 d
      (fun n : Fin 2 ↦ rotateConfig (2 * 2) d fτ (finProdFinEquiv (n, (0 : Fin 2)))) ≠
      fun n : Fin 2 ↦ rotateConfig (2 * 2) d fσ (finProdFinEquiv (n, (1 : Fin 2))) := by
    intro heq
    have hval := congrFun heq (0 : Fin 2)
    simp only [rotateConfig_apply, Function.comp_apply, finRotate_apply, fσ, fτ] at hval
    have hL : finProdFinEquiv ((0 : Fin 2) + 1, (0 : Fin 2)) + 1 = (3 : Fin 4) := by decide
    have hR : finProdFinEquiv ((0 : Fin 2), (1 : Fin 2)) + 1 ≠ (0 : Fin 4) := by decide
    simp only [hL, hR, ↓reduceIte] at hval
    exact h01 hval
  simp only [hr1, hr2, hlne, ↓reduceIte, zero_mul, mul_one]
  exact zero_ne_one

end MPOTensor
