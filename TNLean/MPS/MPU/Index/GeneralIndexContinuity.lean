/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Index.FactorFreeSandwich
public import TNLean.MPS.MPU.CanonicalForm.MPUCanonicalForm
public import TNLean.MPS.MPU.Index.RepresentativeIndex
import QICLean.Channel.KrausMap.KrausSupportAbsorption
import TNLean.MPS.Operator.PairAlphabet
import QICLean.Analysis.Topology.MatrixRankClosed
import TNLean.MPS.MPU.Index.ReducedToHatTransport
import TNLean.MPS.MPU.Simple.RectangularSourceRanks
import TNLean.MPS.MPU.CanonicalForm.ReducedRepresentative
import TNLean.MPS.MPU.CanonicalForm.TransferStabilizationConverse
import QICLean.Kraus.BlockingTransfer
import TNLean.MPS.CanonicalForm.SimpleMPU.SimpleBlocking
import TNLean.MPS.MPU.CanonicalForm.ReducedCanonicalRepresentative
import TNLean.MPS.MPU.CanonicalForm.VirtualUnitaryGauge
import TNLean.MPS.MPU.Simple.VirtualSandwichBlocking
import TNLean.Tactic.MatrixReciprocalSmul
import QICLean.Kraus.Transfer

/-!
# Constancy of the MPU index along arbitrary continuous paths

This file proves Proposition IV.5 of Cirac--Pérez-García--Schuch--Verstraete
without assuming that the path is in canonical form. Let `x ↦ W(x)` be a
continuous path of tensors generating matrix product unitaries.

1. After blocking `k ≥ D²` sites, the normalized transfer matrix of `W(x)_k` is
   a rank-one projector `|ρ)(Φ|`. The transfer map is therefore
   `X ↦ tr(L X) R`, with the explicit positive semidefinite factors
   `R = ∑ₐ Aₐ Aₐ†` and `L = tr(R)⁻¹ ∑ₐ Aₐ† Aₐ`. Every letter is absorbed by the
   support projections: `Aₐ P = Aₐ = Q Aₐ`.
2. Let `T` be the reduced projection of `P` and `Q`. The reduced tensor
   `T W T`, restricted to the range of `T` and gauged by a congruence that
   brings the compressed pair `(T L T, T R T)` to `(1, Λ)` with `Λ` diagonal, is in
   canonical form II and generates the same MPU. Its source ranks are those of
   `L W R`.
3. By the fundamental theorem, every canonical-form-II tensor generating the
   same MPU has these ranks after blocking. The tensor `L W R` is the
   factor-free contraction of `W` with its own normalized transfer matrix, which
   is continuous in `W` with no choice of `L` and `R`.
4. Rank is lower semicontinuous and the product of the two ranks is the fixed
   number `d^{2k}`, so both ranks, and the index, are constant on `[0,1]`.

## Main results

* `MPOTensor.IsMPU.sourceRanks_canonicalFormII_blockOp_const` and
  `MPOTensor.IsMPU.sourceRanks_canonicalFormII_blockOp_pow_four_const`:
  the source ranks of the canonical-form-II representatives along the path,
  blocked at any length `k ≥ D²` or at `D⁴`, are constant.
* `MPOTensor.IsMPU.sourceRanks_canonicalForm_blockOp_const`: the same for
  representatives in canonical form.
* `MPOTensor.IsMPU.index_const_of_continuous`: the index is constant along the
  path.
* `MPOTensor.IsMPU.sourceRanks_blockOp_eq_factorFreeSandwich`: the
  pointwise identification of the canonical source ranks with the ranks of
  `L W R`.

## References

Cirac--Pérez-García--Schuch--Verstraete, arXiv:1703.09188,
Proposition `prop:continuity-index`, lines 733--818.
-/

@[expose] public section

open scoped Matrix ComplexOrder BigOperators MatrixOrder

namespace MPOTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

omit [Fintype α] [DecidableEq α] in
/-- A rectangular compression `Lf Mᵢⱼ Rt` has the periodic operators of `M` at
every positive length when every letter absorbs the corner `Rt Lf` on the
right.

Source: arXiv:1703.09188, Proposition IV.5, lines 773--783 (restriction of the
reduced tensor to the range of the reduced projection). -/
theorem mpo_rectangularSandwich_of_absorb {m : ℕ}
    (M : MPTensor (α × α) (Fin D)) (Lf : Matrix (Fin m) (Fin D) ℂ) (Rt : Matrix (Fin D) (Fin m) ℂ)
    (hright : ∀ i j, M (i, j) * (Rt * Lf) = M (i, j)) {N : ℕ} (hN : 0 < N) :
    mpo (fun ij => Lf * M ij * Rt) N = mpo M N := by
  exact mpo_eq_of_forall_trace_evalWord (fun w hw ↦
    Kraus.trace_evalWord_compress_of_right_absorb M Lf Rt (fun ij => hright ij.1 ij.2) w hw) hN

/-- **Canonical form II of a tensor with a rank-one transfer map.** Let `V`
generate MPU and let its normalized transfer map be `X ↦ tr(L X) R` with
positive semidefinite `L`, `R`. Restricting the reduced tensor
`T V T` to the range of the reduced projection `T` of the supports of `L` and
`R`, and gauging by `(T L T)^{1/2}` followed by a unitary, gives a tensor in
canonical form II with the same periodic operators at every positive length.
Both of its source ranks are those of the sandwich `L V R`.

Source: arXiv:1703.09188, Proposition IV.5, lines 756--804. -/
theorem exists_isMPUCanonicalFormII_of_transferMap_eq_trace_smul [Nonempty α]
    {V : MPTensor (α × α) (Fin D)} (hV : IsMPU V) {L R : Matrix (Fin D) (Fin D) ℂ}
    (hL : L.PosSemidef) (hR : R.PosSemidef)
    (hT : ∀ X, Kraus.mapLM (normalizedFlattening V) X = Matrix.trace (L * X) • R) :
    ∃ (m : ℕ) (B : MPTensor (α × α) (Fin m)), Nonempty (IsMPUCanonicalFormII B) ∧
      (∀ N, 0 < N → mpo B N = mpo V N) ∧
      r[B] = r[virtualSandwich L V R] ∧ ℓ[B] = ℓ[virtualSandwich L V R] := by
  set P := hL.supportProj with hPdef
  set Q := hR.supportProj with hQdef
  have hP : IsOrthogonalProjection P := hL.isOrthogonalProjection_supportProj
  have hc : ((Real.sqrt (Fintype.card α) : ℂ)⁻¹) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos (α := α))).ne')
  have hflat : ∀ i j,
      normalizedFlattening V (i, j) = ((Real.sqrt (Fintype.card α) : ℂ)⁻¹) • V (i, j) :=
    fun _ _ ↦ by simp [normalizedFlattening]
  -- The support-absorption lemmas are stated on a `Fin` alphabet: relabel along
  -- `Fintype.equivFin (α × α)`.
  let e := Fintype.equivFin (α × α)
  have hT' : ∀ X,
      Kraus.map (Kraus.reindexPhysical e.symm (normalizedFlattening V)) X =
        Matrix.trace (L * X) • R := fun X ↦
    (congrArg (fun f ↦ f X) (Kraus.transferMap_reindexPhysical_equiv e.symm
      (normalizedFlattening V))).trans (hT X)
  have hVP : ∀ i j, V (i, j) * P = V (i, j) := by
    intro i j
    have h := Kraus.mul_supportProj_of_map_eq_trace_smul _ hL hT' (e (i, j))
    simp only [Kraus.reindexPhysical, Equiv.symm_apply_apply] at h
    rw [hflat, Matrix.smul_mul] at h
    exact smul_right_injective _ hc h
  have hQV : ∀ i j, Q * V (i, j) = V (i, j) := by
    intro i j
    have h := Kraus.supportProj_mul_of_map_eq_trace_smul _ hR hT' (e (i, j))
    simp only [Kraus.reindexPhysical, Equiv.symm_apply_apply] at h
    rw [hflat, Matrix.mul_smul] at h
    exact smul_right_injective _ hc h
  set T := Matrix.reducedProjection P Q with hTdef
  have hTproj : IsOrthogonalProjection T := Matrix.reducedProjection_isOrthogonalProjection P Q
  obtain ⟨m, J, -, hJ, hJJ⟩ := hTproj.exists_support_isometry
  obtain ⟨hL', hR'⟩ :=
    compressed_fixed_pair_posDef_reducedProjection L R P Q hL hR rfl rfl J hJ hJJ
  obtain ⟨S, hSu, hSS, hΛpd, hΛdiag⟩ := hL'.exists_congruence_isDiag hR'
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).1 hSu
  set Λ := S * (Jᴴ * R * J) * Sᴴ with hΛdef
  set Lf : Matrix (Fin m) (Fin D) ℂ := S * Jᴴ with hLfdef
  set Rt : Matrix (Fin D) (Fin m) ℂ := J * S⁻¹ with hRtdef
  have hRtLf : Rt * Lf = T := by
    rw [hRtdef, hLfdef, Matrix.mul_assoc, ← Matrix.mul_assoc S⁻¹,
      Matrix.nonsing_inv_mul _ hSdet, Matrix.one_mul, hJJ]
  have hLfT : Lf * T = Lf := by
    rw [hLfdef, ← hJJ, Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, hJ, Matrix.one_mul]
  have hTRt : T * Rt = Rt := by
    rw [hRtdef, ← hJJ, ← Matrix.mul_assoc, Matrix.mul_assoc J, hJ, Matrix.mul_one]
  have hTT : T * T = T := hTproj.2
  set M := virtualSandwich T V T with hMdef
  have hMr : ∀ i j, M (i, j) * (Rt * Lf) = M (i, j) := by
    intro i j
    rw [hRtLf, hMdef, virtualSandwich_apply, Matrix.mul_assoc, hTT]
  set B : MPTensor (α × α) (Fin m) := fun ij => Lf * V ij * Rt with hBdef
  have hBM : B = fun ij => Lf * M ij * Rt := by
    funext ⟨i, j⟩
    rw [hMdef, virtualSandwich_apply]
    calc Lf * V (i, j) * Rt = (Lf * T) * V (i, j) * (T * Rt) := by rw [hLfT, hTRt]
      _ = Lf * (T * V (i, j) * T) * Rt := by simp only [Matrix.mul_assoc]
  have hMB : M = fun (i, j) => Rt * B (i, j) * Lf := by
    funext ⟨i, j⟩
    rw [hBdef, hMdef, virtualSandwich_apply]
    calc T * V (i, j) * T = (Rt * Lf) * V (i, j) * (Rt * Lf) := by rw [hRtLf]
      _ = Rt * (Lf * V (i, j) * Rt) * Lf := by simp only [Matrix.mul_assoc]
  have hmpo : ∀ N, 0 < N → mpo B N = mpo V N := by
    intro N hN
    rw [hBM, mpo_rectangularSandwich_of_absorb M Lf Rt hMr hN, hMdef,
      mpo_virtualSandwich_reducedProjection_eq V P Q hP hVP hQV N]
  have hBmpu : IsMPU B := fun N hN => by
    rw [hmpo N (by omega)]
    exact hV N hN
  obtain ⟨X, Z, Y, hX, hZ, hY, hXL, hRZ, hPQY⟩ :=
    Matrix.exists_units_supportInvExtension_reducedProjection_rightFactor hL hR
  have hrM : r[M] = r[virtualSandwich L V R] :=
    (rightRank_hat_eq_reducedProjection V L R P Q X Z Y hP hXL hRZ hPQY hVP hQV
      hX hZ hY).symm
  have hℓM : ℓ[M] = ℓ[virtualSandwich L V R] :=
    (leftRank_hat_eq_reducedProjection V L R P Q X Z Y hP hXL hRZ hPQY hVP hQV
      hX hZ hY).symm
  have hrB : r[B] = r[M] := by
    apply le_antisymm
    · rw [hBM]
      exact rightRank_rectangularSandwich_le Lf M Rt
    · rw [hMB]
      exact rightRank_rectangularSandwich_le Rt B Lf
  have hℓB : ℓ[B] = ℓ[M] := by
    apply le_antisymm
    · rw [hBM]
      exact leftRank_rectangularSandwich_le Lf M Rt
    · rw [hMB]
      exact leftRank_rectangularSandwich_le Rt B Lf
  -- the normalized transfer map of `B` is `X ↦ tr(X) Λ`
  have hBflat : (normalizedFlattening B) = fun ij => Lf * (normalizedFlattening V) ij * Rt := by
    funext ij
    simp only [normalizedFlattening, hBdef, Matrix.mul_smul, Matrix.smul_mul]
  have hRtLRt : Rtᴴ * L * Rt = 1 := by
    rw [hRtdef, Matrix.conjTranspose_mul,
      show (S⁻¹)ᴴ * Jᴴ * L * (J * S⁻¹) = (S⁻¹)ᴴ * (Jᴴ * L * J) * S⁻¹ by
        simp only [Matrix.mul_assoc],
      ← hSS, show (S⁻¹)ᴴ * (Sᴴ * S) * S⁻¹ = (S * S⁻¹)ᴴ * (S * S⁻¹) by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc],
      Matrix.mul_nonsing_inv _ hSdet, Matrix.conjTranspose_one, Matrix.one_mul]
  have hTB : ∀ X, Kraus.mapLM (normalizedFlattening B) X = Matrix.trace X • Λ := by
    intro X
    have hconj : Kraus.mapLM (normalizedFlattening B) X =
        Lf * Kraus.mapLM (normalizedFlattening V) (Rt * X * Rtᴴ) * Lfᴴ := by
      rw [hBflat]
      simp only [Kraus.transferMap_apply, Matrix.conjTranspose_mul, Matrix.mul_sum,
        Matrix.sum_mul, Matrix.mul_assoc]
    rw [hconj, hT, Matrix.mul_smul, Matrix.smul_mul]
    refine congrArg₂ (· • ·) ?_ ?_
    · rw [show L * (Rt * X * Rtᴴ) = (L * Rt * X) * Rtᴴ by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hRtLRt,
        Matrix.one_mul]
    · rw [hΛdef, hLfdef, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
  have hE : transferMatrix (Kraus.mapLM (normalizedFlattening B)) ^ 1 =
      Matrix.vecMulVec Λ.vec (1 : Matrix (Fin m) (Fin m) ℂ).vec := by
    rw [pow_one]
    ext ⟨j, i⟩ ⟨l, k⟩
    rw [transferMatrix_apply, hTB]
    by_cases hkl : k = l
    · subst hkl
      simp [Matrix.vecMulVec_apply, Matrix.vec, Matrix.trace_single_eq_same]
    · simp [Matrix.vecMulVec_apply, Matrix.vec, Matrix.trace_single_eq_of_ne _ _ _ hkl,
        Matrix.one_apply_ne hkl]
  exact ⟨m, B, ⟨hBmpu.canonicalFormIIOfSuppliedTransferPower Λ hΛpd hΛdiag 1 hE⟩,
    hmpo, hrB.trans hrM, hℓB.trans hℓM⟩

/-! ### Blocking to a rank-one transfer map -/

omit [DecidableEq α] in
/-- The normalized transfer matrix of a physical blocking of length `k` is the
`k`-th power of the normalized transfer matrix.

Source: arXiv:1703.09188, lines 397--405. -/
theorem transferMatrix_normalizedFlattening_blockOp [Nonempty α]
    (W : MPTensor (α × α) (Fin D)) (k : ℕ) :
    transferMatrix (Kraus.mapLM (normalizedFlattening (W.blockOp k))) =
      transferMatrix (Kraus.mapLM (normalizedFlattening W)) ^ k := by
  classical
  have h := (normalizedDiagonal_doubleLayerTensor (W.blockOp k)).symm.trans
    (normalizedDiagonal_doubleLayerTensor_blockOp W k)
  simpa [Matrix.submatrix_submatrix] using
    congrArg (fun A => A.submatrix finProdFinEquiv finProdFinEquiv) h

/-- After blocking at least `D²` sites, the normalized transfer matrix of an
MPU is a rank-one matrix `|ρ)(Φ|` with `(Φ|ρ) = 1`.

Source: arXiv:1703.09188, lines 397--409, and Proposition IV.5,
lines 747--752. -/
theorem IsMPU.exists_transferMatrix_blockOp_eq_vecMulVec [Nonempty α]
    {W : MPTensor (α × α) (Fin D)} (hW : IsMPU W) {k : ℕ} (hk : D * D ≤ k) :
    ∃ ρ Φ : Fin D × Fin D → ℂ, Φ ⬝ᵥ ρ = 1 ∧
      transferMatrix (Kraus.mapLM (normalizedFlattening (W.blockOp k))) =
        Matrix.vecMulVec ρ Φ := by
  have : NeZero D := hW.neZero_bond
  rw [transferMatrix_normalizedFlattening_blockOp]
  let data := hW.normalizedTransferStabilization
  have hle : data.exponent ≤ k := by
    have hD : 1 ≤ D * D := Nat.mul_pos (NeZero.pos D) (NeZero.pos D)
    have hexp := data.exponent_le
    omega
  exact ⟨data.right, data.left, (dotProduct_comm data.left data.right).trans data.pairing_eq_one,
    (data.stable k hle).trans data.power_eq⟩

/-! ### Source ranks of the canonical representative -/

/-- The bond dimension of a canonical-form-II tensor generating the same MPU as
`W` is at most that of `W`.

Source: arXiv:1703.09188, lines 319--356, and Theorem `FundamentalMPU`,
lines 624--652. -/
theorem IsMPUCanonicalFormII.bondDim_le_of_mpo_eq [Nonempty α]
    {W : MPTensor (α × α) (Fin D)} (hW : IsMPU W) {D' : ℕ} {U : MPTensor (α × α) (Fin D')}
    (hU : IsMPUCanonicalFormII U) (hmpo : ∀ N, 0 < N → mpo U N = mpo W N) :
    D' ≤ D := by
  have : NeZero D := hW.neZero_bond
  obtain ⟨Dred, -, Ured, hred, hle, hmpoRed⟩ := hW.exists_reduced_cfii_representative
  obtain ⟨rfl, -⟩ := hU.exists_unitary_virtual_gauge_of_mpo_eq hred
    (fun N hN => by rw [hmpo N (by omega), hmpoRed N (by omega)])
  exact hle

/-- If a canonical-form-II tensor `U` generates the same MPU as `W`, then its
blocking of any length `k ≥ D²` is simple, with `r ℓ = |α|^{2k}`.

Source: arXiv:1703.09188, Proposition IV.2, lines 690--704, and the
`D⁴` blocking of Proposition IV.5, lines 747--752. -/
theorem IsMPUCanonicalFormII.rightRank_mul_leftRank_blockOp_of_mpo_eq [Nonempty α]
    {W : MPTensor (α × α) (Fin D)} (hW : IsMPU W) {D' : ℕ} {U : MPTensor (α × α) (Fin D')}
    (hU : IsMPUCanonicalFormII U) (hmpo : ∀ N, 0 < N → mpo U N = mpo W N)
    {k : ℕ} (hk : D * D ≤ k) :
    r[U.blockOp k] * ℓ[U.blockOp k] = Fintype.card α ^ (2 * k) := by
  have : NeZero D := hW.neZero_bond
  have : NeZero D' := hU.neZero_bond
  have hle := hU.bondDim_le_of_mpo_eq hW hmpo
  exact hU.rightRank_mul_leftRank_blockOp
    (lt_of_lt_of_le (Nat.mul_pos (NeZero.pos D) (NeZero.pos D)) hk)
    (hU.isMPU.blockOp_isMPUSimple_of_sq_le ((Nat.mul_le_mul hle hle).trans hk))

/-- **The source ranks of the canonical form are those of `L W R`.** Let `W`
generate MPU and block `k ≥ D²` sites, so that the normalized transfer map of
the block is `X ↦ tr(L X) R`. For every canonical-form-II tensor `U`
generating the same MPU, the two source ranks of the block `U_k` are those of
the factor-free contraction of `W_k` with its own transfer matrix, which is
`L W_k R`. No choice of `L` and `R` enters the statement.

Source: arXiv:1703.09188, Proposition IV.5, lines 747--812. -/
theorem IsMPU.sourceRanks_blockOp_eq_factorFreeSandwich [Nonempty α]
    {W : MPTensor (α × α) (Fin D)} (hW : IsMPU W) {k : ℕ} (hk : D * D ≤ k)
    {D' : ℕ} {U : MPTensor (α × α) (Fin D')} (hU : IsMPUCanonicalFormII U)
    (hmpo : ∀ N, 0 < N → mpo U N = mpo W N) :
    r[U.blockOp k] = r[factorFreeSandwich (W.blockOp k)] ∧
      ℓ[U.blockOp k] = ℓ[factorFreeSandwich (W.blockOp k)] := by
  have : NeZero D := hW.neZero_bond
  have hk0 : 0 < k := lt_of_lt_of_le (Nat.mul_pos (NeZero.pos D) (NeZero.pos D)) hk
  obtain ⟨ρ, Φ, hpair, hE⟩ := hW.exists_transferMatrix_blockOp_eq_vecMulVec hk
  let e := Fintype.equivFin ((Fin k → α) × (Fin k → α))
  obtain ⟨L, R, hL, hR, hT⟩ :=
    Kraus.exists_posSemidef_trace_pair_of_transferMatrix_eq_vecMulVec
      (Kraus.reindexPhysical e.symm (normalizedFlattening (W.blockOp k)))
      ρ Φ (by rwa [Kraus.transferMap_reindexPhysical_equiv]) hpair
  rw [Kraus.transferMap_reindexPhysical_equiv] at hT
  obtain ⟨m, B, ⟨hB⟩, hmpoB, hr, hℓ⟩ :=
    exists_isMPUCanonicalFormII_of_transferMap_eq_trace_smul (hW.blockOp k hk0) hL hR hT
  have hEq : ∀ N, 1 < N → mpo (U.blockOp k) N = mpo B N := by
    intro N hN
    rw [hmpoB N (by omega), mpo_blockOp, mpo_blockOp,
      hmpo (N * k) (Nat.mul_pos (by omega) hk0)]
  obtain ⟨hr', hℓ'⟩ := (hU.blockOp k hk0).sourceRanks_eq_of_mpo_eq hB hEq
  rw [factorFreeSandwich_eq_of_trace_pair _ L R hT]
  exact ⟨hr'.symm.trans hr, hℓ'.symm.trans hℓ⟩

/-! ### Lower semicontinuity of source ranks -/

omit [Fintype α] [DecidableEq α] in
private theorem continuous_sourceCutM₁ :
    Continuous (sourceCutM₁ : MPTensor (α × α) (Fin D) →
      Matrix (α × Fin D) (Fin D × α) ℂ) := by
  unfold sourceCutM₁
  fun_prop

omit [Fintype α] [DecidableEq α] in
private theorem continuous_sourceCutM₂ :
    Continuous (sourceCutM₂ : MPTensor (α × α) (Fin D) →
      Matrix (Fin D × α) (α × Fin D) ℂ) := by
  unfold sourceCutM₂
  fun_prop

omit [Fintype α] [DecidableEq α] in
/-- The right source rank is lower semicontinuous along a continuous family of
tensors. Source: arXiv:1703.09188, Proposition `prop:continuity-index`,
lines 813--814. -/
theorem lowerSemicontinuous_rightRank [Finite α]
    {X : Type*} [TopologicalSpace X] {V : X → MPTensor (α × α) (Fin D)} (hV : Continuous V) :
    LowerSemicontinuous (fun x => r[V x]) := by
  have : Fintype α := Fintype.ofFinite α
  change LowerSemicontinuous (fun x => (sourceCutM₁ (V x)).rank)
  exact (continuous_sourceCutM₁.comp hV).lowerSemicontinuous_matrix_rank

omit [Fintype α] [DecidableEq α] in
/-- The left source rank is lower semicontinuous along a continuous family of
tensors. Source: arXiv:1703.09188, Proposition `prop:continuity-index`,
lines 813--814. -/
theorem lowerSemicontinuous_leftRank [Finite α]
    {X : Type*} [TopologicalSpace X] {V : X → MPTensor (α × α) (Fin D)} (hV : Continuous V) :
    LowerSemicontinuous (fun x => ℓ[V x]) := by
  have : Fintype α := Fintype.ofFinite α
  change LowerSemicontinuous (fun x => (sourceCutM₂ (V x)).rank)
  exact (continuous_sourceCutM₂.comp hV).lowerSemicontinuous_matrix_rank

omit [Fintype α] [DecidableEq α] in
/-- A continuous path of tensors has constant source ranks when their product
is a fixed positive number. Source: arXiv:1703.09188,
Proposition `prop:continuity-index`, lines 813--818. -/
theorem sourceRanks_const_of_fixed_product [Finite α]
    {V : unitInterval → MPTensor (α × α) (Fin D)} (hV : Continuous V)
    (c : ℕ) (hc : 0 < c) (hprod : ∀ x, r[V x] * ℓ[V x] = c)
    (x y : unitInterval) :
    r[V x] = r[V y] ∧ ℓ[V x] = ℓ[V y] :=
  eq_of_lowerSemicontinuous_nat_mul_eq
    (lowerSemicontinuous_rightRank hV) (lowerSemicontinuous_leftRank hV) hc hprod x y

/-! ### Constancy along continuous paths -/

/-- **Constancy of the source ranks** (CPSV17, Proposition IV.5). Let
`x ↦ W(x)` be a continuous path of tensors generating MPU, not necessarily in
canonical form, and let `k ≥ D²`. For any two points `x`, `y` and any
canonical-form-II tensors `Uₓ`, `U_y` generating the same MPU as `W(x)` and
`W(y)`, the blocks of length `k` of `Uₓ` and `U_y` have equal right ranks and
equal left ranks.

Source: arXiv:1703.09188, Proposition `prop:continuity-index`, lines 733--818. -/
theorem IsMPU.sourceRanks_canonicalFormII_blockOp_const [Nonempty α]
    {W : unitInterval → MPTensor (α × α) (Fin D)} (hW : Continuous W) (hMPU : ∀ x, IsMPU (W x))
    {k : ℕ} (hk : D * D ≤ k) {x y : unitInterval} {Dx Dy : ℕ}
    {Ux : MPTensor (α × α) (Fin Dx)} {Uy : MPTensor (α × α) (Fin Dy)}
    (hUx : IsMPUCanonicalFormII Ux) (hUy : IsMPUCanonicalFormII Uy)
    (hx : ∀ N, 0 < N → mpo Ux N = mpo (W x) N)
    (hy : ∀ N, 0 < N → mpo Uy N = mpo (W y) N) :
    r[Ux.blockOp k] = r[Uy.blockOp k] ∧
      ℓ[Ux.blockOp k] = ℓ[Uy.blockOp k] := by
  have : NeZero D := (hMPU x).neZero_bond
  have hprod : ∀ z, r[factorFreeSandwich ((W z).blockOp k)] *
      ℓ[factorFreeSandwich ((W z).blockOp k)] = Fintype.card α ^ (2 * k) := by
    intro z
    obtain ⟨Dr, -, Ur, hUr, -, hmpoR⟩ := (hMPU z).exists_reduced_cfii_representative
    obtain ⟨hr, hℓ⟩ := (hMPU z).sourceRanks_blockOp_eq_factorFreeSandwich hk hUr hmpoR
    rw [← hr, ← hℓ]
    exact hUr.rightRank_mul_leftRank_blockOp_of_mpo_eq (hMPU z) hmpoR hk
  obtain ⟨hr, hℓ⟩ := sourceRanks_const_of_fixed_product
    (hW.blockOp k).factorFreeSandwich (Fintype.card α ^ (2 * k))
    (Nat.pow_pos (Fintype.card_pos (α := α))) hprod x y
  obtain ⟨hrx, hℓx⟩ := (hMPU x).sourceRanks_blockOp_eq_factorFreeSandwich hk hUx hx
  obtain ⟨hry, hℓy⟩ := (hMPU y).sourceRanks_blockOp_eq_factorFreeSandwich hk hUy hy
  exact ⟨hrx.trans (hr.trans hry.symm), hℓx.trans (hℓ.trans hℓy.symm)⟩

/-- **Constancy of the source ranks at the `D⁴` blocking** (CPSV17,
Proposition IV.5). Along a continuous path of tensors generating MPU, the
source ranks of the `D⁴`-site blocks of the canonical-form-II tensors
generating the same MPUs are constant.

Source: arXiv:1703.09188, Proposition `prop:continuity-index`, lines 733--818. -/
theorem IsMPU.sourceRanks_canonicalFormII_blockOp_pow_four_const [Nonempty α]
    {W : unitInterval → MPTensor (α × α) (Fin D)} (hW : Continuous W) (hMPU : ∀ x, IsMPU (W x))
    {x y : unitInterval} {Dx Dy : ℕ}
    {Ux : MPTensor (α × α) (Fin Dx)} {Uy : MPTensor (α × α) (Fin Dy)}
    (hUx : IsMPUCanonicalFormII Ux) (hUy : IsMPUCanonicalFormII Uy)
    (hx : ∀ N, 0 < N → mpo Ux N = mpo (W x) N)
    (hy : ∀ N, 0 < N → mpo Uy N = mpo (W y) N) :
    r[Ux.blockOp (D ^ 4)] = r[Uy.blockOp (D ^ 4)] ∧
      ℓ[Ux.blockOp (D ^ 4)] = ℓ[Uy.blockOp (D ^ 4)] := by
  have : NeZero D := (hMPU x).neZero_bond
  refine IsMPU.sourceRanks_canonicalFormII_blockOp_const hW hMPU ?_ hUx hUy hx hy
  rw [show D ^ 4 = (D * D) * (D * D) by ring]
  exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (NeZero.pos D) (NeZero.pos D))

/-- **Constancy of the source ranks for tensors in canonical form** (CPSV17,
Proposition IV.5). The same conclusion holds for tensors in the canonical form
of lines 259--267, not only canonical form II, since a tensor in canonical
form is similar to one in canonical form II.

Source: arXiv:1703.09188, Proposition `prop:continuity-index`, lines 733--818,
and the gauge to canonical form II, lines 294 and 356. -/
theorem IsMPU.sourceRanks_canonicalForm_blockOp_const [Nonempty α]
    {W : unitInterval → MPTensor (α × α) (Fin D)} (hW : Continuous W) (hMPU : ∀ x, IsMPU (W x))
    {k : ℕ} (hk : D * D ≤ k) {x y : unitInterval} {Dx Dy : ℕ}
    {Ux : MPTensor (α × α) (Fin Dx)} {Uy : MPTensor (α × α) (Fin Dy)}
    (hUx : IsMPU Ux) (hcfx : MPTensor.IsMPUCanonicalForm Ux)
    (hUy : IsMPU Uy) (hcfy : MPTensor.IsMPUCanonicalForm Uy)
    (hx : ∀ N, 0 < N → mpo Ux N = mpo (W x) N)
    (hy : ∀ N, 0 < N → mpo Uy N = mpo (W y) N) :
    r[Ux.blockOp k] = r[Uy.blockOp k] ∧
      ℓ[Ux.blockOp k] = ℓ[Uy.blockOp k] := by
  have : NeZero Dx := hUx.neZero_bond
  have : NeZero Dy := hUy.neZero_bond
  obtain ⟨X, ⟨hVx⟩⟩ := hUx.exists_gauge_isMPUCanonicalFormII_of_isMPUCanonicalForm hcfx
  obtain ⟨Y, ⟨hVy⟩⟩ := hUy.exists_gauge_isMPUCanonicalFormII_of_isMPUCanonicalForm hcfy
  rw [← rightRank_blockOp_virtualSandwich_gl X Ux k,
    ← leftRank_blockOp_virtualSandwich_gl X Ux k,
    ← rightRank_blockOp_virtualSandwich_gl Y Uy k,
    ← leftRank_blockOp_virtualSandwich_gl Y Uy k]
  exact IsMPU.sourceRanks_canonicalFormII_blockOp_const hW hMPU hk hVx hVy
    (fun N hN => (mpo_virtualSandwich _ Ux _ (Units.inv_mul X) N).trans (hx N hN))
    (fun N hN => (mpo_virtualSandwich _ Uy _ (Units.inv_mul Y) N).trans (hy N hN))

/-- **The MPU index is constant along continuous paths** (CPSV17,
Proposition IV.5). Along a continuous path of tensors of fixed physical and
bond dimensions generating MPU, not necessarily in canonical form, the index
is constant.

Source: arXiv:1703.09188, Proposition `prop:continuity-index`, lines 733--818,
and Definition `def:index`, lines 681--688. -/
theorem IsMPU.index_const_of_continuous [Nonempty α] [NeZero D]
    {W : unitInterval → MPTensor (α × α) (Fin D)} (hW : Continuous W) (hMPU : ∀ x, IsMPU (W x))
    (x y : unitInterval) : (hMPU x).index = (hMPU y).index := by
  obtain ⟨Dx, -, Ux, hUx, hlex, hx⟩ := (hMPU x).exists_reduced_cfii_representative
  obtain ⟨Dy, -, Uy, hUy, hley, hy⟩ := (hMPU y).exists_reduced_cfii_representative
  have : NeZero Dx := hUx.neZero_bond
  have : NeZero Dy := hUy.neZero_bond
  have hk0 : 0 < D * D := Nat.mul_pos (NeZero.pos D) (NeZero.pos D)
  rw [(hMPU x).index_eq_canonical_representative hUx hx,
    (hMPU y).index_eq_canonical_representative hUy hy,
    hUx.index_eq_logb_of_isMPUSimple_blockOp hk0
      (hUx.isMPU.blockOp_isMPUSimple_of_sq_le (Nat.mul_le_mul hlex hlex)),
    hUy.index_eq_logb_of_isMPUSimple_blockOp hk0
      (hUy.isMPU.blockOp_isMPUSimple_of_sq_le (Nat.mul_le_mul hley hley))]
  obtain ⟨hr, hℓ⟩ :=
    IsMPU.sourceRanks_canonicalFormII_blockOp_const hW hMPU le_rfl hUx hUy hx hy
  rw [hr, hℓ]

end MPOTensor
