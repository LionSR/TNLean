/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.StandardForm.TwoSidedSourceFactors
import TNLean.MPS.MPU.Index.RawBlockedSourceRanks
import QICLean.Channel.KrausMap.KrausSupportAbsorption
import QICLean.Kraus.BlockingTransfer
import TNLean.MPS.MPU.CanonicalForm.ReducedCanonicalRepresentative
import TNLean.MPS.MPU.CanonicalForm.ReducedRepresentative
import TNLean.MPS.MPU.CanonicalForm.TransferStabilizationConverse
import TNLean.MPS.MPU.Index.GeneralIndexContinuity
import TNLean.MPS.MPU.Index.ReducedToHatTransport
import TNLean.MPS.MPU.Simple.RectangularSourceRanks
import TNLean.MPS.MPU.Simple.SourceVCompleteNetwork
import TNLean.Tactic.MatrixReciprocalSmul
import QICLean.Kraus.Transfer

/-!
# Reduced canonical-form-II extraction and compressed Gram positivity for raw blocked MPUs

Let `U` be an arbitrary, possibly nonminimal, matrix product unitary tensor of physical
dimension $d > 0$ and bond dimension $D \ge 1$.  For every blocking length $k \ge D^2$,
the normalized transfer map of the raw block $U_k = U^{[k]}$ takes the rank-one trace
form $X \mapsto \operatorname{tr}(L X)\,R$ with $L, R \succeq 0$.

When the raw source ranks stabilize to those of the sandwiched tensor $L U_k R$ (which
holds unconditionally for every $k \ge 3 D^2$ and at CPSV17's length $k = D^4$), this
module establishes two foundational ingredients for raw two-sided source-factor transport:

1. **Compressed Gram positivity without ambient invertibility:** for every choice of
   compact SVDs of `sourceCutM₁ (U.blockOp k)` and `sourceCutM₂ (U.blockOp k)`, both
   compressed Gram matrices $G_1 = V_1 (I \otimes R^{\mathsf T}) V_1^\dagger$ and
   $G_2 = V_2 (L \otimes I) V_2^\dagger$ are strictly positive definite.
2. **Explicit reduced-projection canonical-form-II extraction:** compressing $U_k$ along
   the reduced projection $T = \widetilde P(P, Q) = R_t L_f$ produces a simple
   canonical-form-II tensor $B^{(i,j)} = L_f U_k^{(i,j)} R_t$ of bond dimension $m \le D$
   carrying the exact metric identities
   $$
     P R P = R_t \rho_B R_t^\dagger, \qquad
     Q L Q = (L_f Q)^\dagger (L_f Q), \qquad
     R_t (L_f Q) = P Q.
   $$

## Main definitions

* `MPOTensor.ReducedCFIIReduction`: bundled simple canonical-form-II reduction of a raw
  blocked tensor along the reduced projection $T = \widetilde P(P, Q)$ together with its
  support-projection absorption and metric identities.

## Main results

* `MPOTensor.IsMPU.exists_posSemidef_trace_pair_blockOp_of_sq_le`
* `MPOTensor.IsMPU.sandwiched_sourceRanks_blockOp_eq_raw_of_three_sq_le`,
  `MPOTensor.IsMPU.sandwiched_sourceRanks_blockOp_eq_raw_pow_four`
* `MPOTensor.IsMPU.twoSidedSourceGrams_blockOp_posDef_of_three_sq_le`,
  `MPOTensor.IsMPU.twoSidedSourceGrams_blockOp_posDef_pow_four`
* `MPOTensor.IsMPU.exists_reducedCFIIReduction_of_trace_pair`

## References

* Cirac--Pérez-García--Schuch--Verstraete, arXiv:1703.09188, Section III--IV.
* `docs/paper-gaps/mpu_canonical_form_full_support.tex`.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace MPOTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-! ### Stabilized PSD trace pair and compressed Gram positivity -/

/-- Every block of length $k \ge D^2$ of an arbitrary MPU tensor has a rank-one
normalized transfer map $X \mapsto \operatorname{tr}(L X)\,R$ with positive semidefinite
$L, R \succeq 0$. -/
theorem IsMPU.exists_posSemidef_trace_pair_blockOp_of_sq_le [Nonempty α]
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPU U) {k : ℕ} (hk : D * D ≤ k) :
    ∃ L R : Matrix (Fin D) (Fin D) ℂ, L.PosSemidef ∧ R.PosSemidef ∧
      ∀ X, Kraus.mapLM (normalizedFlattening (U.blockOp k)) X =
        Matrix.trace (L * X) • R := by
  have : NeZero D := hU.neZero_bond
  obtain ⟨ρ, Φ, hpair, hE⟩ := hU.exists_transferMatrix_blockOp_eq_vecMulVec hk
  let e := Fintype.equivFin ((Fin k → α) × (Fin k → α))
  obtain ⟨L, R, hL, hR, hT⟩ :=
    Kraus.exists_posSemidef_trace_pair_of_transferMatrix_eq_vecMulVec
      (Kraus.reindexPhysical e.symm (normalizedFlattening (U.blockOp k)))
      ρ Φ (by rwa [Kraus.transferMap_reindexPhysical_equiv]) hpair
  rw [Kraus.transferMap_reindexPhysical_equiv] at hT
  exact ⟨L, R, hL, hR, hT⟩

/-- At every blocking length $k \ge 3 D^2$, the sandwiched source ranks of
`virtualSandwich L (U.blockOp k) R` equal the raw source ranks of `U.blockOp k`. -/
theorem IsMPU.sandwiched_sourceRanks_blockOp_eq_raw_of_three_sq_le [Nonempty α]
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPU U) {k : ℕ} (hk : 3 * D * D ≤ k)
    {L R : Matrix (Fin D) (Fin D) ℂ}
    (hT : ∀ X, Kraus.mapLM (normalizedFlattening (U.blockOp k)) X =
      Matrix.trace (L * X) • R) :
    r[MPOTensor.virtualSandwich L (U.blockOp k) R] = r[U.blockOp k] ∧
      ℓ[MPOTensor.virtualSandwich L (U.blockOp k) R] = ℓ[U.blockOp k] := by
  have : NeZero D := hU.neZero_bond
  have hk' : D * D ≤ k := by linarith
  obtain ⟨E, _, V, hV, _, hmpo⟩ := hU.exists_reduced_cfii_representative
  obtain ⟨hrRaw, hℓRaw⟩ := hU.sourceRanks_blockOp_eq_canonicalFormII_of_three_sq_le hV hmpo hk
  obtain ⟨hrFF, hℓFF⟩ := hU.sourceRanks_blockOp_eq_factorFreeSandwich hk' hV hmpo
  rw [factorFreeSandwich_eq_of_trace_pair _ L R hT] at hrFF hℓFF
  exact ⟨hrFF.symm.trans hrRaw.symm, hℓFF.symm.trans hℓRaw.symm⟩

/-- At CPSV17's blocking length $k = D^4$ (for every $D \ge 1$), the sandwiched source ranks
of `virtualSandwich L (U.blockOp (D ^ 4)) R` equal the raw source ranks of
`U.blockOp (D ^ 4)`. -/
theorem IsMPU.sandwiched_sourceRanks_blockOp_eq_raw_pow_four [Nonempty α]
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPU U)
    {L R : Matrix (Fin D) (Fin D) ℂ}
    (hT : ∀ X, Kraus.mapLM (normalizedFlattening (U.blockOp (D ^ 4))) X =
      Matrix.trace (L * X) • R) :
    r[MPOTensor.virtualSandwich L (U.blockOp (D ^ 4)) R] = r[U.blockOp (D ^ 4)] ∧
      ℓ[MPOTensor.virtualSandwich L (U.blockOp (D ^ 4)) R] = ℓ[U.blockOp (D ^ 4)] := by
  have : NeZero D := hU.neZero_bond
  have hDsq : D * D ≤ D ^ 4 := by
    rw [show D ^ 4 = (D * D) * (D * D) by ring]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (NeZero.pos D) (NeZero.pos D))
  obtain ⟨E, _, V, hV, _, hmpo⟩ := hU.exists_reduced_cfii_representative
  obtain ⟨hrRaw, hℓRaw⟩ := hU.sourceRanks_blockOp_pow_four_eq_canonicalFormII hV hmpo
  obtain ⟨hrFF, hℓFF⟩ := hU.sourceRanks_blockOp_eq_factorFreeSandwich hDsq hV hmpo
  rw [factorFreeSandwich_eq_of_trace_pair _ L R hT] at hrFF hℓFF
  exact ⟨hrFF.symm.trans hrRaw.symm, hℓFF.symm.trans hℓRaw.symm⟩

/-- **Compressed Gram positivity for arbitrary MPUs at $k \ge 3 D^2$.**
Both $G_1 = V_1 (I \otimes R^{\mathsf T}) V_1^\dagger$ and
$G_2 = V_2 (L \otimes I) V_2^\dagger$ are strictly positive definite for every compact SVD
choice without requiring ambient `L.PosDef` or `R.PosDef`. -/
theorem IsMPU.twoSidedSourceGrams_blockOp_posDef_of_three_sq_le [Nonempty α]
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPU U) {k : ℕ} (hk : 3 * D * D ≤ k)
    {L R : Matrix (Fin D) (Fin D) ℂ} (hL : L.PosSemidef) (hR : R.PosSemidef)
    (hT : ∀ X, Kraus.mapLM (normalizedFlattening (U.blockOp k)) X =
      Matrix.trace (L * X) • R)
    (S₁ : SourceCutSVD (sourceCutM₁ (U.blockOp k)) r[U.blockOp k])
    (S₂ : SourceCutSVD (sourceCutM₂ (U.blockOp k)) ℓ[U.blockOp k]) :
    (twoSidedSourceGram₁Of S₁ R).PosDef ∧ (twoSidedSourceGram₂Of S₂ L).PosDef := by
  obtain ⟨hr, hℓ⟩ := hU.sandwiched_sourceRanks_blockOp_eq_raw_of_three_sq_le hk hT
  exact ⟨twoSidedSourceGram₁Of_posDef S₁ L R hR hr,
    twoSidedSourceGram₂Of_posDef S₂ L R hL hℓ⟩

/-- **Compressed Gram positivity for arbitrary MPUs at CPSV17's blocking length $k = D^4$.**
Holds for every bond dimension $D \ge 1$ without requiring ambient `PosDef`. -/
theorem IsMPU.twoSidedSourceGrams_blockOp_posDef_pow_four [Nonempty α]
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPU U)
    {L R : Matrix (Fin D) (Fin D) ℂ} (hL : L.PosSemidef) (hR : R.PosSemidef)
    (hT : ∀ X, Kraus.mapLM (normalizedFlattening (U.blockOp (D ^ 4))) X =
      Matrix.trace (L * X) • R)
    (S₁ : SourceCutSVD (sourceCutM₁ (U.blockOp (D ^ 4))) r[U.blockOp (D ^ 4)])
    (S₂ : SourceCutSVD (sourceCutM₂ (U.blockOp (D ^ 4))) ℓ[U.blockOp (D ^ 4)]) :
    (twoSidedSourceGram₁Of S₁ R).PosDef ∧ (twoSidedSourceGram₂Of S₂ L).PosDef := by
  obtain ⟨hr, hℓ⟩ := hU.sandwiched_sourceRanks_blockOp_eq_raw_pow_four hT
  exact ⟨twoSidedSourceGram₁Of_posDef S₁ L R hR hr,
    twoSidedSourceGram₂Of_posDef S₂ L R hL hℓ⟩

/-! ### Reduced-projection canonical-form-II extraction -/

/-- Simple canonical-form-II reduction of a tensor `W` along the reduced projection
$T = \widetilde P(P, Q)$ of a PSD trace pair `(L, R)`, together with its absorption and
metric identities. -/
structure ReducedCFIIReduction
    {β : Type*} [Fintype β] [DecidableEq β] {D : ℕ}
    (W : MPTensor (β × β) (Fin D))
    {L R : Matrix (Fin D) (Fin D) ℂ} (hL : L.PosSemidef) (hR : R.PosSemidef) where
  /-- Reduced bond dimension. -/
  m : ℕ
  /-- Reduced tensor $B^{(i,j)} = L_f W^{(i,j)} R_t$. -/
  B : MPTensor (β × β) (Fin m)
  /-- Canonical-form-II structure on `B`. -/
  hB : IsMPUCanonicalFormII B
  /-- Left rectangular reduction map $L_f \in M_{m \times D}(\mathbb{C})$. -/
  Lf : Matrix (Fin m) (Fin D) ℂ
  /-- Right rectangular reduction map $R_t \in M_{D \times m}(\mathbb{C})$. -/
  Rt : Matrix (Fin D) (Fin m) ℂ
  /-- `B` is simple. -/
  isSimple : IsMPUSimple B
  /-- Letterwise rectangular compression identity. -/
  tensor_eq : ∀ i j, B (i, j) = Lf * W (i, j) * Rt
  /-- Right support-projection absorption $W^{(i,j)} P = W^{(i,j)}$. -/
  absorb_right : ∀ i j, W (i, j) * hL.supportProj = W (i, j)
  /-- Left support-projection absorption $Q W^{(i,j)} = W^{(i,j)}$. -/
  absorb_left : ∀ i j, hR.supportProj * W (i, j) = W (i, j)
  /-- Equality of positive-length periodic MPOs. -/
  mpo_eq : ∀ N, 0 < N → mpo B N = mpo W N
  /-- Right source rank preservation `r[B] = r[W]`. -/
  rightRank_eq : r[B] = r[W]
  /-- Left source rank preservation `ℓ[B] = ℓ[W]`. -/
  leftRank_eq : ℓ[B] = ℓ[W]
  /-- Compressed right-fixed-point metric identity $P R P = R_t \rho_B R_t^\dagger$. -/
  P_R_P_eq : hL.supportProj * R * hL.supportProj = Rt * hB.ρ * Rtᴴ
  /-- Compressed left-fixed-point metric identity $Q L Q = (L_f Q)^\dagger (L_f Q)$. -/
  Q_L_Q_eq : hR.supportProj * L * hR.supportProj = (Lf * hR.supportProj)ᴴ * (Lf * hR.supportProj)
  /-- Cancellation identity $R_t (L_f Q) = P Q$. -/
  Rt_Lf_Q_eq : Rt * (Lf * hR.supportProj) = hL.supportProj * hR.supportProj

/-- Extract a `ReducedCFIIReduction` of `U.blockOp k` directly from any PSD trace pair
`(L, R)` for its normalized transfer map at a rank-stabilized blocking length `k ≥ D²`. -/
theorem IsMPU.exists_reducedCFIIReduction_of_trace_pair [Nonempty α]
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPU U)
    {k : ℕ} (hk : D * D ≤ k)
    {L R : Matrix (Fin D) (Fin D) ℂ} (hL : L.PosSemidef) (hR : R.PosSemidef)
    (hT : ∀ X, Kraus.mapLM (normalizedFlattening (U.blockOp k)) X =
      Matrix.trace (L * X) • R)
    (hrStab : r[MPOTensor.virtualSandwich L (U.blockOp k) R] = r[U.blockOp k])
    (hℓStab : ℓ[MPOTensor.virtualSandwich L (U.blockOp k) R] = ℓ[U.blockOp k]) :
    Nonempty (ReducedCFIIReduction (U.blockOp k) hL hR) := by
  have : NeZero D := hU.neZero_bond
  have hk0 : 0 < k := lt_of_lt_of_le (Nat.mul_pos (NeZero.pos D) (NeZero.pos D)) hk
  let W := U.blockOp k
  let P := hL.supportProj
  let Q := hR.supportProj
  have hP : IsOrthogonalProjection P := hL.isOrthogonalProjection_supportProj
  have hQ : IsOrthogonalProjection Q := hR.isOrthogonalProjection_supportProj
  have hc : ((Real.sqrt (Fintype.card (Fin k → α)) : ℂ)⁻¹) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos (α := Fin k → α))).ne')
  let eAlph := Fintype.equivFin ((Fin k → α) × (Fin k → α))
  have hT' : ∀ X,
      Kraus.map (Kraus.reindexPhysical eAlph.symm (normalizedFlattening W)) X =
        Matrix.trace (L * X) • R := fun X =>
    (congrArg (fun f => f X)
      (Kraus.transferMap_reindexPhysical_equiv eAlph.symm (normalizedFlattening W))).trans (hT X)
  have hWP : ∀ i j, W (i, j) * P = W (i, j) := fun i j => by
    have h := Kraus.mul_supportProj_of_map_eq_trace_smul _ hL hT' (eAlph (i, j))
    simp only [Kraus.reindexPhysical, Equiv.symm_apply_apply, normalizedFlattening,
      Matrix.smul_mul] at h
    exact smul_right_injective _ hc h
  have hQW : ∀ i j, Q * W (i, j) = W (i, j) := fun i j => by
    have h := Kraus.supportProj_mul_of_map_eq_trace_smul _ hR hT' (eAlph (i, j))
    simp only [Kraus.reindexPhysical, Equiv.symm_apply_apply, normalizedFlattening,
      Matrix.mul_smul] at h
    exact smul_right_injective _ hc h
  let T := Matrix.reducedProjection P Q
  have hTproj : IsOrthogonalProjection T := Matrix.reducedProjection_isOrthogonalProjection P Q
  obtain ⟨m, J, -, hJ, hJJ⟩ := hTproj.exists_support_isometry
  obtain ⟨hL', hR'⟩ :=
    compressed_fixed_pair_posDef_reducedProjection L R P Q hL hR rfl rfl J hJ hJJ
  obtain ⟨S, hSu, hSS, hΛpd, hΛdiag⟩ := hL'.exists_congruence_isDiag hR'
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).1 hSu
  let Λ := S * (Jᴴ * R * J) * Sᴴ
  let Lf : Matrix (Fin m) (Fin D) ℂ := S * Jᴴ
  let Rt : Matrix (Fin D) (Fin m) ℂ := J * S⁻¹
  have hRtLf : Rt * Lf = T := by
    rw [show Rt * Lf = J * (S⁻¹ * S) * Jᴴ by simp only [Rt, Lf, Matrix.mul_assoc],
      Matrix.nonsing_inv_mul _ hSdet, Matrix.mul_one, hJJ]
  have hLfT : Lf * T = Lf := by
    rw [show Lf * T = S * (Jᴴ * J) * Jᴴ by rw [← hJJ]; simp only [Lf, Matrix.mul_assoc],
      hJ, Matrix.mul_one]
  have hTRt : T * Rt = Rt := by
    rw [show T * Rt = J * (Jᴴ * J) * S⁻¹ by rw [← hJJ]; simp only [Rt, Matrix.mul_assoc],
      hJ, Matrix.mul_one]
  let B : MPTensor ((Fin k → α) × (Fin k → α)) (Fin m) := fun ij => Lf * W ij * Rt
  have hBM : B = fun ij => Lf * MPOTensor.virtualSandwich T W T ij * Rt := by
    funext ⟨i, j⟩
    rw [virtualSandwich_apply]
    calc
      Lf * W (i, j) * Rt = (Lf * T) * W (i, j) * (T * Rt) := by rw [hLfT, hTRt]
      _ = Lf * (T * W (i, j) * T) * Rt := by simp only [Matrix.mul_assoc]
  have hMB : MPOTensor.virtualSandwich T W T = fun ij => Rt * B ij * Lf := by
    funext ⟨i, j⟩
    rw [virtualSandwich_apply]
    calc
      T * W (i, j) * T = (Rt * Lf) * W (i, j) * (Rt * Lf) := by rw [hRtLf]
      _ = Rt * (Lf * W (i, j) * Rt) * Lf := by simp only [Matrix.mul_assoc]
  have hmpoB : ∀ N, 0 < N → mpo B N = mpo W N := fun N hN => by
    rw [hBM, mpo_rectangularSandwich_of_absorb (MPOTensor.virtualSandwich T W T) Lf Rt
        (fun i j => by rw [hRtLf, virtualSandwich_apply, Matrix.mul_assoc, hTproj.2]) hN,
      mpo_virtualSandwich_reducedProjection_eq W P Q hP hWP hQW N]
  have hBmpu : IsMPU B := fun N hN => by
    rw [hmpoB N (by omega)]; exact (hU.blockOp k hk0) N hN
  have hRtLRt : Rtᴴ * L * Rt = 1 := by
    calc
      Rtᴴ * L * Rt = (S⁻¹)ᴴ * (Jᴴ * L * J) * S⁻¹ := by
        simp only [Rt, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (S * S⁻¹)ᴴ * (S * S⁻¹) := by
        rw [← hSS, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv _ hSdet, Matrix.conjTranspose_one, Matrix.one_mul]
  have hTB : ∀ X, Kraus.mapLM (normalizedFlattening B) X = Matrix.trace X • Λ := fun X => by
    have hBflat : normalizedFlattening B = fun ij => Lf * normalizedFlattening W ij * Rt := by
      funext ij; simp only [normalizedFlattening, B, Matrix.mul_smul, Matrix.smul_mul]
    have hconj : Kraus.mapLM (normalizedFlattening B) X =
        Lf * Kraus.mapLM (normalizedFlattening W) (Rt * X * Rtᴴ) * Lfᴴ := by
      rw [hBflat]
      simp only [Kraus.transferMap_apply, Matrix.conjTranspose_mul, Matrix.mul_sum,
        Matrix.sum_mul, Matrix.mul_assoc]
    rw [hconj, hT, Matrix.mul_smul, Matrix.smul_mul]
    refine congrArg₂ (· • ·) ?_ ?_
    · rw [show L * (Rt * X * Rtᴴ) = (L * Rt * X) * Rtᴴ by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hRtLRt, Matrix.one_mul]
    · simp only [Λ, Lf, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
  have hEB : transferMatrix (Kraus.mapLM (normalizedFlattening B)) ^ 1 =
      Matrix.vecMulVec Λ.vec (1 : Matrix (Fin m) (Fin m) ℂ).vec := by
    rw [pow_one]
    ext ⟨j, i⟩ ⟨l, k'⟩
    rw [transferMatrix_apply, hTB]
    by_cases hkl : k' = l
    · subst hkl; simp [Matrix.vecMulVec_apply, Matrix.vec, Matrix.trace_single_eq_same]
    · simp [Matrix.vecMulVec_apply, Matrix.vec, Matrix.trace_single_eq_of_ne _ _ _ hkl,
        Matrix.one_apply_ne hkl]
  obtain ⟨hB, hBρ⟩ := hBmpu.exists_canonicalFormII_of_supplied_transfer_power Λ hΛpd hΛdiag 1 hEB
  obtain ⟨Xext, Zext, Yext, hXext, hZext, hYext, hXL, hRZ, hPQY⟩ :=
    Matrix.exists_units_supportInvExtension_reducedProjection_rightFactor hL hR
  have hrB : r[B] = r[W] := by
    have hBM_eq : r[B] = r[MPOTensor.virtualSandwich T W T] :=
      le_antisymm (by rw [hBM]; exact rightRank_rectangularSandwich_le Lf _ Rt)
        (by rw [hMB]; exact rightRank_rectangularSandwich_le Rt B Lf)
    exact hBM_eq.trans ((rightRank_hat_eq_reducedProjection W L R P Q Xext Zext Yext
      hP hXL hRZ hPQY hWP hQW hXext hZext hYext).symm.trans hrStab)
  have hℓB : ℓ[B] = ℓ[W] := by
    have hBM_eq : ℓ[B] = ℓ[MPOTensor.virtualSandwich T W T] :=
      le_antisymm (by rw [hBM]; exact leftRank_rectangularSandwich_le Lf _ Rt)
        (by rw [hMB]; exact leftRank_rectangularSandwich_le Rt B Lf)
    exact hBM_eq.trans ((leftRank_hat_eq_reducedProjection W L R P Q Xext Zext Yext
      hP hXL hRZ hPQY hWP hQW hXext hZext hYext).symm.trans hℓStab)
  have hSimpleB : IsMPUSimple B := by
    obtain ⟨E₀, _, V₀, hV₀, _, hmpo₀⟩ := hU.exists_reduced_cfii_representative
    have hmpoBV₀ : ∀ N, 1 < N → mpo B N = mpo (V₀.blockOp k) N := fun N hN => by
      rw [hmpoB N (by omega), mpo_blockOp, mpo_blockOp,
        hmpo₀ (N * k) (Nat.mul_pos (by omega) hk0)]
    obtain ⟨hrBV, hℓBV⟩ := hB.sourceRanks_eq_of_mpo_eq (hV₀.blockOp k hk0) hmpoBV₀
    have hprod := hV₀.rightRank_mul_leftRank_blockOp_of_mpo_eq hU hmpo₀ hk
    refine (hB.isMPUSimple_tfae.out 2 1).mp ?_
    rw [← hrBV, ← hℓBV, hprod, Fintype.card_fun, Fintype.card_fin, two_mul, pow_add]
  have hTQ : T * Q = P * Q := Matrix.reducedProjection_mul_second hP
  have hQT : Q * T = Q * P := (Matrix.second_mul_reducedProjection hP hQ).symm
  have hPRP : P * R * P = Rt * hB.ρ * Rtᴴ := by
    have hSinvH : Sᴴ * (S⁻¹)ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, Matrix.nonsing_inv_mul _ hSdet, Matrix.conjTranspose_one]
    have hTRT : Rt * hB.ρ * Rtᴴ = T * R * T := by
      rw [hBρ]
      calc
        Rt * Λ * Rtᴴ = J * (S⁻¹ * S) * (Jᴴ * R * J) * (Sᴴ * (S⁻¹)ᴴ) * Jᴴ := by
          simp only [Rt, Λ, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = (J * Jᴴ) * R * (J * Jᴴ) := by
          rw [Matrix.nonsing_inv_mul _ hSdet, hSinvH, Matrix.mul_one, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
        _ = T * R * T := by rw [hJJ]
    rw [hTRT]
    calc
      P * R * P = (P * Q) * R * (Q * P) := by
        rw [show (P * Q) * R * (Q * P) = P * (Q * R * Q) * P by simp only [Matrix.mul_assoc],
          hR.supportProj_mul_self, hR.mul_supportProj_self]
      _ = (T * Q) * R * (Q * T) := by rw [hTQ, hQT]
      _ = T * R * T := by
        rw [show (T * Q) * R * (Q * T) = T * (Q * R * Q) * T by simp only [Matrix.mul_assoc],
          hR.supportProj_mul_self, hR.mul_supportProj_self]
  have hQLQ : Q * L * Q = (Lf * Q)ᴴ * (Lf * Q) := by
    have hTLT : Lfᴴ * Lf = T * L * T := by
      calc
        Lfᴴ * Lf = J * (Sᴴ * S) * Jᴴ := by
          simp only [Lf, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
        _ = (J * Jᴴ) * L * (J * Jᴴ) := by rw [hSS]; simp only [Matrix.mul_assoc]
        _ = T * L * T := by rw [hJJ]
    calc
      Q * L * Q = (Q * P) * L * (P * Q) := by
        rw [show (Q * P) * L * (P * Q) = Q * (P * L * P) * Q by simp only [Matrix.mul_assoc],
          hL.supportProj_mul_self, hL.mul_supportProj_self]
      _ = (Q * T) * L * (T * Q) := by rw [hQT, hTQ]
      _ = Qᴴ * (Lfᴴ * Lf) * Q := by
        rw [show (Q * T) * L * (T * Q) = Q * (T * L * T) * Q by simp only [Matrix.mul_assoc],
          ← hTLT, hQ.1.eq]
      _ = (Lf * Q)ᴴ * (Lf * Q) := by
        rw [Matrix.conjTranspose_mul Lf Q]; simp only [Matrix.mul_assoc]
  exact ⟨⟨m, B, hB, Lf, Rt, hSimpleB, fun _ _ => rfl, hWP, hQW, hmpoB, hrB, hℓB,
    hPRP, hQLQ, by rw [← Matrix.mul_assoc, hRtLf, hTQ]⟩⟩

end MPOTensor
