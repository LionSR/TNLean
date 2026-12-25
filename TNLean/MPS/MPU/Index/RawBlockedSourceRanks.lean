/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Index.RepresentativeIndex
import TNLean.MPS.MPU.Index.BlockingRanks
import TNLean.MPS.MPU.Index.CompositionIndex
import TNLean.MPS.MPU.Index.GeneralIndexContinuity
import QICLean.Algebra.Combinatorics.FinSumPermutation
import QICLean.Channel.KrausMap.KrausSupportAbsorption
import QICLean.Kraus.BlockingTransfer
import TNLean.MPS.CanonicalForm.SimpleMPU.SimpleBlocking
import TNLean.MPS.MPU.CanonicalForm.ReducedCanonicalRepresentative
import TNLean.MPS.MPU.CanonicalForm.TransferStabilizationConverse
import TNLean.MPS.MPU.Index.ReducedToHatTransport
import TNLean.MPS.MPU.Simple.RectangularSourceRanks
import QICLean.Kraus.Transfer

/-!
# Raw blocked source-cut rank stabilization for arbitrary MPUs

Let `U` be an arbitrary (possibly nonminimal) matrix product unitary tensor of
physical dimension `d > 0` and bond dimension `D`, and let `V` be any
canonical-form-II representative generating the same positive-length periodic
operators.  Although the unblocked raw source-cut ranks `r[U]` and `ℓ[U]` can
exceed `r[V]` and `ℓ[V]` because of nilpotent virtual transients, blocking past
the transient removes the excess completely:

* For every `k ≥ 3 * D * D`, splitting the `k`-site block as `D² + (k - 2 D²) + D²`
  and absorbing the common left and right support projections `P, Q` of the
  stabilized rank-one transfer map `X ↦ tr(L X) R` inserts the reduced projection
  `T = reducedProjection P Q` on both sides of the middle block via `P * Q = T * Q`.
  The universal three-factor concatenation rank bounds then give
  `r[U.blockOp k] ≤ d^{2 D²} * r[V.blockOp (k - 2 D²)] = r[V.blockOp k]` and
  `ℓ[U.blockOp k] ≤ d^{2 D²} * ℓ[V.blockOp (k - 2 D²)] = ℓ[V.blockOp k]`.
  The reverse inequalities follow from `L * U.blockOp k * R`.
* At CPSV17's own blocking length `k = D ^ 4`, the stabilization holds for every
  `D ≥ 1` (directly via `mpo V 1 = mpo U 1` when `D = 1`, and via `3 * D * D ≤ D ^ 4`
  when `D ≥ 2`).

Consequently, for every arbitrary MPU tensor and every `k ≥ 3 * D * D` (as well as
`k = D ^ 4`), the raw blocked tensor satisfies `r[U.blockOp k] * ℓ[U.blockOp k] = d^{2k}`,
computes the public MPU index directly via `(1 / 2) * Real.logb 2 (r / ℓ)`, has constant
raw blocked source ranks along arbitrary continuous paths of possibly nonminimal MPUs,
and stabilizes raw source ranks across nonminimal compositions `mulTensor U₁ U₂`.

## Main definitions

* `MPOTensor.concat₃`: three-factor open contraction `A_L(i_L, j_L) * B(i_M, j_M) * A_R(i_R, j_R)`.

## Main results

* `MPOTensor.rightRank_concat₃_le`, `MPOTensor.leftRank_concat₃_le`:
  universal three-factor concatenation source-rank bounds.
* `MPOTensor.IsMPU.sourceRanks_blockOp_eq_canonicalFormII_of_three_sq_le`,
  `MPOTensor.IsMPU.sourceRanks_blockOp_pow_four_eq_canonicalFormII`:
  exact equality between raw and canonical-form-II blocked source ranks.
* `MPOTensor.IsMPU.rightRank_mul_leftRank_blockOp_of_three_sq_le`,
  `MPOTensor.IsMPU.rightRank_mul_leftRank_blockOp_pow_four`:
  unconditional raw blocked rank-product identities.
* `MPOTensor.IsMPU.index_eq_logb_blockOp_of_three_sq_le`,
  `MPOTensor.IsMPU.index_eq_logb_blockOp_pow_four`:
  unconditional raw blocked logarithmic index formulas.
* `MPOTensor.IsMPU.sourceRanks_blockOp_const_of_continuous`,
  `MPOTensor.IsMPU.sourceRanks_blockOp_pow_four_const_of_continuous`:
  raw blocked source-rank constancy along arbitrary continuous MPU paths.
* `MPOTensor.IsMPU.sourceRanks_mulTensor_blockOp_eq_canonicalFormII`,
  `MPOTensor.IsMPU.sourceRanks_mulTensor_blockOp_eq`:
  raw blocked source-rank stabilization and multiplication law for compositions.

## References

* Cirac--Pérez-García--Schuch--Verstraete, arXiv:1703.09188, Section III--IV
  (Definitions `defnrl`, `def:index`, Propositions `index-well-defined` and
  `prop:continuity-index`, Theorem `IndexTh`).
* `docs/paper-gaps/mpu_canonical_form_full_support.tex`.
-/

@[expose] public section

open scoped BigOperators

/- These `simp` lemmas search for an `IsEmpty` instance on every index type they meet, which
dominates the elaboration of this file. -/
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero IsEmpty.exists_iff IsEmpty.forall_iff
  Matrix.trace_eq_zero_of_isEmpty Matrix.dotProduct_of_isEmpty

namespace MPOTensor

/-! ### Universal three-factor concatenation source-rank bounds -/

section Concat3

variable {αL αM αR : Type*} {D E : ℕ}

/-- Three-factor open virtual contraction of a left rectangular tensor `AL`, a
middle square tensor `B`, and a right rectangular tensor `AR`:
$$
  T((i_L, i_M, i_R), (j_L, j_M, j_R)) = A_L(i_L, j_L)\, B(i_M, j_M)\, A_R(i_R, j_R).
$$ -/
def concat₃ (AL : αL × αL → Matrix (Fin D) (Fin E) ℂ)
    (B : MPTensor (αM × αM) (Fin E))
    (AR : αR × αR → Matrix (Fin E) (Fin D) ℂ) :
    MPTensor ((αL × αM × αR) × (αL × αM × αR)) (Fin D) :=
  fun ((iL, iM, iR), (jL, jM, jR)) => AL (iL, jL) * B (iM, jM) * AR (iR, jR)

/-- Entrywise expansion of `concat₃`. -/
@[simp] theorem concat₃_apply (AL : αL × αL → Matrix (Fin D) (Fin E) ℂ)
    (B : MPTensor (αM × αM) (Fin E))
    (AR : αR × αR → Matrix (Fin E) (Fin D) ℂ)
    (iL jL : αL) (iM jM : αM) (iR jR : αR) :
    concat₃ AL B AR ((iL, iM, iR), (jL, jM, jR)) =
      AL (iL, jL) * B (iM, jM) * AR (iR, jR) := rfl

/-- The left factor for the first source cut of a three-factor concatenation. -/
private noncomputable def concat₃RightLeft [Fintype αM] [DecidableEq αL] [DecidableEq αM]
    (B : MPTensor (αM × αM) (Fin E))
    (AR : αR × αR → Matrix (Fin E) (Fin D) ℂ) :
    Matrix ((αL × αM × αR) × Fin D) ((αL × αR) × Fin r[B]) ℂ :=
  fun ((iL, iM, iR), b) ((iL', jR'), q) =>
    if iL' = iL then
      ∑ δ : Fin E, Matrix.conjTranspose (sourceSVD₁ B).V (iM, δ) q * AR (iR, jR') δ b
    else 0

/-- The right factor for the first source cut of a three-factor concatenation. -/
private noncomputable def concat₃RightRight [Fintype αM] [DecidableEq αM] [DecidableEq αR]
    (AL : αL × αL → Matrix (Fin D) (Fin E) ℂ)
    (B : MPTensor (αM × αM) (Fin E)) :
    Matrix ((αL × αR) × Fin r[B]) (Fin D × (αL × αM × αR)) ℂ :=
  fun ((iL', jR'), q) (a, (jL, jM, jR)) =>
    if jR' = jR then
      ∑ γ : Fin E,
        AL (iL', jL) a γ * ((sourceSVD₁ B).diagonal * (sourceSVD₁ B).U) q (γ, jM)
    else 0

private theorem sourceCutM₁_concat₃_factorization
    [Fintype αL] [Fintype αM] [Fintype αR]
    [DecidableEq αL] [DecidableEq αM] [DecidableEq αR]
    (AL : αL × αL → Matrix (Fin D) (Fin E) ℂ)
    (B : MPTensor (αM × αM) (Fin E))
    (AR : αR × αR → Matrix (Fin E) (Fin D) ℂ) :
    sourceCutM₁ (concat₃ AL B AR) =
      concat₃RightLeft B AR * concat₃RightRight AL B := by
  let S := sourceSVD₁ B
  ext ⟨⟨iL, iM, iR⟩, b⟩ ⟨a, ⟨jL, jM, jR⟩⟩
  symm
  change (∑ p : (αL × αR) × Fin r[B],
      concat₃RightLeft B AR ((iL, iM, iR), b) p *
        concat₃RightRight AL B p (a, (jL, jM, jR))) =
    (AL (iL, jL) * B (iM, jM) * AR (iR, jR)) a b
  simp only [concat₃RightLeft, concat₃RightRight]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_eq_single iL]
  · rw [Fintype.sum_eq_single jR]
    · simp only [ite_true]
      change (∑ q, (∑ δ, Matrix.conjTranspose S.V (iM, δ) q * AR (iR, jR) δ b) *
        (∑ γ, AL (iL, jL) a γ * (S.diagonal * S.U) q (γ, jM))) = _
      calc
        _ = ∑ q, ∑ δ, ∑ γ,
              AL (iL, jL) a γ *
                (Matrix.conjTranspose S.V (iM, δ) q * (S.diagonal * S.U) q (γ, jM)) *
                AR (iR, jR) δ b := by
              refine Finset.sum_congr rfl fun q _ => ?_
              simp only [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr₂ fun δ _ γ _ => ?_
              ring
        _ = ∑ δ, ∑ γ,
              AL (iL, jL) a γ *
                (∑ q, Matrix.conjTranspose S.V (iM, δ) q * (S.diagonal * S.U) q (γ, jM)) *
                AR (iR, jR) δ b := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun δ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun γ _ => ?_
              simp only [Finset.mul_sum, Finset.sum_mul]
        _ = ∑ δ, (∑ γ, AL (iL, jL) a γ * B (iM, jM) γ δ) * AR (iR, jR) δ b := by
              refine Finset.sum_congr rfl fun δ _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun γ _ => ?_
              rw [sourceCutSVD_factorization_apply S (iM, δ) (γ, jM), sourceCutM₁_apply]
        _ = (AL (iL, jL) * B (iM, jM) * AR (iR, jR)) a b := by
              simp only [Matrix.mul_apply]
    · intro jR' hjR'
      simp [hjR']
  · intro iL' hiL'
    simp [hiL']

/-- **Universal three-factor right source-rank bound.** For arbitrary rectangular
boundary tensors `AL` and `AR` and an arbitrary middle tensor `B`, the right
source-cut rank of `concat₃ AL B AR` is at most `|αL| * |αR| * r[B]`.
No unitarity, simplicity, or canonical-form hypothesis is assumed. -/
theorem rightRank_concat₃_le [Fintype αL] [Finite αM] [Fintype αR]
    (AL : αL × αL → Matrix (Fin D) (Fin E) ℂ)
    (B : MPTensor (αM × αM) (Fin E))
    (AR : αR × αR → Matrix (Fin E) (Fin D) ℂ) :
    r[concat₃ AL B AR] ≤ Fintype.card αL * Fintype.card αR * r[B] := by
  classical
  cases nonempty_fintype αM
  rw [rightRank, sourceCutM₁_concat₃_factorization]
  exact (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_le_card_width (concat₃RightLeft B AR)).trans_eq (by simp))

/-- **Universal three-factor left source-rank bound.** For arbitrary rectangular
boundary tensors `AL` and `AR` and an arbitrary middle tensor `B`, the left
source-cut rank of `concat₃ AL B AR` is at most `|αL| * |αR| * ℓ[B]`.
No unitarity, simplicity, or canonical-form hypothesis is assumed. -/
theorem leftRank_concat₃_le [Fintype αL] [Finite αM] [Fintype αR]
    (AL : αL × αL → Matrix (Fin D) (Fin E) ℂ)
    (B : MPTensor (αM × αM) (Fin E))
    (AR : αR × αR → Matrix (Fin E) (Fin D) ℂ) :
    ℓ[concat₃ AL B AR] ≤ Fintype.card αL * Fintype.card αR * ℓ[B] := by
  cases nonempty_fintype αM
  let AL' : αL × αL → Matrix (Fin D) (Fin E) ℂ := fun (i, j) => (AL (j, i)).map star
  let AR' : αR × αR → Matrix (Fin E) (Fin D) ℂ := fun (i, j) => (AR (j, i)).map star
  have hAdj : physicalAdjointTensor (concat₃ AL B AR) =
      concat₃ AL' (physicalAdjointTensor B) AR' := by
    ext ⟨⟨iL, iM, iR⟩, ⟨jL, jM, jR⟩⟩ a b
    simp only [physicalAdjointTensor_apply, concat₃_apply, AL', AR', Matrix.mul_apply,
      Matrix.map_apply, star_sum, star_mul']
  calc
    ℓ[concat₃ AL B AR]
      = r[physicalAdjointTensor (concat₃ AL B AR)] :=
          (rightRank_physicalAdjointTensor _).symm
    _ = r[concat₃ AL' (physicalAdjointTensor B) AR'] := by rw [hAdj]
    _ ≤ Fintype.card αL * Fintype.card αR * r[physicalAdjointTensor B] :=
          rightRank_concat₃_le AL' (physicalAdjointTensor B) AR'
    _ = Fintype.card αL * Fintype.card αR * ℓ[B] := by
          rw [rightRank_physicalAdjointTensor]

end Concat3

/-! ### Exact raw blocked source-rank stabilization -/

section Stabilization

open scoped Matrix ComplexOrder

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-- Split a word of length `k = m + kM + m` into prefix, middle, and suffix words. -/
private def threeWaySplitEquiv (α : Type*) {m kM k : ℕ} (h : m + kM + m = k) :
    (Fin m → α) × (Fin kM → α) × (Fin m → α) ≃ (Fin k → α) where
  toFun p i := Fin.append (Fin.append p.1 p.2.1) p.2.2 (i.cast h.symm)
  invFun f :=
    (fun i => f ⟨i.val, by omega⟩,
     fun i => f ⟨m + i.val, by omega⟩,
     fun i => f ⟨m + kM + i.val, by omega⟩)
  left_inv p := by
    subst h
    rcases p with ⟨fL, fM, fR⟩
    ext i
    · have him : i.val < m + kM := by omega
      simp [Fin.append, Fin.addCases, i.isLt, him]
    · have hi : ¬ m + i.val < m := by omega
      have him : m + i.val < m + kM := by omega
      simp [Fin.append, Fin.addCases, hi, him]
    · have hi : ¬ m + kM + i.val < m + kM := by omega
      simp [Fin.append, Fin.addCases, hi]
  right_inv f := by
    subst h
    ext i
    by_cases h1 : i.val < m
    · have h2 : i.val < m + kM := by omega
      simp [Fin.append, Fin.addCases, h1, h2]
    · by_cases h2 : i.val < m + kM
      · have hsub : m + (i.val - m) = i.val := by omega
        simp [Fin.append, Fin.addCases, h1, h2, hsub]
      · have hsub : m + kM + (i.val - (m + kM)) = i.val := by omega
        simp [Fin.append, Fin.addCases, h2, hsub]

omit [Fintype α] [DecidableEq α] in
private theorem reindexPhysical_threeWaySplitEquiv_blockOp
    (U : MPTensor (α × α) (Fin D)) {m kM k : ℕ} (h : m + kM + m = k) :
    MPOTensor.reindexPhysical (threeWaySplitEquiv α h) (U.blockOp k) =
      concat₃ (U.blockOp m) (U.blockOp kM) (U.blockOp m) := by
  subst h
  funext ⟨⟨iL, iM, iR⟩, ⟨jL, jM, jR⟩⟩
  simp only [MPOTensor.reindexPhysical, concat₃_apply, threeWaySplitEquiv, Equiv.coe_fn_mk,
    Fin.cast_refl, id_eq, blockOp_apply_eq_evalWord, List.ofFn_fin_append]
  rw [evalWord_append U
      (List.ofFn iL ++ List.ofFn iM) (List.ofFn jL ++ List.ofFn jM)
      (List.ofFn iR) (List.ofFn jR) (by simp),
    evalWord_append U (List.ofFn iL) (List.ofFn jL) (List.ofFn iM) (List.ofFn jM) (by simp)]

/-- All blocks of length at least `D²` of an arbitrary MPU share the same
rank-one normalized transfer map `X ↦ tr(L X) R` with `L, R` positive
semidefinite. -/
private theorem exists_common_trace_pair_of_sq_le [Nonempty α]
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPU U) :
    ∃ L R : Matrix (Fin D) (Fin D) ℂ, L.PosSemidef ∧ R.PosSemidef ∧
      ∀ n, D * D ≤ n → ∀ X,
        Kraus.mapLM (normalizedFlattening (U.blockOp n)) X =
          Matrix.trace (L * X) • R := by
  have : NeZero D := hU.neZero_bond
  let data := hU.normalizedTransferStabilization
  have hE : ∀ n, D * D ≤ n →
      transferMatrix (Kraus.mapLM (normalizedFlattening (U.blockOp n))) =
        Matrix.vecMulVec data.right data.left := by
    intro n hn
    rw [transferMatrix_normalizedFlattening_blockOp]
    have hD : 1 ≤ D * D := Nat.mul_pos (NeZero.pos D) (NeZero.pos D)
    have hexp := data.exponent_le
    exact (data.stable n (by omega)).trans data.power_eq
  let e := Fintype.equivFin ((Fin (D * D) → α) × (Fin (D * D) → α))
  obtain ⟨L, R, hL, hR, hTm⟩ :=
    Kraus.exists_posSemidef_trace_pair_of_transferMatrix_eq_vecMulVec
      (Kraus.reindexPhysical e.symm (normalizedFlattening (U.blockOp (D * D))))
      data.right data.left
      (by rw [Kraus.transferMap_reindexPhysical_equiv]; exact hE (D * D) le_rfl)
      ((dotProduct_comm data.left data.right).trans data.pairing_eq_one)
  rw [Kraus.transferMap_reindexPhysical_equiv] at hTm
  refine ⟨L, R, hL, hR, fun n hn X => ?_⟩
  have hEq :
      transferMatrix (Kraus.mapLM (normalizedFlattening (U.blockOp n))) =
        transferMatrix (Kraus.mapLM (normalizedFlattening (U.blockOp (D * D)))) :=
    (hE n hn).trans (hE (D * D) le_rfl).symm
  have hMapEq :
      Kraus.mapLM (normalizedFlattening (U.blockOp n)) X =
        Kraus.mapLM (normalizedFlattening (U.blockOp (D * D))) X := by
    ext i j
    exact congrFun
      ((transferMatrix_mulVec_eq _ X).symm.trans (by rw [hEq, transferMatrix_mulVec_eq])) (j, i)
  exact hMapEq.trans (hTm X)

omit [DecidableEq α] in
/-- Every letter of a block whose normalized transfer map is `X ↦ tr(L X) R`
absorbs the support projections of `L` on the right and `R` on the left. -/
private theorem blockOp_supportProj_absorb [Nonempty α]
    (U : MPTensor (α × α) (Fin D)) {L R : Matrix (Fin D) (Fin D) ℂ}
    (hL : L.PosSemidef) (hR : R.PosSemidef) {n : ℕ}
    (hTn : ∀ X, Kraus.mapLM (normalizedFlattening (U.blockOp n)) X =
      Matrix.trace (L * X) • R) :
    (∀ i j, U.blockOp n (i, j) * hL.supportProj = U.blockOp n (i, j)) ∧
      (∀ i j, hR.supportProj * U.blockOp n (i, j) = U.blockOp n (i, j)) := by
  have hc : ((Real.sqrt (Fintype.card (Fin n → α)) : ℂ)⁻¹) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos (α := Fin n → α))).ne')
  have hflat : ∀ i j,
      normalizedFlattening (U.blockOp n) (i, j) =
        ((Real.sqrt (Fintype.card (Fin n → α)) : ℂ)⁻¹) • U.blockOp n (i, j) :=
    fun _ _ => by simp [normalizedFlattening]
  let e := Fintype.equivFin ((Fin n → α) × (Fin n → α))
  have hT' : ∀ X,
      Kraus.map (Kraus.reindexPhysical e.symm (normalizedFlattening (U.blockOp n))) X =
        Matrix.trace (L * X) • R := fun X =>
    (congrArg (fun f => f X) (Kraus.transferMap_reindexPhysical_equiv e.symm
      (normalizedFlattening (U.blockOp n)))).trans (hTn X)
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · have h := Kraus.mul_supportProj_of_map_eq_trace_smul _ hL hT' (e (i, j))
    simp only [Kraus.reindexPhysical, Equiv.symm_apply_apply] at h
    rw [hflat, Matrix.smul_mul] at h
    exact smul_right_injective _ hc h
  · have h := Kraus.supportProj_mul_of_map_eq_trace_smul _ hR hT' (e (i, j))
    simp only [Kraus.reindexPhysical, Equiv.symm_apply_apply] at h
    rw [hflat, Matrix.mul_smul] at h
    exact smul_right_injective _ hc h

/-- **Exact raw blocked source-rank stabilization.** Let `U` be an arbitrary
(possibly nonminimal) MPU tensor of physical dimension `d > 0` and bond
dimension `D`, and let `V` be any canonical-form-II tensor generating the same
positive-length periodic operators.  For every blocking length `k ≥ 3 * D * D`,
the raw blocked source-cut ranks of `U.blockOp k` coincide exactly with those
of `V.blockOp k`.

Source: arXiv:1703.09188, Section III--IV (Proposition `prop:continuity-index`
and Definition `defnrl`); resolves the raw-rank boundary recorded in
`docs/paper-gaps/mpu_canonical_form_full_support.tex`. -/
theorem IsMPU.sourceRanks_blockOp_eq_canonicalFormII_of_three_sq_le [Nonempty α]
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPU U)
    {E : ℕ} {V : MPTensor (α × α) (Fin E)} (hV : IsMPUCanonicalFormII V)
    (hmpo : ∀ N, 0 < N → mpo V N = mpo U N)
    {k : ℕ} (hk : 3 * D * D ≤ k) :
    r[U.blockOp k] = r[V.blockOp k] ∧ ℓ[U.blockOp k] = ℓ[V.blockOp k] := by
  have : NeZero D := hU.neZero_bond
  set m := D * D with hmdef
  set kM := k - 2 * m with hkMdef
  have hk3 : 3 * m ≤ k := by rw [hmdef]; linarith
  have hkM_ge : m ≤ kM := by omega
  have hk_ge : m ≤ k := by omega
  have hsplit : m + kM + m = k := by omega
  obtain ⟨L, R, hL, hR, hT⟩ := exists_common_trace_pair_of_sq_le hU
  set P := hL.supportProj with hPdef
  set Q := hR.supportProj with hQdef
  have hP : IsOrthogonalProjection P := hL.isOrthogonalProjection_supportProj
  set T := Matrix.reducedProjection P Q with hTdef
  have hTQ : T * Q = P * Q := Matrix.reducedProjection_mul_second hP
  obtain ⟨hUmP, hQUm⟩ := blockOp_supportProj_absorb U hL hR (hT m le_rfl)
  obtain ⟨hUkMP, hQUkM⟩ := blockOp_supportProj_absorb U hL hR (hT kM hkM_ge)
  -- Express `U.blockOp k` as a three-factor concatenation with `T (U.blockOp kM) T` in the middle.
  have hFactor :
      MPOTensor.reindexPhysical (threeWaySplitEquiv α hsplit) (U.blockOp k) =
        concat₃ (U.blockOp m) (MPOTensor.virtualSandwich T (U.blockOp kM) T) (U.blockOp m) := by
    rw [reindexPhysical_threeWaySplitEquiv_blockOp U hsplit]
    funext ⟨⟨iL, iM, iR⟩, ⟨jL, jM, jR⟩⟩
    simp only [concat₃_apply, virtualSandwich_apply]
    calc
      U.blockOp m (iL, jL) * U.blockOp kM (iM, jM) * U.blockOp m (iR, jR)
        = (U.blockOp m (iL, jL) * P) * (Q * U.blockOp kM (iM, jM) * P) *
            (Q * U.blockOp m (iR, jR)) := by
            rw [hUmP, hQUkM, hUkMP, hQUm]
      _ = U.blockOp m (iL, jL) * (P * Q) * U.blockOp kM (iM, jM) *
            (P * Q) * U.blockOp m (iR, jR) := by
            simp only [Matrix.mul_assoc]
      _ = U.blockOp m (iL, jL) * (T * Q) * U.blockOp kM (iM, jM) *
            (T * Q) * U.blockOp m (iR, jR) := by
            rw [hTQ]
      _ = U.blockOp m (iL, jL) * T * (Q * U.blockOp kM (iM, jM)) *
            T * (Q * U.blockOp m (iR, jR)) := by
            simp only [Matrix.mul_assoc]
      _ = U.blockOp m (iL, jL) * (T * U.blockOp kM (iM, jM) * T) *
            U.blockOp m (iR, jR) := by
            rw [hQUkM, hQUm]
            simp only [Matrix.mul_assoc]
  -- Compare the reduced middle tensor `T (U.blockOp kM) T` with `V.blockOp kM`.
  obtain ⟨X, Z, Y, hX, hZ, hY, hXL, hRZ, hPQY⟩ :=
    Matrix.exists_units_supportInvExtension_reducedProjection_rightFactor hL hR
  obtain ⟨hrMk, hℓMk⟩ := hU.sourceRanks_blockOp_eq_factorFreeSandwich hkM_ge hV hmpo
  have hrMid : r[MPOTensor.virtualSandwich T (U.blockOp kM) T] = r[V.blockOp kM] := by
    rw [hrMk, factorFreeSandwich_eq_of_trace_pair _ L R (hT kM hkM_ge)]
    exact (rightRank_hat_eq_reducedProjection (U.blockOp kM) L R P Q X Z Y
      hP hXL hRZ hPQY hUkMP hQUkM hX hZ hY).symm
  have hℓMid : ℓ[MPOTensor.virtualSandwich T (U.blockOp kM) T] = ℓ[V.blockOp kM] := by
    rw [hℓMk, factorFreeSandwich_eq_of_trace_pair _ L R (hT kM hkM_ge)]
    exact (leftRank_hat_eq_reducedProjection (U.blockOp kM) L R P Q X Z Y
      hP hXL hRZ hPQY hUkMP hQUkM hX hZ hY).symm
  -- Exact blocking growth of `V` from `kM` to `k = kM + 2 * m`.
  obtain ⟨hrVgrow, hℓVgrow⟩ := blockingRanks_eq_pow_mul_of_products V (show kM ≤ k by omega)
    (Fintype.card_pos (α := α))
    (hV.rightRank_mul_leftRank_blockOp_of_mpo_eq hU hmpo hkM_ge)
    (hV.rightRank_mul_leftRank_blockOp_of_mpo_eq hU hmpo hk_ge)
  have hsub : k - kM = 2 * m := by omega
  have hcard : Fintype.card (Fin m → α) * Fintype.card (Fin m → α) =
      Fintype.card α ^ (k - kM) := by
    rw [hsub, Fintype.card_fun, Fintype.card_fin, two_mul, pow_add]
  -- Upper bounds from the three-factor concatenation inequality.
  have hr_le : r[U.blockOp k] ≤ r[V.blockOp k] := by
    calc
      r[U.blockOp k]
        = r[MPOTensor.reindexPhysical (threeWaySplitEquiv α hsplit) (U.blockOp k)] :=
            (rightRank_reindexPhysical _ _).symm
      _ = r[concat₃ (U.blockOp m) (MPOTensor.virtualSandwich T (U.blockOp kM) T) (U.blockOp m)] :=
            by rw [hFactor]
      _ ≤ Fintype.card (Fin m → α) * Fintype.card (Fin m → α) *
            r[MPOTensor.virtualSandwich T (U.blockOp kM) T] :=
            rightRank_concat₃_le _ _ _
      _ = Fintype.card α ^ (k - kM) * r[V.blockOp kM] := by rw [hcard, hrMid]
      _ = r[V.blockOp k] := hrVgrow.symm
  have hℓ_le : ℓ[U.blockOp k] ≤ ℓ[V.blockOp k] := by
    calc
      ℓ[U.blockOp k]
        = ℓ[MPOTensor.reindexPhysical (threeWaySplitEquiv α hsplit) (U.blockOp k)] :=
            (leftRank_reindexPhysical _ _).symm
      _ = ℓ[concat₃ (U.blockOp m) (MPOTensor.virtualSandwich T (U.blockOp kM) T) (U.blockOp m)] :=
            by rw [hFactor]
      _ ≤ Fintype.card (Fin m → α) * Fintype.card (Fin m → α) *
            ℓ[MPOTensor.virtualSandwich T (U.blockOp kM) T] :=
            leftRank_concat₃_le _ _ _
      _ = Fintype.card α ^ (k - kM) * ℓ[V.blockOp kM] := by rw [hcard, hℓMid]
      _ = ℓ[V.blockOp k] := hℓVgrow.symm
  -- Lower bounds from the factor-free sandwich `L (U.blockOp k) R`.
  obtain ⟨hrFk, hℓFk⟩ := hU.sourceRanks_blockOp_eq_factorFreeSandwich hk_ge hV hmpo
  have hr_ge : r[V.blockOp k] ≤ r[U.blockOp k] := by
    rw [hrFk, factorFreeSandwich_eq_of_trace_pair _ L R (hT k hk_ge)]
    exact rightRank_rectangularSandwich_le L (U.blockOp k) R
  have hℓ_ge : ℓ[V.blockOp k] ≤ ℓ[U.blockOp k] := by
    rw [hℓFk, factorFreeSandwich_eq_of_trace_pair _ L R (hT k hk_ge)]
    exact leftRank_rectangularSandwich_le L (U.blockOp k) R
  exact ⟨le_antisymm hr_le hr_ge, le_antisymm hℓ_le hℓ_ge⟩

/-- **Exact raw blocked source-rank stabilization at CPSV17's blocking length `D⁴`.**
For every bond dimension `D ≥ 1` (including `D = 1`) and every canonical-form-II
representative `V` generating the same positive-length periodic operators as `U`,
the raw `D⁴`-site block `U.blockOp (D ^ 4)` has the exact same right and left
source ranks as `V.blockOp (D ^ 4)`.

Source: arXiv:1703.09188, Proposition `prop:continuity-index`, lines 747--818;
`docs/paper-gaps/mpu_canonical_form_full_support.tex`. -/
theorem IsMPU.sourceRanks_blockOp_pow_four_eq_canonicalFormII [Nonempty α]
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPU U)
    {E : ℕ} {V : MPTensor (α × α) (Fin E)} (hV : IsMPUCanonicalFormII V)
    (hmpo : ∀ N, 0 < N → mpo V N = mpo U N) :
    r[U.blockOp (D ^ 4)] = r[V.blockOp (D ^ 4)] ∧
      ℓ[U.blockOp (D ^ 4)] = ℓ[V.blockOp (D ^ 4)] := by
  have : NeZero D := hU.neZero_bond
  have hDpos : 0 < D := NeZero.pos D
  by_cases hD1 : D = 1
  · have : NeZero E := hV.neZero_bond
    have hEpos : 0 < E := NeZero.pos E
    have hEle : E ≤ D := hV.bondDim_le_of_mpo_eq hU hmpo
    have hE1 : E = 1 := by omega
    subst hD1
    subst hE1
    have hUV : V = U := by
      funext ⟨i, j⟩
      ext a b
      have ha : a = 0 := Subsingleton.elim _ _
      have hb : b = 0 := Subsingleton.elim _ _
      subst ha
      subst hb
      have h1 := congrFun (congrFun (hmpo 1 Nat.one_pos) (fun _ : Fin 1 => i)) (fun _ : Fin 1 => j)
      simpa [mpo_apply, mpoMatrixEntry, Matrix.trace, Matrix.diag] using h1
    rw [hUV]
    exact ⟨rfl, rfl⟩
  · have hD2 : 2 ≤ D := by omega
    have hk : 3 * D * D ≤ D ^ 4 := by
      have hsq : 3 ≤ D * D := by nlinarith
      calc
        3 * D * D = 3 * (D * D) := by ring
        _ ≤ (D * D) * (D * D) := Nat.mul_le_mul_right (D * D) hsq
        _ = D ^ 4 := by ring
    exact hU.sourceRanks_blockOp_eq_canonicalFormII_of_three_sq_le hV hmpo hk

/-! ### Unconditional raw rank product, index formula, continuity, and composition -/

/-- **Unconditional raw blocked rank-product identity.** For every arbitrary
(possibly nonminimal) MPU tensor `U` of physical dimension `d > 0` and bond
dimension `D`, and every `k ≥ 3 * D * D`,
$$
  r[U^{[k]}]\,\ell[U^{[k]}] = d^{2k}.
$$ -/
theorem IsMPU.rightRank_mul_leftRank_blockOp_of_three_sq_le [Nonempty α]
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPU U)
    {k : ℕ} (hk : 3 * D * D ≤ k) :
    r[U.blockOp k] * ℓ[U.blockOp k] = Fintype.card α ^ (2 * k) := by
  have : NeZero D := hU.neZero_bond
  obtain ⟨E, _, V, hV, _, hmpo⟩ := hU.exists_reduced_cfii_representative
  obtain ⟨hr, hℓ⟩ := hU.sourceRanks_blockOp_eq_canonicalFormII_of_three_sq_le hV hmpo hk
  rw [hr, hℓ]
  exact hV.rightRank_mul_leftRank_blockOp_of_mpo_eq hU hmpo (by linarith)

/-- **Unconditional raw rank-product identity at `k = D⁴`.** For every arbitrary
MPU tensor `U` of physical dimension `d > 0` and bond dimension `D ≥ 1`,
$$
  r[U^{[D^4]}]\,\ell[U^{[D^4]}] = d^{2 D^4}.
$$ -/
theorem IsMPU.rightRank_mul_leftRank_blockOp_pow_four [Nonempty α]
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPU U) :
    r[U.blockOp (D ^ 4)] * ℓ[U.blockOp (D ^ 4)] = Fintype.card α ^ (2 * D ^ 4) := by
  have : NeZero D := hU.neZero_bond
  obtain ⟨E, _, V, hV, _, hmpo⟩ := hU.exists_reduced_cfii_representative
  obtain ⟨hr, hℓ⟩ := hU.sourceRanks_blockOp_pow_four_eq_canonicalFormII hV hmpo
  rw [hr, hℓ]
  refine hV.rightRank_mul_leftRank_blockOp_of_mpo_eq hU hmpo ?_
  rw [show D ^ 4 = (D * D) * (D * D) by ring]
  exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (NeZero.pos D) (NeZero.pos D))

/-- **Unconditional raw blocked logarithmic index formula.** For every arbitrary
(possibly nonminimal) MPU tensor `U` of physical dimension `d > 0` and bond
dimension `D > 0`, and every `k ≥ 3 * D * D`,
$$
  \operatorname{ind}(U) = \frac{1}{2}\log_2\!\left(\frac{r[U^{[k]}]}{\ell[U^{[k]}]}\right).
$$ -/
theorem IsMPU.index_eq_logb_blockOp_of_three_sq_le [Nonempty α] [NeZero D]
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPU U)
    {k : ℕ} (hk : 3 * D * D ≤ k) :
    hU.index = (1 / 2 : ℝ) * Real.logb 2 ((r[U.blockOp k] : ℝ) / (ℓ[U.blockOp k] : ℝ)) := by
  obtain ⟨E, _, V, hV, hle, hmpo⟩ := hU.exists_reduced_cfii_representative
  have : NeZero E := hV.neZero_bond
  have hk0 : 0 < k := by
    have hD : 0 < D * D := Nat.mul_pos (NeZero.pos D) (NeZero.pos D)
    linarith
  have hS : IsMPUSimple (V.blockOp k) :=
    hV.isMPU.blockOp_isMPUSimple_of_sq_le (by nlinarith)
  obtain ⟨hr, hℓ⟩ := hU.sourceRanks_blockOp_eq_canonicalFormII_of_three_sq_le hV hmpo hk
  have hpos := hV.sourceRanks_blockOp_pos hk0 hS
  have hrNe : (r[U.blockOp k] : ℝ) ≠ 0 := by exact_mod_cast (hr ▸ hpos.1).ne'
  have hℓNe : (ℓ[U.blockOp k] : ℝ) ≠ 0 := by exact_mod_cast (hℓ ▸ hpos.2).ne'
  rw [hU.index_eq_canonical_representative hV hmpo,
    hV.index_eq_logb_of_isMPUSimple_blockOp hk0 hS, ← hr, ← hℓ,
    Real.logb_div hrNe hℓNe]

/-- **Unconditional raw logarithmic index formula at `k = D⁴`.** For every
arbitrary MPU tensor `U` of physical dimension `d > 0` and bond dimension
`D > 0`,
$$
  \operatorname{ind}(U) = \frac{1}{2}\log_2\!\left(\frac{r[U^{[D^4]}]}{\ell[U^{[D^4]}]}\right).
$$ -/
theorem IsMPU.index_eq_logb_blockOp_pow_four [Nonempty α] [NeZero D]
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPU U) :
    hU.index = (1 / 2 : ℝ) *
      Real.logb 2 ((r[U.blockOp (D ^ 4)] : ℝ) / (ℓ[U.blockOp (D ^ 4)] : ℝ)) := by
  obtain ⟨E, _, V, hV, hle, hmpo⟩ := hU.exists_reduced_cfii_representative
  have : NeZero E := hV.neZero_bond
  have hDsq : D * D ≤ D ^ 4 := by
    rw [show D ^ 4 = (D * D) * (D * D) by ring]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (NeZero.pos D) (NeZero.pos D))
  have hk0 : 0 < D ^ 4 := lt_of_lt_of_le (Nat.mul_pos (NeZero.pos D) (NeZero.pos D)) hDsq
  have hS : IsMPUSimple (V.blockOp (D ^ 4)) :=
    hV.isMPU.blockOp_isMPUSimple_of_sq_le ((Nat.mul_le_mul hle hle).trans hDsq)
  obtain ⟨hr, hℓ⟩ := hU.sourceRanks_blockOp_pow_four_eq_canonicalFormII hV hmpo
  have hpos := hV.sourceRanks_blockOp_pos hk0 hS
  have hrNe : (r[U.blockOp (D ^ 4)] : ℝ) ≠ 0 := by exact_mod_cast (hr ▸ hpos.1).ne'
  have hℓNe : (ℓ[U.blockOp (D ^ 4)] : ℝ) ≠ 0 := by exact_mod_cast (hℓ ▸ hpos.2).ne'
  rw [hU.index_eq_canonical_representative hV hmpo,
    hV.index_eq_logb_of_isMPUSimple_blockOp hk0 hS, ← hr, ← hℓ,
    Real.logb_div hrNe hℓNe]

/-- **Raw blocked source-rank constancy along arbitrary continuous MPU paths.**
Along any continuous path `x ↦ W(x)` of possibly nonminimal bond-`D` MPU tensors
and for every `k ≥ 3 * D * D`, both raw blocked source ranks `r[(W x).blockOp k]`
and `ℓ[(W x).blockOp k]` are constant on `[0, 1]`. -/
theorem IsMPU.sourceRanks_blockOp_const_of_continuous [Nonempty α]
    {W : unitInterval → MPTensor (α × α) (Fin D)} (hW : Continuous W)
    (hMPU : ∀ x, IsMPU (W x)) {k : ℕ} (hk : 3 * D * D ≤ k) (x y : unitInterval) :
    r[(W x).blockOp k] = r[(W y).blockOp k] ∧
      ℓ[(W x).blockOp k] = ℓ[(W y).blockOp k] :=
  sourceRanks_const_of_fixed_product (hW.blockOp k) (Fintype.card α ^ (2 * k))
    (Nat.pow_pos (Fintype.card_pos (α := α)))
    (fun z => (hMPU z).rightRank_mul_leftRank_blockOp_of_three_sq_le hk) x y

/-- **Raw `D⁴`-blocked source-rank constancy along arbitrary continuous MPU paths.**
Along any continuous path `x ↦ W(x)` of possibly nonminimal bond-`D` MPU tensors,
both raw `D⁴`-blocked source ranks are constant on `[0, 1]`. -/
theorem IsMPU.sourceRanks_blockOp_pow_four_const_of_continuous [Nonempty α]
    {W : unitInterval → MPTensor (α × α) (Fin D)} (hW : Continuous W)
    (hMPU : ∀ x, IsMPU (W x)) (x y : unitInterval) :
    r[(W x).blockOp (D ^ 4)] = r[(W y).blockOp (D ^ 4)] ∧
      ℓ[(W x).blockOp (D ^ 4)] = ℓ[(W y).blockOp (D ^ 4)] :=
  sourceRanks_const_of_fixed_product (hW.blockOp (D ^ 4)) (Fintype.card α ^ (2 * D ^ 4))
    (Nat.pow_pos (Fintype.card_pos (α := α)))
    (fun z => (hMPU z).rightRank_mul_leftRank_blockOp_pow_four) x y

/-- **Raw blocked source-rank stabilization for compositions.** For arbitrary
(possibly nonminimal) MPU tensors `U₁` and `U₂` of bond dimensions `D₁` and `D₂`,
and any canonical-form-II representative `V` of `mulTensor U₁ U₂`, the raw
blocked source ranks of `(mulTensor U₁ U₂).blockOp k` agree with those of
`V.blockOp k` for every `k ≥ 3 * (D₁ * D₂) * (D₁ * D₂)`. -/
theorem IsMPU.sourceRanks_mulTensor_blockOp_eq_canonicalFormII [Nonempty α]
    {D₁ D₂ E : ℕ}
    {U₁ : MPTensor (α × α) (Fin D₁)} {U₂ : MPTensor (α × α) (Fin D₂)}
    (hU₁ : IsMPU U₁) (hU₂ : IsMPU U₂)
    {V : MPTensor (α × α) (Fin E)} (hV : IsMPUCanonicalFormII V)
    (hmpo : ∀ N, 0 < N → mpo V N = mpo (MPOTensor.mulTensor U₁ U₂) N)
    {k : ℕ} (hk : 3 * (D₁ * D₂) * (D₁ * D₂) ≤ k) :
    r[(MPOTensor.mulTensor U₁ U₂).blockOp k] = r[V.blockOp k] ∧
      ℓ[(MPOTensor.mulTensor U₁ U₂).blockOp k] = ℓ[V.blockOp k] :=
  (hU₁.mulTensor hU₂).sourceRanks_blockOp_eq_canonicalFormII_of_three_sq_le hV hmpo hk

/-- **Raw blocked composition rank multiplication law.** For arbitrary (possibly
nonminimal) MPU tensors `U₁` and `U₂` of bond dimensions `D₁` and `D₂`, and every
`k ≥ 3 * (D₁ * D₂) * (D₁ * D₂)`, the raw blocked source ranks satisfy
$$
  d^k\, r[(U_1 \cdot U_2)^{[k]}] = r[U_1^{[k]}]\, r[U_2^{[k]}], \qquad
  d^k\, \ell[(U_1 \cdot U_2)^{[k]}] = \ell[U_1^{[k]}]\, \ell[U_2^{[k]}].
$$ -/
theorem IsMPU.sourceRanks_mulTensor_blockOp_eq [Nonempty α]
    {D₁ D₂ : ℕ}
    {U₁ : MPTensor (α × α) (Fin D₁)} {U₂ : MPTensor (α × α) (Fin D₂)}
    (hU₁ : IsMPU U₁) (hU₂ : IsMPU U₂)
    {k : ℕ} (hk : 3 * (D₁ * D₂) * (D₁ * D₂) ≤ k) :
    Fintype.card α ^ k * r[(MPOTensor.mulTensor U₁ U₂).blockOp k] =
        r[U₁.blockOp k] * r[U₂.blockOp k] ∧
      Fintype.card α ^ k * ℓ[(MPOTensor.mulTensor U₁ U₂).blockOp k] =
        ℓ[U₁.blockOp k] * ℓ[U₂.blockOp k] := by
  have : NeZero D₁ := hU₁.neZero_bond
  have : NeZero D₂ := hU₂.neZero_bond
  have hD₁pos : 1 ≤ D₁ := NeZero.pos D₁
  have hD₂pos : 1 ≤ D₂ := NeZero.pos D₂
  have hD₁le : D₁ ≤ D₁ * D₂ := Nat.le_mul_of_pos_right D₁ hD₂pos
  have hD₂le : D₂ ≤ D₁ * D₂ := Nat.le_mul_of_pos_left D₂ hD₁pos
  have hk₁ : 3 * D₁ * D₁ ≤ k :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left 3 hD₁le) hD₁le).trans hk
  have hk₂ : 3 * D₂ * D₂ ≤ k :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left 3 hD₂le) hD₂le).trans hk
  have hprod₁ := hU₁.rightRank_mul_leftRank_blockOp_of_three_sq_le hk₁
  have hprod₂ := hU₂.rightRank_mul_leftRank_blockOp_of_three_sq_le hk₂
  have hprod₁₂ := (hU₁.mulTensor hU₂).rightRank_mul_leftRank_blockOp_of_three_sq_le hk
  have hd : 0 < Fintype.card α ^ k := Nat.pow_pos (Fintype.card_pos (α := α))
  have hr₁pos : 0 < r[U₁.blockOp k] :=
    Nat.pos_of_mul_pos_right (hprod₁.symm ▸ Nat.pow_pos (Fintype.card_pos (α := α)))
  have hℓ₁pos : 0 < ℓ[U₁.blockOp k] :=
    Nat.pos_of_mul_pos_left (hprod₁.symm ▸ Nat.pow_pos (Fintype.card_pos (α := α)))
  have hr₂pos : 0 < r[U₂.blockOp k] :=
    Nat.pos_of_mul_pos_right (hprod₂.symm ▸ Nat.pow_pos (Fintype.card_pos (α := α)))
  have hℓ₂pos : 0 < ℓ[U₂.blockOp k] :=
    Nat.pos_of_mul_pos_left (hprod₂.symm ▸ Nat.pow_pos (Fintype.card_pos (α := α)))
  have hr₁₂pos : 0 < r[(MPOTensor.mulTensor U₁ U₂).blockOp k] :=
    Nat.pos_of_mul_pos_right (hprod₁₂.symm ▸ Nat.pow_pos (Fintype.card_pos (α := α)))
  have hℓ₁₂pos : 0 < ℓ[(MPOTensor.mulTensor U₁ U₂).blockOp k] :=
    Nat.pos_of_mul_pos_left (hprod₁₂.symm ▸ Nat.pow_pos (Fintype.card_pos (α := α)))
  have hlogEq : ∀ {E : ℕ} {W : MPTensor (α × α) (Fin E)} (hW : IsMPU W) [NeZero E],
      3 * E * E ≤ k →
      r[W.blockOp k] * ℓ[W.blockOp k] = Fintype.card α ^ (2 * k) →
      0 < r[W.blockOp k] → 0 < ℓ[W.blockOp k] →
      hW.index = Real.logb 2 ((r[W.blockOp k] : ℝ) / (Fintype.card α ^ k : ℕ)) := by
    intro E W hW _ hkW hprodW hrW hℓW
    rw [hW.index_eq_logb_blockOp_of_three_sq_le hkW,
      Real.logb_div (by exact_mod_cast hrW.ne') (by exact_mod_cast hℓW.ne')]
    exact sourceIndexValue_eq_logb_rightRank_div (W.blockOp k) hrW hℓW hd
      (by rw [hprodW, ← pow_mul, Nat.mul_comm k 2])
  have hAdd := hU₁.index_mulTensor hU₂
  rw [hlogEq (hU₁.mulTensor hU₂) hk hprod₁₂ hr₁₂pos hℓ₁₂pos,
    hlogEq hU₁ hk₁ hprod₁ hr₁pos hℓ₁pos,
    hlogEq hU₂ hk₂ hprod₂ hr₂pos hℓ₂pos] at hAdd
  have hdR : (0 : ℝ) < (Fintype.card α ^ k : ℕ) := by exact_mod_cast hd
  have hq₁ : 0 < (r[U₁.blockOp k] : ℝ) / (Fintype.card α ^ k : ℕ) :=
    div_pos (by exact_mod_cast hr₁pos) hdR
  have hq₂ : 0 < (r[U₂.blockOp k] : ℝ) / (Fintype.card α ^ k : ℕ) :=
    div_pos (by exact_mod_cast hr₂pos) hdR
  have hq₁₂ :
      0 < (r[(MPOTensor.mulTensor U₁ U₂).blockOp k] : ℝ) / (Fintype.card α ^ k : ℕ) :=
    div_pos (by exact_mod_cast hr₁₂pos) hdR
  rw [← Real.logb_mul hq₁.ne' hq₂.ne'] at hAdd
  have hRatio : (r[(MPOTensor.mulTensor U₁ U₂).blockOp k] : ℝ) / (Fintype.card α ^ k : ℕ) =
      ((r[U₁.blockOp k] : ℝ) / (Fintype.card α ^ k : ℕ)) *
        ((r[U₂.blockOp k] : ℝ) / (Fintype.card α ^ k : ℕ)) :=
    (Real.logb_injOn_pos (by norm_num : (1 : ℝ) < 2)) hq₁₂ (mul_pos hq₁ hq₂) hAdd
  have hrEqReal :
      (Fintype.card α ^ k : ℝ) * (r[(MPOTensor.mulTensor U₁ U₂).blockOp k] : ℝ) =
        (r[U₁.blockOp k] : ℝ) * (r[U₂.blockOp k] : ℝ) := by
    have hdNe : (Fintype.card α ^ k : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    have hRatio' :
        (r[(MPOTensor.mulTensor U₁ U₂).blockOp k] : ℝ) / (Fintype.card α ^ k : ℝ) =
          ((r[U₁.blockOp k] : ℝ) / (Fintype.card α ^ k : ℝ)) *
            ((r[U₂.blockOp k] : ℝ) / (Fintype.card α ^ k : ℝ)) := by
      simpa only [Nat.cast_pow] using hRatio
    field_simp [hdNe] at hRatio'
    linarith
  have hrEq : Fintype.card α ^ k * r[(MPOTensor.mulTensor U₁ U₂).blockOp k] =
      r[U₁.blockOp k] * r[U₂.blockOp k] := by
    exact_mod_cast hrEqReal
  refine ⟨hrEq, ?_⟩
  have hmul : (r[U₁.blockOp k] * r[U₂.blockOp k]) *
      (Fintype.card α ^ k * ℓ[(MPOTensor.mulTensor U₁ U₂).blockOp k]) =
      (r[U₁.blockOp k] * r[U₂.blockOp k]) * (ℓ[U₁.blockOp k] * ℓ[U₂.blockOp k]) := by
    calc
      (r[U₁.blockOp k] * r[U₂.blockOp k]) *
          (Fintype.card α ^ k * ℓ[(MPOTensor.mulTensor U₁ U₂).blockOp k])
        = (Fintype.card α ^ k * r[(MPOTensor.mulTensor U₁ U₂).blockOp k]) *
            (Fintype.card α ^ k * ℓ[(MPOTensor.mulTensor U₁ U₂).blockOp k]) := by rw [hrEq]
      _ = Fintype.card α ^ (2 * k) *
            (r[(MPOTensor.mulTensor U₁ U₂).blockOp k] *
              ℓ[(MPOTensor.mulTensor U₁ U₂).blockOp k]) := by
            rw [two_mul, pow_add]; ring
      _ = Fintype.card α ^ (2 * k) * Fintype.card α ^ (2 * k) := by rw [hprod₁₂]
      _ = (r[U₁.blockOp k] * ℓ[U₁.blockOp k]) *
            (r[U₂.blockOp k] * ℓ[U₂.blockOp k]) := by
            rw [hprod₁, hprod₂]
      _ = (r[U₁.blockOp k] * r[U₂.blockOp k]) *
            (ℓ[U₁.blockOp k] * ℓ[U₂.blockOp k]) := by ring
  exact Nat.mul_left_cancel (Nat.mul_pos hr₁pos hr₂pos) hmul

end Stabilization

end MPOTensor
