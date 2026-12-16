/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.Fusion.FusionRing
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionMultiBlockWeightedHaar

/-!
# Multi-block Haar cointegral and automatic unitary gauge upgrade

Specializes `FusionMultiBlockWeightedHaar` to the canonical fusion-ring Perron–Frobenius NIM-rep
weights `ω(c, x, t) = d_c v_x / (D_C v_t)` with automatic positive NIM-rep eigenvector
`v_t = ∑_{c, x} d_c M_{c, x}^t`, deriving the multi-block Haar cointegral for unitary and
unitarizable solutions, `GL`-invariance, relative closedness in `MultiBlockCoupledPentagonLocus`,
and the coboundary-rescaled unitary gauge upgrade.

Source: GLM23, `arXiv:2203.12563v3`, §3 (lines 517–605); ENO05, Thm. 2.28.
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

noncomputable section

open Filter Topology MPOTensor MPSTensor MPTensor
open scoped BigOperators Matrix Kronecker

namespace MPSTensor.MPOSymmetry

local macro:70 lhs:term:70 " *ₘ " rhs:term:71 : term =>
  `(@HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid $lhs $rhs)

section HaarDefs

variable {r s : ℕ}

/-- Global quantum dimension squared `D_C = ∑_c d_c^2` of a fusion table `Nf`. -/
def fusionGlobalDimSq (Nf : Fin r → Fin r → Fin r → ℕ) : ℝ :=
  ∑ c, (perronFrobeniusDim Nf c) ^ 2

/-- Automatic positive NIM-rep eigenvector `v_t = ∑_{c, x} d_c M_{c, x}^t`. -/
def multiBlockNimVec (Nf : Fin r → Fin r → Fin r → ℕ) (M : Fin r → Fin s → Fin s → ℕ) (t : Fin s) :
    ℝ :=
  ∑ c, ∑ x, perronFrobeniusDim Nf c * (M c x t : ℝ)

/-- Normalized partial-trace weight `ω(c, x, t) = d_c v_x / (D_C v_t)`. -/
def multiBlockWeight (Nf : Fin r → Fin r → Fin r → ℕ) (M : Fin r → Fin s → Fin s → ℕ)
    (c : Fin r) (x t : Fin s) : ℝ :=
  (perronFrobeniusDim Nf c * multiBlockNimVec Nf M x) /
    (fusionGlobalDimSq Nf * multiBlockNimVec Nf M t)

variable {Nf : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}

/-- Right partial trace `P_R` mapping `MultiBlockExtPairAlg M` to `MultiBlockExtAlg M`. -/
def multiBlockPartialTraceRight (Nf : Fin r → Fin r → Fin r → ℕ) (P : MultiBlockExtPairAlg M) :
    MultiBlockExtAlg M :=
  fun b t p q ↦ ∑ c, ∑ x, (multiBlockWeight Nf M c x t : ℂ) *
    ∑ k : Fin (M c x t), P b c x ⟨p.1, ⟨t, p.2, k⟩⟩ ⟨q.1, ⟨t, q.2, k⟩⟩

/-- Rightmost partial trace `P_R^{(3)}` on `MultiBlockExtTripleAlg M`. -/
def multiBlockTriplePartialTraceRight (Nf : Fin r → Fin r → Fin r → ℕ)
    (T : MultiBlockExtTripleAlg M) : MultiBlockExtPairAlg M :=
  fun a b x p q ↦ ∑ c, ∑ w, (multiBlockWeight Nf M c w x : ℂ) *
    ∑ k : Fin (M c w x), T a b c w ⟨p.1, ⟨p.2.1, x, p.2.2.1, p.2.2.2, k⟩⟩
      ⟨q.1, ⟨q.2.1, x, q.2.2.1, q.2.2.2, k⟩⟩

/-- Block-indexed trace `τ_z(X) = ∑_{f, x} ω(f, x, z) tr(X_{f,x;(z,·),(z,·)})`. -/
def multiBlockBlockTrace (Nf : Fin r → Fin r → Fin r → ℕ) (z : Fin s) (X : MultiBlockExtAlg M) :
    ℂ :=
  ∑ f, ∑ x, (multiBlockWeight Nf M f x z : ℂ) * ∑ l : Fin (M f x z), X f x ⟨z, l⟩ ⟨z, l⟩

/-- Two-leg block-indexed trace `τ^{(2)}_z(P) = τ_z(P_R(P))`. -/
def multiBlockPairBlockTrace (Nf : Fin r → Fin r → Fin r → ℕ) (z : Fin s)
    (P : MultiBlockExtPairAlg M) : ℂ :=
  ∑ b, ∑ t, (multiBlockWeight Nf M b t z : ℂ) * ∑ c, ∑ x, (multiBlockWeight Nf M c x t : ℂ) *
    ∑ j : Fin (M b t z), ∑ k : Fin (M c x t), P b c x ⟨z, ⟨t, j, k⟩⟩ ⟨z, ⟨t, j, k⟩⟩

/-- Faithful global state `Φ(X) = (∑_w v_w^2)⁻¹ ∑_z v_z^2 τ_z(X)`. -/
def multiBlockGlobalState (Nf : Fin r → Fin r → Fin r → ℕ) (X : MultiBlockExtAlg M) : ℂ :=
  ((∑ w : Fin s, (multiBlockNimVec Nf M w) ^ 2 : ℝ) : ℂ)⁻¹ *
    ∑ z : Fin s, ((multiBlockNimVec Nf M z) ^ 2 : ℂ) * multiBlockBlockTrace Nf z X

/-- Two-leg faithful global state `Φ^{(2)}(P) = (∑_w v_w^2)⁻¹ ∑_z v_z^2 τ^{(2)}_z(P)`. -/
def multiBlockPairGlobalState (Nf : Fin r → Fin r → Fin r → ℕ) (P : MultiBlockExtPairAlg M) : ℂ :=
  ((∑ w : Fin s, (multiBlockNimVec Nf M w) ^ 2 : ℝ) : ℂ)⁻¹ *
    ∑ z : Fin s, ((multiBlockNimVec Nf M z) ^ 2 : ℂ) * multiBlockPairBlockTrace Nf z P

/-- **Multi-block Haar cointegral property:** `τ_t(1) = 1` at every block `t` and `L` admits an
inverse `K` with `P_R(Δ^{ext}_{L,K}(X)) = multiBlockDiagScalar (fun z ↦ τ_z(X))` for all `X`. -/
def HasMultiBlockHaarCointegral (L : MultiBlockLSymbols Nf M) : Prop :=
  (∀ t : Fin s, multiBlockBlockTrace Nf (M := M) t 1 = 1) ∧
  ∃ K : MultiBlockLSymbolInv Nf M,
    (∀ a b x y, L a b x y *ₘ K a b x y = 1) ∧ (∀ a b x y, K a b x y *ₘ L a b x y = 1) ∧
    ∀ X : MultiBlockExtAlg M, multiBlockPartialTraceRight Nf (multiBlockExtCoprod L K X) =
      multiBlockDiagScalar (fun z ↦ multiBlockBlockTrace Nf z X)

/-- The locus of multi-block coupled-pentagon solutions carrying the Haar cointegral property. -/
def MultiBlockHaarCoupledPentagonLocus (F : FusionFSymbols Nf) : Set (MultiBlockLSymbols Nf M) :=
  { L | L ∈ MultiBlockCoupledPentagonLocus F ∧ HasMultiBlockHaarCointegral L }

end HaarDefs

section HaarProofs

variable {r s : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}

/-- If `HasMultiBlockHaarCointegral L`, the cointegral identity holds for every inverse `K`. -/
theorem HasMultiBlockHaarCointegral.partialTraceRight_coprod {L : MultiBlockLSymbols Nf M}
    (hH : HasMultiBlockHaarCointegral L) {K : MultiBlockLSymbolInv Nf M}
    (hLK : ∀ a b x y, L a b x y *ₘ K a b x y = 1) (X : MultiBlockExtAlg M) :
    multiBlockPartialTraceRight Nf (multiBlockExtCoprod L K X) =
      multiBlockDiagScalar (fun z ↦ multiBlockBlockTrace Nf z X) :=
  HasWeightedMultiBlockHaarCointegral.partialTraceRight_coprod
    (w := multiBlockWeight Nf M) hH hLK X

theorem fusionGlobalDimSq_pos {e : Fin r} {dual : Fin r → Fin r}
    (hN : IsFusionRing Nf e dual) : 0 < fusionGlobalDimSq Nf :=
  lt_of_lt_of_le (sq_pos_of_pos (hN.perronFrobeniusDim_pos e))
    (Finset.single_le_sum (f := fun c ↦ (perronFrobeniusDim Nf c) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ e))

theorem multiBlockNimVec_nonneg (t : Fin s) : 0 ≤ multiBlockNimVec Nf M t :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)

theorem multiBlockWeight_nonneg (c : Fin r) (x t : Fin s) : 0 ≤ multiBlockWeight Nf M c x t :=
  div_nonneg (mul_nonneg ENNReal.toReal_nonneg (multiBlockNimVec_nonneg x))
    (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (multiBlockNimVec_nonneg t))

/-- Every entry `v_t` of `multiBlockNimVec Nf M` is strictly positive (`v_t ≥ 1`). -/
theorem multiBlockNimVec_pos {e : Fin r} {dual : Fin r → Fin r}
    (hN : IsFusionRing Nf e dual) (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    (t : Fin s) : 0 < multiBlockNimVec Nf M t := by
  have h1 : perronFrobeniusDim Nf e * (M e t t : ℝ) = 1 := by
    rw [hN.perronFrobeniusDim_unit, hMe t t]; simp
  exact lt_of_lt_of_le (by linarith) ((Finset.single_le_sum
    (f := fun x ↦ perronFrobeniusDim Nf e * (M e x t : ℝ))
    (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)) (Finset.mem_univ t)).trans
    (Finset.single_le_sum (f := fun c ↦ ∑ x, perronFrobeniusDim Nf c * (M c x t : ℝ))
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)) (Finset.mem_univ e)))

theorem multiBlockWeight_pos {e : Fin r} {dual : Fin r → Fin r}
    (hN : IsFusionRing Nf e dual) (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    (c : Fin r) (x t : Fin s) : 0 < multiBlockWeight Nf M c x t :=
  div_pos (mul_pos (hN.perronFrobeniusDim_pos c) (multiBlockNimVec_pos hN hMe x))
    (mul_pos (fusionGlobalDimSq_pos hN) (multiBlockNimVec_pos hN hMe t))

/-- **Automatic NIM-rep eigenvector relation:** `∑_x M_{a,x}^t v_x = d_a v_t`. -/
theorem multiBlockNimVec_eigenvector {e : Fin r} {dual : Fin r → Fin r}
    (hN : IsFusionRing Nf e dual) {L : MultiBlockLSymbols Nf M}
    (hInv : IsInvertibleMultiBlockLSymbol L) (a : Fin r) (t : Fin s) :
    (∑ x : Fin s, (M a x t : ℝ) * multiBlockNimVec Nf M x) =
      perronFrobeniusDim Nf a * multiBlockNimVec Nf M t := by
  have hsum_dc : ∀ f, (∑ c, perronFrobeniusDim Nf c * (Nf a c f : ℝ)) =
      perronFrobeniusDim Nf a * perronFrobeniusDim Nf f := fun f ↦ by
    have hch := (hN.isFusionCharacter_perronFrobeniusDim.2 (dual a) f).symm
    rw [hN.perronFrobeniusDim_dual] at hch
    exact (Finset.sum_congr rfl fun c _ ↦ by rw [hN.frobenius_left a c f, mul_comm]).trans hch
  calc ∑ x, (M a x t : ℝ) * multiBlockNimVec Nf M x
      = ∑ c, ∑ w, perronFrobeniusDim Nf c * ∑ f, (M f w t : ℝ) * (Nf a c f : ℝ) := by
        simp only [multiBlockNimVec, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm.trans
          (Finset.sum_congr rfl fun w _ ↦ by
            rw [← Finset.mul_sum, show (∑ x, (M a x t : ℝ) *
                (perronFrobeniusDim Nf c * (M c w x : ℝ))) =
                perronFrobeniusDim Nf c * ∑ x, (M a x t : ℝ) * (M c w x : ℝ) by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
            exact congrArg _ (by exact_mod_cast
              (card_multiBlockFusionAction_eq_seq_of_isInvertible hInv a c w t).symm))
    _ = ∑ f, ∑ w, (∑ c, perronFrobeniusDim Nf c * (Nf a c f : ℝ)) * (M f w t : ℝ) := by
        simp_rw [Finset.mul_sum]
        exact ((Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans (Finset.sum_congr rfl
          fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)).trans Finset.sum_comm).trans
            (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
              (Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm))
    _ = perronFrobeniusDim Nf a * multiBlockNimVec Nf M t := by
        simp_rw [hsum_dc, multiBlockNimVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Weight normalization `∑_{c, x} ω(c, x, t) M_{c, x}^t = 1` at every MPS block `t`. -/
theorem sum_multiBlockWeight_mul_eq_one {e : Fin r} {dual : Fin r → Fin r}
    (hN : IsFusionRing Nf e dual) (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {L : MultiBlockLSymbols Nf M} (hInv : IsInvertibleMultiBlockLSymbol L) (t : Fin s) :
    (∑ c : Fin r, ∑ x : Fin s, multiBlockWeight Nf M c x t * (M c x t : ℝ)) = 1 := by
  have hDne := (fusionGlobalDimSq_pos hN).ne'; have hvne := (multiBlockNimVec_pos hN hMe t).ne'
  simp_rw [show ∀ c, (∑ x, multiBlockWeight Nf M c x t * (M c x t : ℝ)) =
      (perronFrobeniusDim Nf c) ^ 2 / fusionGlobalDimSq Nf from fun c ↦ by
    simp_rw [show ∀ x, multiBlockWeight Nf M c x t * (M c x t : ℝ) = (perronFrobeniusDim Nf c /
      (fusionGlobalDimSq Nf * multiBlockNimVec Nf M t)) * ((M c x t : ℝ) * multiBlockNimVec Nf M x)
      from fun _ ↦ by simp only [multiBlockWeight]; ring, ← Finset.mul_sum,
      multiBlockNimVec_eigenvector hN hInv c t]; field_simp [hDne, hvne], ← Finset.sum_div]
  exact div_self hDne

private theorem multiBlockWeight_coprod_hyp {e : Fin r} {dual : Fin r → Fin r}
    (hN : IsFusionRing Nf e dual) (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0) :
    ∃ C : Fin r → Fin r → Fin s → Fin s → ℝ,
      (∀ b c x t z, multiBlockWeight Nf M b t z * multiBlockWeight Nf M c x t = C b c x z) ∧
      (∀ f x z, (∑ b, ∑ c, C b c x z * (Nf b c f : ℝ)) = multiBlockWeight Nf M f x z) := by
  have hDne := (fusionGlobalDimSq_pos hN).ne'
  have hvne : ∀ w, multiBlockNimVec Nf M w ≠ 0 := fun w ↦ (multiBlockNimVec_pos hN hMe w).ne'
  refine ⟨fun b c x z ↦ (perronFrobeniusDim Nf b * perronFrobeniusDim Nf c *
      multiBlockNimVec Nf M x) / ((fusionGlobalDimSq Nf) ^ 2 * multiBlockNimVec Nf M z),
    fun b c x t z ↦ by
      simp only [multiBlockWeight]; have ht := hvne t; have hz := hvne z
      field_simp [hDne, ht, hz],
    fun f x z ↦ ?_⟩
  have hddN : (∑ b, ∑ c, perronFrobeniusDim Nf b * perronFrobeniusDim Nf c * (Nf b c f : ℝ)) =
      fusionGlobalDimSq Nf * perronFrobeniusDim Nf f := by
    simp_rw [show ∀ b, (∑ c, perronFrobeniusDim Nf b * perronFrobeniusDim Nf c * (Nf b c f : ℝ)) =
        (perronFrobeniusDim Nf b) ^ 2 * perronFrobeniusDim Nf f from fun b ↦ by
      have hch := (hN.isFusionCharacter_perronFrobeniusDim.2 (dual b) f).symm
      rw [hN.perronFrobeniusDim_dual] at hch
      have hre : (∑ c, perronFrobeniusDim Nf b * perronFrobeniusDim Nf c * (Nf b c f : ℝ)) =
          perronFrobeniusDim Nf b * ∑ c, (Nf (dual b) f c : ℝ) * perronFrobeniusDim Nf c := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ by
          rw [hN.frobenius_left b c f]; ring
      rw [hre, hch]; ring, ← Finset.sum_mul, fusionGlobalDimSq]
  simp_rw [show ∀ b c, (perronFrobeniusDim Nf b * perronFrobeniusDim Nf c *
      multiBlockNimVec Nf M x) / ((fusionGlobalDimSq Nf) ^ 2 * multiBlockNimVec Nf M z) *
        (Nf b c f : ℝ) = perronFrobeniusDim Nf b * perronFrobeniusDim Nf c * (Nf b c f : ℝ) *
      multiBlockNimVec Nf M x / ((fusionGlobalDimSq Nf) ^ 2 * multiBlockNimVec Nf M z) from
    fun _ _ ↦ by ring, ← Finset.sum_div, ← Finset.sum_mul, hddN, multiBlockWeight]
  have hvz := hvne z; field_simp [hDne, hvz]

theorem multiBlockBlockTrace_one {e : Fin r} {dual : Fin r → Fin r}
    (hN : IsFusionRing Nf e dual) (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {L : MultiBlockLSymbols Nf M} (hInv : IsInvertibleMultiBlockLSymbol L) (t : Fin s) :
    multiBlockBlockTrace Nf (M := M) t 1 = 1 :=
  weightedBlockTrace_one (sum_multiBlockWeight_mul_eq_one hN hMe hInv t)

theorem multiBlockBlockTrace_partialTraceRight (z : Fin s) (P : MultiBlockExtPairAlg M) :
    multiBlockBlockTrace Nf z (multiBlockPartialTraceRight Nf P) =
      multiBlockPairBlockTrace Nf z P :=
  weightedBlockTrace_partialTraceRight (multiBlockWeight Nf M) z P

theorem multiBlockGlobalState_partialTraceRight (P : MultiBlockExtPairAlg M) :
    multiBlockGlobalState Nf (multiBlockPartialTraceRight Nf P) =
      multiBlockPairGlobalState Nf P :=
  weightedGlobalState_partialTraceRight (multiBlockWeight Nf M) (multiBlockNimVec Nf M) P

/-- **Coproduct invariance of every block trace:** `τ^{(2)}_z(Δ^{ext}_{L,K}(X)) = τ_z(X)`. -/
theorem multiBlockPairBlockTrace_coprod {e : Fin r} {dual : Fin r → Fin r}
    (hN : IsFusionRing Nf e dual) (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {L : MultiBlockLSymbols Nf M} {K : MultiBlockLSymbolInv Nf M}
    (hKL : ∀ a b x y, K a b x y *ₘ L a b x y = 1) (z : Fin s) (X : MultiBlockExtAlg M) :
    multiBlockPairBlockTrace Nf z (multiBlockExtCoprod L K X) = multiBlockBlockTrace Nf z X :=
  weightedPairBlockTrace_coprod (multiBlockWeight_coprod_hyp hN hMe) hKL z X

/-- Faithfulness of `multiBlockPairGlobalState Nf` on `MultiBlockExtPairAlg M`. -/
theorem multiBlockPairGlobalState_faithful {e : Fin r} {dual : Fin r → Fin r}
    (hN : IsFusionRing Nf e dual) (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {P : MultiBlockExtPairAlg M}
    (hzero : multiBlockPairGlobalState Nf (fun b c x ↦ (P b c x)ᴴ * P b c x) = 0) : P = 0 :=
  weightedPairGlobalState_faithful (multiBlockNimVec_pos hN hMe) multiBlockWeight_nonneg
    (fun c x t _ ↦ multiBlockWeight_pos hN hMe c x t) hzero

theorem multiBlockTriplePartialTraceRight_coprodLeft (L : MultiBlockLSymbols Nf M)
    (K : MultiBlockLSymbolInv Nf M) (P : MultiBlockExtPairAlg M) :
    multiBlockTriplePartialTraceRight Nf (multiBlockExtCoprodLeft L K P) =
      multiBlockExtCoprod L K (multiBlockPartialTraceRight Nf P) :=
  weightedTriplePartialTraceRight_coprodLeft (multiBlockWeight Nf M) L K P

theorem multiBlockPartialTraceRight_triplePartialTraceRight_coprodRight
    {e : Fin r} {dual : Fin r → Fin r}
    (hN : IsFusionRing Nf e dual) (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {L : MultiBlockLSymbols Nf M} {K : MultiBlockLSymbolInv Nf M}
    (hKL : ∀ a b x y, K a b x y *ₘ L a b x y = 1) (P : MultiBlockExtPairAlg M) :
    multiBlockPartialTraceRight Nf
        (multiBlockTriplePartialTraceRight Nf (multiBlockExtCoprodRight L K P)) =
      multiBlockPartialTraceRight Nf P :=
  weightedPartialTraceRight_triplePartialTraceRight_coprodRight
    (multiBlockWeight_coprod_hyp hN hMe) hKL P

/-- **6-step Kadison–Schwarz Haar cointegral for unitary multi-block `L`.** -/
theorem hasMultiBlockHaarCointegral_of_isUnitary {e : Fin r} {dual : Fin r → Fin r}
    (hN : IsFusionRing Nf e dual) (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} {L : MultiBlockLSymbols Nf M}
    (hPent : MultiBlockCoupledPentagon F L) (hU : IsUnitaryMultiBlockLSymbol L) :
    HasMultiBlockHaarCointegral L :=
  hasWeightedMultiBlockHaarCointegral_of_isUnitary hN.isFusionUnit hMe
    (multiBlockBlockTrace_one hN hMe (isInvertibleMultiBlockLSymbol_of_isUnitary hU))
    (multiBlockWeight_coprod_hyp hN hMe) (multiBlockNimVec_pos hN hMe) multiBlockWeight_nonneg
    (fun c x t _ ↦ multiBlockWeight_pos hN hMe c x t) hPent hU

/-- **`GL`-invariance of `HasMultiBlockHaarCointegral`.** -/
theorem hasMultiBlockHaarCointegral_regauge (G : ∀ a x y, GL (Fin (M a x y)) ℂ)
    {L : MultiBlockLSymbols Nf M} (hH : HasMultiBlockHaarCointegral L) :
    HasMultiBlockHaarCointegral (regaugeMultiBlockLSymbols G L) :=
  hasWeightedMultiBlockHaarCointegral_regauge G hH

/-- `MultiBlockHaarCoupledPentagonLocus F` is `GL`-invariant under `regaugeMultiBlockLSymbols`. -/
theorem multiBlockHaarCoupledPentagon_regauge_invariant (F : FusionFSymbols Nf)
    (G : ∀ a x y, GL (Fin (M a x y)) ℂ) {L : MultiBlockLSymbols Nf M}
    (hL : L ∈ MultiBlockHaarCoupledPentagonLocus F) :
    regaugeMultiBlockLSymbols G L ∈ MultiBlockHaarCoupledPentagonLocus F :=
  multiBlockWeightedHaarCoupledPentagon_regauge_invariant (multiBlockWeight Nf M) F G hL

/-- Every unitarizable solution of `MultiBlockCoupledPentagon F` satisfies
`HasMultiBlockHaarCointegral L`. -/
theorem hasMultiBlockHaarCointegral_of_isUnitarizable {e : Fin r} {dual : Fin r → Fin r}
    (hN : IsFusionRing Nf e dual) (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} {L : MultiBlockLSymbols Nf M}
    (hPent : MultiBlockCoupledPentagon F L) (hUnit : IsUnitarizableMultiBlockLSymbol L) :
    HasMultiBlockHaarCointegral L := by
  have ⟨L₀, hU₀, _⟩ := hUnit
  exact hasWeightedMultiBlockHaarCointegral_of_isUnitarizable hN.isFusionUnit hMe
    (multiBlockBlockTrace_one hN hMe (isInvertibleMultiBlockLSymbol_of_isUnitary hU₀))
    (multiBlockWeight_coprod_hyp hN hMe) (multiBlockNimVec_pos hN hMe) multiBlockWeight_nonneg
    (fun c x t _ ↦ multiBlockWeight_pos hN hMe c x t) hPent hUnit

/-- **Relative closedness of `MultiBlockHaarCoupledPentagonLocus F`.** -/
theorem closure_multiBlockHaarCoupledPentagonLocus_inter_coupledPentagon
    (M : Fin r → Fin s → Fin s → ℕ) (F : FusionFSymbols Nf) :
    closure (MultiBlockHaarCoupledPentagonLocus (M := M) F) ∩
        MultiBlockCoupledPentagonLocus (M := M) F ⊆
      MultiBlockHaarCoupledPentagonLocus (M := M) F :=
  closure_weightedHaarCoupledPentagonLocus_inter_coupledPentagon M (multiBlockWeight Nf M) F

/-- **Automatic coboundary-rescaled unitary gauge upgrade:** whenever two unitary multi-block
`L`-symbols `L₀, L₁` satisfy `L₁ = regaugeMultiBlockLSymbols G L₀` and
`HasMultiBlockHaarCointegral L₀`, rescaling `G` by `√(r_x / r_y)` yields a unitary gauge. -/
theorem exists_unitaryGauge_of_isUnitary_of_hasMultiBlockHaarCointegral
    {L₀ L₁ : MultiBlockLSymbols Nf M} (hU₀ : IsUnitaryMultiBlockLSymbol L₀)
    (hU₁ : IsUnitaryMultiBlockLSymbol L₁) (hH₀ : HasMultiBlockHaarCointegral L₀)
    (G : ∀ a x y, GL (Fin (M a x y)) ℂ) (hreg : L₁ = regaugeMultiBlockLSymbols G L₀) :
    UnitaryMultiBlockLSymbolGaugeEquiv L₁ L₀ :=
  exists_unitaryGauge_of_isUnitary_of_hasWeightedMultiBlockHaarCointegral
    multiBlockWeight_nonneg hU₀ hU₁ hH₀ G hreg

/-- Between unitary multi-block `L`-symbols where `L₀` carries `HasMultiBlockHaarCointegral`,
general `GL`-gauge equivalence is equivalent to unitary gauge equivalence. -/
theorem unitaryMultiBlockLSymbolGaugeEquiv_iff_multiBlockLSymbolGaugeEquiv_of_isUnitary
    {L₀ L₁ : MultiBlockLSymbols Nf M} (hU₀ : IsUnitaryMultiBlockLSymbol L₀)
    (hU₁ : IsUnitaryMultiBlockLSymbol L₁) (hH₀ : HasMultiBlockHaarCointegral L₀) :
    UnitaryMultiBlockLSymbolGaugeEquiv L₁ L₀ ↔ MultiBlockLSymbolGaugeEquiv L₁ L₀ :=
  ⟨fun h ↦ h.toMultiBlockLSymbolGaugeEquiv, fun ⟨G, hreg⟩ ↦
    exists_unitaryGauge_of_isUnitary_of_hasMultiBlockHaarCointegral hU₀ hU₁ hH₀ G hreg⟩

/-- Equivalence `UnitaryActionLMatrixGaugeEquiv ↔ ActionLMatrixGaugeEquiv` between unitary
`actionLMatrix` families when the target carries `HasMultiBlockHaarCointegral`. -/
theorem unitaryActionLMatrixGaugeEquiv_iff_actionLMatrixGaugeEquiv_of_isUnitary
    {χ₀ χ₁ : Fin r → ℕ} {D₀ D₁ : Fin s → ℕ}
    (WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
    (VA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ)
    (WA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ)
    (WF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ)
    (VA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ)
    (WA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ)
    (hU₀ : IsUnitaryMultiBlockLSymbol (actionLMatrix WF₀ VA₀ WA₀))
    (hU₁ : IsUnitaryMultiBlockLSymbol (actionLMatrix WF₁ VA₁ WA₁))
    (hH₀ : HasMultiBlockHaarCointegral (actionLMatrix WF₀ VA₀ WA₀)) :
    UnitaryActionLMatrixGaugeEquiv WF₁ VA₁ WA₁ WF₀ VA₀ WA₀ ↔
      ActionLMatrixGaugeEquiv WF₁ VA₁ WA₁ WF₀ VA₀ WA₀ :=
  (unitaryMultiBlockLSymbolGaugeEquiv_iff_unitaryActionLMatrixGaugeEquiv ..).symm.trans
    ((unitaryMultiBlockLSymbolGaugeEquiv_iff_multiBlockLSymbolGaugeEquiv_of_isUnitary
      hU₀ hU₁ hH₀).trans (multiBlockLSymbolGaugeEquiv_iff_actionLMatrixGaugeEquiv ..))

end HaarProofs

end MPSTensor.MPOSymmetry
