/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.Fusion.FusionRing
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionMultiBlockCoproduct

/-!
# Multi-block Haar cointegral and automatic unitary gauge upgrade

Constructs the Hopf-free Haar cointegral for `MultiBlockCoupledPentagon F` via the automatic
positive NIM-rep eigenvector `v_t = ∑_{c,x} d_c M_{c,x}^t`, 6-step Kadison–Schwarz for unitary `L`,
`GL`-invariance, relative closedness in `MultiBlockCoupledPentagonLocus`, and the unitary gauge
upgrade. Source: GLM23, `arXiv:2203.12563v3`, §3 (lines 517–605); ENO05, Thm. 2.28.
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
def fusionGlobalDimSq (Nf : Fin r → Fin r → Fin r → ℕ) : ℝ := ∑ c, (perronFrobeniusDim Nf c) ^ 2
/-- Automatic positive NIM-rep eigenvector `v_t = ∑_{c, x} d_c M_{c, x}^t`. -/
def multiBlockNimVec (Nf : Fin r → Fin r → Fin r → ℕ) (M : Fin r → Fin s → Fin s → ℕ) (t : Fin s) :
    ℝ := ∑ c, ∑ x, perronFrobeniusDim Nf c * (M c x t : ℝ)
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
    ℂ := ∑ f, ∑ x, (multiBlockWeight Nf M f x z : ℂ) * ∑ l : Fin (M f x z), X f x ⟨z, l⟩ ⟨z, l⟩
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
/-- Block-diagonal scalar element `⊕_z (c_z • I)` in `MultiBlockExtAlg M`. -/
def multiBlockDiagScalar (c : Fin s → ℂ) : MultiBlockExtAlg M :=
  fun _ _ p q ↦ if hz : p.1 = q.1 then if p.2 = hz ▸ q.2 then c p.1 else 0 else 0
/-- A multi-block `L`-symbol family is unitary when every matrix `L^{a,b}_{x,y}` is unitary. -/
def IsUnitaryMultiBlockLSymbol (L : MultiBlockLSymbols Nf M) : Prop :=
  ∀ (a b : Fin r) (x y : Fin s), (L a b x y)ᴴ *ₘ L a b x y = 1 ∧ L a b x y *ₘ (L a b x y)ᴴ = 1
/-- A multi-block `L`-symbol family is unitarizable when gauge-equivalent to a unitary one. -/
def IsUnitarizableMultiBlockLSymbol (L : MultiBlockLSymbols Nf M) : Prop :=
  ∃ L₀ : MultiBlockLSymbols Nf M, IsUnitaryMultiBlockLSymbol L₀ ∧ MultiBlockLSymbolGaugeEquiv L L₀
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

private theorem sum_single_mb {α : Type*} [Fintype α] (a : α) (f : α → ℂ)
    (h : ∀ b, b ≠ a → f b = 0) : (∑ b, f b) = f a :=
  Finset.sum_eq_single a (fun b _ hb ↦ h b hb) (by simp)
private theorem sum_eq_zero_mb {α : Type*} [Fintype α] {f : α → ℝ}
    (h : ∑ a, f a = 0) (hf : ∀ a, 0 ≤ f a) (a : α) : f a = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hf x).mp h a (Finset.mem_univ a)
private theorem sum4_swap_mb {α₁ α₂ β₁ β₂ : Type*} [Fintype α₁] [Fintype α₂]
    [Fintype β₁] [Fintype β₂] (f : α₁ → α₂ → β₁ → β₂ → ℂ) :
    (∑ a₁, ∑ a₂, ∑ b₁, ∑ b₂, f a₁ a₂ b₁ b₂) = ∑ b₁, ∑ b₂, ∑ a₁, ∑ a₂, f a₁ a₂ b₁ b₂ :=
  (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans (Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans
      Finset.sum_comm))
private theorem sum_pull_dep4_mb {κ α : Type*} {β γ δ : α → Type*}
    [Fintype κ] [Fintype α] [∀ a, Fintype (β a)] [∀ a, Fintype (γ a)] [∀ a, Fintype (δ a)]
    (f : κ → (a : α) → β a → γ a → δ a → ℂ) :
    (∑ k, ∑ a, ∑ b, ∑ c, ∑ d, f k a b c d) = ∑ a, ∑ b, ∑ c, ∑ d, ∑ k, f k a b c d :=
  Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)))

/-- Any two-sided inverse of `L : MultiBlockLSymbols Nf M` is unique. -/
theorem multiBlockLSymbolInv_unique {L : MultiBlockLSymbols Nf M}
    {K₁ K₂ : MultiBlockLSymbolInv Nf M} (hLK₁ : ∀ a b x y, L a b x y *ₘ K₁ a b x y = 1)
    (hK₂L : ∀ a b x y, K₂ a b x y *ₘ L a b x y = 1) : K₁ = K₂ := funext fun a ↦ funext fun b ↦
  funext fun x ↦ funext fun y ↦ by
    rw [← Matrix.one_mul (K₁ a b x y), ← hK₂L a b x y, Matrix.mul_assoc, hLK₁, Matrix.mul_one]
/-- Every unitary multi-block `L`-symbol is invertible. -/
theorem isInvertibleMultiBlockLSymbol_of_isUnitary {L : MultiBlockLSymbols Nf M}
    (hU : IsUnitaryMultiBlockLSymbol L) : IsInvertibleMultiBlockLSymbol L :=
  fun a b x y ↦ ⟨(L a b x y)ᴴ, (hU a b x y).2, (hU a b x y).1⟩
/-- If `HasMultiBlockHaarCointegral L`, the cointegral identity holds for every inverse `K`. -/
theorem HasMultiBlockHaarCointegral.partialTraceRight_coprod {L : MultiBlockLSymbols Nf M}
    (hH : HasMultiBlockHaarCointegral L) {K : MultiBlockLSymbolInv Nf M}
    (hLK : ∀ a b x y, L a b x y *ₘ K a b x y = 1) (X : MultiBlockExtAlg M) :
    multiBlockPartialTraceRight Nf (multiBlockExtCoprod L K X) =
      multiBlockDiagScalar (fun z ↦ multiBlockBlockTrace Nf z X) := by
  obtain ⟨_, K₀, _, hK₀L, hEq⟩ := hH; rw [multiBlockLSymbolInv_unique hLK hK₀L]; exact hEq X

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

theorem multiBlockBlockTrace_one {e : Fin r} {dual : Fin r → Fin r}
    (hN : IsFusionRing Nf e dual) (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {L : MultiBlockLSymbols Nf M} (hInv : IsInvertibleMultiBlockLSymbol L) (t : Fin s) :
    multiBlockBlockTrace Nf (M := M) t 1 = 1 := by
  have hcast : ((∑ c, ∑ x, multiBlockWeight Nf M c x t * (M c x t : ℝ) : ℝ) : ℂ) = 1 := by
    exact_mod_cast sum_multiBlockWeight_mul_eq_one hN hMe hInv t
  simpa only [multiBlockBlockTrace, Pi.one_apply, Matrix.one_apply_eq, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_natCast] using hcast
theorem multiBlockBlockTrace_partialTraceRight (z : Fin s) (P : MultiBlockExtPairAlg M) :
    multiBlockBlockTrace Nf z (multiBlockPartialTraceRight Nf P) =
      multiBlockPairBlockTrace Nf z P := by
  simp only [multiBlockBlockTrace, multiBlockPartialTraceRight, multiBlockPairBlockTrace]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ congrArg _
    (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm)))
theorem multiBlockGlobalState_partialTraceRight (P : MultiBlockExtPairAlg M) :
    multiBlockGlobalState Nf (multiBlockPartialTraceRight Nf P) =
      multiBlockPairGlobalState Nf P := by
  simp only [multiBlockGlobalState, multiBlockPairGlobalState,
    multiBlockBlockTrace_partialTraceRight]

/-- **Coproduct invariance of every block trace:** `τ^{(2)}_z(Δ^{ext}_{L,K}(X)) = τ_z(X)`. -/
theorem multiBlockPairBlockTrace_coprod {e : Fin r} {dual : Fin r → Fin r}
    (hN : IsFusionRing Nf e dual) (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {L : MultiBlockLSymbols Nf M} {K : MultiBlockLSymbolInv Nf M}
    (hKL : ∀ a b x y, K a b x y *ₘ L a b x y = 1) (z : Fin s) (X : MultiBlockExtAlg M) :
    multiBlockPairBlockTrace Nf z (multiBlockExtCoprod L K X) = multiBlockBlockTrace Nf z X := by
  have hDne := (fusionGlobalDimSq_pos hN).ne'
  have hvne : ∀ w, multiBlockNimVec Nf M w ≠ 0 := fun w ↦ (multiBlockNimVec_pos hN hMe w).ne'
  let C : Fin r → Fin r → Fin s → ℝ := fun b c x ↦
    (perronFrobeniusDim Nf b * perronFrobeniusDim Nf c * multiBlockNimVec Nf M x) /
      ((fusionGlobalDimSq Nf) ^ 2 * multiBlockNimVec Nf M z)
  let Xblk : MultiBlockBlockAlg M := fun f x w l₁ l₂ ↦ X f x ⟨w, l₁⟩ ⟨w, l₂⟩
  have htr : ∀ b c x, (∑ t, ∑ j : Fin (M b t z), ∑ k : Fin (M c x t),
        multiBlockExtCoprod L K X b c x ⟨z, ⟨t, j, k⟩⟩ ⟨z, ⟨t, j, k⟩⟩) =
      ∑ f, (Nf b c f : ℂ) * ∑ l : Fin (M f x z), X f x ⟨z, l⟩ ⟨z, l⟩ := fun b c x ↦ by
    let Q := L b c x z *ₘ multiBlockFusDiag Nf Xblk b c x z *ₘ K b c x z
    have hQ : (∑ t, ∑ j, ∑ k, multiBlockExtCoprod L K X b c x ⟨z, ⟨t, j, k⟩⟩ ⟨z, ⟨t, j, k⟩⟩) =
        (multiBlockFusDiag Nf Xblk b c x z).trace := by
      simp_rw [show ∀ (t : Fin s) (j : Fin (M b t z)) (k : Fin (M c x t)),
          multiBlockExtCoprod L K X b c x ⟨z, ⟨t, j, k⟩⟩ ⟨z, ⟨t, j, k⟩⟩ =
          Q ⟨t, j, k⟩ ⟨t, j, k⟩ from fun t j k ↦ by
        have h := congrFun (congrFun (multiBlockExtCoprod_embed L K Xblk b c x)
          ⟨z, ⟨t, j, k⟩⟩) ⟨z, ⟨t, j, k⟩⟩
        simp only [↓reduceDIte] at h; dsimp only [Q]
        rw [← h, multiBlockExtCoprod_apply, multiBlockExtCoprod_apply]
        simp [multiBlockExtEmbed, Xblk]]
      exact (by simp [Matrix.trace, Matrix.diag, Fintype.sum_sigma, Fintype.sum_prod_type] :
        _ = Q.trace).trans (by dsimp only [Q]; rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc,
          hKL, Matrix.one_mul])
    rw [hQ]; simp only [Matrix.trace, Matrix.diag, multiBlockFusDiag, Xblk, ↓reduceDIte, ↓reduceIte,
      Fintype.sum_sigma, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
  have hddN : ∀ f, (∑ b, ∑ c, perronFrobeniusDim Nf b * perronFrobeniusDim Nf c * (Nf b c f : ℝ)) =
      fusionGlobalDimSq Nf * perronFrobeniusDim Nf f := fun f ↦ by
    simp_rw [show ∀ b, (∑ c, perronFrobeniusDim Nf b * perronFrobeniusDim Nf c * (Nf b c f : ℝ)) =
        (perronFrobeniusDim Nf b) ^ 2 * perronFrobeniusDim Nf f from fun b ↦ by
      have hch := (hN.isFusionCharacter_perronFrobeniusDim.2 (dual b) f).symm
      rw [hN.perronFrobeniusDim_dual] at hch
      have hre : (∑ c, perronFrobeniusDim Nf b * perronFrobeniusDim Nf c * (Nf b c f : ℝ)) =
          perronFrobeniusDim Nf b * ∑ c, (Nf (dual b) f c : ℝ) * perronFrobeniusDim Nf c := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ by
          rw [hN.frobenius_left b c f]; ring
      rw [hre, hch]; ring, ← Finset.sum_mul, fusionGlobalDimSq]
  simp only [multiBlockPairBlockTrace]
  rw [show (∑ b, ∑ t, (multiBlockWeight Nf M b t z : ℂ) * ∑ c, ∑ x,
      (multiBlockWeight Nf M c x t : ℂ) * ∑ j : Fin (M b t z), ∑ k : Fin (M c x t),
        multiBlockExtCoprod L K X b c x ⟨z, ⟨t, j, k⟩⟩ ⟨z, ⟨t, j, k⟩⟩) =
      ∑ b, ∑ c, ∑ x, (C b c x : ℂ) * ∑ t, ∑ j : Fin (M b t z), ∑ k : Fin (M c x t),
        multiBlockExtCoprod L K X b c x ⟨z, ⟨t, j, k⟩⟩ ⟨z, ⟨t, j, k⟩⟩ from
    Finset.sum_congr rfl fun b _ ↦ ((Finset.sum_congr rfl fun t _ ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [← mul_assoc, ← Complex.ofReal_mul, show multiBlockWeight Nf M b t z *
          multiBlockWeight Nf M c x t = C b c x by
          simp only [multiBlockWeight, C]; have ht := hvne t; have hz := hvne z
          field_simp [hDne, ht, hz]]).trans Finset.sum_comm).trans
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
        (Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm))]
  simp_rw [htr, show ∀ b c, (∑ x, (C b c x : ℂ) * ∑ f, (Nf b c f : ℂ) *
      ∑ l : Fin (M f x z), X f x ⟨z, l⟩ ⟨z, l⟩) = ∑ f, ∑ x, ((C b c x * (Nf b c f : ℝ) : ℝ) : ℂ) *
      ∑ l : Fin (M f x z), X f x ⟨z, l⟩ ⟨z, l⟩ from fun _ _ ↦ by
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum .., Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      rw [Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]]
  rw [sum4_swap_mb]; refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  simp_rw [← Finset.sum_mul]; congr 1
  rw [← show (∑ b, ∑ c, C b c x * (Nf b c f : ℝ)) = multiBlockWeight Nf M f x z by
    simp_rw [show ∀ b c, C b c x * (Nf b c f : ℝ) = perronFrobeniusDim Nf b *
      perronFrobeniusDim Nf c * (Nf b c f : ℝ) * multiBlockNimVec Nf M x /
        ((fusionGlobalDimSq Nf) ^ 2 * multiBlockNimVec Nf M z) from fun _ _ ↦ by
      simp only [C]; ring, ← Finset.sum_div, ← Finset.sum_mul, hddN f, multiBlockWeight]
    have hvz := hvne z; field_simp [hDne, hvz]]; simp only [Complex.ofReal_sum]

/-- Faithfulness of `multiBlockPairGlobalState Nf` on `MultiBlockExtPairAlg M`. -/
theorem multiBlockPairGlobalState_faithful {e : Fin r} {dual : Fin r → Fin r}
    (hN : IsFusionRing Nf e dual) (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {P : MultiBlockExtPairAlg M}
    (hzero : multiBlockPairGlobalState Nf (fun b c x ↦ (P b c x)ᴴ * P b c x) = 0) : P = 0 := by
  by_cases hs : s = 0
  · funext b c x; exact Fin.elim0 (hs ▸ x)
  · have hsumv_pos : 0 < ∑ w : Fin s, (multiBlockNimVec Nf M w) ^ 2 :=
      lt_of_lt_of_le (sq_pos_of_pos (multiBlockNimVec_pos hN hMe ⟨0, Nat.pos_of_ne_zero hs⟩))
        (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _))
    have hre := congrArg Complex.re ((mul_eq_zero.mp hzero).resolve_left
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr hsumv_pos.ne')))
    simp only [multiBlockPairBlockTrace, Complex.re_sum, Matrix.mul_apply,
      Matrix.conjTranspose_apply, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.star_def, Complex.conj_mul',
      Complex.zero_re] at hre
    have hnn3 : ∀ z b t c x, 0 ≤ ∑ j : Fin (M b t z), ∑ k : Fin (M c x t),
        ∑ q, ‖P b c x q ⟨z, ⟨t, j, k⟩⟩‖ ^ 2 := fun _ _ _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hnn2 : ∀ z b t, 0 ≤ ∑ c, ∑ x, multiBlockWeight Nf M c x t * ∑ j : Fin (M b t z),
        ∑ k : Fin (M c x t), ∑ q, ‖P b c x q ⟨z, ⟨t, j, k⟩⟩‖ ^ 2 := fun z b t ↦
      Finset.sum_nonneg fun c _ ↦ Finset.sum_nonneg fun x _ ↦
        mul_nonneg (multiBlockWeight_nonneg c x t) (hnn3 z b t c x)
    funext b c x; ext q ⟨z, ⟨t, j, k⟩⟩
    have hz := (mul_eq_zero.mp (sum_eq_zero_mb hre (fun w ↦ mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun b' _ ↦ Finset.sum_nonneg fun t' _ ↦
        mul_nonneg (multiBlockWeight_nonneg b' t' w) (hnn2 w b' t'))) z)).resolve_left
      (sq_pos_of_pos (multiBlockNimVec_pos hN hMe z)).ne'
    have ht := (mul_eq_zero.mp (sum_eq_zero_mb (sum_eq_zero_mb hz (fun b' ↦ Finset.sum_nonneg
      fun t' _ ↦ mul_nonneg (multiBlockWeight_nonneg b' t' z) (hnn2 z b' t')) b)
      (fun t' ↦ mul_nonneg (multiBlockWeight_nonneg b t' z) (hnn2 z b t')) t)).resolve_left
      (multiBlockWeight_pos hN hMe b t z).ne'
    have hx := (mul_eq_zero.mp (sum_eq_zero_mb (sum_eq_zero_mb ht (fun c' ↦ Finset.sum_nonneg
      fun x' _ ↦ mul_nonneg (multiBlockWeight_nonneg c' x' t) (hnn3 z b t c' x')) c)
      (fun x' ↦ mul_nonneg (multiBlockWeight_nonneg c x' t) (hnn3 z b t c x')) x)).resolve_left
      (multiBlockWeight_pos hN hMe c x t).ne'
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (sum_eq_zero_mb (sum_eq_zero_mb (sum_eq_zero_mb hx
      (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) j)
      (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) k) (fun _ ↦ sq_nonneg _) q))

theorem multiBlockTriplePartialTraceRight_coprodLeft (L : MultiBlockLSymbols Nf M)
    (K : MultiBlockLSymbolInv Nf M) (P : MultiBlockExtPairAlg M) :
    multiBlockTriplePartialTraceRight Nf (multiBlockExtCoprodLeft L K P) =
      multiBlockExtCoprod L K (multiBlockPartialTraceRight Nf P) := by
  funext a b x; ext ⟨y, ⟨z, i, j⟩⟩ ⟨y', ⟨z', i', j'⟩⟩
  rw [multiBlockExtCoprod_apply]
  simp only [multiBlockTriplePartialTraceRight, multiBlockExtCoprodLeft,
    multiBlockPartialTraceRight]
  have h1 : ∀ (c : Fin r) (w : Fin s), (multiBlockWeight Nf M c w x : ℂ) * ∑ k : Fin (M c w x),
      ∑ v, ∑ η, ∑ n, ∑ n', L a b x y ⟨z, i, j⟩ ⟨v, n, η⟩ *
        P v c w ⟨y, ⟨x, n, k⟩⟩ ⟨y', ⟨x, n', k⟩⟩ * K a b x y' ⟨v, n', η⟩ ⟨z', i', j'⟩ =
      ∑ v, ∑ η, ∑ n, ∑ n', (multiBlockWeight Nf M c w x : ℂ) * ∑ k : Fin (M c w x),
        L a b x y ⟨z, i, j⟩ ⟨v, n, η⟩ * P v c w ⟨y, ⟨x, n, k⟩⟩ ⟨y', ⟨x, n', k⟩⟩ *
          K a b x y' ⟨v, n', η⟩ ⟨z', i', j'⟩ := fun _ _ ↦ by
    rw [sum_pull_dep4_mb]; simp_rw [Finset.mul_sum]
  simp_rw [h1]; rw [Finset.sum_congr rfl fun _ _ ↦ sum_pull_dep4_mb _, sum_pull_dep4_mb]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      simp_rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem multiBlockPartialTraceRight_triplePartialTraceRight_coprodRight
    {e : Fin r} {dual : Fin r → Fin r}
    (hN : IsFusionRing Nf e dual) (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {L : MultiBlockLSymbols Nf M} {K : MultiBlockLSymbolInv Nf M}
    (hKL : ∀ a b x y, K a b x y *ₘ L a b x y = 1) (P : MultiBlockExtPairAlg M) :
    multiBlockPartialTraceRight Nf
        (multiBlockTriplePartialTraceRight Nf (multiBlockExtCoprodRight L K P)) =
      multiBlockPartialTraceRight Nf P := by
  funext a z; ext ⟨y, i⟩ ⟨y', i'⟩
  let Y : MultiBlockExtAlg M := fun f x p q ↦ if hp : p.1 = z then
    if hq : q.1 = z then P a f x ⟨y, ⟨z, i, hp ▸ p.2⟩⟩ ⟨y', ⟨z, i', hq ▸ q.2⟩⟩ else 0 else 0
  rw [show multiBlockPartialTraceRight Nf
        (multiBlockTriplePartialTraceRight Nf (multiBlockExtCoprodRight L K P))
        a z ⟨y, i⟩ ⟨y', i'⟩ = multiBlockPairBlockTrace Nf z (multiBlockExtCoprod L K Y) by
      rw [← multiBlockBlockTrace_partialTraceRight]
      simp only [multiBlockPartialTraceRight, multiBlockTriplePartialTraceRight,
        multiBlockBlockTrace]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ congrArg _
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by
            rw [multiBlockExtCoprod_apply]; simp [multiBlockExtCoprodRight, Y])),
    multiBlockPairBlockTrace_coprod hN hMe hKL z Y]
  simp [multiBlockBlockTrace, multiBlockPartialTraceRight, Y]

private theorem multiBlockPartialTraceRight_conjTranspose (P : MultiBlockExtPairAlg M)
    (b : Fin r) (t : Fin s) :
    multiBlockPartialTraceRight Nf (fun a c x ↦ (P a c x)ᴴ) b t =
      (multiBlockPartialTraceRight Nf P b t)ᴴ := by
  ext ⟨_, _⟩ ⟨_, _⟩
  simp only [multiBlockPartialTraceRight, Matrix.conjTranspose_apply, star_sum, star_mul',
    Complex.star_def, Complex.conj_ofReal]
private theorem multiBlockPartialTraceRight_mul_leftEmbed (P : MultiBlockExtPairAlg M)
    (Z : MultiBlockExtAlg M) (b : Fin r) (t : Fin s) :
    multiBlockPartialTraceRight Nf (fun a c x ↦ P a c x * multiBlockExtLeftEmbed Z a c x) b t =
      multiBlockPartialTraceRight Nf P b t * Z b t := by
  ext ⟨z₁, j₁⟩ ⟨z₂, j₂⟩
  simp only [multiBlockPartialTraceRight, Matrix.mul_apply, multiBlockExtLeftEmbed,
    Fintype.sum_sigma, Fintype.sum_prod_type]
  simp_rw [show ∀ (c : Fin r) (x : Fin s) (k : Fin (M c x t)),
      (∑ z', ∑ t', ∑ j', ∑ k', P b c x ⟨z₁, ⟨t, j₁, k⟩⟩ ⟨z', ⟨t', j', k'⟩⟩ * if ht : t' = t then
          if k' = ht ▸ k then Z b t' ⟨z', j'⟩ ⟨z₂, ht ▸ j₂⟩ else 0 else 0) =
      ∑ z', ∑ j', P b c x ⟨z₁, ⟨t, j₁, k⟩⟩ ⟨z', ⟨t, j', k⟩⟩ * Z b t ⟨z', j'⟩ ⟨z₂, j₂⟩ from
    fun _ _ k ↦ Finset.sum_congr rfl fun _ _ ↦ by
      rw [sum_single_mb t _ fun _ h ↦ by simp [h]]; simp only [↓reduceDIte]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [sum_single_mb k _ fun _ h ↦ by simp [h]]; simp,
    show ∀ (c : Fin r) (x : Fin s),
      (multiBlockWeight Nf M c x t : ℂ) * ∑ k : Fin (M c x t), ∑ z', ∑ j',
        P b c x ⟨z₁, ⟨t, j₁, k⟩⟩ ⟨z', ⟨t, j', k⟩⟩ * Z b t ⟨z', j'⟩ ⟨z₂, j₂⟩ =
      ∑ z', ∑ j', ((multiBlockWeight Nf M c x t : ℂ) * ∑ k : Fin (M c x t),
        P b c x ⟨z₁, ⟨t, j₁, k⟩⟩ ⟨z', ⟨t, j', k⟩⟩) * Z b t ⟨z', j'⟩ ⟨z₂, j₂⟩ from fun _ _ ↦ by
      rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)]
  refine ((Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm).trans
    (Finset.sum_congr rfl fun _ _ ↦ ((Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans
      Finset.sum_comm).trans (Finset.sum_congr rfl fun _ _ ↦ by simp_rw [← Finset.sum_mul]))
private theorem multiBlockPartialTraceRight_leftEmbed_mul (Z : MultiBlockExtAlg M)
    (P : MultiBlockExtPairAlg M) (b : Fin r) (t : Fin s) :
    multiBlockPartialTraceRight Nf (fun a c x ↦ multiBlockExtLeftEmbed Z a c x * P a c x) b t =
      Z b t * multiBlockPartialTraceRight Nf P b t := by
  have h := congrArg Matrix.conjTranspose (multiBlockPartialTraceRight_mul_leftEmbed (Nf := Nf)
    (fun a c x ↦ (P a c x)ᴴ) (fun f u ↦ (Z f u)ᴴ) b t)
  rw [multiBlockPartialTraceRight_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose] at h
  refine (show (multiBlockPartialTraceRight Nf (fun a c x ↦ (P a c x)ᴴ *
      multiBlockExtLeftEmbed (fun f u ↦ (Z f u)ᴴ) a c x) b t)ᴴ = _ by
    rw [← multiBlockPartialTraceRight_conjTranspose]; congr 1; funext a c x
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      multiBlockExtLeftEmbed_conjTranspose, Matrix.conjTranspose_conjTranspose]).symm.trans h
private theorem multiBlockPartialTraceRight_leftEmbed
    (h1 : ∀ t : Fin s, multiBlockBlockTrace Nf (M := M) t 1 = 1) (Z : MultiBlockExtAlg M) :
    multiBlockPartialTraceRight Nf (multiBlockExtLeftEmbed Z) = Z := by
  funext b t; ext ⟨z₁, j₁⟩ ⟨z₂, j₂⟩
  have hnorm : (∑ c, ∑ x, (multiBlockWeight Nf M c x t : ℂ) * (M c x t : ℂ)) = 1 := by
    simpa only [multiBlockBlockTrace, Pi.one_apply, Matrix.one_apply_eq, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using h1 t
  simp only [multiBlockPartialTraceRight, multiBlockExtLeftEmbed, ↓reduceDIte, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [← mul_assoc, ← Finset.sum_mul, hnorm, one_mul]
private theorem kadisonSchwarz_diff_zero_mb {e : Fin r} {dual : Fin r → Fin r}
    (hN : IsFusionRing Nf e dual) (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {L : MultiBlockLSymbols Nf M} (hU : IsUnitaryMultiBlockLSymbol L) {Z : MultiBlockExtAlg M}
    (hPZ : multiBlockPartialTraceRight Nf
      (multiBlockExtCoprod L (fun a b x y ↦ (L a b x y)ᴴ) Z) = Z) :
    multiBlockExtCoprod L (fun a b x y ↦ (L a b x y)ᴴ) Z = multiBlockExtLeftEmbed Z := by
  let K : MultiBlockLSymbolInv Nf M := fun a b x y ↦ (L a b x y)ᴴ
  have hKL : ∀ a b x y, K a b x y *ₘ L a b x y = 1 := fun a b x y ↦ (hU a b x y).1
  have htr1 := multiBlockBlockTrace_one hN hMe (isInvertibleMultiBlockLSymbol_of_isUnitary hU)
  let Zh : MultiBlockExtAlg M := fun f u ↦ (Z f u)ᴴ
  let C := multiBlockExtCoprod L K Z; let E := multiBlockExtLeftEmbed Z
  have hPZh : multiBlockPartialTraceRight Nf (multiBlockExtCoprod L K Zh) = Zh := funext fun b ↦
    funext fun t ↦ (congrArg (fun Q ↦ multiBlockPartialTraceRight Nf Q b t)
      (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ multiBlockExtCoprod_conjTranspose ..)).trans
      ((multiBlockPartialTraceRight_conjTranspose ..).trans (by rw [hPZ]))
  let T1 := multiBlockExtCoprod L K (Zh * Z)
  let T2 : MultiBlockExtPairAlg M := fun b c x ↦ multiBlockExtCoprod L K Zh b c x * E b c x
  let T3 : MultiBlockExtPairAlg M := fun b c x ↦ multiBlockExtLeftEmbed Zh b c x * C b c x
  let T4 := multiBlockExtLeftEmbed (Zh * Z)
  have hDexp : ∀ b c x, (C b c x - E b c x)ᴴ * (C b c x - E b c x) =
      T1 b c x - T2 b c x - T3 b c x + T4 b c x := fun b c x ↦ by
    simp only [C, E, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]
    rw [← multiBlockExtCoprod_conjTranspose L Z b c x,
      ← multiBlockExtLeftEmbed_conjTranspose Z b c x,
      ← multiBlockExtCoprod_mul hKL, ← multiBlockExtLeftEmbed_mul]
    ext p q; simp only [T1, T2, T3, T4, K, Zh, C, E, Matrix.add_apply, Matrix.sub_apply]; ring
  have hD_norm : multiBlockPairGlobalState Nf
      (fun b c x ↦ (C b c x - E b c x)ᴴ * (C b c x - E b c x)) = 0 := by
    let g := multiBlockGlobalState Nf (Zh * Z)
    have h1 : multiBlockPairGlobalState Nf T1 = g := by
      simp only [g, T1, multiBlockPairGlobalState, multiBlockGlobalState,
        multiBlockPairBlockTrace_coprod hN hMe hKL]
    have h2 : multiBlockPairGlobalState Nf T2 = g := by
      rw [← multiBlockGlobalState_partialTraceRight]; congr 1; funext b t
      rw [multiBlockPartialTraceRight_mul_leftEmbed, congrFun (congrFun hPZh b) t]; rfl
    have h3 : multiBlockPairGlobalState Nf T3 = g := by
      rw [← multiBlockGlobalState_partialTraceRight]; congr 1; funext b t
      rw [multiBlockPartialTraceRight_leftEmbed_mul, congrFun (congrFun hPZ b) t]; rfl
    have h4 : multiBlockPairGlobalState Nf T4 = g := by
      rw [← multiBlockGlobalState_partialTraceRight, multiBlockPartialTraceRight_leftEmbed htr1]
    rw [show multiBlockPairGlobalState Nf (fun b c x ↦ (C b c x - E b c x)ᴴ * (C b c x - E b c x))
        = multiBlockPairGlobalState Nf T1 - multiBlockPairGlobalState Nf T2 -
          multiBlockPairGlobalState Nf T3 + multiBlockPairGlobalState Nf T4 by
        simp only [multiBlockPairGlobalState, multiBlockPairBlockTrace, hDexp, Matrix.add_apply,
          Matrix.sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, mul_sub],
      h1, h2, h3, h4]; ring
  have h0 := multiBlockPairGlobalState_faithful hN hMe hD_norm
  funext b c x; exact sub_eq_zero.mp (congrFun (congrFun (congrFun h0 b) c) x)

/-- **6-step Kadison–Schwarz Haar cointegral for unitary multi-block `L`.** -/
theorem hasMultiBlockHaarCointegral_of_isUnitary {e : Fin r} {dual : Fin r → Fin r}
    (hN : IsFusionRing Nf e dual) (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} {L : MultiBlockLSymbols Nf M}
    (hPent : MultiBlockCoupledPentagon F L) (hU : IsUnitaryMultiBlockLSymbol L) :
    HasMultiBlockHaarCointegral L := by
  let K : MultiBlockLSymbolInv Nf M := fun a b x y ↦ (L a b x y)ᴴ
  have hLK : ∀ a b x y, L a b x y *ₘ K a b x y = 1 := fun a b x y ↦ (hU a b x y).2
  have hKL : ∀ a b x y, K a b x y *ₘ L a b x y = 1 := fun a b x y ↦ (hU a b x y).1
  have htr1 := multiBlockBlockTrace_one hN hMe (isInvertibleMultiBlockLSymbol_of_isUnitary hU)
  refine ⟨htr1, K, hLK, hKL, fun X ↦ ?_⟩
  let Z := multiBlockPartialTraceRight Nf (multiBlockExtCoprod L K X)
  have hPZ : multiBlockPartialTraceRight Nf (multiBlockExtCoprod L K Z) = Z := by
    have hco := congrArg (multiBlockPartialTraceRight Nf ∘ multiBlockTriplePartialTraceRight Nf)
      (multiBlockExtCoprod_coassoc hLK hKL hPent X)
    rwa [Function.comp_apply, Function.comp_apply, multiBlockTriplePartialTraceRight_coprodLeft,
      multiBlockPartialTraceRight_triplePartialTraceRight_coprodRight hN hMe hKL] at hco
  have hDZ := kadisonSchwarz_diff_zero_mb hN hMe hU hPZ
  obtain ⟨lam, hlam_ne, hcounit⟩ :=
    multiBlockExtCoprod_counit_left hN.isFusionUnit hMe hLK hKL hPent
  let ie : ∀ z : Fin s, Fin (M e z z) := fun z ↦ ⟨0, by rw [hMe]; simp⟩
  let c₀ : Fin s → ℂ := fun z ↦ Z e z ⟨z, ie z⟩ ⟨z, ie z⟩
  have hZ_scalar : Z = multiBlockDiagScalar c₀ := by
    funext c x; ext ⟨z, k⟩ ⟨z', k'⟩
    have hc := hcounit Z c x z z' (ie z) (ie z') k k'
    rw [hDZ] at hc; simp only [multiBlockExtLeftEmbed, multiBlockDiagScalar] at hc ⊢
    by_cases hz : z = z'
    · subst hz; rw [mul_inv_cancel₀ (hlam_ne z), one_mul] at hc; simpa [c₀] using hc.symm
    · simp only [hz, ↓reduceDIte] at hc ⊢
      exact (mul_eq_zero.mp hc.symm).resolve_left
        (mul_ne_zero (hlam_ne z) (inv_ne_zero (hlam_ne z')))
  refine hZ_scalar.trans (congrArg multiBlockDiagScalar (funext fun z ↦ ?_))
  have h1 : multiBlockBlockTrace Nf z Z = c₀ z := by
    rw [hZ_scalar, ← mul_one (c₀ z), ← htr1 z]; simp only [multiBlockBlockTrace,
      multiBlockDiagScalar, Pi.one_apply, Matrix.one_apply_eq, ↓reduceDIte, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  exact h1.symm.trans ((multiBlockBlockTrace_partialTraceRight z _).trans
    (multiBlockPairBlockTrace_coprod hN hMe hKL z X))

/-! ### `GL`-invariance, relative closedness, and automatic unitary gauge upgrade -/

private theorem partialTraceRight_conj_extSeqGauge (G : ∀ a x y, GL (Fin (M a x y)) ℂ)
    (P : MultiBlockExtPairAlg M) (b : Fin r) (t : Fin s) :
    let GM : MultiBlockBlockAlg M := fun d u v ↦ (G d u v).val
    let Gi : MultiBlockBlockAlg M := fun d u v ↦ ((G d u v)⁻¹).val
    multiBlockPartialTraceRight Nf (fun a c x ↦
        multiBlockExtSeqGauge GM GM a c x * P a c x * multiBlockExtSeqGauge Gi Gi a c x) b t =
      multiBlockExtEmbed GM b t * multiBlockPartialTraceRight Nf P b t *
        multiBlockExtEmbed Gi b t := by
  intro GM Gi
  have hcyc : ∀ (c : Fin r) (x z₁ z₂ : Fin s) (j₁ : Fin (M b t z₁)) (j₂ : Fin (M b t z₂)),
      (∑ k : Fin (M c x t), (multiBlockExtSeqGauge GM GM b c x * P b c x *
          multiBlockExtSeqGauge Gi Gi b c x) ⟨z₁, ⟨t, j₁, k⟩⟩ ⟨z₂, ⟨t, j₂, k⟩⟩) =
      ∑ p, ∑ q, GM b t z₁ j₁ p * (∑ k : Fin (M c x t), P b c x ⟨z₁, ⟨t, p, k⟩⟩ ⟨z₂, ⟨t, q, k⟩⟩) *
        Gi b t z₂ q j₂ := fun c x z₁ z₂ j₁ j₂ ↦ by
    have hentry : ∀ k : Fin (M c x t), (multiBlockExtSeqGauge GM GM b c x * P b c x *
          multiBlockExtSeqGauge Gi Gi b c x) ⟨z₁, ⟨t, j₁, k⟩⟩ ⟨z₂, ⟨t, j₂, k⟩⟩ =
        ∑ p, ∑ q, GM b t z₁ j₁ p * (∑ r₁, ∑ r₂, GM c x t k r₁ *
          P b c x ⟨z₁, ⟨t, p, r₁⟩⟩ ⟨z₂, ⟨t, q, r₂⟩⟩ * Gi c x t r₂ k) * Gi b t z₂ q j₂ := fun k ↦ by
      have hleft : ∀ q, (multiBlockExtSeqGauge GM GM b c x *ₘ P b c x) ⟨z₁, ⟨t, j₁, k⟩⟩ q =
            ∑ p, ∑ r₁, GM b t z₁ j₁ p * GM c x t k r₁ * P b c x ⟨z₁, ⟨t, p, r₁⟩⟩ q := fun q ↦ by
        rw [Matrix.mul_apply, Fintype.sum_sigma, sum_single_mb z₁ _ fun _ h ↦ Finset.sum_eq_zero
            fun _ _ ↦ by simp [multiBlockExtSeqGauge, Ne.symm h],
          Fintype.sum_sigma, sum_single_mb t _ fun _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by
            simp [multiBlockExtSeqGauge, multiBlockSeqGauge, Ne.symm h]]
        simp only [multiBlockExtSeqGauge, multiBlockSeqGauge, ↓reduceDIte, Fintype.sum_prod_type]
      rw [Matrix.mul_apply, Fintype.sum_sigma, sum_single_mb z₂ _ fun _ h ↦ Finset.sum_eq_zero
          fun _ _ ↦ by simp [multiBlockExtSeqGauge, h],
        Fintype.sum_sigma, sum_single_mb t _ fun _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by
          simp [multiBlockExtSeqGauge, multiBlockSeqGauge, h]]
      simp only [multiBlockExtSeqGauge, multiBlockSeqGauge, ↓reduceDIte, Fintype.sum_prod_type,
        hleft, Finset.sum_mul, Finset.mul_sum]
      exact (sum4_swap_mb _).trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring))
    simp_rw [hentry]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    let B : Matrix (Fin (M c x t)) _ ℂ := fun r₁ r₂ ↦ P b c x ⟨z₁, ⟨t, p, r₁⟩⟩ ⟨z₂, ⟨t, q, r₂⟩⟩
    have h1 : (GM c x t * B * Gi c x t).trace = B.trace := by
      rw [Matrix.trace_mul_cycle, Units.inv_mul (G c x t), Matrix.one_mul]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul] at h1
    rw [← (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans h1, Finset.mul_sum, Finset.sum_mul]
  ext ⟨z₁, j₁⟩ ⟨z₂, j₂⟩
  conv_lhs => simp only [multiBlockPartialTraceRight, hcyc]
  simp only [Matrix.mul_apply, multiBlockExtEmbed, multiBlockPartialTraceRight, Fintype.sum_sigma]
  rw [sum_single_mb z₂ _ fun _ h ↦ by simp [h]]; simp only [↓reduceDIte]
  simp_rw [show ∀ q : Fin (M b t z₂),
      (∑ z', ∑ p, (if hz : z₁ = z' then GM b t z₁ j₁ (hz ▸ p) else 0) * ∑ c, ∑ x,
        (multiBlockWeight Nf M c x t : ℂ) * ∑ k, P b c x ⟨z', ⟨t, p, k⟩⟩ ⟨z₂, ⟨t, q, k⟩⟩) *
        Gi b t z₂ q j₂ = ∑ p, ∑ c, ∑ x, GM b t z₁ j₁ p * ((multiBlockWeight Nf M c x t : ℂ) *
        ∑ k, P b c x ⟨z₁, ⟨t, p, k⟩⟩ ⟨z₂, ⟨t, q, k⟩⟩) * Gi b t z₂ q j₂ from fun _ ↦ by
    rw [sum_single_mb z₁ _ fun _ h ↦ by simp [Ne.symm h]]; simp only [↓reduceDIte, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp_rw [Finset.mul_sum, Finset.sum_mul]]
  refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_).trans (sum4_swap_mb _)
  rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **`GL`-invariance of `HasMultiBlockHaarCointegral`.** -/
theorem hasMultiBlockHaarCointegral_regauge (G : ∀ a x y, GL (Fin (M a x y)) ℂ)
    {L : MultiBlockLSymbols Nf M} (hH : HasMultiBlockHaarCointegral L) :
    HasMultiBlockHaarCointegral (regaugeMultiBlockLSymbols G L) := by
  obtain ⟨htr1, K, hLK, hKL, hHaar⟩ := hH
  let GM : MultiBlockBlockAlg M := fun d u v ↦ (G d u v).val
  let Gi : MultiBlockBlockAlg M := fun d u v ↦ ((G d u v)⁻¹).val
  let K' : MultiBlockLSymbolInv Nf M := fun a b x y ↦
    multiBlockFusDiag Nf GM a b x y *ₘ K a b x y *ₘ multiBlockSeqGauge Gi Gi a b x y
  have hGGi : GM * Gi = 1 := funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ Units.mul_inv _
  have hGiG : Gi * GM = 1 := funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ Units.inv_mul _
  refine ⟨htr1, K', fun a b x y ↦ ?_, fun a b x y ↦ ?_, fun X ↦ ?_⟩
  · dsimp only [K']; rw [regaugeMultiBlockLSymbols_eq_gauge_mul_diag]
    calc _ = multiBlockSeqGauge GM GM a b x y *ₘ (L a b x y *ₘ ((multiBlockFusDiag Nf Gi a b x y
          *ₘ multiBlockFusDiag Nf GM a b x y) *ₘ K a b x y)) *ₘ multiBlockSeqGauge Gi Gi a b x y :=
          by simp only [Matrix.mul_assoc]; rfl
      _ = 1 := by rw [← multiBlockFusDiag_mul, hGiG, multiBlockFusDiag_one, Matrix.one_mul,
          hLK, Matrix.mul_one, multiBlockSeqGauge_mul, hGGi, multiBlockSeqGauge_one]
  · dsimp only [K']; rw [regaugeMultiBlockLSymbols_eq_gauge_mul_diag]
    calc _ = multiBlockFusDiag Nf GM a b x y *ₘ (K a b x y *ₘ ((multiBlockSeqGauge Gi Gi a b x y
          *ₘ multiBlockSeqGauge GM GM a b x y) *ₘ L a b x y)) *ₘ multiBlockFusDiag Nf Gi a b x y :=
          by simp only [Matrix.mul_assoc]; rfl
      _ = 1 := by rw [multiBlockSeqGauge_mul, hGiG, multiBlockSeqGauge_one, Matrix.one_mul,
          hKL, Matrix.mul_one, ← multiBlockFusDiag_mul, hGGi, multiBlockFusDiag_one]
  · let Y : MultiBlockExtAlg M := multiBlockExtEmbed Gi * X * multiBlockExtEmbed GM
    have hcop : multiBlockExtCoprod (regaugeMultiBlockLSymbols G L) K' X = fun b c x ↦
        multiBlockExtSeqGauge GM GM b c x * multiBlockExtCoprod L K Y b c x *
          multiBlockExtSeqGauge Gi Gi b c x := funext fun b ↦ funext fun c ↦ funext fun x ↦ by
      dsimp only [multiBlockExtCoprod, K']
      rw [multiBlockExtL_regauge G L b c x, multiBlockExtK_regauge G K b c x,
        show multiBlockExtFusDiag Nf Y b c x = multiBlockExtFusDiag Nf (multiBlockExtEmbed Gi) b c x
          * multiBlockExtFusDiag Nf X b c x * multiBlockExtFusDiag Nf (multiBlockExtEmbed GM) b c x
          by dsimp only [Y]; rw [multiBlockExtFusDiag_mul, multiBlockExtFusDiag_mul]]
      simp only [Matrix.mul_assoc]; rfl
    have hτY : ∀ z, multiBlockBlockTrace Nf z Y = multiBlockBlockTrace Nf z X := fun z ↦
      Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun x _ ↦ congrArg _ (by
        let B : Matrix (Fin (M f x z)) _ ℂ := fun l₁ l₂ ↦ X f x ⟨z, l₁⟩ ⟨z, l₂⟩
        have htrB : (Gi f x z * B * GM f x z).trace = B.trace := by
          rw [Matrix.trace_mul_cycle, Units.mul_inv (G f x z), Matrix.one_mul]
        simpa only [Matrix.trace, Matrix.diag, show ∀ l, Y f x ⟨z, l⟩ ⟨z, l⟩ =
            (Gi f x z * B * GM f x z) l l from fun l ↦ by
          simp only [Y, Pi.mul_apply, Matrix.mul_apply, multiBlockExtEmbed, Fintype.sum_sigma]
          rw [sum_single_mb z _ fun _ h ↦ by simp [h]]; simp only [↓reduceDIte]
          exact Finset.sum_congr rfl fun _ _ ↦ congrArg (· * _) (by
            rw [sum_single_mb z _ fun _ h ↦ by simp [Ne.symm h]]; simp [B])] using htrB)
    funext b t; rw [hcop, partialTraceRight_conj_extSeqGauge, hHaar Y]; ext ⟨z₁, j₁⟩ ⟨z₂, j₂⟩
    simp only [Matrix.mul_apply, multiBlockExtEmbed, multiBlockDiagScalar, Fintype.sum_sigma]
    rw [sum_single_mb z₂ _ fun _ h ↦ by simp [h]]; simp only [↓reduceDIte]
    by_cases hz : z₁ = z₂
    · subst hz; simp only [↓reduceDIte, hτY]
      rw [show (∑ p, (∑ z', ∑ q, (if h : z₁ = z' then GM b t z₁ j₁ (h ▸ q) else 0) *
          if h' : z' = z₁ then if q = h' ▸ p then multiBlockBlockTrace Nf z' X else 0 else 0) *
          Gi b t z₁ p j₂) = multiBlockBlockTrace Nf z₁ X * (GM b t z₁ * Gi b t z₁) j₁ j₂ by
        rw [Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by
          rw [sum_single_mb z₁ _ fun _ h ↦ by simp [Ne.symm h]]; simp only [↓reduceDIte]
          rw [sum_single_mb p _ fun _ h ↦ by simp [h]]; simp only [↓reduceIte]; ring,
        Units.mul_inv (G b t z₁), Matrix.one_apply]; by_cases hj : j₁ = j₂ <;> simp [hj]
    · simp only [hz, ↓reduceDIte]; exact Finset.sum_eq_zero fun _ _ ↦ mul_eq_zero_of_left
        (by rw [sum_single_mb z₁ _ fun _ h ↦ by simp [Ne.symm h]]; simp [hz]) _

/-- `MultiBlockHaarCoupledPentagonLocus F` is `GL`-invariant under `regaugeMultiBlockLSymbols`. -/
theorem multiBlockHaarCoupledPentagon_regauge_invariant (F : FusionFSymbols Nf)
    (G : ∀ a x y, GL (Fin (M a x y)) ℂ) {L : MultiBlockLSymbols Nf M}
    (hL : L ∈ MultiBlockHaarCoupledPentagonLocus F) :
    regaugeMultiBlockLSymbols G L ∈ MultiBlockHaarCoupledPentagonLocus F :=
  ⟨multiBlockCoupledPentagon_regauge_invariant F G L hL.1,
    hasMultiBlockHaarCointegral_regauge G hL.2⟩
/-- Every unitarizable solution of `MultiBlockCoupledPentagon F` satisfies
`HasMultiBlockHaarCointegral L`. -/
theorem hasMultiBlockHaarCointegral_of_isUnitarizable {e : Fin r} {dual : Fin r → Fin r}
    (hN : IsFusionRing Nf e dual) (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} {L : MultiBlockLSymbols Nf M}
    (hPent : MultiBlockCoupledPentagon F L) (hUnit : IsUnitarizableMultiBlockLSymbol L) :
    HasMultiBlockHaarCointegral L := by
  obtain ⟨L₀, hU₀, G, rfl⟩ := hUnit
  have hPent₀ : MultiBlockCoupledPentagon F L₀ := by
    have h1 := multiBlockCoupledPentagon_regauge F (fun a x y ↦ (G a x y)⁻¹) hPent
    rwa [regaugeMultiBlockLSymbols_mul, show (fun a x y ↦ (G a x y)⁻¹ * G a x y) = fun _ _ _ ↦ 1
      from funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ inv_mul_cancel _,
      regaugeMultiBlockLSymbols_one] at h1
  exact hasMultiBlockHaarCointegral_regauge G
    (hasMultiBlockHaarCointegral_of_isUnitary hN hMe hPent₀ hU₀)
private theorem contAt_sum_mb {α ι : Type*} [TopologicalSpace α] {t : Finset ι} {f : ι → α → ℂ}
    {x : α} (hf : ∀ i ∈ t, ContinuousAt (f i) x) : ContinuousAt (fun y ↦ ∑ i ∈ t, f i y) x := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- **Relative closedness of `MultiBlockHaarCoupledPentagonLocus F`.** -/
theorem closure_multiBlockHaarCoupledPentagonLocus_inter_coupledPentagon
    (M : Fin r → Fin s → Fin s → ℕ) (F : FusionFSymbols Nf) :
    closure (MultiBlockHaarCoupledPentagonLocus (M := M) F) ∩
        MultiBlockCoupledPentagonLocus (M := M) F ⊆
      MultiBlockHaarCoupledPentagonLocus (M := M) F := by
  rintro L ⟨hCl, hPentL⟩; refine ⟨hPentL, ?_⟩
  let S := MultiBlockHaarCoupledPentagonLocus (M := M) F
  have hne : (𝓝[S] L).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hCl
  have htr1 : ∀ t : Fin s, multiBlockBlockTrace Nf (M := M) t 1 = 1 :=
    let ⟨_, _, hL₀⟩ := (mem_closure_iff.mp hCl) Set.univ isOpen_univ (Set.mem_univ L); hL₀.2.1
  choose K hLK hKL using hPentL.1
  let eqv := fun a b x y ↦ Fintype.equivOfCardEq (show Fintype.card
      (FusionActionMultiplicity Nf M a b x y) =
      Fintype.card (SequentialActionMultiplicity M a b x y) by
    simpa only [FusionActionMultiplicity, SequentialActionMultiplicity, Fintype.card_sigma,
      Fintype.card_prod, Fintype.card_fin] using
      card_multiBlockFusionAction_eq_seq_of_isInvertible hPentL.1 a b x y)
  let toSq : ∀ a b x y, Matrix (SequentialActionMultiplicity M a b x y)
      (FusionActionMultiplicity Nf M a b x y) ℂ → Matrix (SequentialActionMultiplicity M a b x y)
      (SequentialActionMultiplicity M a b x y) ℂ := fun a b x y A p q ↦ A p ((eqv a b x y).symm q)
  let toSqInv : ∀ a b x y, Matrix (FusionActionMultiplicity Nf M a b x y)
      (SequentialActionMultiplicity M a b x y) ℂ → Matrix (SequentialActionMultiplicity M a b x y)
      (SequentialActionMultiplicity M a b x y) ℂ := fun a b x y B p q ↦ B ((eqv a b x y).symm p) q
  let Kfun : MultiBlockLSymbols Nf M → MultiBlockLSymbolInv Nf M :=
    fun L' a b x y p q ↦ (toSq a b x y (L' a b x y))⁻¹ (eqv a b x y p) q
  have hsq_mul : ∀ (L' : MultiBlockLSymbols Nf M) (K' : MultiBlockLSymbolInv Nf M) a b x y,
      L' a b x y *ₘ K' a b x y = 1 →
      toSq a b x y (L' a b x y) * toSqInv a b x y (K' a b x y) = 1 := fun L' K' a b x y hmul ↦
    (by ext p q; exact (eqv a b x y).symm.sum_comp (fun u ↦ L' a b x y p u * K' a b x y u q) :
      _ = L' a b x y *ₘ K' a b x y).trans hmul
  have hEntry : ∀ a b x y p q, Continuous (fun L' : MultiBlockLSymbols Nf M ↦ L' a b x y p q) :=
    fun _ _ _ _ _ _ ↦ by fun_prop
  have hKfun_eq : ∀ (L' : MultiBlockLSymbols Nf M) (K' : MultiBlockLSymbolInv Nf M),
      (∀ a b x y, L' a b x y *ₘ K' a b x y = 1) → Kfun L' = K' := fun L' K' hmul ↦ by
    funext a b x y; ext p q
    simp [Kfun, toSqInv, Matrix.inv_eq_right_inv (hsq_mul L' K' a b x y (hmul a b x y))]
  have hKfun_cont : ∀ a b x y p q,
      ContinuousAt (fun L' : MultiBlockLSymbols Nf M ↦ Kfun L' a b x y p q) L := by
    intro a b x y p q
    have htoSq : Continuous (fun L' : MultiBlockLSymbols Nf M ↦ toSq a b x y (L' a b x y)) :=
      continuous_pi fun r₁ ↦ continuous_pi fun r₂ ↦ hEntry a b x y r₁ ((eqv a b x y).symm r₂)
    have hdet_ne : (toSq a b x y (L a b x y)).det ≠ 0 := fun h0 ↦ by
      have hd := congrArg Matrix.det (hsq_mul L K a b x y (hLK a b x y))
      rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at hd; exact zero_ne_one hd
    convert ((htoSq.matrix_det.continuousAt).inv₀ hdet_ne).mul
      (((show Continuous (fun A : Matrix _ _ ℂ ↦ A.adjugate (eqv a b x y p) q) by
        simp only [Matrix.adjugate_apply]
        exact (continuous_id.matrix_updateRow q continuous_const).matrix_det).comp
          htoSq).continuousAt) using 1
    funext L'; simp [Kfun, Matrix.inv_def, Ring.inverse_eq_inv']
  refine ⟨htr1, K, hLK, hKL, fun X ↦ ?_⟩; funext b t; ext ⟨z₁, j₁⟩ ⟨z₂, j₂⟩
  let G : MultiBlockLSymbols Nf M → ℂ := fun L' ↦ multiBlockPartialTraceRight Nf
    (multiBlockExtCoprod L' (Kfun L') X) b t ⟨z₁, j₁⟩ ⟨z₂, j₂⟩
  have hG_cont : ContinuousAt G L := by
    simp only [G, multiBlockPartialTraceRight, multiBlockExtCoprod_apply]
    exact contAt_sum_mb fun c _ ↦ contAt_sum_mb fun x _ ↦ continuousAt_const.mul
      (contAt_sum_mb fun k _ ↦ contAt_sum_mb fun f _ ↦ contAt_sum_mb fun μ _ ↦
        contAt_sum_mb fun l₁ _ ↦ contAt_sum_mb fun l₂ _ ↦
          ((hEntry b c x z₁ ⟨t, j₁, k⟩ ⟨f, l₁, μ⟩).continuousAt.mul continuousAt_const).mul
            (hKfun_cont b c x z₂ ⟨f, l₂, μ⟩ ⟨t, j₂, k⟩))
  have hG_const : G =ᶠ[𝓝[S] L] fun _ ↦
      multiBlockDiagScalar (fun z ↦ multiBlockBlockTrace Nf z X) b t ⟨z₁, j₁⟩ ⟨z₂, j₂⟩ := by
    filter_upwards [self_mem_nhdsWithin] with L' hL'
    obtain ⟨_, K', hLK', _, hHaar'⟩ := hL'.2; simp only [G, hKfun_eq L' K' hLK', hHaar' X]
  simpa only [G, hKfun_eq L K hLK] using tendsto_nhds_unique
    (hG_cont.tendsto.mono_left nhdsWithin_le_nhds) (tendsto_const_nhds.congr' hG_const.symm)

/-- **Automatic coboundary-rescaled unitary gauge upgrade:** whenever two unitary multi-block
`L`-symbols `L₀, L₁` satisfy `L₁ = regaugeMultiBlockLSymbols G L₀` and
`HasMultiBlockHaarCointegral L₀`, rescaling `G` by `√(r_x / r_y)` yields a unitary gauge. -/
theorem exists_unitaryGauge_of_isUnitary_of_hasMultiBlockHaarCointegral
    {L₀ L₁ : MultiBlockLSymbols Nf M} (hU₀ : IsUnitaryMultiBlockLSymbol L₀)
    (hU₁ : IsUnitaryMultiBlockLSymbol L₁) (hH₀ : HasMultiBlockHaarCointegral L₀)
    (G : ∀ a x y, GL (Fin (M a x y)) ℂ) (hreg : L₁ = regaugeMultiBlockLSymbols G L₀) :
    UnitaryMultiBlockLSymbolGaugeEquiv L₁ L₀ := by
  let GM : MultiBlockBlockAlg M := fun a x y ↦ (G a x y).val
  let Gi : MultiBlockBlockAlg M := fun a x y ↦ ((G a x y)⁻¹).val
  let H : MultiBlockBlockAlg M := fun a x y ↦ (GM a x y)ᴴ * GM a x y
  let Hext : MultiBlockExtAlg M := multiBlockExtEmbed H
  have hGiG : Gi * GM = 1 := funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ Units.inv_mul _
  have hseq_eq : ∀ a b x y, multiBlockSeqGauge H H a b x y =
      L₀ a b x y *ₘ multiBlockFusDiag Nf H a b x y *ₘ (L₀ a b x y)ᴴ := fun a b x y ↦ by
    let SG := multiBlockSeqGauge GM GM a b x y
    let FDg := multiBlockFusDiag Nf GM a b x y; let FDi := multiBlockFusDiag Nf Gi a b x y
    have hFDi_g : FDi *ₘ FDg = 1 := by rw [← multiBlockFusDiag_mul, hGiG, multiBlockFusDiag_one]
    have hFDg_i : FDgᴴ *ₘ FDiᴴ = 1 := by rw [← Matrix.conjTranspose_mul, hFDi_g]; simp
    have hconj := congrArg (fun A ↦ L₀ a b x y *ₘ FDgᴴ *ₘ A *ₘ FDg *ₘ (L₀ a b x y)ᴴ) (hU₁ a b x y).1
    rw [hreg, regaugeMultiBlockLSymbols_eq_gauge_mul_diag, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.mul_one] at hconj
    calc multiBlockSeqGauge H H a b x y
        = (L₀ a b x y *ₘ (L₀ a b x y)ᴴ) *ₘ (SGᴴ *ₘ SG) *ₘ (L₀ a b x y *ₘ (L₀ a b x y)ᴴ) := by
          rw [(hU₀ a b x y).2, Matrix.one_mul, Matrix.mul_one, multiBlockSeqGauge_conjTranspose,
            multiBlockSeqGauge_mul]; rfl
      _ = L₀ a b x y *ₘ (FDgᴴ *ₘ FDiᴴ) *ₘ (L₀ a b x y)ᴴ *ₘ (SGᴴ *ₘ SG) *ₘ L₀ a b x y *ₘ
            (FDi *ₘ FDg) *ₘ (L₀ a b x y)ᴴ := by
          rw [hFDg_i, hFDi_g]; simp only [Matrix.mul_assoc, Matrix.mul_one]
      _ = L₀ a b x y *ₘ FDgᴴ *ₘ (FDg *ₘ (L₀ a b x y)ᴴ) := by
          simpa only [Matrix.mul_assoc] using hconj
      _ = _ := by
          dsimp only [FDg]; rw [Matrix.mul_assoc (L₀ a b x y), ← Matrix.mul_assoc _ _ (L₀ a b x y)ᴴ,
            multiBlockFusDiag_conjTranspose, ← multiBlockFusDiag_mul, ← Matrix.mul_assoc]; rfl
  have hPR := congrArg (multiBlockPartialTraceRight Nf) (show multiBlockExtSeqGauge H H =
      multiBlockExtCoprod L₀ (fun a b x y ↦ (L₀ a b x y)ᴴ) Hext from funext fun b ↦
    funext fun c ↦ funext fun x ↦ by
      rw [multiBlockExtCoprod_embed]; ext ⟨_, _⟩ ⟨_, _⟩; simp only [multiBlockExtSeqGauge, hseq_eq])
  rw [hH₀.partialTraceRight_coprod (fun a b x y ↦ (hU₀ a b x y).2)] at hPR
  let rR : Fin s → ℝ := fun t ↦ ∑ f, ∑ x, multiBlockWeight Nf M f x t *
    ∑ l : Fin (M f x t), ∑ l' : Fin (M f x t), ‖(G f x t).val l' l‖ ^ 2
  have hτH : ∀ t, multiBlockBlockTrace Nf t Hext = (rR t : ℂ) := fun t ↦ by
    simp only [multiBlockBlockTrace, Hext, multiBlockExtEmbed, H, GM, ↓reduceDIte, rR,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.ofReal_sum, Complex.ofReal_mul]
  have hr_pos : ∀ t : Fin s, 0 < rR t := fun t ↦ by
    have hnn : ∀ f x, 0 ≤ multiBlockWeight Nf M f x t * ∑ l, ∑ l', ‖(G f x t).val l' l‖ ^ 2 :=
      fun f x ↦ mul_nonneg (multiBlockWeight_nonneg f x t)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    by_contra hle; push Not at hle
    have h0 := le_antisymm hle (Finset.sum_nonneg fun f _ ↦ Finset.sum_nonneg fun x _ ↦ hnn f x)
    have h1 := congrArg Complex.re (hH₀.1 t)
    simp only [multiBlockBlockTrace, Pi.one_apply, Matrix.one_apply_eq, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im, zero_mul,
      sub_zero, Complex.one_re] at h1
    refine zero_ne_one ((Finset.sum_eq_zero fun f _ ↦
      Finset.sum_eq_zero fun x _ ↦ ?_).symm.trans h1)
    rcases mul_eq_zero.mp (sum_eq_zero_mb (sum_eq_zero_mb h0 (fun f' ↦ Finset.sum_nonneg fun x' _ ↦
      hnn f' x') f) (hnn f) x) with hw | hs
    · rw [hw, zero_mul]
    · by_cases hm : M f x t = 0
      · rw [hm, Nat.cast_zero, mul_zero]
      · exfalso; let l₀ : Fin (M f x t) := ⟨0, Nat.pos_of_ne_zero hm⟩
        have hl : ∀ l', (G f x t).val l' l₀ = 0 := fun l' ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp
          (sum_eq_zero_mb (sum_eq_zero_mb hs (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) l₀)
            (fun _ ↦ sq_nonneg _) l'))
        have hi := congrFun (congrFun (Units.inv_mul (G f x t)) l₀) l₀
        simp only [Matrix.mul_apply, Matrix.one_apply_eq] at hi
        exact zero_ne_one ((Finset.sum_eq_zero fun l' _ ↦ by rw [hl l', mul_zero]).symm.trans hi)
  have hH_scalar : ∀ (b : Fin r) (t z : Fin s),
      (rR t : ℂ) • H b t z = (rR z : ℂ) • (1 : Matrix _ _ ℂ) := fun b t z ↦ by
    ext j₁ j₂; have h := congrFun (congrFun (congrFun (congrFun hPR b) t) ⟨z, j₁⟩) ⟨z, j₂⟩
    simp only [multiBlockPartialTraceRight, multiBlockExtSeqGauge, multiBlockSeqGauge,
      multiBlockDiagScalar, ↓reduceDIte, hτH] at h
    rw [show (∑ c, ∑ x, (multiBlockWeight Nf M c x t : ℂ) * ∑ k, H b t z j₁ j₂ * H c x t k k) =
        (rR t : ℂ) * H b t z j₁ j₂ by
      rw [← hτH t]; simp only [multiBlockBlockTrace, Hext, multiBlockExtEmbed, ↓reduceDIte,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        rw [← Finset.mul_sum]; ring] at h
    simpa [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using h
  let ρ : Fin s → ℝ := fun t ↦ Real.sqrt (rR t)
  have hρ_pos : ∀ t, 0 < ρ t := fun t ↦ Real.sqrt_pos.mpr (hr_pos t)
  let U : ∀ (a : Fin r) (x y : Fin s), Matrix.unitaryGroup (Fin (M a x y)) ℂ := fun a x y ↦
    ⟨((ρ x / ρ y : ℝ) : ℂ) • (G a x y).val, Matrix.mem_unitaryGroup_iff'.mpr (by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, div_mul_div_comm,
        Real.mul_self_sqrt (hr_pos x).le, Real.mul_self_sqrt (hr_pos y).le, Complex.ofReal_div,
        div_eq_inv_mul, ← smul_smul]
      change ((rR y : ℂ))⁻¹ • ((rR x : ℂ) • H a x y) = 1
      rw [hH_scalar a x y, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hr_pos y).ne'),
        one_smul])⟩
  refine ⟨U, ?_⟩; rw [hreg]; funext a b x y; ext ⟨z, i, j⟩ ⟨c, k, μ⟩
  have hUinv : ∀ d u v, (((MPOTensor.unitaryToGL (U d u v))⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) =
      ((ρ v / ρ u : ℝ) : ℂ) • Gi d u v := fun d u v ↦ by
    have hmul : (MPOTensor.unitaryToGL (U d u v) : Matrix _ _ ℂ) *
        (((ρ v / ρ u : ℝ) : ℂ) • Gi d u v) = 1 := by
      simp only [MPOTensor.unitaryToGL_val, U, Gi, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        ← Complex.ofReal_mul, show (ρ v / ρ u) * (ρ u / ρ v) = 1 by
          have := (hρ_pos u).ne'; have := (hρ_pos v).ne'; field_simp,
        Complex.ofReal_one, one_smul]; exact Units.mul_inv (G d u v)
    simpa only [Matrix.mul_one, ← Matrix.mul_assoc,
      Units.inv_mul (MPOTensor.unitaryToGL (U d u v)), Matrix.one_mul] using
      (congrArg (((MPOTensor.unitaryToGL (U d u v))⁻¹).val * ·) hmul).symm
  simp only [regaugeMultiBlockLSymbols, hUinv, MPOTensor.unitaryToGL_val]
  refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦
    Finset.sum_congr rfl fun k' _ ↦ ?_
  have htel : ((ρ z / ρ y : ℝ) : ℂ) * ((ρ x / ρ z : ℝ) : ℂ) * ((ρ y / ρ x : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, show (ρ z / ρ y) * (ρ x / ρ z) * (ρ y / ρ x)
      = 1 by have := (hρ_pos x).ne'; have := (hρ_pos y).ne'; have := (hρ_pos z).ne'; field_simp,
      Complex.ofReal_one]
  change GM a z y i i' * GM b x z j j' * Gi c x y k' k * L₀ a b x y ⟨z, i', j'⟩ ⟨c, k', μ⟩ =
    (((ρ z / ρ y : ℝ) : ℂ) * GM a z y i i') * (((ρ x / ρ z : ℝ) : ℂ) * GM b x z j j') *
      (((ρ y / ρ x : ℝ) : ℂ) * Gi c x y k' k) * L₀ a b x y ⟨z, i', j'⟩ ⟨c, k', μ⟩
  rw [← one_mul (GM a z y i i' * _ * _ * _), ← htel]; ring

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
