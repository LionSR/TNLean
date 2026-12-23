/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionMultiBlockCoproduct

/-!
# General matrix-weighted and scalar-weighted multi-block Haar cointegral theory

Provides the fusion-ring-independent core of the multi-block Haar cointegral and matrix-weighted
partial-trace calculus shared across both the general multi-block (`s ≥ 1`, Perron–Frobenius NIM
weights), single-block (`s = 1`, uniform multiplicity weights without `IsFusionRing`), and off-Haar
canonical matrix-cointegral stacks:

1. **Matrix-weighted partial and block traces:** `multiBlockMatPartialTraceRight`,
   `multiBlockMatTriplePartialTraceRight`, `multiBlockMatBlockTrace`,
   `multiBlockMatTriplePartialTraceRight_coprodLeft`, and `scalarBlockWeight`.
2. **Scalar-weighted partial traces, global states, and Haar locus:** `multiBlockDiagScalar`,
   `IsUnitaryMultiBlockLSymbol`, `IsUnitarizableMultiBlockLSymbol`, `weightedPartialTraceRight`,
   `weightedTriplePartialTraceRight`, `weightedBlockTrace`, `weightedPairBlockTrace`,
   `weightedGlobalState`, `weightedPairGlobalState`, `HasWeightedMultiBlockHaarCointegral`, and
   `MultiBlockWeightedHaarCoupledPentagonLocus`.
3. **Generic Haar theorems (no `IsFusionRing` required, zero-multiplicity channels allowed):**
   coproduct trace invariance (`weightedPairBlockTrace_coprod`), faithfulness
   (`weightedPairGlobalState_faithful`), 6-step Kadison–Schwarz for unitary and unitarizable
   solutions (`hasWeightedMultiBlockHaarCointegral_of_isUnitary`,
   `hasWeightedMultiBlockHaarCointegral_of_isUnitarizable`), `GL`-invariance
   (`hasWeightedMultiBlockHaarCointegral_regauge`), relative closedness
   (`closure_weightedHaarCoupledPentagonLocus_inter_coupledPentagon`), and the coboundary-rescaled
   unitary gauge upgrade
   (`exists_coboundary_unitaryGauge_of_isUnitary_of_hasWeightedMultiBlockHaarCointegral`,
   `exists_unitaryGauge_of_isUnitary_of_hasWeightedMultiBlockHaarCointegral`).

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, §3 (lines 517–605);
Etingof–Nikshych–Ostrik 2005, Thm. 2.28.
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

noncomputable section

open Filter Topology MPOTensor MPSTensor MPTensor
open scoped BigOperators Matrix Kronecker

namespace MPSTensor.MPOSymmetry

-- `simp` would otherwise search for a nonemptiness instance of every index type it meets.
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero

local macro:70 lhs:term:70 " *ₘ " rhs:term:71 : term =>
  `(@HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid $lhs $rhs)

/-! ### Matrix-weighted and scalar-weighted partial traces and Haar definitions -/

section WeightedHaarDefs

variable {r s : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}

/-- Matrix-weighted right partial trace `P_R^U` from `MultiBlockExtPairAlg M` to
`MultiBlockExtAlg M`. -/
def multiBlockMatPartialTraceRight (U : MultiBlockBlockAlg M) (P : MultiBlockExtPairAlg M) :
    MultiBlockExtAlg M :=
  fun b t p q ↦ ∑ c, ∑ x, ∑ k₁ : Fin (M c x t), ∑ k₂ : Fin (M c x t),
    U c x t k₂ k₁ * P b c x ⟨p.1, ⟨t, p.2, k₁⟩⟩ ⟨q.1, ⟨t, q.2, k₂⟩⟩

/-- Matrix-weighted third-leg partial trace `P_R^{(3),U}` from `MultiBlockExtTripleAlg M` to
`MultiBlockExtPairAlg M`. -/
def multiBlockMatTriplePartialTraceRight (U : MultiBlockBlockAlg M)
    (T : MultiBlockExtTripleAlg M) : MultiBlockExtPairAlg M :=
  fun a b x p q ↦ ∑ c, ∑ w, ∑ k₁ : Fin (M c w x), ∑ k₂ : Fin (M c w x),
    U c w x k₂ k₁ * T a b c w ⟨p.1, ⟨p.2.1, x, p.2.2.1, p.2.2.2, k₁⟩⟩
      ⟨q.1, ⟨q.2.1, x, q.2.2.1, q.2.2.2, k₂⟩⟩

/-- Matrix-weighted block trace `λ_z^U(X) = ∑_{f,x} Tr(U_{f,x,z} X_{f,x;z,z})`. -/
def multiBlockMatBlockTrace (U : MultiBlockBlockAlg M) (z : Fin s)
    (X : MultiBlockExtAlg M) : ℂ :=
  ∑ f, ∑ x, ∑ l₁ : Fin (M f x z), ∑ l₂ : Fin (M f x z),
    U f x z l₂ l₁ * X f x ⟨z, l₁⟩ ⟨z, l₂⟩

/-- Scalar-multiple matrix weight `U_{c,x,t} = w(c,x,t) • 1` in `MultiBlockBlockAlg M`. -/
def scalarBlockWeight (w : Fin r → Fin s → Fin s → ℝ) : MultiBlockBlockAlg M :=
  fun c x t ↦ (w c x t : ℂ) • 1

/-- Block-diagonal scalar element `⊕_z (c_z • I)` in `MultiBlockExtAlg M`. -/
def multiBlockDiagScalar (c : Fin s → ℂ) : MultiBlockExtAlg M :=
  fun _ _ p q ↦ if hz : p.1 = q.1 then if p.2 = hz ▸ q.2 then c p.1 else 0 else 0

/-- A multi-block `L`-symbol family is unitary when every matrix `L^{a,b}_{x,y}` is unitary. -/
def IsUnitaryMultiBlockLSymbol (L : MultiBlockLSymbols Nf M) : Prop :=
  ∀ (a b : Fin r) (x y : Fin s), (L a b x y)ᴴ *ₘ L a b x y = 1 ∧ L a b x y *ₘ (L a b x y)ᴴ = 1

/-- A multi-block `L`-symbol family is unitarizable when gauge-equivalent to a unitary one. -/
def IsUnitarizableMultiBlockLSymbol (L : MultiBlockLSymbols Nf M) : Prop :=
  ∃ L₀ : MultiBlockLSymbols Nf M, IsUnitaryMultiBlockLSymbol L₀ ∧ MultiBlockLSymbolGaugeEquiv L L₀

/-- Weighted right partial trace `P_R^w` from `MultiBlockExtPairAlg M` to `MultiBlockExtAlg M`. -/
def weightedPartialTraceRight (w : Fin r → Fin s → Fin s → ℝ) (P : MultiBlockExtPairAlg M) :
    MultiBlockExtAlg M :=
  fun b t p q ↦ ∑ c, ∑ x, (w c x t : ℂ) *
    ∑ k : Fin (M c x t), P b c x ⟨p.1, ⟨t, p.2, k⟩⟩ ⟨q.1, ⟨t, q.2, k⟩⟩

/-- Weighted rightmost partial trace `P_R^{(3),w}` on `MultiBlockExtTripleAlg M`. -/
def weightedTriplePartialTraceRight (w : Fin r → Fin s → Fin s → ℝ)
    (T : MultiBlockExtTripleAlg M) : MultiBlockExtPairAlg M :=
  fun a b x p q ↦ ∑ c, ∑ u, (w c u x : ℂ) *
    ∑ k : Fin (M c u x), T a b c u ⟨p.1, ⟨p.2.1, x, p.2.2.1, p.2.2.2, k⟩⟩
      ⟨q.1, ⟨q.2.1, x, q.2.2.1, q.2.2.2, k⟩⟩

/-- Weighted block-indexed trace `τ_z^w(X) = ∑_{f, x} w(f, x, z) tr(X_{f,x;(z,·),(z,·)})`. -/
def weightedBlockTrace (w : Fin r → Fin s → Fin s → ℝ) (z : Fin s) (X : MultiBlockExtAlg M) : ℂ :=
  ∑ f, ∑ x, (w f x z : ℂ) * ∑ l : Fin (M f x z), X f x ⟨z, l⟩ ⟨z, l⟩

/-- Two-leg weighted block-indexed trace `τ^{(2),w}_z(P) = τ_z^w(P_R^w(P))`. -/
def weightedPairBlockTrace (w : Fin r → Fin s → Fin s → ℝ) (z : Fin s)
    (P : MultiBlockExtPairAlg M) : ℂ :=
  ∑ b, ∑ t, (w b t z : ℂ) * ∑ c, ∑ x, (w c x t : ℂ) *
    ∑ j : Fin (M b t z), ∑ k : Fin (M c x t), P b c x ⟨z, ⟨t, j, k⟩⟩ ⟨z, ⟨t, j, k⟩⟩

/-- Weighted global state `Φ^{w,v}(X) = (∑_u v_u^2)⁻¹ ∑_z v_z^2 τ_z^w(X)`. -/
def weightedGlobalState (w : Fin r → Fin s → Fin s → ℝ) (v : Fin s → ℝ)
    (X : MultiBlockExtAlg M) : ℂ :=
  ((∑ u : Fin s, (v u) ^ 2 : ℝ) : ℂ)⁻¹ * ∑ z : Fin s, ((v z) ^ 2 : ℂ) * weightedBlockTrace w z X

/-- Two-leg weighted global state `Φ^{(2),w,v}(P) = (∑_u v_u^2)⁻¹ ∑_z v_z^2 τ^{(2),w}_z(P)`. -/
def weightedPairGlobalState (w : Fin r → Fin s → Fin s → ℝ) (v : Fin s → ℝ)
    (P : MultiBlockExtPairAlg M) : ℂ :=
  ((∑ u : Fin s, (v u) ^ 2 : ℝ) : ℂ)⁻¹ *
    ∑ z : Fin s, ((v z) ^ 2 : ℂ) * weightedPairBlockTrace w z P

/-- **Weighted multi-block Haar cointegral property:** `τ_t^w(1) = 1` at every block `t` and `L`
admits a two-sided inverse `K` satisfying
`P_R^w(Δ^{ext}_{L,K}(X)) = multiBlockDiagScalar (fun z ↦ τ_z^w(X))` for all `X`. -/
def HasWeightedMultiBlockHaarCointegral (w : Fin r → Fin s → Fin s → ℝ)
    (L : MultiBlockLSymbols Nf M) : Prop :=
  (∀ t : Fin s, weightedBlockTrace w (M := M) t 1 = 1) ∧
  ∃ K : MultiBlockLSymbolInv Nf M,
    (∀ a b x y, L a b x y *ₘ K a b x y = 1) ∧ (∀ a b x y, K a b x y *ₘ L a b x y = 1) ∧
    ∀ X : MultiBlockExtAlg M, weightedPartialTraceRight w (multiBlockExtCoprod L K X) =
      multiBlockDiagScalar (fun z ↦ weightedBlockTrace w z X)

/-- The locus of multi-block coupled-pentagon solutions carrying
`HasWeightedMultiBlockHaarCointegral w`. -/
def MultiBlockWeightedHaarCoupledPentagonLocus (w : Fin r → Fin s → Fin s → ℝ)
    (F : FusionFSymbols Nf) : Set (MultiBlockLSymbols Nf M) :=
  { L | L ∈ MultiBlockCoupledPentagonLocus F ∧ HasWeightedMultiBlockHaarCointegral w L }

end WeightedHaarDefs

/-! ### Matrix-weighted and scalar-weighted partial-trace identities -/

section WeightedHaarProofs

variable {r s : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}

private theorem sum_single_wh {α : Type*} [Fintype α] (a : α) (f : α → ℂ)
    (h : ∀ b, b ≠ a → f b = 0) : (∑ b, f b) = f a :=
  Finset.sum_eq_single a (fun b _ hb ↦ h b hb) (absurd (Finset.mem_univ _))

private theorem sum_eq_zero_wh {α : Type*} [Fintype α] {f : α → ℝ}
    (h : ∑ a, f a = 0) (hf : ∀ a, 0 ≤ f a) (a : α) : f a = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hf x).mp h a (Finset.mem_univ a)

private theorem sum4_swap_wh {α₁ α₂ β₁ β₂ : Type*} [Fintype α₁] [Fintype α₂]
    [Fintype β₁] [Fintype β₂] (f : α₁ → α₂ → β₁ → β₂ → ℂ) :
    (∑ a₁, ∑ a₂, ∑ b₁, ∑ b₂, f a₁ a₂ b₁ b₂) = ∑ b₁, ∑ b₂, ∑ a₁, ∑ a₂, f a₁ a₂ b₁ b₂ :=
  (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans (Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans
      Finset.sum_comm))

private theorem sum_pull_dep4_wh {κ α : Type*} {β γ δ : α → Type*}
    [Fintype κ] [Fintype α] [∀ a, Fintype (β a)] [∀ a, Fintype (γ a)] [∀ a, Fintype (δ a)]
    (f : κ → (a : α) → β a → γ a → δ a → ℂ) :
    (∑ k, ∑ a, ∑ b, ∑ c, ∑ d, f k a b c d) = ∑ a, ∑ b, ∑ c, ∑ d, ∑ k, f k a b c d :=
  Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)))

/-- A weighted trace over one pair of legs passes through a sandwich acting on other legs. -/
private theorem sum_weight_mul_sum_sandwich_wh {γ δ α : Type*} [Fintype γ] [Fintype δ] [Fintype α]
    {κ : γ → δ → Type*} [∀ c w, Fintype (κ c w)] {β ν ν' : α → Type*} [∀ v, Fintype (β v)]
    [∀ v, Fintype (ν v)] [∀ v, Fintype (ν' v)] (U : ∀ c w, κ c w → κ c w → ℂ)
    (A : ∀ v, β v → ν v → ℂ) (T : ∀ v c w, κ c w → κ c w → ν v → ν' v → ℂ)
    (B : ∀ v, β v → ν' v → ℂ) :
    (∑ c, ∑ w, ∑ k₁, ∑ k₂, U c w k₂ k₁ *
        ∑ v, ∑ η, ∑ n, ∑ n', A v η n * T v c w k₁ k₂ n n' * B v η n') =
      ∑ v, ∑ η, ∑ n, ∑ n', A v η n * (∑ c, ∑ w, ∑ k₁, ∑ k₂, U c w k₂ k₁ * T v c w k₁ k₂ n n') *
        B v η n' := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    (Finset.sum_congr rfl fun _ _ ↦ sum_pull_dep4_wh _).trans (sum_pull_dep4_wh _),
    Finset.sum_congr rfl fun _ _ ↦ sum_pull_dep4_wh _, sum_pull_dep4_wh]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Intertwining of the matrix-weighted third-leg partial trace with `(Δ^{ext} ⊗ id)` for every
weight matrix family `U : MultiBlockBlockAlg M`. -/
theorem multiBlockMatTriplePartialTraceRight_coprodLeft (U : MultiBlockBlockAlg M)
    (L : MultiBlockLSymbols Nf M) (K : MultiBlockLSymbolInv Nf M) (P : MultiBlockExtPairAlg M) :
    multiBlockMatTriplePartialTraceRight U (multiBlockExtCoprodLeft L K P) =
      multiBlockExtCoprod L K (multiBlockMatPartialTraceRight U P) := by
  funext a b x; ext ⟨y, ⟨z, i, j⟩⟩ ⟨y', ⟨z', i', j'⟩⟩
  rw [multiBlockExtCoprod_apply]
  exact sum_weight_mul_sum_sandwich_wh (fun c w k₂ k₁ ↦ U c w x k₂ k₁)
    (fun v η n ↦ L a b x y ⟨z, i, j⟩ ⟨v, n, η⟩)
    (fun v c w k₁ k₂ n n' ↦ P v c w ⟨y, ⟨x, n, k₁⟩⟩ ⟨y', ⟨x, n', k₂⟩⟩)
    (fun v η n' ↦ K a b x y' ⟨v, n', η⟩ ⟨z', i', j'⟩)

theorem multiBlockMatPartialTraceRight_scalarBlockWeight (w : Fin r → Fin s → Fin s → ℝ)
    (P : MultiBlockExtPairAlg M) :
    multiBlockMatPartialTraceRight (scalarBlockWeight w) P = weightedPartialTraceRight w P := by
  funext b t; ext p q
  simp only [multiBlockMatPartialTraceRight, scalarBlockWeight, weightedPartialTraceRight,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun x _ ↦
    Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [sum_single_wh k₁ _ fun k₂ hk ↦ by simp [hk]]; simp

private theorem multiBlockMatTriplePartialTraceRight_scalarBlockWeight
    (w : Fin r → Fin s → Fin s → ℝ) (T : MultiBlockExtTripleAlg M) :
    multiBlockMatTriplePartialTraceRight (scalarBlockWeight w) T =
      weightedTriplePartialTraceRight w T := by
  funext a b x; ext p q
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun u _ ↦
    (Finset.sum_congr rfl fun k₁ _ ↦ sum_single_wh k₁ _ fun k₂ hk ↦ ?_).trans ?_
  · rw [scalarBlockWeight, Matrix.smul_apply, Matrix.one_apply_ne hk, smul_zero, zero_mul]
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [scalarBlockWeight, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]

theorem multiBlockMatBlockTrace_scalarBlockWeight (w : Fin r → Fin s → Fin s → ℝ)
    (z : Fin s) (X : MultiBlockExtAlg M) :
    multiBlockMatBlockTrace (scalarBlockWeight w) z X = weightedBlockTrace w z X := by
  simp only [multiBlockMatBlockTrace, scalarBlockWeight, weightedBlockTrace,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun x _ ↦
    Finset.sum_congr rfl fun l₁ _ ↦ ?_
  rw [sum_single_wh l₁ _ fun l₂ hl ↦ by simp [hl]]; simp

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

/-- If `HasWeightedMultiBlockHaarCointegral w L`, the cointegral identity holds for every
inverse `K`. -/
theorem HasWeightedMultiBlockHaarCointegral.partialTraceRight_coprod
    {w : Fin r → Fin s → Fin s → ℝ} {L : MultiBlockLSymbols Nf M}
    (hH : HasWeightedMultiBlockHaarCointegral w L) {K : MultiBlockLSymbolInv Nf M}
    (hLK : ∀ a b x y, L a b x y *ₘ K a b x y = 1) (X : MultiBlockExtAlg M) :
    weightedPartialTraceRight w (multiBlockExtCoprod L K X) =
      multiBlockDiagScalar (fun z ↦ weightedBlockTrace w z X) := by
  obtain ⟨_, K₀, _, hK₀L, hEq⟩ := hH; rw [multiBlockLSymbolInv_unique hLK hK₀L]; exact hEq X

theorem weightedBlockTrace_one {w : Fin r → Fin s → Fin s → ℝ} {t : Fin s}
    (hsum : (∑ c : Fin r, ∑ x : Fin s, w c x t * (M c x t : ℝ)) = 1) :
    weightedBlockTrace w (M := M) t 1 = 1 := by
  have hcast : ((∑ c, ∑ x, w c x t * (M c x t : ℝ) : ℝ) : ℂ) = 1 := by exact_mod_cast hsum
  simpa only [weightedBlockTrace, Pi.one_apply, Matrix.one_apply_eq, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_natCast] using hcast

theorem weightedBlockTrace_partialTraceRight (w : Fin r → Fin s → Fin s → ℝ) (z : Fin s)
    (P : MultiBlockExtPairAlg M) :
    weightedBlockTrace w z (weightedPartialTraceRight w P) = weightedPairBlockTrace w z P := by
  simp only [weightedBlockTrace, weightedPartialTraceRight, weightedPairBlockTrace]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ congrArg _
    (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm)))

theorem weightedGlobalState_partialTraceRight (w : Fin r → Fin s → Fin s → ℝ) (v : Fin s → ℝ)
    (P : MultiBlockExtPairAlg M) :
    weightedGlobalState w v (weightedPartialTraceRight w P) = weightedPairGlobalState w v P := by
  simp only [weightedGlobalState, weightedPairGlobalState, weightedBlockTrace_partialTraceRight]

/-- **Coproduct invariance of every weighted block trace:** `τ^{(2),w}_z(Δ^{ext}_{L,K}(X)) =
τ_z^w(X)` under any telescoping reciprocity weight relation. -/
theorem weightedPairBlockTrace_coprod {w : Fin r → Fin s → Fin s → ℝ}
    (hC : ∃ C : Fin r → Fin r → Fin s → Fin s → ℝ,
      (∀ b c x t z, w b t z * w c x t = C b c x z) ∧
      (∀ f x z, (∑ b, ∑ c, C b c x z * (Nf b c f : ℝ)) = w f x z))
    {L : MultiBlockLSymbols Nf M} {K : MultiBlockLSymbolInv Nf M}
    (hKL : ∀ a b x y, K a b x y *ₘ L a b x y = 1) (z : Fin s) (X : MultiBlockExtAlg M) :
    weightedPairBlockTrace w z (multiBlockExtCoprod L K X) = weightedBlockTrace w z X := by
  obtain ⟨C, htel, hrec⟩ := hC
  let Xblk : MultiBlockBlockAlg M := fun f x u l₁ l₂ ↦ X f x ⟨u, l₁⟩ ⟨u, l₂⟩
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
  simp only [weightedPairBlockTrace]
  rw [show (∑ b, ∑ t, (w b t z : ℂ) * ∑ c, ∑ x, (w c x t : ℂ) *
        ∑ j : Fin (M b t z), ∑ k : Fin (M c x t),
          multiBlockExtCoprod L K X b c x ⟨z, ⟨t, j, k⟩⟩ ⟨z, ⟨t, j, k⟩⟩) =
      ∑ b, ∑ c, ∑ x, (C b c x z : ℂ) * ∑ t, ∑ j : Fin (M b t z), ∑ k : Fin (M c x t),
        multiBlockExtCoprod L K X b c x ⟨z, ⟨t, j, k⟩⟩ ⟨z, ⟨t, j, k⟩⟩ from
    Finset.sum_congr rfl fun b _ ↦ ((Finset.sum_congr rfl fun t _ ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [← mul_assoc, ← Complex.ofReal_mul, htel b c x t z]).trans Finset.sum_comm).trans
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
        (Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm))]
  simp_rw [htr, show ∀ b c, (∑ x, (C b c x z : ℂ) * ∑ f, (Nf b c f : ℂ) *
      ∑ l : Fin (M f x z), X f x ⟨z, l⟩ ⟨z, l⟩) = ∑ f, ∑ x,
      ((C b c x z * (Nf b c f : ℝ) : ℝ) : ℂ) * ∑ l : Fin (M f x z), X f x ⟨z, l⟩ ⟨z, l⟩ from
    fun _ _ ↦ by
      rw [Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum .., Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        rw [Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]]
  rw [sum4_swap_wh]; refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  simp_rw [← Finset.sum_mul]; congr 1
  rw [← hrec f x z]; simp only [Complex.ofReal_sum]

/-- Faithfulness of `weightedPairGlobalState w v` on `MultiBlockExtPairAlg M`, allowing
zero weights on empty channels (`M c x t = 0`). -/
theorem weightedPairGlobalState_faithful {w : Fin r → Fin s → Fin s → ℝ} {v : Fin s → ℝ}
    (hv : ∀ t, 0 < v t) (hw_nn : ∀ c x t, 0 ≤ w c x t)
    (hw_pos : ∀ c x t, 0 < M c x t → 0 < w c x t)
    {P : MultiBlockExtPairAlg M}
    (hzero : weightedPairGlobalState w v (fun b c x ↦ (P b c x)ᴴ * P b c x) = 0) : P = 0 := by
  by_cases hs : s = 0
  · funext b c x; exact Fin.elim0 (hs ▸ x)
  · have hsumv_pos : 0 < ∑ u : Fin s, (v u) ^ 2 :=
      lt_of_lt_of_le (sq_pos_of_pos (hv ⟨0, Nat.pos_of_ne_zero hs⟩))
        (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _))
    have hre := congrArg Complex.re ((mul_eq_zero.mp hzero).resolve_left
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr hsumv_pos.ne')))
    simp only [weightedPairBlockTrace, Complex.re_sum, Matrix.mul_apply,
      Matrix.conjTranspose_apply, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.star_def, Complex.conj_mul',
      Complex.zero_re] at hre
    have hnn3 : ∀ z b t c x, 0 ≤ ∑ j : Fin (M b t z), ∑ k : Fin (M c x t),
        ∑ q, ‖P b c x q ⟨z, ⟨t, j, k⟩⟩‖ ^ 2 := fun _ _ _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hnn2 : ∀ z b t, 0 ≤ ∑ c, ∑ x, w c x t * ∑ j : Fin (M b t z),
        ∑ k : Fin (M c x t), ∑ q, ‖P b c x q ⟨z, ⟨t, j, k⟩⟩‖ ^ 2 := fun z b t ↦
      Finset.sum_nonneg fun c _ ↦ Finset.sum_nonneg fun x _ ↦
        mul_nonneg (hw_nn c x t) (hnn3 z b t c x)
    funext b c x; ext q ⟨z, ⟨t, j, k⟩⟩
    have hz := (mul_eq_zero.mp (sum_eq_zero_wh hre (fun u ↦ mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun b' _ ↦ Finset.sum_nonneg fun t' _ ↦
        mul_nonneg (hw_nn b' t' u) (hnn2 u b' t'))) z)).resolve_left
      (sq_pos_of_pos (hv z)).ne'
    have ht := (mul_eq_zero.mp (sum_eq_zero_wh (sum_eq_zero_wh hz (fun b' ↦ Finset.sum_nonneg
      fun t' _ ↦ mul_nonneg (hw_nn b' t' z) (hnn2 z b' t')) b)
      (fun t' ↦ mul_nonneg (hw_nn b t' z) (hnn2 z b t')) t)).resolve_left
      (hw_pos b t z (Nat.zero_lt_of_lt j.isLt)).ne'
    have hx := (mul_eq_zero.mp (sum_eq_zero_wh (sum_eq_zero_wh ht (fun c' ↦ Finset.sum_nonneg
      fun x' _ ↦ mul_nonneg (hw_nn c' x' t) (hnn3 z b t c' x')) c)
      (fun x' ↦ mul_nonneg (hw_nn c x' t) (hnn3 z b t c x')) x)).resolve_left
      (hw_pos c x t (Nat.zero_lt_of_lt k.isLt)).ne'
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (sum_eq_zero_wh (sum_eq_zero_wh (sum_eq_zero_wh hx
      (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) j)
      (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) k) (fun _ ↦ sq_nonneg _) q))

theorem weightedTriplePartialTraceRight_coprodLeft (w : Fin r → Fin s → Fin s → ℝ)
    (L : MultiBlockLSymbols Nf M) (K : MultiBlockLSymbolInv Nf M) (P : MultiBlockExtPairAlg M) :
    weightedTriplePartialTraceRight w (multiBlockExtCoprodLeft L K P) =
      multiBlockExtCoprod L K (weightedPartialTraceRight w P) := by
  rw [← multiBlockMatTriplePartialTraceRight_scalarBlockWeight,
    multiBlockMatTriplePartialTraceRight_coprodLeft,
    multiBlockMatPartialTraceRight_scalarBlockWeight]

theorem weightedPartialTraceRight_triplePartialTraceRight_coprodRight
    {w : Fin r → Fin s → Fin s → ℝ}
    (hC : ∃ C : Fin r → Fin r → Fin s → Fin s → ℝ,
      (∀ b c x t z, w b t z * w c x t = C b c x z) ∧
      (∀ f x z, (∑ b, ∑ c, C b c x z * (Nf b c f : ℝ)) = w f x z))
    {L : MultiBlockLSymbols Nf M} {K : MultiBlockLSymbolInv Nf M}
    (hKL : ∀ a b x y, K a b x y *ₘ L a b x y = 1) (P : MultiBlockExtPairAlg M) :
    weightedPartialTraceRight w
        (weightedTriplePartialTraceRight w (multiBlockExtCoprodRight L K P)) =
      weightedPartialTraceRight w P := by
  funext a z; ext ⟨y, i⟩ ⟨y', i'⟩
  let Y : MultiBlockExtAlg M := fun f x p q ↦ if hp : p.1 = z then
    if hq : q.1 = z then P a f x ⟨y, ⟨z, i, hp ▸ p.2⟩⟩ ⟨y', ⟨z, i', hq ▸ q.2⟩⟩ else 0 else 0
  rw [show weightedPartialTraceRight w
        (weightedTriplePartialTraceRight w (multiBlockExtCoprodRight L K P))
        a z ⟨y, i⟩ ⟨y', i'⟩ = weightedPairBlockTrace w z (multiBlockExtCoprod L K Y) by
      rw [← weightedBlockTrace_partialTraceRight]
      simp only [weightedPartialTraceRight, weightedTriplePartialTraceRight, weightedBlockTrace]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ congrArg _
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by
            rw [multiBlockExtCoprod_apply]; simp [multiBlockExtCoprodRight, Y])),
    weightedPairBlockTrace_coprod hC hKL z Y]
  simp [weightedBlockTrace, weightedPartialTraceRight, Y]

/-! ### 6-step Kadison–Schwarz weighted Haar cointegral for unitary `L` -/

private theorem weightedPartialTraceRight_conjTranspose (w : Fin r → Fin s → Fin s → ℝ)
    (P : MultiBlockExtPairAlg M) (b : Fin r) (t : Fin s) :
    weightedPartialTraceRight w (fun a c x ↦ (P a c x)ᴴ) b t =
      (weightedPartialTraceRight w P b t)ᴴ := by
  ext ⟨_, _⟩ ⟨_, _⟩
  simp only [weightedPartialTraceRight, Matrix.conjTranspose_apply, star_sum, star_mul',
    Complex.star_def, Complex.conj_ofReal]

private theorem sum_weight_mul_sum_mul_wh {γ δ ι : Type*} [Fintype γ] [Fintype δ] [Fintype ι]
    {κ : γ → δ → Type*} [∀ c x, Fintype (κ c x)] (w : γ → δ → ℂ)
    (A : ∀ c x, κ c x → ι → ℂ) (B : ι → ℂ) :
    (∑ c, ∑ x, w c x * ∑ k, ∑ q, A c x k q * B q) =
      ∑ q, (∑ c, ∑ x, w c x * ∑ k, A c x k q) * B q := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Eq.trans ?_ Finset.sum_comm
  refine Finset.sum_congr rfl fun c _ ↦ Eq.trans ?_ Finset.sum_comm
  refine Finset.sum_congr rfl fun x _ ↦ Eq.trans ?_ Finset.sum_comm
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun q _ ↦ (mul_assoc _ _ _).symm

/-- A column of `P * (Z ⊗ 1)` only involves the columns of `P` with the same second leg. -/
private theorem mul_leftEmbed_apply {κ : Type*} (b c : Fin r) (x : Fin s)
    (P : Matrix κ (MultiBlockExtSeqIdx M b c x) ℂ) (Z : MultiBlockExtAlg M)
    (p : κ) (z₂ t : Fin s) (j₂ : Fin (M b t z₂)) (k : Fin (M c x t)) :
    (P * multiBlockExtLeftEmbed Z b c x) p ⟨z₂, ⟨t, j₂, k⟩⟩ =
      ∑ q : MultiBlockExtIdx M b t, P p ⟨q.1, ⟨t, q.2, k⟩⟩ * Z b t q ⟨z₂, j₂⟩ := by
  rw [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun z' _ ↦ ?_
  rw [Fintype.sum_sigma]
  refine (sum_single_wh t _ fun t' h ↦ Finset.sum_eq_zero fun _ _ ↦ ?_).trans ?_
  · exact mul_eq_zero_of_right _ (dite_eq_right h)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j' _ ↦ (sum_single_wh k _ fun k' h ↦ ?_).trans ?_
  · exact mul_eq_zero_of_right _ ((dite_eq_left rfl).trans (ite_eq_right h))
  · exact congrArg _ ((dite_eq_left rfl).trans (ite_eq_left rfl))

private theorem weightedPartialTraceRight_mul_leftEmbed (w : Fin r → Fin s → Fin s → ℝ)
    (P : MultiBlockExtPairAlg M) (Z : MultiBlockExtAlg M) (b : Fin r) (t : Fin s) :
    weightedPartialTraceRight w (fun a c x ↦ P a c x * multiBlockExtLeftEmbed Z a c x) b t =
      weightedPartialTraceRight w P b t * Z b t := by
  ext ⟨z₁, j₁⟩ ⟨z₂, j₂⟩
  refine Eq.trans ?_ (sum_weight_mul_sum_mul_wh (fun c x ↦ (w c x t : ℂ))
    (fun c x (k : Fin (M c x t)) (q : MultiBlockExtIdx M b t) ↦
      P b c x ⟨z₁, ⟨t, j₁, k⟩⟩ ⟨q.1, ⟨t, q.2, k⟩⟩) fun q ↦ Z b t q ⟨z₂, j₂⟩)
  exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun x _ ↦ congrArg _
    (Finset.sum_congr rfl fun k _ ↦ mul_leftEmbed_apply b c x _ Z _ z₂ t j₂ k)

private theorem weightedPartialTraceRight_leftEmbed_mul (w : Fin r → Fin s → Fin s → ℝ)
    (Z : MultiBlockExtAlg M) (P : MultiBlockExtPairAlg M) (b : Fin r) (t : Fin s) :
    weightedPartialTraceRight w (fun a c x ↦ multiBlockExtLeftEmbed Z a c x * P a c x) b t =
      Z b t * weightedPartialTraceRight w P b t := by
  have h := congrArg Matrix.conjTranspose (weightedPartialTraceRight_mul_leftEmbed w
    (fun a c x ↦ (P a c x)ᴴ) (fun f u ↦ (Z f u)ᴴ) b t)
  rw [weightedPartialTraceRight_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose] at h
  refine (show (weightedPartialTraceRight w (fun a c x ↦ (P a c x)ᴴ *
      multiBlockExtLeftEmbed (fun f u ↦ (Z f u)ᴴ) a c x) b t)ᴴ = _ by
    rw [← weightedPartialTraceRight_conjTranspose]; congr 1; funext a c x
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      multiBlockExtLeftEmbed_conjTranspose, Matrix.conjTranspose_conjTranspose]).symm.trans h

private theorem weightedPartialTraceRight_leftEmbed {w : Fin r → Fin s → Fin s → ℝ}
    (h1 : ∀ t : Fin s, weightedBlockTrace w (M := M) t 1 = 1) (Z : MultiBlockExtAlg M) :
    weightedPartialTraceRight w (multiBlockExtLeftEmbed Z) = Z := by
  funext b t; ext ⟨z₁, j₁⟩ ⟨z₂, j₂⟩
  have hnorm : (∑ c, ∑ x, (w c x t : ℂ) * (M c x t : ℂ)) = 1 := by
    simpa only [weightedBlockTrace, Pi.one_apply, Matrix.one_apply_eq, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using h1 t
  simp only [weightedPartialTraceRight, multiBlockExtLeftEmbed, ↓reduceDIte, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [← mul_assoc, ← Finset.sum_mul, hnorm, one_mul]

private theorem sum_combination_wh {ι : Type*} [Fintype ι] {f f₁ f₂ f₃ f₄ : ι → ℂ}
    (h : ∀ i, f i = f₁ i - f₂ i - f₃ i + f₄ i) :
    ∑ i, f i = ∑ i, f₁ i - ∑ i, f₂ i - ∑ i, f₃ i + ∑ i, f₄ i := by
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib]

private theorem mul_combination_wh (c : ℂ) {a a₁ a₂ a₃ a₄ : ℂ} (h : a = a₁ - a₂ - a₃ + a₄) :
    c * a = c * a₁ - c * a₂ - c * a₃ + c * a₄ := by
  rw [h]; ring

private theorem weightedPairGlobalState_combination (w : Fin r → Fin s → Fin s → ℝ)
    (v : Fin s → ℝ) (P₁ P₂ P₃ P₄ : MultiBlockExtPairAlg M) :
    weightedPairGlobalState w v (fun b c x ↦ P₁ b c x - P₂ b c x - P₃ b c x + P₄ b c x) =
      weightedPairGlobalState w v P₁ - weightedPairGlobalState w v P₂ -
        weightedPairGlobalState w v P₃ + weightedPairGlobalState w v P₄ :=
  mul_combination_wh _ (sum_combination_wh fun _ ↦ mul_combination_wh _
    (sum_combination_wh fun _ ↦ sum_combination_wh fun _ ↦ mul_combination_wh _
      (sum_combination_wh fun _ ↦ sum_combination_wh fun _ ↦ mul_combination_wh _
        (sum_combination_wh fun _ ↦ sum_combination_wh fun _ ↦ rfl))))

private theorem kadisonSchwarz_diff_zero_wh {w : Fin r → Fin s → Fin s → ℝ} {v : Fin s → ℝ}
    (htr1 : ∀ t : Fin s, weightedBlockTrace w (M := M) t 1 = 1)
    (hC : ∃ C : Fin r → Fin r → Fin s → Fin s → ℝ,
      (∀ b c x t z, w b t z * w c x t = C b c x z) ∧
      (∀ f x z, (∑ b, ∑ c, C b c x z * (Nf b c f : ℝ)) = w f x z))
    (hv : ∀ t, 0 < v t) (hw_nn : ∀ c x t, 0 ≤ w c x t)
    (hw_pos : ∀ c x t, 0 < M c x t → 0 < w c x t)
    {L : MultiBlockLSymbols Nf M} (hU : IsUnitaryMultiBlockLSymbol L) {Z : MultiBlockExtAlg M}
    (hPZ : weightedPartialTraceRight w
      (multiBlockExtCoprod L (fun a b x y ↦ (L a b x y)ᴴ) Z) = Z) :
    multiBlockExtCoprod L (fun a b x y ↦ (L a b x y)ᴴ) Z = multiBlockExtLeftEmbed Z := by
  let K : MultiBlockLSymbolInv Nf M := fun a b x y ↦ (L a b x y)ᴴ
  have hKL : ∀ a b x y, K a b x y *ₘ L a b x y = 1 := fun a b x y ↦ (hU a b x y).1
  let Zh : MultiBlockExtAlg M := fun f u ↦ (Z f u)ᴴ
  let C := multiBlockExtCoprod L K Z; let E := multiBlockExtLeftEmbed Z
  have hPZh : weightedPartialTraceRight w (multiBlockExtCoprod L K Zh) = Zh := funext fun b ↦
    funext fun t ↦ (congrArg (fun Q ↦ weightedPartialTraceRight w Q b t)
      (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ multiBlockExtCoprod_conjTranspose ..)).trans
      ((weightedPartialTraceRight_conjTranspose ..).trans (by rw [hPZ]))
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
  have hD_norm : weightedPairGlobalState w v
      (fun b c x ↦ (C b c x - E b c x)ᴴ * (C b c x - E b c x)) = 0 := by
    let g := weightedGlobalState w v (Zh * Z)
    have h1 : weightedPairGlobalState w v T1 = g := by
      simp only [g, T1, weightedPairGlobalState, weightedGlobalState,
        weightedPairBlockTrace_coprod hC hKL]
    have h2 : weightedPairGlobalState w v T2 = g := by
      rw [← weightedGlobalState_partialTraceRight]
      refine congrArg (weightedGlobalState w v) (funext fun b ↦ funext fun t ↦ ?_)
      rw [weightedPartialTraceRight_mul_leftEmbed, congrFun (congrFun hPZh b) t]; rfl
    have h3 : weightedPairGlobalState w v T3 = g := by
      rw [← weightedGlobalState_partialTraceRight]
      refine congrArg (weightedGlobalState w v) (funext fun b ↦ funext fun t ↦ ?_)
      rw [weightedPartialTraceRight_leftEmbed_mul, congrFun (congrFun hPZ b) t]; rfl
    have h4 : weightedPairGlobalState w v T4 = g := by
      rw [← weightedGlobalState_partialTraceRight, weightedPartialTraceRight_leftEmbed htr1]
    rw [funext fun b ↦ funext fun c ↦ funext fun x ↦ hDexp b c x,
      weightedPairGlobalState_combination, h1, h2, h3, h4]; ring
  have h0 := weightedPairGlobalState_faithful hv hw_nn hw_pos hD_norm
  funext b c x; exact sub_eq_zero.mp (congrFun (congrFun (congrFun h0 b) c) x)

/-- **6-step Kadison–Schwarz weighted Haar cointegral for unitary multi-block `L`** (requires no
`IsFusionRing` and allows zero weights on empty channels `M c x t = 0`). -/
theorem hasWeightedMultiBlockHaarCointegral_of_isUnitary {w : Fin r → Fin s → Fin s → ℝ}
    {v : Fin s → ℝ} {e : Fin r} (hunit : IsFusionUnit Nf e)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    (htr1 : ∀ t : Fin s, weightedBlockTrace w (M := M) t 1 = 1)
    (hC : ∃ C : Fin r → Fin r → Fin s → Fin s → ℝ,
      (∀ b c x t z, w b t z * w c x t = C b c x z) ∧
      (∀ f x z, (∑ b, ∑ c, C b c x z * (Nf b c f : ℝ)) = w f x z))
    (hv : ∀ t, 0 < v t) (hw_nn : ∀ c x t, 0 ≤ w c x t)
    (hw_pos : ∀ c x t, 0 < M c x t → 0 < w c x t)
    {F : FusionFSymbols Nf} {L : MultiBlockLSymbols Nf M}
    (hPent : MultiBlockCoupledPentagon F L) (hU : IsUnitaryMultiBlockLSymbol L) :
    HasWeightedMultiBlockHaarCointegral w L := by
  let K : MultiBlockLSymbolInv Nf M := fun a b x y ↦ (L a b x y)ᴴ
  have hLK : ∀ a b x y, L a b x y *ₘ K a b x y = 1 := fun a b x y ↦ (hU a b x y).2
  have hKL : ∀ a b x y, K a b x y *ₘ L a b x y = 1 := fun a b x y ↦ (hU a b x y).1
  refine ⟨htr1, K, hLK, hKL, fun X ↦ ?_⟩
  let Z := weightedPartialTraceRight w (multiBlockExtCoprod L K X)
  have hPZ : weightedPartialTraceRight w (multiBlockExtCoprod L K Z) = Z := by
    have hco := congrArg (weightedPartialTraceRight w ∘ weightedTriplePartialTraceRight w)
      (multiBlockExtCoprod_coassoc hLK hKL hPent X)
    rwa [Function.comp_apply, Function.comp_apply, weightedTriplePartialTraceRight_coprodLeft,
      weightedPartialTraceRight_triplePartialTraceRight_coprodRight hC hKL] at hco
  have hDZ := kadisonSchwarz_diff_zero_wh htr1 hC hv hw_nn hw_pos hU hPZ
  obtain ⟨lam, hlam_ne, hcounit⟩ := multiBlockExtCoprod_counit_left hunit hMe hLK hKL hPent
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
  have h1 : weightedBlockTrace w z Z = c₀ z := by
    rw [hZ_scalar, ← mul_one (c₀ z), ← htr1 z]; simp only [weightedBlockTrace,
      multiBlockDiagScalar, Pi.one_apply, Matrix.one_apply_eq, ↓reduceDIte, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  exact h1.symm.trans ((weightedBlockTrace_partialTraceRight w z _).trans
    (weightedPairBlockTrace_coprod hC hKL z X))

/-! ### `GL`-invariance, relative closedness, and automatic unitary gauge upgrade -/

private theorem weightedPartialTraceRight_conj_extSeqGauge (w : Fin r → Fin s → Fin s → ℝ)
    (G : ∀ a x y, GL (Fin (M a x y)) ℂ) (P : MultiBlockExtPairAlg M) (b : Fin r) (t : Fin s) :
    let GM : MultiBlockBlockAlg M := fun d u v ↦ (G d u v).val
    let Gi : MultiBlockBlockAlg M := fun d u v ↦ ((G d u v)⁻¹).val
    weightedPartialTraceRight w (fun a c x ↦
        multiBlockExtSeqGauge GM GM a c x * P a c x * multiBlockExtSeqGauge Gi Gi a c x) b t =
      multiBlockExtEmbed GM b t * weightedPartialTraceRight w P b t *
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
        rw [Matrix.mul_apply, Fintype.sum_sigma, sum_single_wh z₁ _ fun _ h ↦ Finset.sum_eq_zero
            fun _ _ ↦ by simp [multiBlockExtSeqGauge, Ne.symm h],
          Fintype.sum_sigma, sum_single_wh t _ fun _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by
            simp [multiBlockExtSeqGauge, multiBlockSeqGauge, Ne.symm h]]
        simp only [multiBlockExtSeqGauge, multiBlockSeqGauge, ↓reduceDIte, Fintype.sum_prod_type]
      rw [Matrix.mul_apply, Fintype.sum_sigma, sum_single_wh z₂ _ fun _ h ↦ Finset.sum_eq_zero
          fun _ _ ↦ by simp [multiBlockExtSeqGauge, h],
        Fintype.sum_sigma, sum_single_wh t _ fun _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by
          simp [multiBlockExtSeqGauge, multiBlockSeqGauge, h]]
      simp only [multiBlockExtSeqGauge, multiBlockSeqGauge, ↓reduceDIte, Fintype.sum_prod_type,
        hleft, Finset.sum_mul, Finset.mul_sum]
      exact (sum4_swap_wh _).trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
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
  conv_lhs => simp only [weightedPartialTraceRight, hcyc]
  simp only [Matrix.mul_apply, multiBlockExtEmbed, weightedPartialTraceRight, Fintype.sum_sigma]
  rw [sum_single_wh z₂ _ fun _ h ↦ by simp [h]]; simp only [↓reduceDIte]
  simp_rw [show ∀ q : Fin (M b t z₂),
      (∑ z', ∑ p, (if hz : z₁ = z' then GM b t z₁ j₁ (hz ▸ p) else 0) * ∑ c, ∑ x,
        (w c x t : ℂ) * ∑ k, P b c x ⟨z', ⟨t, p, k⟩⟩ ⟨z₂, ⟨t, q, k⟩⟩) *
        Gi b t z₂ q j₂ = ∑ p, ∑ c, ∑ x, GM b t z₁ j₁ p * ((w c x t : ℂ) *
        ∑ k, P b c x ⟨z₁, ⟨t, p, k⟩⟩ ⟨z₂, ⟨t, q, k⟩⟩) * Gi b t z₂ q j₂ from fun _ ↦ by
    rw [sum_single_wh z₁ _ fun _ h ↦ by simp [Ne.symm h]]; simp only [↓reduceDIte, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp_rw [Finset.mul_sum, Finset.sum_mul]]
  refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_).trans (sum4_swap_wh _)
  rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **`GL`-invariance of `HasWeightedMultiBlockHaarCointegral w`** (for arbitrary weights `w`). -/
theorem hasWeightedMultiBlockHaarCointegral_regauge {w : Fin r → Fin s → Fin s → ℝ}
    (G : ∀ a x y, GL (Fin (M a x y)) ℂ) {L : MultiBlockLSymbols Nf M}
    (hH : HasWeightedMultiBlockHaarCointegral w L) :
    HasWeightedMultiBlockHaarCointegral w (regaugeMultiBlockLSymbols G L) := by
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
    have hτY : ∀ z, weightedBlockTrace w z Y = weightedBlockTrace w z X := fun z ↦
      Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun x _ ↦ congrArg _ (by
        let B : Matrix (Fin (M f x z)) _ ℂ := fun l₁ l₂ ↦ X f x ⟨z, l₁⟩ ⟨z, l₂⟩
        have htrB : (Gi f x z * B * GM f x z).trace = B.trace := by
          rw [Matrix.trace_mul_cycle, Units.mul_inv (G f x z), Matrix.one_mul]
        simpa only [Matrix.trace, Matrix.diag, show ∀ l, Y f x ⟨z, l⟩ ⟨z, l⟩ =
            (Gi f x z * B * GM f x z) l l from fun l ↦ by
          simp only [Y, Pi.mul_apply, Matrix.mul_apply, multiBlockExtEmbed, Fintype.sum_sigma]
          rw [sum_single_wh z _ fun _ h ↦ by simp [h]]; simp only [↓reduceDIte]
          exact Finset.sum_congr rfl fun _ _ ↦ congrArg (· * _) (by
            rw [sum_single_wh z _ fun _ h ↦ by simp [Ne.symm h]]; simp [B])] using htrB)
    funext b t
    rw [hcop, weightedPartialTraceRight_conj_extSeqGauge, hHaar Y]; ext ⟨z₁, j₁⟩ ⟨z₂, j₂⟩
    simp only [Matrix.mul_apply, multiBlockExtEmbed, multiBlockDiagScalar, Fintype.sum_sigma]
    rw [sum_single_wh z₂ _ fun _ h ↦ by simp [h]]; simp only [↓reduceDIte]
    by_cases hz : z₁ = z₂
    · subst hz; simp only [↓reduceDIte, hτY]
      rw [show (∑ p, (∑ z', ∑ q, (if h : z₁ = z' then GM b t z₁ j₁ (h ▸ q) else 0) *
          if h' : z' = z₁ then if q = h' ▸ p then weightedBlockTrace w z' X else 0 else 0) *
          Gi b t z₁ p j₂) = weightedBlockTrace w z₁ X * (GM b t z₁ * Gi b t z₁) j₁ j₂ by
        rw [Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by
          rw [sum_single_wh z₁ _ fun _ h ↦ by simp [Ne.symm h]]; simp only [↓reduceDIte]
          rw [sum_single_wh p _ fun _ h ↦ by simp [h]]; simp only [↓reduceIte]; ring,
        Units.mul_inv (G b t z₁), Matrix.one_apply]; by_cases hj : j₁ = j₂ <;> simp [hj]
    · simp only [hz, ↓reduceDIte]; exact Finset.sum_eq_zero fun _ _ ↦ mul_eq_zero_of_left
        (by rw [sum_single_wh z₁ _ fun _ h ↦ by simp [Ne.symm h]]; simp [hz]) _

/-- `MultiBlockWeightedHaarCoupledPentagonLocus w F` is `GL`-invariant under
`regaugeMultiBlockLSymbols`. -/
theorem multiBlockWeightedHaarCoupledPentagon_regauge_invariant (w : Fin r → Fin s → Fin s → ℝ)
    (F : FusionFSymbols Nf) (G : ∀ a x y, GL (Fin (M a x y)) ℂ) {L : MultiBlockLSymbols Nf M}
    (hL : L ∈ MultiBlockWeightedHaarCoupledPentagonLocus w F) :
    regaugeMultiBlockLSymbols G L ∈ MultiBlockWeightedHaarCoupledPentagonLocus w F :=
  ⟨multiBlockCoupledPentagon_regauge_invariant F G L hL.1,
    hasWeightedMultiBlockHaarCointegral_regauge G hL.2⟩

/-- Every unitarizable solution of `MultiBlockCoupledPentagon F` satisfies
`HasWeightedMultiBlockHaarCointegral w L`. -/
theorem hasWeightedMultiBlockHaarCointegral_of_isUnitarizable {w : Fin r → Fin s → Fin s → ℝ}
    {v : Fin s → ℝ} {e : Fin r} (hunit : IsFusionUnit Nf e)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    (htr1 : ∀ t : Fin s, weightedBlockTrace w (M := M) t 1 = 1)
    (hC : ∃ C : Fin r → Fin r → Fin s → Fin s → ℝ,
      (∀ b c x t z, w b t z * w c x t = C b c x z) ∧
      (∀ f x z, (∑ b, ∑ c, C b c x z * (Nf b c f : ℝ)) = w f x z))
    (hv : ∀ t, 0 < v t) (hw_nn : ∀ c x t, 0 ≤ w c x t)
    (hw_pos : ∀ c x t, 0 < M c x t → 0 < w c x t)
    {F : FusionFSymbols Nf} {L : MultiBlockLSymbols Nf M}
    (hPent : MultiBlockCoupledPentagon F L) (hUnit : IsUnitarizableMultiBlockLSymbol L) :
    HasWeightedMultiBlockHaarCointegral w L := by
  obtain ⟨L₀, hU₀, G, rfl⟩ := hUnit
  have hPent₀ : MultiBlockCoupledPentagon F L₀ := by
    have h1 := multiBlockCoupledPentagon_regauge F (fun a x y ↦ (G a x y)⁻¹) hPent
    rwa [regaugeMultiBlockLSymbols_mul, show (fun a x y ↦ (G a x y)⁻¹ * G a x y) = fun _ _ _ ↦ 1
      from funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ inv_mul_cancel _,
      regaugeMultiBlockLSymbols_one] at h1
  exact hasWeightedMultiBlockHaarCointegral_regauge G
    (hasWeightedMultiBlockHaarCointegral_of_isUnitary hunit hMe htr1 hC hv hw_nn hw_pos hPent₀ hU₀)

private theorem contAt_sum_wh {α ι : Type*} [TopologicalSpace α] {t : Finset ι} {f : ι → α → ℂ}
    {x : α} (hf : ∀ i ∈ t, ContinuousAt (f i) x) : ContinuousAt (fun y ↦ ∑ i ∈ t, f i y) x := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- **Relative closedness of `MultiBlockWeightedHaarCoupledPentagonLocus w F`** (for arbitrary
weights `w`). -/
theorem closure_weightedHaarCoupledPentagonLocus_inter_coupledPentagon
    (M : Fin r → Fin s → Fin s → ℕ) (w : Fin r → Fin s → Fin s → ℝ) (F : FusionFSymbols Nf) :
    closure (MultiBlockWeightedHaarCoupledPentagonLocus (M := M) w F) ∩
        MultiBlockCoupledPentagonLocus (M := M) F ⊆
      MultiBlockWeightedHaarCoupledPentagonLocus (M := M) w F := by
  rintro L ⟨hCl, hPentL⟩; refine ⟨hPentL, ?_⟩
  let S := MultiBlockWeightedHaarCoupledPentagonLocus (M := M) w F
  have hne : (𝓝[S] L).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hCl
  have htr1 : ∀ t : Fin s, weightedBlockTrace w (M := M) t 1 = 1 :=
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
  let G : MultiBlockLSymbols Nf M → ℂ := fun L' ↦ weightedPartialTraceRight w
    (multiBlockExtCoprod L' (Kfun L') X) b t ⟨z₁, j₁⟩ ⟨z₂, j₂⟩
  have hG_cont : ContinuousAt G L := by
    simp only [G, weightedPartialTraceRight, multiBlockExtCoprod_apply]
    exact contAt_sum_wh fun c _ ↦ contAt_sum_wh fun x _ ↦ continuousAt_const.mul
      (contAt_sum_wh fun k _ ↦ contAt_sum_wh fun f _ ↦ contAt_sum_wh fun μ _ ↦
        contAt_sum_wh fun l₁ _ ↦ contAt_sum_wh fun l₂ _ ↦
          ((hEntry b c x z₁ ⟨t, j₁, k⟩ ⟨f, l₁, μ⟩).continuousAt.mul continuousAt_const).mul
            (hKfun_cont b c x z₂ ⟨f, l₂, μ⟩ ⟨t, j₂, k⟩))
  have hG_const : G =ᶠ[𝓝[S] L] fun _ ↦
      multiBlockDiagScalar (fun z ↦ weightedBlockTrace w z X) b t ⟨z₁, j₁⟩ ⟨z₂, j₂⟩ := by
    filter_upwards [self_mem_nhdsWithin] with L' hL'
    obtain ⟨_, K', hLK', _, hHaar'⟩ := hL'.2; simp only [G, hKfun_eq L' K' hLK', hHaar' X]
  simpa only [G, hKfun_eq L K hLK] using tendsto_nhds_unique
    (hG_cont.tendsto.mono_left nhdsWithin_le_nhds) (tendsto_const_nhds.congr' hG_const.symm)

/-- **Coboundary-rescaled unitarity of `G`:** whenever two unitary multi-block `L`-symbols
`L₀, L₁` satisfy `L₁ = regaugeMultiBlockLSymbols G L₀` and `HasWeightedMultiBlockHaarCointegral w`
with nonnegative weights `w ≥ 0`, there exists `ρ : Fin s → ℝ` (`∀ t, 0 < ρ t`) such that every
block `(ρ x / ρ y) • G a x y` is unitary (at `s = 1`, `ρ 0 / ρ 0 = 1`, so `G` itself is unitary).
-/
theorem exists_coboundary_unitaryGauge_of_isUnitary_of_hasWeightedMultiBlockHaarCointegral
    {w : Fin r → Fin s → Fin s → ℝ} (hw_nn : ∀ c x t, 0 ≤ w c x t)
    {L₀ L₁ : MultiBlockLSymbols Nf M} (hU₀ : IsUnitaryMultiBlockLSymbol L₀)
    (hU₁ : IsUnitaryMultiBlockLSymbol L₁) (hH₀ : HasWeightedMultiBlockHaarCointegral w L₀)
    (G : ∀ a x y, GL (Fin (M a x y)) ℂ) (hreg : L₁ = regaugeMultiBlockLSymbols G L₀) :
    ∃ ρ : Fin s → ℝ, (∀ t, 0 < ρ t) ∧
      ∀ a x y, ((ρ x / ρ y : ℝ) : ℂ) • (G a x y).val ∈ Matrix.unitaryGroup (Fin (M a x y)) ℂ := by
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
  have hPR := congrArg (weightedPartialTraceRight w) (show multiBlockExtSeqGauge H H =
      multiBlockExtCoprod L₀ (fun a b x y ↦ (L₀ a b x y)ᴴ) Hext from funext fun b ↦
    funext fun c ↦ funext fun x ↦ by
      rw [multiBlockExtCoprod_embed]; ext ⟨_, _⟩ ⟨_, _⟩; simp only [multiBlockExtSeqGauge, hseq_eq])
  rw [hH₀.partialTraceRight_coprod (fun a b x y ↦ (hU₀ a b x y).2)] at hPR
  let rR : Fin s → ℝ := fun t ↦ ∑ f, ∑ x, w f x t *
    ∑ l : Fin (M f x t), ∑ l' : Fin (M f x t), ‖(G f x t).val l' l‖ ^ 2
  have hτH : ∀ t, weightedBlockTrace w t Hext = (rR t : ℂ) := fun t ↦ by
    simp only [weightedBlockTrace, Hext, multiBlockExtEmbed, H, GM, ↓reduceDIte, rR,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.ofReal_sum, Complex.ofReal_mul]
  have hr_pos : ∀ t : Fin s, 0 < rR t := fun t ↦ by
    have hnn : ∀ f x, 0 ≤ w f x t * ∑ l, ∑ l', ‖(G f x t).val l' l‖ ^ 2 :=
      fun f x ↦ mul_nonneg (hw_nn f x t)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    by_contra hle; push Not at hle
    have h0 := le_antisymm hle (Finset.sum_nonneg fun f _ ↦ Finset.sum_nonneg fun x _ ↦ hnn f x)
    have h1 := congrArg Complex.re (hH₀.1 t)
    simp only [weightedBlockTrace, Pi.one_apply, Matrix.one_apply_eq, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im, zero_mul,
      sub_zero, Complex.one_re] at h1
    refine zero_ne_one ((Finset.sum_eq_zero fun f _ ↦
      Finset.sum_eq_zero fun x _ ↦ ?_).symm.trans h1)
    rcases mul_eq_zero.mp (sum_eq_zero_wh (sum_eq_zero_wh h0 (fun f' ↦ Finset.sum_nonneg fun x' _ ↦
      hnn f' x') f) (hnn f) x) with hw | hs
    · rw [hw, zero_mul]
    · by_cases hm : M f x t = 0
      · rw [hm, Nat.cast_zero, mul_zero]
      · exfalso; let l₀ : Fin (M f x t) := ⟨0, Nat.pos_of_ne_zero hm⟩
        have hl : ∀ l', (G f x t).val l' l₀ = 0 := fun l' ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp
          (sum_eq_zero_wh (sum_eq_zero_wh hs (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) l₀)
            (fun _ ↦ sq_nonneg _) l'))
        have hi := congrFun (congrFun (Units.inv_mul (G f x t)) l₀) l₀
        simp only [Matrix.mul_apply, Matrix.one_apply_eq] at hi
        exact zero_ne_one ((Finset.sum_eq_zero fun l' _ ↦ by rw [hl l', mul_zero]).symm.trans hi)
  have hH_scalar : ∀ (b : Fin r) (t z : Fin s),
      (rR t : ℂ) • H b t z = (rR z : ℂ) • (1 : Matrix _ _ ℂ) := fun b t z ↦ by
    ext j₁ j₂; have h := congrFun (congrFun (congrFun (congrFun hPR b) t) ⟨z, j₁⟩) ⟨z, j₂⟩
    simp only [weightedPartialTraceRight, multiBlockExtSeqGauge, multiBlockSeqGauge,
      multiBlockDiagScalar, ↓reduceDIte, hτH] at h
    rw [show (∑ c, ∑ x, (w c x t : ℂ) * ∑ k, H b t z j₁ j₂ * H c x t k k) =
        (rR t : ℂ) * H b t z j₁ j₂ by
      rw [← hτH t]; simp only [weightedBlockTrace, Hext, multiBlockExtEmbed, ↓reduceDIte,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        rw [← Finset.mul_sum]; ring] at h
    simpa [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using h
  refine ⟨fun t ↦ Real.sqrt (rR t), fun t ↦ Real.sqrt_pos.mpr (hr_pos t), fun a x y ↦ ?_⟩
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul, div_mul_div_comm, Real.mul_self_sqrt (hr_pos x).le,
    Real.mul_self_sqrt (hr_pos y).le, Complex.ofReal_div, div_eq_inv_mul, ← smul_smul]
  change ((rR y : ℂ))⁻¹ • ((rR x : ℂ) • H a x y) = 1
  rw [hH_scalar a x y, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hr_pos y).ne'),
    one_smul]

/-- **Automatic coboundary-rescaled unitary gauge upgrade:** whenever two unitary multi-block
`L`-symbols `L₀, L₁` satisfy `L₁ = regaugeMultiBlockLSymbols G L₀` and
`HasWeightedMultiBlockHaarCointegral w L₀` with `w ≥ 0`, rescaling `G` by `√(r_x / r_y)` yields a
unitary gauge. -/
theorem exists_unitaryGauge_of_isUnitary_of_hasWeightedMultiBlockHaarCointegral
    {w : Fin r → Fin s → Fin s → ℝ} (hw_nn : ∀ c x t, 0 ≤ w c x t)
    {L₀ L₁ : MultiBlockLSymbols Nf M} (hU₀ : IsUnitaryMultiBlockLSymbol L₀)
    (hU₁ : IsUnitaryMultiBlockLSymbol L₁) (hH₀ : HasWeightedMultiBlockHaarCointegral w L₀)
    (G : ∀ a x y, GL (Fin (M a x y)) ℂ) (hreg : L₁ = regaugeMultiBlockLSymbols G L₀) :
    UnitaryMultiBlockLSymbolGaugeEquiv L₁ L₀ := by
  obtain ⟨ρ, hρ_pos, hUmem⟩ :=
    exists_coboundary_unitaryGauge_of_isUnitary_of_hasWeightedMultiBlockHaarCointegral
      hw_nn hU₀ hU₁ hH₀ G hreg
  let GM : MultiBlockBlockAlg M := fun a x y ↦ (G a x y).val
  let Gi : MultiBlockBlockAlg M := fun a x y ↦ ((G a x y)⁻¹).val
  let U : ∀ (a : Fin r) (x y : Fin s), Matrix.unitaryGroup (Fin (M a x y)) ℂ := fun a x y ↦
    ⟨((ρ x / ρ y : ℝ) : ℂ) • (G a x y).val, hUmem a x y⟩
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

end WeightedHaarProofs

end MPSTensor.MPOSymmetry
