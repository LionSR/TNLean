/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionSingleBlockCoproduct

/-!
# Haar cointegral and unitary gauge upgrade for single-block `L`-symbols

Establishes the Hopf-free Haar cointegral property for single-block solutions of the coupled
pentagon equation with arbitrary fusion multiplicities `Nf a b c : ℕ` and arbitrary single-block
action multiplicities `m a : ℕ`:

1. **Faithful tracial state `τ` and right partial trace `id ⊗ τ`:** defines
   `singleBlockBlockTraceState`, `singleBlockPairTraceState`, `singleBlockPartialTraceRight`, and
   `singleBlockTriplePartialTraceRight`, proving faithfulness
   (`singleBlockBlockTraceState_faithful`, `singleBlockPairTraceState_faithful`) and coproduct
   invariance `(τ ⊗ τ) ∘ Δ_L = τ` under left Frobenius reciprocity
   (`singleBlockPairTraceState_coprod`).
2. **6-step Kadison–Schwarz Haar cointegral for unitary `L`:** `hasHaarCointegral_of_isUnitary`
   proves `(id ⊗ τ)(Δ_L X) = τ(X) • 1` for every unitary solution `L` of
   `SingleBlockCoupledPentagon` with a fusion unit `e` (`m e = 1`), left Frobenius reciprocity, and
   duality-invariant multiplicities `m (dual a) = m a`, using coassociativity, `τ`-invariance,
   faithfulness, and the automatic left counit (`singleBlockCoprod_counit_left`).
3. **Haar-cointegral locus `HaarCoupledPentagonLocus F`:** proves `GL`-invariance
   (`hasHaarCointegral_regauge`, `haarCoupledPentagon_regauge_invariant`), inclusion of every
   unitarizable solution (`hasHaarCointegral_of_isUnitarizable`), and closedness inside
   `SingleBlockCoupledPentagonLocus F` (`closure_haarCoupledPentagonLocus_inter_coupledPentagon`).

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, §3 (`coupledpent`, lines 517–605);
Etingof–Nikshych–Ostrik 2005, Thm. 2.28.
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

/-! ### Faithful tracial state, partial trace, and Haar-cointegral locus -/

section HaarDefs

/-- Sum of squared single-block action multiplicities `∑_a m_a^2`. -/
def singleBlockDimSq {r : ℕ} (m : Fin r → ℕ) : ℕ :=
  ∑ a : Fin r, m a * m a

/-- Faithful tracial state `τ(X) = (∑_a m_a^2)⁻¹ ∑_a m_a tr(X_a)` on `SingleBlockBlockAlg m`. -/
def singleBlockBlockTraceState {r : ℕ} {m : Fin r → ℕ} (X : SingleBlockBlockAlg m) : ℂ :=
  ((singleBlockDimSq m : ℂ))⁻¹ * ∑ a : Fin r, (m a : ℂ) * (X a).trace

/-- Product tracial state `(τ ⊗ τ)(M)` on `SingleBlockPairAlg m`. -/
def singleBlockPairTraceState {r : ℕ} {m : Fin r → ℕ} (M : SingleBlockPairAlg m) : ℂ :=
  ((singleBlockDimSq m : ℂ) * (singleBlockDimSq m : ℂ))⁻¹ *
    ∑ a : Fin r, ∑ b : Fin r, (m a : ℂ) * (m b : ℂ) * (M a b).trace

/-- Right partial trace `(id ⊗ τ)(M)` mapping `SingleBlockPairAlg m` to `SingleBlockBlockAlg m`. -/
def singleBlockPartialTraceRight {r : ℕ} {m : Fin r → ℕ} (M : SingleBlockPairAlg m) :
    SingleBlockBlockAlg m :=
  fun a i i' ↦
    ((singleBlockDimSq m : ℂ))⁻¹ *
      ∑ b : Fin r, (m b : ℂ) * ∑ j : Fin (m b), M a b ⟨0, i, j⟩ ⟨0, i', j⟩

/-- Rightmost partial trace `(id ⊗ id ⊗ τ)(T)` from `SingleBlockTripleAlg m` to
`SingleBlockPairAlg m`. -/
def singleBlockTriplePartialTraceRight {r : ℕ} {m : Fin r → ℕ} (T : SingleBlockTripleAlg m) :
    SingleBlockPairAlg m :=
  fun a b p q ↦
    ((singleBlockDimSq m : ℂ))⁻¹ *
      ∑ c : Fin r, (m c : ℂ) * ∑ k : Fin (m c), T a b c (p.2.1, p.2.2, k) (q.2.1, q.2.2, k)

/-- A single-block `L`-symbol family is unitary when every block matrix `L^{a,b}` satisfies
`(L^{a,b})ᴴ L^{a,b} = 1` and `L^{a,b} (L^{a,b})ᴴ = 1`. -/
def IsUnitarySingleBlockLSymbol {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    (L : SingleBlockLSymbols Nf m) : Prop :=
  ∀ a b : Fin r, (L a b)ᴴ *ₘ L a b = 1 ∧ L a b *ₘ (L a b)ᴴ = 1

/-- A single-block `L`-symbol family is unitarizable when it is gauge-equivalent to a unitary
single-block `L`-symbol family. -/
def IsUnitarizableSingleBlockLSymbol {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    (L : SingleBlockLSymbols Nf m) : Prop :=
  ∃ L₀ : SingleBlockLSymbols Nf m,
    IsUnitarySingleBlockLSymbol L₀ ∧ SingleBlockLSymbolGaugeEquiv L L₀

/-- **Haar cointegral property:** `L` is invertible with inverse `K` and its coproduct `Δ_L`
satisfies `(id ⊗ τ)(Δ_L X) = τ(X) • 1` for every `X ∈ SingleBlockBlockAlg m`. -/
def HasHaarCointegral {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    (L : SingleBlockLSymbols Nf m) : Prop :=
  ∃ K : SingleBlockLSymbolInv Nf m,
    (∀ a b, L a b *ₘ K a b = 1) ∧
    (∀ a b, K a b *ₘ L a b = 1) ∧
    ∀ X : SingleBlockBlockAlg m,
      singleBlockPartialTraceRight (singleBlockCoprod L K X) =
        singleBlockBlockTraceState X • (1 : SingleBlockBlockAlg m)

/-- The locus of coupled-pentagon solutions carrying the Haar cointegral property. -/
def HaarCoupledPentagonLocus {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    (F : FusionFSymbols Nf) : Set (SingleBlockLSymbols Nf m) :=
  { L | L ∈ SingleBlockCoupledPentagonLocus F ∧ HasHaarCointegral L }

end HaarDefs

/-! ### Trace identities, Kadison–Schwarz Haar cointegral, and locus properties -/

section HaarProofs

/-- Any two-sided inverse of `L` is unique. -/
theorem singleBlockLSymbolInv_unique {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    {L : SingleBlockLSymbols Nf m} {K₁ K₂ : SingleBlockLSymbolInv Nf m}
    (hLK₁ : ∀ a b, L a b *ₘ K₁ a b = 1) (hK₂L : ∀ a b, K₂ a b *ₘ L a b = 1) :
    K₁ = K₂ := by
  funext a b
  calc K₁ a b = (K₂ a b *ₘ L a b) *ₘ K₁ a b := by rw [hK₂L, Matrix.one_mul]
    _ = K₂ a b *ₘ (L a b *ₘ K₁ a b) := by rw [Matrix.mul_assoc]
    _ = K₂ a b := by rw [hLK₁, Matrix.mul_one]

/-- Every unitary single-block `L`-symbol is invertible. -/
theorem isInvertibleSingleBlockLSymbol_of_isUnitary {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    {m : Fin r → ℕ} {L : SingleBlockLSymbols Nf m} (hU : IsUnitarySingleBlockLSymbol L) :
    IsInvertibleSingleBlockLSymbol L :=
  fun a b ↦ ⟨(L a b)ᴴ, (hU a b).2, (hU a b).1⟩

/-- If `HasHaarCointegral L`, then `(id ⊗ τ)(Δ_L X) = τ(X) • 1` holds for any inverse `K` of `L`. -/
theorem HasHaarCointegral.partialTraceRight_coprod {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    {m : Fin r → ℕ} {L : SingleBlockLSymbols Nf m} (hH : HasHaarCointegral L)
    {K : SingleBlockLSymbolInv Nf m} (hLK : ∀ a b, L a b *ₘ K a b = 1)
    (X : SingleBlockBlockAlg m) :
    singleBlockPartialTraceRight (singleBlockCoprod L K X) =
      singleBlockBlockTraceState X • (1 : SingleBlockBlockAlg m) := by
  obtain ⟨K₀, _, hK₀L, hEq⟩ := hH
  rw [singleBlockLSymbolInv_unique hLK hK₀L]; exact hEq X

theorem singleBlockDimSq_pos {r : ℕ} {m : Fin r → ℕ} {a : Fin r} (ha : 0 < m a) :
    0 < singleBlockDimSq m :=
  lt_of_lt_of_le (Nat.mul_pos ha ha)
    (Finset.single_le_sum (f := fun x ↦ m x * m x) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a))

theorem singleBlockBlockTraceState_one {r : ℕ} {m : Fin r → ℕ} (hpos : 0 < singleBlockDimSq m) :
    singleBlockBlockTraceState (1 : SingleBlockBlockAlg m) = 1 := by
  have hne : (singleBlockDimSq m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  simp only [singleBlockBlockTraceState, Pi.one_apply, Matrix.trace_one, Fintype.card_fin]
  have hsum : (∑ a : Fin r, (m a : ℂ) * (m a : ℂ)) = (singleBlockDimSq m : ℂ) := by
    simp [singleBlockDimSq, Nat.cast_sum, Nat.cast_mul]
  rw [hsum, inv_mul_cancel₀ hne]

theorem singleBlockBlockTraceState_eq_pairTrace_partialTrace {r : ℕ} {m : Fin r → ℕ}
    (M : SingleBlockPairAlg m) :
    singleBlockBlockTraceState (singleBlockPartialTraceRight M) = singleBlockPairTraceState M := by
  simp only [singleBlockBlockTraceState, singleBlockPairTraceState, singleBlockPartialTraceRight,
    Matrix.trace, Matrix.diag, Fintype.sum_sigma, Fin.sum_univ_one, Fintype.sum_prod_type]
  rw [mul_inv, mul_assoc]; congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hL : (m a : ℂ) * ∑ i : Fin (m a), ((singleBlockDimSq m : ℂ))⁻¹ *
      ∑ b : Fin r, (m b : ℂ) * ∑ j : Fin (m b), M a b ⟨0, i, j⟩ ⟨0, i, j⟩ =
      ((singleBlockDimSq m : ℂ))⁻¹ * ∑ b : Fin r, (m a : ℂ) * (m b : ℂ) *
        ∑ i : Fin (m a), ∑ j : Fin (m b), M a b ⟨0, i, j⟩ ⟨0, i, j⟩ := by
    rw [Finset.mul_sum, Finset.mul_sum]
    have h1 : ∀ i : Fin (m a),
        (m a : ℂ) * (((singleBlockDimSq m : ℂ))⁻¹ *
          ∑ b : Fin r, (m b : ℂ) * ∑ j : Fin (m b), M a b ⟨0, i, j⟩ ⟨0, i, j⟩) =
        ∑ b : Fin r, ((singleBlockDimSq m : ℂ))⁻¹ *
          ((m a : ℂ) * (m b : ℂ) * ∑ j : Fin (m b), M a b ⟨0, i, j⟩ ⟨0, i, j⟩) := fun i ↦ by
      rw [← mul_assoc, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    simp_rw [h1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
  exact hL

theorem singleBlockBlockTraceState_faithful {r : ℕ} {m : Fin r → ℕ}
    (hpos : 0 < singleBlockDimSq m) {X : SingleBlockBlockAlg m}
    (hzero : singleBlockBlockTraceState (fun a ↦ (X a)ᴴ * X a) = 0) :
    X = 0 := by
  have hne : (singleBlockDimSq m : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr hpos.ne')
  have hsum0 : (∑ a : Fin r, (m a : ℂ) * ((X a)ᴴ * X a).trace) = 0 :=
    (mul_eq_zero.mp hzero).resolve_left hne
  have hre := congrArg Complex.re hsum0
  have hre_eq : (∑ a : Fin r, (m a : ℂ) * ((X a)ᴴ * X a).trace).re =
      ∑ a : Fin r, (m a : ℝ) * ∑ i : Fin (m a), ∑ j : Fin (m a), ‖X a j i‖ ^ 2 := by
    simp only [Complex.re_sum, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      zero_mul, sub_zero, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  rw [hre_eq, Complex.zero_re] at hre
  have hterm : ∀ a ∈ Finset.univ, (m a : ℝ) * ∑ i : Fin (m a), ∑ j : Fin (m a),
      ‖X a j i‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hre
  funext a; ext j i
  have hm : 0 < m a := Nat.pos_of_ne_zero fun h0 ↦ by have := j.isLt; omega
  have hinner : ∑ i' : Fin (m a), ∑ j' : Fin (m a), ‖X a j' i'‖ ^ 2 = 0 :=
    (mul_eq_zero.mp (hterm a (Finset.mem_univ a))).resolve_left (Nat.cast_ne_zero.mpr hm.ne')
  have hi : ∑ j' : Fin (m a), ‖X a j' i‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hinner i (Finset.mem_univ i)
  have hj : ‖X a j i‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hi j (Finset.mem_univ j)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)

theorem singleBlockPairTraceState_faithful {r : ℕ} {m : Fin r → ℕ}
    (hpos : 0 < singleBlockDimSq m) {M : SingleBlockPairAlg m}
    (hzero : singleBlockPairTraceState (fun a b ↦ (M a b)ᴴ * M a b) = 0) :
    M = 0 := by
  have hne : ((singleBlockDimSq m : ℂ) * (singleBlockDimSq m : ℂ))⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hpos.ne') (Nat.cast_ne_zero.mpr hpos.ne'))
  have hsum0 : (∑ a : Fin r, ∑ b : Fin r, (m a : ℂ) * (m b : ℂ) * ((M a b)ᴴ * M a b).trace) = 0 :=
    (mul_eq_zero.mp hzero).resolve_left hne
  have hre := congrArg Complex.re hsum0
  have hre_eq :
      (∑ a : Fin r, ∑ b : Fin r, (m a : ℂ) * (m b : ℂ) * ((M a b)ᴴ * M a b).trace).re =
      ∑ a : Fin r, ∑ b : Fin r, (m a : ℝ) * (m b : ℝ) *
        ∑ p, ∑ q, ‖M a b q p‖ ^ 2 := by
    simp only [Complex.re_sum, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Complex.mul_re, Complex.mul_im, Complex.natCast_re,
      Complex.natCast_im, zero_mul, mul_zero, add_zero, sub_zero, Complex.star_def,
      Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hre_eq, Complex.zero_re] at hre
  have hnonneg : ∀ a ∈ Finset.univ, 0 ≤ ∑ b : Fin r, (m a : ℝ) * (m b : ℝ) *
      ∑ p, ∑ q, ‖M a b q p‖ ^ 2 := fun a _ ↦
    Finset.sum_nonneg fun b _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  funext a b; ext q p
  have hma : 0 < m a := Nat.pos_of_ne_zero fun h0 ↦ by have : q.2.1.val < m a := q.2.1.isLt; omega
  have hmb : 0 < m b := Nat.pos_of_ne_zero fun h0 ↦ by have : q.2.2.val < m b := q.2.2.isLt; omega
  have ha0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hre a (Finset.mem_univ a)
  have hb0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp
    ha0 b (Finset.mem_univ b)
  have hinner : ∑ p', ∑ q', ‖M a b q' p'‖ ^ 2 = 0 :=
    (mul_eq_zero.mp hb0).resolve_left
      (mul_ne_zero (Nat.cast_ne_zero.mpr hma.ne') (Nat.cast_ne_zero.mpr hmb.ne'))
  have hp0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hinner p (Finset.mem_univ p)
  have hq0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
    hp0 q (Finset.mem_univ q)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hq0)

/-- **Coproduct invariance of `τ`:** `(τ ⊗ τ)(Δ_L X) = τ(X)` for every invertible `L` under left
Frobenius reciprocity `Nf a b c = Nf (dual a) c b` and `m (dual a) = m a`. -/
theorem singleBlockPairTraceState_coprod {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    {dual : Fin r → Fin r}
    (hfrob : ∀ a b c : Fin r, Nf a b c = Nf (dual a) c b)
    (hdual_m : ∀ a : Fin r, m (dual a) = m a)
    {L : SingleBlockLSymbols Nf m} {K : SingleBlockLSymbolInv Nf m}
    (hLK : ∀ a b, L a b *ₘ K a b = 1) (hKL : ∀ a b, K a b *ₘ L a b = 1)
    (X : SingleBlockBlockAlg m) :
    singleBlockPairTraceState (singleBlockCoprod L K X) = singleBlockBlockTraceState X := by
  have hInv : IsInvertibleSingleBlockLSymbol L := fun a b ↦ ⟨K a b, hLK a b, hKL a b⟩
  have htr : ∀ a b : Fin r,
      (singleBlockCoprod L K X a b).trace = ∑ c : Fin r, (Nf a b c : ℂ) * (X c).trace := by
    intro a b
    have hcyc : (singleBlockCoprod L K X a b).trace = (singleBlockFusDiag Nf X a b).trace := by
      calc (L a b *ₘ singleBlockFusDiag Nf X a b *ₘ K a b).trace
          = (K a b *ₘ (L a b *ₘ singleBlockFusDiag Nf X a b)).trace := Matrix.trace_mul_comm _ _
        _ = ((K a b *ₘ L a b) *ₘ singleBlockFusDiag Nf X a b).trace := by rw [Matrix.mul_assoc]
        _ = (singleBlockFusDiag Nf X a b).trace := by rw [hKL a b, Matrix.one_mul]
    rw [hcyc]
    simp only [Matrix.trace, Matrix.diag, singleBlockFusDiag, ↓reduceDIte, ↓reduceIte,
      Fintype.sum_sigma, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.sum_mul, mul_comm]
  by_cases hD0 : singleBlockDimSq m = 0
  · simp [singleBlockPairTraceState, singleBlockBlockTraceState, hD0]
  · have hDne : (singleBlockDimSq m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD0
    simp only [singleBlockPairTraceState, singleBlockBlockTraceState, htr]
    have hsum :
        (∑ a : Fin r, ∑ b : Fin r,
          (m a : ℂ) * (m b : ℂ) * ∑ c : Fin r, (Nf a b c : ℂ) * (X c).trace) =
          (singleBlockDimSq m : ℂ) * ∑ c : Fin r, (m c : ℂ) * (X c).trace := by
      have h1 : ∀ a : Fin r,
          (∑ b : Fin r, (m a : ℂ) * (m b : ℂ) * ∑ c : Fin r, (Nf a b c : ℂ) * (X c).trace) =
            ∑ c : Fin r, ((m a : ℂ) * (m a : ℂ)) * ((m c : ℂ) * (X c).trace) := fun a ↦ by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        have hcard : (∑ b : Fin r, (m b : ℂ) * (Nf (dual a) c b : ℂ)) =
            (m (dual a) : ℂ) * (m c : ℂ) := by
          exact_mod_cast card_fusionAction_eq_mul_of_isInvertible hInv (dual a) c
        calc (∑ b : Fin r, (m a : ℂ) * (m b : ℂ) * ((Nf a b c : ℂ) * (X c).trace))
            = (m a : ℂ) * (X c).trace * ∑ b : Fin r, (m b : ℂ) * (Nf (dual a) c b : ℂ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ ↦ by rw [hfrob a b c]; ring
          _ = (m a : ℂ) * (X c).trace * ((m (dual a) : ℂ) * (m c : ℂ)) := by rw [hcard]
          _ = ((m a : ℂ) * (m a : ℂ)) * ((m c : ℂ) * (X c).trace) := by rw [hdual_m a]; ring
      simp_rw [h1]; rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [← Finset.sum_mul]; congr 1; simp [singleBlockDimSq, Nat.cast_sum, Nat.cast_mul]
    rw [hsum]; field_simp [hDne]

theorem singleBlockTriplePartialTraceRight_coprodLeft {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    {m : Fin r → ℕ} (L : SingleBlockLSymbols Nf m) (K : SingleBlockLSymbolInv Nf m)
    (M : SingleBlockPairAlg m) :
    singleBlockTriplePartialTraceRight (singleBlockCoprodLeft L K M) =
      singleBlockCoprod L K (singleBlockPartialTraceRight M) := by
  funext a b; ext ⟨z₁, i, j⟩ ⟨z₂, i', j'⟩
  obtain rfl : z₁ = 0 := Fin.eq_zero z₁; obtain rfl : z₂ = 0 := Fin.eq_zero z₂
  rw [singleBlockCoprod_apply]
  simp only [singleBlockTriplePartialTraceRight, singleBlockCoprodLeft,
    singleBlockPartialTraceRight]
  have h1 : ∀ c : Fin r,
      ((singleBlockDimSq m : ℂ))⁻¹ * ((m c : ℂ) * ∑ k : Fin (m c),
        ∑ v : Fin r, ∑ η : Fin (Nf a b v), ∑ n : Fin (m v), ∑ n' : Fin (m v),
          L a b ⟨0, i, j⟩ ⟨v, n, η⟩ * M v c ⟨0, n, k⟩ ⟨0, n', k⟩ *
            K a b ⟨v, n', η⟩ ⟨0, i', j'⟩) =
      ∑ v : Fin r, ∑ η : Fin (Nf a b v), ∑ n : Fin (m v), ∑ n' : Fin (m v),
        ((singleBlockDimSq m : ℂ))⁻¹ * ((m c : ℂ) * ∑ k : Fin (m c),
          L a b ⟨0, i, j⟩ ⟨v, n, η⟩ * M v c ⟨0, n, k⟩ ⟨0, n', k⟩ *
            K a b ⟨v, n', η⟩ ⟨0, i', j'⟩) := fun c ↦ by
    have hk : ∀ (f : Fin (m c) → (v : Fin r) → Fin (Nf a b v) → Fin (m v) → Fin (m v) → ℂ),
        (∑ k, ∑ v, ∑ η, ∑ n, ∑ n', f k v η n n') = ∑ v, ∑ η, ∑ n, ∑ n', ∑ k, f k v η n n' :=
      fun _ ↦ Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
          (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)))
    rw [hk]; simp_rw [Finset.mul_sum]
  rw [Finset.mul_sum, Finset.sum_congr rfl fun c _ ↦ h1 c]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun v _ ↦ Finset.sum_comm.trans
    (Finset.sum_congr rfl fun η _ ↦ Finset.sum_comm.trans (Finset.sum_congr rfl fun n _ ↦
      Finset.sum_comm.trans (Finset.sum_congr rfl fun n' _ ↦ ?_))))
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  conv_rhs => rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

theorem singleBlockPartialTraceRight_triplePartialTraceRight_coprodRight {r : ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ} {dual : Fin r → Fin r}
    (hfrob : ∀ a b c : Fin r, Nf a b c = Nf (dual a) c b)
    (hdual_m : ∀ a : Fin r, m (dual a) = m a)
    {L : SingleBlockLSymbols Nf m} {K : SingleBlockLSymbolInv Nf m}
    (hLK : ∀ a b, L a b *ₘ K a b = 1) (hKL : ∀ a b, K a b *ₘ L a b = 1)
    (M : SingleBlockPairAlg m) :
    singleBlockPartialTraceRight (singleBlockTriplePartialTraceRight (singleBlockCoprodRight L K M))
      = singleBlockPartialTraceRight M := by
  funext a; ext i i'
  let Y : SingleBlockBlockAlg m := fun f l l' ↦ M a f ⟨0, i, l⟩ ⟨0, i', l'⟩
  have hLHS :
      singleBlockPartialTraceRight
        (singleBlockTriplePartialTraceRight (singleBlockCoprodRight L K M)) a i i' =
      singleBlockPairTraceState (singleBlockCoprod L K Y) := by
    rw [← singleBlockBlockTraceState_eq_pairTrace_partialTrace]
    simp only [singleBlockPartialTraceRight, singleBlockTriplePartialTraceRight,
      singleBlockBlockTraceState, Matrix.trace, Matrix.diag]
    refine congrArg _ (Finset.sum_congr rfl fun b _ ↦
      congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_))
    refine congrArg _ (Finset.sum_congr rfl fun c _ ↦
      congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_))
    rw [singleBlockCoprod_apply]; rfl
  rw [hLHS, singleBlockPairTraceState_coprod hfrob hdual_m hLK hKL Y]
  rfl

private theorem singleBlockCoprod_mul_of_inv {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    {m : Fin r → ℕ} {L : SingleBlockLSymbols Nf m} {K : SingleBlockLSymbolInv Nf m}
    (hKL : ∀ a b, K a b *ₘ L a b = 1) (X Y : SingleBlockBlockAlg m) (a b : Fin r) :
    singleBlockCoprod L K (X * Y) a b =
      singleBlockCoprod L K X a b * singleBlockCoprod L K Y a b := by
  simp only [singleBlockCoprod, singleBlockFusDiag_mul]
  calc L a b *ₘ (singleBlockFusDiag Nf X a b *ₘ singleBlockFusDiag Nf Y a b) *ₘ K a b
      = L a b *ₘ (singleBlockFusDiag Nf X a b *ₘ ((K a b *ₘ L a b) *ₘ
          singleBlockFusDiag Nf Y a b)) *ₘ K a b := by rw [hKL a b, Matrix.one_mul]
    _ = (L a b *ₘ singleBlockFusDiag Nf X a b *ₘ K a b) *ₘ
          (L a b *ₘ singleBlockFusDiag Nf Y a b *ₘ K a b) := by simp only [Matrix.mul_assoc]

private theorem singleBlockCoprod_conjTranspose_of_unitary {r : ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ} {L : SingleBlockLSymbols Nf m}
    (X : SingleBlockBlockAlg m) (a b : Fin r) :
    singleBlockCoprod L (fun x y ↦ (L x y)ᴴ) (fun c ↦ (X c)ᴴ) a b =
      (singleBlockCoprod L (fun x y ↦ (L x y)ᴴ) X a b)ᴴ := by
  simp only [singleBlockCoprod, singleBlockFusDiag_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

private theorem singleBlockPartialTraceRight_conjTranspose {r : ℕ} {m : Fin r → ℕ}
    (M : SingleBlockPairAlg m) (a : Fin r) :
    singleBlockPartialTraceRight (fun x y ↦ (M x y)ᴴ) a =
      (singleBlockPartialTraceRight M a)ᴴ := by
  ext i i'
  simp only [singleBlockPartialTraceRight, Matrix.conjTranspose_apply, star_mul', star_inv₀,
    star_sum, Complex.star_def, Complex.conj_natCast]

private theorem singleBlockPartialTraceRight_mul_kronOne {r : ℕ} {m : Fin r → ℕ}
    (M : SingleBlockPairAlg m) (Y : SingleBlockBlockAlg m) (a : Fin r) :
    singleBlockPartialTraceRight (fun x y ↦ M x y * singleBlockSeqKron Y 1 x y) a =
      singleBlockPartialTraceRight M a * Y a := by
  ext i i'
  simp only [singleBlockPartialTraceRight, Matrix.mul_apply, singleBlockSeqKron, Pi.one_apply,
    Matrix.one_apply, Fintype.sum_sigma, Fin.sum_univ_one, Fintype.sum_prod_type]
  have hinner : ∀ (b : Fin r) (j : Fin (m b)),
      (∑ i₁ : Fin (m a), ∑ j₁ : Fin (m b),
        M a b ⟨0, i, j⟩ ⟨0, i₁, j₁⟩ * (Y a i₁ i' * if j₁ = j then 1 else 0)) =
      ∑ i₁ : Fin (m a), M a b ⟨0, i, j⟩ ⟨0, i₁, j⟩ * Y a i₁ i' := fun b j ↦ by
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · simp
    · intro j₁ _ hj₁; simp [hj₁]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  simp_rw [hinner]
  rw [Finset.mul_sum]
  have hstep : ∀ b : Fin r,
      ((singleBlockDimSq m : ℂ))⁻¹ * ((m b : ℂ) * ∑ j : Fin (m b),
        ∑ i₁ : Fin (m a), M a b ⟨0, i, j⟩ ⟨0, i₁, j⟩ * Y a i₁ i') =
      ∑ i₁ : Fin (m a), ((singleBlockDimSq m : ℂ))⁻¹ * ((m b : ℂ) *
        ∑ j : Fin (m b), M a b ⟨0, i, j⟩ ⟨0, i₁, j⟩) * Y a i₁ i' := fun b ↦ by
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [← Finset.sum_mul]; ring
  simp_rw [hstep]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum]

private theorem singleBlockPartialTraceRight_kronOne_mul {r : ℕ} {m : Fin r → ℕ}
    (Y : SingleBlockBlockAlg m) (M : SingleBlockPairAlg m) (a : Fin r) :
    singleBlockPartialTraceRight (fun x y ↦ singleBlockSeqKron Y 1 x y * M x y) a =
      Y a * singleBlockPartialTraceRight M a := by
  ext i i'
  simp only [singleBlockPartialTraceRight, Matrix.mul_apply, singleBlockSeqKron, Pi.one_apply,
    Matrix.one_apply, Fintype.sum_sigma, Fin.sum_univ_one, Fintype.sum_prod_type]
  have hinner : ∀ (b : Fin r) (j : Fin (m b)),
      (∑ i₁ : Fin (m a), ∑ j₁ : Fin (m b),
        (Y a i i₁ * if j = j₁ then 1 else 0) * M a b ⟨0, i₁, j₁⟩ ⟨0, i', j⟩) =
      ∑ i₁ : Fin (m a), Y a i i₁ * M a b ⟨0, i₁, j⟩ ⟨0, i', j⟩ := fun b j ↦ by
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · simp
    · intro j₁ _ hj₁; simp [Ne.symm hj₁]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  simp_rw [hinner]
  rw [Finset.mul_sum]
  have hstep : ∀ b : Fin r,
      ((singleBlockDimSq m : ℂ))⁻¹ * ((m b : ℂ) * ∑ j : Fin (m b),
        ∑ i₁ : Fin (m a), Y a i i₁ * M a b ⟨0, i₁, j⟩ ⟨0, i', j⟩) =
      ∑ i₁ : Fin (m a), Y a i i₁ * (((singleBlockDimSq m : ℂ))⁻¹ * ((m b : ℂ) *
        ∑ j : Fin (m b), M a b ⟨0, i₁, j⟩ ⟨0, i', j⟩)) := fun b ↦ by
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [← Finset.mul_sum]; ring
  simp_rw [hstep]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]

private theorem singleBlockPartialTraceRight_seqKron {r : ℕ} {m : Fin r → ℕ}
    (X Y : SingleBlockBlockAlg m) :
    singleBlockPartialTraceRight (singleBlockSeqKron X Y) =
      singleBlockBlockTraceState Y • X := by
  funext a; ext i i'
  simp only [singleBlockPartialTraceRight, singleBlockSeqKron, Pi.smul_apply, Matrix.smul_apply,
    smul_eq_mul, singleBlockBlockTraceState, Matrix.trace, Matrix.diag]
  have h1 : ∀ b : Fin r, (m b : ℂ) * ∑ j : Fin (m b), X a i i' * Y b j j =
      X a i i' * ((m b : ℂ) * ∑ j : Fin (m b), Y b j j) := fun b ↦ by
    rw [← Finset.mul_sum]; ring
  simp_rw [h1, ← Finset.mul_sum]; ring

private theorem kadisonSchwarz_diff_zero {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    {dual : Fin r → Fin r}
    (hfrob : ∀ a b c : Fin r, Nf a b c = Nf (dual a) c b)
    (hdual_m : ∀ a : Fin r, m (dual a) = m a)
    (hpos : 0 < singleBlockDimSq m)
    {L : SingleBlockLSymbols Nf m} (hU : IsUnitarySingleBlockLSymbol L)
    {Z : SingleBlockBlockAlg m}
    (hPZ : singleBlockPartialTraceRight (singleBlockCoprod L (fun a b ↦ (L a b)ᴴ) Z) = Z) :
    singleBlockCoprod L (fun a b ↦ (L a b)ᴴ) Z = singleBlockSeqKron Z 1 := by
  let K : SingleBlockLSymbolInv Nf m := fun a b ↦ (L a b)ᴴ
  have hLK : ∀ a b, L a b *ₘ K a b = 1 := fun a b ↦ (hU a b).2
  have hKL : ∀ a b, K a b *ₘ L a b = 1 := fun a b ↦ (hU a b).1
  have hPZh : singleBlockPartialTraceRight (singleBlockCoprod L K (fun c ↦ (Z c)ᴴ)) =
      fun c ↦ (Z c)ᴴ := by
    funext a
    calc singleBlockPartialTraceRight (singleBlockCoprod L K (fun c ↦ (Z c)ᴴ)) a
        = singleBlockPartialTraceRight (fun x y ↦ (singleBlockCoprod L K Z x y)ᴴ) a := by
          congr 1; funext x y; exact singleBlockCoprod_conjTranspose_of_unitary Z x y
      _ = (singleBlockPartialTraceRight (singleBlockCoprod L K Z) a)ᴴ :=
          singleBlockPartialTraceRight_conjTranspose _ a
      _ = (Z a)ᴴ := by rw [hPZ]
  let D : SingleBlockPairAlg m := fun a b ↦ singleBlockCoprod L K Z a b - singleBlockSeqKron Z 1 a b
  let T1 : SingleBlockPairAlg m := singleBlockCoprod L K (fun c ↦ (Z c)ᴴ * Z c)
  let T2 : SingleBlockPairAlg m :=
    fun a b ↦ singleBlockCoprod L K (fun c ↦ (Z c)ᴴ) a b * singleBlockSeqKron Z 1 a b
  let T3 : SingleBlockPairAlg m :=
    fun a b ↦ singleBlockSeqKron (fun c ↦ (Z c)ᴴ) 1 a b * singleBlockCoprod L K Z a b
  let T4 : SingleBlockPairAlg m := singleBlockSeqKron (fun c ↦ (Z c)ᴴ * Z c) 1
  have hDexp : ∀ a b, (D a b)ᴴ * D a b = T1 a b - T2 a b - T3 a b + T4 a b := fun a b ↦ by
    have h1 : (singleBlockCoprod L K Z a b)ᴴ * singleBlockCoprod L K Z a b = T1 a b := by
      rw [← singleBlockCoprod_conjTranspose_of_unitary Z a b, ← singleBlockCoprod_mul_of_inv hKL]
      rfl
    have h2 : (singleBlockCoprod L K Z a b)ᴴ * singleBlockSeqKron Z 1 a b = T2 a b := by
      rw [← singleBlockCoprod_conjTranspose_of_unitary Z a b]
    have h1h : (fun c ↦ ((1 : SingleBlockBlockAlg m) c)ᴴ) = (1 : SingleBlockBlockAlg m) :=
      funext fun _ ↦ Matrix.conjTranspose_one
    have h3 : (singleBlockSeqKron Z 1 a b)ᴴ * singleBlockCoprod L K Z a b = T3 a b := by
      rw [singleBlockSeqKron_conjTranspose, h1h]
    have h4 : (singleBlockSeqKron Z 1 a b)ᴴ * singleBlockSeqKron Z 1 a b = T4 a b := by
      rw [singleBlockSeqKron_conjTranspose, h1h, singleBlockSeqKron_mul, mul_one]; rfl
    simp only [D, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, h1, h2, h3, h4]
    abel
  have hD_norm : singleBlockPairTraceState (fun a b ↦ (D a b)ᴴ * D a b) = 0 := by
    have htr_lin :
        singleBlockPairTraceState (fun a b ↦ (D a b)ᴴ * D a b) =
          singleBlockPairTraceState T1 - singleBlockPairTraceState T2 -
            singleBlockPairTraceState T3 + singleBlockPairTraceState T4 := by
      simp only [singleBlockPairTraceState, hDexp, Matrix.trace_add, Matrix.trace_sub, mul_add,
        mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hτ1 : singleBlockPairTraceState T1 =
        singleBlockBlockTraceState (fun c ↦ (Z c)ᴴ * Z c) :=
      singleBlockPairTraceState_coprod hfrob hdual_m hLK hKL _
    have hτ2 : singleBlockPairTraceState T2 =
        singleBlockBlockTraceState (fun c ↦ (Z c)ᴴ * Z c) := by
      rw [← singleBlockBlockTraceState_eq_pairTrace_partialTrace]
      congr 1; funext a
      rw [singleBlockPartialTraceRight_mul_kronOne, congrFun hPZh a]
    have hτ3 : singleBlockPairTraceState T3 =
        singleBlockBlockTraceState (fun c ↦ (Z c)ᴴ * Z c) := by
      rw [← singleBlockBlockTraceState_eq_pairTrace_partialTrace]
      congr 1; funext a
      rw [singleBlockPartialTraceRight_kronOne_mul, congrFun hPZ a]
    have hτ4 : singleBlockPairTraceState T4 =
        singleBlockBlockTraceState (fun c ↦ (Z c)ᴴ * Z c) := by
      rw [← singleBlockBlockTraceState_eq_pairTrace_partialTrace,
        singleBlockPartialTraceRight_seqKron, singleBlockBlockTraceState_one hpos, one_smul]
    rw [htr_lin, hτ1, hτ2, hτ3, hτ4]; ring
  have h0 := singleBlockPairTraceState_faithful hpos hD_norm
  funext a b; exact sub_eq_zero.mp (congrFun (congrFun h0 a) b)

/-- **6-step Kadison–Schwarz Haar cointegral for unitary `L`:** every unitary solution of the
single-block coupled pentagon equation (with fusion unit `e`, `m e = 1`, left Frobenius reciprocity,
and `m (dual a) = m a`) satisfies `HasHaarCointegral L`, i.e., `(id ⊗ τ)(Δ_L X) = τ(X) • 1`. -/
theorem hasHaarCointegral_of_isUnitary {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    {e : Fin r} {dual : Fin r → Fin r}
    (hunit : IsFusionUnit Nf e) (hme : m e = 1)
    (hfrob : ∀ a b c : Fin r, Nf a b c = Nf (dual a) c b)
    (hdual_m : ∀ a : Fin r, m (dual a) = m a)
    {F : FusionFSymbols Nf} {L : SingleBlockLSymbols Nf m}
    (hPent : SingleBlockCoupledPentagon F L) (hU : IsUnitarySingleBlockLSymbol L) :
    HasHaarCointegral L := by
  let K : SingleBlockLSymbolInv Nf m := fun a b ↦ (L a b)ᴴ
  have hLK : ∀ a b, L a b *ₘ K a b = 1 := fun a b ↦ (hU a b).2
  have hKL : ∀ a b, K a b *ₘ L a b = 1 := fun a b ↦ (hU a b).1
  have hpos : 0 < singleBlockDimSq m := singleBlockDimSq_pos (a := e) (by omega)
  refine ⟨K, hLK, hKL, fun X ↦ ?_⟩
  let Z : SingleBlockBlockAlg m := singleBlockPartialTraceRight (singleBlockCoprod L K X)
  have hPZ : singleBlockPartialTraceRight (singleBlockCoprod L K Z) = Z := by
    have hco := congrArg (singleBlockPartialTraceRight ∘ singleBlockTriplePartialTraceRight)
      (singleBlockCoprod_coassoc hLK hKL hPent X)
    dsimp only [Function.comp_apply] at hco
    rwa [singleBlockTriplePartialTraceRight_coprodLeft,
      singleBlockPartialTraceRight_triplePartialTraceRight_coprodRight hfrob hdual_m hLK hKL] at hco
  have hτZ : singleBlockBlockTraceState Z = singleBlockBlockTraceState X := by
    rw [singleBlockBlockTraceState_eq_pairTrace_partialTrace,
      singleBlockPairTraceState_coprod hfrob hdual_m hLK hKL]
  have hDZ : singleBlockCoprod L K Z = singleBlockSeqKron Z 1 :=
    kadisonSchwarz_diff_zero hfrob hdual_m hpos hU hPZ
  let ie : Fin (m e) := ⟨0, by omega⟩
  let c₀ : ℂ := Z e ie ie
  have hZ_scalar : Z = c₀ • (1 : SingleBlockBlockAlg m) := by
    funext c; ext k k'
    have hc := singleBlockCoprod_counit_left hunit hme ie hLK hKL hPent Z c k k'
    rw [hDZ] at hc
    simpa [c₀, singleBlockSeqKron, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul] using hc.symm
  have hZe : c₀ = singleBlockBlockTraceState X := by
    have h1 : singleBlockBlockTraceState Z =
        c₀ * singleBlockBlockTraceState (1 : SingleBlockBlockAlg m) := by
      rw [hZ_scalar]
      simp only [singleBlockBlockTraceState, Pi.smul_apply, Matrix.trace_smul, smul_eq_mul]
      have hpull : ∀ a : Fin r,
          (m a : ℂ) * (c₀ * ((1 : SingleBlockBlockAlg m) a).trace) =
          c₀ * ((m a : ℂ) * ((1 : SingleBlockBlockAlg m) a).trace) := fun _ ↦ by ring
      rw [Finset.sum_congr rfl fun a _ ↦ hpull a, ← Finset.mul_sum]; ring
    rw [singleBlockBlockTraceState_one hpos, mul_one] at h1
    exact h1.symm.trans hτZ
  rwa [← hZe]

private theorem regauge_inv_pair {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    (G : ∀ a : Fin r, GL (Fin (m a)) ℂ) {L : SingleBlockLSymbols Nf m}
    {K : SingleBlockLSymbolInv Nf m}
    (hLK : ∀ a b, L a b *ₘ K a b = 1) (hKL : ∀ a b, K a b *ₘ L a b = 1) :
    let K' : SingleBlockLSymbolInv Nf m := fun a b ↦
      singleBlockFusDiag Nf (fun c ↦ (G c).val) a b *ₘ K a b *ₘ
        singleBlockSeqKron (fun c ↦ ((G c)⁻¹).val) (fun c ↦ ((G c)⁻¹).val) a b
    (∀ a b, regaugeSingleBlockLSymbols G L a b *ₘ K' a b = 1) ∧
    (∀ a b, K' a b *ₘ regaugeSingleBlockLSymbols G L a b = 1) := by
  let GM : SingleBlockBlockAlg m := fun c ↦ (G c).val
  let Ginv : SingleBlockBlockAlg m := fun c ↦ ((G c)⁻¹).val
  have hGGinv : GM * Ginv = 1 := by funext c; exact Units.mul_inv (G c)
  have hGinvG : Ginv * GM = 1 := by funext c; exact Units.inv_mul (G c)
  refine ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩
  · rw [regaugeSingleBlockLSymbols_eq_kron_mul_diag]
    calc (singleBlockSeqKron GM GM a b *ₘ L a b *ₘ singleBlockFusDiag Nf Ginv a b) *ₘ
          (singleBlockFusDiag Nf GM a b *ₘ K a b *ₘ singleBlockSeqKron Ginv Ginv a b)
        = singleBlockSeqKron GM GM a b *ₘ (L a b *ₘ ((singleBlockFusDiag Nf Ginv a b *ₘ
            singleBlockFusDiag Nf GM a b) *ₘ K a b)) *ₘ singleBlockSeqKron Ginv Ginv a b := by
          simp only [Matrix.mul_assoc]
      _ = singleBlockSeqKron GM GM a b *ₘ singleBlockSeqKron Ginv Ginv a b := by
          rw [← singleBlockFusDiag_mul, hGinvG, singleBlockFusDiag_one, Matrix.one_mul, hLK a b,
            Matrix.mul_one]
      _ = 1 := by rw [singleBlockSeqKron_mul, hGGinv, singleBlockSeqKron_one]
  · rw [regaugeSingleBlockLSymbols_eq_kron_mul_diag]
    calc (singleBlockFusDiag Nf GM a b *ₘ K a b *ₘ singleBlockSeqKron Ginv Ginv a b) *ₘ
          (singleBlockSeqKron GM GM a b *ₘ L a b *ₘ singleBlockFusDiag Nf Ginv a b)
        = singleBlockFusDiag Nf GM a b *ₘ (K a b *ₘ ((singleBlockSeqKron Ginv Ginv a b *ₘ
            singleBlockSeqKron GM GM a b) *ₘ L a b)) *ₘ singleBlockFusDiag Nf Ginv a b := by
          simp only [Matrix.mul_assoc]
      _ = singleBlockFusDiag Nf GM a b *ₘ singleBlockFusDiag Nf Ginv a b := by
          rw [singleBlockSeqKron_mul, hGinvG, singleBlockSeqKron_one, Matrix.one_mul, hKL a b,
            Matrix.mul_one]
      _ = 1 := by rw [← singleBlockFusDiag_mul, hGGinv, singleBlockFusDiag_one]

private theorem partialTraceRight_conj_seqKron {r : ℕ} {m : Fin r → ℕ}
    (G : ∀ a : Fin r, GL (Fin (m a)) ℂ) (M : SingleBlockPairAlg m) (a : Fin r) :
    singleBlockPartialTraceRight
        (fun x y ↦ singleBlockSeqKron (fun c ↦ (G c).val) (fun c ↦ (G c).val) x y * M x y *
          singleBlockSeqKron (fun c ↦ ((G c)⁻¹).val) (fun c ↦ ((G c)⁻¹).val) x y) a =
      (G a).val * singleBlockPartialTraceRight M a * ((G a)⁻¹).val := by
  let GM : SingleBlockBlockAlg m := fun c ↦ (G c).val
  let Ginv : SingleBlockBlockAlg m := fun c ↦ ((G c)⁻¹).val
  have hcyc : ∀ (b : Fin r) (i i' : Fin (m a)),
      (∑ j : Fin (m b),
        (singleBlockSeqKron (fun c ↦ (G c).val) (fun c ↦ (G c).val) a b * M a b *
          singleBlockSeqKron (fun c ↦ ((G c)⁻¹).val) (fun c ↦ ((G c)⁻¹).val) a b)
          ⟨0, i, j⟩ ⟨0, i', j⟩) =
      ∑ p : Fin (m a), ∑ q : Fin (m a),
        GM a i p * (∑ j : Fin (m b), M a b ⟨0, p, j⟩ ⟨0, q, j⟩) * Ginv a q i' := by
    intro b i i'
    have hentry : ∀ j : Fin (m b),
        (singleBlockSeqKron GM GM a b * M a b * singleBlockSeqKron Ginv Ginv a b)
          ⟨0, i, j⟩ ⟨0, i', j⟩ =
        ∑ p : Fin (m a), ∑ q : Fin (m a),
          GM a i p * (∑ r₁ : Fin (m b), ∑ r₂ : Fin (m b),
            GM b j r₁ * M a b ⟨0, p, r₁⟩ ⟨0, q, r₂⟩ * Ginv b r₂ j) * Ginv a q i' := fun j ↦ by
      simp only [Matrix.mul_apply, singleBlockSeqKron, Fintype.sum_sigma, Fin.sum_univ_one,
        Fintype.sum_prod_type]
      have hL : ∀ (q : Fin (m a)) (r₂ : Fin (m b)),
          (∑ p : Fin (m a), ∑ r₁ : Fin (m b),
            GM a i p * GM b j r₁ * M a b ⟨0, p, r₁⟩ ⟨0, q, r₂⟩) * (Ginv a q i' * Ginv b r₂ j) =
          ∑ p : Fin (m a), ∑ r₁ : Fin (m b),
            GM a i p * (GM b j r₁ * M a b ⟨0, p, r₁⟩ ⟨0, q, r₂⟩ * Ginv b r₂ j) * Ginv a q i' :=
        fun q r₂ ↦ by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun r₁ _ ↦ by ring
      simp_rw [hL]
      have hpull : ∀ (f : Fin (m a) → Fin (m b) → Fin (m a) → ℂ),
          (∑ q, ∑ r₂, ∑ p, f q r₂ p) = ∑ p, ∑ q, ∑ r₂, f q r₂ p := fun _ ↦
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
      rw [hpull]; refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
    simp_rw [show (fun c ↦ (G c).val) = GM from rfl, show (fun c ↦ ((G c)⁻¹).val) = Ginv from rfl,
      hentry]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have htrb : (∑ j : Fin (m b), ∑ r₁ : Fin (m b), ∑ r₂ : Fin (m b),
          GM b j r₁ * M a b ⟨0, p, r₁⟩ ⟨0, q, r₂⟩ * Ginv b r₂ j) =
        ∑ j : Fin (m b), M a b ⟨0, p, j⟩ ⟨0, q, j⟩ := by
      let B : Matrix (Fin (m b)) (Fin (m b)) ℂ := fun r₁ r₂ ↦ M a b ⟨0, p, r₁⟩ ⟨0, q, r₂⟩
      have h1 : (GM b * B * Ginv b).trace = B.trace := by
        rw [Matrix.trace_mul_cycle, Units.inv_mul (G b), Matrix.one_mul]
      have h2 : (GM b * B * Ginv b).trace =
          ∑ j : Fin (m b), ∑ r₁ : Fin (m b), ∑ r₂ : Fin (m b),
            GM b j r₁ * B r₁ r₂ * Ginv b r₂ j := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp_rw [Finset.sum_mul]; exact Finset.sum_comm
      exact h2.symm.trans h1
    rw [← htrb, Finset.mul_sum, Finset.sum_mul]
  ext i i'
  simp only [singleBlockPartialTraceRight]
  simp_rw [hcyc]
  simp only [Matrix.mul_apply]
  have h1 : ∀ b : Fin r,
      ((singleBlockDimSq m : ℂ))⁻¹ * ((m b : ℂ) * ∑ p : Fin (m a), ∑ q : Fin (m a),
        GM a i p * (∑ j : Fin (m b), M a b ⟨0, p, j⟩ ⟨0, q, j⟩) * Ginv a q i') =
      ∑ q : Fin (m a), ∑ p : Fin (m a),
        GM a i p * (((singleBlockDimSq m : ℂ))⁻¹ *
          ((m b : ℂ) * ∑ j : Fin (m b), M a b ⟨0, p, j⟩ ⟨0, q, j⟩)) * Ginv a q i' := fun b ↦ by
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [Finset.mul_sum, Finset.sum_congr rfl fun b _ ↦ h1 b]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun q _ ↦
    Finset.sum_comm.trans ((Finset.sum_congr rfl fun p _ ↦ by
      rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]; rfl).trans
        (Finset.sum_mul _ _ _).symm))

/-- **`GL`-invariance of `HasHaarCointegral`:** regauging preserves the Haar cointegral property. -/
theorem hasHaarCointegral_regauge {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    (G : ∀ a : Fin r, GL (Fin (m a)) ℂ) {L : SingleBlockLSymbols Nf m}
    (hH : HasHaarCointegral L) :
    HasHaarCointegral (regaugeSingleBlockLSymbols G L) := by
  obtain ⟨K, hLK, hKL, hHaar⟩ := hH
  let GM : SingleBlockBlockAlg m := fun c ↦ (G c).val
  let Ginv : SingleBlockBlockAlg m := fun c ↦ ((G c)⁻¹).val
  let K' : SingleBlockLSymbolInv Nf m := fun a b ↦
    singleBlockFusDiag Nf GM a b *ₘ K a b *ₘ singleBlockSeqKron Ginv Ginv a b
  obtain ⟨hLK', hKL'⟩ := regauge_inv_pair G hLK hKL
  refine ⟨K', hLK', hKL', fun X ↦ ?_⟩
  let Y : SingleBlockBlockAlg m := Ginv * X * GM
  have hcop : singleBlockCoprod (regaugeSingleBlockLSymbols G L) K' X =
      fun a b ↦ singleBlockSeqKron GM GM a b * singleBlockCoprod L K Y a b *
        singleBlockSeqKron Ginv Ginv a b := by
    funext a b
    simp only [singleBlockCoprod, K', regaugeSingleBlockLSymbols_eq_kron_mul_diag]
    have hdiag : singleBlockFusDiag Nf Ginv a b * singleBlockFusDiag Nf X a b *
        singleBlockFusDiag Nf GM a b = singleBlockFusDiag Nf Y a b := by
      rw [← singleBlockFusDiag_mul, ← singleBlockFusDiag_mul]
    calc singleBlockSeqKron GM GM a b *ₘ L a b *ₘ singleBlockFusDiag Nf Ginv a b *ₘ
          singleBlockFusDiag Nf X a b *ₘ
          (singleBlockFusDiag Nf GM a b *ₘ K a b *ₘ singleBlockSeqKron Ginv Ginv a b)
        = singleBlockSeqKron GM GM a b *ₘ (L a b *ₘ (singleBlockFusDiag Nf Ginv a b *ₘ
            singleBlockFusDiag Nf X a b *ₘ singleBlockFusDiag Nf GM a b) *ₘ K a b) *ₘ
          singleBlockSeqKron Ginv Ginv a b := by simp only [Matrix.mul_assoc]
      _ = singleBlockSeqKron GM GM a b *ₘ (L a b *ₘ singleBlockFusDiag Nf Y a b *ₘ K a b) *ₘ
          singleBlockSeqKron Ginv Ginv a b := by rw [hdiag]
  have hτY : singleBlockBlockTraceState Y = singleBlockBlockTraceState X := by
    simp only [singleBlockBlockTraceState]; congr 1
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    congr 1; change (Ginv c * X c * GM c).trace = (X c).trace
    rw [Matrix.trace_mul_cycle, Units.mul_inv (G c), Matrix.one_mul]
  funext a
  rw [hcop, partialTraceRight_conj_seqKron G (singleBlockCoprod L K Y) a, hHaar Y, hτY]
  simp only [Pi.smul_apply, Pi.one_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Units.mul_inv (G a)]

/-- `HaarCoupledPentagonLocus F` is `GL`-invariant under `regaugeSingleBlockLSymbols`. -/
theorem haarCoupledPentagon_regauge_invariant {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    {m : Fin r → ℕ} (F : FusionFSymbols Nf) (G : ∀ a : Fin r, GL (Fin (m a)) ℂ)
    {L : SingleBlockLSymbols Nf m} (hL : L ∈ HaarCoupledPentagonLocus F) :
    regaugeSingleBlockLSymbols G L ∈ HaarCoupledPentagonLocus F :=
  ⟨coupledPentagon_regauge_invariant F G L hL.1, hasHaarCointegral_regauge G hL.2⟩

/-- Every unitarizable solution of `SingleBlockCoupledPentagon F` (with fusion unit `e`, `m e = 1`,
left Frobenius reciprocity, and `m (dual a) = m a`) belongs to `HaarCoupledPentagonLocus F`. -/
theorem hasHaarCointegral_of_isUnitarizable {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    {e : Fin r} {dual : Fin r → Fin r}
    (hunit : IsFusionUnit Nf e) (hme : m e = 1)
    (hfrob : ∀ a b c : Fin r, Nf a b c = Nf (dual a) c b)
    (hdual_m : ∀ a : Fin r, m (dual a) = m a)
    {F : FusionFSymbols Nf} {L : SingleBlockLSymbols Nf m}
    (hPent : SingleBlockCoupledPentagon F L) (hUnit : IsUnitarizableSingleBlockLSymbol L) :
    HasHaarCointegral L := by
  obtain ⟨L₀, hU₀, G, rfl⟩ := hUnit
  obtain ⟨hLK', hKL'⟩ := regauge_inv_pair G (fun a b ↦ (hU₀ a b).2) (fun a b ↦ (hU₀ a b).1)
  have hInvG : IsInvertibleSingleBlockLSymbol (regaugeSingleBlockLSymbols G L₀) :=
    fun a b ↦ ⟨_, hLK' a b, hKL' a b⟩
  have hback : regaugeSingleBlockLSymbols (fun a ↦ (G a)⁻¹) (regaugeSingleBlockLSymbols G L₀) =
      L₀ := by
    let GM : SingleBlockBlockAlg m := fun c ↦ (G c).val
    let Ginv : SingleBlockBlockAlg m := fun c ↦ ((G c)⁻¹).val
    have hGinvG : Ginv * GM = 1 := by funext c; exact Units.inv_mul (G c)
    funext a b
    rw [regaugeSingleBlockLSymbols_eq_kron_mul_diag, regaugeSingleBlockLSymbols_eq_kron_mul_diag]
    have hinv_inv : (fun c ↦ (((G c)⁻¹)⁻¹).val) = GM := funext fun c ↦ by simp [GM]
    rw [hinv_inv]
    calc singleBlockSeqKron Ginv Ginv a b *ₘ
          (singleBlockSeqKron GM GM a b *ₘ L₀ a b *ₘ singleBlockFusDiag Nf Ginv a b) *ₘ
          singleBlockFusDiag Nf GM a b
        = (singleBlockSeqKron Ginv Ginv a b *ₘ singleBlockSeqKron GM GM a b) *ₘ L₀ a b *ₘ
            (singleBlockFusDiag Nf Ginv a b *ₘ singleBlockFusDiag Nf GM a b) := by
          simp only [Matrix.mul_assoc]
      _ = L₀ a b := by
          rw [singleBlockSeqKron_mul, hGinvG, singleBlockSeqKron_one, ← singleBlockFusDiag_mul,
            hGinvG, singleBlockFusDiag_one, Matrix.one_mul, Matrix.mul_one]
  have hPent₀ : SingleBlockCoupledPentagon F L₀ := by
    have hL := coupledPentagon_regauge_invariant F (fun a ↦ (G a)⁻¹)
      (regaugeSingleBlockLSymbols G L₀) ⟨hInvG, hPent⟩
    rw [hback] at hL; exact hL.2
  exact hasHaarCointegral_regauge G
    (hasHaarCointegral_of_isUnitary hunit hme hfrob hdual_m hPent₀ hU₀)

private theorem continuousAt_finset_sum_complex {α ι : Type*} [TopologicalSpace α] {s : Finset ι}
    {f : ι → α → ℂ} {x : α} (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- **Closedness of `HaarCoupledPentagonLocus F` inside `SingleBlockCoupledPentagonLocus F`:**
every limit `L ∈ SingleBlockCoupledPentagonLocus F` of Haar-cointegral solutions satisfies
`HasHaarCointegral L`. -/
theorem closure_haarCoupledPentagonLocus_inter_coupledPentagon {r : ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} (m : Fin r → ℕ) (F : FusionFSymbols Nf) :
    closure (HaarCoupledPentagonLocus (m := m) F) ∩ SingleBlockCoupledPentagonLocus (m := m) F ⊆
      HaarCoupledPentagonLocus (m := m) F := by
  rintro L ⟨hCl, hPentL⟩
  refine ⟨hPentL, ?_⟩
  choose K hLK hKL using hPentL.1
  have hcard : ∀ a b : Fin r,
      Fintype.card (FusionActionMultiplicity Nf (fun c (_ _ : Fin 1) ↦ m c) a b 0 0) =
        Fintype.card (SequentialActionMultiplicity (fun c (_ _ : Fin 1) ↦ m c) a b 0 0) :=
    fun a b ↦ by
      simp only [FusionActionMultiplicity, SequentialActionMultiplicity, Fintype.card_sigma,
        Fintype.card_prod, Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        one_mul]
      exact card_fusionAction_eq_mul_of_isInvertible hPentL.1 a b
  let e := fun a b ↦ Fintype.equivOfCardEq (hcard a b)
  let toSq : ∀ a b, Matrix (SequentialActionMultiplicity (fun c (_ _ : Fin 1) ↦ m c) a b 0 0)
      (FusionActionMultiplicity Nf (fun c (_ _ : Fin 1) ↦ m c) a b 0 0) ℂ →
      Matrix (SequentialActionMultiplicity (fun c (_ _ : Fin 1) ↦ m c) a b 0 0)
        (SequentialActionMultiplicity (fun c (_ _ : Fin 1) ↦ m c) a b 0 0) ℂ :=
    fun a b M p q ↦ M p ((e a b).symm q)
  let Kfun : SingleBlockLSymbols Nf m → SingleBlockLSymbolInv Nf m :=
    fun L' a b p q ↦ (toSq a b (L' a b))⁻¹ (e a b p) q
  have hEntry_cont : ∀ a b p q,
      Continuous (fun L' : SingleBlockLSymbols Nf m ↦ L' a b p q) := fun a b p q ↦
    (show Continuous (fun M : Matrix _ _ ℂ ↦ M p q) from
      (continuous_apply q).comp (continuous_apply p)).comp
        ((continuous_apply b).comp (continuous_apply a))
  have hKfun_eq : ∀ (L' : SingleBlockLSymbols Nf m) (K' : SingleBlockLSymbolInv Nf m),
      (∀ a b, L' a b *ₘ K' a b = 1) → Kfun L' = K' := by
    intro L' K' hmul; funext a b
    let Ksq : Matrix (SequentialActionMultiplicity (fun c (_ _ : Fin 1) ↦ m c) a b 0 0)
        (SequentialActionMultiplicity (fun c (_ _ : Fin 1) ↦ m c) a b 0 0) ℂ :=
      fun p q ↦ K' a b ((e a b).symm p) q
    have h1 : toSq a b (L' a b) * Ksq = 1 := by
      refine Eq.trans ?_ (hmul a b)
      ext p q; simp only [Matrix.mul_apply, toSq, Ksq]
      exact (e a b).symm.sum_comp (fun x ↦ L' a b p x * K' a b x q)
    have hinv := Matrix.inv_eq_right_inv h1
    ext p q; simp [Kfun, hinv, Ksq]
  have hKfun_cont : ∀ a b p q,
      ContinuousAt (fun L' : SingleBlockLSymbols Nf m ↦ Kfun L' a b p q) L := by
    intro a b p q
    have htoSq_cont : Continuous (fun L' : SingleBlockLSymbols Nf m ↦ toSq a b (L' a b)) :=
      continuous_pi fun r₁ ↦ continuous_pi fun r₂ ↦ hEntry_cont a b r₁ ((e a b).symm r₂)
    have hdet_ne : (toSq a b (L a b)).det ≠ 0 := by
      intro h0
      let Ksq : Matrix _ _ ℂ := fun r₁ r₂ ↦ K a b ((e a b).symm r₁) r₂
      have h1 : toSq a b (L a b) * Ksq = 1 := by
        refine Eq.trans ?_ (hLK a b)
        ext r₁ r₂; simp only [Matrix.mul_apply, toSq, Ksq]
        exact (e a b).symm.sum_comp (fun x ↦ L a b r₁ x * K a b x r₂)
      have hdet1 := congrArg Matrix.det h1
      rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at hdet1
      exact zero_ne_one hdet1
    have hdet_cont : ContinuousAt (fun L' ↦ ((toSq a b (L' a b)).det)⁻¹) L :=
      (htoSq_cont.matrix_det.continuousAt).inv₀ hdet_ne
    have hadj_cont : ContinuousAt (fun L' ↦ (toSq a b (L' a b)).adjugate (e a b p) q) L := by
      have hc : Continuous (fun M : Matrix _ _ ℂ ↦ M.adjugate (e a b p) q) := by
        simp only [Matrix.adjugate_apply]
        exact (continuous_id.matrix_updateRow q continuous_const).matrix_det
      exact (hc.comp htoSq_cont).continuousAt
    convert hdet_cont.mul hadj_cont using 1
    funext L'
    simp only [Kfun, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul,
      Pi.mul_apply]
  refine ⟨K, hLK, hKL, fun X ↦ ?_⟩
  let S := HaarCoupledPentagonLocus (m := m) F
  have : (𝓝[S] L).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hCl
  funext a; ext i i'
  let G : SingleBlockLSymbols Nf m → ℂ :=
    fun L' ↦ singleBlockPartialTraceRight (singleBlockCoprod L' (Kfun L') X) a i i'
  have hG_cont : ContinuousAt G L := by
    simp only [G, singleBlockPartialTraceRight, singleBlockCoprod_apply]
    refine continuousAt_const.mul (continuousAt_finset_sum_complex fun b _ ↦
      continuousAt_const.mul (continuousAt_finset_sum_complex fun j _ ↦
        continuousAt_finset_sum_complex fun c _ ↦ continuousAt_finset_sum_complex fun μ _ ↦
          continuousAt_finset_sum_complex fun k₁ _ ↦ continuousAt_finset_sum_complex fun k₂ _ ↦ ?_))
    exact ((hEntry_cont a b ⟨0, i, j⟩ ⟨c, k₁, μ⟩).continuousAt.mul continuousAt_const).mul
      (hKfun_cont a b ⟨c, k₂, μ⟩ ⟨0, i', j⟩)
  have hG_const : G =ᶠ[𝓝[S] L]
      fun _ ↦ (singleBlockBlockTraceState X • (1 : SingleBlockBlockAlg m)) a i i' := by
    filter_upwards [self_mem_nhdsWithin] with L' hL'
    obtain ⟨K', hLK', _, hHaar'⟩ := hL'.2
    simp only [G, hKfun_eq L' K' hLK', hHaar' X]
  have hlim1 : Tendsto G (𝓝[S] L) (𝓝 (G L)) := hG_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hlim2 : Tendsto G (𝓝[S] L)
      (𝓝 ((singleBlockBlockTraceState X • (1 : SingleBlockBlockAlg m)) a i i')) :=
    tendsto_const_nhds.congr' hG_const.symm
  have heq := tendsto_nhds_unique hlim1 hlim2
  simpa only [G, hKfun_eq L K hLK] using heq

end HaarProofs

end MPSTensor.MPOSymmetry
