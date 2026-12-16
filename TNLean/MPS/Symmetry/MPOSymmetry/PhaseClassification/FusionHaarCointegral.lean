/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionMultiBlockOcneanuRigidity
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionPointwisePhaseInvariance
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.SingleBlockCoupledPentagon

/-!
# Single-block Haar cointegral and local Ocneanu rigidity

Specializes the general weighted multi-block Haar cointegral (`FusionMultiBlockWeightedHaar`) and
local Ocneanu rigidity (`FusionMultiBlockOcneanuRigidity`) developments to a single MPS block
(`s = 1`, `M c _ _ = m c`) with uniform multiplicity weight `singleBlockWeight m c _ _ =
m c / singleBlockDimSq m` (requiring no `IsFusionRing` and allowing `m c = 0` for `c ≠ e`):

1. `singleBlockDimSq`, `singleBlockWeight`, `IsUnitarySingleBlockLSymbol`,
   `IsUnitarizableSingleBlockLSymbol`, `HasHaarCointegral`, and `HaarCoupledPentagonLocus`,
   together with `card_fusionAction_eq_mul_of_isInvertible` and exact `s = 1` equivalences.
2. `hasHaarCointegral_of_isUnitary`, `hasHaarCointegral_regauge`,
   `haarCoupledPentagon_regauge_invariant`, `hasHaarCointegral_of_isUnitarizable`, and
   `closure_haarCoupledPentagonLocus_inter_coupledPentagon`, delegated directly to
   `FusionMultiBlockWeightedHaar`.
3. `exists_open_nhds_gaugeEquiv_of_mem_haarCoupledPentagon`,
   `locallyRigidSingleBlockLSymbols_haarCoupledPentagonLocus`, and
   `closure_orbit_inter_coupledPentagon_eq_of_mem_haar`: single-block local Ocneanu rigidity and
   orbit clopenness in `SingleBlockCoupledPentagonLocus F`, pulled back along
   `singleBlockToMultiBlockHomeomorph` from `FusionMultiBlockOcneanuRigidity`.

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

/-! ### Single-block Haar definitions and `s = 1` weights -/

section HaarDefs

/-- Sum of squared single-block action multiplicities `∑_a m_a^2`. -/
def singleBlockDimSq {r : ℕ} (m : Fin r → ℕ) : ℕ :=
  ∑ a : Fin r, m a * m a

/-- Single-block (`s = 1`) normalized multiplicity weight `ω_m(c, 0, 0) = m_c / ∑_a m_a^2`. -/
def singleBlockWeight {r : ℕ} (m : Fin r → ℕ) (c : Fin r) (_ _ : Fin 1) : ℝ :=
  (m c : ℝ) / (singleBlockDimSq m : ℝ)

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

/-- **Haar cointegral property:** `L` is invertible with inverse `K` and its `s = 1` extended
coproduct satisfies the right-partial-trace Haar cointegral identity with weight
`singleBlockWeight m`. -/
def HasHaarCointegral {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    (L : SingleBlockLSymbols Nf m) : Prop :=
  ∃ K : MultiBlockLSymbolInv Nf (fun c (_ _ : Fin 1) ↦ m c),
    (∀ a b, L a b *ₘ K a b 0 0 = 1) ∧
    (∀ a b, K a b 0 0 *ₘ L a b = 1) ∧
    ∀ X : MultiBlockExtAlg (fun c (_ _ : Fin 1) ↦ m c),
      weightedPartialTraceRight (singleBlockWeight m)
          (multiBlockExtCoprod (toMultiBlockLSymbols L) K X) =
        multiBlockDiagScalar (fun z ↦ weightedBlockTrace (singleBlockWeight m) z X)

/-- The locus of coupled-pentagon solutions carrying the Haar cointegral property. -/
def HaarCoupledPentagonLocus {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    (F : FusionFSymbols Nf) : Set (SingleBlockLSymbols Nf m) :=
  { L | L ∈ SingleBlockCoupledPentagonLocus F ∧ HasHaarCointegral L }

end HaarDefs

/-! ### Weight lemmas and delegated Haar cointegral properties -/

section HaarProofs

private theorem eq_zero_of_singleBlockDimSq_eq_zero {r : ℕ} {m : Fin r → ℕ}
    (h0 : singleBlockDimSq m = 0) (a : Fin r) : m a = 0 := by
  have hle : m a * m a ≤ singleBlockDimSq m :=
    Finset.single_le_sum (f := fun x ↦ m x * m x) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
  nlinarith

/-- Invertibility of `L` forces `∑_c m_c N_{ab}^c = m_a m_b`. -/
theorem card_fusionAction_eq_mul_of_isInvertible {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    {m : Fin r → ℕ} {L : SingleBlockLSymbols Nf m}
    (hInv : IsInvertibleSingleBlockLSymbol L) (a b : Fin r) :
    (∑ c : Fin r, m c * Nf a b c) = m a * m b := by
  have h := card_multiBlockFusionAction_eq_seq_of_isInvertible
    ((isInvertibleSingleBlockLSymbol_iff_multiBlock L).mp hInv) a b 0 0
  simpa only [Fin.sum_univ_one] using h

theorem singleBlockDimSq_pos {r : ℕ} {m : Fin r → ℕ} {a : Fin r} (ha : 0 < m a) :
    0 < singleBlockDimSq m :=
  lt_of_lt_of_le (Nat.mul_pos ha ha)
    (Finset.single_le_sum (f := fun x ↦ m x * m x) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a))

theorem singleBlockWeight_nonneg {r : ℕ} {m : Fin r → ℕ} (c : Fin r) (x t : Fin 1) :
    0 ≤ singleBlockWeight m c x t :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Every unitary single-block `L`-symbol is invertible. -/
theorem isInvertibleSingleBlockLSymbol_of_isUnitary {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    {m : Fin r → ℕ} {L : SingleBlockLSymbols Nf m} (hU : IsUnitarySingleBlockLSymbol L) :
    IsInvertibleSingleBlockLSymbol L :=
  fun a b ↦ ⟨(L a b)ᴴ, (hU a b).2, (hU a b).1⟩

theorem isUnitarySingleBlockLSymbol_iff_multiBlock {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    {m : Fin r → ℕ} (L : SingleBlockLSymbols Nf m) :
    IsUnitarySingleBlockLSymbol L ↔ IsUnitaryMultiBlockLSymbol (toMultiBlockLSymbols L) :=
  ⟨fun h a b x y ↦ by obtain rfl := Fin.eq_zero x; obtain rfl := Fin.eq_zero y; exact h a b,
   fun h a b ↦ h a b 0 0⟩

theorem isUnitarizableSingleBlockLSymbol_iff_multiBlock {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    {m : Fin r → ℕ} (L : SingleBlockLSymbols Nf m) :
    IsUnitarizableSingleBlockLSymbol L ↔ IsUnitarizableMultiBlockLSymbol (toMultiBlockLSymbols L) :=
  ⟨fun ⟨L₀, hU₀, hEq⟩ ↦ ⟨toMultiBlockLSymbols L₀,
      (isUnitarySingleBlockLSymbol_iff_multiBlock L₀).mp hU₀,
      (singleBlockLSymbolGaugeEquiv_iff_multiBlock L L₀).mp hEq⟩,
   fun ⟨L₀, hU₀, hEq⟩ ↦ ⟨ofMultiBlockLSymbols L₀,
      (isUnitarySingleBlockLSymbol_iff_multiBlock _).mpr <| by
        rwa [show toMultiBlockLSymbols (ofMultiBlockLSymbols L₀) = L₀ from
          (singleBlockToMultiBlockHomeomorph Nf m).right_inv L₀],
      (singleBlockLSymbolGaugeEquiv_iff_multiBlock L _).mpr <| by
        rwa [show toMultiBlockLSymbols (ofMultiBlockLSymbols L₀) = L₀ from
          (singleBlockToMultiBlockHomeomorph Nf m).right_inv L₀]⟩⟩

theorem weightedBlockTrace_singleBlockWeight_one {r : ℕ} {m : Fin r → ℕ}
    (hDpos : 0 < singleBlockDimSq m) (t : Fin 1) :
    weightedBlockTrace (M := fun c (_ _ : Fin 1) ↦ m c) (singleBlockWeight m) t 1 = 1 := by
  refine weightedBlockTrace_one ?_
  have hDne : (singleBlockDimSq m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
  simp only [Fin.sum_univ_one, singleBlockWeight, div_mul_eq_mul_div, ← Finset.sum_div]
  have hsum : (∑ c : Fin r, (m c : ℝ) * (m c : ℝ)) = (singleBlockDimSq m : ℝ) := by
    simp [singleBlockDimSq]
  rw [hsum, div_self hDne]

/-- Telescoping reciprocity hypothesis for `singleBlockWeight m` under left Frobenius reciprocity
and `m (dual a) = m a` (requiring no `IsFusionRing`). -/
theorem singleBlockWeight_coprod_hyp {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    {dual : Fin r → Fin r} (hDpos : 0 < singleBlockDimSq m)
    (hfrob : ∀ a b c : Fin r, Nf a b c = Nf (dual a) c b)
    (hdual_m : ∀ a : Fin r, m (dual a) = m a)
    {L : SingleBlockLSymbols Nf m} (hInv : IsInvertibleSingleBlockLSymbol L) :
    ∃ C : Fin r → Fin r → Fin 1 → Fin 1 → ℝ,
      (∀ b c x t z, singleBlockWeight m b t z * singleBlockWeight m c x t = C b c x z) ∧
      (∀ f x z, (∑ b, ∑ c, C b c x z * (Nf b c f : ℝ)) = singleBlockWeight m f x z) := by
  have hDne : (singleBlockDimSq m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
  refine ⟨fun b c _ _ ↦ ((m b : ℝ) * (m c : ℝ)) / ((singleBlockDimSq m : ℝ) ^ 2),
    fun b c _ _ _ ↦ by simp only [singleBlockWeight]; ring,
    fun f _ _ ↦ ?_⟩
  have h1 : ∀ b : Fin r, (∑ c : Fin r, (m b : ℝ) * (m c : ℝ) * (Nf b c f : ℝ)) =
      ((m b : ℝ) * (m b : ℝ)) * (m f : ℝ) := fun b ↦ by
    have hcard : (∑ c : Fin r, (m c : ℝ) * (Nf (dual b) f c : ℝ)) =
        (m (dual b) : ℝ) * (m f : ℝ) := by
      exact_mod_cast card_fusionAction_eq_mul_of_isInvertible hInv (dual b) f
    calc (∑ c : Fin r, (m b : ℝ) * (m c : ℝ) * (Nf b c f : ℝ))
        = (m b : ℝ) * ∑ c : Fin r, (m c : ℝ) * (Nf (dual b) f c : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ by rw [hfrob b c f]; ring
      _ = (m b : ℝ) * ((m (dual b) : ℝ) * (m f : ℝ)) := by rw [hcard]
      _ = ((m b : ℝ) * (m b : ℝ)) * (m f : ℝ) := by rw [hdual_m b]; ring
  have hsum : (∑ b : Fin r, (m b : ℝ) * (m b : ℝ)) = (singleBlockDimSq m : ℝ) := by
    simp [singleBlockDimSq]
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, h1, ← Finset.sum_mul, hsum, singleBlockWeight]
  field_simp [hDne]

/-- Exact identification of `HasHaarCointegral L` with
`HasWeightedMultiBlockHaarCointegral (singleBlockWeight m) (toMultiBlockLSymbols L)` whenever
`0 < singleBlockDimSq m`. -/
theorem hasHaarCointegral_iff_hasWeightedMultiBlockHaarCointegral {r : ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    (hDpos : 0 < singleBlockDimSq m) (L : SingleBlockLSymbols Nf m) :
    HasHaarCointegral L ↔
      HasWeightedMultiBlockHaarCointegral (singleBlockWeight m) (toMultiBlockLSymbols L) := by
  constructor
  · rintro ⟨K, hLK, hKL, hHaar⟩
    exact ⟨weightedBlockTrace_singleBlockWeight_one hDpos, K,
      fun a b x y ↦ by obtain rfl := Fin.eq_zero x; obtain rfl := Fin.eq_zero y; exact hLK a b,
      fun a b x y ↦ by obtain rfl := Fin.eq_zero x; obtain rfl := Fin.eq_zero y; exact hKL a b,
      hHaar⟩
  · rintro ⟨_, K, hLK, hKL, hHaar⟩
    exact ⟨K, fun a b ↦ hLK a b 0 0, fun a b ↦ hKL a b 0 0, hHaar⟩

/-- **6-step Kadison–Schwarz Haar cointegral for unitary `L`:** every unitary solution of the
single-block coupled pentagon equation (with fusion unit `e`, `m e = 1`, left Frobenius reciprocity,
and `m (dual a) = m a`) satisfies `HasHaarCointegral L`. -/
theorem hasHaarCointegral_of_isUnitary {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    {e : Fin r} {dual : Fin r → Fin r}
    (hunit : IsFusionUnit Nf e) (hme : m e = 1)
    (hfrob : ∀ a b c : Fin r, Nf a b c = Nf (dual a) c b)
    (hdual_m : ∀ a : Fin r, m (dual a) = m a)
    {F : FusionFSymbols Nf} {L : SingleBlockLSymbols Nf m}
    (hPent : SingleBlockCoupledPentagon F L) (hU : IsUnitarySingleBlockLSymbol L) :
    HasHaarCointegral L := by
  have hDpos : 0 < singleBlockDimSq m := singleBlockDimSq_pos (a := e) (by omega)
  rw [hasHaarCointegral_iff_hasWeightedMultiBlockHaarCointegral hDpos]
  exact hasWeightedMultiBlockHaarCointegral_of_isUnitary (v := fun _ : Fin 1 ↦ 1) hunit
    (fun x y ↦ by rw [Fin.eq_zero x, Fin.eq_zero y]; simpa using hme)
    (weightedBlockTrace_singleBlockWeight_one hDpos)
    (singleBlockWeight_coprod_hyp hDpos hfrob hdual_m
      (isInvertibleSingleBlockLSymbol_of_isUnitary hU))
    (fun _ ↦ zero_lt_one) singleBlockWeight_nonneg
    (fun c _ _ hpos ↦ div_pos (Nat.cast_pos.mpr hpos) (Nat.cast_pos.mpr hDpos))
    ((singleBlockCoupledPentagon_iff_multiBlock F L).mp hPent)
    ((isUnitarySingleBlockLSymbol_iff_multiBlock L).mp hU)

/-- **`GL`-invariance of `HasHaarCointegral`:** regauging preserves the Haar cointegral property. -/
theorem hasHaarCointegral_regauge {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    (G : ∀ a : Fin r, GL (Fin (m a)) ℂ) {L : SingleBlockLSymbols Nf m}
    (hH : HasHaarCointegral L) :
    HasHaarCointegral (regaugeSingleBlockLSymbols G L) := by
  rcases Nat.eq_zero_or_pos (singleBlockDimSq m) with hD0 | hDpos
  · obtain ⟨K, hLK, hKL, _⟩ := hH
    have hInv' := isInvertibleSingleBlockLSymbol_regauge G (fun a b ↦ ⟨K a b 0 0, hLK a b, hKL a b⟩)
    choose K' hLK' hKL' using hInv'
    exact ⟨fun a b _ _ ↦ K' a b, hLK', hKL', fun _ ↦ funext fun b ↦ funext fun _ ↦
      Matrix.ext fun ⟨_, i⟩ _ ↦ absurd i.isLt (by simp [eq_zero_of_singleBlockDimSq_eq_zero hD0 b])⟩
  · rw [hasHaarCointegral_iff_hasWeightedMultiBlockHaarCointegral hDpos] at hH ⊢
    rw [toMultiBlockLSymbols_regauge]
    exact hasWeightedMultiBlockHaarCointegral_regauge (fun a _ _ ↦ G a) hH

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
  have hDpos : 0 < singleBlockDimSq m := singleBlockDimSq_pos (a := e) (by omega)
  have ⟨L₀, hU₀, _⟩ := hUnit
  rw [hasHaarCointegral_iff_hasWeightedMultiBlockHaarCointegral hDpos]
  exact hasWeightedMultiBlockHaarCointegral_of_isUnitarizable (v := fun _ : Fin 1 ↦ 1) hunit
    (fun x y ↦ by rw [Fin.eq_zero x, Fin.eq_zero y]; simpa using hme)
    (weightedBlockTrace_singleBlockWeight_one hDpos)
    (singleBlockWeight_coprod_hyp hDpos hfrob hdual_m
      (isInvertibleSingleBlockLSymbol_of_isUnitary hU₀))
    (fun _ ↦ zero_lt_one) singleBlockWeight_nonneg
    (fun c _ _ hpos ↦ div_pos (Nat.cast_pos.mpr hpos) (Nat.cast_pos.mpr hDpos))
    ((singleBlockCoupledPentagon_iff_multiBlock F L).mp hPent)
    ((isUnitarizableSingleBlockLSymbol_iff_multiBlock L).mp hUnit)

/-- **Closedness of `HaarCoupledPentagonLocus F` inside `SingleBlockCoupledPentagonLocus F`:**
every limit `L ∈ SingleBlockCoupledPentagonLocus F` of Haar-cointegral solutions satisfies
`HasHaarCointegral L`. -/
theorem closure_haarCoupledPentagonLocus_inter_coupledPentagon {r : ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} (m : Fin r → ℕ) (F : FusionFSymbols Nf) :
    closure (HaarCoupledPentagonLocus (m := m) F) ∩ SingleBlockCoupledPentagonLocus (m := m) F ⊆
      HaarCoupledPentagonLocus (m := m) F := by
  rintro L ⟨hCl, hPentL⟩; refine ⟨hPentL, ?_⟩
  rcases Nat.eq_zero_or_pos (singleBlockDimSq m) with hD0 | hDpos
  · choose K hLK hKL using hPentL.1
    exact ⟨fun a b _ _ ↦ K a b, hLK, hKL, fun _ ↦ funext fun b ↦ funext fun _ ↦
      Matrix.ext fun ⟨_, i⟩ _ ↦ absurd i.isLt (by simp [eq_zero_of_singleBlockDimSq_eq_zero hD0 b])⟩
  · let e := singleBlockToMultiBlockHomeomorph Nf m
    have himg : e '' HaarCoupledPentagonLocus (m := m) F ⊆
        MultiBlockWeightedHaarCoupledPentagonLocus (singleBlockWeight m) F := by
      rintro _ ⟨L', hL', rfl⟩
      exact ⟨(mem_singleBlockCoupledPentagonLocus_iff_multiBlock F L').mp hL'.1,
        (hasHaarCointegral_iff_hasWeightedMultiBlockHaarCointegral hDpos L').mp hL'.2⟩
    have heCl : e L ∈ closure
        (MultiBlockWeightedHaarCoupledPentagonLocus (singleBlockWeight m) F) :=
      closure_mono himg (e.image_closure _ ▸ Set.mem_image_of_mem e hCl)
    have hmem := closure_weightedHaarCoupledPentagonLocus_inter_coupledPentagon
      (fun c (_ _ : Fin 1) ↦ m c) (singleBlockWeight m) F
      ⟨heCl, (mem_singleBlockCoupledPentagonLocus_iff_multiBlock F L).mp hPentL⟩
    exact (hasHaarCointegral_iff_hasWeightedMultiBlockHaarCointegral hDpos L).mpr hmem.2

end HaarProofs

/-! ### Local Ocneanu rigidity and orbit clopenness in the coupled-pentagon locus -/

section LocalRigidityTheorems

/-- **General single-block local Ocneanu rigidity at Haar-cointegral solutions:** every
`L ∈ HaarCoupledPentagonLocus F` admits an open neighborhood `U` in `SingleBlockLSymbols Nf m`
such that every solution `L' ∈ U` of `SingleBlockCoupledPentagon F` is gauge-equivalent to `L`. -/
theorem exists_open_nhds_gaugeEquiv_of_mem_haarCoupledPentagon {r : ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    {F : FusionFSymbols Nf} {L : SingleBlockLSymbols Nf m}
    (hL : L ∈ HaarCoupledPentagonLocus F) :
    ∃ U : Set (SingleBlockLSymbols Nf m), IsOpen U ∧ L ∈ U ∧
      ∀ L' ∈ U, SingleBlockCoupledPentagon F L' → SingleBlockLSymbolGaugeEquiv L' L := by
  rcases Nat.eq_zero_or_pos (singleBlockDimSq m) with hD0 | hDpos
  · refine ⟨Set.univ, isOpen_univ, Set.mem_univ L, fun L' _ _ ↦ ?_⟩
    have hEq : L' = L := funext fun a ↦ funext fun b ↦
      Matrix.ext fun ⟨_, i, _⟩ _ ↦
        absurd i.isLt (by simp [eq_zero_of_singleBlockDimSq_eq_zero hD0 a])
    exact hEq ▸ SingleBlockLSymbolGaugeEquiv.refl L
  · let e := singleBlockToMultiBlockHomeomorph Nf m
    have hL_mb : e L ∈ MultiBlockWeightedHaarCoupledPentagonLocus (singleBlockWeight m) F :=
      ⟨(mem_singleBlockCoupledPentagonLocus_iff_multiBlock F L).mp hL.1,
        (hasHaarCointegral_iff_hasWeightedMultiBlockHaarCointegral hDpos L).mp hL.2⟩
    obtain ⟨U, hUopen, hLU, hUsub⟩ :=
      exists_open_nhds_multiBlockGaugeEquiv_of_mem_weightedHaarCoupledPentagon hL_mb
    exact ⟨e ⁻¹' U, hUopen.preimage e.continuous, hLU, fun L' hL'U hPent' ↦
      (singleBlockLSymbolGaugeEquiv_iff_multiBlock L' L).mpr
        (hUsub (e L') hL'U ((singleBlockCoupledPentagon_iff_multiBlock F L').mp hPent'))⟩

/-- **Local Ocneanu rigidity on `HaarCoupledPentagonLocus F`:** `HaarCoupledPentagonLocus F`
satisfies `LocallyRigidSingleBlockLSymbols` for arbitrary fusion tables `Nf`, arbitrary `F`-symbols
`F`, and arbitrary single-block multiplicities `m`. -/
theorem locallyRigidSingleBlockLSymbols_haarCoupledPentagonLocus {r : ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} (m : Fin r → ℕ) (F : FusionFSymbols Nf) :
    LocallyRigidSingleBlockLSymbols (HaarCoupledPentagonLocus (m := m) F) :=
  ⟨fun G _ hL ↦ haarCoupledPentagon_regauge_invariant F G hL,
   fun _ hL ↦ by
     obtain ⟨U, hUopen, hLU, hUsub⟩ := exists_open_nhds_gaugeEquiv_of_mem_haarCoupledPentagon hL
     exact ⟨U, hUopen, hLU, fun L' ⟨hL'S, hL'U⟩ ↦ hUsub L' hL'U hL'S.1.2⟩⟩

/-- **Orbit clopenness in the entire coupled-pentagon locus:** for any
`L₀ ∈ HaarCoupledPentagonLocus F`, the `GL`-orbit `{L | SingleBlockLSymbolGaugeEquiv L L₀}` is
both open and closed inside the entire `SingleBlockCoupledPentagonLocus F`. -/
theorem closure_orbit_inter_coupledPentagon_eq_of_mem_haar {r : ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    {F : FusionFSymbols Nf} {L₀ : SingleBlockLSymbols Nf m}
    (hL₀ : L₀ ∈ HaarCoupledPentagonLocus F) :
    closure { L : SingleBlockLSymbols Nf m | SingleBlockLSymbolGaugeEquiv L L₀ } ∩
      SingleBlockCoupledPentagonLocus F =
      { L : SingleBlockLSymbols Nf m | SingleBlockLSymbolGaugeEquiv L L₀ } := by
  let O : Set (SingleBlockLSymbols Nf m) := { L | SingleBlockLSymbolGaugeEquiv L L₀ }
  have hO_sub : O ⊆ HaarCoupledPentagonLocus F := by
    rintro L ⟨G, rfl⟩
    exact haarCoupledPentagon_regauge_invariant F G hL₀
  refine Set.Subset.antisymm ?_ fun L hLO ↦ ⟨subset_closure hLO, (hO_sub hLO).1⟩
  rintro L ⟨hCl, hPentL⟩
  have hL_haar : L ∈ HaarCoupledPentagonLocus F :=
    closure_haarCoupledPentagonLocus_inter_coupledPentagon m F
      ⟨closure_mono hO_sub hCl, hPentL⟩
  obtain ⟨U, hUopen, hLU, hUsub⟩ := exists_open_nhds_gaugeEquiv_of_mem_haarCoupledPentagon hL_haar
  obtain ⟨L', hL'U, hL'O⟩ := mem_closure_iff.mp hCl U hUopen hLU
  exact (hUsub L' hL'U (hO_sub hL'O).1.2).symm.trans hL'O

end LocalRigidityTheorems

end MPSTensor.MPOSymmetry
