/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.ActionLMatrixGaugeEquiv
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.SingleBlockCoupledPentagon

/-!
# Multi-block coupled pentagon locus, gauge invariance, and exact-action realization

Establishes the algebraic coupled-pentagon locus for multi-block action `L`-symbols under general
finite fusion-category MPO symmetries (`Nf a b c : ℕ`, `M a x y : ℕ`):

1. `MultiBlockLSymbols`, `IsInvertibleMultiBlockLSymbol`, `MultiBlockCoupledPentagon`,
   `MultiBlockCoupledPentagonLocus`, `regaugeMultiBlockLSymbols`, `MultiBlockLSymbolGaugeEquiv`,
   `UnitaryMultiBlockLSymbolGaugeEquiv`, and `LocallyRigidMultiBlockLSymbols`, together with
   identifications against `ActionLMatrixGaugeEquiv` and `UnitaryActionLMatrixGaugeEquiv`.
2. `isInvertibleMultiBlockLSymbol_regauge`, `multiBlockCoupledPentagon_regauge`, and
   `multiBlockCoupledPentagon_regauge_invariant`: `GL`-invariance of the coupled-pentagon locus.
3. `isInvertibleMultiBlockLSymbol_of_exact_action`, `multiBlockCoupledPentagon_of_exact_action`,
   and `actionLMatrix_mem_multiBlockCoupledPentagonLocus_of_*`: exact-action realization for
   positive-bond normal MPS blocks with a simultaneous positive word span.

**Local fix (multiplicity indices):** The coupled pentagon uses the typed `F`-matrix orientation
with left-tree rows `(v, η, χ')` and right-tree columns `(f, μ, ν)`, matching
`MPOTensor.fusionFMatrix`. See `docs/paper-gaps/glm23_multiplicity_l_indices.tex`.

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, §3 (`eq:F_symbol2`, `1Fsymbol`,
`coupledpent`, lines 517–605).
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

noncomputable section

open MPOTensor MPSTensor MPTensor
open scoped BigOperators Matrix Kronecker

namespace MPSTensor.MPOSymmetry

/-! ### Multi-block `L`-symbols, coupled pentagon locus, and gauge equivalence -/

section MultiBlockDefs

/-- Ambient space of multi-block action `L`-symbol families indexed by operator labels `a, b` and
initial/final MPS block labels `x, y`.
Source: GLM23, `arXiv:2203.12563v3`, `eq:F_symbol2` and `1Fsymbol` (lines 517–552). -/
abbrev MultiBlockLSymbols {r s : ℕ} (Nf : Fin r → Fin r → Fin r → ℕ)
    (M : Fin r → Fin s → Fin s → ℕ) :=
  ∀ (a b : Fin r) (x y : Fin s),
    Matrix (SequentialActionMultiplicity M a b x y)
      (FusionActionMultiplicity Nf M a b x y) ℂ

/-- Invertibility of every block matrix `L a b x y` of a `MultiBlockLSymbols Nf M` family.
Source: GLM23, `arXiv:2203.12563v3`, `eq:F_symbol2` and `1Fsymbol` (lines 517–552). -/
def IsInvertibleMultiBlockLSymbol {r s : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    {M : Fin r → Fin s → Fin s → ℕ} (L : MultiBlockLSymbols Nf M) : Prop :=
  ∀ (a b : Fin r) (x y : Fin s),
    ∃ K : Matrix (FusionActionMultiplicity Nf M a b x y)
        (SequentialActionMultiplicity M a b x y) ℂ,
      L a b x y * K = 1 ∧ K * L a b x y = 1

/-- **Multi-block coupled pentagon equation:** coherence relation satisfied by a multi-block
action `L`-symbol family `L : MultiBlockLSymbols Nf M` coupled to fusion `F`-symbols
`F : FusionFSymbols Nf`, tracing sequential transitions `x → w → z → y` under `(c, b, a)`.
Source: GLM23, `arXiv:2203.12563v3`, `coupledpent` (lines 554–562). -/
def MultiBlockCoupledPentagon {r s : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    {M : Fin r → Fin s → Fin s → ℕ} (F : FusionFSymbols Nf)
    (L : MultiBlockLSymbols Nf M) : Prop :=
  ∀ (a b c e f : Fin r) (x y z w : Fin s)
    (i : Fin (M a z y)) (j : Fin (M b w z)) (k : Fin (M c x w)) (l' : Fin (M e x y))
    (μ : Fin (Nf b c f)) (ν : Fin (Nf a f e)),
    (∑ v : Fin r, ∑ n : Fin (M v w y), ∑ η : Fin (Nf a b v), ∑ χ' : Fin (Nf v c e),
      L a b w y ⟨z, i, j⟩ ⟨v, n, η⟩ * L v c x y ⟨w, n, k⟩ ⟨e, l', χ'⟩ *
        F a b c e ⟨v, η, χ'⟩ ⟨f, μ, ν⟩) =
    ∑ l : Fin (M f x z),
      L b c x z ⟨w, j, k⟩ ⟨f, l, μ⟩ * L a f x y ⟨z, i, l⟩ ⟨e, l', ν⟩

/-- Algebraic locus of invertible multi-block action `L`-symbols solving the coupled pentagon
equation for fusion `F`-symbols `F`.
Source: GLM23, `arXiv:2203.12563v3`, `coupledpent` (lines 517–562). -/
def MultiBlockCoupledPentagonLocus {r s : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    {M : Fin r → Fin s → Fin s → ℕ} (F : FusionFSymbols Nf) :
    Set (MultiBlockLSymbols Nf M) :=
  { L | IsInvertibleMultiBlockLSymbol L ∧ MultiBlockCoupledPentagon F L }

/-- Multi-block action-multiplicity regauging of `L : MultiBlockLSymbols Nf M` by an invertible
gauge family `G : ∀ a x y, GL (Fin (M a x y)) ℂ`.
Source: GLM23, `arXiv:2203.12563v3`, lines 593–605. -/
def regaugeMultiBlockLSymbols {r s : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    {M : Fin r → Fin s → Fin s → ℕ} (G : ∀ a x y, GL (Fin (M a x y)) ℂ)
    (L : MultiBlockLSymbols Nf M) : MultiBlockLSymbols Nf M :=
  fun a b x y p q ↦
    ∑ i' : Fin (M a p.1 y), ∑ j' : Fin (M b x p.1), ∑ k' : Fin (M q.1 x y),
      ((G a p.1 y : Matrix _ _ ℂ) p.2.1 i') * ((G b x p.1 : Matrix _ _ ℂ) p.2.2 j') *
        (((G q.1 x y)⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) k' q.2.1 *
        L a b x y ⟨p.1, i', j'⟩ ⟨q.1, k', q.2.2⟩

/-- Multi-block action-multiplicity gauge equivalence between two `MultiBlockLSymbols Nf M`
families. Source: GLM23, `arXiv:2203.12563v3`, lines 593–605. -/
def MultiBlockLSymbolGaugeEquiv {r s : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    {M : Fin r → Fin s → Fin s → ℕ} (L₀ L₁ : MultiBlockLSymbols Nf M) : Prop :=
  ∃ G : ∀ a x y, GL (Fin (M a x y)) ℂ, L₀ = regaugeMultiBlockLSymbols G L₁

/-- Unitary multi-block action-multiplicity gauge equivalence between two
`MultiBlockLSymbols Nf M` families. -/
def UnitaryMultiBlockLSymbolGaugeEquiv {r s : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    {M : Fin r → Fin s → Fin s → ℕ} (L₀ L₁ : MultiBlockLSymbols Nf M) : Prop :=
  ∃ U : ∀ a x y, Matrix.unitaryGroup (Fin (M a x y)) ℂ,
    L₀ = regaugeMultiBlockLSymbols (fun a x y ↦ MPOTensor.unitaryToGL (U a x y)) L₁

/-- **Local orbit openness (local Ocneanu rigidity) for multi-block `L`-symbols:** a
gauge-invariant subset `S ⊆ MultiBlockLSymbols Nf M` is locally rigid when every `GL`-orbit in `S`
is open in the subspace topology on `S`.
Source: GLM23, `arXiv:2203.12563v3`, §5; Etingof–Nikshych–Ostrik 2005, Thm. 2.28. -/
def LocallyRigidMultiBlockLSymbols {r s : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    {M : Fin r → Fin s → Fin s → ℕ} (S : Set (MultiBlockLSymbols Nf M)) : Prop :=
  (∀ (G : ∀ a x y, GL (Fin (M a x y)) ℂ) (L : MultiBlockLSymbols Nf M),
    L ∈ S → regaugeMultiBlockLSymbols G L ∈ S) ∧
  ∀ L ∈ S, ∃ U : Set (MultiBlockLSymbols Nf M), IsOpen U ∧ L ∈ U ∧
    ∀ L' ∈ S ∩ U, MultiBlockLSymbolGaugeEquiv L' L

end MultiBlockDefs

/-! ### Gauge group action, equivalence relations, and `ActionLMatrixGaugeEquiv` identification -/

section GaugeAlgebra

variable {r s : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
  {M : Fin r → Fin s → Fin s → ℕ}

private def mbSeqGaugeMat (G : ∀ a x y, GL (Fin (M a x y)) ℂ) (a b : Fin r) (x y : Fin s) :
    Matrix (SequentialActionMultiplicity M a b x y)
      (SequentialActionMultiplicity M a b x y) ℂ :=
  fun p q ↦ if hz : p.1 = q.1 then
    (G a p.1 y : Matrix _ _ ℂ) p.2.1 (hz ▸ q.2.1) *
      (G b x p.1 : Matrix _ _ ℂ) p.2.2 (hz ▸ q.2.2)
  else 0

private def mbFusGaugeMat (G : ∀ a x y, GL (Fin (M a x y)) ℂ) (a b : Fin r) (x y : Fin s) :
    Matrix (FusionActionMultiplicity Nf M a b x y)
      (FusionActionMultiplicity Nf M a b x y) ℂ :=
  fun p q ↦ if hc : p.1 = q.1 then
    if p.2.2 = hc ▸ q.2.2 then ((G p.1 x y : Matrix _ _ ℂ) p.2.1 (hc ▸ q.2.1)) else 0
  else 0

private theorem mbSeqGaugeMat_mul (G H : ∀ a x y, GL (Fin (M a x y)) ℂ) (a b : Fin r)
    (x y : Fin s) :
    mbSeqGaugeMat G a b x y * mbSeqGaugeMat H a b x y =
      mbSeqGaugeMat (fun c u v ↦ G c u v * H c u v) a b x y := by
  ext ⟨z₁, i₁, j₁⟩ ⟨z₂, i₂, j₂⟩
  simp only [Matrix.mul_apply, mbSeqGaugeMat, Fintype.sum_sigma, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single z₁ (fun _ _ hz ↦ by simp [hz.symm]) (by simp)]
  simp only [↓reduceDIte]
  by_cases hz : z₁ = z₂
  · subst hz; simp only [↓reduceDIte, Units.val_mul, Matrix.mul_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · simp [hz]

private theorem mbSeqGaugeMat_one (a b : Fin r) (x y : Fin s) :
    mbSeqGaugeMat (M := M) (fun _ _ _ ↦ 1) a b x y = 1 := by
  ext ⟨z₁, i₁, j₁⟩ ⟨z₂, i₂, j₂⟩
  simp only [mbSeqGaugeMat, Units.val_one, Matrix.one_apply]
  by_cases hz : z₁ = z₂
  · subst hz; simp only [↓reduceDIte, Sigma.mk.inj_iff, heq_eq_eq, true_and, Prod.mk.injEq]
    by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj]
  · simp [hz]

private theorem mbFusGaugeMat_mul (G H : ∀ a x y, GL (Fin (M a x y)) ℂ) (a b : Fin r)
    (x y : Fin s) :
    mbFusGaugeMat (Nf := Nf) G a b x y * mbFusGaugeMat (Nf := Nf) H a b x y =
      mbFusGaugeMat (Nf := Nf) (fun c u v ↦ G c u v * H c u v) a b x y := by
  ext ⟨c₁, k₁, μ₁⟩ ⟨c₂, k₂, μ₂⟩
  simp only [Matrix.mul_apply, mbFusGaugeMat, Fintype.sum_sigma, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single c₁ (fun _ _ hc ↦ by simp [hc.symm]) (by simp)]
  simp only [↓reduceDIte]
  by_cases hc : c₁ = c₂
  · subst hc; simp only [↓reduceDIte]
    have hμ : ∀ k' : Fin (M c₁ x y),
        (∑ μ : Fin (Nf a b c₁),
          (if μ₁ = μ then (G c₁ x y : Matrix _ _ ℂ) k₁ k' else 0) *
            (if μ = μ₂ then (H c₁ x y : Matrix _ _ ℂ) k' k₂ else 0)) =
          if μ₁ = μ₂ then
            (G c₁ x y : Matrix _ _ ℂ) k₁ k' * (H c₁ x y : Matrix _ _ ℂ) k' k₂
          else 0 := fun k' ↦ by
      rw [Finset.sum_eq_single μ₁ (fun _ _ h ↦ by simp [h.symm]) (by simp)]
      by_cases h : μ₁ = μ₂ <;> simp [h]
    simp_rw [hμ]; by_cases h : μ₁ = μ₂
    · subst h; simp [Units.val_mul, Matrix.mul_apply]
    · simp [h]
  · simp [hc]

private theorem mbFusGaugeMat_one (a b : Fin r) (x y : Fin s) :
    mbFusGaugeMat (Nf := Nf) (M := M) (fun _ _ _ ↦ 1) a b x y = 1 := by
  ext ⟨c₁, k₁, μ₁⟩ ⟨c₂, k₂, μ₂⟩
  simp only [mbFusGaugeMat, Units.val_one, Matrix.one_apply]
  by_cases hc : c₁ = c₂
  · subst hc; simp only [↓reduceDIte, Sigma.mk.inj_iff, heq_eq_eq, true_and, Prod.mk.injEq]
    by_cases hk : k₁ = k₂ <;> by_cases hμ : μ₁ = μ₂ <;> simp [hk, hμ]
  · simp [hc]

private theorem sum2_comm_mb {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]
    (f : α → β → ι → ℂ) :
    (∑ a, ∑ b, ∑ x, f a b x) = ∑ x, ∑ a, ∑ b, f a b x :=
  (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm

private theorem sum3_comm_mb {α β γ ι : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype ι] (f : α → β → γ → ι → ℂ) :
    (∑ a, ∑ b, ∑ c, ∑ x, f a b c x) = ∑ x, ∑ a, ∑ b, ∑ c, f a b c x :=
  (Finset.sum_congr rfl fun _ _ ↦ sum2_comm_mb _).trans Finset.sum_comm

private theorem sum4_comm_mb {α β γ δ ι : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] [Fintype ι] (f : α → β → γ → δ → ι → ℂ) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ x, f a b c d x) =
      ∑ x, ∑ a, ∑ b, ∑ c, ∑ d, f a b c d x :=
  (Finset.sum_congr rfl fun _ _ ↦ sum3_comm_mb _).trans Finset.sum_comm

private theorem sum_pull4_mul {α β γ δ ι : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] [Fintype ι] (W : α → β → γ → δ → ℂ)
    (f : ι → α → β → γ → δ → ℂ) :
    (∑ x, ∑ a, ∑ b, ∑ c, ∑ d, W a b c d * f x a b c d) =
      ∑ a, ∑ b, ∑ c, ∑ d, W a b c d * ∑ x, f x a b c d :=
  Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
          (Finset.mul_sum _ _ _).symm))))

private theorem regaugeMultiBlockLSymbols_eq_mul_aux (G : ∀ a x y, GL (Fin (M a x y)) ℂ)
    (L : MultiBlockLSymbols Nf M) (a b : Fin r) (x y : Fin s) :
    regaugeMultiBlockLSymbols G L a b x y =
      mbSeqGaugeMat G a b x y * L a b x y *
        mbFusGaugeMat (Nf := Nf) (fun c u v ↦ (G c u v)⁻¹) a b x y := by
  ext ⟨z, i, j⟩ ⟨c, k, μ⟩
  simp only [regaugeMultiBlockLSymbols, Matrix.mul_apply, mbSeqGaugeMat, mbFusGaugeMat,
    Fintype.sum_sigma, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single c (fun _ _ hc ↦ by simp [hc]) (by simp)]
  simp only [↓reduceDIte]
  have hμ : ∀ k' : Fin (M c x y),
      (∑ μ' : Fin (Nf a b c),
        (∑ z' : Fin s, ∑ i' : Fin (M a z' y), ∑ j' : Fin (M b x z'),
          (if hz : z = z' then
            (G a z y : Matrix _ _ ℂ) i (hz ▸ i') * (G b x z : Matrix _ _ ℂ) j (hz ▸ j')
          else 0) * L a b x y ⟨z', i', j'⟩ ⟨c, k', μ'⟩) *
          if μ' = μ then (((G c x y)⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) k' k else 0) =
      ∑ i' : Fin (M a z y), ∑ j' : Fin (M b x z),
        (G a z y : Matrix _ _ ℂ) i i' * (G b x z : Matrix _ _ ℂ) j j' *
          (((G c x y)⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) k' k *
          L a b x y ⟨z, i', j'⟩ ⟨c, k', μ⟩ := fun k' ↦ by
    rw [Finset.sum_eq_single μ (fun _ _ h ↦ by simp [h]) (by simp)]
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single z (fun _ _ hz ↦ by simp [hz.symm]) (by simp)]
    simp only [↓reduceDIte, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  exact (sum2_comm_mb _).trans (Finset.sum_congr rfl fun k' _ ↦ (hμ k').symm)

/-- Regauging by the identity gauge leaves every multi-block `L`-symbol unchanged. -/
theorem regaugeMultiBlockLSymbols_one (L : MultiBlockLSymbols Nf M) :
    regaugeMultiBlockLSymbols (fun _ _ _ ↦ 1) L = L := by
  funext a b x y
  rw [regaugeMultiBlockLSymbols_eq_mul_aux, mbSeqGaugeMat_one, Matrix.one_mul]
  have h1 : (fun c u v ↦ ((1 : GL (Fin (M c u v)) ℂ)⁻¹)) = fun _ _ _ ↦ 1 := by
    funext c u v; simp
  rw [h1, mbFusGaugeMat_one, Matrix.mul_one]

/-- Regauging defines a left group action of `∀ a x y, GL (Fin (M a x y)) ℂ` on
`MultiBlockLSymbols Nf M`. -/
theorem regaugeMultiBlockLSymbols_mul (G H : ∀ a x y, GL (Fin (M a x y)) ℂ)
    (L : MultiBlockLSymbols Nf M) :
    regaugeMultiBlockLSymbols G (regaugeMultiBlockLSymbols H L) =
      regaugeMultiBlockLSymbols (fun a x y ↦ G a x y * H a x y) L := by
  funext a b x y
  rw [regaugeMultiBlockLSymbols_eq_mul_aux, regaugeMultiBlockLSymbols_eq_mul_aux,
    regaugeMultiBlockLSymbols_eq_mul_aux]
  have hinv : (fun c u v ↦ (G c u v * H c u v)⁻¹) =
      fun c u v ↦ (H c u v)⁻¹ * (G c u v)⁻¹ := by
    funext c u v; exact mul_inv_rev _ _
  calc mbSeqGaugeMat G a b x y * (mbSeqGaugeMat H a b x y * L a b x y *
          mbFusGaugeMat (Nf := Nf) (fun c u v ↦ (H c u v)⁻¹) a b x y) *
        mbFusGaugeMat (Nf := Nf) (fun c u v ↦ (G c u v)⁻¹) a b x y
      = (mbSeqGaugeMat G a b x y * mbSeqGaugeMat H a b x y) * L a b x y *
          (mbFusGaugeMat (Nf := Nf) (fun c u v ↦ (H c u v)⁻¹) a b x y *
            mbFusGaugeMat (Nf := Nf) (fun c u v ↦ (G c u v)⁻¹) a b x y) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [mbSeqGaugeMat_mul, mbFusGaugeMat_mul, hinv]

theorem MultiBlockLSymbolGaugeEquiv.refl (L : MultiBlockLSymbols Nf M) :
    MultiBlockLSymbolGaugeEquiv L L :=
  ⟨fun _ _ _ ↦ 1, (regaugeMultiBlockLSymbols_one L).symm⟩

theorem MultiBlockLSymbolGaugeEquiv.trans {L₀ L₁ L₂ : MultiBlockLSymbols Nf M}
    (h₀₁ : MultiBlockLSymbolGaugeEquiv L₀ L₁)
    (h₁₂ : MultiBlockLSymbolGaugeEquiv L₁ L₂) :
    MultiBlockLSymbolGaugeEquiv L₀ L₂ := by
  obtain ⟨G, rfl⟩ := h₀₁; obtain ⟨H, rfl⟩ := h₁₂
  exact ⟨fun a x y ↦ G a x y * H a x y, regaugeMultiBlockLSymbols_mul G H L₂⟩

theorem MultiBlockLSymbolGaugeEquiv.symm {L₀ L₁ : MultiBlockLSymbols Nf M}
    (h : MultiBlockLSymbolGaugeEquiv L₀ L₁) : MultiBlockLSymbolGaugeEquiv L₁ L₀ := by
  obtain ⟨G, rfl⟩ := h
  refine ⟨fun a x y ↦ (G a x y)⁻¹, ?_⟩
  rw [regaugeMultiBlockLSymbols_mul]
  simpa only [inv_mul_cancel] using (regaugeMultiBlockLSymbols_one L₁).symm

/-- Setoid of multi-block action-multiplicity gauge equivalence on `MultiBlockLSymbols Nf M`. -/
def MultiBlockLSymbolGaugeEquiv.setoid (Nf : Fin r → Fin r → Fin r → ℕ)
    (M : Fin r → Fin s → Fin s → ℕ) : Setoid (MultiBlockLSymbols Nf M) where
  r := MultiBlockLSymbolGaugeEquiv
  iseqv := ⟨MultiBlockLSymbolGaugeEquiv.refl, MultiBlockLSymbolGaugeEquiv.symm,
    MultiBlockLSymbolGaugeEquiv.trans⟩

/-- The quotient orbit space `MultiBlockLSymbols Nf M / ∏_{a,x,y} GL(M a x y, ℂ)`. -/
abbrev MultiBlockLSymbolOrbit (Nf : Fin r → Fin r → Fin r → ℕ)
    (M : Fin r → Fin s → Fin s → ℕ) :=
  Quotient (MultiBlockLSymbolGaugeEquiv.setoid Nf M)

theorem UnitaryMultiBlockLSymbolGaugeEquiv.toMultiBlockLSymbolGaugeEquiv
    {L₀ L₁ : MultiBlockLSymbols Nf M} (h : UnitaryMultiBlockLSymbolGaugeEquiv L₀ L₁) :
    MultiBlockLSymbolGaugeEquiv L₀ L₁ :=
  let ⟨U, hU⟩ := h
  ⟨fun a x y ↦ MPOTensor.unitaryToGL (U a x y), hU⟩

theorem UnitaryMultiBlockLSymbolGaugeEquiv.refl (L : MultiBlockLSymbols Nf M) :
    UnitaryMultiBlockLSymbolGaugeEquiv L L := by
  refine ⟨fun _ _ _ ↦ 1, ?_⟩
  have h1 : (fun a x y ↦
      MPOTensor.unitaryToGL (1 : Matrix.unitaryGroup (Fin (M a x y)) ℂ)) =
      fun _ _ _ ↦ 1 := by funext a x y; ext i j; rfl
  rw [h1, regaugeMultiBlockLSymbols_one]

theorem UnitaryMultiBlockLSymbolGaugeEquiv.trans {L₀ L₁ L₂ : MultiBlockLSymbols Nf M}
    (h₀₁ : UnitaryMultiBlockLSymbolGaugeEquiv L₀ L₁)
    (h₁₂ : UnitaryMultiBlockLSymbolGaugeEquiv L₁ L₂) :
    UnitaryMultiBlockLSymbolGaugeEquiv L₀ L₂ := by
  obtain ⟨U, rfl⟩ := h₀₁; obtain ⟨V, rfl⟩ := h₁₂
  refine ⟨fun a x y ↦ U a x y * V a x y, ?_⟩
  rw [regaugeMultiBlockLSymbols_mul]
  have hmul : (fun a x y ↦
      MPOTensor.unitaryToGL (U a x y) * MPOTensor.unitaryToGL (V a x y)) =
      fun a x y ↦ MPOTensor.unitaryToGL (U a x y * V a x y) := by funext a x y; ext i j; rfl
  rw [hmul]

theorem UnitaryMultiBlockLSymbolGaugeEquiv.symm {L₀ L₁ : MultiBlockLSymbols Nf M}
    (h : UnitaryMultiBlockLSymbolGaugeEquiv L₀ L₁) :
    UnitaryMultiBlockLSymbolGaugeEquiv L₁ L₀ := by
  obtain ⟨U, rfl⟩ := h
  refine ⟨fun a x y ↦ (U a x y)⁻¹, ?_⟩
  rw [regaugeMultiBlockLSymbols_mul]
  have hinv : (fun a x y ↦
      MPOTensor.unitaryToGL (U a x y)⁻¹ * MPOTensor.unitaryToGL (U a x y)) =
      fun _ _ _ ↦ 1 := by
    funext a x y; apply Units.ext; exact congrArg Subtype.val (inv_mul_cancel (U a x y))
  rw [hinv, regaugeMultiBlockLSymbols_one]

section ActionLMatrixIff

variable {χ₀ χ₁ : Fin r → ℕ} {D₀ D₁ : Fin s → ℕ}
  (WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
  (VA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ)
  (WA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ)
  (WF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ)
  (VA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ)
  (WA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ)

/-- Identification of `MultiBlockLSymbolGaugeEquiv` with `MPOTensor.ActionLMatrixGaugeEquiv`. -/
theorem multiBlockLSymbolGaugeEquiv_iff_actionLMatrixGaugeEquiv :
    MultiBlockLSymbolGaugeEquiv (actionLMatrix WF₀ VA₀ WA₀)
        (actionLMatrix WF₁ VA₁ WA₁) ↔
      ActionLMatrixGaugeEquiv WF₀ VA₀ WA₀ WF₁ VA₁ WA₁ := by
  constructor
  · rintro ⟨G, hG⟩
    exact ⟨G, fun a b c x y z i j k μ ↦
      congrFun (congrFun (congrFun (congrFun (congrFun (congrFun hG a) b) x) y) ⟨z, i, j⟩)
        ⟨c, k, μ⟩⟩
  · rintro ⟨G, hG⟩
    refine ⟨G, funext fun a ↦ funext fun b ↦ funext fun x ↦ funext fun y ↦ ?_⟩
    ext ⟨z, i, j⟩ ⟨c, k, μ⟩; exact hG a b c x y z i j k μ

/-- Identification of `UnitaryMultiBlockLSymbolGaugeEquiv` with
`MPOTensor.UnitaryActionLMatrixGaugeEquiv`. -/
theorem unitaryMultiBlockLSymbolGaugeEquiv_iff_unitaryActionLMatrixGaugeEquiv :
    UnitaryMultiBlockLSymbolGaugeEquiv (actionLMatrix WF₀ VA₀ WA₀)
        (actionLMatrix WF₁ VA₁ WA₁) ↔
      UnitaryActionLMatrixGaugeEquiv WF₀ VA₀ WA₀ WF₁ VA₁ WA₁ := by
  constructor
  · rintro ⟨U, hU⟩
    refine ⟨U, fun a b c x y z i j k μ ↦ ?_⟩
    have h := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun hU a) b) x) y)
      ⟨z, i, j⟩) ⟨c, k, μ⟩
    refine h.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ ?_)
    rw [unitaryToGL_val, unitaryToGL_val, unitaryToGL_inv_val, Matrix.conjTranspose_apply]
  · rintro ⟨U, hU⟩
    refine ⟨U, funext fun a ↦ funext fun b ↦ funext fun x ↦ funext fun y ↦ ?_⟩
    ext ⟨z, i, j⟩ ⟨c, k, μ⟩
    refine (hU a b c x y z i j k μ).trans (Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_)
    rw [unitaryToGL_val, unitaryToGL_val, unitaryToGL_inv_val, Matrix.conjTranspose_apply]

end ActionLMatrixIff

/-! ### Gauge invariance of the multi-block coupled pentagon locus -/

/-- Multi-block action-multiplicity regauging preserves `IsInvertibleMultiBlockLSymbol`. -/
theorem isInvertibleMultiBlockLSymbol_regauge (G : ∀ a x y, GL (Fin (M a x y)) ℂ)
    {L : MultiBlockLSymbols Nf M} (hInv : IsInvertibleMultiBlockLSymbol L) :
    IsInvertibleMultiBlockLSymbol (regaugeMultiBlockLSymbols G L) := by
  intro a b x y; obtain ⟨K, hLK, hKL⟩ := hInv a b x y
  let S := mbSeqGaugeMat G a b x y
  let Sinv := mbSeqGaugeMat (fun c u v ↦ (G c u v)⁻¹) a b x y
  let T := mbFusGaugeMat (Nf := Nf) (fun c u v ↦ (G c u v)⁻¹) a b x y
  let Tinv := mbFusGaugeMat (Nf := Nf) G a b x y
  have hSS : S * Sinv = 1 := by
    rw [mbSeqGaugeMat_mul]; simpa only [mul_inv_cancel] using mbSeqGaugeMat_one (M := M) a b x y
  have hSS' : Sinv * S = 1 := by
    rw [mbSeqGaugeMat_mul]; simpa only [inv_mul_cancel] using mbSeqGaugeMat_one (M := M) a b x y
  have hTT : T * Tinv = 1 := by
    rw [mbFusGaugeMat_mul]
    simpa only [inv_mul_cancel] using mbFusGaugeMat_one (Nf := Nf) (M := M) a b x y
  have hTT' : Tinv * T = 1 := by
    rw [mbFusGaugeMat_mul]
    simpa only [mul_inv_cancel] using mbFusGaugeMat_one (Nf := Nf) (M := M) a b x y
  refine ⟨Tinv * K * Sinv, ?_, ?_⟩
  · rw [regaugeMultiBlockLSymbols_eq_mul_aux]
    calc S * L a b x y * T * (Tinv * K * Sinv)
        = S * (L a b x y * ((T * Tinv) * K)) * Sinv := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hTT, Matrix.one_mul, hLK, Matrix.mul_one, hSS]
  · rw [regaugeMultiBlockLSymbols_eq_mul_aux]
    calc Tinv * K * Sinv * (S * L a b x y * T)
        = Tinv * (K * ((Sinv * S) * L a b x y)) * T := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hSS', Matrix.one_mul, hKL, Matrix.mul_one, hTT']

private theorem sum_inv_mul_gl_contract_mb {n : ℕ} (G : GL (Fin n) ℂ) (P Q : Fin n → ℂ) :
    (∑ k : Fin n,
      (∑ p : Fin n, (((G⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) p k) * P p) *
      (∑ q : Fin n, (G : Matrix _ _ ℂ) k q * Q q)) =
    ∑ p : Fin n, P p * Q p := by
  have hInv : ∀ p q : Fin n,
      (∑ k : Fin n, (((G⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) p k) * (G : Matrix _ _ ℂ) k q) =
        if p = q then 1 else 0 := fun p q ↦ by
    have hmul : (((G⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
        (G : Matrix (Fin n) (Fin n) ℂ)) = 1 := Units.inv_mul G
    simpa only [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hmul p) q
  calc _ = ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n, P p * Q q *
          ((((G⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) p k) * (G : Matrix _ _ ℂ) k q) := by
        refine Finset.sum_congr rfl fun _ _ ↦ ?_; simp_rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ p : Fin n, ∑ q : Fin n, P p * Q q * ∑ k : Fin n,
          (((G⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) p k) * (G : Matrix _ _ ℂ) k q := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ p : Fin n, P p * Q p := Finset.sum_congr rfl fun _ _ ↦ by
          simp only [hInv, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
            ↓reduceIte]

/-- Multi-block action-multiplicity regauging preserves `MultiBlockCoupledPentagon F`.
Source: GLM23, `arXiv:2203.12563v3`, lines 554–605. -/
theorem multiBlockCoupledPentagon_regauge (F : FusionFSymbols Nf)
    (G : ∀ a x y, GL (Fin (M a x y)) ℂ) {L : MultiBlockLSymbols Nf M}
    (hPent : MultiBlockCoupledPentagon F L) :
    MultiBlockCoupledPentagon F (regaugeMultiBlockLSymbols G L) := by
  intro a b c e f x y z w i j k l' μ ν
  let GeI : Matrix (Fin (M e x y)) (Fin (M e x y)) ℂ := ((G e x y)⁻¹ : GL _ ℂ).val
  let W : Fin (M a z y) → Fin (M b w z) → Fin (M c x w) → Fin (M e x y) → ℂ :=
    fun i' j' k' l'' ↦ (G a z y : Matrix _ _ ℂ) i i' * (G b w z : Matrix _ _ ℂ) j j' *
      (G c x w : Matrix _ _ ℂ) k k' * GeI l'' l'
  have hLfac : ∀ p q t u₀ u₁ u₂ ip iq it α,
      regaugeMultiBlockLSymbols G L p q u₀ u₂ ⟨u₁, ip, iq⟩ ⟨t, it, α⟩ =
        ∑ r₀, (((G t u₀ u₂)⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) r₀ it * ∑ ip', ∑ iq',
          (G p u₁ u₂ : Matrix _ _ ℂ) ip ip' * (G q u₀ u₁ : Matrix _ _ ℂ) iq iq' *
            L p q u₀ u₂ ⟨u₁, ip', iq'⟩ ⟨t, r₀, α⟩ := fun _ _ _ _ _ _ _ _ _ _ ↦ by
    simp only [regaugeMultiBlockLSymbols, Finset.mul_sum]
    exact (sum2_comm_mb _).trans (Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hinnerL : ∀ (v : Fin r) (η : Fin (Nf a b v)) (χ' : Fin (Nf v c e)),
      (∑ n : Fin (M v w y),
        regaugeMultiBlockLSymbols G L a b w y ⟨z, i, j⟩ ⟨v, n, η⟩ *
          regaugeMultiBlockLSymbols G L v c x y ⟨w, n, k⟩ ⟨e, l', χ'⟩) =
      ∑ i', ∑ j', ∑ k', ∑ l'', W i' j' k' l'' * ∑ n : Fin (M v w y),
        L a b w y ⟨z, i', j'⟩ ⟨v, n, η⟩ *
          L v c x y ⟨w, n, k'⟩ ⟨e, l'', χ'⟩ := fun v η χ' ↦ by
    have hR1 : ∀ n : Fin (M v w y),
        regaugeMultiBlockLSymbols G L v c x y ⟨w, n, k⟩ ⟨e, l', χ'⟩ =
          ∑ r₀, (G v w y : Matrix _ _ ℂ) n r₀ * ∑ k', ∑ l'',
            (G c x w : Matrix _ _ ℂ) k k' * GeI l'' l' *
            L v c x y ⟨w, r₀, k'⟩ ⟨e, l'', χ'⟩ := fun _ ↦ by
      simp only [regaugeMultiBlockLSymbols, GeI, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hLfac a b v w z y i j _ η, hR1]; rw [sum_inv_mul_gl_contract_mb (G v w y)]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ by dsimp only [W]; ring))))
  have hLHS :
      (∑ v, ∑ n : Fin (M v w y), ∑ η, ∑ χ',
        regaugeMultiBlockLSymbols G L a b w y ⟨z, i, j⟩ ⟨v, n, η⟩ *
          regaugeMultiBlockLSymbols G L v c x y ⟨w, n, k⟩ ⟨e, l', χ'⟩ *
          F a b c e ⟨v, η, χ'⟩ ⟨f, μ, ν⟩) =
      ∑ i', ∑ j', ∑ k', ∑ l'', W i' j' k' l'' *
        ∑ v, ∑ n : Fin (M v w y), ∑ η, ∑ χ',
          L a b w y ⟨z, i', j'⟩ ⟨v, n, η⟩ * L v c x y ⟨w, n, k'⟩ ⟨e, l'', χ'⟩ *
            F a b c e ⟨v, η, χ'⟩ ⟨f, μ, ν⟩ := by
    have hpull : ∀ v : Fin r,
        (∑ n : Fin (M v w y), ∑ η, ∑ χ',
          regaugeMultiBlockLSymbols G L a b w y ⟨z, i, j⟩ ⟨v, n, η⟩ *
            regaugeMultiBlockLSymbols G L v c x y ⟨w, n, k⟩ ⟨e, l', χ'⟩ *
            F a b c e ⟨v, η, χ'⟩ ⟨f, μ, ν⟩) =
        ∑ i', ∑ j', ∑ k', ∑ l'', W i' j' k' l'' * ∑ n : Fin (M v w y), ∑ η, ∑ χ',
          L a b w y ⟨z, i', j'⟩ ⟨v, n, η⟩ * L v c x y ⟨w, n, k'⟩ ⟨e, l'', χ'⟩ *
            F a b c e ⟨v, η, χ'⟩ ⟨f, μ, ν⟩ := fun v ↦ by
      calc _ = ∑ η, ∑ χ',
              (∑ n, regaugeMultiBlockLSymbols G L a b w y ⟨z, i, j⟩ ⟨v, n, η⟩ *
                regaugeMultiBlockLSymbols G L v c x y ⟨w, n, k⟩ ⟨e, l', χ'⟩) *
                F a b c e ⟨v, η, χ'⟩ ⟨f, μ, ν⟩ := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_mul]
        _ = ∑ η, ∑ χ', ∑ i', ∑ j', ∑ k', ∑ l'', W i' j' k' l'' * ∑ n,
            L a b w y ⟨z, i', j'⟩ ⟨v, n, η⟩ * L v c x y ⟨w, n, k'⟩ ⟨e, l'', χ'⟩ *
              F a b c e ⟨v, η, χ'⟩ ⟨f, μ, ν⟩ := by
            refine Finset.sum_congr rfl fun η _ ↦ Finset.sum_congr rfl fun χ' _ ↦ ?_
            rw [hinnerL v η χ']; simp_rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
                rw [mul_assoc, Finset.sum_mul]
        _ = _ := by
            refine (sum2_comm_mb _).trans (Finset.sum_congr rfl fun _ _ ↦
              (sum2_comm_mb _).trans (Finset.sum_congr rfl fun _ _ ↦
                (sum2_comm_mb _).trans (Finset.sum_congr rfl fun _ _ ↦
                  (sum2_comm_mb _).trans (Finset.sum_congr rfl fun _ _ ↦ ?_))))
            simp_rw [← Finset.mul_sum]; exact congrArg (_ * ·) (sum2_comm_mb _)
    simp_rw [hpull]; exact sum_pull4_mul W _
  have hRHS :
      (∑ l : Fin (M f x z),
        regaugeMultiBlockLSymbols G L b c x z ⟨w, j, k⟩ ⟨f, l, μ⟩ *
          regaugeMultiBlockLSymbols G L a f x y ⟨z, i, l⟩ ⟨e, l', ν⟩) =
      ∑ i', ∑ j', ∑ k', ∑ l'', W i' j' k' l'' * ∑ p' : Fin (M f x z),
        L b c x z ⟨w, j', k'⟩ ⟨f, p', μ⟩ * L a f x y ⟨z, i', p'⟩ ⟨e, l'', ν⟩ := by
    have hR2 : ∀ l : Fin (M f x z),
        regaugeMultiBlockLSymbols G L a f x y ⟨z, i, l⟩ ⟨e, l', ν⟩ =
          ∑ r₀, (G f x z : Matrix _ _ ℂ) l r₀ * ∑ i', ∑ l'',
            (G a z y : Matrix _ _ ℂ) i i' * GeI l'' l' *
            L a f x y ⟨z, i', r₀⟩ ⟨e, l'', ν⟩ := fun _ ↦ by
      simp only [regaugeMultiBlockLSymbols, GeI, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hLfac b c f x w z j k _ μ, hR2]; rw [sum_inv_mul_gl_contract_mb (G f x z)]
    have hterm : ∀ p' : Fin (M f x z),
        (∑ j', ∑ k', (G b w z : Matrix _ _ ℂ) j j' * (G c x w : Matrix _ _ ℂ) k k' *
          L b c x z ⟨w, j', k'⟩ ⟨f, p', μ⟩) *
        (∑ i', ∑ l'', (G a z y : Matrix _ _ ℂ) i i' * GeI l'' l' *
          L a f x y ⟨z, i', p'⟩ ⟨e, l'', ν⟩) =
        ∑ i', ∑ j', ∑ k', ∑ l'', W i' j' k' l'' *
          (L b c x z ⟨w, j', k'⟩ ⟨f, p', μ⟩ *
            L a f x y ⟨z, i', p'⟩ ⟨e, l'', ν⟩) := fun _ ↦ by
      rw [mul_comm]; simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      refine Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ ?_)
      refine Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ ?_)
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [W]; ring
    simp_rw [hterm]; exact sum_pull4_mul W _
  rw [hLHS, hRHS]
  exact Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦
    Finset.sum_congr rfl fun k' _ ↦ Finset.sum_congr rfl fun l'' _ ↦
      by rw [hPent a b c e f x y z w i' j' k' l'' μ ν]

/-- The coupled-pentagon locus `MultiBlockCoupledPentagonLocus F` is invariant under
`regaugeMultiBlockLSymbols G` for every `G : ∀ a x y, GL (Fin (M a x y)) ℂ`. -/
theorem multiBlockCoupledPentagon_regauge_invariant (F : FusionFSymbols Nf)
    (G : ∀ a x y, GL (Fin (M a x y)) ℂ) (L : MultiBlockLSymbols Nf M)
    (hL : L ∈ MultiBlockCoupledPentagonLocus F) :
    regaugeMultiBlockLSymbols G L ∈ MultiBlockCoupledPentagonLocus F :=
  ⟨isInvertibleMultiBlockLSymbol_regauge G hL.1, multiBlockCoupledPentagon_regauge F G hL.2⟩

end GaugeAlgebra

/-! ### Realized multi-block `L`-symbols lie in the coupled-pentagon locus -/

section RealizedMultiBlockCoupledPentagon

variable {r s d : ℕ} {χ : Fin r → ℕ} {D : Fin s → ℕ}
  {Nf : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}
  {O : ∀ a : Fin r, MPOTensor d (χ a)} {A : ∀ x : Fin s, MPSTensor d (D x)}
  (VF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
  (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
  (hF : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
    (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O q.1)
    (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2))
  {VA : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ}
  {WA : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ}
  (hAct : ∀ a x, IsBiorthogonalDecomposition (actTensor (O a) (A x))
    (fun q : (y : Fin s) × Fin (M a x y) ↦ A q.1)
    (fun q ↦ VA a x q.1 q.2) (fun q ↦ WA a x q.1 q.2))
  (hNormal : ∀ y, Kraus.IsNormal (A y)) (hD : ∀ y, 0 < D y)

include hF hAct hNormal hD in
/-- Every multi-block `actionLMatrix` realized by exact biorthogonal action maps on positive-bond
normal MPS blocks with a simultaneous positive word span is invertible.
Source: GLM23, `arXiv:2203.12563v3`, `eq:F_symbol2` and `1Fsymbol` (lines 517–552). -/
theorem isInvertibleMultiBlockLSymbol_of_exact_action {Llen : ℕ} (hLpos : 0 < Llen)
    (hSpan : MPSTensor.WordTupleSpanTop A Llen) :
    IsInvertibleMultiBlockLSymbol (actionLMatrix WF VA WA) :=
  fun a b x y ↦
    ⟨inverseActionLMatrix VF VA WA a b x y,
      actionLMatrix_inverse VF WF VA WA hF hAct hNormal hD a b x y hLpos hSpan⟩

include hF hAct hNormal hD in
private theorem mb_seqAnalysis_mul_kronId_WF {Llen : ℕ} (hLpos : 0 < Llen)
    (hSpan : MPSTensor.WordTupleSpanTop A Llen) (a b v : Fin r) (x y z : Fin s)
    (i : Fin (M a z y)) (j : Fin (M b x z)) (η : Fin (Nf a b v))
    (u : Fin (D y)) (yv : Fin (χ v)) (xx : Fin (D x)) :
    (∑ xa : Fin (χ a), ∑ xb : Fin (χ b),
      (∑ t : Fin (D z),
        VA a z y i u (finProdFinEquiv (xa, t)) * VA b x z j t (finProdFinEquiv (xb, xx))) *
        WF a b v η (finProdFinEquiv (xa, xb)) yv) =
    ∑ n : Fin (M v x y),
      actionLMatrix WF VA WA a b x y ⟨z, i, j⟩ ⟨v, n, η⟩ *
        VA v x y n u (finProdFinEquiv (yv, xx)) := by
  classical
  have hAn := actionLMatrix_analysis VF WF VA WA hF hAct hNormal hD a b x hLpos hSpan
  let Fq : FusionActionMultiplicity Nf M a b x y →
      Matrix (Fin (D y)) (Fin (χ a * χ b * D x)) ℂ :=
    fun q ↦ fusionThenActionAnalysis VF VA a b x ⟨⟨q.1, q.2.2⟩, ⟨y, q.2.1⟩⟩
  have hMat : sequentialActionAnalysis VA a b x ⟨⟨z, j⟩, ⟨y, i⟩⟩ =
      ∑ q : FusionActionMultiplicity Nf M a b x y,
        actionLMatrix WF VA WA a b x y ⟨z, i, j⟩ q • Fq q := by
    ext r₀ c₀
    have hu := congrFun (congrFun hAn ⟨y, ⟨z, i, j⟩, r₀⟩) c₀
    rw [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_eq_single y] at hu
    · simp only [Matrix.blockDiagonal'_apply_eq, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
        Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true] at hu
      simpa [Fq, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, MPSTensor.decompositionAnalysis,
        fusionActionCoordinateEquiv, sequentialActionCoordinateEquiv, fusionActionPathEquiv,
        sequentialActionPathEquiv] using hu.symm
    · intro y' hy'
      exact Finset.sum_eq_zero fun _ _ ↦ by
        rw [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hy'), zero_mul]
  have hProd := congrArg (fun Z ↦ (Z * kronId (WF a b v η) (D x)) u (finProdFinEquiv (yv, xx)))
    hMat
  have hLHS :
      (sequentialActionAnalysis VA a b x ⟨⟨z, j⟩, ⟨y, i⟩⟩ * kronId (WF a b v η) (D x))
          u (finProdFinEquiv (yv, xx)) =
      ∑ xa : Fin (χ a), ∑ xb : Fin (χ b),
        (∑ t : Fin (D z),
          VA a z y i u (finProdFinEquiv (xa, t)) * VA b x z j t (finProdFinEquiv (xb, xx))) *
          WF a b v η (finProdFinEquiv (xa, xb)) yv := by
    rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
      ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun xa _ ↦ Finset.sum_congr rfl fun xb _ ↦ ?_
    simp only [kronId, Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    rw [sequentialActionAnalysis_apply VA a b x y z i j xa xb xx u]
  have hkron0 : ∀ {p q : ℕ}, kronId (0 : Matrix (Fin p) (Fin q) ℂ) (D x) = 0 := by
    intro p q; ext r₀ c₀; simp [kronId]
  have hRHS :
      ((∑ q : FusionActionMultiplicity Nf M a b x y,
          actionLMatrix WF VA WA a b x y ⟨z, i, j⟩ q • Fq q) *
          kronId (WF a b v η) (D x)) u (finProdFinEquiv (yv, xx)) =
      ∑ n : Fin (M v x y),
        actionLMatrix WF VA WA a b x y ⟨z, i, j⟩ ⟨v, n, η⟩ *
          VA v x y n u (finProdFinEquiv (yv, xx)) := by
    have hmul : ∀ (c : Fin r) (n : Fin (M c x y)) (μ : Fin (Nf a b c)),
        Fq ⟨c, n, μ⟩ * kronId (WF a b v η) (D x) =
          VA c x y n * kronId (VF a b c μ * WF a b v η) (D x) := fun c n μ ↦ by
      change VA c x y n * kronId (VF a b c μ) (D x) * kronId (WF a b v η) (D x) = _
      rw [Matrix.mul_assoc, kronId_mul]
    rw [Matrix.sum_mul]
    simp only [Matrix.smul_mul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Fintype.sum_sigma, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single v
      (fun c _ hc ↦ Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun μ _ ↦ by
        have horth := (hF a b).orthogonal ⟨c, μ⟩ ⟨v, η⟩ (fun h ↦ hc (congrArg (·.1) h))
        rw [hmul c n μ, horth, hkron0, Matrix.mul_zero, Matrix.zero_apply, mul_zero]) (by simp)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.sum_eq_single η (fun η' _ hη' ↦ by
      have horth := (hF a b).orthogonal ⟨v, η'⟩ ⟨v, η⟩ fun h ↦ hη' (by simpa using h)
      rw [hmul v n η', horth, hkron0, Matrix.mul_zero, Matrix.zero_apply, mul_zero]) (by simp)]
    rw [hmul v n η, (hF a b).retract ⟨v, η⟩, kronId_one, Matrix.mul_one]
  exact hLHS.symm.trans (hProd.trans hRHS)

include hF hAct hNormal hD in
private theorem mb_actionLMatrix_entry_eq_sum (a b c : Fin r) (x y z : Fin s) (i : Fin (M a z y))
    (j : Fin (M b x z)) (k : Fin (M c x y)) (μ : Fin (Nf a b c)) (u₀ : Fin (D y)) :
    (∑ xa : Fin (χ a), ∑ xb : Fin (χ b), ∑ xx : Fin (D x),
      (∑ t : Fin (D z),
        VA a z y i u₀ (finProdFinEquiv (xa, t)) * VA b x z j t (finProdFinEquiv (xb, xx))) *
      (∑ zc : Fin (χ c), WF a b c μ (finProdFinEquiv (xa, xb)) zc *
        WA c x y k (finProdFinEquiv (zc, xx)) u₀)) =
      actionLMatrix WF VA WA a b x y ⟨z, i, j⟩ ⟨c, k, μ⟩ := by
  have hcr := congrArg (fun Z : Matrix (Fin (D y)) (Fin (D y)) ℂ ↦ Z u₀ u₀)
    (actionLMatrix_cross VF WF VA WA hF hAct hNormal hD a b x y ⟨z, i, j⟩ ⟨c, k, μ⟩)
  change (sequentialActionAnalysis VA a b x ⟨⟨z, j⟩, ⟨y, i⟩⟩ *
      fusionThenActionSynthesis WF WA a b x ⟨⟨c, μ⟩, ⟨y, k⟩⟩) u₀ u₀ =
    actionLMatrix WF VA WA a b x y ⟨z, i, j⟩ ⟨c, k, μ⟩ •
      (1 : Matrix (Fin (D y)) (Fin (D y)) ℂ) u₀ u₀ at hcr
  simp only [Matrix.one_apply_eq, smul_eq_mul, mul_one] at hcr
  rw [← hcr, Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
    ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun xa _ ↦ Finset.sum_congr rfl fun xb _ ↦
    Finset.sum_congr rfl fun xx _ ↦ ?_
  rw [sequentialActionAnalysis_apply VA a b x y z i j xa xb xx u₀,
    fusionThenActionSynthesis_apply WF WA a b c x y μ k xa xb xx u₀]

include hF hAct hNormal hD in
/-- **Multi-block coupled pentagon for exact actions on normal MPS blocks:** if `(O, VF, WF)`
satisfies `SatisfiesFusionSynthesisFMove WF F`, then any exact biorthogonal multi-block action on
positive-bond normal MPS blocks admitting a simultaneous positive word span satisfies
`MultiBlockCoupledPentagon F`.
Source: GLM23, `arXiv:2203.12563v3`, `coupledpent` (lines 554–562). -/
theorem multiBlockCoupledPentagon_of_exact_action {F : FusionFSymbols Nf}
    (hFmove : SatisfiesFusionSynthesisFMove WF F) {Llen : ℕ} (hLpos : 0 < Llen)
    (hSpan : MPSTensor.WordTupleSpanTop A Llen) :
    MultiBlockCoupledPentagon F (actionLMatrix WF VA WA) := by
  intro a b c e f x y z w i j k l' μ ν
  let L' := actionLMatrix WF VA WA
  let u₀ : Fin (D y) := ⟨0, hD y⟩
  let Pab xa xb t₂ := ∑ t₁ : Fin (D z),
    VA a z y i u₀ (finProdFinEquiv (xa, t₁)) * VA b w z j t₁ (finProdFinEquiv (xb, t₂))
  let Pbc t₁ xb xc u := ∑ t₂ : Fin (D w),
    VA b w z j t₁ (finProdFinEquiv (xb, t₂)) * VA c x w k t₂ (finProdFinEquiv (xc, u))
  let Qe ze u := WA e x y l' (finProdFinEquiv (ze, u)) u₀
  let T3 xa xb xc u :=
    ∑ t₂ : Fin (D w), Pab xa xb t₂ * VA c x w k t₂ (finProdFinEquiv (xc, u))
  have hT3_eq : ∀ xa xb xc u, T3 xa xb xc u =
      ∑ t₁ : Fin (D z), VA a z y i u₀ (finProdFinEquiv (xa, t₁)) * Pbc t₁ xb xc u := by
    intro xa xb xc u; simp only [T3, Pab, Pbc, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  let S : ℂ := ∑ xa, ∑ xb, ∑ xc, ∑ u, T3 xa xb xc u * ∑ ze, (∑ yf,
    WF b c f μ (finProdFinEquiv (xb, xc)) yf * WF a f e ν (finProdFinEquiv (xa, yf)) ze) * Qe ze u
  have hWay1 : S = ∑ v, ∑ n : Fin (M v w y), ∑ η, ∑ χ',
      L' a b w y ⟨z, i, j⟩ ⟨v, n, η⟩ * L' v c x y ⟨w, n, k⟩ ⟨e, l', χ'⟩ *
        F a b c e ⟨v, η, χ'⟩ ⟨f, μ, ν⟩ := by
    have hterm : ∀ xa xb xc u,
        T3 xa xb xc u * ∑ ze, (∑ yf, WF b c f μ (finProdFinEquiv (xb, xc)) yf *
            WF a f e ν (finProdFinEquiv (xa, yf)) ze) * Qe ze u =
        ∑ v, ∑ η, ∑ χ', (∑ yv, (T3 xa xb xc u *
              WF a b v η (finProdFinEquiv (xa, xb)) yv) *
            ∑ ze, WF v c e χ' (finProdFinEquiv (yv, xc)) ze * Qe ze u) *
          F a b c e ⟨v, η, χ'⟩ ⟨f, μ, ν⟩ := fun xa xb xc u ↦ by
      simp_rw [← hFmove a b c e f μ ν xa xb xc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ ?_))))
      simp_rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hS1 : S = ∑ v, ∑ η, ∑ χ',
          (∑ yv, ∑ xc, ∑ u, (∑ t₂, (∑ xa, ∑ xb,
              Pab xa xb t₂ * WF a b v η (finProdFinEquiv (xa, xb)) yv) *
            VA c x w k t₂ (finProdFinEquiv (xc, u))) *
          ∑ ze, WF v c e χ' (finProdFinEquiv (yv, xc)) ze * Qe ze u) *
        F a b c e ⟨v, η, χ'⟩ ⟨f, μ, ν⟩ := by
      dsimp only [S]; simp_rw [hterm]
      refine (sum4_comm_mb _).trans (Finset.sum_congr rfl fun v _ ↦
        (sum4_comm_mb _).trans (Finset.sum_congr rfl fun η _ ↦
          (sum4_comm_mb _).trans (Finset.sum_congr rfl fun χ' _ ↦ ?_)))
      simp_rw [← Finset.sum_mul]; congr 1
      refine (sum4_comm_mb _).trans (Finset.sum_congr rfl fun yv _ ↦ ?_)
      calc _ = ∑ xc, ∑ u, (∑ xa, ∑ xb,
                T3 xa xb xc u * WF a b v η (finProdFinEquiv (xa, xb)) yv) *
                (∑ ze, WF v c e χ' (finProdFinEquiv (yv, xc)) ze * Qe ze u) := by
            refine (sum2_comm_mb _).trans (Finset.sum_congr rfl fun _ _ ↦
              (sum2_comm_mb _).trans (Finset.sum_congr rfl fun _ _ ↦ ?_))
            simp_rw [← Finset.sum_mul]
        _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
            congr 1; simp only [T3, Finset.sum_mul]; rw [sum2_comm_mb]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
              Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hS1]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hstep : ∀ (η : Fin (Nf a b v)) (χ' : Fin (Nf v c e)),
        (∑ yv, ∑ xc, ∑ u, (∑ t₂, (∑ xa, ∑ xb,
            Pab xa xb t₂ * WF a b v η (finProdFinEquiv (xa, xb)) yv) *
          VA c x w k t₂ (finProdFinEquiv (xc, u))) *
        ∑ ze, WF v c e χ' (finProdFinEquiv (yv, xc)) ze * Qe ze u) =
        ∑ n : Fin (M v w y),
          L' a b w y ⟨z, i, j⟩ ⟨v, n, η⟩ * L' v c x y ⟨w, n, k⟩ ⟨e, l', χ'⟩ :=
      fun η χ' ↦ by
        simp_rw [Pab, mb_seqAnalysis_mul_kronId_WF VF WF hF hAct hNormal hD hLpos hSpan
          a b v w y z i j η u₀]
        have h1 : ∀ yv xc u,
            (∑ t₂, (∑ n, actionLMatrix WF VA WA a b w y ⟨z, i, j⟩ ⟨v, n, η⟩ *
                VA v w y n u₀ (finProdFinEquiv (yv, t₂))) *
              VA c x w k t₂ (finProdFinEquiv (xc, u))) *
            (∑ ze, WF v c e χ' (finProdFinEquiv (yv, xc)) ze * Qe ze u) =
            ∑ n, actionLMatrix WF VA WA a b w y ⟨z, i, j⟩ ⟨v, n, η⟩ *
              ((∑ t₂, VA v w y n u₀ (finProdFinEquiv (yv, t₂)) *
                VA c x w k t₂ (finProdFinEquiv (xc, u))) *
              ∑ ze, WF v c e χ' (finProdFinEquiv (yv, xc)) ze * Qe ze u) := fun yv xc u ↦ by
          have hfac :
              (∑ t₂, (∑ n, actionLMatrix WF VA WA a b w y ⟨z, i, j⟩ ⟨v, n, η⟩ *
                  VA v w y n u₀ (finProdFinEquiv (yv, t₂))) *
                VA c x w k t₂ (finProdFinEquiv (xc, u))) =
              ∑ n, actionLMatrix WF VA WA a b w y ⟨z, i, j⟩ ⟨v, n, η⟩ * ∑ t₂,
                VA v w y n u₀ (finProdFinEquiv (yv, t₂)) *
                  VA c x w k t₂ (finProdFinEquiv (xc, u)) := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun _ _ ↦ ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
          rw [hfac, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
        simp_rw [h1]; rw [sum3_comm_mb]; refine Finset.sum_congr rfl fun n _ ↦ ?_
        simp_rw [← Finset.mul_sum]
        rw [mb_actionLMatrix_entry_eq_sum VF WF hF hAct hNormal hD v c e x y w n k l' χ' u₀]
    simp_rw [hstep, Finset.sum_mul]
    exact (sum2_comm_mb _).trans (Finset.sum_congr rfl fun _ _ ↦ rfl)
  have hWay2 : S = ∑ l : Fin (M f x z),
      L' b c x z ⟨w, j, k⟩ ⟨f, l, μ⟩ * L' a f x y ⟨z, i, l⟩ ⟨e, l', ν⟩ := by
    have hS2 : S = ∑ xa, ∑ yf, ∑ u,
        (∑ t₁, VA a z y i u₀ (finProdFinEquiv (xa, t₁)) *
          ∑ xb, ∑ xc, Pbc t₁ xb xc u * WF b c f μ (finProdFinEquiv (xb, xc)) yf) *
        ∑ ze, WF a f e ν (finProdFinEquiv (xa, yf)) ze * Qe ze u := by
      have hterm2 : ∀ xa xb xc u,
          T3 xa xb xc u * ∑ ze, (∑ yf, WF b c f μ (finProdFinEquiv (xb, xc)) yf *
              WF a f e ν (finProdFinEquiv (xa, yf)) ze) * Qe ze u =
          ∑ yf, (T3 xa xb xc u * WF b c f μ (finProdFinEquiv (xb, xc)) yf) *
            ∑ ze, WF a f e ν (finProdFinEquiv (xa, yf)) ze * Qe ze u := fun _ _ _ _ ↦ by
        simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      dsimp only [S]; simp_rw [hterm2]
      refine Finset.sum_congr rfl fun _ _ ↦ (sum3_comm_mb _).trans
        (Finset.sum_congr rfl fun _ _ ↦ ?_)
      refine (sum2_comm_mb _).trans (Finset.sum_congr rfl fun _ _ ↦ ?_)
      simp_rw [← Finset.sum_mul]; congr 1; simp_rw [hT3_eq, Finset.sum_mul]
      refine (sum2_comm_mb _).trans (Finset.sum_congr rfl fun _ _ ↦ ?_)
      simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [hS2]
    simp_rw [Pbc, mb_seqAnalysis_mul_kronId_WF VF WF hF hAct hNormal hD hLpos hSpan
      b c f x z w j k μ]
    have h1 : ∀ xa yf u,
        (∑ t₁, VA a z y i u₀ (finProdFinEquiv (xa, t₁)) *
          ∑ l, actionLMatrix WF VA WA b c x z ⟨w, j, k⟩ ⟨f, l, μ⟩ *
            VA f x z l t₁ (finProdFinEquiv (yf, u))) *
          (∑ ze, WF a f e ν (finProdFinEquiv (xa, yf)) ze * Qe ze u) =
        ∑ l, actionLMatrix WF VA WA b c x z ⟨w, j, k⟩ ⟨f, l, μ⟩ *
          ((∑ t₁, VA a z y i u₀ (finProdFinEquiv (xa, t₁)) *
            VA f x z l t₁ (finProdFinEquiv (yf, u))) *
          ∑ ze, WF a f e ν (finProdFinEquiv (xa, yf)) ze * Qe ze u) := fun xa yf u ↦ by
      have hfac : (∑ t₁, VA a z y i u₀ (finProdFinEquiv (xa, t₁)) *
            ∑ l, actionLMatrix WF VA WA b c x z ⟨w, j, k⟩ ⟨f, l, μ⟩ *
              VA f x z l t₁ (finProdFinEquiv (yf, u))) =
          ∑ l, actionLMatrix WF VA WA b c x z ⟨w, j, k⟩ ⟨f, l, μ⟩ *
            ∑ t₁, VA a z y i u₀ (finProdFinEquiv (xa, t₁)) *
              VA f x z l t₁ (finProdFinEquiv (yf, u)) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hfac, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
    simp_rw [h1]; rw [sum3_comm_mb]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp_rw [← Finset.mul_sum]
    rw [mb_actionLMatrix_entry_eq_sum VF WF hF hAct hNormal hD a f e x y z i l l' ν u₀]
  exact hWay1.symm.trans hWay2

include hF hAct hNormal hD in
/-- Every multi-block `actionLMatrix` realized by exact biorthogonal actions on positive-bond
normal MPS blocks with a simultaneous positive word span belongs to
`MultiBlockCoupledPentagonLocus F`.
Source: GLM23, `arXiv:2203.12563v3`, §3 (lines 517–562). -/
theorem actionLMatrix_mem_multiBlockCoupledPentagonLocus_of_exact_action {F : FusionFSymbols Nf}
    (hFmove : SatisfiesFusionSynthesisFMove WF F) {Llen : ℕ} (hLpos : 0 < Llen)
    (hSpan : MPSTensor.WordTupleSpanTop A Llen) :
    actionLMatrix WF VA WA ∈ MultiBlockCoupledPentagonLocus F :=
  ⟨isInvertibleMultiBlockLSymbol_of_exact_action VF WF hF hAct hNormal hD hLpos hSpan,
    multiBlockCoupledPentagon_of_exact_action VF WF hF hAct hNormal hD hFmove hLpos hSpan⟩

include hF hAct hD in
/-- Specialization of `actionLMatrix_mem_multiBlockCoupledPentagonLocus_of_exact_action` to
individually one-site injective, pairwise gauge-phase-inequivalent MPS blocks. -/
theorem actionLMatrix_mem_multiBlockCoupledPentagonLocus_of_isInjective {F : FusionFSymbols Nf}
    (hFmove : SatisfiesFusionSynthesisFMove WF F) (hInj : ∀ y, Kraus.IsInjective (A y))
    (hneA : MPSTensor.BlocksNotGaugePhaseEquiv A) :
    actionLMatrix WF VA WA ∈ MultiBlockCoupledPentagonLocus F := by
  obtain ⟨Llen, hLpos, hSpan⟩ :=
    MPSTensor.exists_positive_wordTupleSpanTop_of_isInjective hInj hD hneA
  exact actionLMatrix_mem_multiBlockCoupledPentagonLocus_of_exact_action VF WF hF hAct
    (fun y ↦ (hInj y).isNormal) hD hFmove hLpos hSpan

include hF hAct hNormal hD in
/-- Specialization of `actionLMatrix_mem_multiBlockCoupledPentagonLocus_of_exact_action` to normal,
positive-bond, pairwise gauge-phase-inequivalent MPO blocks using `fusionFMatrix VF WF`. -/
theorem actionLMatrix_mem_multiBlockCoupledPentagonLocus_of_isNormal_mpo
    (hO : ∀ a, Kraus.IsNormal (O a)) (hχ : ∀ a, 0 < χ a)
    (hneO : MPSTensor.BlocksNotGaugePhaseEquiv O) {Llen : ℕ} (hLpos : 0 < Llen)
    (hSpan : MPSTensor.WordTupleSpanTop A Llen) :
    actionLMatrix WF VA WA ∈ MultiBlockCoupledPentagonLocus (fusionFMatrix VF WF) :=
  actionLMatrix_mem_multiBlockCoupledPentagonLocus_of_exact_action VF WF hF hAct hNormal hD
    (satisfiesFusionSynthesisFMove_of_isNormal_separated hO hχ hneO VF WF hF) hLpos hSpan

end RealizedMultiBlockCoupledPentagon

end MPSTensor.MPOSymmetry
