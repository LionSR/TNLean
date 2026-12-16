/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.FundamentalTheorem.Zipper.CompleteZipperFusionBlocked
import TNLean.MPS.Operator.BoundaryActionTreeEntries
import TNLean.MPS.Operator.Fusion.BoundaryFusionFMatrix
import TNLean.MPS.Operator.PairAlphabet
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionPointwiseSpectralBasis
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.GroupMPOEndpointEmbedding

/-!
# Single-block coupled pentagon locus and gauge invariance

Establishes the algebraic coupled-pentagon locus for single-block action `L`-symbols under general
finite fusion-category MPO symmetries with arbitrary fusion multiplicities `Nf a b c : ℕ` and
arbitrary single-block action multiplicities `m a : ℕ`:

1. `FusionFSymbols`, `IsInvertibleSingleBlockLSymbol`, `SingleBlockCoupledPentagon`, and
   `SingleBlockCoupledPentagonLocus` define the invertibility and coupled-pentagon equations on
   `SingleBlockLSymbols Nf m` matching the typed GLM23 convention.
2. `isInvertibleSingleBlockLSymbol_regauge`, `singleBlockCoupledPentagon_regauge`, and
   `coupledPentagon_regauge_invariant` prove that the coupled-pentagon locus is invariant under
   `regaugeSingleBlockLSymbols G` for every `G : ∀ a, GL (Fin (m a)) ℂ`.
3. `isInvertibleSingleBlockLSymbol_of_exact_action`,
   `satisfiesFusionSynthesisFMove_of_isNormal_separated`,
   `singleBlockCoupledPentagon_of_exact_action`,
   `realizedSingleBlockLSymbols_subset_coupledPentagon`, and
   `realizedSingleBlockLSymbols_subset_coupledPentagon_of_isNormal` prove that every single-block
   `L`-symbol realized by an exact biorthogonal action on a positive-bond normal MPS tensor (with
   no one-site injectivity required on the MPS) belongs to `SingleBlockCoupledPentagonLocus F`.

**Local fix (multiplicity indices):** The coupled pentagon uses the typed `F`-matrix orientation
with left-tree rows `(v, η, χ')` and right-tree columns `(f, μ, ν)`, matching
`MPOTensor.fusionFMatrix` and correcting the reversed index pairs in GLM23. See
`docs/paper-gaps/glm23_multiplicity_l_indices.tex`.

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

/-! ### Coupled pentagon locus and fusion synthesis `F`-move -/

section CoupledPentagonDefs

/-- Ambient space of fusion `F`-symbol families for fusion multiplicities `Nf` in the GLM23
analysis-oriented convention (`FusionLeftMultiplicity` rows, `FusionRightMultiplicity` columns).
Source: GLM23, `arXiv:2203.12563v3`, `Fsymbolsdef`. -/
abbrev FusionFSymbols {r : ℕ} (Nf : Fin r → Fin r → Fin r → ℕ) :=
  ∀ a b c e : Fin r,
    Matrix (FusionLeftMultiplicity Nf a b c e) (FusionRightMultiplicity Nf a b c e) ℂ

/-- Invertibility of every two-operator block `L a b` of a `SingleBlockLSymbols Nf m` family:
each matrix `L a b` admits a two-sided matrix inverse between the sequential-action and
fusion-then-action multiplicity spaces.
Source: GLM23, `arXiv:2203.12563v3`, `eq:F_symbol2` and `1Fsymbol` (lines 517–552). -/
def IsInvertibleSingleBlockLSymbol {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    {m : Fin r → ℕ} (L : SingleBlockLSymbols Nf m) : Prop :=
  ∀ a b : Fin r,
    ∃ M : Matrix (FusionActionMultiplicity Nf (fun c (_ _ : Fin 1) ↦ m c) a b 0 0)
        (SequentialActionMultiplicity (fun c (_ _ : Fin 1) ↦ m c) a b 0 0) ℂ,
      L a b * M = 1 ∧ M * L a b = 1

/-- **Single-block coupled pentagon equation:** coherence relation satisfied by a single-block
action `L`-symbol family `L : SingleBlockLSymbols Nf m` coupled to fusion `F`-symbols
`F : FusionFSymbols Nf`.
Source: GLM23, `arXiv:2203.12563v3`, `coupledpent` (lines 554–562). -/
def SingleBlockCoupledPentagon {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    {m : Fin r → ℕ} (F : FusionFSymbols Nf) (L : SingleBlockLSymbols Nf m) : Prop :=
  ∀ (a b c e f : Fin r) (i : Fin (m a)) (j : Fin (m b)) (k : Fin (m c)) (l' : Fin (m e))
    (μ : Fin (Nf b c f)) (ν : Fin (Nf a f e)),
    (∑ v : Fin r, ∑ n : Fin (m v), ∑ η : Fin (Nf a b v), ∑ χ' : Fin (Nf v c e),
      L a b ⟨0, i, j⟩ ⟨v, n, η⟩ * L v c ⟨0, n, k⟩ ⟨e, l', χ'⟩ *
        F a b c e ⟨v, η, χ'⟩ ⟨f, μ, ν⟩) =
    ∑ l : Fin (m f),
      L b c ⟨0, j, k⟩ ⟨f, l, μ⟩ * L a f ⟨0, i, l⟩ ⟨e, l', ν⟩

/-- The algebraic locus of invertible single-block action `L`-symbols solving the coupled pentagon
equation for fusion `F`-symbols `F`.
Source: GLM23, `arXiv:2203.12563v3`, `coupledpent` (lines 517–562). -/
def SingleBlockCoupledPentagonLocus {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    {m : Fin r → ℕ} (F : FusionFSymbols Nf) : Set (SingleBlockLSymbols Nf m) :=
  { L | IsInvertibleSingleBlockLSymbol L ∧ SingleBlockCoupledPentagon F L }

/-- **Fusion synthesis `F`-move:** right-associated triple fusion synthesis contractions expand in
the left-associated triple fusion synthesis basis with coefficients `F`.
Source: GLM23, `arXiv:2203.12563v3`, `Fsymbolsdef`; arXiv:1511.08090, `Fmove` (lines 248–251). -/
def SatisfiesFusionSynthesisFMove {r : ℕ} {χ : Fin r → ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ}
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (F : FusionFSymbols Nf) : Prop :=
  ∀ (a b c e f : Fin r) (μ : Fin (Nf b c f)) (ν : Fin (Nf a f e))
    (xa : Fin (χ a)) (xb : Fin (χ b)) (xc : Fin (χ c)) (z : Fin (χ e)),
    (∑ v : Fin r, ∑ η : Fin (Nf a b v), ∑ χ' : Fin (Nf v c e),
      (∑ y : Fin (χ v),
        WF a b v η (finProdFinEquiv (xa, xb)) y *
          WF v c e χ' (finProdFinEquiv (y, xc)) z) *
        F a b c e ⟨v, η, χ'⟩ ⟨f, μ, ν⟩) =
    ∑ y : Fin (χ f),
      WF b c f μ (finProdFinEquiv (xb, xc)) y * WF a f e ν (finProdFinEquiv (xa, y)) z

end CoupledPentagonDefs

/-! ### Gauge invariance of the coupled pentagon locus -/

section GaugeInvariance

private def seqGaugeMat {r : ℕ} {m : Fin r → ℕ} (G : ∀ a : Fin r, GL (Fin (m a)) ℂ)
    (a b : Fin r) :
    Matrix (SequentialActionMultiplicity (fun c (_ _ : Fin 1) ↦ m c) a b 0 0)
      (SequentialActionMultiplicity (fun c (_ _ : Fin 1) ↦ m c) a b 0 0) ℂ :=
  fun p q ↦ (G a : Matrix _ _ ℂ) p.2.1 q.2.1 * (G b : Matrix _ _ ℂ) p.2.2 q.2.2

private def fusGaugeMat {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    (G : ∀ a : Fin r, GL (Fin (m a)) ℂ) (a b : Fin r) :
    Matrix (FusionActionMultiplicity Nf (fun c (_ _ : Fin 1) ↦ m c) a b 0 0)
      (FusionActionMultiplicity Nf (fun c (_ _ : Fin 1) ↦ m c) a b 0 0) ℂ :=
  fun p q ↦
    if hc : p.1 = q.1 then
      if p.2.2 = hc ▸ q.2.2 then ((G p.1 : Matrix _ _ ℂ) p.2.1 (hc ▸ q.2.1)) else 0
    else 0

private theorem seqGaugeMat_mul {r : ℕ} {m : Fin r → ℕ}
    (G H : ∀ a : Fin r, GL (Fin (m a)) ℂ) (a b : Fin r) :
    seqGaugeMat G a b * seqGaugeMat H a b = seqGaugeMat (fun c ↦ G c * H c) a b := by
  ext ⟨z₁, i, j⟩ ⟨z₂, i', j'⟩
  obtain rfl : z₁ = 0 := Fin.eq_zero z₁
  obtain rfl : z₂ = 0 := Fin.eq_zero z₂
  simp only [Matrix.mul_apply, seqGaugeMat, Fintype.sum_sigma, Fin.sum_univ_one,
    Fintype.sum_prod_type, Units.val_mul]
  calc ∑ x : Fin (m a), ∑ y : Fin (m b),
        ((G a : Matrix _ _ ℂ) i x * (G b : Matrix _ _ ℂ) j y) *
          ((H a : Matrix _ _ ℂ) x i' * (H b : Matrix _ _ ℂ) y j')
      = (∑ x : Fin (m a), (G a : Matrix _ _ ℂ) i x * (H a : Matrix _ _ ℂ) x i') *
          (∑ y : Fin (m b), (G b : Matrix _ _ ℂ) j y * (H b : Matrix _ _ ℂ) y j') := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ by ring
    _ = _ := rfl

private theorem seqGaugeMat_one {r : ℕ} {m : Fin r → ℕ} (a b : Fin r) :
    seqGaugeMat (m := m) (fun _ ↦ 1) a b = 1 := by
  ext ⟨z₁, i, j⟩ ⟨z₂, i', j'⟩
  obtain rfl : z₁ = 0 := Fin.eq_zero z₁
  obtain rfl : z₂ = 0 := Fin.eq_zero z₂
  simp only [seqGaugeMat, Units.val_one, Matrix.one_apply, Sigma.mk.inj_iff, heq_eq_eq, true_and,
    Prod.mk.injEq]
  by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj]

private theorem fusGaugeMat_mul {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    {m : Fin r → ℕ} (G H : ∀ a : Fin r, GL (Fin (m a)) ℂ) (a b : Fin r) :
    fusGaugeMat (Nf := Nf) G a b * fusGaugeMat (Nf := Nf) H a b =
      fusGaugeMat (Nf := Nf) (fun c ↦ G c * H c) a b := by
  ext ⟨c₁, k₁, μ₁⟩ ⟨c₂, k₂, μ₂⟩
  simp only [Matrix.mul_apply, fusGaugeMat, Fintype.sum_sigma, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single c₁]
  · simp only [↓reduceDIte]
    by_cases h12 : c₁ = c₂
    · subst h12
      simp only [↓reduceDIte]
      have hμ : ∀ x : Fin (m c₁),
          (∑ μ : Fin (Nf a b c₁),
            (if μ₁ = μ then (G c₁ : Matrix _ _ ℂ) k₁ x else 0) *
              (if μ = μ₂ then (H c₁ : Matrix _ _ ℂ) x k₂ else 0)) =
            if μ₁ = μ₂ then
              (G c₁ : Matrix _ _ ℂ) k₁ x * (H c₁ : Matrix _ _ ℂ) x k₂
            else 0 := fun x ↦ by
        rw [Finset.sum_eq_single μ₁]
        · by_cases h : μ₁ = μ₂ <;> simp [h]
        · intro μ _ hμ1; simp [hμ1.symm]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      simp_rw [hμ]
      by_cases h : μ₁ = μ₂
      · subst h; simp [Units.val_mul, Matrix.mul_apply]
      · simp [h]
    · simp [h12]
  · intro c _ hc; simp [hc.symm]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private theorem fusGaugeMat_one {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    {m : Fin r → ℕ} (a b : Fin r) :
    fusGaugeMat (Nf := Nf) (m := m) (fun _ ↦ 1) a b = 1 := by
  ext ⟨c₁, k₁, μ₁⟩ ⟨c₂, k₂, μ₂⟩
  simp only [fusGaugeMat, Units.val_one, Matrix.one_apply]
  by_cases hc : c₁ = c₂
  · subst hc
    simp only [↓reduceDIte, Sigma.mk.inj_iff, heq_eq_eq, true_and, Prod.mk.injEq]
    by_cases hk : k₁ = k₂ <;> by_cases hμ : μ₁ = μ₂ <;> simp [hk, hμ]
  · simp [hc]

private theorem sum2_comm {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]
    (f : α → β → ι → ℂ) :
    (∑ a, ∑ b, ∑ x, f a b x) = ∑ x, ∑ a, ∑ b, f a b x :=
  (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm

private theorem sum3_comm {α β γ ι : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype ι]
    (f : α → β → γ → ι → ℂ) :
    (∑ a, ∑ b, ∑ c, ∑ x, f a b c x) = ∑ x, ∑ a, ∑ b, ∑ c, f a b c x :=
  (Finset.sum_congr rfl fun _ _ ↦ sum2_comm _).trans Finset.sum_comm

private theorem sum4_comm {α β γ δ ι : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] [Fintype ι] (f : α → β → γ → δ → ι → ℂ) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ x, f a b c d x) =
      ∑ x, ∑ a, ∑ b, ∑ c, ∑ d, f a b c d x :=
  (Finset.sum_congr rfl fun _ _ ↦ sum3_comm _).trans Finset.sum_comm

private theorem regaugeSingleBlockLSymbols_eq_mul {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    {m : Fin r → ℕ} (G : ∀ a : Fin r, GL (Fin (m a)) ℂ) (L : SingleBlockLSymbols Nf m)
    (a b : Fin r) :
    regaugeSingleBlockLSymbols G L a b =
      seqGaugeMat G a b * L a b * fusGaugeMat (Nf := Nf) (fun c ↦ (G c)⁻¹) a b := by
  ext ⟨z, i, j⟩ ⟨c, k, μ⟩
  obtain rfl : z = 0 := Fin.eq_zero z
  simp only [regaugeSingleBlockLSymbols, Matrix.mul_apply, seqGaugeMat, fusGaugeMat,
    Fintype.sum_sigma, Fintype.sum_prod_type, Fin.sum_univ_one]
  rw [Finset.sum_eq_single c]
  · simp only [↓reduceDIte]
    have hμ : ∀ k' : Fin (m c),
        (∑ μ' : Fin (Nf a b c),
          (∑ i' : Fin (m a), ∑ j' : Fin (m b),
            (G a : Matrix _ _ ℂ) i i' * (G b : Matrix _ _ ℂ) j j' *
              L a b ⟨0, i', j'⟩ ⟨c, k', μ'⟩) *
            if μ' = μ then (((G c)⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) k' k else 0) =
        ∑ i' : Fin (m a), ∑ j' : Fin (m b),
          (G a : Matrix _ _ ℂ) i i' * (G b : Matrix _ _ ℂ) j j' *
            (((G c)⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) k' k *
            L a b ⟨0, i', j'⟩ ⟨c, k', μ⟩ :=
      fun k' ↦ by
        rw [Finset.sum_eq_single μ]
        · simp only [↓reduceIte, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ by ring
        · intro μ' _ hμ'; simp [hμ']
        · intro hm; exact (hm (Finset.mem_univ _)).elim
    exact (sum2_comm _).trans (Finset.sum_congr rfl fun k' _ ↦ (hμ k').symm)
  · intro c' _ hc'; simp [hc']
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Action-multiplicity regauging preserves `IsInvertibleSingleBlockLSymbol`. -/
theorem isInvertibleSingleBlockLSymbol_regauge {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    {m : Fin r → ℕ} (G : ∀ a : Fin r, GL (Fin (m a)) ℂ) {L : SingleBlockLSymbols Nf m}
    (hInv : IsInvertibleSingleBlockLSymbol L) :
    IsInvertibleSingleBlockLSymbol (regaugeSingleBlockLSymbols G L) := by
  intro a b
  obtain ⟨M, hLM, hML⟩ := hInv a b
  let S := seqGaugeMat G a b
  let Sinv := seqGaugeMat (fun c ↦ (G c)⁻¹) a b
  let T := fusGaugeMat (Nf := Nf) (fun c ↦ (G c)⁻¹) a b
  let Tinv := fusGaugeMat (Nf := Nf) G a b
  have hSS : S * Sinv = 1 := by
    rw [seqGaugeMat_mul]; simpa only [mul_inv_cancel] using seqGaugeMat_one (m := m) a b
  have hSS' : Sinv * S = 1 := by
    rw [seqGaugeMat_mul]; simpa only [inv_mul_cancel] using seqGaugeMat_one (m := m) a b
  have hTT : T * Tinv = 1 := by
    rw [fusGaugeMat_mul]; simpa only [inv_mul_cancel] using fusGaugeMat_one (Nf := Nf) (m := m) a b
  have hTT' : Tinv * T = 1 := by
    rw [fusGaugeMat_mul]; simpa only [mul_inv_cancel] using fusGaugeMat_one (Nf := Nf) (m := m) a b
  refine ⟨Tinv * M * Sinv, ?_, ?_⟩
  · rw [regaugeSingleBlockLSymbols_eq_mul]
    calc S * L a b * T * (Tinv * M * Sinv)
        = S * (L a b * ((T * Tinv) * M)) * Sinv := by simp only [Matrix.mul_assoc]
      _ = S * (L a b * M) * Sinv := by rw [hTT, Matrix.one_mul]
      _ = 1 := by rw [hLM, Matrix.mul_one, hSS]
  · rw [regaugeSingleBlockLSymbols_eq_mul]
    calc Tinv * M * Sinv * (S * L a b * T)
        = Tinv * (M * ((Sinv * S) * L a b)) * T := by simp only [Matrix.mul_assoc]
      _ = Tinv * (M * L a b) * T := by rw [hSS', Matrix.one_mul]
      _ = 1 := by rw [hML, Matrix.mul_one, hTT']

private theorem sum_inv_mul_gl_contract {n : ℕ} (G : GL (Fin n) ℂ) (P Q : Fin n → ℂ) :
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
  calc (∑ k : Fin n,
          (∑ p : Fin n, (((G⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) p k) * P p) *
          (∑ q : Fin n, (G : Matrix _ _ ℂ) k q * Q q))
      = ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n,
          P p * Q q *
            ((((G⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) p k) * (G : Matrix _ _ ℂ) k q) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    _ = ∑ p : Fin n, ∑ q : Fin n, P p * Q q *
          (∑ k : Fin n,
            (((G⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) p k) * (G : Matrix _ _ ℂ) k q) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ p : Fin n, P p * Q p :=
        Finset.sum_congr rfl fun p _ ↦ by
          simp only [hInv, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
            ↓reduceIte]

/-- Action-multiplicity regauging preserves `SingleBlockCoupledPentagon F`.
Source: GLM23, `arXiv:2203.12563v3`, lines 554–605. -/
theorem singleBlockCoupledPentagon_regauge {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    {m : Fin r → ℕ} (F : FusionFSymbols Nf) (G : ∀ a : Fin r, GL (Fin (m a)) ℂ)
    {L : SingleBlockLSymbols Nf m} (hPent : SingleBlockCoupledPentagon F L) :
    SingleBlockCoupledPentagon F (regaugeSingleBlockLSymbols G L) := by
  intro a b c e f i j k l' μ ν
  let W : Fin (m a) → Fin (m b) → Fin (m c) → Fin (m e) → ℂ := fun i' j' k' l'' ↦
    (G a : Matrix _ _ ℂ) i i' * (G b : Matrix _ _ ℂ) j j' *
      (G c : Matrix _ _ ℂ) k k' * (((G e)⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) l'' l'
  have hL_fac : ∀ (x y z : Fin r) (ix : Fin (m x)) (iy : Fin (m y)) (iz : Fin (m z))
      (α : Fin (Nf x y z)),
      regaugeSingleBlockLSymbols G L x y ⟨0, ix, iy⟩ ⟨z, iz, α⟩ =
        ∑ p : Fin (m z), (((G z)⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) p iz *
          (∑ ix' : Fin (m x), ∑ iy' : Fin (m y),
            (G x : Matrix _ _ ℂ) ix ix' * (G y : Matrix _ _ ℂ) iy iy' *
              L x y ⟨0, ix', iy'⟩ ⟨z, p, α⟩) := fun x y z ix iy iz α ↦ by
    simp only [regaugeSingleBlockLSymbols, Finset.mul_sum]
    exact (sum2_comm _).trans (Finset.sum_congr rfl fun p _ ↦
      Finset.sum_congr rfl fun ix' _ ↦ Finset.sum_congr rfl fun iy' _ ↦ by ring)
  have hR_fac : ∀ (x y z : Fin r) (ix : Fin (m x)) (iy : Fin (m y)) (iz : Fin (m z))
      (α : Fin (Nf x y z)),
      regaugeSingleBlockLSymbols G L x y ⟨0, ix, iy⟩ ⟨z, iz, α⟩ =
        ∑ q : Fin (m x), (G x : Matrix _ _ ℂ) ix q *
          (∑ iy' : Fin (m y), ∑ iz' : Fin (m z),
            (G y : Matrix _ _ ℂ) iy iy' * (((G z)⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) iz' iz *
              L x y ⟨0, q, iy'⟩ ⟨z, iz', α⟩) := fun x y z ix iy iz α ↦ by
    simp only [regaugeSingleBlockLSymbols, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun iy' _ ↦
      Finset.sum_congr rfl fun iz' _ ↦ by ring
  have hR_fac2 : ∀ (x y z : Fin r) (ix : Fin (m x)) (iy : Fin (m y)) (iz : Fin (m z))
      (α : Fin (Nf x y z)),
      regaugeSingleBlockLSymbols G L x y ⟨0, ix, iy⟩ ⟨z, iz, α⟩ =
        ∑ q : Fin (m y), (G y : Matrix _ _ ℂ) iy q *
          (∑ ix' : Fin (m x), ∑ iz' : Fin (m z),
            (G x : Matrix _ _ ℂ) ix ix' * (((G z)⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) iz' iz *
              L x y ⟨0, ix', q⟩ ⟨z, iz', α⟩) := fun x y z ix iy iz α ↦ by
    simp only [regaugeSingleBlockLSymbols, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun ix' _ ↦
      Finset.sum_congr rfl fun iz' _ ↦ by ring
  have hinnerL : ∀ (v : Fin r) (η : Fin (Nf a b v)) (χ' : Fin (Nf v c e)),
      (∑ n : Fin (m v),
        regaugeSingleBlockLSymbols G L a b ⟨0, i, j⟩ ⟨v, n, η⟩ *
          regaugeSingleBlockLSymbols G L v c ⟨0, n, k⟩ ⟨e, l', χ'⟩) =
      ∑ i', ∑ j', ∑ k', ∑ l'', W i' j' k' l'' *
        (∑ n : Fin (m v),
          L a b ⟨0, i', j'⟩ ⟨v, n, η⟩ * L v c ⟨0, n, k'⟩ ⟨e, l'', χ'⟩) :=
    fun v η χ' ↦ by
      conv_lhs =>
        arg 2; ext n
        rw [hL_fac a b v i j n η, hR_fac v c e n k l' χ']
      rw [sum_inv_mul_gl_contract (G v)]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i' _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j' _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k' _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l'' _ ↦ ?_
      exact Finset.sum_congr rfl fun n _ ↦ by dsimp only [W]; ring
  have hLHS :
      (∑ v : Fin r, ∑ n : Fin (m v), ∑ η : Fin (Nf a b v), ∑ χ' : Fin (Nf v c e),
        regaugeSingleBlockLSymbols G L a b ⟨0, i, j⟩ ⟨v, n, η⟩ *
          regaugeSingleBlockLSymbols G L v c ⟨0, n, k⟩ ⟨e, l', χ'⟩ *
          F a b c e ⟨v, η, χ'⟩ ⟨f, μ, ν⟩) =
      ∑ i', ∑ j', ∑ k', ∑ l'', W i' j' k' l'' *
        (∑ v : Fin r, ∑ n : Fin (m v), ∑ η : Fin (Nf a b v), ∑ χ' : Fin (Nf v c e),
          L a b ⟨0, i', j'⟩ ⟨v, n, η⟩ * L v c ⟨0, n, k'⟩ ⟨e, l'', χ'⟩ *
            F a b c e ⟨v, η, χ'⟩ ⟨f, μ, ν⟩) := by
    have hpull : ∀ v : Fin r,
        (∑ n : Fin (m v), ∑ η : Fin (Nf a b v), ∑ χ' : Fin (Nf v c e),
          regaugeSingleBlockLSymbols G L a b ⟨0, i, j⟩ ⟨v, n, η⟩ *
            regaugeSingleBlockLSymbols G L v c ⟨0, n, k⟩ ⟨e, l', χ'⟩ *
            F a b c e ⟨v, η, χ'⟩ ⟨f, μ, ν⟩) =
        ∑ i', ∑ j', ∑ k', ∑ l'', W i' j' k' l'' *
          (∑ n : Fin (m v), ∑ η : Fin (Nf a b v), ∑ χ' : Fin (Nf v c e),
            L a b ⟨0, i', j'⟩ ⟨v, n, η⟩ * L v c ⟨0, n, k'⟩ ⟨e, l'', χ'⟩ *
              F a b c e ⟨v, η, χ'⟩ ⟨f, μ, ν⟩) := fun v ↦ by
      calc _ = ∑ η, ∑ χ',
              (∑ n : Fin (m v),
                regaugeSingleBlockLSymbols G L a b ⟨0, i, j⟩ ⟨v, n, η⟩ *
                  regaugeSingleBlockLSymbols G L v c ⟨0, n, k⟩ ⟨e, l', χ'⟩) *
                F a b c e ⟨v, η, χ'⟩ ⟨f, μ, ν⟩ := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun η _ ↦ ?_
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun χ' _ ↦ by rw [Finset.sum_mul]
        _ = ∑ η, ∑ χ', ∑ i', ∑ j', ∑ k', ∑ l'', W i' j' k' l'' *
              (∑ n : Fin (m v), L a b ⟨0, i', j'⟩ ⟨v, n, η⟩ *
                L v c ⟨0, n, k'⟩ ⟨e, l'', χ'⟩ *
                F a b c e ⟨v, η, χ'⟩ ⟨f, μ, ν⟩) := by
            refine Finset.sum_congr rfl fun η _ ↦ Finset.sum_congr rfl fun χ' _ ↦ ?_
            rw [hinnerL v η χ', Finset.sum_mul]
            refine Finset.sum_congr rfl fun i' _ ↦ by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j' _ ↦ by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k' _ ↦ by
                  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l'' _ ↦ by
                    rw [mul_assoc, Finset.sum_mul]
        _ = _ := by
            rw [sum2_comm]; refine Finset.sum_congr rfl fun i' _ ↦ ?_
            rw [sum2_comm]; refine Finset.sum_congr rfl fun j' _ ↦ ?_
            rw [sum2_comm]; refine Finset.sum_congr rfl fun k' _ ↦ ?_
            rw [sum2_comm]; refine Finset.sum_congr rfl fun l'' _ ↦ ?_
            simp_rw [← Finset.mul_sum]; exact congrArg (W i' j' k' l'' * ·) (sum2_comm _)
    simp_rw [hpull]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i' _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j' _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l'' _ ↦ (Finset.mul_sum _ _ _).symm
  have hRHS :
      (∑ l : Fin (m f),
        regaugeSingleBlockLSymbols G L b c ⟨0, j, k⟩ ⟨f, l, μ⟩ *
          regaugeSingleBlockLSymbols G L a f ⟨0, i, l⟩ ⟨e, l', ν⟩) =
      ∑ i', ∑ j', ∑ k', ∑ l'', W i' j' k' l'' *
        (∑ p' : Fin (m f),
          L b c ⟨0, j', k'⟩ ⟨f, p', μ⟩ * L a f ⟨0, i', p'⟩ ⟨e, l'', ν⟩) := by
    conv_lhs =>
      arg 2; ext l
      rw [hL_fac b c f j k l μ, hR_fac2 a f e i l l' ν]
    rw [sum_inv_mul_gl_contract (G f)]
    have hterm : ∀ p' : Fin (m f),
        (∑ j', ∑ k', (G b : Matrix _ _ ℂ) j j' * (G c : Matrix _ _ ℂ) k k' *
          L b c ⟨0, j', k'⟩ ⟨f, p', μ⟩) *
        (∑ i', ∑ l'',
          (G a : Matrix _ _ ℂ) i i' * (((G e)⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) l'' l' *
          L a f ⟨0, i', p'⟩ ⟨e, l'', ν⟩) =
        ∑ i', ∑ j', ∑ k', ∑ l'', W i' j' k' l'' *
          (L b c ⟨0, j', k'⟩ ⟨f, p', μ⟩ *
            L a f ⟨0, i', p'⟩ ⟨e, l'', ν⟩) := fun p' ↦ by
      rw [mul_comm]; simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i' _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j' _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k' _ ↦ ?_
      exact Finset.sum_congr rfl fun l'' _ ↦ by dsimp only [W]; ring
    simp_rw [hterm]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i' _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j' _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l'' _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hLHS, hRHS]
  exact Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦
    Finset.sum_congr rfl fun k' _ ↦ Finset.sum_congr rfl fun l'' _ ↦
      by rw [hPent a b c e f i' j' k' l'' μ ν]

/-- The coupled-pentagon locus `SingleBlockCoupledPentagonLocus F` is invariant under
`regaugeSingleBlockLSymbols G` for every `G : ∀ a, GL (Fin (m a)) ℂ`. -/
theorem coupledPentagon_regauge_invariant {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    {m : Fin r → ℕ} (F : FusionFSymbols Nf) (G : ∀ a : Fin r, GL (Fin (m a)) ℂ)
    (L : SingleBlockLSymbols Nf m) (hL : L ∈ SingleBlockCoupledPentagonLocus F) :
    regaugeSingleBlockLSymbols G L ∈ SingleBlockCoupledPentagonLocus F :=
  ⟨isInvertibleSingleBlockLSymbol_regauge G hL.1, singleBlockCoupledPentagon_regauge F G hL.2⟩

end GaugeInvariance

/-! ### Realized single-block `L`-symbols lie in the coupled-pentagon locus -/

section RealizedCoupledPentagon

private theorem wordTupleSpanTop_singleBlock_of_isNBlkInjective {d D L : ℕ} {A : MPSTensor d D}
    (hInj : Kraus.IsNBlkInjective A L) :
    MPSTensor.WordTupleSpanTop (fun _ : Fin 1 ↦ A) L := by
  rw [MPSTensor.WordTupleSpanTop, eq_top_iff]
  intro M _
  have hM0 : M 0 ∈ Submodule.span ℂ
      (Set.range fun σ : Fin L → Fin d ↦ Kraus.evalWord A (List.ofFn σ)) := by
    rw [show Submodule.span ℂ _ = ⊤ from hInj]; trivial
  have hmap : ∀ X ∈ Submodule.span ℂ
      (Set.range fun σ : Fin L → Fin d ↦ Kraus.evalWord A (List.ofFn σ)),
      (fun _ : Fin 1 ↦ X) ∈ Submodule.span ℂ
        (Set.range (MPSTensor.wordTuple (fun _ : Fin 1 ↦ A) L)) := by
    intro X hX
    induction hX using Submodule.span_induction with
    | mem _ hY =>
      obtain ⟨σ, rfl⟩ := hY
      exact Submodule.subset_span ⟨σ, rfl⟩
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
    | smul c _ _ h₁ => exact Submodule.smul_mem _ c h₁
  have hMeq : M = fun _ : Fin 1 ↦ M 0 := funext fun x ↦ by rw [Fin.eq_zero x]
  rw [hMeq]
  exact hmap (M 0) hM0

/-- Every single-block action `L`-symbol realized by exact biorthogonal action maps on a
positive-bond normal MPS tensor is invertible (no one-site injectivity of `A` is needed).
Source: GLM23, `arXiv:2203.12563v3`, `eq:F_symbol2` and `1Fsymbol` (lines 517–552). -/
theorem isInvertibleSingleBlockLSymbol_of_exact_action {r d D : ℕ} {χ : Fin r → ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    {O : ∀ a : Fin r, MPOTensor d (χ a)}
    (VF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (hF : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2))
    {A : MPSTensor d D} (hA : Kraus.IsNormal A) (hD : 0 < D)
    {VA : ∀ a, Fin (m a) → Matrix (Fin D) (Fin (χ a * D)) ℂ}
    {WA : ∀ a, Fin (m a) → Matrix (Fin (χ a * D)) (Fin D) ℂ}
    (hAct : ∀ a, IsBiorthogonalDecomposition (actTensor (O a) A) (fun _ : Fin (m a) ↦ A)
      (VA a) (WA a)) :
    IsInvertibleSingleBlockLSymbol (singleBlockActionLMatrix WF VA WA) := by
  obtain ⟨Llen, hLpos, hLinj⟩ := hA
  have hSpan := wordTupleSpanTop_singleBlock_of_isNBlkInjective hLinj
  intro a b
  exact ⟨inverseActionLMatrix (D := fun _ : Fin 1 ↦ D) (M := fun c _ _ ↦ m c) VF
      (fun c _ _ ↦ VA c) (fun c _ _ ↦ WA c) a b 0 0,
    actionLMatrix_inverse (D := fun _ : Fin 1 ↦ D) (M := fun c _ _ ↦ m c) VF WF
      (fun c _ _ ↦ VA c) (fun c _ _ ↦ WA c) hF (fun c _ ↦ singleBlockBiorthogonal (hAct c))
      (fun _ ↦ ⟨Llen, hLpos, hLinj⟩) (fun _ ↦ hD) a b 0 0 hLpos hSpan⟩

/-- Exact fusion maps for normal, positive-bond, pairwise gauge-phase-inequivalent MPO blocks
automatically satisfy `SatisfiesFusionSynthesisFMove WF (fusionFMatrix VF WF)`.
Source: GLM23, `arXiv:2203.12563v3`, `Fsymbolsdef`; arXiv:1511.08090, `Fmove` (lines 248–277). -/
theorem satisfiesFusionSynthesisFMove_of_isNormal_separated {r d : ℕ} {χ : Fin r → ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {O : ∀ a : Fin r, MPOTensor d (χ a)}
    (hO : ∀ a, Kraus.IsNormal (O a)) (hχ : ∀ a, 0 < χ a)
    (hneO : MPSTensor.BlocksNotGaugePhaseEquiv O)
    (VF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (hF : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2)) :
    SatisfiesFusionSynthesisFMove WF (fusionFMatrix VF WF) := by
  classical
  let hspec := (exists_blockOp_isMPOBlockLeftInverse O hO hχ hneO).choose_spec
  let hFblock (a b : Fin r) : IsBiorthogonalDecomposition
      (mulTensor ((O a).blockOp _) ((O b).blockOp _))
      (fun q : (c : Fin r) × Fin (Nf a b c) ↦ (O q.1).blockOp _)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2) :=
    (hF a b).ofWords (fun I ↦ List.ofFn fun k ↦ (I.1 k, I.2 k))
      (fun _ ↦ mt List.ofFn_eq_nil_iff.1 hspec.1.ne')
      (fun I ↦ by rw [← MPOTensor.blockOp_mulTensor]; rfl) (fun _ _ ↦ rfl)
  let Fus := CompleteZipperFusionFamily.ofBiorthogonal hχ hspec.2.1 VF WF
    hFblock hspec.2.2.choose hspec.2.2.choose_spec
  intro a b c e f μ ν xa xb xc z
  have hS :
      Fus.leftTripleSynthesis a b c e *
          (Fus.inversePrintedFMatrix a b c e ⊗ₖ
            (1 : Matrix (Fin (Fus.bondDim e)) (Fin (Fus.bondDim e)) ℂ)) =
        Fus.rightTripleSynthesis a b c e := by
    rw [← Fus.rightTripleSynthesis_mul_printedFMatrix a b c e,
      Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
      Fus.printedFMatrix_mul_inversePrintedFMatrix, Matrix.one_mul,
      Matrix.one_kronecker_one, Matrix.mul_one]
  have hentry := congrArg (fun M ↦ M ((xa, xb), xc) (⟨f, μ, ν⟩, z)) hS
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at hentry
  have hFval : ∀ q : FusionLeftMultiplicity Nf a b c e,
      Fus.inversePrintedFMatrix a b c e q ⟨f, μ, ν⟩ =
        fusionFMatrix VF WF a b c e q ⟨f, μ, ν⟩ := fun q ↦
    ofBiorthogonal_inversePrintedFMatrix_eq_fusionFMatrix VF WF hχ hspec.2.1
      hFblock hspec.2.2.choose hspec.2.2.choose_spec
      a b c e q ⟨f, μ, ν⟩
  have hL :
      (∑ q : Fus.LeftTripleMultiplicity a b c e, ∑ z' : Fin (Fus.bondDim e),
        Fus.leftTripleSynthesis a b c e ((xa, xb), xc) (q, z') *
          (Fus.inversePrintedFMatrix a b c e ⊗ₖ
            (1 : Matrix (Fin (Fus.bondDim e)) (Fin (Fus.bondDim e)) ℂ))
            (q, z') (⟨f, μ, ν⟩, z)) =
      ∑ v : Fin r, ∑ η : Fin (Nf a b v), ∑ χ' : Fin (Nf v c e),
        (∑ y : Fin (χ v),
          WF a b v η (finProdFinEquiv (xa, xb)) y *
            WF v c e χ' (finProdFinEquiv (y, xc)) z) *
          fusionFMatrix VF WF a b c e ⟨v, η, χ'⟩ ⟨f, μ, ν⟩ := by
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fintype.sum_sigma, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun η _ ↦
      Finset.sum_congr rfl fun χ' _ ↦ ?_
    rw [hFval ⟨v, η, χ'⟩]; rfl
  exact hL.symm.trans hentry

private theorem seqAnalysis_mul_kronId_WF {r d D : ℕ} {χ : Fin r → ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    {O : ∀ a : Fin r, MPOTensor d (χ a)}
    (VF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (hF : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2))
    {A : MPSTensor d D} (hA : Kraus.IsNormal A) (hD : 0 < D)
    {VA : ∀ a, Fin (m a) → Matrix (Fin D) (Fin (χ a * D)) ℂ}
    {WA : ∀ a, Fin (m a) → Matrix (Fin (χ a * D)) (Fin D) ℂ}
    (hAct : ∀ a, IsBiorthogonalDecomposition (actTensor (O a) A) (fun _ : Fin (m a) ↦ A)
      (VA a) (WA a))
    (a b v : Fin r) (i : Fin (m a)) (j : Fin (m b)) (η : Fin (Nf a b v))
    (u : Fin D) (y : Fin (χ v)) (w : Fin D) :
    (∑ xa : Fin (χ a), ∑ xb : Fin (χ b),
      (∑ t : Fin D, VA a i u (finProdFinEquiv (xa, t)) * VA b j t (finProdFinEquiv (xb, w))) *
        WF a b v η (finProdFinEquiv (xa, xb)) y) =
    ∑ n : Fin (m v),
      singleBlockActionLMatrix WF VA WA a b ⟨0, i, j⟩ ⟨v, n, η⟩ *
        VA v n u (finProdFinEquiv (y, w)) := by
  classical
  obtain ⟨Llen, hLpos, hLinj⟩ := hA
  have hSpan := wordTupleSpanTop_singleBlock_of_isNBlkInjective hLinj
  have hAn := actionLMatrix_analysis (D := fun _ : Fin 1 ↦ D) (M := fun c _ _ ↦ m c) VF WF
    (fun c _ _ ↦ VA c) (fun c _ _ ↦ WA c) hF (fun c _ ↦ singleBlockBiorthogonal (hAct c))
    (fun _ ↦ ⟨Llen, hLpos, hLinj⟩) (fun _ ↦ hD) a b 0 hLpos hSpan
  have hMat :
      sequentialActionAnalysis (D := fun _ : Fin 1 ↦ D) (M := fun c _ _ ↦ m c)
          (fun c _ _ ↦ VA c) a b 0 ⟨⟨0, j⟩, ⟨0, i⟩⟩ =
        ∑ q : FusionActionMultiplicity Nf (fun c (_ _ : Fin 1) ↦ m c) a b 0 0,
          singleBlockActionLMatrix WF VA WA a b ⟨0, i, j⟩ q •
            fusionThenActionAnalysis (D := fun _ : Fin 1 ↦ D) (M := fun c _ _ ↦ m c)
              VF (fun c _ _ ↦ VA c) a b 0 (fusionActionPathEquiv a b 0 ⟨0, q⟩) := by
    ext r₀ c₀
    have h := congrArg (fun Z ↦ Z ⟨0, ⟨0, i, j⟩, r₀⟩ c₀) hAn
    simpa [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_prod_type,
      MPSTensor.decompositionAnalysis, fusionActionCoordinateEquiv,
      sequentialActionCoordinateEquiv, sequentialActionPathEquiv, Matrix.kroneckerMap_apply,
      Matrix.one_apply, mul_ite, ite_mul, Matrix.sum_apply, Matrix.smul_apply, mul_assoc,
      singleBlockActionLMatrix] using h.symm
  have hProd := congrArg (fun Z ↦ (Z * kronId (WF a b v η) D) u (finProdFinEquiv (y, w))) hMat
  have hLHS :
      (sequentialActionAnalysis (D := fun _ : Fin 1 ↦ D) (M := fun c _ _ ↦ m c)
          (fun c _ _ ↦ VA c) a b 0 ⟨⟨0, j⟩, ⟨0, i⟩⟩ * kronId (WF a b v η) D)
          u (finProdFinEquiv (y, w)) =
      ∑ xa : Fin (χ a), ∑ xb : Fin (χ b),
        (∑ t : Fin D, VA a i u (finProdFinEquiv (xa, t)) * VA b j t (finProdFinEquiv (xb, w))) *
          WF a b v η (finProdFinEquiv (xa, xb)) y := by
    rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun xa _ ↦ Finset.sum_congr rfl fun xb _ ↦ ?_
    simp only [kronId, Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    rw [sequentialActionAnalysis_apply (D := fun _ : Fin 1 ↦ D) (M := fun c _ _ ↦ m c)
      (fun c _ _ ↦ VA c) a b 0 0 0 i j xa xb w u]
  have hkron0 : ∀ {p q : ℕ}, kronId (0 : Matrix (Fin p) (Fin q) ℂ) D = 0 := by
    intro p q; ext r₀ c₀; simp [kronId]
  have hRHS :
      ((∑ q : FusionActionMultiplicity Nf (fun c (_ _ : Fin 1) ↦ m c) a b 0 0,
          singleBlockActionLMatrix WF VA WA a b ⟨0, i, j⟩ q •
            fusionThenActionAnalysis (D := fun _ : Fin 1 ↦ D) (M := fun c _ _ ↦ m c)
              VF (fun c _ _ ↦ VA c) a b 0 (fusionActionPathEquiv a b 0 ⟨0, q⟩)) *
          kronId (WF a b v η) D) u (finProdFinEquiv (y, w)) =
      ∑ n : Fin (m v),
        singleBlockActionLMatrix WF VA WA a b ⟨0, i, j⟩ ⟨v, n, η⟩ *
          VA v n u (finProdFinEquiv (y, w)) := by
    have hmul : ∀ (c : Fin r) (n : Fin (m c)) (μ : Fin (Nf a b c)),
        fusionThenActionAnalysis (D := fun _ : Fin 1 ↦ D) (M := fun x _ _ ↦ m x) VF
          (fun x _ _ ↦ VA x) a b 0 (fusionActionPathEquiv a b 0 ⟨0, ⟨c, n, μ⟩⟩) *
          kronId (WF a b v η) D =
        VA c n * kronId (VF a b c μ * WF a b v η) D := fun c n μ ↦ by
      change VA c n * kronId (VF a b c μ) D * kronId (WF a b v η) D = _
      rw [Matrix.mul_assoc, kronId_mul]
    rw [Matrix.sum_mul]
    simp only [Matrix.smul_mul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Fintype.sum_sigma, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single v]
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.sum_eq_single η]
      · rw [hmul v n η, (hF a b).retract ⟨v, η⟩, kronId_one, Matrix.mul_one]
      · intro η' _ hη'
        have horth : VF a b v η' * WF a b v η = 0 :=
          (hF a b).orthogonal ⟨v, η'⟩ ⟨v, η⟩ (fun h ↦ hη' (by simpa using h))
        rw [hmul v n η', horth, hkron0, Matrix.mul_zero, Matrix.zero_apply, mul_zero]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro c _ hc
      refine Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun μ _ ↦ ?_
      have horth : VF a b c μ * WF a b v η = 0 :=
        (hF a b).orthogonal ⟨c, μ⟩ ⟨v, η⟩ (fun h ↦ hc (congrArg Sigma.fst h))
      rw [hmul c n μ, horth, hkron0, Matrix.mul_zero, Matrix.zero_apply, mul_zero]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  exact hLHS.symm.trans (hProd.trans hRHS)

private theorem actionLMatrix_entry_eq_sum {r d D : ℕ} {χ : Fin r → ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    {O : ∀ a : Fin r, MPOTensor d (χ a)}
    (VF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (hF : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2))
    {A : MPSTensor d D} (hA : Kraus.IsNormal A) (hD : 0 < D)
    {VA : ∀ a, Fin (m a) → Matrix (Fin D) (Fin (χ a * D)) ℂ}
    {WA : ∀ a, Fin (m a) → Matrix (Fin (χ a * D)) (Fin D) ℂ}
    (hAct : ∀ a, IsBiorthogonalDecomposition (actTensor (O a) A) (fun _ : Fin (m a) ↦ A)
      (VA a) (WA a))
    (a b c : Fin r) (i : Fin (m a)) (j : Fin (m b)) (k : Fin (m c)) (μ : Fin (Nf a b c))
    (u₀ : Fin D) :
    (∑ xa : Fin (χ a), ∑ xb : Fin (χ b), ∑ w : Fin D,
      (∑ t : Fin D, VA a i u₀ (finProdFinEquiv (xa, t)) * VA b j t (finProdFinEquiv (xb, w))) *
      (∑ z : Fin (χ c), WF a b c μ (finProdFinEquiv (xa, xb)) z *
        WA c k (finProdFinEquiv (z, w)) u₀)) =
      singleBlockActionLMatrix WF VA WA a b ⟨0, i, j⟩ ⟨c, k, μ⟩ := by
  have hcr := congrArg (fun M : Matrix (Fin D) (Fin D) ℂ ↦ M u₀ u₀)
    (actionLMatrix_cross (D := fun _ : Fin 1 ↦ D) (M := fun x _ _ ↦ m x) VF WF
      (fun x _ _ ↦ VA x) (fun x _ _ ↦ WA x) hF (fun x _ ↦ singleBlockBiorthogonal (hAct x))
      (fun _ ↦ hA) (fun _ ↦ hD) a b 0 0 ⟨0, i, j⟩ ⟨c, k, μ⟩)
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hcr
  rw [singleBlockActionLMatrix, ← hcr, Matrix.mul_apply, ← finProdFinEquiv.sum_comp,
    Fintype.sum_prod_type, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun xa _ ↦ Finset.sum_congr rfl fun xb _ ↦
    Finset.sum_congr rfl fun w _ ↦ ?_
  rw [sequentialActionPathEquiv, fusionActionPathEquiv]
  dsimp only [Equiv.coe_fn_mk]
  rw [sequentialActionAnalysis_apply (D := fun _ : Fin 1 ↦ D) (M := fun x _ _ ↦ m x)
      (fun x _ _ ↦ VA x) a b 0 0 0 i j xa xb w u₀,
    fusionThenActionSynthesis_apply (D := fun _ : Fin 1 ↦ D) (M := fun x _ _ ↦ m x)
      WF (fun x _ _ ↦ WA x) a b c 0 0 μ k xa xb w u₀]

/-- **Single-block coupled pentagon for exact actions on normal MPS tensors:** if `(O, VF, WF)`
satisfies `SatisfiesFusionSynthesisFMove WF F`, then any exact biorthogonal single-block action
on a positive-bond normal MPS tensor `A` obeys `SingleBlockCoupledPentagon F`.
Source: GLM23, `arXiv:2203.12563v3`, `coupledpent` (lines 554–562). -/
theorem singleBlockCoupledPentagon_of_exact_action {r d D : ℕ} {χ : Fin r → ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    {O : ∀ a : Fin r, MPOTensor d (χ a)}
    (VF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (hF : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2))
    {F : FusionFSymbols Nf} (hFmove : SatisfiesFusionSynthesisFMove WF F)
    {A : MPSTensor d D} (hA : Kraus.IsNormal A) (hD : 0 < D)
    {VA : ∀ a, Fin (m a) → Matrix (Fin D) (Fin (χ a * D)) ℂ}
    {WA : ∀ a, Fin (m a) → Matrix (Fin (χ a * D)) (Fin D) ℂ}
    (hAct : ∀ a, IsBiorthogonalDecomposition (actTensor (O a) A) (fun _ : Fin (m a) ↦ A)
      (VA a) (WA a)) :
    SingleBlockCoupledPentagon F (singleBlockActionLMatrix WF VA WA) := by
  intro a b c e f i j k l' μ ν
  let u₀ : Fin D := ⟨0, hD⟩
  let Pab : Fin (χ a) → Fin (χ b) → Fin D → ℂ := fun xa xb t₂ ↦
    ∑ t₁ : Fin D,
      VA a i u₀ (finProdFinEquiv (xa, t₁)) * VA b j t₁ (finProdFinEquiv (xb, t₂))
  let Pbc : Fin D → Fin (χ b) → Fin (χ c) → Fin D → ℂ := fun t₁ xb xc w ↦
    ∑ t₂ : Fin D,
      VA b j t₁ (finProdFinEquiv (xb, t₂)) * VA c k t₂ (finProdFinEquiv (xc, w))
  let Qe : Fin (χ e) → Fin D → ℂ := fun z w ↦ WA e l' (finProdFinEquiv (z, w)) u₀
  let T3 : Fin (χ a) → Fin (χ b) → Fin (χ c) → Fin D → ℂ := fun xa xb xc w ↦
    ∑ t₂ : Fin D, Pab xa xb t₂ * VA c k t₂ (finProdFinEquiv (xc, w))
  have hT3_eq : ∀ xa xb xc w, T3 xa xb xc w =
      ∑ t₁ : Fin D, VA a i u₀ (finProdFinEquiv (xa, t₁)) * Pbc t₁ xb xc w := fun xa xb xc w ↦ by
    simp only [T3, Pab, Pbc, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t₁ _ ↦ Finset.sum_congr rfl fun t₂ _ ↦ mul_assoc _ _ _
  let S : ℂ :=
    ∑ xa : Fin (χ a), ∑ xb : Fin (χ b), ∑ xc : Fin (χ c), ∑ w : Fin D,
      T3 xa xb xc w * ∑ z : Fin (χ e),
        (∑ y : Fin (χ f),
          WF b c f μ (finProdFinEquiv (xb, xc)) y * WF a f e ν (finProdFinEquiv (xa, y)) z) *
        Qe z w
  have hWay1 :
      S = ∑ v : Fin r, ∑ n : Fin (m v), ∑ η : Fin (Nf a b v), ∑ χ' : Fin (Nf v c e),
        singleBlockActionLMatrix WF VA WA a b ⟨0, i, j⟩ ⟨v, n, η⟩ *
          singleBlockActionLMatrix WF VA WA v c ⟨0, n, k⟩ ⟨e, l', χ'⟩ *
          F a b c e ⟨v, η, χ'⟩ ⟨f, μ, ν⟩ := by
    have hterm : ∀ xa xb xc w,
        T3 xa xb xc w * ∑ z : Fin (χ e),
          (∑ y : Fin (χ f),
            WF b c f μ (finProdFinEquiv (xb, xc)) y * WF a f e ν (finProdFinEquiv (xa, y)) z) *
          Qe z w =
        ∑ v : Fin r, ∑ η : Fin (Nf a b v), ∑ χ' : Fin (Nf v c e),
          (∑ y : Fin (χ v),
            (T3 xa xb xc w * WF a b v η (finProdFinEquiv (xa, xb)) y) *
              (∑ z : Fin (χ e), WF v c e χ' (finProdFinEquiv (y, xc)) z * Qe z w)) *
          F a b c e ⟨v, η, χ'⟩ ⟨f, μ, ν⟩ := by
      intro xa xb xc w
      simp_rw [← hFmove a b c e f μ ν xa xb xc, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun η _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun χ' _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp_rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun z _ ↦ by ring
    have hS1 :
        S = ∑ v : Fin r, ∑ η : Fin (Nf a b v), ∑ χ' : Fin (Nf v c e),
          (∑ y : Fin (χ v), ∑ xc : Fin (χ c), ∑ w : Fin D,
            (∑ t₂ : Fin D,
              (∑ xa : Fin (χ a), ∑ xb : Fin (χ b),
                Pab xa xb t₂ * WF a b v η (finProdFinEquiv (xa, xb)) y) *
              VA c k t₂ (finProdFinEquiv (xc, w))) *
            (∑ z : Fin (χ e), WF v c e χ' (finProdFinEquiv (y, xc)) z * Qe z w)) *
          F a b c e ⟨v, η, χ'⟩ ⟨f, μ, ν⟩ := by
      dsimp only [S]
      simp_rw [hterm]
      rw [sum4_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [sum4_comm]; refine Finset.sum_congr rfl fun η _ ↦ ?_
      rw [sum4_comm]; refine Finset.sum_congr rfl fun χ' _ ↦ ?_
      simp_rw [← Finset.sum_mul]; congr 1
      rw [sum4_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      calc ∑ xa : Fin (χ a), ∑ xb : Fin (χ b), ∑ xc : Fin (χ c), ∑ w : Fin D,
              (T3 xa xb xc w * WF a b v η (finProdFinEquiv (xa, xb)) y) *
                (∑ z : Fin (χ e), WF v c e χ' (finProdFinEquiv (y, xc)) z * Qe z w)
          = ∑ xc : Fin (χ c), ∑ w : Fin D,
              (∑ xa : Fin (χ a), ∑ xb : Fin (χ b),
                T3 xa xb xc w * WF a b v η (finProdFinEquiv (xa, xb)) y) *
                (∑ z : Fin (χ e), WF v c e χ' (finProdFinEquiv (y, xc)) z * Qe z w) := by
            rw [sum2_comm]; refine Finset.sum_congr rfl fun xc _ ↦ ?_
            rw [sum2_comm]; refine Finset.sum_congr rfl fun w _ ↦ ?_
            simp_rw [← Finset.sum_mul]
        _ = _ := by
            refine Finset.sum_congr rfl fun xc _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
            congr 1
            simp only [T3, Finset.sum_mul]
            rw [sum2_comm]
            exact Finset.sum_congr rfl fun t₂ _ ↦ Finset.sum_congr rfl fun xa _ ↦
              Finset.sum_congr rfl fun xb _ ↦ by ring
    rw [hS1]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hstep : ∀ (η : Fin (Nf a b v)) (χ' : Fin (Nf v c e)),
        (∑ y : Fin (χ v), ∑ xc : Fin (χ c), ∑ w : Fin D,
          (∑ t₂ : Fin D,
            (∑ xa : Fin (χ a), ∑ xb : Fin (χ b),
              Pab xa xb t₂ * WF a b v η (finProdFinEquiv (xa, xb)) y) *
            VA c k t₂ (finProdFinEquiv (xc, w))) *
          (∑ z : Fin (χ e), WF v c e χ' (finProdFinEquiv (y, xc)) z * Qe z w)) =
        ∑ n : Fin (m v),
          singleBlockActionLMatrix WF VA WA a b ⟨0, i, j⟩ ⟨v, n, η⟩ *
            singleBlockActionLMatrix WF VA WA v c ⟨0, n, k⟩ ⟨e, l', χ'⟩ :=
      fun η χ' ↦ by
        simp_rw [Pab, seqAnalysis_mul_kronId_WF VF WF hF hA hD hAct a b v i j η u₀]
        have h1 : ∀ y xc w,
            (∑ t₂ : Fin D,
              (∑ n : Fin (m v),
                singleBlockActionLMatrix WF VA WA a b ⟨0, i, j⟩ ⟨v, n, η⟩ *
                  VA v n u₀ (finProdFinEquiv (y, t₂))) *
              VA c k t₂ (finProdFinEquiv (xc, w))) *
            (∑ z : Fin (χ e), WF v c e χ' (finProdFinEquiv (y, xc)) z * Qe z w) =
            ∑ n : Fin (m v), singleBlockActionLMatrix WF VA WA a b ⟨0, i, j⟩ ⟨v, n, η⟩ *
              ((∑ t₂ : Fin D, VA v n u₀ (finProdFinEquiv (y, t₂)) *
                VA c k t₂ (finProdFinEquiv (xc, w))) *
              (∑ z : Fin (χ e), WF v c e χ' (finProdFinEquiv (y, xc)) z * Qe z w)) :=
          fun y xc w ↦ by
            have hfac :
                (∑ t₂ : Fin D,
                  (∑ n : Fin (m v),
                    singleBlockActionLMatrix WF VA WA a b ⟨0, i, j⟩ ⟨v, n, η⟩ *
                      VA v n u₀ (finProdFinEquiv (y, t₂))) *
                  VA c k t₂ (finProdFinEquiv (xc, w))) =
                ∑ n : Fin (m v),
                  singleBlockActionLMatrix WF VA WA a b ⟨0, i, j⟩ ⟨v, n, η⟩ *
                  (∑ t₂ : Fin D, VA v n u₀ (finProdFinEquiv (y, t₂)) *
                    VA c k t₂ (finProdFinEquiv (xc, w))) := by
              simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun n _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun t₂ _ ↦ mul_assoc _ _ _
            rw [hfac, Finset.sum_mul]
            exact Finset.sum_congr rfl fun n _ ↦ mul_assoc _ _ _
        simp_rw [h1]
        rw [sum3_comm]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        simp_rw [← Finset.mul_sum]
        rw [actionLMatrix_entry_eq_sum VF WF hF hA hD hAct v c e n k l' χ' u₀]
    simp_rw [hstep, Finset.sum_mul]
    exact (sum2_comm _).trans (Finset.sum_congr rfl fun _ _ ↦ rfl)
  have hWay2 :
      S = ∑ l : Fin (m f),
        singleBlockActionLMatrix WF VA WA b c ⟨0, j, k⟩ ⟨f, l, μ⟩ *
          singleBlockActionLMatrix WF VA WA a f ⟨0, i, l⟩ ⟨e, l', ν⟩ := by
    have hS2 :
        S = ∑ xa : Fin (χ a), ∑ y : Fin (χ f), ∑ w : Fin D,
          (∑ t₁ : Fin D,
            VA a i u₀ (finProdFinEquiv (xa, t₁)) *
              (∑ xb : Fin (χ b), ∑ xc : Fin (χ c),
                Pbc t₁ xb xc w * WF b c f μ (finProdFinEquiv (xb, xc)) y)) *
          (∑ z : Fin (χ e), WF a f e ν (finProdFinEquiv (xa, y)) z * Qe z w) := by
      have hterm2 : ∀ xa xb xc w,
          T3 xa xb xc w * ∑ z : Fin (χ e),
            (∑ y : Fin (χ f),
              WF b c f μ (finProdFinEquiv (xb, xc)) y * WF a f e ν (finProdFinEquiv (xa, y)) z) *
            Qe z w =
          ∑ y : Fin (χ f),
            (T3 xa xb xc w * WF b c f μ (finProdFinEquiv (xb, xc)) y) *
              (∑ z : Fin (χ e), WF a f e ν (finProdFinEquiv (xa, y)) z * Qe z w) := by
        intro xa xb xc w
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
        exact Finset.sum_congr rfl fun z _ ↦ by ring
      dsimp only [S]
      simp_rw [hterm2]
      refine Finset.sum_congr rfl fun xa _ ↦ ?_
      rw [sum3_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [sum2_comm]; refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp_rw [← Finset.sum_mul]; congr 1
      simp_rw [hT3_eq, Finset.sum_mul]
      rw [sum2_comm]; refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
      simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [hS2]
    simp_rw [Pbc, seqAnalysis_mul_kronId_WF VF WF hF hA hD hAct b c f j k μ]
    have h1 : ∀ xa y w,
        (∑ t₁ : Fin D, VA a i u₀ (finProdFinEquiv (xa, t₁)) *
          (∑ l : Fin (m f), singleBlockActionLMatrix WF VA WA b c ⟨0, j, k⟩ ⟨f, l, μ⟩ *
            VA f l t₁ (finProdFinEquiv (y, w)))) *
          (∑ z : Fin (χ e), WF a f e ν (finProdFinEquiv (xa, y)) z * Qe z w) =
        ∑ l : Fin (m f), singleBlockActionLMatrix WF VA WA b c ⟨0, j, k⟩ ⟨f, l, μ⟩ *
          ((∑ t₁ : Fin D, VA a i u₀ (finProdFinEquiv (xa, t₁)) *
            VA f l t₁ (finProdFinEquiv (y, w))) *
          (∑ z : Fin (χ e), WF a f e ν (finProdFinEquiv (xa, y)) z * Qe z w)) := fun xa y w ↦ by
      have hfac : (∑ t₁ : Fin D, VA a i u₀ (finProdFinEquiv (xa, t₁)) *
          ∑ l : Fin (m f), singleBlockActionLMatrix WF VA WA b c ⟨0, j, k⟩ ⟨f, l, μ⟩ *
            VA f l t₁ (finProdFinEquiv (y, w))) =
          ∑ l : Fin (m f), singleBlockActionLMatrix WF VA WA b c ⟨0, j, k⟩ ⟨f, l, μ⟩ *
            ∑ t₁ : Fin D, VA a i u₀ (finProdFinEquiv (xa, t₁)) *
              VA f l t₁ (finProdFinEquiv (y, w)) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun t₁ _ ↦ by ring
      rw [hfac, Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ ↦ mul_assoc _ _ _
    simp_rw [h1]
    rw [sum3_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp_rw [← Finset.mul_sum]
    rw [actionLMatrix_entry_eq_sum VF WF hF hA hD hAct a f e i l l' ν u₀]
  exact hWay1.symm.trans hWay2

/-- Every single-block `L`-symbol realized by an exact biorthogonal action on a positive-bond
normal MPS tensor belongs to `SingleBlockCoupledPentagonLocus F` whenever `(O, VF, WF)` satisfies
`SatisfiesFusionSynthesisFMove WF F`.
Source: GLM23, `arXiv:2203.12563v3`, §3 (lines 517–562). -/
theorem realizedSingleBlockLSymbols_subset_coupledPentagon {r d : ℕ} {χ : Fin r → ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    {O : ∀ a : Fin r, MPOTensor d (χ a)}
    (VF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (hF : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2))
    {F : FusionFSymbols Nf} (hFmove : SatisfiesFusionSynthesisFMove WF F) :
    RealizedSingleBlockLSymbols O WF m ⊆ SingleBlockCoupledPentagonLocus F := by
  rintro _ ⟨D, hD, A, VA, WA, hA, hAct, rfl⟩
  exact ⟨isInvertibleSingleBlockLSymbol_of_exact_action VF WF hF hA hD hAct,
    singleBlockCoupledPentagon_of_exact_action VF WF hF hFmove hA hD hAct⟩

/-- Specialization of `realizedSingleBlockLSymbols_subset_coupledPentagon` to normal, positive-bond,
pairwise gauge-phase-inequivalent MPO blocks, using `fusionFMatrix VF WF` automatically. -/
theorem realizedSingleBlockLSymbols_subset_coupledPentagon_of_isNormal {r d : ℕ}
    {χ : Fin r → ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    {O : ∀ a : Fin r, MPOTensor d (χ a)}
    (hO : ∀ a, Kraus.IsNormal (O a)) (hχ : ∀ a, 0 < χ a)
    (hneO : MPSTensor.BlocksNotGaugePhaseEquiv O)
    (VF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (hF : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2)) :
    RealizedSingleBlockLSymbols O WF m ⊆
      SingleBlockCoupledPentagonLocus (fusionFMatrix VF WF) :=
  realizedSingleBlockLSymbols_subset_coupledPentagon VF WF hF
    (satisfiesFusionSynthesisFMove_of_isNormal_separated hO hχ hneO VF WF hF)

end RealizedCoupledPentagon

end MPSTensor.MPOSymmetry
