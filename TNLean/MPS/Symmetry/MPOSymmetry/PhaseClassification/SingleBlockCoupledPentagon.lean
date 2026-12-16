/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionPointwiseSpectralBasis
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.GroupMPOEndpointEmbedding
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.MultiBlockCoupledPentagon

/-!
# Single-block coupled pentagon locus and gauge invariance

Specializes the multi-block coupled-pentagon development (`MultiBlockCoupledPentagon`) to a single
MPS block (`s = 1`, `M c _ _ = m c`) via the cast-free homeomorphism
`singleBlockToMultiBlockHomeomorph` (`toMultiBlockLSymbols` / `ofMultiBlockLSymbols`):

1. `IsInvertibleSingleBlockLSymbol`, `SingleBlockCoupledPentagon`, and
   `SingleBlockCoupledPentagonLocus`, together with their exact equivalences against the `s = 1`
   multi-block predicates.
2. `isInvertibleSingleBlockLSymbol_regauge`, `singleBlockCoupledPentagon_regauge`, and
   `coupledPentagon_regauge_invariant`, delegated directly to `MultiBlockCoupledPentagon`.
3. `isInvertibleSingleBlockLSymbol_of_exact_action`, `singleBlockCoupledPentagon_of_exact_action`,
   `realizedSingleBlockLSymbols_subset_coupledPentagon`, and
   `realizedSingleBlockLSymbols_subset_coupledPentagon_of_isNormal`, delegated directly to
   `MultiBlockCoupledPentagon`.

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

/-! ### Coupled pentagon locus and cast-free `s = 1` equivalence -/

section CoupledPentagonDefs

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

/-- Cast-free embedding of a single-block `L`-symbol into `s = 1` multi-block `L`-symbols. -/
def toMultiBlockLSymbols {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    (L : SingleBlockLSymbols Nf m) :
    MultiBlockLSymbols Nf (fun c (_ _ : Fin 1) ↦ m c) :=
  fun a b _ _ ↦ L a b

/-- Cast-free restriction of an `s = 1` multi-block `L`-symbol to `SingleBlockLSymbols Nf m`. -/
def ofMultiBlockLSymbols {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    (L : MultiBlockLSymbols Nf (fun c (_ _ : Fin 1) ↦ m c)) :
    SingleBlockLSymbols Nf m :=
  fun a b ↦ L a b 0 0

/-- Cast-free homeomorphism between `SingleBlockLSymbols Nf m` and
`MultiBlockLSymbols Nf (fun c (_ _ : Fin 1) ↦ m c)`. -/
def singleBlockToMultiBlockHomeomorph {r : ℕ} (Nf : Fin r → Fin r → Fin r → ℕ) (m : Fin r → ℕ) :
    SingleBlockLSymbols Nf m ≃ₜ MultiBlockLSymbols Nf (fun c (_ _ : Fin 1) ↦ m c) where
  toFun := toMultiBlockLSymbols
  invFun := ofMultiBlockLSymbols
  left_inv _ := rfl
  right_inv L := funext fun a ↦ funext fun b ↦ funext fun x ↦ funext fun y ↦ by
    rw [Fin.eq_zero x, Fin.eq_zero y]; rfl
  continuous_toFun := continuous_pi fun a ↦ continuous_pi fun b ↦
    continuous_pi fun _ ↦ continuous_pi fun _ ↦ (continuous_apply b).comp (continuous_apply a)
  continuous_invFun := continuous_pi fun a ↦ continuous_pi fun b ↦
    (continuous_apply (0 : Fin 1)).comp
      ((continuous_apply (0 : Fin 1)).comp ((continuous_apply b).comp (continuous_apply a)))

theorem toMultiBlockLSymbols_regauge {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    (G : ∀ a : Fin r, GL (Fin (m a)) ℂ) (L : SingleBlockLSymbols Nf m) :
    toMultiBlockLSymbols (regaugeSingleBlockLSymbols G L) =
      regaugeMultiBlockLSymbols (fun a _ _ ↦ G a) (toMultiBlockLSymbols L) := by
  funext a b x y; ext ⟨z, i, j⟩ ⟨c, k, μ⟩
  obtain rfl := Fin.eq_zero z; rfl

theorem isInvertibleSingleBlockLSymbol_iff_multiBlock {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    {m : Fin r → ℕ} (L : SingleBlockLSymbols Nf m) :
    IsInvertibleSingleBlockLSymbol L ↔ IsInvertibleMultiBlockLSymbol (toMultiBlockLSymbols L) :=
  ⟨fun h a b x y ↦ by obtain rfl := Fin.eq_zero x; obtain rfl := Fin.eq_zero y; exact h a b,
   fun h a b ↦ h a b 0 0⟩

theorem singleBlockCoupledPentagon_iff_multiBlock {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    {m : Fin r → ℕ} (F : FusionFSymbols Nf) (L : SingleBlockLSymbols Nf m) :
    SingleBlockCoupledPentagon F L ↔ MultiBlockCoupledPentagon F (toMultiBlockLSymbols L) :=
  ⟨fun h a b c e f x y z w i j k l' μ ν ↦ by
     obtain rfl := Fin.eq_zero x; obtain rfl := Fin.eq_zero y
     obtain rfl := Fin.eq_zero z; obtain rfl := Fin.eq_zero w
     exact h a b c e f i j k l' μ ν,
   fun h a b c e f i j k l' μ ν ↦ h a b c e f 0 0 0 0 i j k l' μ ν⟩

theorem mem_singleBlockCoupledPentagonLocus_iff_multiBlock {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    {m : Fin r → ℕ} (F : FusionFSymbols Nf) (L : SingleBlockLSymbols Nf m) :
    L ∈ SingleBlockCoupledPentagonLocus F ↔
      toMultiBlockLSymbols L ∈ MultiBlockCoupledPentagonLocus F :=
  and_congr (isInvertibleSingleBlockLSymbol_iff_multiBlock L)
    (singleBlockCoupledPentagon_iff_multiBlock F L)

theorem singleBlockLSymbolGaugeEquiv_iff_multiBlock {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    {m : Fin r → ℕ} (L₀ L₁ : SingleBlockLSymbols Nf m) :
    SingleBlockLSymbolGaugeEquiv L₀ L₁ ↔
      MultiBlockLSymbolGaugeEquiv (toMultiBlockLSymbols L₀) (toMultiBlockLSymbols L₁) := by
  constructor
  · rintro ⟨G, rfl⟩
    exact ⟨fun a _ _ ↦ G a, toMultiBlockLSymbols_regauge G L₁⟩
  · rintro ⟨G, hG⟩
    refine ⟨fun a ↦ G a 0 0, ?_⟩
    have hGe : G = fun a _ _ ↦ G a 0 0 := funext fun a ↦ funext fun x ↦ funext fun y ↦ by
      rw [Fin.eq_zero x, Fin.eq_zero y]
    rw [hGe, ← toMultiBlockLSymbols_regauge] at hG
    exact congrArg ofMultiBlockLSymbols hG

end CoupledPentagonDefs

/-! ### Gauge invariance and exact-action realization via `MultiBlockCoupledPentagon` -/

section DelegatedResults

/-- Action-multiplicity regauging preserves `IsInvertibleSingleBlockLSymbol`. -/
theorem isInvertibleSingleBlockLSymbol_regauge {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    {m : Fin r → ℕ} (G : ∀ a : Fin r, GL (Fin (m a)) ℂ) {L : SingleBlockLSymbols Nf m}
    (hInv : IsInvertibleSingleBlockLSymbol L) :
    IsInvertibleSingleBlockLSymbol (regaugeSingleBlockLSymbols G L) :=
  (isInvertibleSingleBlockLSymbol_iff_multiBlock _).mpr <|
    (toMultiBlockLSymbols_regauge G L).symm ▸
      isInvertibleMultiBlockLSymbol_regauge (fun a _ _ ↦ G a)
        ((isInvertibleSingleBlockLSymbol_iff_multiBlock L).mp hInv)

/-- Action-multiplicity regauging preserves `SingleBlockCoupledPentagon F`.
Source: GLM23, `arXiv:2203.12563v3`, lines 554–605. -/
theorem singleBlockCoupledPentagon_regauge {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    {m : Fin r → ℕ} (F : FusionFSymbols Nf) (G : ∀ a : Fin r, GL (Fin (m a)) ℂ)
    {L : SingleBlockLSymbols Nf m} (hPent : SingleBlockCoupledPentagon F L) :
    SingleBlockCoupledPentagon F (regaugeSingleBlockLSymbols G L) :=
  (singleBlockCoupledPentagon_iff_multiBlock F _).mpr <|
    (toMultiBlockLSymbols_regauge G L).symm ▸
      multiBlockCoupledPentagon_regauge F (fun a _ _ ↦ G a)
        ((singleBlockCoupledPentagon_iff_multiBlock F L).mp hPent)

/-- The coupled-pentagon locus `SingleBlockCoupledPentagonLocus F` is invariant under
`regaugeSingleBlockLSymbols G` for every `G : ∀ a, GL (Fin (m a)) ℂ`. -/
theorem coupledPentagon_regauge_invariant {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    {m : Fin r → ℕ} (F : FusionFSymbols Nf) (G : ∀ a : Fin r, GL (Fin (m a)) ℂ)
    (L : SingleBlockLSymbols Nf m) (hL : L ∈ SingleBlockCoupledPentagonLocus F) :
    regaugeSingleBlockLSymbols G L ∈ SingleBlockCoupledPentagonLocus F :=
  ⟨isInvertibleSingleBlockLSymbol_regauge G hL.1, singleBlockCoupledPentagon_regauge F G hL.2⟩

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

private theorem toMultiBlockLSymbols_singleBlockActionLMatrix {r D : ℕ} {χ : Fin r → ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (VA : ∀ a, Fin (m a) → Matrix (Fin D) (Fin (χ a * D)) ℂ)
    (WA : ∀ a, Fin (m a) → Matrix (Fin (χ a * D)) (Fin D) ℂ) :
    toMultiBlockLSymbols (singleBlockActionLMatrix WF VA WA) =
      actionLMatrix (D := fun _ : Fin 1 ↦ D) (M := fun c _ _ ↦ m c)
        WF (fun c _ _ ↦ VA c) (fun c _ _ ↦ WA c) :=
  funext fun _ ↦ funext fun _ ↦ funext fun x ↦ funext fun y ↦ by
    obtain rfl := Fin.eq_zero x; obtain rfl := Fin.eq_zero y; rfl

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
  rw [isInvertibleSingleBlockLSymbol_iff_multiBlock, toMultiBlockLSymbols_singleBlockActionLMatrix]
  exact isInvertibleMultiBlockLSymbol_of_exact_action VF WF hF
    (fun c _ ↦ singleBlockBiorthogonal (hAct c)) (fun _ ↦ ⟨Llen, hLpos, hLinj⟩) (fun _ ↦ hD)
    hLpos (wordTupleSpanTop_singleBlock_of_isNBlkInjective hLinj)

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
  obtain ⟨Llen, hLpos, hLinj⟩ := hA
  rw [singleBlockCoupledPentagon_iff_multiBlock, toMultiBlockLSymbols_singleBlockActionLMatrix]
  exact multiBlockCoupledPentagon_of_exact_action VF WF hF
    (fun c _ ↦ singleBlockBiorthogonal (hAct c)) (fun _ ↦ ⟨Llen, hLpos, hLinj⟩) (fun _ ↦ hD)
    hFmove hLpos (wordTupleSpanTop_singleBlock_of_isNBlkInjective hLinj)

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

end DelegatedResults

end MPSTensor.MPOSymmetry
