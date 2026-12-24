/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.MultiBlockBlockPermutation
public import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.MultiBlockDegenerateTransferBound
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.MultiBlockActionBasisConvergence
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.MultiBlockDomainWallMatching
import QICLean.ManyBody.Hamiltonian.LocalTermTranslates
import TNLean.MPS.CanonicalForm.BlockSeparation.DirectSum
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorGauge
import TNLean.MPS.FundamentalTheorem.Zipper.BoundaryZipperUniqueness
import TNLean.MPS.Operator.ActionTensorReduction
import TNLean.MPS.Operator.Boundary.BoundaryDecompositionIntertwining
import TNLean.MPS.Symmetry.ContinuousFamily.SupportPeriodicDecomposition
import TNLean.MPS.Symmetry.GroundPath.HermitianGroundLineLimit
import TNLean.MPS.Symmetry.MPOSymmetry.Anomaly.LSymbolSequenceStability
import TNLean.MPS.Symmetry.MPOSymmetry.OperatorInstances
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.MultiBlockLimitBlockMatching
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.MultiBlockMultiplicityLocking
import TNLean.MPS.Tensor.Reduction.ReductionUniqueness
import TNLean.Tactic.MatrixReciprocalSmul
import QICLean.Channel.KrausMap.KrausMap
import QICLean.Channel.Schwarz.RussoDye

/-!
# Multi-block pointwise sequence stability of regauged action `L`-matrices

Generalizes single-block varying-bond action `L`-matrix sequence stability to arbitrary multi-block
normal MPS ground spaces with arbitrary fusion multiplicities `Nf a b c` and action multiplicities
`M a x y`:

1. `actionLMatrix_blockMultGauge_eq_regauge`: `actionLMatrix` of block-regauged action maps
   `(blockMultGaugeAnalysis G VA, blockMultGaugeSynthesis G WA)` coincides with
   `regaugeMultiBlockLSymbols G (actionLMatrix WF VA WA)`.
2. `exists_regauged_tendsto_multiBlockActionLMatrix`: along a convergent sequence of unital normal
   pairwise-inequivalent multi-block tensors `B n x → b x` whose stationary support compressions
   `C x` match `A₀ (σ x)` unitarily along a phase-locked permutation `σ : Equiv.Perm (Fin s)`,
   there exist invertible multiplicity gauges `G n` such that
   `regaugeMultiBlockLSymbols (G n) (actionLMatrix WF (VA n) (WA n))` converges entrywise to
   `permuteMultiBlockLSymbols σ (actionLMatrix WF VA₀ WA₀)`.
3. `exists_perm_regauged_tendsto_multiBlockActionLMatrix_of_uniform_gap`: consequence
   combining bijective domain-wall limit matching, ground-space multiplicity/phase locking, and
   regauged `actionLMatrix` sequence stability for a uniformly gapped multi-block sequence.

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, §5 (lines 517–605, 1551–1650);
Schuch–Pérez-García–Cirac, `arXiv:1010.3732`, §II.F.2.
-/

@[expose] public section

noncomputable section

open Filter Topology ManyBody MPOTensor MPSTensor MPTensor
open TNLean.MPS.LSymbolSequenceStability (tendsto_matrix_entry)
open scoped BigOperators Matrix ComplexOrder MatrixOrder Kronecker Matrix.Norms.Operator

namespace MPSTensor.MPOSymmetry

open TNLean.MPS.LSymbolSequenceStability (tendsto_actTensor tendsto_evalWord tendsto_idKron
  tendsto_matrix_mul tendsto_matrix_trace)

/-! ### Block-multiplicity regauging identity and auxiliary lemmas -/

/-- Block-multiplicity regauging `(blockMultGaugeAnalysis G VA, blockMultGaugeSynthesis G WA)`
transforms `actionLMatrix WF VA WA` into `regaugeMultiBlockLSymbols G (actionLMatrix WF VA WA)`. -/
theorem actionLMatrix_blockMultGauge_eq_regauge {r s : ℕ} {χ : Fin r → ℕ} {D : Fin s → ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (VA : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ)
    (WA : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ)
    (G : ∀ a x y, GL (Fin (M a x y)) ℂ) :
    actionLMatrix WF (blockMultGaugeAnalysis G VA) (blockMultGaugeSynthesis G WA) =
      regaugeMultiBlockLSymbols G (actionLMatrix WF VA WA) := by
  funext a b x y ⟨z, i, j⟩ ⟨c, k, μ⟩
  exact MPOTensor.actionLMatrix_actionRegauge WF VA WA G a b c x y z i j k μ

private theorem mb_mpoEvalWord_eq_zip {α : Type*} {D : ℕ} (M : MPTensor (α × α) (Fin D)) :
    ∀ (u v : List α), u.length = v.length →
      MPOTensor.evalWord M u v = Kraus.evalWord M (List.zip u v)
  | [], [], _ => rfl
  | a :: u, b :: v, h => by
    simp only [MPOTensor.evalWord, List.zip_cons_cons, Kraus.evalWord_cons,
      mb_mpoEvalWord_eq_zip M u v (Nat.succ.inj h)]

/-- An intertwiner of two tensors intertwines the words of their images under an operator tensor. -/
private theorem idKron_mul_evalWord_actTensor {d D k E : ℕ} (T : MPOTensor d D)
    {b : MPSTensor d k} {C : MPSTensor d E} {K : Matrix (Fin E) (Fin k) ℂ}
    (hinter : ∀ i, K * b i = C i * K) (w : List (Fin d)) :
    idKron D K * Kraus.evalWord (actTensor T b) w =
      Kraus.evalWord (actTensor T C) w * idKron D K :=
  evalWord_intertwine_left _ _ _ (fun x ↦ by
    rw [actTensor_apply, actTensor_apply, idKron_mul_submatrix_sum, submatrix_sum_mul_idKron]
    simp only [hinter]) w

/-- On a nonempty word, the fusion-then-action synthesis maps expand in the sequential synthesis
maps with the entries of `actionLMatrix` as coefficients. -/
private theorem evalWord_mul_fusionThenActionSynthesis {r s d : ℕ} {χ : Fin r → ℕ} {D : Fin s → ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}
    {O : ∀ a : Fin r, MPOTensor d (χ a)}
    (VF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (hF : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2))
    {A : ∀ x : Fin s, MPSTensor d (D x)} (hA : ∀ x, IsNormalTensor (A x)) (hD : ∀ x, 0 < D x)
    (hSep : BlocksNotGaugePhaseEquiv A)
    (VA : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ)
    (WA : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ)
    (hAct : ∀ a x, IsBiorthogonalDecomposition (actTensor (O a) (A x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A q.1)
      (fun q ↦ VA a x q.1 q.2) (fun q ↦ WA a x q.1 q.2))
    (a₀ b₀ : Fin r) (x₀ y₀ : Fin s) {w : List (Fin d)} (hw : w ≠ [])
    (q : FusionActionMultiplicity Nf M a₀ b₀ x₀ y₀) :
    Kraus.evalWord (actTensor (mulTensor (O a₀) (O b₀)) (A x₀)) w *
        fusionThenActionSynthesis WF WA a₀ b₀ x₀ ⟨⟨q.1, q.2.2⟩, ⟨y₀, q.2.1⟩⟩ =
      ∑ q' : SequentialActionMultiplicity M a₀ b₀ x₀ y₀, actionLMatrix WF VA WA a₀ b₀ x₀ y₀ q' q •
        (Kraus.evalWord (actTensor (mulTensor (O a₀) (O b₀)) (A x₀)) w *
          sequentialActionSynthesis WA a₀ b₀ x₀ ⟨⟨q'.1, q'.2.2⟩, ⟨y₀, q'.2.1⟩⟩) := by
  let W := Kraus.evalWord (actTensor (mulTensor (O a₀) (O b₀)) (A x₀)) w
  let Sseq := fun q' : SequentialActionMultiplicity M a₀ b₀ x₀ y₀ ↦
    sequentialActionSynthesis WA a₀ b₀ x₀ ⟨⟨q'.1, q'.2.2⟩, ⟨y₀, q'.2.1⟩⟩
  let Sfus := fusionThenActionSynthesis WF WA a₀ b₀ x₀ ⟨⟨q.1, q.2.2⟩, ⟨y₀, q.2.1⟩⟩
  have hbi := sequentialAction_isBiorthogonal VA WA hAct a₀ b₀ x₀
  obtain ⟨_, _, hSpan⟩ :=
    MPSTensor.exists_positive_wordTupleSpanTop_of_isNormal (fun x ↦ (hA x).isNormal) hD hSep
  change W * Sfus = ∑ q', actionLMatrix WF VA WA a₀ b₀ x₀ y₀ q' q • (W * Sseq q')
  conv_lhs => rw [show W = _ from hbi.evalWord w hw]
  rw [Matrix.sum_mul, ← (sequentialActionPathEquiv a₀ b₀ x₀).sum_comp, Fintype.sum_sigma,
    Finset.sum_eq_single y₀]
  · refine Finset.sum_congr rfl fun q' _ ↦ ?_
    have hcr : sequentialActionAnalysis VA a₀ b₀ x₀ ⟨⟨q'.1, q'.2.2⟩, ⟨y₀, q'.2.1⟩⟩ *
          Sfus =
        actionLMatrix WF VA WA a₀ b₀ x₀ y₀ q' q •
          (1 : Matrix (Fin (D y₀)) (Fin (D y₀)) ℂ) :=
      actionLMatrix_cross VF WF VA WA hF hAct (fun x ↦ (hA x).isNormal) hD a₀ b₀ x₀ y₀ q' q
    have hinter_q' := evalWord_intertwine_left _ _ _
      (fun i ↦ (hbi.letter_mul_synthesis ⟨⟨q'.1, q'.2.2⟩, ⟨y₀, q'.2.1⟩⟩ i).symm) w
    change Sseq q' * Kraus.evalWord (A y₀) w *
        sequentialActionAnalysis VA a₀ b₀ x₀ ⟨⟨q'.1, q'.2.2⟩, ⟨y₀, q'.2.1⟩⟩ *
        Sfus = _
    rw [Matrix.mul_assoc (Sseq q' * _), hcr, Matrix.mul_smul, Matrix.mul_one, hinter_q']
  · intro y' _ hy'
    refine Finset.sum_eq_zero fun q' _ ↦ ?_
    have hzero : sequentialActionAnalysis VA a₀ b₀ x₀ ⟨⟨q'.1, q'.2.2⟩, ⟨y', q'.2.1⟩⟩ *
        Sfus = 0 :=
      MPSTensor.rectangularIntertwiner_eq_zero_of_wordTupleSpanTop hSpan y' y₀ hy' _
        (fun i ↦ hbi.cross_intertwines
          (fusionThenAction_isBiorthogonal VF WF VA WA hF hAct a₀ b₀ x₀)
          ⟨⟨q'.1, q'.2.2⟩, ⟨y', q'.2.1⟩⟩ ⟨⟨q.1, q.2.2⟩, ⟨y₀, q.2.1⟩⟩ i)
    change sequentialActionSynthesis WA a₀ b₀ x₀ ⟨⟨q'.1, q'.2.2⟩, ⟨y', q'.2.1⟩⟩ *
        Kraus.evalWord (A y') w *
        sequentialActionAnalysis VA a₀ b₀ x₀ ⟨⟨q'.1, q'.2.2⟩, ⟨y', q'.2.1⟩⟩ *
        Sfus = 0
    rw [Matrix.mul_assoc (_ * Kraus.evalWord (A y') w), hzero, Matrix.mul_zero]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- On a nonempty word, a sequential analysis map expands in the fusion-then-action analysis maps
with the entries of `actionLMatrix` as coefficients. -/
private theorem sequentialActionAnalysis_mul_evalWord {r s d : ℕ} {χ : Fin r → ℕ} {D : Fin s → ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}
    {O : ∀ a : Fin r, MPOTensor d (χ a)}
    (VF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (hF : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2))
    {A : ∀ x : Fin s, MPSTensor d (D x)} (hA : ∀ x, IsNormalTensor (A x)) (hD : ∀ x, 0 < D x)
    (hSep : BlocksNotGaugePhaseEquiv A)
    (VA : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ)
    (WA : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ)
    (hAct : ∀ a x, IsBiorthogonalDecomposition (actTensor (O a) (A x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A q.1)
      (fun q ↦ VA a x q.1 q.2) (fun q ↦ WA a x q.1 q.2))
    (a₀ b₀ : Fin r) (x₀ y₀ : Fin s) {w : List (Fin d)} (hw : w ≠ [])
    (p : SequentialActionMultiplicity M a₀ b₀ x₀ y₀) :
    sequentialActionAnalysis VA a₀ b₀ x₀ ⟨⟨p.1, p.2.2⟩, ⟨y₀, p.2.1⟩⟩ *
        Kraus.evalWord (actTensor (mulTensor (O a₀) (O b₀)) (A x₀)) w =
      ∑ q : FusionActionMultiplicity Nf M a₀ b₀ x₀ y₀, actionLMatrix WF VA WA a₀ b₀ x₀ y₀ p q •
        (fusionThenActionAnalysis VF VA a₀ b₀ x₀ ⟨⟨q.1, q.2.2⟩, ⟨y₀, q.2.1⟩⟩ *
          Kraus.evalWord (actTensor (mulTensor (O a₀) (O b₀)) (A x₀)) w) := by
  let W := Kraus.evalWord (actTensor (mulTensor (O a₀) (O b₀)) (A x₀)) w
  let S := sequentialActionAnalysis VA a₀ b₀ x₀ ⟨⟨p.1, p.2.2⟩, ⟨y₀, p.2.1⟩⟩
  let Fanal := fusionThenActionAnalysis VF VA a₀ b₀ x₀
  let Fsynth := fusionThenActionSynthesis WF WA a₀ b₀ x₀
  have hbi := fusionThenAction_isBiorthogonal VF WF VA WA hF hAct a₀ b₀ x₀
  obtain ⟨_, _, hSpan⟩ :=
    MPSTensor.exists_positive_wordTupleSpanTop_of_isNormal (fun x ↦ (hA x).isNormal) hD hSep
  change S * W = ∑ q : FusionActionMultiplicity Nf M a₀ b₀ x₀ y₀,
    actionLMatrix WF VA WA a₀ b₀ x₀ y₀ p q • (Fanal ⟨⟨q.1, q.2.2⟩, ⟨y₀, q.2.1⟩⟩ * W)
  conv_lhs => rw [show W = _ from hbi.evalWord w hw]
  rw [Matrix.mul_sum, ← (fusionActionPathEquiv a₀ b₀ x₀).sum_comp, Fintype.sum_sigma,
    Finset.sum_eq_single y₀]
  · refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hcr : S * Fsynth ⟨⟨q.1, q.2.2⟩, ⟨y₀, q.2.1⟩⟩ =
        actionLMatrix WF VA WA a₀ b₀ x₀ y₀ p q •
          (1 : Matrix (Fin (D y₀)) (Fin (D y₀)) ℂ) :=
      actionLMatrix_cross VF WF VA WA hF hAct (fun x ↦ (hA x).isNormal) hD a₀ b₀ x₀ y₀ p q
    have hinter_q := evalWord_intertwine_left _ _ _
      (hbi.analysis_mul_letter ⟨⟨q.1, q.2.2⟩, ⟨y₀, q.2.1⟩⟩) w
    change S * (Fsynth ⟨⟨q.1, q.2.2⟩, ⟨y₀, q.2.1⟩⟩ *
        Kraus.evalWord (A y₀) w * Fanal ⟨⟨q.1, q.2.2⟩, ⟨y₀, q.2.1⟩⟩) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hcr, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_mul]
    exact congrArg (_ • ·) hinter_q.symm
  · intro y' _ hy'
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    have hzero : S * Fsynth ⟨⟨q.1, q.2.2⟩, ⟨y', q.2.1⟩⟩ = 0 :=
      MPSTensor.rectangularIntertwiner_eq_zero_of_wordTupleSpanTop hSpan y₀ y' hy'.symm _
        (fun i ↦ (sequentialAction_isBiorthogonal VA WA hAct a₀ b₀ x₀).cross_intertwines
          hbi ⟨⟨p.1, p.2.2⟩, ⟨y₀, p.2.1⟩⟩ ⟨⟨q.1, q.2.2⟩, ⟨y', q.2.1⟩⟩ i)
    change S * (Fsynth ⟨⟨q.1, q.2.2⟩, ⟨y', q.2.1⟩⟩ *
        Kraus.evalWord (A y') w * Fanal ⟨⟨q.1, q.2.2⟩, ⟨y', q.2.1⟩⟩) = 0
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hzero, Matrix.zero_mul, Matrix.zero_mul]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Sandwiching a nonempty word between sequential analysis and limiting synthesis maps gives the
word of the final block, or zero for different sequential paths. -/
private theorem sequentialAction_limit_sandwich {r s d : ℕ} {χ : Fin r → ℕ} {k E : Fin s → ℕ}
    {M : Fin r → Fin s → Fin s → ℕ} {O : ∀ a : Fin r, MPOTensor d (χ a)}
    {b : ∀ x : Fin s, MPSTensor d (k x)} {C : ∀ x : Fin s, MPSTensor d (E x)}
    {K : ∀ x : Fin s, Matrix (Fin (k x)) (Fin (E x)) ℂ} (hKK : ∀ x, (K x)ᴴ * K x = 1)
    (hinter : ∀ x i, (K x)ᴴ * b x i = C x i * (K x)ᴴ)
    {VC : ∀ a x y, Fin (M a x y) → Matrix (Fin (E y)) (Fin (χ a * E x)) ℂ}
    {w₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * k x)) (Fin (k y)) ℂ}
    (hlim_diag : ∀ (a : Fin r) (x z₀ : Fin s) (μ ν : Fin (M a x z₀)) (u : List (Fin d)), u ≠ [] →
      VC a x z₀ μ * Kraus.evalWord (actTensor (O a) (C x)) u *
          (idKron (χ a) (K x)ᴴ * w₀ a x z₀ ν) =
        (if μ = ν then (1 : ℂ) else 0) • (Kraus.evalWord (C z₀) u * (K z₀)ᴴ))
    (hlim_off : ∀ (a : Fin r) (x z₀ z : Fin s), z₀ ≠ z →
      ∀ (μ : Fin (M a x z₀)) (ν : Fin (M a x z)) (u : List (Fin d)), u ≠ [] →
      VC a x z₀ μ * Kraus.evalWord (actTensor (O a) (C x)) u *
          (idKron (χ a) (K x)ᴴ * w₀ a x z ν) = 0)
    (a₀ b₀ : Fin r) (x₀ y₀ : Fin s) {w : List (Fin d)} (hw : w ≠ []) :
    ∀ p q : SequentialActionMultiplicity M a₀ b₀ x₀ y₀,
      sequentialActionAnalysis VC a₀ b₀ x₀ ⟨⟨p.1, p.2.2⟩, ⟨y₀, p.2.1⟩⟩ *
            idKron (χ a₀ * χ b₀) (K x₀)ᴴ *
          Kraus.evalWord (actTensor (mulTensor (O a₀) (O b₀)) (b x₀)) w *
          (mulTensorAssocMatrix (χ a₀) (χ b₀) (k x₀) *
            (idKron (χ a₀) (w₀ b₀ x₀ q.1 q.2.2) * w₀ a₀ q.1 y₀ q.2.1)) * K y₀ =
        (if p = q then (1 : ℂ) else 0) • Kraus.evalWord (C y₀) w := by
  rintro ⟨z₀, i₀, j₀⟩ ⟨z, i, j⟩
  obtain ⟨L₀, s₀, rfl⟩ : ∃ (L₀ : ℕ) (s₀ : Fin L₀ → Fin d), w = List.ofFn s₀ :=
    ⟨w.length, w.get, (List.ofFn_get w).symm⟩
  let SeqIdx := SequentialActionMultiplicity M a₀ b₀ x₀ y₀
  let SseqC := sequentialActionAnalysis VC a₀ b₀ x₀
  let Lproj : SeqIdx → Matrix (Fin (E y₀)) (Fin (χ a₀ * χ b₀ * k x₀)) ℂ :=
    fun p ↦ SseqC ⟨⟨p.1, p.2.2⟩, ⟨y₀, p.2.1⟩⟩ * idKron (χ a₀ * χ b₀) (K x₀)ᴴ
  let Wabb := Kraus.evalWord (actTensor (mulTensor (O a₀) (O b₀)) (b x₀)) (List.ofFn s₀)
  let WabC := Kraus.evalWord (actTensor (mulTensor (O a₀) (O b₀)) (C x₀)) (List.ofFn s₀)
  let Sseq₀ := mulTensorAssocMatrix (χ a₀) (χ b₀) (k x₀) *
    (idKron (χ a₀) (w₀ b₀ x₀ z j) * w₀ a₀ z y₀ i)
  have hid_ab_w : idKron (χ a₀ * χ b₀) (K x₀)ᴴ * Wabb = WabC * idKron (χ a₀ * χ b₀) (K x₀)ᴴ :=
    idKron_mul_evalWord_actTensor _ (hinter x₀) _
  change Lproj ⟨z₀, i₀, j₀⟩ * Wabb * Sseq₀ * K y₀ =
    (if (⟨z₀, i₀, j₀⟩ : SeqIdx) = ⟨z, i, j⟩ then (1 : ℂ) else 0) • _
  have hassocK : mulTensorAssocInvMatrix (χ a₀) (χ b₀) (E x₀) *
        idKron (χ a₀ * χ b₀) (K x₀)ᴴ * mulTensorAssocMatrix (χ a₀) (χ b₀) (k x₀) =
      idKron (χ a₀) (idKron (χ b₀) (K x₀)ᴴ) := by
    rw [assocInv_mul_idKron, Matrix.mul_assoc, mulTensorAssocInvMatrix_mul_matrix,
      Matrix.mul_one]
  have hmid : Lproj ⟨z₀, i₀, j₀⟩ * Wabb * Sseq₀ * K y₀ =
      VC a₀ z₀ y₀ i₀ * (idKron (χ a₀) (VC b₀ x₀ z₀ j₀) *
        Kraus.evalWord (actTensor (O a₀) (actTensor (O b₀) (C x₀))) (List.ofFn s₀) *
        idKron (χ a₀) (idKron (χ b₀) (K x₀)ᴴ * w₀ b₀ x₀ z j)) * w₀ a₀ z y₀ i * K y₀ := by
    simp only [Lproj, SseqC, Sseq₀, sequentialActionAnalysis, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (idKron (χ a₀ * χ b₀) (K x₀)ᴴ), hid_ab_w]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (mulTensorAssocInvMatrix (χ a₀) (χ b₀) (E x₀)) WabC,
      evalWord_intertwine_left _ _ _
        (assocInvMatrix_mul_actTensor_mulTensor (O a₀) (O b₀) (C x₀)) _]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (mulTensorAssocInvMatrix (χ a₀) (χ b₀) (E x₀))
        (idKron (χ a₀ * χ b₀) (K x₀)ᴴ),
      ← Matrix.mul_assoc (mulTensorAssocInvMatrix (χ a₀) (χ b₀) (E x₀) *
        idKron (χ a₀ * χ b₀) (K x₀)ᴴ), hassocK, ← idKron_mul]
    simp only [Matrix.mul_assoc]
  rw [hmid]
  by_cases hz : z₀ = z
  · subst hz
    have hinner : idKron (χ a₀) (VC b₀ x₀ z₀ j₀) *
          Kraus.evalWord (actTensor (O a₀) (actTensor (O b₀) (C x₀))) (List.ofFn s₀) *
          idKron (χ a₀) (idKron (χ b₀) (K x₀)ᴴ * w₀ b₀ x₀ z₀ j) =
        (if j₀ = j then (1 : ℂ) else 0) •
          (Kraus.evalWord (actTensor (O a₀) (C z₀)) (List.ofFn s₀) * idKron (χ a₀) (K z₀)ᴴ) := by
      rw [evalWord_actTensor, evalWord_actTensor,
        idKron_mul_submatrix_sum, submatrix_sum_mul_idKron, submatrix_sum_mul_idKron]
      have hterm : ∀ t : Fin L₀ → Fin d,
          VC b₀ x₀ z₀ j₀ * Kraus.evalWord (actTensor (O b₀) (C x₀)) (List.ofFn t) *
              (idKron (χ b₀) (K x₀)ᴴ * w₀ b₀ x₀ z₀ j) =
            (if j₀ = j then (1 : ℂ) else 0) • (Kraus.evalWord (C z₀) (List.ofFn t) * (K z₀)ᴴ) :=
        fun t ↦ hlim_diag b₀ x₀ z₀ j₀ j (List.ofFn t)
          (by simpa [List.ofFn_eq_nil_iff] using hw)
      simp_rw [hterm, Matrix.kronecker_smul, ← Finset.smul_sum]; rfl
    rw [hinner, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (VC a₀ z₀ y₀ i₀),
      ← Matrix.mul_assoc (VC a₀ z₀ y₀ i₀ * Kraus.evalWord (actTensor (O a₀) (C z₀)) (List.ofFn s₀)),
      ← Matrix.mul_assoc _ (w₀ a₀ z₀ y₀ i) (K y₀),
      Matrix.mul_assoc (VC a₀ z₀ y₀ i₀ * Kraus.evalWord (actTensor (O a₀) (C z₀)) (List.ofFn s₀))
        (idKron (χ a₀) (K z₀)ᴴ) (w₀ a₀ z₀ y₀ i),
      hlim_diag a₀ z₀ y₀ i₀ i _ hw, Matrix.smul_mul, Matrix.mul_assoc, hKK y₀,
      Matrix.mul_one, smul_smul]
    by_cases hi : i₀ = i <;> by_cases hj : j₀ = j <;> simp [hi, hj]
  · have hinner0 : idKron (χ a₀) (VC b₀ x₀ z₀ j₀) *
          Kraus.evalWord (actTensor (O a₀) (actTensor (O b₀) (C x₀))) (List.ofFn s₀) *
          idKron (χ a₀) (idKron (χ b₀) (K x₀)ᴴ * w₀ b₀ x₀ z j) = 0 := by
      rw [evalWord_actTensor, idKron_mul_submatrix_sum,
        submatrix_sum_mul_idKron]
      have hterm : ∀ t : Fin L₀ → Fin d,
          VC b₀ x₀ z₀ j₀ * Kraus.evalWord (actTensor (O b₀) (C x₀)) (List.ofFn t) *
              (idKron (χ b₀) (K x₀)ᴴ * w₀ b₀ x₀ z j) = 0 := fun t ↦
        hlim_off b₀ x₀ z₀ z hz j₀ j (List.ofFn t)
          (by simpa [List.ofFn_eq_nil_iff] using hw)
      simp [hterm]
    have hne : (⟨z₀, i₀, j₀⟩ : SeqIdx) ≠ ⟨z, i, j⟩ :=
      fun h0 ↦ hz (Sigma.mk.inj_iff.mp h0).1
    rw [hinner0, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul,
      ite_eq_right_iff.mpr fun h ↦ (hne h).elim, zero_smul]

/-- Sandwiching a nonempty word between a sequential analysis map and a limiting fusion-then-action
synthesis map gives the `actionLMatrix` entry times the word of the final block. -/
private theorem fusionThenAction_limit_sandwich {r s d : ℕ} {χ : Fin r → ℕ} {k E : Fin s → ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}
    {O : ∀ a : Fin r, MPOTensor d (χ a)}
    (VF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (hF : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2))
    {C : ∀ x : Fin s, MPSTensor d (E x)} (hA : ∀ x, IsNormalTensor (C x)) (hD : ∀ x, 0 < E x)
    (hSep : BlocksNotGaugePhaseEquiv C)
    (VC : ∀ a x y, Fin (M a x y) → Matrix (Fin (E y)) (Fin (χ a * E x)) ℂ)
    (WC : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * E x)) (Fin (E y)) ℂ)
    (hAct : ∀ a x, IsBiorthogonalDecomposition (actTensor (O a) (C x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ C q.1)
      (fun q ↦ VC a x q.1 q.2) (fun q ↦ WC a x q.1 q.2))
    {b : ∀ x : Fin s, MPSTensor d (k x)}
    {K : ∀ x : Fin s, Matrix (Fin (k x)) (Fin (E x)) ℂ} (hKK : ∀ x, (K x)ᴴ * K x = 1)
    (hinter : ∀ x i, (K x)ᴴ * b x i = C x i * (K x)ᴴ)
    {w₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * k x)) (Fin (k y)) ℂ}
    (hlim_diag : ∀ (a : Fin r) (x z₀ : Fin s) (μ ν : Fin (M a x z₀)) (u : List (Fin d)), u ≠ [] →
      VC a x z₀ μ * Kraus.evalWord (actTensor (O a) (C x)) u *
          (idKron (χ a) (K x)ᴴ * w₀ a x z₀ ν) =
        (if μ = ν then (1 : ℂ) else 0) • (Kraus.evalWord (C z₀) u * (K z₀)ᴴ))
    (a₀ b₀ : Fin r) (x₀ y₀ : Fin s) {w : List (Fin d)} (hw : w ≠ []) :
    ∀ (p : SequentialActionMultiplicity M a₀ b₀ x₀ y₀)
      (q : FusionActionMultiplicity Nf M a₀ b₀ x₀ y₀),
      sequentialActionAnalysis VC a₀ b₀ x₀ ⟨⟨p.1, p.2.2⟩, ⟨y₀, p.2.1⟩⟩ *
            idKron (χ a₀ * χ b₀) (K x₀)ᴴ *
          Kraus.evalWord (actTensor (mulTensor (O a₀) (O b₀)) (b x₀)) w *
          (kronId (WF a₀ b₀ q.1 q.2.2) (k x₀) * w₀ q.1 x₀ y₀ q.2.1) * K y₀ =
        actionLMatrix WF VC WC a₀ b₀ x₀ y₀ p q • Kraus.evalWord (C y₀) w := by
  rintro ⟨z₀, i₀, j₀⟩ ⟨c, k', μ⟩
  obtain ⟨L₀, s₀, rfl⟩ : ∃ (L₀ : ℕ) (s₀ : Fin L₀ → Fin d), w = List.ofFn s₀ :=
    ⟨w.length, w.get, (List.ofFn_get w).symm⟩
  let FusIdx := FusionActionMultiplicity Nf M a₀ b₀ x₀ y₀
  let SseqC := sequentialActionAnalysis VC a₀ b₀ x₀
  let Oab := mulTensor (O a₀) (O b₀)
  let Wabb := Kraus.evalWord (actTensor Oab (b x₀)) (List.ofFn s₀)
  let WabC := Kraus.evalWord (actTensor Oab (C x₀)) (List.ofFn s₀)
  let Sfus₀ := kronId (WF a₀ b₀ c μ) (k x₀) * w₀ c x₀ y₀ k'
  have hid_ab_w : idKron (χ a₀ * χ b₀) (K x₀)ᴴ * Wabb = WabC * idKron (χ a₀ * χ b₀) (K x₀)ᴴ :=
    idKron_mul_evalWord_actTensor _ (hinter x₀) _
  have hzip_ne : ∀ t : Fin L₀ → Fin d, List.zip (List.ofFn s₀) (List.ofFn t) ≠ [] :=
    fun t h0 ↦ by
      have := congrArg List.length h0
      simp only [List.length_zip, List.length_ofFn, min_self, List.length_nil] at this
      exact hw (List.eq_nil_of_length_eq_zero (by simpa using this))
  have hfus_diag : kronId (VF a₀ b₀ c μ) (E x₀) * WabC * kronId (WF a₀ b₀ c μ) (E x₀) =
      Kraus.evalWord (actTensor (O c) (C x₀)) (List.ofFn s₀) := by
    rw [show WabC = Kraus.evalWord (actTensor Oab (C x₀)) (List.ofFn s₀) from rfl,
      evalWord_actTensor, evalWord_actTensor,
      kronId_mul_submatrix_sum, submatrix_sum_mul_kronId]
    refine congrArg (fun M : Matrix _ _ ℂ ↦ M.submatrix _ _) (Finset.sum_congr rfl fun t _ ↦ ?_)
    have hF_t := evalWord_sandwiched (hF a₀ b₀) ⟨c, μ⟩ ⟨c, μ⟩ (hzip_ne t)
    simp only [↓reduceDIte] at hF_t
    rw [mb_mpoEvalWord_eq_zip _ _ _ (by simp), mb_mpoEvalWord_eq_zip _ _ _ (by simp), hF_t]
  have hfus_off : ∀ (c₁ : Fin r) (μ₁ : Fin (Nf a₀ b₀ c₁)),
      (⟨c₁, μ₁⟩ : (c' : Fin r) × Fin (Nf a₀ b₀ c')) ≠ ⟨c, μ⟩ →
      kronId (VF a₀ b₀ c₁ μ₁) (E x₀) * WabC * kronId (WF a₀ b₀ c μ) (E x₀) = 0 :=
    fun c₁ μ₁ hne ↦ by
      rw [show WabC = Kraus.evalWord (actTensor Oab (C x₀)) (List.ofFn s₀) from rfl,
        evalWord_actTensor, kronId_mul_submatrix_sum, submatrix_sum_mul_kronId]
      have hzero : ∀ t : Fin L₀ → Fin d,
          (VF a₀ b₀ c₁ μ₁ * MPOTensor.evalWord Oab (List.ofFn s₀) (List.ofFn t) *
            WF a₀ b₀ c μ) ⊗ₖ Kraus.evalWord (C x₀) (List.ofFn t) = 0 := fun t ↦ by
        have hF_t := evalWord_sandwiched (hF a₀ b₀) ⟨c₁, μ₁⟩ ⟨c, μ⟩ (hzip_ne t)
        simp only [hne, ↓reduceDIte] at hF_t
        rw [mb_mpoEvalWord_eq_zip _ _ _ (by simp), hF_t, Matrix.zero_kronecker]
      simp [hzero]
  calc SseqC ⟨⟨z₀, j₀⟩, ⟨y₀, i₀⟩⟩ * idKron (χ a₀ * χ b₀) (K x₀)ᴴ * Wabb * Sfus₀ * K y₀
      = (SseqC ⟨⟨z₀, j₀⟩, ⟨y₀, i₀⟩⟩ * WabC) * kronId (WF a₀ b₀ c μ) (E x₀) *
          (idKron (χ c) (K x₀)ᴴ * w₀ c x₀ y₀ k') * K y₀ := by
        simp only [Sfus₀, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (idKron (χ a₀ * χ b₀) (K x₀)ᴴ), hid_ab_w, Matrix.mul_assoc,
          ← Matrix.mul_assoc (idKron (χ a₀ * χ b₀) (K x₀)ᴴ),
          ← kronId_mul_idKron (WF a₀ b₀ c μ) (K x₀)ᴴ]
        simp only [Matrix.mul_assoc]
    _ = ∑ q : FusIdx, actionLMatrix WF VC WC a₀ b₀ x₀ y₀ ⟨z₀, i₀, j₀⟩ q •
          (VC q.1 x₀ y₀ q.2.1 *
            (kronId (VF a₀ b₀ q.1 q.2.2) (E x₀) * WabC * kronId (WF a₀ b₀ c μ) (E x₀)) *
            (idKron (χ c) (K x₀)ᴴ * w₀ c x₀ y₀ k') * K y₀) := by
        have hS := sequentialActionAnalysis_mul_evalWord VF WF hF hA hD hSep VC WC hAct
          a₀ b₀ x₀ y₀ hw ⟨z₀, i₀, j₀⟩
        change SseqC ⟨⟨z₀, j₀⟩, ⟨y₀, i₀⟩⟩ * WabC = _ at hS
        rw [hS]
        simp only [fusionThenActionAnalysis, Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_assoc]
        rfl
    _ = actionLMatrix WF VC WC a₀ b₀ x₀ y₀ ⟨z₀, i₀, j₀⟩ ⟨c, k', μ⟩ •
          Kraus.evalWord (C y₀) (List.ofFn s₀) := by
        rw [Finset.sum_eq_single ⟨c, k', μ⟩]
        · dsimp only; rw [hfus_diag, hlim_diag c x₀ y₀ k' k' _ hw]
          simp only [↓reduceIte, one_smul, Matrix.mul_assoc, hKK y₀, Matrix.mul_one]
        · intro q _ hqne
          by_cases hcμ : (⟨q.1, q.2.2⟩ : (c' : Fin r) × Fin (Nf a₀ b₀ c')) = ⟨c, μ⟩
          · obtain ⟨c₁, k₁, μ₁⟩ := q; simp only [Sigma.mk.inj_iff] at hcμ
            obtain ⟨rfl, hμ⟩ := hcμ; obtain rfl := eq_of_heq hμ
            have hk₁ : k₁ ≠ k' := fun hk' ↦ hqne (by subst hk'; rfl)
            dsimp only; rw [hfus_diag, hlim_diag c₁ x₀ y₀ k₁ k' _ hw]
            simp [hk₁]
          · rw [hfus_off q.1 q.2.2 hcμ, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul,
              smul_zero]
        · intro hm; exact (hm (Finset.mem_univ _)).elim

/-! ### Multi-block regauged `actionLMatrix` sequence stability -/

/-- **Multi-block regauged `actionLMatrix` sequence stability:** along a convergent sequence of
unital normal pairwise-inequivalent multi-block tensors `B n x → b x` carrying exact biorthogonal
action decompositions `(VA n, WA n)` with multiplicity `permuteMultiplicity σ M₀` and stationary
densities `σs n x → τ x`, if `Kraus.mapLM (b x)` has simple eigenvalue `1` with non-unit
spectrum inside the open unit disk and the stationary support compressions `C x = (K x)ᴴ b x K x`
match `A₀ (σ x)` unitarily along a phase-locked bijection `σ : Equiv.Perm (Fin s)`, then there
exist invertible multiplicity gauges `G n` such that
`regaugeMultiBlockLSymbols (G n) (actionLMatrix WF (VA n) (WA n))` converges entrywise to
`permuteMultiBlockLSymbols σ (actionLMatrix WF VA₀ WA₀)`.
Source: GLM23, `arXiv:2203.12563v3`, §5 (lines 1551–1650); SPC11, §II.F.2. -/
theorem exists_regauged_tendsto_multiBlockActionLMatrix
    {r s d : ℕ} {χ : Fin r → ℕ} {D₀ k E : Fin s → ℕ}
    (hχ : ∀ a, 0 < χ a) (hD₀ : ∀ y, 0 < D₀ y) (hk : ∀ x, 0 < k x)
    {Nf : Fin r → Fin r → Fin r → ℕ} {M₀ : Fin r → Fin s → Fin s → ℕ}
    {O : ∀ a : Fin r, MPOTensor d (χ a)}
    (VF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (hF : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2))
    {A₀ : ∀ y : Fin s, MPSTensor d (D₀ y)}
    (hA₀Sep : BlocksNotGaugePhaseEquiv A₀)
    {VA₀ : ∀ a y z, Fin (M₀ a y z) → Matrix (Fin (D₀ z)) (Fin (χ a * D₀ y)) ℂ}
    {WA₀ : ∀ a y z, Fin (M₀ a y z) → Matrix (Fin (χ a * D₀ y)) (Fin (D₀ z)) ℂ}
    (hActA₀ : ∀ a y, IsBiorthogonalDecomposition (actTensor (O a) (A₀ y))
      (fun q : (z : Fin s) × Fin (M₀ a y z) ↦ A₀ q.1)
      (fun q ↦ VA₀ a y q.1 q.2) (fun q ↦ WA₀ a y q.1 q.2))
    (σ : Equiv.Perm (Fin s))
    {B : ℕ → ∀ x : Fin s, MPSTensor d (k x)} {b : ∀ x : Fin s, MPSTensor d (k x)}
    (hB : ∀ x, Tendsto (fun n ↦ B n x) atTop (𝓝 (b x)))
    (hBNorm : ∀ n x, Kraus.IsNormal (B n x)) (hBU : ∀ n x, Kraus.IsUnital (B n x))
    (hBSep : ∀ n, BlocksNotGaugePhaseEquiv (B n))
    {VA : ℕ → ∀ a x y, Fin (permuteMultiplicity σ M₀ a x y) →
      Matrix (Fin (k y)) (Fin (χ a * k x)) ℂ}
    {WA : ℕ → ∀ a x y, Fin (permuteMultiplicity σ M₀ a x y) →
      Matrix (Fin (χ a * k x)) (Fin (k y)) ℂ}
    (hActB : ∀ n a x, IsBiorthogonalDecomposition (actTensor (O a) (B n x))
      (fun q : (y : Fin s) × Fin (permuteMultiplicity σ M₀ a x y) ↦ B n q.1)
      (fun q ↦ VA n a x q.1 q.2) (fun q ↦ WA n a x q.1 q.2))
    (hbU : ∀ x, Kraus.IsUnital (b x))
    (hbDim : ∀ x, Module.finrank ℂ (Module.End.eigenspace (Kraus.mapLM (b x)) 1) = 1)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hbSpec : ∀ x, ∀ z ∈ spectrum ℂ (Kraus.mapLM (b x)), z ≠ 1 → ‖z‖ ≤ q)
    {σs : ℕ → ∀ x : Fin s, Matrix (Fin (k x)) (Fin (k x)) ℂ}
    (hσTr : ∀ n x, (σs n x).trace = 1)
    (hσFix : ∀ n x, Kraus.adjointMap (B n x) (σs n x) = σs n x)
    {τ : ∀ x : Fin s, Matrix (Fin (k x)) (Fin (k x)) ℂ}
    (hτPSD : ∀ x, (τ x).PosSemidef) (hτTr : ∀ x, (τ x).trace = 1)
    (hτFix : ∀ x, Kraus.adjointMap (b x) (τ x) = τ x)
    (hστ : ∀ x, Tendsto (fun n ↦ σs n x) atTop (𝓝 (τ x)))
    {K : ∀ x : Fin s, Matrix (Fin (k x)) (Fin (E x)) ℂ}
    (hK : ∀ x, (K x).IsIsometry) (hSupport : ∀ x, K x * (K x)ᴴ = (hτPSD x).supportProj)
    {C : ∀ x : Fin s, MPSTensor d (E x)} (hC : ∀ x i, C x i = (K x)ᴴ * b x i * K x)
    (hdim : ∀ x, E x = D₀ (σ x))
    (ω : Fin s → ℂ) (U : ∀ x, Matrix.unitaryGroup (Fin (D₀ (σ x))) ℂ)
    (hω : ∀ x, ‖ω x‖ = 1)
    (hRel : ∀ x i, cast (congrArg (MPSTensor d) (hdim x)) (C x) i =
      ω x • (U x : Matrix _ _ ℂ) * A₀ (σ x) i * (U x : Matrix _ _ ℂ)ᴴ)
    (hPhaseLock : ∀ a x y, 0 < M₀ a (σ x) (σ y) → ω x = ω y) :
    ∃ G : ℕ → ∀ a x y, GL (Fin (permuteMultiplicity σ M₀ a x y)) ℂ,
      Tendsto (fun n ↦ regaugeMultiBlockLSymbols (G n) (actionLMatrix WF (VA n) (WA n)))
        atTop (𝓝 (permuteMultiBlockLSymbols σ (actionLMatrix WF VA₀ WA₀))) := by
  classical
  have hEpos : ∀ x, 0 < E x := fun x ↦ (hdim x).symm ▸ hD₀ (σ x)
  have hKK : ∀ x, (K x)ᴴ * K x = 1 := fun x ↦ hK x
  obtain ⟨VC, WC, hActC, hLC_eq⟩ :=
    exists_exact_action_lMatrix_eq_permute_of_unitary_phase_locked WF hActA₀ σ hdim ω U hRel
      hPhaseLock
  obtain ⟨hinter, hCNorm, hCSep, G, w₀, hWhat_tend, hlim_diag, hlim_off⟩ :=
    exists_regauged_multiBlockActionBasis_tendsto hχ hD₀ hk hA₀Sep σ hB hBU hActB hbU hbDim
      hq0 hq1 hbSpec hσTr hσFix hτPSD hτTr hτFix hστ hK hSupport hC hdim ω U hω hRel hActC
  let Vhat := fun n ↦ blockMultGaugeAnalysis (G n) (VA n)
  let What := fun n ↦ blockMultGaugeSynthesis (G n) (WA n)
  have hActHat : ∀ n a x, IsBiorthogonalDecomposition (actTensor (O a) (B n x))
      (fun q : (y : Fin s) × Fin (permuteMultiplicity σ M₀ a x y) ↦ B n q.1)
      (fun q ↦ Vhat n a x q.1 q.2) (fun q ↦ What n a x q.1 q.2) :=
    fun n a x ↦ IsBiorthogonalDecomposition.blockMultGauge (hActB n) (G n) a x
  refine ⟨G, ?_⟩
  rw [← hLC_eq]
  refine tendsto_pi_nhds.mpr fun a₀ ↦ tendsto_pi_nhds.mpr fun b₀ ↦
    tendsto_pi_nhds.mpr fun x₀ ↦ tendsto_pi_nhds.mpr fun y₀ ↦ ?_
  obtain ⟨L₀, hL₀pos, hL₀inj⟩ := hCNorm y₀
  obtain ⟨s₀, hs₀ne⟩ := exists_evalWord_ne_zero_of_isNBlkInjective (hEpos y₀).ne' hL₀inj
  let w : List (Fin d) := List.ofFn s₀
  have hw_ne_nil : w ≠ [] := by rw [Ne, List.ofFn_eq_nil_iff]; omega
  obtain ⟨r₀, c₀, hrc₀⟩ : ∃ r₀ c₀, Kraus.evalWord (C y₀) w r₀ c₀ ≠ 0 := by
    by_contra h0; push Not at h0; exact hs₀ne (Matrix.ext fun i j ↦ h0 i j)
  let SeqIdx := SequentialActionMultiplicity (permuteMultiplicity σ M₀) a₀ b₀ x₀ y₀
  let FusIdx := FusionActionMultiplicity Nf (permuteMultiplicity σ M₀) a₀ b₀ x₀ y₀
  let Sseq_hat : ℕ → SeqIdx → Matrix (Fin (χ a₀ * χ b₀ * k x₀)) (Fin (k y₀)) ℂ :=
    fun n p ↦ sequentialActionSynthesis (What n) a₀ b₀ x₀ ⟨⟨p.1, p.2.2⟩, ⟨y₀, p.2.1⟩⟩
  let Sfus_hat : ℕ → FusIdx → Matrix (Fin (χ a₀ * χ b₀ * k x₀)) (Fin (k y₀)) ℂ :=
    fun n q ↦ fusionThenActionSynthesis WF (What n) a₀ b₀ x₀ ⟨⟨q.1, q.2.2⟩, ⟨y₀, q.2.1⟩⟩
  let SseqC := sequentialActionAnalysis VC a₀ b₀ x₀
  let FanalC := fusionThenActionAnalysis VF VC a₀ b₀ x₀
  let FsynthC := fusionThenActionSynthesis WF WC a₀ b₀ x₀
  let Oab := mulTensor (O a₀) (O b₀)
  let WabB := fun n ↦ Kraus.evalWord (actTensor Oab (B n x₀)) w
  let Wabb := Kraus.evalWord (actTensor Oab (b x₀)) w
  let WabC := Kraus.evalWord (actTensor Oab (C x₀)) w
  let Lproj : SeqIdx → Matrix (Fin (E y₀)) (Fin (χ a₀ * χ b₀ * k x₀)) ℂ :=
    fun p ↦ SseqC ⟨⟨p.1, p.2.2⟩, ⟨y₀, p.2.1⟩⟩ * idKron (χ a₀ * χ b₀) (K x₀)ᴴ
  let Mmat : ℕ → Matrix SeqIdx SeqIdx ℂ := fun n p q ↦
    (Kraus.evalWord (C y₀) w r₀ c₀)⁻¹ * (Lproj p * WabB n * Sseq_hat n q * K y₀) r₀ c₀
  let Ymat : ℕ → Matrix SeqIdx FusIdx ℂ := fun n p q ↦
    (Kraus.evalWord (C y₀) w r₀ c₀)⁻¹ * (Lproj p * WabB n * Sfus_hat n q * K y₀) r₀ c₀
  have hsys : ∀ n p q, Ymat n p q = ∑ q' : SeqIdx, Mmat n p q' *
      regaugeMultiBlockLSymbols (G n) (actionLMatrix WF (VA n) (WA n)) a₀ b₀ x₀ y₀ q' q := by
    intro n p q
    have hBNT : ∀ j, IsNormalTensor (B n j) := fun j ↦ by
      have : NeZero (k j) := ⟨(hk j).ne'⟩
      exact (isNormalTensor_iff_isNormal_and_spectralRadius_eq_one (B n j)).mpr ⟨hBNorm n j,
        (Kraus.isPositiveMap_mapLM (B n j)).spectralRadius_eq_one_of_map_one_eq_one
          (Kraus.map_one_of_isUnital (B n j) (hBU n j))⟩
    have hmat_eq := evalWord_mul_fusionThenActionSynthesis VF WF hF hBNT hk (hBSep n) (Vhat n)
      (What n) (hActHat n) a₀ b₀ x₀ y₀ hw_ne_nil q
    rw [show actionLMatrix WF (Vhat n) (What n) = _ from
      actionLMatrix_blockMultGauge_eq_regauge WF (VA n) (WA n) (G n)] at hmat_eq
    have hmul := congrArg (fun M ↦ (Kraus.evalWord (C y₀) w r₀ c₀)⁻¹ * (Lproj p * M * K y₀) r₀ c₀)
      hmat_eq
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum] at hmul
    simp only [Ymat, Mmat, Matrix.mul_assoc] at hmul ⊢
    rw [hmul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hWab_tend : Tendsto WabB atTop (𝓝 Wabb) := tendsto_evalWord (tendsto_actTensor Oab (hB x₀)) w
  have hM_tend : Tendsto Mmat atTop (𝓝 (1 : Matrix SeqIdx SeqIdx ℂ)) := by
    refine tendsto_pi_nhds.mpr fun ⟨z₀, i₀, j₀⟩ ↦ tendsto_pi_nhds.mpr fun ⟨z, i, j⟩ ↦ ?_
    let Sseq₀ := mulTensorAssocMatrix (χ a₀) (χ b₀) (k x₀) *
      (idKron (χ a₀) (w₀ b₀ x₀ z j) * w₀ a₀ z y₀ i)
    have hprod : Tendsto (fun n ↦ Lproj ⟨z₀, i₀, j₀⟩ * WabB n * Sseq_hat n ⟨z, i, j⟩ * K y₀)
        atTop (𝓝 (Lproj ⟨z₀, i₀, j₀⟩ * Wabb * Sseq₀ * K y₀)) :=
      tendsto_matrix_mul (tendsto_matrix_mul (tendsto_matrix_mul tendsto_const_nhds hWab_tend)
        (tendsto_matrix_mul tendsto_const_nhds
          (tendsto_matrix_mul (tendsto_idKron (hWhat_tend b₀ x₀ z j)) (hWhat_tend a₀ z y₀ i))))
        tendsto_const_nhds
    have hlim := sequentialAction_limit_sandwich (O := O) hKK hinter hlim_diag hlim_off a₀ b₀ x₀ y₀
      hw_ne_nil ⟨z₀, i₀, j₀⟩ ⟨z, i, j⟩
    change Lproj ⟨z₀, i₀, j₀⟩ * Wabb * Sseq₀ * K y₀ = _ at hlim
    have hscal := (tendsto_const_nhds (x := (Kraus.evalWord (C y₀) w r₀ c₀)⁻¹)).mul
      (tendsto_matrix_entry hprod r₀ c₀)
    rw [hlim] at hscal
    simpa only [Mmat, Matrix.smul_apply, smul_eq_mul, ← mul_assoc,
      mul_comm (Kraus.evalWord (C y₀) w r₀ c₀)⁻¹, mul_assoc, mul_inv_cancel₀ hrc₀, mul_one,
      Matrix.one_apply] using hscal
  have hCNT : ∀ x, IsNormalTensor (C x) := fun x ↦
    MPSTensor.isNormalTensor_of_unital_stationary_support_compression (b x) (C x) (K x)
      (hK x) (hC x) (hbU x) (τ x) (hτPSD x) (hSupport x) (hτFix x) (hτTr x)
      (normalized_adjoint_fixed_unique_of_transfer_fixed_finrank_one (b x) (hbDim x) (τ x)
        (hτFix x) (hτTr x)) q hq1 (hbSpec x)
  let Llim : Matrix SeqIdx FusIdx ℂ := actionLMatrix WF VC WC a₀ b₀ x₀ y₀
  have hY_tend : Tendsto Ymat atTop (𝓝 Llim) := by
    refine tendsto_pi_nhds.mpr fun ⟨z₀, i₀, j₀⟩ ↦ tendsto_pi_nhds.mpr fun ⟨c, k', μ⟩ ↦ ?_
    let Sfus₀ := kronId (WF a₀ b₀ c μ) (k x₀) * w₀ c x₀ y₀ k'
    have hprod : Tendsto (fun n ↦ Lproj ⟨z₀, i₀, j₀⟩ * WabB n * Sfus_hat n ⟨c, k', μ⟩ * K y₀)
        atTop (𝓝 (Lproj ⟨z₀, i₀, j₀⟩ * Wabb * Sfus₀ * K y₀)) :=
      tendsto_matrix_mul (tendsto_matrix_mul (tendsto_matrix_mul tendsto_const_nhds hWab_tend)
        (tendsto_matrix_mul tendsto_const_nhds (hWhat_tend c x₀ y₀ k'))) tendsto_const_nhds
    have hlim := fusionThenAction_limit_sandwich VF WF hF hCNT hEpos hCSep VC WC hActC hKK hinter
      hlim_diag a₀ b₀ x₀ y₀ hw_ne_nil ⟨z₀, i₀, j₀⟩ ⟨c, k', μ⟩
    change Lproj ⟨z₀, i₀, j₀⟩ * Wabb * Sfus₀ * K y₀ = _ at hlim
    have hscal := (tendsto_const_nhds (x := (Kraus.evalWord (C y₀) w r₀ c₀)⁻¹)).mul
      (tendsto_matrix_entry hprod r₀ c₀)
    rw [hlim] at hscal
    simpa only [Ymat, Llim, Matrix.smul_apply, smul_eq_mul, ← mul_assoc,
      mul_comm (Kraus.evalWord (C y₀) w r₀ c₀)⁻¹, mul_assoc, mul_inv_cancel₀ hrc₀, mul_one] using
      hscal
  have hMdet : Tendsto (fun n ↦ (Mmat n).det) atTop (𝓝 1) := by
    simpa only [Function.comp_def, id_eq, Matrix.det_one] using
      continuous_id.matrix_det.continuousAt.tendsto.comp hM_tend
  have hMinv_tend : Tendsto (fun n ↦ (Mmat n)⁻¹) atTop (𝓝 1) := by
    simpa only [Matrix.inv_def, Ring.inverse_eq_inv', Function.comp_def, id_eq, inv_one,
      Matrix.adjugate_one, one_smul] using
      (hMdet.inv₀ one_ne_zero).smul
        (continuous_id.matrix_adjugate.continuousAt.tendsto.comp hM_tend)
  have hprod_tend : Tendsto (fun n ↦ (Mmat n)⁻¹ * Ymat n) atTop (𝓝 Llim) := by
    have h := tendsto_matrix_mul hMinv_tend hY_tend; rwa [Matrix.one_mul] at h
  refine tendsto_pi_nhds.mpr fun p ↦ tendsto_pi_nhds.mpr fun q ↦ ?_
  refine (tendsto_matrix_entry hprod_tend p q).congr' ?_
  filter_upwards [hMdet.eventually_ne one_ne_zero] with n hMdetn
  have hMmul := Matrix.nonsing_inv_mul (Mmat n) (isUnit_iff_ne_zero.mpr hMdetn)
  simp only [Matrix.mul_apply, hsys n]
  rw [show ∑ r', (Mmat n)⁻¹ p r' * ∑ q', Mmat n r' q' *
        regaugeMultiBlockLSymbols (G n) (actionLMatrix WF (VA n) (WA n)) a₀ b₀ x₀ y₀ q' q =
      ∑ q', (∑ r', (Mmat n)⁻¹ p r' * Mmat n r' q') *
        regaugeMultiBlockLSymbols (G n) (actionLMatrix WF (VA n) (WA n)) a₀ b₀ x₀ y₀ q' q by
    simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm]
  rw [Finset.sum_eq_single p]
  · have h := congrFun (congrFun hMmul p) p
    simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h; rw [h, one_mul]
  · intro q' _ hq'
    have h := congrFun (congrFun hMmul p) q'
    simp only [Matrix.mul_apply, Matrix.one_apply_ne (Ne.symm hq')] at h; rw [h, zero_mul]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- **Multi-block `actionLMatrix` sequence stability under a uniform spectral gap:**
combines bijective domain-wall limit matching, ground-space multiplicity and phase locking, and
multi-block regauged sequence convergence for a uniformly gapped convergent sequence of multi-block
ground spaces. -/
theorem exists_perm_regauged_tendsto_multiBlockActionLMatrix_of_uniform_gap
    {r s d : ℕ} {χ : Fin r → ℕ} {D₀ k E : Fin s → ℕ}
    (hχ : ∀ a, 0 < χ a) (hD₀ : ∀ y, 0 < D₀ y) (hk : ∀ x, 0 < k x)
    {Nf : Fin r → Fin r → Fin r → ℕ} {M₀ M' : Fin r → Fin s → Fin s → ℕ}
    {O : ∀ a : Fin r, MPOTensor d (χ a)}
    (VF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (hF : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2))
    {h : ℕ → MPOTensor.ChainOperator d 2} {h₀ : MPOTensor.ChainOperator d 2}
    (hHerm : ∀ n, (h n).IsHermitian) (hHerm₀ : h₀.IsHermitian)
    (hLim : Tendsto h atTop (𝓝 h₀))
    {Δ : ℝ} (hΔ : 0 < Δ)
    (hGap : ∀ n (N : ℕ) (_hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩; ∃ E' : ℝ,
      IsGapped (Interaction.translationInvariant N (h n)).hamiltonian E' Δ)
    {A₀ : ∀ y : Fin s, MPSTensor d (D₀ y)}
    (hA₀Norm : ∀ y, Kraus.IsNormal (A₀ y)) (hA₀U : ∀ y, Kraus.IsUnital (A₀ y))
    (hA₀Sep : BlocksNotGaugePhaseEquiv A₀) (hA₀GS : IsMultiBlockGroundSpace h₀ A₀)
    {VA₀ : ∀ a y z, Fin (M₀ a y z) → Matrix (Fin (D₀ z)) (Fin (χ a * D₀ y)) ℂ}
    {WA₀ : ∀ a y z, Fin (M₀ a y z) → Matrix (Fin (χ a * D₀ y)) (Fin (D₀ z)) ℂ}
    (hActA₀ : ∀ a y, IsBiorthogonalDecomposition (actTensor (O a) (A₀ y))
      (fun q : (z : Fin s) × Fin (M₀ a y z) ↦ A₀ q.1)
      (fun q ↦ VA₀ a y q.1 q.2) (fun q ↦ WA₀ a y q.1 q.2))
    {B : ℕ → ∀ x : Fin s, MPSTensor d (k x)}
    (hBNorm : ∀ n x, Kraus.IsNormal (B n x)) (hBU : ∀ n x, Kraus.IsUnital (B n x))
    (hBSep : ∀ n, BlocksNotGaugePhaseEquiv (B n))
    (hBGS : ∀ n, IsMultiBlockGroundSpace (h n) (B n))
    {VA : ℕ → ∀ a x y, Fin (M' a x y) → Matrix (Fin (k y)) (Fin (χ a * k x)) ℂ}
    {WA : ℕ → ∀ a x y, Fin (M' a x y) → Matrix (Fin (χ a * k x)) (Fin (k y)) ℂ}
    (hActB : ∀ n a x, IsBiorthogonalDecomposition (actTensor (O a) (B n x))
      (fun q : (y : Fin s) × Fin (M' a x y) ↦ B n q.1)
      (fun q ↦ VA n a x q.1 q.2) (fun q ↦ WA n a x q.1 q.2))
    {σs : ℕ → ∀ x : Fin s, Matrix (Fin (k x)) (Fin (k x)) ℂ}
    (hσFix : ∀ n x, Kraus.adjointMap (B n x) (σs n x) = σs n x)
    (hσTr : ∀ n x, (σs n x).trace = 1)
    {b : ∀ x : Fin s, MPSTensor d (k x)}
    {τ : ∀ x : Fin s, Matrix (Fin (k x)) (Fin (k x)) ℂ}
    (hbLim : ∀ x, Tendsto (fun n ↦ B n x) atTop (𝓝 (b x)))
    (hτLim : ∀ x, Tendsto (fun n ↦ σs n x) atTop (𝓝 (τ x)))
    (hτPSD : ∀ x, (τ x).PosSemidef)
    {K : ∀ x : Fin s, Matrix (Fin (k x)) (Fin (E x)) ℂ}
    (hK : ∀ x, (K x).IsIsometry) (hSupport : ∀ x, K x * (K x)ᴴ = (hτPSD x).supportProj)
    {C : ∀ x : Fin s, MPSTensor d (E x)} (hC : ∀ x i, C x i = (K x)ᴴ * b x i * K x)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hSpecB : ∀ n x, ∀ z ∈ spectrum ℂ (Kraus.mapLM (B n x)), z ≠ 1 → ‖z‖ ≤ q) :
    ∃ (σ : Equiv.Perm (Fin s)) (hM : M' = permuteMultiplicity σ M₀)
      (G : ℕ → ∀ a x y, GL (Fin (M' a x y)) ℂ),
      Tendsto (fun n ↦ hM ▸ regaugeMultiBlockLSymbols (G n) (actionLMatrix WF (VA n) (WA n)))
        atTop (𝓝 (permuteMultiBlockLSymbols σ (actionLMatrix WF VA₀ WA₀))) := by
  have : ∀ x, NeZero (k x) := fun x ↦ ⟨(hk x).ne'⟩
  obtain ⟨hbProps, _⟩ := exists_limit_block_match_of_groundSpace hD₀ hk hHerm hHerm₀ hLim
    hA₀Norm hA₀U hA₀Sep hA₀GS hBNorm hBU hBGS hσFix hσTr hbLim hτLim hτPSD hK hSupport hC
    hq0 hq1 hSpecB
  obtain ⟨σ, hdim, ω, U, hω, hRel⟩ := injective_limit_block_matching_of_uniform_gap hD₀ hk
    hHerm hHerm₀ hLim hΔ hGap hA₀Norm hA₀U hA₀Sep hA₀GS hBNorm hBU hBSep hBGS hσFix hσTr
    hbLim hτLim hτPSD hK hSupport hC hq0 hq1 hSpecB
  have hbGS : ∀ x (N : ℕ), 2 ≤ N → mpvState (b x) N ∈ (blockPeriodicMpvMapES A₀ N).range := by
    intro x N hN
    have : NeZero N := ⟨by omega⟩
    obtain ⟨E₀, hE₀Spec, hE₀Min, hE₀Range⟩ := hA₀GS N hN
    choose En _ hEnMin hEnRange using fun n ↦ hBGS n N hN
    have hmpvLim : Tendsto (fun n ↦ mpvState (B n x) N) atTop (𝓝 (mpvState (b x) N)) := by
      have hcont : Continuous (fun T : MPSTensor d (k x) ↦ mpvState T N) :=
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun s₀ ↦
          continuous_id.matrix_trace.comp (by
            have heval : ∀ l : List (Fin d),
                Continuous (fun T : MPSTensor d (k x) ↦ Kraus.evalWord T l) := fun l ↦ by
              induction l with
              | nil => simpa only [Kraus.evalWord_nil] using continuous_const
              | cons a tl ih =>
                exact (continuous_apply a).mul ih
            exact heval (List.ofFn s₀)))
      exact hcont.continuousAt.tendsto.comp (hbLim x)
    have hker := TNLean.MPS.HermitianGroundLineLimit.mem_groundSpace_of_tendsto_isHermitian
      ((Interaction.continuous_hamiltonian_translationInvariant 2 N).continuousAt.tendsto.comp hLim)
      (fun n ↦ Interaction.isHermitian_hamiltonian
        (Interaction.isHermitian_translationInvariant_term (hHerm n)))
      (Interaction.isHermitian_hamiltonian
        (Interaction.isHermitian_translationInvariant_term hHerm₀))
      hEnMin hE₀Spec hE₀Min hmpvLim fun n ↦ by
        have hmem : mpvState (B n x) N ∈ ManyBody.groundSpace
            (Interaction.translationInvariant N (h n)).hamiltonian (En n) := by
          rw [hEnRange n]; refine ⟨EuclideanSpace.single x 1, ?_⟩
          apply PiLp.ext; intro s₀; change (blockPeriodicMpvMapES (B n) N _) s₀ = _
          rw [blockPeriodicMpvMapES_apply]; simp [EuclideanSpace.single, PiLp.single_apply]
        rw [LinearMap.mem_ker, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
          Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, sub_eq_zero]
        exact ManyBody.mem_groundSpace_iff.mp hmem
    rw [← hE₀Range, ManyBody.mem_groundSpace_iff]
    rw [LinearMap.mem_ker, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, sub_eq_zero] at hker
    exact hker
  have hActb : ∀ a x (N : ℕ), 2 ≤ N →
      mpo (O a) N *ᵥ (fun s₀ : Fin N → Fin d ↦ mpv (b x) s₀) =
        ∑ u : Fin s, (M' a x u : ℂ) • fun s₀ ↦ mpv (b u) s₀ := by
    intro a x N hN; ext s₀
    have hL : Tendsto (fun n ↦ (mpo (O a) N *ᵥ fun t ↦ mpv (B n x) t) s₀) atTop
        (𝓝 ((mpo (O a) N *ᵥ fun t ↦ mpv (b x) t) s₀)) := by
      simp only [Matrix.mulVec, dotProduct]
      exact tendsto_finsetSum _ fun t _ ↦
        tendsto_const_nhds.mul (tendsto_matrix_trace (tendsto_evalWord (hbLim x) (List.ofFn t)))
    have hR : Tendsto (fun n ↦ (∑ u : Fin s, (M' a x u : ℂ) • fun t ↦ mpv (B n u) t) s₀) atTop
        (𝓝 ((∑ u : Fin s, (M' a x u : ℂ) • fun t ↦ mpv (b u) t) s₀)) := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact tendsto_finsetSum _ fun u _ ↦
        tendsto_const_nhds.mul (tendsto_matrix_trace (tendsto_evalWord (hbLim u) (List.ofFn s₀)))
    exact tendsto_nhds_unique
      (hL.congr fun n ↦ congrFun (mpo_mulVec_mpv_of_exact_action (hActB n) a x (by omega)) s₀) hR
  have hbSplit : ∀ x, Tendsto (fun N ↦ ‖mpvState (b x) N - mpvState (C x) N‖) atTop (𝓝 0) :=
    fun x ↦ by
      obtain ⟨_, _, _, hbU, hτFix, hτTr, hbDim, hbSpec⟩ := hbProps x
      exact tendsto_norm_mpvState_sub_compression_zero hbU hbDim hq0 hq1 hbSpec (hτPSD x) hτTr
        hτFix (hK x) (hSupport x) (hC x)
  obtain ⟨hM, hPhaseLock⟩ := multiplicity_eq_and_phase_locked_of_groundSpace_limit hD₀
    hA₀Norm hA₀U hA₀Sep (fun a y N hN ↦ mpo_mulVec_mpv_of_exact_action hActA₀ a y (by omega))
    hbGS hActb hbSplit σ hdim ω U hω hRel
  have hFinal : ∀ {M'' : Fin r → Fin s → Fin s → ℕ} (hM'' : M'' = permuteMultiplicity σ M₀)
      (VA'' : ℕ → ∀ a x y, Fin (M'' a x y) → Matrix (Fin (k y)) (Fin (χ a * k x)) ℂ)
      (WA'' : ℕ → ∀ a x y, Fin (M'' a x y) → Matrix (Fin (χ a * k x)) (Fin (k y)) ℂ),
      (∀ n a x, IsBiorthogonalDecomposition (actTensor (O a) (B n x))
        (fun q : (y : Fin s) × Fin (M'' a x y) ↦ B n q.1)
        (fun q ↦ VA'' n a x q.1 q.2) (fun q ↦ WA'' n a x q.1 q.2)) →
      ∃ G : ℕ → ∀ a x y, GL (Fin (M'' a x y)) ℂ,
        Tendsto (fun n ↦ hM'' ▸ regaugeMultiBlockLSymbols (G n)
            (actionLMatrix WF (VA'' n) (WA'' n)))
          atTop (𝓝 (permuteMultiBlockLSymbols σ (actionLMatrix WF VA₀ WA₀))) := by
    rintro _ rfl VA'' WA'' hAct''
    exact exists_regauged_tendsto_multiBlockActionLMatrix hχ hD₀ hk VF WF hF hA₀Sep
      hActA₀ σ hbLim hBNorm hBU hBSep hAct'' (fun x ↦ (hbProps x).2.2.2.1)
      (fun x ↦ (hbProps x).2.2.2.2.2.2.1) hq0 hq1 (fun x ↦ (hbProps x).2.2.2.2.2.2.2)
      hσTr hσFix hτPSD (fun x ↦ (hbProps x).2.2.2.2.2.1) (fun x ↦ (hbProps x).2.2.2.2.1)
      hτLim hK hSupport hC hdim ω U hω hRel hPhaseLock
  obtain ⟨G, hG⟩ := hFinal hM VA WA hActB
  exact ⟨σ, hM, G, hG⟩

end MPSTensor.MPOSymmetry
