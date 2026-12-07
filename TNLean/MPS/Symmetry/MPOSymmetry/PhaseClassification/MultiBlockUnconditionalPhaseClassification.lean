/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.MultiBlockPointwisePhaseInvariance
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.MultiBlockDualGaugeReduction

/-!
# Unconditional multi-block varying-bond fixed-`F` phase classification

Combines multi-block local Ocneanu rigidity on `MultiBlockHaarCoupledPentagonLocus F`
(`FusionMultiBlockOcneanuRigidity`), varying-bond permuted-regauged subsequence invariance
(`MultiBlockPointwisePhaseInvariance`), isometric multi-block endpoint embeddings
(`MultiBlockFusionEndpointEmbedding`), the three-stage canonical parent path on
`JointMixedPhysical` (`MultiBlockMixedCanonicalParentPath`), and unitary dual-gauge reduction
(`MultiBlockDualGaugeReduction`) into the complete bidirectional fixed-`F` multi-block phase
classification theorem for arbitrary `s ≥ 1`:

1. **Multi-block fixed-`F` phase equivalence**
   (`IsSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF`) and right-endpoint block-permutation
   transport (`of_reindex_right`).
2. **Embedded varying-bond multi-block invariance**
   (`MultiBlockFusionPointwiseNormalMPSGroundPath`): necessity from a single Haar-cointegral,
   unitarizable, or unitary endpoint for fixed `F`.
3. **Unconditional varying-bond fixed-`F` necessity** on
   `IsSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF` (`actionLMatrixPermGaugeEquiv_of_*` and
   `unitaryActionLMatrixPermGaugeEquiv_of_isFusionRing_isUnitary`).
4. **Constructive fixed-`F` sufficiency** from `DualBlockEndpointGaugeData`
   (`isSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF_of_dualBlockGauge`) and from
   `UnitaryActionLMatrixPermGaugeEquiv` with joint scalar physical Gram and unit-channel cap data
   (`isSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF_of_unitaryPermGauge`).
5. **Complete bidirectional (`↔`) fixed-`F` varying-bond phase classification** for arbitrary
   fusion rings `MPOTensor.IsFusionRing Nf e dual` and arbitrary `s ≥ 1`
   (`isSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF_iff_unitaryActionLMatrixPermGaugeEquiv`
   and `isSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF_iff_actionLMatrixPermGaugeEquiv`).

**Scope restriction (multi-block Haar/unitarizable endpoints, exact-MPS interior paths, and scalar
physical Gram in sufficiency):** Necessity applies to varying-bond pointwise-normal exact-MPS ground
paths whose `t = 0` endpoint carries `HasMultiBlockHaarCointegral` (automatically discharged for any
unitarizable fusion-ring action with identity unit channel); sufficiency constructs the three-stage
mixed-endpoint canonical parent path under joint scalar physical Gram and normalized dual/unit/cap
data. Non-Haar coupled-pentagon solutions (witnessed by `MultiBlockNonHaarYangLeeCounterexample`)
and beyond-MPS gapped Hamiltonian necessity remain open. See
`docs/paper-gaps/glm23_mpo_symmetric_mps_scope.tex`.

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, §§3 & 5 (`defphase`, lines 517–605,
1240–1331, and 1551–1777).
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

noncomputable section

open ManyBody ManyBody.Interaction MPOTensor MPSTensor MPTensor
open scoped BigOperators Matrix ComplexOrder MatrixOrder

namespace MPSTensor.MPOSymmetry

/-! ### Multi-block fixed-`F` phase equivalence and isometric transport -/

section PhaseEquivalenceAndTransport

/-- **Multi-block fixed-`F` varying-bond pointwise exact-MPS phase equivalence:**
two `s`-block MPS families `A₀, A₁` with endpoint MPO fusion families `(O₀, WF₀)` and `(O₁, WF₁)`
lie in the same fixed-`F` phase if there exists a common physical dimension `d`, a common fusing
MPO family `(O, VF, WF)` satisfying `SatisfiesFusionSynthesisFMove WF F`, isometric multi-block
endpoint embeddings `E₀, E₁`, and a `FusionMPOSymmetricGappedPath O` joining the literal canonical
two-site parent interactions of `toTensorFromBlocks 1 (rotatePhysical E₀ (A₀ ·))` and
`toTensorFromBlocks 1 (rotatePhysical E₁ (A₁ ·))` that admits a
`MultiBlockFusionPointwiseNormalMPSGroundPath s`.
Source: GLM23, `arXiv:2203.12563v3`, §5 (`defphase`, lines 1240–1331, 1551–1777). -/
def IsSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF {r s d₀ d₁ : ℕ} {D₀ D₁ : Fin s → ℕ}
    {χ₀ χ₁ : Fin r → ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    (F : FusionFSymbols Nf)
    (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x))
    (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x))
    (O₀ : ∀ a : Fin r, MPOTensor d₀ (χ₀ a))
    (O₁ : ∀ a : Fin r, MPOTensor d₁ (χ₁ a))
    (WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
    (WF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ) :
    Prop :=
  ∃ (d : ℕ) (χ : Fin r → ℕ) (_ : ∀ a, 0 < χ a) (O : ∀ a : Fin r, MPOTensor d (χ a))
    (VF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ),
    (∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2)) ∧
    SatisfiesFusionSynthesisFMove WF F ∧
    ∃ (E₀ : Matrix (Fin d) (Fin d₀) ℂ) (E₁ : Matrix (Fin d) (Fin d₁) ℂ),
      Nonempty (MultiBlockFusionEndpointEmbedding A₀ O₀ WF₀ O WF E₀) ∧
      Nonempty (MultiBlockFusionEndpointEmbedding A₁ O₁ WF₁ O WF E₁) ∧
      ∃ P : FusionMPOSymmetricGappedPath O
          (LinearMap.toMatrix' (parentInteraction (toTensorFromBlocks (μ := fun _ ↦ 1)
            (fun x ↦ rotatePhysical E₀ (A₀ x))) 2))
          (LinearMap.toMatrix' (parentInteraction (toTensorFromBlocks (μ := fun _ ↦ 1)
            (fun x ↦ rotatePhysical E₁ (A₁ x))) 2)),
        Nonempty (MultiBlockFusionPointwiseNormalMPSGroundPath s P)

/-- Reindexing the blocks of the right endpoint by any `σ : Equiv.Perm (Fin s)` preserves
`IsSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF`. -/
theorem IsSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF.of_reindex_right
    {r s d₀ d₁ : ℕ} {D₀ D₁ : Fin s → ℕ} {χ₀ χ₁ : Fin r → ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    {F : FusionFSymbols Nf}
    {A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)} {A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x)}
    {O₀ : ∀ a : Fin r, MPOTensor d₀ (χ₀ a)} {O₁ : ∀ a : Fin r, MPOTensor d₁ (χ₁ a)}
    {WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ}
    {WF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ}
    (σ : Equiv.Perm (Fin s))
    (h : IsSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF F A₀ (fun x ↦ A₁ (σ x))
      O₀ O₁ WF₀ WF₁) :
    IsSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF F A₀ A₁ O₀ O₁ WF₀ WF₁ := by
  rcases h with ⟨d, χ, hχ, O, VF, WF, hF, hFmove, E₀, E₁, ⟨emb₀⟩, ⟨emb₁⟩, P, hQ⟩
  have hPar : LinearMap.toMatrix' (parentInteraction (toTensorFromBlocks (μ := fun _ ↦ 1)
        (fun x ↦ rotatePhysical E₁ (A₁ (σ x)))) 2) =
      LinearMap.toMatrix' (parentInteraction (toTensorFromBlocks (μ := fun _ ↦ 1)
        (fun x ↦ rotatePhysical E₁ (A₁ x))) 2) :=
    congrArg LinearMap.toMatrix'
      (parentInteraction_toTensorFromBlocks_reindexBlocks (fun x ↦ rotatePhysical E₁ (A₁ x)) σ)
  have hTrans : ∀ {h₀ h₁ h₁' : MPOTensor.ChainOperator d 2} (hh : h₁ = h₁')
      (P₀ : FusionMPOSymmetricGappedPath O h₀ h₁),
      Nonempty (MultiBlockFusionPointwiseNormalMPSGroundPath s P₀) →
      Nonempty (MultiBlockFusionPointwiseNormalMPSGroundPath s (hh ▸ P₀)) := by
    rintro _ _ _ rfl _ h'; exact h'
  exact ⟨d, χ, hχ, O, VF, WF, hF, hFmove, E₀, E₁, ⟨emb₀⟩,
    ⟨multiBlockFusionEndpointEmbedding_reindexBlocks σ emb₁⟩, hPar ▸ P, hTrans hPar P hQ⟩

private theorem mb_rotatePhysical_leftInv {d₀ d D : ℕ} {E : Matrix (Fin d) (Fin d₀) ℂ}
    (hIso : Eᴴ * E = 1) (B : MPSTensor d₀ D) (j : Fin d₀) :
    B j = ∑ i : Fin d, star (E i j) • rotatePhysical E B i := by
  simp only [rotatePhysical_apply, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
  have hcol : ∀ k : Fin d₀, ∑ i : Fin d, star (E i j) * E i k = if j = k then 1 else 0 := fun k ↦ by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
      congrFun (congrFun hIso j) k
  simp only [← Finset.sum_smul, hcol, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private theorem mb_isNormal_rotatePhysical_isometry {d₀ d D : ℕ} {A : MPSTensor d₀ D}
    {E : Matrix (Fin d) (Fin d₀) ℂ} (hIso : Eᴴ * E = 1) (hA : Kraus.IsNormal A) :
    Kraus.IsNormal (rotatePhysical E A) := by
  obtain ⟨L, hL, hInj⟩ := hA; refine ⟨L, hL, ?_⟩
  have hGen : ∀ (k : ℕ) (σ : Fin k → Fin d₀),
      Kraus.evalWord A (List.ofFn σ) ∈ Kraus.wordSpan (rotatePhysical E A) k := fun k ↦ by
    induction k with
    | zero => intro _; exact Submodule.subset_span ⟨Fin.elim0, by simp⟩
    | succ k ih =>
      intro σ; rw [List.ofFn_succ, Kraus.evalWord_cons, mb_rotatePhysical_leftInv hIso A (σ 0),
        Matrix.sum_mul]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [Matrix.smul_mul]; refine Submodule.smul_mem _ _ ?_
      have hMul : ∀ Z ∈ Kraus.wordSpan (rotatePhysical E A) k,
          rotatePhysical E A i * Z ∈ Kraus.wordSpan (rotatePhysical E A) (k + 1) := by
        intro Z hZ; induction hZ using Submodule.span_induction with
        | mem _ hY =>
          obtain ⟨τ, rfl⟩ := hY
          exact Submodule.subset_span
            ⟨Fin.cons i τ, by simp [List.ofFn_succ, Kraus.evalWord_cons]⟩
        | zero => simp
        | add _ _ _ _ h₁ h₂ => rw [Matrix.mul_add]; exact Submodule.add_mem _ h₁ h₂
        | smul _ _ _ h₁ => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ _ h₁
      exact hMul _ (ih (fun j ↦ σ j.succ))
  rw [Kraus.IsNBlkInjective] at hInj ⊢
  exact eq_top_iff.mpr
    (hInj.symm.le.trans (Submodule.span_le.mpr (by rintro _ ⟨σ, rfl⟩; exact hGen L σ)))

private theorem mb_blocksNotGaugePhaseEquiv_isometry {s d₀ d : ℕ} {D : Fin s → ℕ}
    {A : ∀ x : Fin s, MPSTensor d₀ (D x)} {E : Matrix (Fin d) (Fin d₀) ℂ}
    (hIso : Eᴴ * E = 1) (hSep : BlocksNotGaugePhaseEquiv A) :
    BlocksNotGaugePhaseEquiv (fun x ↦ rotatePhysical E (A x)) :=
  fun x y hxy hdim hgp ↦ hSep x y hxy hdim (by
    rcases hgp with ⟨X, c, hc, hX⟩
    dsimp only at hX
    have hcast : ∀ {D₁ D₂ : ℕ} (hd : D₁ = D₂) (B : MPSTensor d₀ D₁) (i : Fin d),
        rotatePhysical E (cast (congrArg (MPSTensor d₀) hd) B) i =
          cast (congrArg (MPSTensor d) hd) (rotatePhysical E B) i := by rintro _ _ rfl _ _; rfl
    refine ⟨X, c, hc, fun j ↦ ?_⟩
    rw [mb_rotatePhysical_leftInv hIso (A y) j,
      mb_rotatePhysical_leftInv hIso (cast (congrArg (MPSTensor d₀) hdim) (A x)) j,
      Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, hcast hdim (A x) i, hX i, smul_comm])

end PhaseEquivalenceAndTransport

/-! ### Embedded varying-bond multi-block invariance and fixed-`F` necessity -/

section EmbeddedInvarianceAndNecessity

namespace MultiBlockFusionPointwiseNormalMPSGroundPath

variable {r s d₀ d₁ d : ℕ} {D₀ D₁ : Fin s → ℕ} {χ₀ χ₁ χ : Fin r → ℕ}
  (hχ : ∀ a, 0 < χ a) (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x)
  {Nf : Fin r → Fin r → Fin r → ℕ} {M₀ M₁ : Fin r → Fin s → Fin s → ℕ}
  {A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)} {A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x)}
  {O₀ : ∀ a : Fin r, MPOTensor d₀ (χ₀ a)} {O₁ : ∀ a : Fin r, MPOTensor d₁ (χ₁ a)}
  {WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ}
  {WF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ}
  {O : ∀ a : Fin r, MPOTensor d (χ a)}
  (VF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
  (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
  (hF : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
    (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O q.1)
    (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2))
  {E₀ : Matrix (Fin d) (Fin d₀) ℂ} {E₁ : Matrix (Fin d) (Fin d₁) ℂ}
  (emb₀ : MultiBlockFusionEndpointEmbedding A₀ O₀ WF₀ O WF E₀)
  (emb₁ : MultiBlockFusionEndpointEmbedding A₁ O₁ WF₁ O WF E₁)
  {h₀ h₁ : MPOTensor.ChainOperator d 2} {P : FusionMPOSymmetricGappedPath O h₀ h₁}
  (Q : MultiBlockFusionPointwiseNormalMPSGroundPath s P)
  (hA₀Norm : ∀ x, Kraus.IsNormal (A₀ x)) (hA₁Norm : ∀ x, Kraus.IsNormal (A₁ x))
  (hA₀Sep : BlocksNotGaugePhaseEquiv A₀) (hA₁Sep : BlocksNotGaugePhaseEquiv A₁)
  (hEnd₀ : IsMultiBlockGroundSpace h₀ (fun x ↦ rotatePhysical E₀ (A₀ x)))
  (hEnd₁ : IsMultiBlockGroundSpace h₁ (fun x ↦ rotatePhysical E₁ (A₁ x)))
  {VA₀ : ∀ a x y, Fin (M₀ a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ}
  {WA₀ : ∀ a x y, Fin (M₀ a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ}
  {VA₁ : ∀ a x y, Fin (M₁ a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ}
  {WA₁ : ∀ a x y, Fin (M₁ a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ}
  (hAct₀ : ∀ a x, IsBiorthogonalDecomposition (actTensor (O₀ a) (A₀ x))
    (fun q : (y : Fin s) × Fin (M₀ a x y) ↦ A₀ q.1)
    (fun q ↦ VA₀ a x q.1 q.2) (fun q ↦ WA₀ a x q.1 q.2))
  (hAct₁ : ∀ a x, IsBiorthogonalDecomposition (actTensor (O₁ a) (A₁ x))
    (fun q : (y : Fin s) × Fin (M₁ a x y) ↦ A₁ q.1)
    (fun q ↦ VA₁ a x q.1 q.2) (fun q ↦ WA₁ a x q.1 q.2))

include hχ hD₀ hD₁ VF hF emb₀ emb₁ Q hA₀Norm hA₁Norm hA₀Sep hA₁Sep hEnd₀ hEnd₁ hAct₀ hAct₁

/-- **Embedded multi-block varying-bond phase invariance from ONE Haar-cointegral endpoint
(fixed `F`).** -/
theorem actionLMatrixPermGaugeEquiv_embedded_endpoints_of_hasMultiBlockHaarCointegral
    {F : FusionFSymbols Nf} (hFmove : SatisfiesFusionSynthesisFMove WF F)
    (hHaar₀ : HasMultiBlockHaarCointegral (actionLMatrix WF₀ VA₀ WA₀)) :
    ActionLMatrixPermGaugeEquiv WF₀ VA₀ WA₀ WF₁ VA₁ WA₁ := by
  obtain ⟨VA₀', WA₀', hAct₀', hL₀'⟩ := emb₀.exists_exact_action_lMatrix_eq hAct₀
  obtain ⟨VA₁', WA₁', hAct₁', hL₁'⟩ := emb₁.exists_exact_action_lMatrix_eq hAct₁
  have hEq := Q.actionLMatrixPermGaugeEquiv_endpoints_of_hasMultiBlockHaarCointegral hχ hD₀ hD₁
    VF WF hF (fun x ↦ mb_isNormal_rotatePhysical_isometry emb₀.isometry (hA₀Norm x))
    (fun x ↦ mb_isNormal_rotatePhysical_isometry emb₁.isometry (hA₁Norm x))
    (mb_blocksNotGaugePhaseEquiv_isometry emb₀.isometry hA₀Sep)
    (mb_blocksNotGaugePhaseEquiv_isometry emb₁.isometry hA₁Sep)
    hEnd₀ hEnd₁ hAct₀' hAct₁' hFmove (hL₀'.symm ▸ hHaar₀)
  have hL := (multiBlockLSymbolPermGaugeEquiv_iff_actionLMatrixPermGaugeEquiv ..).mpr hEq
  rw [hL₀', hL₁'] at hL
  exact (multiBlockLSymbolPermGaugeEquiv_iff_actionLMatrixPermGaugeEquiv ..).mp hL

/-- **Embedded multi-block varying-bond phase invariance for fusion rings from ONE unitarizable
endpoint (fixed `F`).** -/
theorem actionLMatrixPermGaugeEquiv_embedded_endpoints_of_isFusionRing_unitarizable
    {e : Fin r} {dual : Fin r → Fin r} (hN : MPOTensor.IsFusionRing Nf e dual)
    (hMe₀ : ∀ x y : Fin s, M₀ e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} (hFmove : SatisfiesFusionSynthesisFMove WF F)
    (hUnit₀ : IsUnitarizableMultiBlockLSymbol (actionLMatrix WF₀ VA₀ WA₀)) :
    ActionLMatrixPermGaugeEquiv WF₀ VA₀ WA₀ WF₁ VA₁ WA₁ := by
  obtain ⟨VA₀', WA₀', hAct₀', hL₀'⟩ := emb₀.exists_exact_action_lMatrix_eq hAct₀
  obtain ⟨VA₁', WA₁', hAct₁', hL₁'⟩ := emb₁.exists_exact_action_lMatrix_eq hAct₁
  have hEq := Q.actionLMatrixPermGaugeEquiv_endpoints_of_isFusionRing_unitarizable hχ hD₀ hD₁
    VF WF hF (fun x ↦ mb_isNormal_rotatePhysical_isometry emb₀.isometry (hA₀Norm x))
    (fun x ↦ mb_isNormal_rotatePhysical_isometry emb₁.isometry (hA₁Norm x))
    (mb_blocksNotGaugePhaseEquiv_isometry emb₀.isometry hA₀Sep)
    (mb_blocksNotGaugePhaseEquiv_isometry emb₁.isometry hA₁Sep)
    hEnd₀ hEnd₁ hAct₀' hAct₁' hN hMe₀ hFmove (hL₀'.symm ▸ hUnit₀)
  have hL := (multiBlockLSymbolPermGaugeEquiv_iff_actionLMatrixPermGaugeEquiv ..).mpr hEq
  rw [hL₀', hL₁'] at hL
  exact (multiBlockLSymbolPermGaugeEquiv_iff_actionLMatrixPermGaugeEquiv ..).mp hL

/-- **Embedded multi-block varying-bond unitary gauge necessity for fusion rings (fixed `F`)**
between unitary endpoint `actionLMatrix` families. -/
theorem unitaryActionLMatrixPermGaugeEquiv_embedded_endpoints_of_isFusionRing_isUnitary
    {e : Fin r} {dual : Fin r → Fin r} (hN : MPOTensor.IsFusionRing Nf e dual)
    (hMe₀ : ∀ x y : Fin s, M₀ e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} (hFmove : SatisfiesFusionSynthesisFMove WF F)
    (hU₀ : IsUnitaryMultiBlockLSymbol (actionLMatrix WF₀ VA₀ WA₀))
    (hU₁ : IsUnitaryMultiBlockLSymbol (actionLMatrix WF₁ VA₁ WA₁)) :
    UnitaryActionLMatrixPermGaugeEquiv WF₀ VA₀ WA₀ WF₁ VA₁ WA₁ := by
  obtain ⟨VA₀', WA₀', hAct₀', hL₀'⟩ := emb₀.exists_exact_action_lMatrix_eq hAct₀
  obtain ⟨VA₁', WA₁', hAct₁', hL₁'⟩ := emb₁.exists_exact_action_lMatrix_eq hAct₁
  have hEq := Q.unitaryActionLMatrixPermGaugeEquiv_endpoints_of_isFusionRing_isUnitary hχ hD₀ hD₁
    VF WF hF (fun x ↦ mb_isNormal_rotatePhysical_isometry emb₀.isometry (hA₀Norm x))
    (fun x ↦ mb_isNormal_rotatePhysical_isometry emb₁.isometry (hA₁Norm x))
    (mb_blocksNotGaugePhaseEquiv_isometry emb₀.isometry hA₀Sep)
    (mb_blocksNotGaugePhaseEquiv_isometry emb₁.isometry hA₁Sep)
    hEnd₀ hEnd₁ hAct₀' hAct₁' hN hMe₀ hFmove (hL₀'.symm ▸ hU₀) (hL₁'.symm ▸ hU₁)
  have hL := (unitaryMultiBlockLSymbolPermGaugeEquiv_iff_unitaryActionLMatrixPermGaugeEquiv ..).mpr
    hEq
  rw [hL₀', hL₁'] at hL
  exact (unitaryMultiBlockLSymbolPermGaugeEquiv_iff_unitaryActionLMatrixPermGaugeEquiv ..).mp hL

end MultiBlockFusionPointwiseNormalMPSGroundPath

namespace IsSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF

variable {r s d₀ d₁ : ℕ} {D₀ D₁ : Fin s → ℕ} {χ₀ χ₁ : Fin r → ℕ}
  {Nf : Fin r → Fin r → Fin r → ℕ} {F : FusionFSymbols Nf} {M₀ M₁ : Fin r → Fin s → Fin s → ℕ}
  {A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)} {A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x)}
  {O₀ : ∀ a : Fin r, MPOTensor d₀ (χ₀ a)} {O₁ : ∀ a : Fin r, MPOTensor d₁ (χ₁ a)}
  {WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ}
  {WF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ}
  {VA₀ : ∀ a x y, Fin (M₀ a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ}
  {WA₀ : ∀ a x y, Fin (M₀ a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ}
  {VA₁ : ∀ a x y, Fin (M₁ a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ}
  {WA₁ : ∀ a x y, Fin (M₁ a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ}
  (hs : 0 < s) (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x)
  (hSpan₀ : WordTupleSpanTop A₀ 1) (hSpan₁ : WordTupleSpanTop A₁ 1)
  (hAct₀ : ∀ a x, IsBiorthogonalDecomposition (actTensor (O₀ a) (A₀ x))
    (fun q : (y : Fin s) × Fin (M₀ a x y) ↦ A₀ q.1)
    (fun q ↦ VA₀ a x q.1 q.2) (fun q ↦ WA₀ a x q.1 q.2))
  (hAct₁ : ∀ a x, IsBiorthogonalDecomposition (actTensor (O₁ a) (A₁ x))
    (fun q : (y : Fin s) × Fin (M₁ a x y) ↦ A₁ q.1)
    (fun q ↦ VA₁ a x q.1 q.2) (fun q ↦ WA₁ a x q.1 q.2))

include hs hD₀ hD₁ hSpan₀ hSpan₁ hAct₀ hAct₁

/-- **Unconditional fixed-`F` multi-block phase necessity from ONE Haar-cointegral endpoint.** -/
theorem actionLMatrixPermGaugeEquiv_of_hasMultiBlockHaarCointegral
    (hHaar₀ : HasMultiBlockHaarCointegral (actionLMatrix WF₀ VA₀ WA₀))
    (hPhase : IsSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF F A₀ A₁ O₀ O₁ WF₀ WF₁) :
    ActionLMatrixPermGaugeEquiv WF₀ VA₀ WA₀ WF₁ VA₁ WA₁ := by
  rcases hPhase with ⟨d, χ, hχ, O, VF, WF, hF, hFmove, E₀, E₁, ⟨emb₀⟩, ⟨emb₁⟩, P, ⟨Q⟩⟩
  exact Q.actionLMatrixPermGaugeEquiv_embedded_endpoints_of_hasMultiBlockHaarCointegral hχ hD₀ hD₁
    VF WF hF emb₀ emb₁ (fun x ↦ (hSpan₀.isInjective_one x).isNormal)
    (fun x ↦ (hSpan₁.isInjective_one x).isNormal)
    (blocksNotGaugePhaseEquiv_of_wordTupleSpanTop_one hD₀ hSpan₀)
    (blocksNotGaugePhaseEquiv_of_wordTupleSpanTop_one hD₁ hSpan₁)
    (isMultiBlockGroundSpace_parent_rotatePhysical_isometry hs hD₀ hSpan₀ emb₀.isometry)
    (isMultiBlockGroundSpace_parent_rotatePhysical_isometry hs hD₁ hSpan₁ emb₁.isometry)
    hAct₀ hAct₁ hFmove hHaar₀

/-- **Unconditional fixed-`F` multi-block phase necessity for fusion rings from ONE unitarizable
endpoint.** -/
theorem actionLMatrixPermGaugeEquiv_of_isFusionRing_unitarizable
    {e : Fin r} {dual : Fin r → Fin r} (hN : MPOTensor.IsFusionRing Nf e dual)
    (hMe₀ : ∀ x y : Fin s, M₀ e x y = if x = y then 1 else 0)
    (hUnit₀ : IsUnitarizableMultiBlockLSymbol (actionLMatrix WF₀ VA₀ WA₀))
    (hPhase : IsSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF F A₀ A₁ O₀ O₁ WF₀ WF₁) :
    ActionLMatrixPermGaugeEquiv WF₀ VA₀ WA₀ WF₁ VA₁ WA₁ := by
  rcases hPhase with ⟨d, χ, hχ, O, VF, WF, hF, hFmove, E₀, E₁, ⟨emb₀⟩, ⟨emb₁⟩, P, ⟨Q⟩⟩
  exact Q.actionLMatrixPermGaugeEquiv_embedded_endpoints_of_isFusionRing_unitarizable hχ hD₀ hD₁
    VF WF hF emb₀ emb₁ (fun x ↦ (hSpan₀.isInjective_one x).isNormal)
    (fun x ↦ (hSpan₁.isInjective_one x).isNormal)
    (blocksNotGaugePhaseEquiv_of_wordTupleSpanTop_one hD₀ hSpan₀)
    (blocksNotGaugePhaseEquiv_of_wordTupleSpanTop_one hD₁ hSpan₁)
    (isMultiBlockGroundSpace_parent_rotatePhysical_isometry hs hD₀ hSpan₀ emb₀.isometry)
    (isMultiBlockGroundSpace_parent_rotatePhysical_isometry hs hD₁ hSpan₁ emb₁.isometry)
    hAct₀ hAct₁ hN hMe₀ hFmove hUnit₀

/-- **Unconditional fixed-`F` multi-block unitary gauge necessity for fusion rings** between
unitary endpoint `actionLMatrix` families. -/
theorem unitaryActionLMatrixPermGaugeEquiv_of_isFusionRing_isUnitary
    {e : Fin r} {dual : Fin r → Fin r} (hN : MPOTensor.IsFusionRing Nf e dual)
    (hMe₀ : ∀ x y : Fin s, M₀ e x y = if x = y then 1 else 0)
    (hU₀ : IsUnitaryMultiBlockLSymbol (actionLMatrix WF₀ VA₀ WA₀))
    (hU₁ : IsUnitaryMultiBlockLSymbol (actionLMatrix WF₁ VA₁ WA₁))
    (hPhase : IsSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF F A₀ A₁ O₀ O₁ WF₀ WF₁) :
    UnitaryActionLMatrixPermGaugeEquiv WF₀ VA₀ WA₀ WF₁ VA₁ WA₁ := by
  rcases hPhase with ⟨d, χ, hχ, O, VF, WF, hF, hFmove, E₀, E₁, ⟨emb₀⟩, ⟨emb₁⟩, P, ⟨Q⟩⟩
  exact Q.unitaryActionLMatrixPermGaugeEquiv_embedded_endpoints_of_isFusionRing_isUnitary hχ hD₀ hD₁
    VF WF hF emb₀ emb₁ (fun x ↦ (hSpan₀.isInjective_one x).isNormal)
    (fun x ↦ (hSpan₁.isInjective_one x).isNormal)
    (blocksNotGaugePhaseEquiv_of_wordTupleSpanTop_one hD₀ hSpan₀)
    (blocksNotGaugePhaseEquiv_of_wordTupleSpanTop_one hD₁ hSpan₁)
    (isMultiBlockGroundSpace_parent_rotatePhysical_isometry hs hD₀ hSpan₀ emb₀.isometry)
    (isMultiBlockGroundSpace_parent_rotatePhysical_isometry hs hD₁ hSpan₁ emb₁.isometry)
    hAct₀ hAct₁ hN hMe₀ hFmove hU₀ hU₁

end IsSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF

end EmbeddedInvarianceAndNecessity

/-! ### Constructive fixed-`F` sufficiency and bidirectional classification -/

section MultiBlockSufficiencyAndClassification

/-- **Constructive multi-block fixed-`F` sufficiency from `DualBlockEndpointGaugeData`:**
given equal raw `actionLMatrix` families, `SatisfiesFusionSynthesisFMove`, and dual-channel
block-endpoint gauge data for a bijection `dual : Fin r → Fin r`, constructs
`IsSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF F` directly via `jointMixedMPO` and the
three-stage canonical parent path `jointMixedCanonicalParentAttachmentPath`.
Source: GLM23, `arXiv:2203.12563v3`, §5 (`defphase`, lines 1240–1331, 1582–1777). -/
theorem isSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF_of_dualBlockGauge
    {r s d₀ d₁ : ℕ} {D₀ D₁ : Fin s → ℕ} {χ₀ χ₁ : Fin r → ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {F : FusionFSymbols Nf} {M : Fin r → Fin s → Fin s → ℕ}
    (hs : 0 < s) (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x))
    (hSpan₀ : WordTupleSpanTop A₀ 1) (hSpan₁ : WordTupleSpanTop A₁ 1)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x) (hχ₀ : ∀ a, 0 < χ₀ a)
    (O₀ : ∀ a : Fin r, MPOTensor d₀ (χ₀ a)) (O₁ : ∀ a : Fin r, MPOTensor d₁ (χ₁ a))
    (VF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ c)) (Fin (χ₀ a * χ₀ b)) ℂ)
    (WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
    (VA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ)
    (WA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ)
    (VF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ c)) (Fin (χ₁ a * χ₁ b)) ℂ)
    (WF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ)
    (VA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ)
    (WA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ)
    (hF₀ : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O₀ a) (O₀ b))
      (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O₀ q.1)
      (fun q ↦ VF₀ a b q.1 q.2) (fun q ↦ WF₀ a b q.1 q.2))
    (hA₀ : ∀ a x, IsBiorthogonalDecomposition (actTensor (O₀ a) (A₀ x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A₀ q.1)
      (fun q ↦ VA₀ a x q.1 q.2) (fun q ↦ WA₀ a x q.1 q.2))
    (hF₁ : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O₁ a) (O₁ b))
      (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O₁ q.1)
      (fun q ↦ VF₁ a b q.1 q.2) (fun q ↦ WF₁ a b q.1 q.2))
    (hA₁ : ∀ a x, IsBiorthogonalDecomposition (actTensor (O₁ a) (A₁ x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A₁ q.1)
      (fun q ↦ VA₁ a x q.1 q.2) (fun q ↦ WA₁ a x q.1 q.2))
    (hFmove₀ : SatisfiesFusionSynthesisFMove WF₀ F)
    (hFmove₁ : SatisfiesFusionSynthesisFMove WF₁ F)
    (dual : Fin r → Fin r) (hdual : Function.Bijective dual)
    (hL : ∀ a b x y, actionLMatrix WF₀ VA₀ WA₀ a b x y = actionLMatrix WF₁ VA₁ WA₁ a b x y)
    (hg : ∀ a : Fin r, DualBlockEndpointGaugeData (O₀ a) (O₀ (dual a)) (O₁ a) (O₁ (dual a))
      (VA₀ a) (VA₀ (dual a)) (VA₁ a) (VA₁ (dual a))
      (WA₀ a) (WA₀ (dual a)) (WA₁ a) (WA₁ (dual a))) :
    IsSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF F A₀ A₁ O₀ O₁ WF₀ WF₁ :=
  ⟨jointMixedPhysicalDim d₀ d₁ D₀ D₁, fun a ↦ χ₀ a + χ₁ a,
    fun a ↦ Nat.add_pos_left (hχ₀ a) (χ₁ a),
    fun a ↦ jointMixedMPO (O₀ a) (O₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a),
    fun a b c μ ↦ mixedEndpointMPOFusionAnalysis (VF₀ a b c μ) (VF₁ a b c μ),
    fun a b c μ ↦ mixedEndpointMPOFusionSynthesis (WF₀ a b c μ) (WF₁ a b c μ),
    fun a b ↦ isBiorthogonalDecomposition_jointMixedMPO_fusion O₀ O₁ A₀ A₁
      VF₀ WF₀ VA₀ WA₀ VF₁ WF₁ VA₁ WA₁ hF₀ hA₀ hF₁ hA₁ hSpan₀ hSpan₁ hD₀ hD₁ a b (hL a b),
    satisfiesFusionSynthesisFMove_mixedEndpointMPOFusionSynthesis hFmove₀ hFmove₁,
    jointMixedPhysicalEmbeddingLeft d₀ d₁ D₀ D₁, jointMixedPhysicalEmbeddingRight d₀ d₁ D₀ D₁,
    ⟨multiBlockFusionEndpointEmbedding_jointMixedMPO_left A₀ O₀ O₁ WF₀ WF₁ VA₀ VA₁ WA₀ WA₁⟩,
    ⟨multiBlockFusionEndpointEmbedding_jointMixedMPO_right A₁ O₀ O₁ WF₀ WF₁ VA₀ VA₁ WA₀ WA₁⟩,
    jointMixedCanonicalParentAttachmentPath hs A₀ A₁ hSpan₀ hSpan₁ hD₀ hD₁ O₀ O₁
      VA₀ VA₁ WA₀ WA₁ hA₀ hA₁ dual hg,
    ⟨jointMixedCanonicalParentAttachmentPath_toMultiBlockPointwise hs A₀ A₁ hSpan₀ hSpan₁ hD₀ hD₁
      O₀ O₁ VA₀ VA₁ WA₀ WA₁ hA₀ hA₁ dual hdual hg⟩⟩

section MultiBlockBidirectional

variable {r s d₀ d₁ : ℕ} {D₀ D₁ : Fin s → ℕ} {χ₀ χ₁ : Fin r → ℕ}
  {Nf : Fin r → Fin r → Fin r → ℕ} {F : FusionFSymbols Nf} {M₀ M₁ : Fin r → Fin s → Fin s → ℕ}
  (hs : 0 < s) (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x))
  (O₀ : ∀ a : Fin r, MPOTensor d₀ (χ₀ a)) (O₁ : ∀ a : Fin r, MPOTensor d₁ (χ₁ a))
  (VF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ c)) (Fin (χ₀ a * χ₀ b)) ℂ)
  (WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
  (VA₀ : ∀ a x y, Fin (M₀ a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ)
  (WA₀ : ∀ a x y, Fin (M₀ a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ)
  (VF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ c)) (Fin (χ₁ a * χ₁ b)) ℂ)
  (WF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ)
  (VA₁ : ∀ a x y, Fin (M₁ a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ)
  (WA₁ : ∀ a x y, Fin (M₁ a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ)
  (hSpan₀ : WordTupleSpanTop A₀ 1) (hSpan₁ : WordTupleSpanTop A₁ 1)
  (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x) (hχ₀ : ∀ a, 0 < χ₀ a)
  {lam₀ lam₁ : ℂ} (hlam₀ : lam₀ ≠ 0) (hlam₁ : lam₁ ≠ 0)
  (hGram₀ : (jointPhysicalMatrix A₀)ᴴ * jointPhysicalMatrix A₀ = lam₀ • 1)
  (hGram₁ : (jointPhysicalMatrix A₁)ᴴ * jointPhysicalMatrix A₁ = lam₁ • 1)
  (hF₀ : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O₀ a) (O₀ b))
    (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O₀ q.1)
    (fun q ↦ VF₀ a b q.1 q.2) (fun q ↦ WF₀ a b q.1 q.2))
  (hA₀ : ∀ a x, IsBiorthogonalDecomposition (actTensor (O₀ a) (A₀ x))
    (fun q : (y : Fin s) × Fin (M₀ a x y) ↦ A₀ q.1)
    (fun q ↦ VA₀ a x q.1 q.2) (fun q ↦ WA₀ a x q.1 q.2))
  (hF₁ : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O₁ a) (O₁ b))
    (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O₁ q.1)
    (fun q ↦ VF₁ a b q.1 q.2) (fun q ↦ WF₁ a b q.1 q.2))
  (hA₁ : ∀ a x, IsBiorthogonalDecomposition (actTensor (O₁ a) (A₁ x))
    (fun q : (y : Fin s) × Fin (M₁ a x y) ↦ A₁ q.1)
    (fun q ↦ VA₁ a x q.1 q.2) (fun q ↦ WA₁ a x q.1 q.2))
  (hFmove₀ : SatisfiesFusionSynthesisFMove WF₀ F) (hFmove₁ : SatisfiesFusionSynthesisFMove WF₁ F)
  {dual : Fin r → Fin r} (e : Fin r) (he₀ : χ₀ e = 1) (he₁ : χ₁ e = 1)
  (m_e₀ : ∀ x, Fin (M₀ e x x)) (m_e₁ : ∀ x, Fin (M₁ e x x)) (k_e : ∀ a, Fin (Nf a (dual a) e))
  (G₀ : ∀ a, Matrix (Fin (χ₀ a)) (Fin (χ₀ (dual a))) ℂ)
  (H₀ : ∀ a, Matrix (Fin (χ₀ (dual a))) (Fin (χ₀ a)) ℂ)
  (G₁ : ∀ a, Matrix (Fin (χ₁ a)) (Fin (χ₁ (dual a))) ℂ)
  (H₁ : ∀ a, Matrix (Fin (χ₁ (dual a))) (Fin (χ₁ a)) ℂ)
  (hGH₀ : ∀ a, G₀ a * H₀ a = 1) (hHG₀ : ∀ a, H₀ a * G₀ a = 1)
  (hGH₁ : ∀ a, G₁ a * H₁ a = 1) (hHG₁ : ∀ a, H₁ a * G₁ a = 1)
  (hT₀ : ∀ a i j, physicalAdjointTensor (O₀ a) (i, j) = G₀ a * O₀ (dual a) (i, j) * H₀ a)
  (hT₁ : ∀ a i j, physicalAdjointTensor (O₁ a) (i, j) = G₁ a * O₁ (dual a) (i, j) * H₁ a)
  (hDimEq₀ : ∀ a x y, 0 < M₀ a x y → D₀ y = D₀ x) (hDimEq₁ : ∀ a x y, 0 < M₁ a x y → D₁ y = D₁ x)
  {ρ₀ κ₀ ρ₁ κ₁ : Fin r → ℂ} (hρ₀ : ∀ a, ρ₀ a ≠ 0) (hκ₀ : ∀ a, κ₀ a ≠ 0)
  (hρ₁ : ∀ a, ρ₁ a ≠ 0) (hκ₁ : ∀ a, κ₁ a ≠ 0)
  (hIso₀ : ∀ a y x μ r' β l, VA₀ a y x μ r' (finProdFinEquiv (β, l)) =
    ρ₀ a * star (WA₀ a y x μ (finProdFinEquiv (β, l)) r'))
  (hIso₁ : ∀ a y x μ r' β l, VA₁ a y x μ r' (finProdFinEquiv (β, l)) =
    ρ₁ a * star (WA₁ a y x μ (finProdFinEquiv (β, l)) r'))
  (hUnit₀ : ∀ x (u : Fin (χ₀ e)) k r',
    WA₀ e x x (m_e₀ x) (finProdFinEquiv (u, k)) r' = if k = r' then 1 else 0)
  (hUnit₁ : ∀ x (u : Fin (χ₁ e)) k r',
    WA₁ e x x (m_e₁ x) (finProdFinEquiv (u, k)) r' = if k = r' then 1 else 0)
  (hCap₀ : ∀ a (β : Fin (χ₀ a)) (β' : Fin (χ₀ (dual a))) (u : Fin (χ₀ e)),
    WF₀ a (dual a) e (k_e a) (finProdFinEquiv (β, β')) u = κ₀ a * H₀ a β' β)
  (hCap₁ : ∀ a (β : Fin (χ₁ a)) (β' : Fin (χ₁ (dual a))) (u : Fin (χ₁ e)),
    WF₁ a (dual a) e (k_e a) (finProdFinEquiv (β, β')) u = κ₁ a * H₁ a β' β)

include hs VF₀ VF₁ hSpan₀ hSpan₁ hD₀ hD₁ hχ₀ hlam₀ hlam₁ hGram₀ hGram₁
  hF₀ hA₀ hF₁ hA₁ hFmove₀ hFmove₁ he₀ he₁ m_e₀ m_e₁ k_e G₀ H₀ G₁ H₁
  hGH₀ hHG₀ hGH₁ hHG₁ hT₀ hT₁ hDimEq₀ hDimEq₁ hρ₀ hκ₀ hρ₁ hκ₁
  hIso₀ hIso₁ hUnit₀ hUnit₁ hCap₀ hCap₁

/-- **Constructive multi-block fixed-`F` sufficiency from `UnitaryActionLMatrixPermGaugeEquiv`:**
reindexes the right endpoint along the witnessing block permutation `σ`, extracts unitarily
regauged exact action maps and `DualBlockEndpointGaugeData`, builds the three-stage canonical
parent path on `JointMixedPhysical`, and pulls back the right-endpoint reindexing.
Source: GLM23, `arXiv:2203.12563v3`, §5 (`defphase`, lines 517–605, 1240–1331, 1582–1777). -/
theorem isSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF_of_unitaryPermGauge
    (hdual : Function.Bijective dual) (hde : dual e = e)
    (hEq : UnitaryActionLMatrixPermGaugeEquiv WF₀ VA₀ WA₀ WF₁ VA₁ WA₁) :
    IsSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF F A₀ A₁ O₀ O₁ WF₀ WF₁ := by
  obtain ⟨σ, rfl, hU⟩ := hEq
  have hme₁σ : ∀ x, M₁ e (σ x) (σ x) = 1 :=
    fun x ↦ (multiBlock_unit_mult_eq_one_and_offdiag_zero hD₁ he₁ m_e₁ (hA₁ e) (σ x)).1
  have hmEq : ∀ x, m_e₁ (σ x) = m_e₀ x := fun x ↦ Fin.ext (by
    have h0 := hme₁σ x
    have h1 : (m_e₁ (σ x)).val < M₁ e (σ x) (σ x) := (m_e₁ (σ x)).isLt
    have h2 : (m_e₀ x).val < M₁ e (σ x) (σ x) := (m_e₀ x).isLt
    omega)
  have hUnit₁σ : ∀ x (u : Fin (χ₁ e)) k r',
      WA₁ e (σ x) (σ x) (m_e₀ x) (finProdFinEquiv (u, k)) r' = if k = r' then 1 else 0 :=
    fun x u k r' ↦ by rw [← hmEq x]; exact hUnit₁ (σ x) u k r'
  obtain ⟨VA₁', WA₁', hA₁', hL', ⟨hg⟩⟩ :=
    exists_dualBlockEndpointGaugeData_of_unitaryActionLMatrixGaugeEquiv hs hD₀ (fun x ↦ hD₁ (σ x))
      hA₀ (fun a x ↦ isBiorthogonalDecomposition_reindexBlocks σ (hA₁ a) x) hlam₀ hlam₁ hGram₀
      (jointScalarGram_reindexBlocks σ hGram₁) hde he₀ he₁ m_e₀ k_e hGH₀ hHG₀ hGH₁ hHG₁ hT₀ hT₁
      hDimEq₀ (fun a x y hm ↦ hDimEq₁ a (σ x) (σ y) hm) hρ₀ hκ₀ hρ₁ hκ₁ hIso₀
      (fun a y x μ r' β l ↦ hIso₁ a (σ y) (σ x) μ r' β l) hUnit₀ hUnit₁σ hCap₀ hCap₁ hU
  exact IsSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF.of_reindex_right σ
    (isSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF_of_dualBlockGauge hs A₀
      (fun x ↦ A₁ (σ x)) hSpan₀ (wordTupleSpanTop_reindexBlocks σ hSpan₁) hD₀ (fun x ↦ hD₁ (σ x))
      hχ₀ O₀ O₁ VF₀ WF₀ VA₀ WA₀ VF₁ WF₁ VA₁' WA₁' hF₀ hA₀ hF₁ hA₁' hFmove₀ hFmove₁ dual hdual
      hL' hg)

/-- **Complete bidirectional varying-bond fixed-`F` multi-block phase classification for arbitrary
fusion rings and arbitrary `s ≥ 1`** (stated via `UnitaryActionLMatrixPermGaugeEquiv`).
Source: GLM23, `arXiv:2203.12563v3`, §§3 & 5 (`defphase`, lines 517–605, 1240–1331, 1551–1777). -/
theorem isSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF_iff_unitaryActionLMatrixPermGaugeEquiv
    (hN : MPOTensor.IsFusionRing Nf e dual)
    (hU₀ : IsUnitaryMultiBlockLSymbol (actionLMatrix WF₀ VA₀ WA₀))
    (hU₁ : IsUnitaryMultiBlockLSymbol (actionLMatrix WF₁ VA₁ WA₁)) :
    IsSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF F A₀ A₁ O₀ O₁ WF₀ WF₁ ↔
      UnitaryActionLMatrixPermGaugeEquiv WF₀ VA₀ WA₀ WF₁ VA₁ WA₁ := by
  have hMe₀ : ∀ x y : Fin s, M₀ e x y = if x = y then 1 else 0 := fun x y ↦ by
    by_cases hxy : x = y
    · subst hxy; simp [(multiBlock_unit_mult_eq_one_and_offdiag_zero hD₀ he₀ m_e₀ (hA₀ e) x).1]
    · simp [hxy,
        (multiBlock_unit_mult_eq_one_and_offdiag_zero hD₀ he₀ m_e₀ (hA₀ e) x).2 y (Ne.symm hxy)]
  exact ⟨fun hPhase ↦ hPhase.unitaryActionLMatrixPermGaugeEquiv_of_isFusionRing_isUnitary hs
      hD₀ hD₁ hSpan₀ hSpan₁ hA₀ hA₁ hN hMe₀ hU₀ hU₁,
    fun hEq ↦ isSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF_of_unitaryPermGauge hs
      A₀ A₁ O₀ O₁ VF₀ WF₀ VA₀ WA₀ VF₁ WF₁ VA₁ WA₁ hSpan₀ hSpan₁ hD₀ hD₁ hχ₀ hlam₀ hlam₁
      hGram₀ hGram₁ hF₀ hA₀ hF₁ hA₁ hFmove₀ hFmove₁ e he₀ he₁ m_e₀ m_e₁ k_e G₀ H₀ G₁ H₁
      hGH₀ hHG₀ hGH₁ hHG₁ hT₀ hT₁ hDimEq₀ hDimEq₁ hρ₀ hκ₀ hρ₁ hκ₁ hIso₀ hIso₁ hUnit₀ hUnit₁
      hCap₀ hCap₁ (Function.Involutive.bijective hN.dual_dual) hN.dual_unit hEq⟩

/-- **Complete bidirectional varying-bond fixed-`F` multi-block phase classification for arbitrary
fusion rings and arbitrary `s ≥ 1`** (stated via `ActionLMatrixPermGaugeEquiv`), combining
multi-block local Ocneanu rigidity on `MultiBlockHaarCoupledPentagonLocus F` with the
coboundary-rescaled unitary gauge upgrade. -/
theorem isSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF_iff_actionLMatrixPermGaugeEquiv
    (hN : MPOTensor.IsFusionRing Nf e dual)
    (hU₀ : IsUnitaryMultiBlockLSymbol (actionLMatrix WF₀ VA₀ WA₀))
    (hU₁ : IsUnitaryMultiBlockLSymbol (actionLMatrix WF₁ VA₁ WA₁)) :
    IsSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF F A₀ A₁ O₀ O₁ WF₀ WF₁ ↔
      ActionLMatrixPermGaugeEquiv WF₀ VA₀ WA₀ WF₁ VA₁ WA₁ := by
  have hiff :=
    isSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF_iff_unitaryActionLMatrixPermGaugeEquiv hs
      A₀ A₁ O₀ O₁ VF₀ WF₀ VA₀ WA₀ VF₁ WF₁ VA₁ WA₁ hSpan₀ hSpan₁ hD₀ hD₁ hχ₀ hlam₀ hlam₁
      hGram₀ hGram₁ hF₀ hA₀ hF₁ hA₁ hFmove₀ hFmove₁ e he₀ he₁ m_e₀ m_e₁ k_e G₀ H₀ G₁ H₁
      hGH₀ hHG₀ hGH₁ hHG₁ hT₀ hT₁ hDimEq₀ hDimEq₁ hρ₀ hκ₀ hρ₁ hκ₁ hIso₀ hIso₁ hUnit₀ hUnit₁
      hCap₀ hCap₁ hN hU₀ hU₁
  have hMe₀ : ∀ x y : Fin s, M₀ e x y = if x = y then 1 else 0 := fun x y ↦ by
    by_cases hxy : x = y
    · subst hxy; simp [(multiBlock_unit_mult_eq_one_and_offdiag_zero hD₀ he₀ m_e₀ (hA₀ e) x).1]
    · simp [hxy,
        (multiBlock_unit_mult_eq_one_and_offdiag_zero hD₀ he₀ m_e₀ (hA₀ e) x).2 y (Ne.symm hxy)]
  have hPent₀ := multiBlockCoupledPentagon_of_exact_action VF₀ WF₀ hF₀ hA₀
    (fun x ↦ (hSpan₀.isInjective_one x).isNormal) hD₀ hFmove₀ one_pos hSpan₀
  have hH₀ := hasMultiBlockHaarCointegral_of_isUnitary hN hMe₀ hPent₀ hU₀
  refine hiff.trans ⟨fun hU ↦ ?_, fun hEq ↦ ?_⟩
  · have hLU :=
      ((unitaryMultiBlockLSymbolPermGaugeEquiv_iff_unitaryActionLMatrixPermGaugeEquiv ..).mpr
        hU).symm
    exact (multiBlockLSymbolPermGaugeEquiv_iff_actionLMatrixPermGaugeEquiv ..).mp
      (((unitaryMultiBlockLSymbolPermGaugeEquiv_iff_multiBlockLSymbolPermGaugeEquiv_of_isUnitary
        hU₀ hU₁ hH₀).mp hLU).symm)
  · have hL :=
      ((multiBlockLSymbolPermGaugeEquiv_iff_actionLMatrixPermGaugeEquiv ..).mpr hEq).symm
    exact (unitaryMultiBlockLSymbolPermGaugeEquiv_iff_unitaryActionLMatrixPermGaugeEquiv ..).mp
      (((unitaryMultiBlockLSymbolPermGaugeEquiv_iff_multiBlockLSymbolPermGaugeEquiv_of_isUnitary
        hU₀ hU₁ hH₀).mpr hL).symm)

end MultiBlockBidirectional

end MultiBlockSufficiencyAndClassification

end MPSTensor.MPOSymmetry
