/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Deformation.PhysicalActionWordTupleSpan
public import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionMultiBlockUnconditionalRigidity
public import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.MultiBlockFusionEndpointEmbedding
public import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.MultiBlockPointwisePhaseInvariance
import TNLean.MPS.CanonicalForm.BlockSeparation.DirectSum
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.MultiBlockSameGroundSpaceInvariance
import TNLean.MPS.Tensor.Physical.PhysicalIndexMixing
import QICLean.ManyBody.Hamiltonian.LocalTermTranslates
import TNLean.MPS.ParentHamiltonian.ParentInteraction.Transport

/-!
# Fixed-`F` phase equivalence of multi-block MPS and its necessary condition

This file defines when two `s`-block MPS families with fusing matrix product operator symmetries
lie in the same phase for fixed `F`-symbols, and proves that the action `L`-matrices are then
gauge equivalent up to a permutation of the blocks.

1. `isMultiBlockGroundSpace_of_posSemidef_ker` and
   `isMultiBlockGroundSpace_parent_rotatePhysical_isometry` identify the multi-block ground spaces
   of the canonical two-site parent interactions of isometrically embedded blocks.
2. `IsSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF` is the phase equivalence. The common
   operators are normal: this is the injectivity, reached after blocking, that the source demands
   of the representation commuting with the path (lines 1253–1266). As there (lines 1267–1272), the
   ground space along the path is spanned by MPS.
3. The action `L`-matrices of two phase-equivalent families are gauge equivalent up to a block
   permutation: for every fusion ring (`actionLMatrixPermGaugeEquiv_of_isFusionRing`), with unitary
   gauges when the `L`-matrices are unitary, and without a fusion ring from a Haar cointegral at
   one endpoint. The converse is in
   `TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.MetricPhaseClassification`.

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, §§3 & 5 (`defphase`, lines 517–605,
1240–1331, and 1551–1777).
-/

@[expose] public section

noncomputable section

open ManyBody ManyBody.Interaction MPOTensor MPSTensor MPTensor
open scoped BigOperators Matrix ComplexOrder

namespace MPSTensor.MPOSymmetry

/-! ### Multi-block ground spaces of canonical parents -/

/-- A positive semidefinite translation-invariant two-site interaction whose periodic kernel for
every `N ≥ 2` equals the range of `blockPeriodicMpvMapES A N` of positive dimension `s` has
`IsMultiBlockGroundSpace h A` at ground-state energy `0`.
Source: GLM23, `arXiv:2203.12563v3`, §5 (`defphase`, lines 1240–1331). -/
theorem isMultiBlockGroundSpace_of_posSemidef_ker {d s : ℕ} {D : Fin s → ℕ} (hs : 0 < s)
    {h : MPOTensor.ChainOperator d 2} (hpos : h.PosSemidef)
    {A : ∀ x : Fin s, MPSTensor d (D x)}
    (hker : ∀ (N : ℕ) (_hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      LinearMap.ker (Matrix.toEuclideanLin (translationInvariant N h).hamiltonian) =
        (blockPeriodicMpvMapES A N).range)
    (hfin : ∀ (N : ℕ) (_hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin
        (translationInvariant N h).hamiltonian)) = s) :
    IsMultiBlockGroundSpace h A := by
  intro N hN; have : NeZero N := ⟨by omega⟩
  have hHpos : (translationInvariant N h).hamiltonian.PosSemidef :=
    posSemidef_hamiltonian_translationInvariant hpos
  have h0mem : (0 : ℂ) ∈ spectrum ℂ (translationInvariant N h).hamiltonian := by
    rw [← Matrix.hasEigenvalue_toEuclideanLin_iff_mem_spectrum]
    obtain ⟨v, hvmem, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show LinearMap.ker
      (Matrix.toEuclideanLin (translationInvariant N h).hamiltonian) ≠ ⊥ from
      fun hb ↦ by have hf := hfin N hN; rw [hb, finrank_bot] at hf; omega)
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨by rw [Module.End.mem_eigenspace_iff, zero_smul]; exact LinearMap.mem_ker.mp hvmem, hvne⟩
  refine ⟨0, h0mem, fun z hz ↦ (RCLike.nonneg_iff.mp (show (0 : ℂ) ≤ z from
      (Matrix.posSemidef_iff_isHermitian_and_spectrum_nonneg.mp hHpos).2 hz)).1, ?_⟩
  rw [ManyBody.groundSpace_zero]; exact hker N hN

/-- Under `0 < s`, positive bond dimensions `∀ x, 0 < D x`, simultaneous one-site spanning
`WordTupleSpanTop A 1`, and an isometric physical embedding `E` (`Eᴴ * E = 1`), the embedded
blocks `fun x ↦ rotatePhysical E (A x)` generate the exact multi-block ground space of their
canonical two-site parent interaction on every ring of length `N ≥ 2`. -/
theorem isMultiBlockGroundSpace_parent_rotatePhysical_isometry {s d₀ d : ℕ} {D : Fin s → ℕ}
    (hs : 0 < s) (hD : ∀ x, 0 < D x) {A : ∀ x : Fin s, MPSTensor d₀ (D x)}
    (hSpan : WordTupleSpanTop A 1) {E : Matrix (Fin d) (Fin d₀) ℂ} (hIso : Eᴴ * E = 1) :
    IsMultiBlockGroundSpace
      (LinearMap.toMatrix' (parentInteraction (toTensorFromBlocks (μ := fun _ ↦ 1)
        (fun x ↦ rotatePhysical E (A x))) 2))
      (fun x ↦ rotatePhysical E (A x)) := by
  have hSpan' : WordTupleSpanTop (fun x ↦ rotatePhysical E (A x)) 1 := by
    unfold WordTupleSpanTop at hSpan ⊢
    rwa [span_wordTuple_rotatePhysical_eq_of_leftInverse E Eᴴ hIso A 1]
  have : ∀ x, NeZero (D x) := fun x ↦ ⟨(hD x).ne'⟩
  have hneD : Nonempty (Fin d) := by
    by_contra hEmp; rw [not_nonempty_iff] at hEmp
    let x₀ : Fin s := ⟨0, hs⟩
    have h1 : (1 : Matrix (Fin (D x₀)) (Fin (D x₀)) ℂ) ∈
        Submodule.span ℂ (Set.range (fun i : Fin d ↦ rotatePhysical E (A x₀) i)) :=
      (hSpan'.isInjective_one x₀) ▸ Submodule.mem_top
    rw [Set.range_eq_empty_iff.mpr hEmp, Submodule.span_empty, Submodule.mem_bot] at h1
    simpa using congrFun (congrFun h1 ⟨0, hD x₀⟩) ⟨0, hD x₀⟩
  have hInj : ∀ N, 2 ≤ N → Function.Injective
      (blockPeriodicMpvMapES (fun x ↦ rotatePhysical E (A x)) N) := fun N hN ↦
    blockPeriodicMpvMapES_injective_of_wordTupleSpanTop _
      (wordTupleSpanTop_of_ge _ one_pos hSpan' (by omega))
  have hker : ∀ (N : ℕ) (_ : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      LinearMap.ker (Matrix.toEuclideanLin (translationInvariant N
        (LinearMap.toMatrix' (parentInteraction (toTensorFromBlocks (μ := fun _ ↦ 1)
          (fun x ↦ rotatePhysical E (A x))) 2))).hamiltonian) =
      (blockPeriodicMpvMapES (fun x ↦ rotatePhysical E (A x)) N).range := fun N hN ↦
    have : NeZero N := ⟨by omega⟩
    ker_hamiltonian_parentRingInteraction_toTensorFromBlocks_eq_range_blockPeriodicMpvMapES
      (fun _ ↦ 1) (fun x ↦ rotatePhysical E (A x)) (fun _ ↦ one_ne_zero) one_pos hSpan' le_rfl hN
  refine isMultiBlockGroundSpace_of_posSemidef_ker hs (posSemidef_toMatrix'_parentInteraction _ 2)
    hker fun N hN ↦ ?_
  have : NeZero N := ⟨by omega⟩
  rw [hker N hN, LinearMap.finrank_range_of_inj (hInj N hN)]
  simp


/-! ### Multi-block fixed-`F` phase equivalence and isometric transport -/

section PhaseEquivalenceAndTransport

/-- **Multi-block fixed-`F` varying-bond pointwise exact-MPS phase equivalence:**
two `s`-block MPS families `A₀, A₁` with endpoint MPO fusion families `(O₀, WF₀)` and `(O₁, WF₁)`
lie in the same fixed-`F` phase if there exists a common physical dimension `d`, a common fusing
MPO family `(O, VF, WF)` satisfying `SatisfiesFusionSynthesisFMove WF F`, isometric multi-block
endpoint embeddings `E₀, E₁`, and a `MPOSymmetricGappedPath O` joining the literal canonical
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
    (_ : ∀ a, Kraus.IsNormal (O a))
    (VF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ),
    (∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2)) ∧
    SatisfiesFusionSynthesisFMove WF F ∧
    ∃ (E₀ : Matrix (Fin d) (Fin d₀) ℂ) (E₁ : Matrix (Fin d) (Fin d₁) ℂ),
      Nonempty (MultiBlockFusionEndpointEmbedding A₀ O₀ WF₀ O WF E₀) ∧
      Nonempty (MultiBlockFusionEndpointEmbedding A₁ O₁ WF₁ O WF E₁) ∧
      ∃ P : MPOSymmetricGappedPath O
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
  rcases h with ⟨d, χ, hχ, O, hO, VF, WF, hF, hFmove, E₀, E₁, ⟨emb₀⟩, ⟨emb₁⟩, P, hQ⟩
  have hPar : LinearMap.toMatrix' (parentInteraction (toTensorFromBlocks (μ := fun _ ↦ 1)
        (fun x ↦ rotatePhysical E₁ (A₁ (σ x)))) 2) =
      LinearMap.toMatrix' (parentInteraction (toTensorFromBlocks (μ := fun _ ↦ 1)
        (fun x ↦ rotatePhysical E₁ (A₁ x))) 2) :=
    congrArg LinearMap.toMatrix'
      (parentInteraction_toTensorFromBlocks_reindexBlocks (fun x ↦ rotatePhysical E₁ (A₁ x)) σ)
  have hTrans : ∀ {h₀ h₁ h₁' : MPOTensor.ChainOperator d 2} (hh : h₁ = h₁')
      (P₀ : MPOSymmetricGappedPath O h₀ h₁),
      Nonempty (MultiBlockFusionPointwiseNormalMPSGroundPath s P₀) →
      Nonempty (MultiBlockFusionPointwiseNormalMPSGroundPath s (hh ▸ P₀)) := by
    rintro _ _ _ rfl _ h'; exact h'
  exact ⟨d, χ, hχ, O, hO, VF, WF, hF, hFmove, E₀, E₁, ⟨emb₀⟩,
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
  {h₀ h₁ : MPOTensor.ChainOperator d 2} {P : MPOSymmetricGappedPath O h₀ h₁}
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
    VF WF hF (fun x ↦ isNormal_rotatePhysical_isometry emb₀.isometry (hA₀Norm x))
    (fun x ↦ isNormal_rotatePhysical_isometry emb₁.isometry (hA₁Norm x))
    (mb_blocksNotGaugePhaseEquiv_isometry emb₀.isometry hA₀Sep)
    (mb_blocksNotGaugePhaseEquiv_isometry emb₁.isometry hA₁Sep)
    hEnd₀ hEnd₁ hAct₀' hAct₁' hFmove (hL₀'.symm ▸ hHaar₀)
  have hL := (multiBlockLSymbolPermGaugeEquiv_iff_actionLMatrixPermGaugeEquiv ..).mpr hEq
  rw [hL₀', hL₁'] at hL
  exact (multiBlockLSymbolPermGaugeEquiv_iff_actionLMatrixPermGaugeEquiv ..).mp hL

/-- **Embedded multi-block varying-bond phase invariance for every fusion ring (fixed `F`).** -/
theorem actionLMatrixPermGaugeEquiv_embedded_endpoints_of_isFusionRing
    {e : Fin r} {dual : Fin r → Fin r} (hN : MPOTensor.IsFusionRing Nf e dual)
    (hMe₀ : ∀ x y : Fin s, M₀ e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} (hFmove : SatisfiesFusionSynthesisFMove WF F) :
    ActionLMatrixPermGaugeEquiv WF₀ VA₀ WA₀ WF₁ VA₁ WA₁ := by
  obtain ⟨VA₀', WA₀', hAct₀', hL₀'⟩ := emb₀.exists_exact_action_lMatrix_eq hAct₀
  obtain ⟨VA₁', WA₁', hAct₁', hL₁'⟩ := emb₁.exists_exact_action_lMatrix_eq hAct₁
  have hEq := Q.actionLMatrixPermGaugeEquiv_endpoints_of_isFusionRing hχ hD₀ hD₁
    VF WF hF (fun x ↦ isNormal_rotatePhysical_isometry emb₀.isometry (hA₀Norm x))
    (fun x ↦ isNormal_rotatePhysical_isometry emb₁.isometry (hA₁Norm x))
    (mb_blocksNotGaugePhaseEquiv_isometry emb₀.isometry hA₀Sep)
    (mb_blocksNotGaugePhaseEquiv_isometry emb₁.isometry hA₁Sep)
    hEnd₀ hEnd₁ hAct₀' hAct₁' hN hMe₀ hFmove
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
    VF WF hF (fun x ↦ isNormal_rotatePhysical_isometry emb₀.isometry (hA₀Norm x))
    (fun x ↦ isNormal_rotatePhysical_isometry emb₁.isometry (hA₁Norm x))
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
  rcases hPhase with ⟨d, χ, hχ, O, -, VF, WF, hF, hFmove, E₀, E₁, ⟨emb₀⟩, ⟨emb₁⟩, P, ⟨Q⟩⟩
  exact Q.actionLMatrixPermGaugeEquiv_embedded_endpoints_of_hasMultiBlockHaarCointegral hχ hD₀ hD₁
    VF WF hF emb₀ emb₁ (fun x ↦ (hSpan₀.isInjective_one x).isNormal)
    (fun x ↦ (hSpan₁.isInjective_one x).isNormal)
    (hSpan₀.blocksNotGaugePhaseEquiv hD₀)
    (hSpan₁.blocksNotGaugePhaseEquiv hD₁)
    (isMultiBlockGroundSpace_parent_rotatePhysical_isometry hs hD₀ hSpan₀ emb₀.isometry)
    (isMultiBlockGroundSpace_parent_rotatePhysical_isometry hs hD₁ hSpan₁ emb₁.isometry)
    hAct₀ hAct₁ hFmove hHaar₀

/-- **Unconditional fixed-`F` multi-block phase necessity for every fusion ring.** -/
theorem actionLMatrixPermGaugeEquiv_of_isFusionRing
    {e : Fin r} {dual : Fin r → Fin r} (hN : MPOTensor.IsFusionRing Nf e dual)
    (hMe₀ : ∀ x y : Fin s, M₀ e x y = if x = y then 1 else 0)
    (hPhase : IsSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF F A₀ A₁ O₀ O₁ WF₀ WF₁) :
    ActionLMatrixPermGaugeEquiv WF₀ VA₀ WA₀ WF₁ VA₁ WA₁ := by
  rcases hPhase with ⟨d, χ, hχ, O, -, VF, WF, hF, hFmove, E₀, E₁, ⟨emb₀⟩, ⟨emb₁⟩, P, ⟨Q⟩⟩
  exact Q.actionLMatrixPermGaugeEquiv_embedded_endpoints_of_isFusionRing hχ hD₀ hD₁
    VF WF hF emb₀ emb₁ (fun x ↦ (hSpan₀.isInjective_one x).isNormal)
    (fun x ↦ (hSpan₁.isInjective_one x).isNormal)
    (hSpan₀.blocksNotGaugePhaseEquiv hD₀)
    (hSpan₁.blocksNotGaugePhaseEquiv hD₁)
    (isMultiBlockGroundSpace_parent_rotatePhysical_isometry hs hD₀ hSpan₀ emb₀.isometry)
    (isMultiBlockGroundSpace_parent_rotatePhysical_isometry hs hD₁ hSpan₁ emb₁.isometry)
    hAct₀ hAct₁ hN hMe₀ hFmove

/-- **Unconditional fixed-`F` multi-block unitary gauge necessity for fusion rings** between
unitary endpoint `actionLMatrix` families. -/
theorem unitaryActionLMatrixPermGaugeEquiv_of_isFusionRing_isUnitary
    {e : Fin r} {dual : Fin r → Fin r} (hN : MPOTensor.IsFusionRing Nf e dual)
    (hMe₀ : ∀ x y : Fin s, M₀ e x y = if x = y then 1 else 0)
    (hU₀ : IsUnitaryMultiBlockLSymbol (actionLMatrix WF₀ VA₀ WA₀))
    (hU₁ : IsUnitaryMultiBlockLSymbol (actionLMatrix WF₁ VA₁ WA₁))
    (hPhase : IsSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF F A₀ A₁ O₀ O₁ WF₀ WF₁) :
    UnitaryActionLMatrixPermGaugeEquiv WF₀ VA₀ WA₀ WF₁ VA₁ WA₁ := by
  rcases hPhase with ⟨d, χ, hχ, O, -, VF, WF, hF, hFmove, E₀, E₁, ⟨emb₀⟩, ⟨emb₁⟩, P, ⟨Q⟩⟩
  exact Q.unitaryActionLMatrixPermGaugeEquiv_embedded_endpoints_of_isFusionRing_isUnitary hχ hD₀ hD₁
    VF WF hF emb₀ emb₁ (fun x ↦ (hSpan₀.isInjective_one x).isNormal)
    (fun x ↦ (hSpan₁.isInjective_one x).isNormal)
    (hSpan₀.blocksNotGaugePhaseEquiv hD₀)
    (hSpan₁.blocksNotGaugePhaseEquiv hD₁)
    (isMultiBlockGroundSpace_parent_rotatePhysical_isometry hs hD₀ hSpan₀ emb₀.isometry)
    (isMultiBlockGroundSpace_parent_rotatePhysical_isometry hs hD₁ hSpan₁ emb₁.isometry)
    hAct₀ hAct₁ hN hMe₀ hFmove hU₀ hU₁

end IsSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF

end EmbeddedInvarianceAndNecessity

end MPSTensor.MPOSymmetry
