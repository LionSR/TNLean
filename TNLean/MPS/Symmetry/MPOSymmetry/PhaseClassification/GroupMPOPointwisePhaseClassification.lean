/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.Anomaly.MPOPointwiseGroundPathClass
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.GroupMPOEndpointEmbedding

/-!
# Pointwise exact-MPS phase classification for finite-group MPO symmetries

Unifies varying-bond, non-differentiable, non-continuous-tensor pointwise-normal exact-MPS
necessity (`MPOPointwiseNormalMPSGroundPath.relative_lSymbol_endpoints_H2π_eq_zero`) with the
arbitrary-physical mixed-path sufficiency construction (`arbitraryPhysicalMixedCanonicalParentPath`)
into a genuine `↔` phase classification for finite-group MPO representations:

1. `groupFamily_arbitraryPhysicalMixedMPO_isNormalRepresentation` upgrades
   `arbitraryPhysicalMixedMPO` to a one-site injective normal `GroupFamily` carrying closed
   group `FusionData`, fixing both embedded endpoint states, and admitting left and right
   `EndpointFusionEmbedding`s.
2. `arbitraryPhysicalMixedCanonicalParentPath_toPointwise` equips the three-stage uniformly gapped
   symmetric canonical parent path with an `MPOPointwiseNormalMPSGroundPath` of bond bound
   `D₀ + D₁`.
3. `actionLMatrixGaugeEquiv_iff_relativeLSymbol_isMulCoboundary₂` and
   `actionLMatrixGaugeEquiv_iff_relativeLSymbol_H2π_eq_zero` identify multiplicity-one
   `ActionLMatrixGaugeEquiv` with vanishing of the relative 2-cocycle class in `H²(G, ℂˣ)`.
4. `group_injective_mpo_pointwiseExactMPS_phase_classification_iff`,
   `group_injective_mpo_pointwiseExactMPS_phase_classification_H2π_iff`, and
   `group_injective_mpo_commonSpace_pointwiseExactMPS_phase_classification_iff` establish the exact
   `↔` classification for `IsSameGroupMPOPointwiseExactMPSPhase`.

**Scope restriction (finite groups, scalar physical Gram, polar-support injectivity, and
pointwise-normal exact-MPS paths):** Sufficiency uses multiplicity-one finite-group actions on
one-site injective scalar-Gram endpoints with normal periodic-adjoint MPOs whose polar-support
compressions are injective; necessity assumes pointwise bounded-bond normal MPS ground lines
along `[0, 1]` without continuity, differentiability, or fixed bond dimension. Non-group fusion
categories and beyond-MPS gapped paths remain open; see
`docs/paper-gaps/glm23_mpo_symmetric_mps_scope.tex` and
`docs/paper-gaps/fbc25_controlled_z_split_index_class_scope.tex`.

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, §5 (`defphase`, lines 1240–1331,
1582–1692); Schuch–Pérez-García–Cirac, `arXiv:1010.3732`, §II.F.2; Fechisin–Bultinck–Cirac,
`arXiv:2502.20257`, §`sec:CZ`, line 3970.
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

noncomputable section

open ManyBody MPOTensor MPOTensor.GroupFamily MPTensor ScalarCohomology
open TNLean.MPS.MPOPointwiseGroundPathClass (MPOPointwiseNormalMPSGroundPath)
open scoped BigOperators Matrix MatrixOrder ComplexOrder ScalarCohomology Matrix.Norms.L2Operator

namespace MPSTensor.MPOSymmetry

/-! ### Constructive pointwise-normal exact-MPS ground path -/

/-- Convert a finite-indexed `MPOSymmetricGappedInteractionPath` to a `GroupFamily`-indexed
`MPOExactGroundPathClass.MPOSymmetricGappedInteractionPath`. -/
def MPOSymmetricGappedInteractionPath.toGroupPath
    {r d : ℕ} {G : Type} [Group G] (eG : G ≃ Fin r) {χ : Fin r → ℕ} (hχ : ∀ a, 0 < χ a)
    {O : ∀ a : Fin r, MPOTensor d (χ a)} {h₀ h₁ : MPOTensor.ChainOperator d 2}
    (P : MPOSymmetricGappedInteractionPath O h₀ h₁) :
    TNLean.MPS.MPOExactGroundPathClass.MPOSymmetricGappedInteractionPath
      (groupFamilyOfEquiv eG hχ O) h₀ h₁ :=
  ⟨P.interaction, P.interaction_zero, P.interaction_one, P.hermitian, P.norm_le_one, P.continuous,
    let ⟨δ, hδ, h⟩ := P.gap; ⟨δ, hδ, fun γ hγ N hN => ⟨0, h γ hγ N hN⟩⟩,
    fun γ hγ g N hN => P.symmetric γ hγ (eG g) N hN⟩

private abbrev IsGroundLine {d D : ℕ} (h : MPOTensor.ChainOperator d 2) (A : MPSTensor d D) :
    Prop :=
  ∀ (N : ℕ) (_hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩; ∃ E : ℝ,
    (E : ℂ) ∈ spectrum ℂ (Interaction.translationInvariant N h).hamiltonian ∧
    (∀ z ∈ spectrum ℂ (Interaction.translationInvariant N h).hamiltonian, E ≤ z.re) ∧
    LinearMap.ker (Matrix.toEuclideanLin
      ((Interaction.translationInvariant N h).hamiltonian - (E : ℂ) • 1)) =
      Submodule.span ℂ {(WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)).symm (mpv A)}

private theorem posSemidef_ground_line {d D : ℕ} {h : MPOTensor.ChainOperator d 2}
    (hpos : h.PosSemidef) (A : MPSTensor d D)
    (hker : ∀ (N : ℕ) (_hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      LinearMap.ker (Matrix.toEuclideanLin (Interaction.translationInvariant N h).hamiltonian) =
        Submodule.span ℂ {(WithLp.toLp 2 (mpv (N := N) A))})
    (hfin : ∀ (N : ℕ) (_hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin
        (Interaction.translationInvariant N h).hamiltonian)) = 1) : IsGroundLine h A := by
  intro N hN; have : NeZero N := ⟨by omega⟩
  have hHpos : (Interaction.translationInvariant N h).hamiltonian.PosSemidef :=
    Interaction.posSemidef_hamiltonian fun _ =>
      Matrix.LE.le.posSemidef (Interaction.translationInvariant_term_nonneg hpos.nonneg _)
  have h0mem : (0 : ℂ) ∈ spectrum ℂ (Interaction.translationInvariant N h).hamiltonian := by
    rw [← Matrix.hasEigenvalue_toEuclideanLin_iff_mem_spectrum]
    obtain ⟨v, hvmem, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show LinearMap.ker
      (Matrix.toEuclideanLin (Interaction.translationInvariant N h).hamiltonian) ≠ ⊥ from
      fun hb => zero_ne_one (by have hf := hfin N hN; rwa [hb, finrank_bot] at hf))
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨by rw [Module.End.mem_eigenspace_iff, zero_smul]; exact LinearMap.mem_ker.mp hvmem, hvne⟩
  refine ⟨0, h0mem, fun z hz => (RCLike.nonneg_iff.mp (show (0 : ℂ) ≤ z from
      (Matrix.posSemidef_iff_isHermitian_and_spectrum_nonneg.mp hHpos).2 hz)).1, ?_⟩
  rw [Complex.ofReal_zero, zero_smul, sub_zero]; exact hker N hN

/-- **The three-stage canonical parent path furnishes an `MPOPointwiseNormalMPSGroundPath`**
with uniform bond-dimension bound `D₀ + D₁`.
Source: GLM23, `arXiv:2203.12563v3`, §5 (`defphase`, lines 1240–1331 and 1582–1692). -/
def arbitraryPhysicalMixedCanonicalParentPath_toPointwise
    {r d₀ d₁ D₀ D₁ : ℕ} {G : Type} [Group G] (eG : G ≃ Fin r)
    {χ₀ χ₁ m : Fin r → ℕ} [NeZero D₀] [NeZero D₁] (A₀ : MPSTensor d₀ D₀) (A₁ : MPSTensor d₁ D₁)
    (T₀ : ∀ a, MPOTensor d₀ (χ₀ a)) (T₁ : ∀ a, MPOTensor d₁ (χ₁ a))
    (V₀ : ∀ a, Fin (m a) → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ)
    (V₁ : ∀ a, Fin (m a) → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ)
    (W₀ : ∀ a, Fin (m a) → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ)
    (W₁ : ∀ a, Fin (m a) → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ)
    (hχ : ∀ a, 0 < χ₀ a + χ₁ a) (hInj₀ : Kraus.IsInjective A₀) (hInj₁ : Kraus.IsInjective A₁)
    (h₀ : ∀ a, IsBiorthogonalDecomposition (actTensor (T₀ a) A₀) (fun _ : Fin (m a) => A₀)
      (V₀ a) (W₀ a))
    (h₁ : ∀ a, IsBiorthogonalDecomposition (actTensor (T₁ a) A₁) (fun _ : Fin (m a) => A₁)
      (V₁ a) (W₁ a))
    (hstar : ∀ a (X : Matrix (Fin (χ₀ a + χ₁ a)) (Fin (χ₀ a + χ₁ a)) ℂ),
      ∃ b, ∃ Y : Matrix (Fin (χ₀ b + χ₁ b)) (Fin (χ₀ b + χ₁ b)) ℂ,
        (mpoWithBoundary (arbitraryPhysicalMixedMPO A₀ A₁ (T₀ a) (T₁ a) (V₀ a) (V₁ a)
          (W₀ a) (W₁ a)) X 2)ᴴ = mpoWithBoundary (arbitraryPhysicalMixedMPO A₀ A₁ (T₀ b) (T₁ b)
            (V₀ b) (V₁ b) (W₀ b) (W₁ b)) Y 2) :
    MPOPointwiseNormalMPSGroundPath ((arbitraryPhysicalMixedCanonicalParentPath A₀ A₁ T₀ T₁
      V₀ V₁ W₀ W₁ hInj₀ hInj₁ h₀ h₁ hstar).toGroupPath eG hχ) where
  bondDimension := D₀ + D₁
  bondDimension_pos := Nat.add_pos_left (NeZero.pos D₀) D₁
  normal_ground_line γ _ := by
    have hInjL : Kraus.IsInjective (rotatePhysical (commonPhysicalEmbeddingLeft d₁ D₁ A₀) A₀) :=
      isInjective_kraus_isometry A₀ _ (commonPhysicalEmbeddingLeft_isometry d₁ D₁ hInj₀) hInj₀
    have hInjR : Kraus.IsInjective (rotatePhysical (commonPhysicalEmbeddingRight d₀ D₀ A₁) A₁) :=
      isInjective_kraus_isometry A₁ _ (commonPhysicalEmbeddingRight_isometry d₀ D₀ hInj₁) hInj₁
    have hmem : ∀ {d' : ℕ} {O' : ∀ a : Fin r, MPOTensor d' (χ₀ a + χ₁ a)}
        {a b c : MPOTensor.ChainOperator d' 2} (P : MPOSymmetricGappedInteractionPath O' a b)
        (Q : MPOSymmetricGappedInteractionPath O' b c) (x : ℝ),
        (∃ t ∈ Set.Icc (0 : ℝ) 1, (P.trans Q).interaction x = P.interaction t) ∨
        (∃ t ∈ Set.Icc (0 : ℝ) 1, (P.trans Q).interaction x = Q.interaction t) := fun P Q x => by
      have h : (P.toPath.trans Q.toPath).extend x ∈ Set.range P.toPath ∪ Set.range Q.toPath := by
        rw [← Path.trans_range, ← Path.extend_range]; exact Set.mem_range_self x
      exact h.imp (fun ⟨t, ht⟩ => ⟨t, t.property, ht.symm⟩)
        (fun ⟨t, ht⟩ => ⟨t, t.property, ht.symm⟩)
    have hAttach : ∀ (right : Bool) {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 →
        ∃ D, 0 < D ∧ D ≤ D₀ + D₁ ∧
          ∃ A : MPSTensor ((((D₀ + D₁) * (D₀ + D₁)) + d₀) + d₁) D, Kraus.IsNormal A ∧
            IsGroundLine (arbitraryPhysicalEndpointAttachment A₀ A₁ right t) A := fun r t ht => by
      cases r
      · exact ⟨D₀, NeZero.pos D₀, Nat.le_add_right D₀ D₁, _, hInjL.isNormal, posSemidef_ground_line
          (arbitraryPhysicalEndpointAttachment_posSemidef A₀ A₁ hInj₀ hInj₁ false ht.1) _
          (fun N hN => by
            simpa only [Bool.false_eq_true, ↓reduceIte] using
              arbitraryPhysicalEndpointAttachment_groundSpace_eq_span_mpv
                A₀ A₁ hInj₀ hInj₁ false ht.1 hN)
          (fun N hN => arbitraryPhysicalEndpointAttachment_groundSpace_finrank
            A₀ A₁ hInj₀ hInj₁ false ht.1 hN)⟩
      · exact ⟨D₁, NeZero.pos D₁, Nat.le_add_left D₁ D₀, _, hInjR.isNormal, posSemidef_ground_line
          (arbitraryPhysicalEndpointAttachment_posSemidef A₀ A₁ hInj₀ hInj₁ true ht.1) _
          (fun N hN => by
            simpa only [↓reduceIte] using
              arbitraryPhysicalEndpointAttachment_groundSpace_eq_span_mpv
                A₀ A₁ hInj₀ hInj₁ true ht.1 hN)
          (fun N hN => arbitraryPhysicalEndpointAttachment_groundSpace_finrank
            A₀ A₁ hInj₀ hInj₁ true ht.1 hN)⟩
    change ∃ D, 0 < D ∧ D ≤ D₀ + D₁ ∧ ∃ A, Kraus.IsNormal A ∧ IsGroundLine _ A
    dsimp only [MPOSymmetricGappedInteractionPath.toGroupPath,
      arbitraryPhysicalMixedCanonicalParentPath]
    rcases hmem _ _ γ with ⟨u, _, heq⟩ | ⟨t, ht, heq⟩
    · rw [heq]; rcases hmem _ _ u with ⟨t, ht, heq'⟩ | ⟨t, ht, heq'⟩
      · rw [heq']; exact hAttach false (Set.Icc.one_sub_mem ht)
      · rw [heq']
        by_cases ht0 : t = 0
        · subst ht0; simpa only [arbitraryPhysicalEndpointAttachment_zero, Bool.false_eq_true,
            ↓reduceIte] using hAttach false (Set.left_mem_Icc.mpr zero_le_one)
        · by_cases ht1 : t = 1
          · subst ht1; simpa only [arbitraryPhysicalEndpointAttachment_zero, ↓reduceIte]
              using hAttach true (Set.left_mem_Icc.mpr zero_le_one)
          · exact ⟨D₀ + D₁, Nat.add_pos_left (NeZero.pos D₀) D₁, le_rfl,
              arbitraryPhysicalMixedInterpolation A₀ A₁ t,
              (isInjective_arbitraryPhysicalMixedInterpolation A₀ A₁ hInj₀ hInj₁
                ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩).isNormal,
              posSemidef_ground_line (arbitraryPhysicalMixedInteraction_posSemidef A₀ A₁ t) _
                (fun N hN => arbitraryPhysicalMixedInteraction_groundSpace_eq_span_mpv
                  A₀ A₁ hInj₀ hInj₁ ⟨t, ht⟩ hN)
                (fun N hN => arbitraryPhysicalMixedInteraction_groundSpace_finrank
                  A₀ A₁ hInj₀ hInj₁ ⟨t, ht⟩ hN)⟩
    · rw [heq]; exact hAttach true ht

/-! ### Unified finite-group pointwise exact-MPS `↔` phase classification -/

/-- **Pointwise exact-MPS phase equivalence for finite-group MPO-symmetric injective states:**
there exist a common physical dimension `d`, a common normal `G`-MPO representation `(F, fd)`,
`EndpointFusionEmbedding`s realizing both endpoints and their fusion maps, a continuous uniformly
gapped `F`-symmetric local Hamiltonian path `P` between the embedded canonical two-site parents,
and an `MPOPointwiseNormalMPSGroundPath P`. Source: GLM23, §5 (`defphase`); SPC11, §II.F.2. -/
def IsSameGroupMPOPointwiseExactMPSPhase {G : Type} [Group G] {d₀ d₁ D₀ D₁ : ℕ}
    (A₀ : MPSTensor d₀ D₀) (A₁ : MPSTensor d₁ D₁) (F₀ : GroupFamily G (Fin d₀))
    (fd₀ : F₀.FusionData) (F₁ : GroupFamily G (Fin d₁)) (fd₁ : F₁.FusionData) : Prop :=
  ∃ (d : ℕ) (F : GroupFamily G (Fin d)), F.IsNormalRepresentation ∧
    ∃ (fd : F.FusionData) (E₀ : Matrix (Fin d) (Fin d₀) ℂ) (E₁ : Matrix (Fin d) (Fin d₁) ℂ),
      Nonempty (EndpointFusionEmbedding A₀ F₀ fd₀ F fd E₀) ∧
      Nonempty (EndpointFusionEmbedding A₁ F₁ fd₁ F fd E₁) ∧
      ∃ P : TNLean.MPS.MPOExactGroundPathClass.MPOSymmetricGappedInteractionPath F
          (LinearMap.toMatrix' (parentInteraction (rotatePhysical E₀ A₀) 2))
          (LinearMap.toMatrix' (parentInteraction (rotatePhysical E₁ A₁) 2)),
        Nonempty (MPOPointwiseNormalMPSGroundPath P)

/-- **Varying-bond pointwise-normal exact-MPS necessity** for
`IsSameGroupMPOPointwiseExactMPSPhase`.
Source: SPC11, `arXiv:1010.3732`, §II.F.2; GLM23, `arXiv:2203.12563v3`, §5. -/
theorem IsSameGroupMPOPointwiseExactMPSPhase.relative_lSymbol_isMulCoboundary₂
    {G : Type} [Group G] [Finite G] {d₀ d₁ D₀ D₁ : ℕ} [NeZero D₀] [NeZero D₁]
    {A₀ : MPSTensor d₀ D₀} {A₁ : MPSTensor d₁ D₁} {F₀ : GroupFamily G (Fin d₀)}
    {fd₀ : F₀.FusionData} {F₁ : GroupFamily G (Fin d₁)} {fd₁ : F₁.FusionData}
    (hInj₀ : Kraus.IsInjective A₀) (hInj₁ : Kraus.IsInjective A₁)
    (hinv₀ : ∀ g, FixesMPV (F₀.tensor g) A₀) (hinv₁ : ∀ g, FixesMPV (F₁.tensor g) A₁)
    (ad₀ : F₀.ActionData A₀) (ad₁ : F₁.ActionData A₁)
    (hClosed₀ : ∀ g i, actTensor (F₀.tensor g) A₀ i = ad₀.W g * A₀ i * ad₀.V g)
    (hClosed₁ : ∀ g i, actTensor (F₁.tensor g) A₁ i = ad₁.W g * A₁ i * ad₁.V g)
    (hPhase : IsSameGroupMPOPointwiseExactMPSPhase A₀ A₁ F₀ fd₀ F₁ fd₁) :
    groupCohomology.IsMulCoboundary₂
      ((fun p : G × G =>
          PermutationCochains.twoCochainEquiv.symm (ad₀.lSymbol fd₀) () p.1 p.2) /
       (fun p : G × G =>
          PermutationCochains.twoCochainEquiv.symm (ad₁.lSymbol fd₁) () p.1 p.2)) := by
  rcases hPhase with ⟨d, F, hF, fd, E₀, E₁, ⟨emb₀⟩, ⟨emb₁⟩, P, ⟨Q⟩⟩
  have hInj₀' : Kraus.IsInjective (rotatePhysical E₀ A₀) :=
    isInjective_kraus_isometry A₀ E₀ emb₀.isometry hInj₀
  have hInj₁' : Kraus.IsInjective (rotatePhysical E₁ A₁) :=
    isInjective_kraus_isometry A₁ E₁ emb₁.isometry hInj₁
  obtain ⟨hinv₀', ad₀', hl₀⟩ :=
    emb₀.exists_actionData_lSymbol_eq hInj₀ (NeZero.pos D₀) hinv₀ ad₀ hClosed₀
  obtain ⟨_, ad₁', hl₁⟩ :=
    emb₁.exists_actionData_lSymbol_eq hInj₁ (NeZero.pos D₁) hinv₁ ad₁ hClosed₁
  have hEnd : ∀ {D : ℕ} [NeZero D] (B : MPSTensor d D), Kraus.IsInjective B →
      IsGroundLine (LinearMap.toMatrix' (parentInteraction B 2)) B := fun B hB =>
    posSemidef_ground_line (posSemidef_toMatrix'_parentInteraction B 2) B
      (fun _ hN => hamiltonian_translationInvariant_parent_groundSpace_eq_span_mpv B hB hN)
      (fun N hN => by
        have : NeZero N := ⟨by omega⟩
        rw [hamiltonian_translationInvariant_parent_groundSpace_eq_span_mpv B hB hN]
        refine finrank_span_singleton fun hz => ?_
        obtain ⟨σ, hσ⟩ := exists_mpv_ne_zero_of_isInjective hB (by omega : 0 < N)
        exact hσ (congrFun (congrArg WithLp.ofLp hz) σ))
  convert Q.relative_lSymbol_endpoints_isMulCoboundary₂ hF fd hInj₀'.isNormal hInj₁'.isNormal
    (hEnd _ hInj₀') (hEnd _ hInj₁') hinv₀' ad₀' ad₁' using 1
  funext p; simp only [Pi.div_apply, hl₀ p.1 p.2, hl₁ p.1 p.2]

section GroupEndpoints

variable {r : ℕ} {G : Type} [Group G] {eG : G ≃ Fin r}
  {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ} (E₀ E₁ : ExactGroupMPOEndpoint eG Nf m)
  (hN : ∀ g h c, Nf (eG g) (eG h) c = if c = eG (g * h) then 1 else 0) (hm : ∀ a, m a = 1)

/-- **Multiplicity-one `ActionLMatrixGaugeEquiv` is equivalent to the relative `L`-symbol being a
multiplicative 2-coboundary.** Source: GLM23, `arXiv:2203.12563v3`, lines 593–605, 640–761. -/
theorem actionLMatrixGaugeEquiv_iff_relativeLSymbol_isMulCoboundary₂
    (hNormA₀ : Kraus.IsNormal E₀.A) (hNormA₁ : Kraus.IsNormal E₁.A) :
    ActionLMatrixGaugeEquiv (D₀ := fun _ : Fin 1 => E₀.D) (D₁ := fun _ : Fin 1 => E₁.D)
        (M := fun a _ _ => m a) E₀.WF (fun a _ _ => E₀.VA a) (fun a _ _ => E₀.WA a)
        E₁.WF (fun a _ _ => E₁.VA a) (fun a _ _ => E₁.WA a) ↔
      groupCohomology.IsMulCoboundary₂ (E₀.lSymbol hN hm / E₁.lSymbol hN hm) := by
  have hsub : ∀ a, Subsingleton (Fin (m a)) := fun a => Fin.subsingleton_iff_le_one.mpr (hm a).le
  let idx : ∀ a, Fin (m a) := fun a => ⟨0, by rw [hm]; omega⟩
  constructor
  · rintro ⟨Gmat, hG⟩
    have hent : ∀ a (M N : Matrix (Fin (m a)) (Fin (m a)) ℂ), M * N = 1 →
        M (idx a) (idx a) * N (idx a) (idx a) = 1 := fun a M N hMN => by
      have := congrFun (congrFun hMN (idx a)) (idx a)
      rwa [Matrix.mul_apply, Fintype.sum_subsingleton _ (idx a), Matrix.one_apply_eq] at this
    let u : G → ℂˣ := fun g =>
      ⟨(Gmat (eG g) 0 0 : Matrix _ _ ℂ) (idx (eG g)) (idx (eG g)),
       (((Gmat (eG g) 0 0)⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) (idx (eG g)) (idx (eG g)),
       hent _ _ _ (by exact_mod_cast Units.mul_inv (Gmat (eG g) 0 0)),
       hent _ _ _ (by exact_mod_cast Units.inv_mul (Gmat (eG g) 0 0))⟩
    refine ⟨u, fun g h => Units.ext ?_⟩
    have heq := hG (eG g) (eG h) (eG (g * h)) 0 0 0 (idx (eG g)) (idx (eG h)) (idx (eG (g * h)))
      ⟨0, by rw [hN]; simp⟩
    rw [Fintype.sum_subsingleton _ (idx (eG g)), Fintype.sum_subsingleton _ (idx (eG h)),
      Fintype.sum_subsingleton _ (idx (eG (g * h))),
      E₀.actionLMatrix_eq_lSymbol hNormA₀ hN hm, E₁.actionLMatrix_eq_lSymbol hNormA₁ hN hm] at heq
    have h1ne : ((E₁.lSymbol hN hm (g, h) : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
    have hune : (u (g * h) : ℂ) ≠ 0 := Units.ne_zero _
    have hinv : (u (g * h)).inv = (u (g * h) : ℂ)⁻¹ := Units.val_inv_eq_inv_val (u (g * h))
    simp only [Pi.div_apply, Units.val_mul, Units.val_div_eq_div_val]
    change (u h : ℂ) / (u (g * h) : ℂ) * (u g : ℂ) = _
    rw [heq]; change _ = (u g : ℂ) * (u h : ℂ) * (u (g * h)).inv * _ / _; rw [hinv]; field_simp
  · rintro ⟨u, hu⟩
    let Gmat : ∀ a (_ _ : Fin 1), GL (Fin (m a)) ℂ := fun a _ _ =>
      ⟨(u (eG.symm a) : ℂ) • 1, ((u (eG.symm a))⁻¹ : ℂ) • 1,
       by simp [smul_smul], by simp [smul_smul]⟩
    refine ⟨Gmat, fun a b c x y z i j k μ => ?_⟩
    obtain ⟨g, rfl⟩ := eG.surjective a; obtain ⟨h, rfl⟩ := eG.surjective b
    have hc : c = eG (g * h) := by
      by_contra hne
      exact (Fin.cast (show Nf (eG g) (eG h) c = 0 by rw [hN]; simp [hne]) μ).elim0
    subst hc
    rw [Fin.eq_zero x, Fin.eq_zero y, Fin.eq_zero z, Fintype.sum_subsingleton _ i,
      Fintype.sum_subsingleton _ j, Fintype.sum_subsingleton _ k,
      E₀.actionLMatrix_eq_lSymbol hNormA₀ hN hm, E₁.actionLMatrix_eq_lSymbol hNormA₁ hN hm]
    have hgh := congrArg Units.val (hu g h)
    simp only [Pi.div_apply, Units.val_mul, Units.val_div_eq_div_val] at hgh
    change (u h : ℂ) / (u (g * h) : ℂ) * (u g : ℂ) = _ at hgh
    have hinv : (((Gmat (eG (g * h)) 0 0)⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) k k = (u (g * h) : ℂ)⁻¹ := by
      change (((u (eG.symm (eG (g * h))))⁻¹ : ℂ) • (1 : Matrix _ _ ℂ)) k k = _; simp
    have h1ne : ((E₁.lSymbol hN hm (g, h) : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
    have hune : (u (g * h) : ℂ) ≠ 0 := Units.ne_zero _
    rw [hinv]; simp only [Gmat, Equiv.symm_apply_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one]
    rw [show ((E₀.lSymbol hN hm (g, h) : ℂˣ) : ℂ) =
        ((u h : ℂ) / (u (g * h) : ℂ) * (u g : ℂ)) * ((E₁.lSymbol hN hm (g, h) : ℂˣ) : ℂ) by
      rw [hgh, div_mul_cancel₀ _ h1ne]]
    field_simp

/-- **Cohomological identification of multiplicity-one `ActionLMatrixGaugeEquiv`:** under aligned
fusion associators, `ActionLMatrixGaugeEquiv` holds iff the relative class in `H²(G, ℂˣ)` vanishes.
Source: GLM23, `arXiv:2203.12563v3`, lines 593–605 and 640–761. -/
theorem actionLMatrixGaugeEquiv_iff_relativeLSymbol_H2π_eq_zero
    (hNormO₀ : ∀ a, Kraus.IsNormal (E₀.O a)) (hNormO₁ : ∀ a, Kraus.IsNormal (E₁.O a))
    (hNormA₀ : Kraus.IsNormal E₀.A) (hNormA₁ : Kraus.IsNormal E₁.A)
    (hω : (E₀.fusionData hN).omega = (E₁.fusionData hN).omega) :
    ActionLMatrixGaugeEquiv (D₀ := fun _ : Fin 1 => E₀.D) (D₁ := fun _ : Fin 1 => E₁.D)
        (M := fun a _ _ => m a) E₀.WF (fun a _ _ => E₀.VA a) (fun a _ _ => E₀.WA a)
        E₁.WF (fun a _ _ => E₁.VA a) (fun a _ _ => E₁.WA a) ↔
      groupCohomology.H2π (Rep.ofMulDistribMulAction G ℂˣ) (groupCohomology.cocyclesOfIsMulCocycle₂
        (ExactGroupMPOEndpoint.relativeCocycle E₀ E₁ hN hm hNormO₀ hNormO₁ hNormA₀ hNormA₁ hω)) =
        0 :=
  (actionLMatrixGaugeEquiv_iff_relativeLSymbol_isMulCoboundary₂ E₀ E₁ hN hm hNormA₀ hNormA₁).trans
    (H2π_eq_zero_iff_isMulCoboundary₂ _).symm

include hm in
/-- **`arbitraryPhysicalMixedMPO` forms a one-site injective normal `GroupFamily` representation**
carrying closed group `FusionData`, fixing both embedded endpoint states, and admitting
`EndpointFusionEmbedding` for both endpoints. Source: GLM23, §5, lines 1582–1689. -/
theorem groupFamily_arbitraryPhysicalMixedMPO_isNormalRepresentation
    (hInj₀ : Kraus.IsInjective E₀.A) (hInj₁ : Kraus.IsInjective E₁.A)
    (hInjP₀ : ∀ a, Kraus.IsInjective (polarSupportMPO E₀.A (E₀.O a)))
    (hInjP₁ : ∀ a, Kraus.IsInjective (polarSupportMPO E₁.A (E₁.O a)))
    (hL : ∀ a b,
      actionLMatrix (D := fun _ : Fin 1 => E₀.D) (M := fun c _ _ => m c) E₀.WF
          (fun c _ _ => E₀.VA c) (fun c _ _ => E₀.WA c) a b 0 0 =
        actionLMatrix (D := fun _ : Fin 1 => E₁.D) (M := fun c _ _ => m c) E₁.WF
          (fun c _ _ => E₁.VA c) (fun c _ _ => E₁.WA c) a b 0 0) :
    let Omix := fun a => arbitraryPhysicalMixedMPO E₀.A E₁.A (E₀.O a) (E₁.O a)
      (E₀.VA a) (E₁.VA a) (E₀.WA a) (E₁.WA a)
    let Fmix := groupFamilyOfEquiv eG (fun a => Nat.add_pos_left (E₀.hχ a) (E₁.χ a)) Omix
    let fdMix := fusionData_arbitraryPhysicalMixedMPO E₀ E₁ hN hInj₀ hInj₁ hL
    Fmix.IsNormalRepresentation ∧ (∀ g, Kraus.IsInjective (Fmix.tensor g)) ∧ fdMix.IsClosed ∧
      (∀ g, FixesMPV (Fmix.tensor g)
        (rotatePhysical (commonPhysicalEmbeddingLeft E₁.d E₁.D E₀.A) E₀.A)) ∧
      (∀ g, FixesMPV (Fmix.tensor g)
        (rotatePhysical (commonPhysicalEmbeddingRight E₀.d E₀.D E₁.A) E₁.A)) ∧
      Nonempty (EndpointFusionEmbedding E₀.A E₀.groupFamily (E₀.fusionData hN) Fmix fdMix
        (commonPhysicalEmbeddingLeft E₁.d E₁.D E₀.A)) ∧
      Nonempty (EndpointFusionEmbedding E₁.A E₁.groupFamily (E₁.fusionData hN) Fmix fdMix
        (commonPhysicalEmbeddingRight E₀.d E₀.D E₁.A)) := by
  let Omix := fun a => arbitraryPhysicalMixedMPO E₀.A E₁.A (E₀.O a) (E₁.O a) (E₀.VA a) (E₁.VA a)
    (E₀.WA a) (E₁.WA a)
  let hχMix : ∀ a, 0 < E₀.χ a + E₁.χ a := fun a => Nat.add_pos_left (E₀.hχ a) (E₁.χ a)
  let VFmix := fun a b c μ => mixedEndpointMPOFusionAnalysis (E₀.VF a b c μ) (E₁.VF a b c μ)
  let WFmix := fun a b c μ => mixedEndpointMPOFusionSynthesis (E₀.WF a b c μ) (E₁.WF a b c μ)
  have hFmix : ∀ a b, IsBiorthogonalDecomposition (mulTensor (Omix a) (Omix b))
      (fun q : (c : Fin r) × Fin (Nf a b c) => Omix q.1)
      (fun q => VFmix a b q.1 q.2) (fun q => WFmix a b q.1 q.2) :=
    fun a b => isBiorthogonalDecomposition_arbitraryPhysicalMixedMPO E₀.O E₁.O E₀.A E₁.A E₀.VF
      E₀.WF E₀.VA E₀.WA E₁.VF E₁.WF E₁.VA E₁.WA E₀.hF E₀.hA E₁.hF E₁.hA hInj₀ hInj₁
      (NeZero.pos E₀.D) (NeZero.pos E₁.D) a b (hL a b)
  have hInjMix : ∀ a, Kraus.IsInjective (Omix a) := fun a => by
    let e : Fin 1 ≃ Fin (m a) := finCongr (hm a).symm
    change Kraus.IsInjective (arbitraryPhysicalMixedMPO E₀.A E₁.A (E₀.O a) (E₁.O a) (E₀.VA a)
      (E₁.VA a) (E₀.WA a) (E₁.WA a))
    rw [arbitraryPhysicalMixedMPO, mixedEndpointMPO_eq_reindex_mult e]
    exact isInjective_arbitraryPhysicalMixedMPO_of_multiplicity_one E₀.A E₁.A (E₀.O a) (E₁.O a)
      (E₀.VA a ∘ e) (E₁.VA a ∘ e) (E₀.WA a ∘ e) (E₁.WA a ∘ e) hInj₀ hInj₁ (hInjP₀ a) (hInjP₁ a)
      ⟨fun i => (E₀.hA a).retract (e i),
        fun i j h => (E₀.hA a).orthogonal (e i) (e j) (e.injective.ne h),
        fun p => by rw [(E₀.hA a).letter p]; exact (e.sum_comp _).symm⟩
      ⟨fun i => (E₁.hA a).retract (e i),
        fun i j h => (E₁.hA a).orthogonal (e i) (e j) (e.injective.ne h),
        fun p => by rw [(E₁.hA a).letter p]; exact (e.sum_comp _).symm⟩
  let embL := endpointFusionEmbedding_arbitraryPhysicalMixedMPO_left E₀ E₁ hN hInj₀ hInj₁ hL
  let embR := endpointFusionEmbedding_arbitraryPhysicalMixedMPO_right E₀ E₁ hN hInj₀ hInj₁ hL
  exact ⟨isNormalRepresentation_of_groupBiorthogonal eG hχMix Omix (fun a => (hInjMix a).isNormal)
      hN VFmix WFmix hFmix, fun g => hInjMix (eG g),
    isClosed_fusionDataOfGroupBiorthogonal eG hχMix Omix hN VFmix WFmix hFmix,
    (embL.exists_actionData_lSymbol_eq hInj₀ (NeZero.pos E₀.D) (E₀.fixesMPV hm)
      (E₀.actionData hm) (E₀.actTensor_eq hm)).1,
    (embR.exists_actionData_lSymbol_eq hInj₁ (NeZero.pos E₁.D) (E₁.fixesMPV hm)
      (E₁.actionData hm) (E₁.actTensor_eq hm)).1, ⟨embL⟩, ⟨embR⟩⟩

/-- **Unified `↔` phase classification for finite-group MPO-symmetric injective MPS** in the
pointwise-normal exact-MPS regime (arbitrary physical spaces and positive bond dimensions).
Source: GLM23, `arXiv:2203.12563v3`, §5 (`defphase`); SPC11, `arXiv:1010.3732`, §II.F.2. -/
theorem group_injective_mpo_pointwiseExactMPS_phase_classification_iff
    {dual : Fin r → Fin r} (hdual : Function.Involutive dual)
    (hAdm₀ : E₀.IsAdmissible dual) (hAdm₁ : E₁.IsAdmissible dual) :
    (ActionLMatrixGaugeEquiv (D₀ := fun _ : Fin 1 => E₀.D) (D₁ := fun _ : Fin 1 => E₁.D)
        (M := fun a _ _ => m a) E₀.WF (fun a _ _ => E₀.VA a) (fun a _ _ => E₀.WA a)
        E₁.WF (fun a _ _ => E₁.VA a) (fun a _ _ => E₁.WA a) ↔
      IsSameGroupMPOPointwiseExactMPSPhase E₀.A E₁.A E₀.groupFamily (E₀.fusionData hN)
        E₁.groupFamily (E₁.fusionData hN)) ∧
    (groupCohomology.IsMulCoboundary₂ (E₀.lSymbol hN hm / E₁.lSymbol hN hm) ↔
      IsSameGroupMPOPointwiseExactMPSPhase E₀.A E₁.A E₀.groupFamily (E₀.fusionData hN)
        E₁.groupFamily (E₁.fusionData hN)) := by
  have : Finite G := Finite.of_equiv (Fin r) eG.symm
  have hEquiv := actionLMatrixGaugeEquiv_iff_relativeLSymbol_isMulCoboundary₂ E₀ E₁ hN hm
    hAdm₀.isInjective.isNormal hAdm₁.isInjective.isNormal
  have hMain : ActionLMatrixGaugeEquiv (D₀ := fun _ : Fin 1 => E₀.D) (D₁ := fun _ : Fin 1 => E₁.D)
      (M := fun a _ _ => m a) E₀.WF (fun a _ _ => E₀.VA a) (fun a _ _ => E₀.WA a)
      E₁.WF (fun a _ _ => E₁.VA a) (fun a _ _ => E₁.WA a) ↔
      IsSameGroupMPOPointwiseExactMPSPhase E₀.A E₁.A E₀.groupFamily (E₀.fusionData hN)
        E₁.groupFamily (E₁.fusionData hN) := by
    constructor
    · intro hL
      obtain ⟨lam₀, hlam₀, hGram₀⟩ := hAdm₀.scalarGram
      obtain ⟨lam₁, hlam₁, hGram₁⟩ := hAdm₁.scalarGram
      obtain ⟨VA₁b, WA₁b, hA₁b, hLb⟩ := exists_regauged_actionLMatrix_eq_of_gaugeEquiv
        (O₁ := E₁.O) (A₁ := fun _ : Fin 1 => E₁.A) (fun a _ => singleBlockBiorthogonal (E₁.hA a)) hL
      let E₁' := E₁.withState E₁.A (fun a => VA₁b a 0 0) (fun a => WA₁b a 0 0) fun a =>
        ⟨fun i => (hA₁b a 0).retract ⟨0, i⟩,
         fun i j hij => (hA₁b a 0).orthogonal ⟨0, i⟩ ⟨0, j⟩ fun h' => hij (by simpa using h'),
         fun p => by rw [(hA₁b a 0).letter p, Fintype.sum_sigma, Fin.sum_univ_one]⟩
      have hL' : ∀ a b,
          actionLMatrix (D := fun _ : Fin 1 => E₀.D) (M := fun c _ _ => m c) E₀.WF
              (fun c _ _ => E₀.VA c) (fun c _ _ => E₀.WA c) a b 0 0 =
            actionLMatrix (D := fun _ : Fin 1 => E₁'.D) (M := fun c _ _ => m c) E₁'.WF
              (fun c _ _ => E₁'.VA c) (fun c _ _ => E₁'.WA c) a b 0 0 := fun a b => by
        rw [show (fun c (_ _ : Fin 1) => E₁'.VA c) = VA₁b from
              funext fun _ => funext fun x => funext fun y => by rw [Fin.eq_zero x, Fin.eq_zero y],
            show (fun c (_ _ : Fin 1) => E₁'.WA c) = WA₁b from
              funext fun _ => funext fun x => funext fun y => by rw [Fin.eq_zero x, Fin.eq_zero y]]
        exact hLb a b 0 0
      obtain ⟨hRepMix, -, -, -, -, hEmb₀, hEmb₁⟩ :=
        groupFamily_arbitraryPhysicalMixedMPO_isNormalRepresentation E₀ E₁' hN hm
          hAdm₀.isInjective hAdm₁.isInjective hAdm₀.isInjectivePolar hAdm₁.isInjectivePolar hL'
      have hstar := union_adjoint_arbitraryPhysicalMixedMPO_of_scalarGram E₀.A E₁'.A E₀.O E₁'.O
        E₀.VA E₁'.VA E₀.WA E₁'.WA hlam₀ hlam₁ hGram₀ hGram₁ hm E₀.hA E₁'.hA hdual
        hAdm₀.isPeriodicAdjoint hAdm₁.isPeriodicAdjoint hAdm₀.isNormalO hAdm₁.isNormalO E₀.hχ E₁'.hχ
      exact ⟨(((E₀.D + E₁.D) * (E₀.D + E₁.D)) + E₀.d) + E₁.d, _, hRepMix,
        fusionData_arbitraryPhysicalMixedMPO E₀ E₁' hN hAdm₀.isInjective hAdm₁.isInjective hL',
        commonPhysicalEmbeddingLeft E₁.d E₁.D E₀.A, commonPhysicalEmbeddingRight E₀.d E₀.D E₁.A,
        hEmb₀, hEmb₁,
        (arbitraryPhysicalMixedCanonicalParentPath E₀.A E₁'.A E₀.O E₁'.O E₀.VA E₁'.VA E₀.WA E₁'.WA
          hAdm₀.isInjective hAdm₁.isInjective E₀.hA E₁'.hA hstar).toGroupPath eG
            (fun a => Nat.add_pos_left (E₀.hχ a) (E₁.χ a)),
        ⟨arbitraryPhysicalMixedCanonicalParentPath_toPointwise eG E₀.A E₁'.A E₀.O E₁'.O
          E₀.VA E₁'.VA E₀.WA E₁'.WA (fun a => Nat.add_pos_left (E₀.hχ a) (E₁.χ a))
          hAdm₀.isInjective hAdm₁.isInjective E₀.hA E₁'.hA hstar⟩⟩
    · intro hPhase
      exact hEquiv.mpr (hPhase.relative_lSymbol_isMulCoboundary₂ hAdm₀.isInjective hAdm₁.isInjective
        (E₀.fixesMPV hm) (E₁.fixesMPV hm) (E₀.actionData hm) (E₁.actionData hm)
        (E₀.actTensor_eq hm) (E₁.actTensor_eq hm))
  exact ⟨hMain, hEquiv.symm.trans hMain⟩

/-- **Cohomological `H²(G, ℂˣ)` `↔` phase classification** under aligned fusion associators
`(E₀.fusionData hN).omega = (E₁.fusionData hN).omega` (GLM23's `F⁰ = F¹`).
Source: GLM23, `arXiv:2203.12563v3`, §5, `defphase`, lines 1252–1273 and 1582–1692. -/
theorem group_injective_mpo_pointwiseExactMPS_phase_classification_H2π_iff
    {dual : Fin r → Fin r} (hdual : Function.Involutive dual)
    (hAdm₀ : E₀.IsAdmissible dual) (hAdm₁ : E₁.IsAdmissible dual)
    (hω : (E₀.fusionData hN).omega = (E₁.fusionData hN).omega) :
    groupCohomology.H2π (Rep.ofMulDistribMulAction G ℂˣ) (groupCohomology.cocyclesOfIsMulCocycle₂
        (ExactGroupMPOEndpoint.relativeCocycle E₀ E₁ hN hm hAdm₀.isNormalO hAdm₁.isNormalO
          hAdm₀.isInjective.isNormal hAdm₁.isInjective.isNormal hω)) = 0 ↔
      IsSameGroupMPOPointwiseExactMPSPhase E₀.A E₁.A E₀.groupFamily (E₀.fusionData hN)
        E₁.groupFamily (E₁.fusionData hN) :=
  (H2π_eq_zero_iff_isMulCoboundary₂ _).trans
    (group_injective_mpo_pointwiseExactMPS_phase_classification_iff E₀ E₁ hN hm hdual hAdm₀ hAdm₁).2

/-- **Fixed common physical space and common MPO specialization:** for two injective states sharing
the physical space and normal finite-group MPO representation of `E₀`, vanishing of the relative
class in `H²(G, ℂˣ)` is equivalent to `IsSameGroupMPOPointwiseExactMPSPhase`, and any direct
un-embedded pointwise-normal exact-MPS path on `Fin E₀.d` witnesses this equivalence.
Source: GLM23, `arXiv:2203.12563v3`, §5, lines 1324–1331. -/
theorem group_injective_mpo_commonSpace_pointwiseExactMPS_phase_classification_iff
    {D₁ : ℕ} [NeZero D₁] (A₁ : MPSTensor E₀.d D₁)
    (VA₁ : ∀ a, Fin (m a) → Matrix (Fin D₁) (Fin (E₀.χ a * D₁)) ℂ)
    (WA₁ : ∀ a, Fin (m a) → Matrix (Fin (E₀.χ a * D₁)) (Fin D₁) ℂ)
    (hA₁ : ∀ a, IsBiorthogonalDecomposition (actTensor (E₀.O a) A₁) (fun _ : Fin (m a) => A₁)
      (VA₁ a) (WA₁ a)) {dual : Fin r → Fin r} (hdual : Function.Involutive dual)
    (hAdm₀ : E₀.IsAdmissible dual) (hAdm₁ : (E₀.withState A₁ VA₁ WA₁ hA₁).IsAdmissible dual) :
    let E₁ := E₀.withState A₁ VA₁ WA₁ hA₁
    (groupCohomology.H2π (Rep.ofMulDistribMulAction G ℂˣ) (groupCohomology.cocyclesOfIsMulCocycle₂
        (ExactGroupMPOEndpoint.relativeCocycle E₀ E₁ hN hm hAdm₀.isNormalO hAdm₁.isNormalO
          hAdm₀.isInjective.isNormal hAdm₁.isInjective.isNormal rfl)) = 0 ↔
      IsSameGroupMPOPointwiseExactMPSPhase E₀.A A₁ E₀.groupFamily (E₀.fusionData hN)
        E₀.groupFamily (E₀.fusionData hN)) ∧
    (∀ P : TNLean.MPS.MPOExactGroundPathClass.MPOSymmetricGappedInteractionPath E₀.groupFamily
        (LinearMap.toMatrix' (parentInteraction E₀.A 2))
        (LinearMap.toMatrix' (parentInteraction A₁ 2)),
      Nonempty (MPOPointwiseNormalMPSGroundPath P) →
        IsSameGroupMPOPointwiseExactMPSPhase E₀.A A₁ E₀.groupFamily (E₀.fusionData hN)
          E₀.groupFamily (E₀.fusionData hN)) := by
  let E₁ := E₀.withState A₁ VA₁ WA₁ hA₁
  refine ⟨group_injective_mpo_pointwiseExactMPS_phase_classification_H2π_iff
    E₀ E₁ hN hm hdual hAdm₀ hAdm₁ rfl, fun P hQ => ?_⟩
  refine ⟨E₀.d, E₀.groupFamily,
    isNormalRepresentation_of_groupBiorthogonal eG E₀.hχ E₀.O hAdm₀.isNormalO hN E₀.VF E₀.WF E₀.hF,
    E₀.fusionData hN, 1, 1, ⟨EndpointFusionEmbedding.refl E₀.A E₀.groupFamily (E₀.fusionData hN)⟩,
    ⟨EndpointFusionEmbedding.refl A₁ E₀.groupFamily (E₀.fusionData hN)⟩, ?_⟩
  rw [rotatePhysical_one, rotatePhysical_one]; exact ⟨P, hQ⟩

end GroupEndpoints
end MPSTensor.MPOSymmetry
