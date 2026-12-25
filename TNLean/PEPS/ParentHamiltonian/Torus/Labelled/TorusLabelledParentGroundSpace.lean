/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Torus.Labelled.TorusLabelledPlaquetteParent
import TNLean.PEPS.ParentHamiltonian.Torus.Labelled.TorusLabelledParentSpanning
import TNLean.PEPS.Injectivity.TorusSector.GInjectiveTorusSectorCount
import TNLean.PEPS.Injectivity.Closure.PairConjugacyCentralizer
import TNLean.PEPS.Injectivity.CutSpace.DependentCutBondSupport
import TNLean.PEPS.ParentHamiltonian.Torus.Labelled.TorusLabelledFluxDetection

/-!
# Full labelled-bond torus plaquette parent ground space and dimension (`width, height ≥ 2`)

For every finite group `G`, every semi-regular representation `U`, every `G`-injective four-leg
site tensor `a`, and every labelled-bond torus `TorusLabelledBond width height` with
`width, height ≥ 2` (including parallel-bond tori `2 × 2`, `2 × h`, and `w × 2`):
* The kernel of any complete positive four-spin labelled plaquette parent Hamiltonian equals the
  span of the commuting torus closures `torusGClosure U a g h` (`Commute g h`).
* The ground-space dimension equals the number of simultaneous conjugacy classes of commuting pairs
  in `G × G` (equivalently, the sum of conjugacy-class counts of centralizers).
* A torus closure `torusGClosure U a g h` lies in the total plaquette parent kernel if and only if
  `Commute g h` (without any `G`-isometry hypothesis).

No `width, height ≥ 3` restriction, no `G`-isometry, and no unitarity assumption on `U` is used.
Specializations to the regular representation `leftRegularMatrix G` and to the canonical plaquette
projector Hamiltonian `torusLabelledPlaquetteProjector` are provided directly.

Source: Schuch, Cirac, and Pérez-García (SCP10), arXiv:1001.3807, Theorems 5.5, 5.7, and 5.9,
`Papers/1001.3807/paper_v3.tex`, lines 1421–1621.
-/

@[expose] public section

noncomputable section
open scoped BigOperators Matrix ComplexOrder
open TNLean.Network.DependentBondNetwork TNLean.PEPS.DependentBondNetwork

namespace TNLean.PEPS

section LabelledMain

variable {width height : ℕ} [NeZero width] [NeZero height]
variable [Fact (1 < width)] [Fact (1 < height)]
variable {G V : Type*} [Group G] [Fintype V] {d : ℕ}
local notation "TV" => TorusVertex width height
local notation "TB" => TorusLabelledBond width height
local notation "tTail" => torusLabelledBondTail (width := width) (height := height)
local notation "tHead" => torusLabelledBondHead (width := width) (height := height)
local notation "PR" => torusLabelledPlaquetteRegion (width := width) (height := height)
local notation "RP" => RegionPhysicalConfig (d := d)

private theorem posSemidef_labelledPlaquetteTerm
    {a : V → V → V → V → Fin d → ℂ}
    (P : (q : TV) → Matrix (RP (PR q)) (RP (PR q)) ℂ)
    (hP : ∀ q, IsTorusLabelledPlaquetteParent a q (P q)) (q : TV) :
    ((ManyBody.Interaction.ofPlace (X := fun _ ↦ Fin d)
      torusLabelledPlaquetteRegion P).term q).PosSemidef := by
  change (ManyBody.place (X := fun _ ↦ Fin d) (PR q) (P q)).PosSemidef
  exact ManyBody.posSemidef_place (hP q).1

variable [DecidableEq V]

/-! ### Commuting closures lie in the labelled plaquette parent kernel -/

/-- Every commuting torus closure is annihilated by every complete positive labelled plaquette
parent Hamiltonian for all `width, height ≥ 2`. Only virtual `G`-invariance is required.
Source: SCP10, Theorem 5.5, `Papers/1001.3807/paper_v3.tex`, lines 1421–1460. -/
theorem commutingClosureSpan_le_torusLabelledPlaquetteParentKernel
    (U : G →* Matrix V V ℂ) (a : V → V → V → V → Fin d → ℂ)
    (ha : ∀ g, siteMap a ∘ₗ torusLegRep U g = siteMap a)
    (P : (q : TV) → Matrix (RP (PR q)) (RP (PR q)) ℂ)
    (hP : ∀ q, IsTorusLabelledPlaquetteParent a q (P q)) :
    Submodule.span ℂ (Set.range (fun p : {p : G × G // Commute p.1 p.2} ↦
        torusGClosure (width := width) (height := height) U a p.val.1 p.val.2)) ≤
      (Matrix.mulVecLin (ManyBody.Interaction.ofPlace (X := fun _ ↦ Fin d)
        torusLabelledPlaquetteRegion P).hamiltonian).ker := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨⟨g, h⟩, hgh⟩, rfl⟩
  change (ManyBody.Interaction.ofPlace (X := fun _ ↦ Fin d)
      torusLabelledPlaquetteRegion P).hamiltonian *ᵥ
    torusGClosure (width := width) (height := height) U a g h = 0
  rw [ManyBody.Interaction.hamiltonian_mulVec_eq_zero_iff (posSemidef_labelledPlaquetteTerm P hP)]
  exact fun q ↦ torusLabelledPlaquetteParent_annihilates_commutingClosure U a ha hgh q (P q) (hP q)

/-! ### Full kernel characterization and ground-space dimension (`width, height ≥ 2`) -/

/-- **SCP10 Theorem 5.7 on all labelled-bond tori `width, height ≥ 2` (semi-regular
representation):** the kernel of any complete positive four-spin labelled plaquette parent
Hamiltonian equals the span of the commuting torus closures `torusGClosure U a g h`, without
unitarity, `G`-isometry, or `width, height ≥ 3`.
Source: SCP10, Theorem 5.7, `Papers/1001.3807/paper_v3.tex`, lines 1526–1560. -/
theorem IsGInjective.torusLabelledPlaquetteParentKernel_eq_commutingClosureSpan_of_isSemiRegular
    [Finite G] {U : G →* Matrix V V ℂ} {a : V → V → V → V → Fin d → ℂ}
    (ha : IsGInjective (torusLegRep U) (siteMap a))
    (hU : Representation.IsSemiRegular (Matrix.toLinAlgEquiv'.toMonoidHom.comp U))
    (P : (q : TV) → Matrix (RP (PR q)) (RP (PR q)) ℂ)
    (hP : ∀ q, IsTorusLabelledPlaquetteParent a q (P q)) :
    (Matrix.mulVecLin (ManyBody.Interaction.ofPlace (X := fun _ ↦ Fin d)
        torusLabelledPlaquetteRegion P).hamiltonian).ker =
      Submodule.span ℂ (Set.range (fun p : {p : G × G // Commute p.1 p.2} ↦
        torusGClosure (width := width) (height := height) U a p.val.1 p.val.2)) :=
  le_antisymm
    (ha.torusLabelledPlaquetteParent_le_commutingClosureSpan_of_isSemiRegular hU P hP)
    (commutingClosureSpan_le_torusLabelledPlaquetteParentKernel U a ha.invariant P hP)

/-- **SCP10 Theorem 5.7 on all labelled-bond tori `width, height ≥ 2` (regular representation):**
the kernel of any complete positive four-spin labelled plaquette parent Hamiltonian equals the
span of the commuting regular torus closures.
Source: SCP10, Theorem 5.7, `Papers/1001.3807/paper_v3.tex`, lines 1526–1560. -/
theorem IsGInjective.torusLabelledPlaquetteParentKernel_eq_commutingClosureSpan
    [Fintype G] [DecidableEq G] {a : G → G → G → G → Fin d → ℂ}
    (ha : IsGInjective (torusLegRep (leftRegularMatrix G)) (siteMap a))
    (P : (q : TV) → Matrix (RP (PR q)) (RP (PR q)) ℂ)
    (hP : ∀ q, IsTorusLabelledPlaquetteParent a q (P q)) :
    (Matrix.mulVecLin (ManyBody.Interaction.ofPlace (X := fun _ ↦ Fin d)
        torusLabelledPlaquetteRegion P).hamiltonian).ker =
      Submodule.span ℂ (Set.range (fun p : {p : G × G // Commute p.1 p.2} ↦
        torusGClosure (width := width) (height := height)
          (leftRegularMatrix G) a p.val.1 p.val.2)) :=
  ha.torusLabelledPlaquetteParentKernel_eq_commutingClosureSpan_of_isSemiRegular
    (isSemiRegular_leftRegularMatrix (G := G)) P hP

/-- **SCP10 Theorem 5.9 on all labelled-bond tori `width, height ≥ 2` (semi-regular
representation):** the ground-space dimension of any complete positive four-spin labelled
plaquette parent Hamiltonian equals the number of simultaneous conjugacy classes of commuting
pairs in `G × G`.
Source: SCP10, Theorem 5.9, `Papers/1001.3807/paper_v3.tex`, lines 1582–1621. -/
theorem IsGInjective.finrank_torusLabelledPlaquetteParentKernel_of_isSemiRegular
    [Finite G] {U : G →* Matrix V V ℂ} {a : V → V → V → V → Fin d → ℂ}
    (ha : IsGInjective (torusLegRep U) (siteMap a))
    (hU : Representation.IsSemiRegular (Matrix.toLinAlgEquiv'.toMonoidHom.comp U))
    (P : (q : TV) → Matrix (RP (PR q)) (RP (PR q)) ℂ)
    (hP : ∀ q, IsTorusLabelledPlaquetteParent a q (P q)) :
    Module.finrank ℂ (Matrix.mulVecLin (ManyBody.Interaction.ofPlace (X := fun _ ↦ Fin d)
        torusLabelledPlaquetteRegion P).hamiltonian).ker =
      Nat.card (CommutingPairConjugacyClass G) := by
  rw [ha.torusLabelledPlaquetteParentKernel_eq_commutingClosureSpan_of_isSemiRegular hU P hP,
    range_torusGClosure_commuting_eq_range_torusGClosureClass U a ha.invariant]
  exact ha.finrank_span_torusGClosureClass_commuting_of_isSemiRegular hU

/-- Centralizer-sum form of the labelled-bond plaquette parent ground-space dimension for all
`width, height ≥ 2` and every semi-regular representation `U`.
Source: SCP10, Theorem 5.9, `Papers/1001.3807/paper_v3.tex`, lines 1582–1621. -/
theorem
    IsGInjective.finrank_torusLabelledPlaquetteParentKernel_eq_sum_card_centralizer_of_isSemiRegular
    [Fintype G] {U : G →* Matrix V V ℂ} {a : V → V → V → V → Fin d → ℂ}
    (ha : IsGInjective (torusLegRep U) (siteMap a))
    (hU : Representation.IsSemiRegular (Matrix.toLinAlgEquiv'.toMonoidHom.comp U))
    (P : (q : TV) → Matrix (RP (PR q)) (RP (PR q)) ℂ)
    (hP : ∀ q, IsTorusLabelledPlaquetteParent a q (P q)) :
    Module.finrank ℂ (Matrix.mulVecLin (ManyBody.Interaction.ofPlace (X := fun _ ↦ Fin d)
        torusLabelledPlaquetteRegion P).hamiltonian).ker =
      open Classical in
      ∑ C : ConjClasses G, Nat.card (ConjClasses (Subgroup.centralizer ({C.out} : Set G))) := by
  rw [ha.finrank_torusLabelledPlaquetteParentKernel_of_isSemiRegular hU P hP]
  exact card_commutingPairConjugacyClass_eq_sum_card_centralizer

/-- **SCP10 Theorem 5.9 on all labelled-bond tori `width, height ≥ 2` (regular representation):**
the ground-space dimension of any complete positive four-spin labelled plaquette parent
Hamiltonian equals the number of simultaneous conjugacy classes of commuting pairs in `G × G`.
Source: SCP10, Theorem 5.9, `Papers/1001.3807/paper_v3.tex`, lines 1582–1621. -/
theorem IsGInjective.finrank_torusLabelledPlaquetteParentKernel
    [Fintype G] [DecidableEq G] {a : G → G → G → G → Fin d → ℂ}
    (ha : IsGInjective (torusLegRep (leftRegularMatrix G)) (siteMap a))
    (P : (q : TV) → Matrix (RP (PR q)) (RP (PR q)) ℂ)
    (hP : ∀ q, IsTorusLabelledPlaquetteParent a q (P q)) :
    Module.finrank ℂ (Matrix.mulVecLin (ManyBody.Interaction.ofPlace (X := fun _ ↦ Fin d)
        torusLabelledPlaquetteRegion P).hamiltonian).ker =
      Nat.card (CommutingPairConjugacyClass G) :=
  ha.finrank_torusLabelledPlaquetteParentKernel_of_isSemiRegular
    (isSemiRegular_leftRegularMatrix (G := G)) P hP

/-- Centralizer-sum form of the regular labelled-bond plaquette parent ground-space dimension for
all `width, height ≥ 2`. Source: SCP10, Theorem 5.9, lines 1582–1621. -/
theorem IsGInjective.finrank_torusLabelledPlaquetteParentKernel_eq_sum_card_centralizer
    [Fintype G] [DecidableEq G] {a : G → G → G → G → Fin d → ℂ}
    (ha : IsGInjective (torusLegRep (leftRegularMatrix G)) (siteMap a))
    (P : (q : TV) → Matrix (RP (PR q)) (RP (PR q)) ℂ)
    (hP : ∀ q, IsTorusLabelledPlaquetteParent a q (P q)) :
    Module.finrank ℂ (Matrix.mulVecLin (ManyBody.Interaction.ofPlace (X := fun _ ↦ Fin d)
        torusLabelledPlaquetteRegion P).hamiltonian).ker =
      open Classical in
      ∑ C : ConjClasses G, Nat.card (ConjClasses (Subgroup.centralizer ({C.out} : Set G))) := by
  refine (ha.finrank_torusLabelledPlaquetteParentKernel P hP).trans
    ((card_commutingPairConjugacyClass_eq_sum_card_centralizer (G := G)).trans ?_)
  exact congrArg (fun inst : Fintype (ConjClasses G) ↦
      @Finset.sum _ _ _ (@Finset.univ _ inst)
        fun C : ConjClasses G ↦ Nat.card (ConjClasses (Subgroup.centralizer ({C.out} : Set G))))
    (Subsingleton.elim _ _)

/-! ### Canonical plaquette projector Hamiltonian corollaries (`width, height ≥ 2`) -/

/-- Canonical labelled plaquette projector Hamiltonian kernel equality for all `width, height ≥ 2`
and every semi-regular representation `U`. Source: SCP10, Theorem 5.7. -/
theorem IsGInjective.torusLabelledPlaquetteProjector_ker_eq_commutingClosureSpan_of_isSemiRegular
    [Finite G] {U : G →* Matrix V V ℂ} {a : V → V → V → V → Fin d → ℂ}
    (ha : IsGInjective (torusLegRep U) (siteMap a))
    (hU : Representation.IsSemiRegular (Matrix.toLinAlgEquiv'.toMonoidHom.comp U)) :
    (Matrix.mulVecLin (ManyBody.Interaction.ofPlace (X := fun _ ↦ Fin d)
        torusLabelledPlaquetteRegion
        (torusLabelledPlaquetteProjector (width := width) (height := height) a)).hamiltonian).ker =
      Submodule.span ℂ (Set.range (fun p : {p : G × G // Commute p.1 p.2} ↦
        torusGClosure (width := width) (height := height) U a p.val.1 p.val.2)) :=
  ha.torusLabelledPlaquetteParentKernel_eq_commutingClosureSpan_of_isSemiRegular hU
    (torusLabelledPlaquetteProjector a) (isTorusLabelledPlaquetteParent_projector a)

/-- Canonical labelled plaquette projector Hamiltonian ground-space dimension for all
`width, height ≥ 2` and every semi-regular representation `U`. Source: SCP10, Theorem 5.9. -/
theorem IsGInjective.finrank_torusLabelledPlaquetteProjector_ker_of_isSemiRegular
    [Finite G] {U : G →* Matrix V V ℂ} {a : V → V → V → V → Fin d → ℂ}
    (ha : IsGInjective (torusLegRep U) (siteMap a))
    (hU : Representation.IsSemiRegular (Matrix.toLinAlgEquiv'.toMonoidHom.comp U)) :
    Module.finrank ℂ (Matrix.mulVecLin (ManyBody.Interaction.ofPlace (X := fun _ ↦ Fin d)
        torusLabelledPlaquetteRegion
        (torusLabelledPlaquetteProjector (width := width) (height := height) a)).hamiltonian).ker =
      Nat.card (CommutingPairConjugacyClass G) :=
  ha.finrank_torusLabelledPlaquetteParentKernel_of_isSemiRegular hU
    (torusLabelledPlaquetteProjector a) (isTorusLabelledPlaquetteParent_projector a)

/-- Canonical labelled plaquette projector Hamiltonian kernel equality for all `width, height ≥ 2`
(regular representation). Source: SCP10, Theorem 5.7. -/
theorem IsGInjective.torusLabelledPlaquetteProjector_ker_eq_commutingClosureSpan
    [Fintype G] [DecidableEq G] {a : G → G → G → G → Fin d → ℂ}
    (ha : IsGInjective (torusLegRep (leftRegularMatrix G)) (siteMap a)) :
    (Matrix.mulVecLin (ManyBody.Interaction.ofPlace (X := fun _ ↦ Fin d)
        torusLabelledPlaquetteRegion
        (torusLabelledPlaquetteProjector (width := width) (height := height) a)).hamiltonian).ker =
      Submodule.span ℂ (Set.range (fun p : {p : G × G // Commute p.1 p.2} ↦
        torusGClosure (width := width) (height := height)
          (leftRegularMatrix G) a p.val.1 p.val.2)) :=
  ha.torusLabelledPlaquetteParentKernel_eq_commutingClosureSpan
    (torusLabelledPlaquetteProjector a) (isTorusLabelledPlaquetteParent_projector a)

/-- Canonical labelled plaquette projector Hamiltonian ground-space dimension for all
`width, height ≥ 2` (regular representation). Source: SCP10, Theorem 5.9. -/
theorem IsGInjective.finrank_torusLabelledPlaquetteProjector_ker
    [Fintype G] [DecidableEq G] {a : G → G → G → G → Fin d → ℂ}
    (ha : IsGInjective (torusLegRep (leftRegularMatrix G)) (siteMap a)) :
    Module.finrank ℂ (Matrix.mulVecLin (ManyBody.Interaction.ofPlace (X := fun _ ↦ Fin d)
        torusLabelledPlaquetteRegion
        (torusLabelledPlaquetteProjector (width := width) (height := height) a)).hamiltonian).ker =
      Nat.card (CommutingPairConjugacyClass G) :=
  ha.finrank_torusLabelledPlaquetteParentKernel
    (torusLabelledPlaquetteProjector a) (isTorusLabelledPlaquetteParent_projector a)

/-! ### `G`-injective commuting-closure ground-state criterion (no `G`-isometry) -/

/-- **Ground-state criterion for torus closures under `G`-injectivity alone (`width, height ≥ 2`):**
for every semi-regular representation `U`, every `G`-injective site tensor `a`, and any family of
positive four-spin labelled plaquette parent terms `P`, the total plaquette parent Hamiltonian
annihilates `torusGClosure U a g h` if and only if `Commute g h` (requiring no `G`-isometry).
Source: SCP10, Theorem 5.5 and Definition 5.6, lines 1421–1525. -/
theorem IsGInjective.torusLabelledPlaquetteHamiltonian_commutingClosure_iff_of_isSemiRegular
    [Finite G] {U : G →* Matrix V V ℂ} {a : V → V → V → V → Fin d → ℂ}
    (ha : IsGInjective (torusLegRep U) (siteMap a))
    (hU : Representation.IsSemiRegular (Matrix.toLinAlgEquiv'.toMonoidHom.comp U))
    (P : (q : TV) → Matrix (RP (PR q)) (RP (PR q)) ℂ)
    (hP : ∀ q, IsTorusLabelledPlaquetteParent a q (P q)) (g h : G) :
    (ManyBody.Interaction.ofPlace (X := fun _ ↦ Fin d) PR P).hamiltonian *ᵥ
      torusGClosure (width := width) (height := height) U a g h = 0 ↔
      Commute g h := by
  let := Fintype.ofFinite G
  constructor
  · intro hzero
    have hlocal : ∀ q : TV, ManyBody.place (X := fun _ ↦ Fin d) (PR q) (P q) *ᵥ
        torusGClosure (width := width) (height := height) U a g h = 0 :=
      (ManyBody.Interaction.hamiltonian_mulVec_eq_zero_iff
        (posSemidef_labelledPlaquetteTerm P hP)).mp hzero
    have hslice : ∀ q : TV, ∀ τ : RP (Finset.univ \ PR q),
        (fun σ ↦ torusGClosure (width := width) (height := height) U a g h
          (assembleRegionσ (PR q) σ τ)) ∈ torusLabelledPlaquetteGroundSpace a q :=
      fun q ↦ (place_torusLabelledPlaquetteParent_mulVec_eq_zero_iff a q (hP q) _).mp (hlocal q)
    obtain ⟨χ, hrec, hfixed, hcuts⟩ :=
      ha.exists_torusLabelledParent_exposed_cutSpace _ hslice
    have hA : ∀ v : TV, IsGInjective
        (incidentRepresentation tTail tHead (fun _ ↦ V) (fun _ ↦ U) v)
        (localSiteMap tTail tHead (fun _ ↦ V) (torusLabelledSiteTensor a) v) :=
      isGInjective_torusLabelledSiteTensor U a ha
    obtain ⟨F, hF⟩ := exists_physicalMap_to_representationAveragingSite tTail tHead (fun _ ↦ V)
      (incidentRepresentation tTail tHead (fun _ ↦ V) (fun _ ↦ U)) (torusLabelledSiteTensor a) hA
    have hχ_eq : χ = network tTail tHead (fun _ ↦ V)
        (DependentBondNetwork.averagingSite tTail tHead (fun _ ↦ V) (fun _ ↦ U))
        (fun e ↦ U (torusLabelledClosure g h e)) := by
      have hFA (v : TV) :
          F v * LinearMap.toMatrix' (localSiteMap tTail tHead (fun _ ↦ V)
              (torusLabelledSiteTensor a) v) =
            LinearMap.toMatrix' (localSiteMap tTail tHead (fun _ ↦ V)
              (DependentBondNetwork.representationAveragingSite tTail tHead (fun _ ↦ V)
                (incidentRepresentation tTail tHead (fun _ ↦ V) (fun _ ↦ U))) v) := by
        have hcomp := localSiteMap_physicalMapSite tTail tHead (fun _ ↦ V) F
          (torusLabelledSiteTensor a) v
        rw [hF] at hcomp
        have hlin : Matrix.mulVecLin (F v * LinearMap.toMatrix' (localSiteMap tTail tHead
              (fun _ ↦ V) (torusLabelledSiteTensor a) v)) =
            localSiteMap tTail tHead (fun _ ↦ V)
              (DependentBondNetwork.representationAveragingSite tTail tHead (fun _ ↦ V)
                (incidentRepresentation tTail tHead (fun _ ↦ V) (fun _ ↦ U))) v := by
          rw [Matrix.mulVecLin_mul, LinearMap.mulVecLin_toMatrix']; exact hcomp.symm
        rw [← hlin, Matrix.toMatrix'_mulVecLin]
      have h1 : (Matrix.piKronecker F).mulVecLin
          (torusGClosure (width := width) (height := height) U a g h) = χ := by
        rw [← hrec]
        change Matrix.piKronecker F *ᵥ (Matrix.piKronecker _ *ᵥ χ) = χ
        rw [Matrix.mulVec_mulVec, Matrix.piKronecker_mul]
        change Matrix.piKronecker _ *ᵥ χ = χ at hfixed
        simpa only [hFA] using hfixed
      rw [← h1, torusGClosure_eq_torusLabelledNetworkState]
      unfold torusLabelledNetworkState
      rw [physicalMap_network, hF]
      refine congrArg (fun B ↦ network tTail tHead (fun _ ↦ V)
        (DependentBondNetwork.averagingSite tTail tHead (fun _ ↦ V) (fun _ ↦ U)) B) ?_
      funext ⟨v, b⟩
      cases b <;> simp [torusLabelledBondMatrix, torusBondClosureLabels, torusLabelledClosure]
    let p : TB → G := torusLabelledClosure g h
    have hpair : torusLabelledBondPair p = torusBondClosureLabels g h := by
      apply Prod.ext <;> funext v <;> rfl
    rw [← isTorusFlat_closure_iff (width := width) (height := height) g h, ← hpair]
    by_contra hnf
    have hcoeff0 :=
      bondCoefficientExtraction_eq_zero_of_mem_plaquetteCutSpaces_not_flat U hU p hnf hcuts
    rw [hχ_eq, bondCoefficientExtraction_network_averagingSite] at hcoeff0
    have hfac : ((Fintype.card G : ℂ)⁻¹ ^ Fintype.card TV) ≠ 0 :=
      pow_ne_zero _ (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
    have hsum0 : (∑ r : TV → G, ∏ e : TB,
        torusDeltaPairing U (p e) (U (r (tHead e)) * U (p e) * U (r (tTail e))⁻¹)) = 0 :=
      (mul_eq_zero.mp hcoeff0).resolve_left hfac
    have hterm (r : TV → G) :
        (∏ e : TB, torusDeltaPairing U (p e) (U (r (tHead e)) * U (p e) * U (r (tTail e))⁻¹)) =
        open Classical in
        if ∀ e : TB, p e = r (tHead e) * p e * (r (tTail e))⁻¹ then (1 : ℂ) else 0 := by
      classical
      have he (e : TB) :
          torusDeltaPairing U (p e) (U (r (tHead e)) * U (p e) * U (r (tTail e))⁻¹) =
          if p e = r (tHead e) * p e * (r (tTail e))⁻¹ then (1 : ℂ) else 0 := by
        rw [← map_mul, ← map_mul, torusDeltaPairing_apply_rep U hU]
      simp_rw [he, Fintype.prod_boole]
    have hre : (0 : ℝ) < (∑ r : TV → G, ∏ e : TB,
        torusDeltaPairing U (p e) (U (r (tHead e)) * U (p e) * U (r (tTail e))⁻¹)).re := by
      classical
      rw [Complex.re_sum]
      have hnn : ∀ r ∈ (Finset.univ : Finset (TV → G)),
          0 ≤ (∏ e : TB, torusDeltaPairing U (p e)
            (U (r (tHead e)) * U (p e) * U (r (tTail e))⁻¹)).re := fun r _ ↦ by
        rw [hterm r]; split_ifs <;> norm_num
      have hone : (∏ e : TB, torusDeltaPairing U (p e)
          (U ((1 : TV → G) (tHead e)) * U (p e) * U ((1 : TV → G) (tTail e))⁻¹)).re = 1 := by
        rw [hterm 1]; simp
      calc (0 : ℝ) < 1 := by norm_num
        _ = _ := hone.symm
        _ ≤ _ := Finset.single_le_sum hnn (Finset.mem_univ (1 : TV → G))
    rw [hsum0, Complex.zero_re] at hre
    exact lt_irrefl 0 hre
  · intro hgh
    rw [ManyBody.Interaction.hamiltonian_mulVec_eq_zero_iff
      (posSemidef_labelledPlaquetteTerm P hP)]
    exact fun q ↦ torusLabelledPlaquetteParent_annihilates_commutingClosure U a ha.invariant hgh q
      (P q) (hP q)

/-- Regular-representation specialization of
`IsGInjective.torusLabelledPlaquetteHamiltonian_commutingClosure_iff_of_isSemiRegular`
(dropping `IsGIsometric`). Source: SCP10, Theorem 5.5 and Definition 5.6. -/
theorem IsGInjective.torusLabelledPlaquetteHamiltonian_commutingClosure_iff
    [Fintype G] [DecidableEq G] {a : G → G → G → G → Fin d → ℂ}
    (ha : IsGInjective (torusLegRep (leftRegularMatrix G)) (siteMap a))
    (P : (q : TV) → Matrix (RP (PR q)) (RP (PR q)) ℂ)
    (hP : ∀ q, IsTorusLabelledPlaquetteParent a q (P q)) (g h : G) :
    (ManyBody.Interaction.ofPlace (X := fun _ ↦ Fin d) PR P).hamiltonian *ᵥ
      torusGClosure (width := width) (height := height) (leftRegularMatrix G) a g h = 0 ↔
      Commute g h :=
  ha.torusLabelledPlaquetteHamiltonian_commutingClosure_iff_of_isSemiRegular
    (isSemiRegular_leftRegularMatrix (G := G)) P hP g h

end LabelledMain

/-! ### Euclidean-space kernel formulation (`width, height ≥ 2`) -/

section EuclideanKernel

/-- The Euclidean-space kernel of `H` is the pushforward of `(Matrix.mulVecLin H).ker` along
`WithLp.linearEquiv 2 ℂ`. Source: SCP10, Theorem 5.9. -/
theorem ker_toEuclideanLin_eq_ker_mulVecLin {α : Type*} [Fintype α] [DecidableEq α]
    (H : Matrix α α ℂ) :
    (Matrix.toEuclideanLin H).ker = Submodule.map
      (WithLp.linearEquiv 2 ℂ (α → ℂ)).symm.toLinearMap (Matrix.mulVecLin H).ker := by
  ext ψ
  exact ⟨fun h0 ↦ ⟨ψ.ofLp, congrArg WithLp.ofLp h0, WithLp.toLp_ofLp 2 ψ⟩,
    fun ⟨_, hx, hψ⟩ ↦ hψ ▸ congrArg (WithLp.toLp 2) hx⟩

/-- For any semi-regular virtual representation `U`, `G`-injective tensor `a`, and complete positive
four-spin labelled plaquette parent Hamiltonian `H` on a `w × h` torus (`w, h ≥ 2`), the Euclidean
kernel of `H` equals the commuting-closure span and has dimension
`Nat.card (CommutingPairConjugacyClass G)`. Source: SCP10, Theorems 5.7 and 5.9. -/
theorem ker_torusLabelledPlaquetteHamiltonian_of_isSemiRegular
    {G X : Type*} [Group G] [Finite G] [Fintype X] [DecidableEq X]
    {d w h : ℕ} [NeZero w] [NeZero h] [Fact (1 < w)] [Fact (1 < h)]
    {U : G →* Matrix X X ℂ}
    (hSemi : Representation.IsSemiRegular (Matrix.toLinAlgEquiv'.toMonoidHom.comp U))
    {a : X → X → X → X → Fin d → ℂ}
    (haInj : IsGInjective (torusLegRep U) (siteMap a))
    (P : (q : TorusVertex w h) →
      Matrix (RegionPhysicalConfig (d := d) (torusLabelledPlaquetteRegion q))
        (RegionPhysicalConfig (d := d) (torusLabelledPlaquetteRegion q)) ℂ)
    (hP : ∀ q, IsTorusLabelledPlaquetteParent a q (P q)) :
    let H := (ManyBody.Interaction.ofPlace (X := fun _ : TorusVertex w h ↦ Fin d)
      torusLabelledPlaquetteRegion P).hamiltonian
    (Matrix.toEuclideanLin H).ker = Submodule.span ℂ (Set.range
        fun p : {p : G × G // Commute p.1 p.2} ↦
          WithLp.toLp 2 (torusGClosure (width := w) (height := h) U a p.val.1 p.val.2)) ∧
    Module.finrank ℂ (Matrix.toEuclideanLin H).ker =
      Nat.card (CommutingPairConjugacyClass G) := by
  classical
  let := Fintype.ofFinite G
  intro H
  rw [ker_toEuclideanLin_eq_ker_mulVecLin]
  exact ⟨by rw [haInj.torusLabelledPlaquetteParentKernel_eq_commutingClosureSpan_of_isSemiRegular
        hSemi P hP, Submodule.map_span, ← Set.range_comp]; rfl,
    by rw [LinearEquiv.finrank_map_eq]
       exact haInj.finrank_torusLabelledPlaquetteParentKernel_of_isSemiRegular hSemi P hP⟩

end EuclideanKernel

/-! ### Simple-graph torus specializations (`width, height ≥ 3`)

For `width, height ≥ 3`, the simple-graph plaquette parent `IsRegionParentInteraction` on
`torusPlaquetteRegion` coincides with `IsTorusLabelledPlaquetteParent`, specializing the
all-period (`width, height ≥ 2`) labelled-bond classification above with no unitarity hypothesis
on `U`. See `docs/paper-gaps/rmp_peps_quantum_double_g_isometry.tex`. -/

section SimpleGraphSpecialization

variable {width height : ℕ} [NeZero width] [NeZero height]
variable [Fact (2 < width)] [Fact (2 < height)]
local notation "TV" => TorusVertex width height
local notation "PR" => torusLabelledPlaquetteRegion (width := width) (height := height)

omit [Fact (2 < width)] [Fact (2 < height)] in
private theorem exists_labelledPlaquetteParent_eq_place {d : ℕ} {R₁ R₂ : Finset TV} (hR : R₁ = R₂)
    (S₁ : Submodule ℂ (RegionPhysicalConfig (d := d) R₁ → ℂ))
    (S₂ : Submodule ℂ (RegionPhysicalConfig (d := d) R₂ → ℂ))
    (hS : ∀ ψ : RegionPhysicalConfig (d := d) R₂ → ℂ,
      (fun σ ↦ ψ (fun v ↦ σ ⟨v.val, hR.symm ▸ v.property⟩)) ∈ S₁ ↔ ψ ∈ S₂)
    (P : Matrix (RegionPhysicalConfig (d := d) R₂) (RegionPhysicalConfig (d := d) R₂) ℂ)
    (hPos : P.PosSemidef) (hKer : (Matrix.mulVecLin P).ker = S₂) :
    ∃ Q : Matrix (RegionPhysicalConfig (d := d) R₁) (RegionPhysicalConfig (d := d) R₁) ℂ,
      (Q.PosSemidef ∧ (Matrix.mulVecLin Q).ker = S₁) ∧
      ManyBody.place (X := fun _ ↦ Fin d) R₁ Q = ManyBody.place (X := fun _ ↦ Fin d) R₂ P := by
  subst hR
  exact ⟨P, ⟨hPos, hKer.trans (Submodule.ext hS).symm⟩, rfl⟩

private theorem exists_labelledPlaquetteParent_hamiltonian_eq {V : Type*} [Fintype V] {d : ℕ}
    (a : V → V → V → V → Fin d → ℂ)
    (P : (q : TV) → Matrix (RegionPhysicalConfig (d := d) (torusPlaquetteRegion q))
      (RegionPhysicalConfig (d := d) (torusPlaquetteRegion q)) ℂ)
    (hP : ∀ q, IsRegionParentInteraction (groupBondTensor (torusNativeIncidentSite a))
      (torusPlaquetteRegion q) (P q)) :
    ∃ Q : (q : TV) → Matrix (RegionPhysicalConfig (d := d) (PR q))
        (RegionPhysicalConfig (d := d) (PR q)) ℂ,
      (∀ q, IsTorusLabelledPlaquetteParent a q (Q q)) ∧
      (ManyBody.Interaction.ofPlace (X := fun _ ↦ Fin d) PR Q).hamiltonian =
        (ManyBody.Interaction.ofPlace (X := fun _ ↦ Fin d)
          torusPlaquetteRegion P).hamiltonian := by
  have hterm : ∀ q : TV, ∃ Q : Matrix (RegionPhysicalConfig (d := d) (PR q))
        (RegionPhysicalConfig (d := d) (PR q)) ℂ,
      IsTorusLabelledPlaquetteParent a q Q ∧
      ManyBody.place (X := fun _ ↦ Fin d) (PR q) Q =
        ManyBody.place (X := fun _ ↦ Fin d) (torusPlaquetteRegion q) (P q) := fun q ↦
    exists_labelledPlaquetteParent_eq_place
      (torusLabelledPlaquetteRegion_eq_torusPlaquetteRegion q)
      (torusLabelledPlaquetteGroundSpace a q)
      (regionGroundSpace (groupBondTensor (torusNativeIncidentSite a)) (torusPlaquetteRegion q))
      (mem_torusLabelledPlaquetteGroundSpace_iff_mem_regionGroundSpace a q)
      (P q) (hP q).1 (hP q).2
  refine ⟨fun q ↦ (hterm q).choose, fun q ↦ (hterm q).choose_spec.1, ?_⟩
  simp only [ManyBody.LocalInteraction.hamiltonian, ManyBody.Interaction.ofPlace]
  exact Finset.sum_congr rfl fun q _ ↦ (hterm q).choose_spec.2

/-- **Simple-graph torus parent kernel (`width, height ≥ 3`, arbitrary semi-regular `U`):**
the native positive plaquette parent kernel equals the span of the commuting torus closures,
with no unitarity or `G`-isometry hypothesis. Source: SCP10, Theorem 5.7. -/
theorem IsGInjective.torusParentKernel_eq_commutingClosureSpan_of_isSemiRegular
    {G X : Type*} [Group G] [Finite G] [Fintype X] [DecidableEq X] {d : ℕ}
    {U : G →* Matrix X X ℂ} {a : X → X → X → X → Fin d → ℂ}
    (ha : IsGInjective (torusLegRep U) (siteMap a))
    (hSemi : Representation.IsSemiRegular (Matrix.toLinAlgEquiv'.toMonoidHom.comp U))
    (P : (v : TV) → Matrix (RegionPhysicalConfig (d := d) (torusPlaquetteRegion v))
      (RegionPhysicalConfig (d := d) (torusPlaquetteRegion v)) ℂ)
    (hP : ∀ v, IsRegionParentInteraction (groupBondTensor (torusNativeIncidentSite a))
      (torusPlaquetteRegion v) (P v)) :
    (Matrix.mulVecLin (ManyBody.Interaction.ofPlace (X := fun _ ↦ Fin d)
        torusPlaquetteRegion P).hamiltonian).ker =
      Submodule.span ℂ (Set.range (fun p : {p : G × G // Commute p.1 p.2} ↦
        torusGClosure (width := width) (height := height) U a p.val.1 p.val.2)) := by
  let _ := Fintype.ofFinite G
  obtain ⟨Q, hQ, hH⟩ := exists_labelledPlaquetteParent_hamiltonian_eq a P hP
  rw [← hH]
  exact ha.torusLabelledPlaquetteParentKernel_eq_commutingClosureSpan_of_isSemiRegular hSemi Q hQ

/-- **Simple-graph torus parent ground-space dimension (`width, height ≥ 3`, semi-regular `U`):**
the kernel dimension equals the number of simultaneous conjugacy classes of commuting pairs in
`G × G`, with no unitarity hypothesis. Source: SCP10, Theorem 5.9. -/
theorem IsGInjective.finrank_torusParentKernel_of_isSemiRegular
    {G X : Type*} [Group G] [Finite G] [Fintype X] [DecidableEq X] {d : ℕ}
    {U : G →* Matrix X X ℂ} {a : X → X → X → X → Fin d → ℂ}
    (ha : IsGInjective (torusLegRep U) (siteMap a))
    (hSemi : Representation.IsSemiRegular (Matrix.toLinAlgEquiv'.toMonoidHom.comp U))
    (P : (v : TV) → Matrix (RegionPhysicalConfig (d := d) (torusPlaquetteRegion v))
      (RegionPhysicalConfig (d := d) (torusPlaquetteRegion v)) ℂ)
    (hP : ∀ v, IsRegionParentInteraction (groupBondTensor (torusNativeIncidentSite a))
      (torusPlaquetteRegion v) (P v)) :
    Module.finrank ℂ (Matrix.mulVecLin (ManyBody.Interaction.ofPlace (X := fun _ ↦ Fin d)
        torusPlaquetteRegion P).hamiltonian).ker =
      Nat.card (CommutingPairConjugacyClass G) := by
  let _ := Fintype.ofFinite G
  obtain ⟨Q, hQ, hH⟩ := exists_labelledPlaquetteParent_hamiltonian_eq a P hP
  rw [← hH]
  exact ha.finrank_torusLabelledPlaquetteParentKernel_of_isSemiRegular hSemi Q hQ

/-- Equivalently, all simultaneous canonical plaquette boundary conditions on a `width, height ≥ 3`
simple-graph torus are exhausted by the commuting native closures. Source: SCP10, Theorem 5.7. -/
theorem IsGInjective.torusParentGroundSpace_eq_commutingClosureSpan_of_isSemiRegular
    {G X : Type*} [Group G] [Finite G] [Fintype X] [DecidableEq X] {d : ℕ}
    {U : G →* Matrix X X ℂ} {a : X → X → X → X → Fin d → ℂ}
    (ha : IsGInjective (torusLegRep U) (siteMap a))
    (hSemi : Representation.IsSemiRegular (Matrix.toLinAlgEquiv'.toMonoidHom.comp U)) :
    regionParentGroundSpace
      (groupBondTensor (torusNativeIncidentSite (width := width) (height := height) a))
      torusPlaquetteRegion =
      Submodule.span ℂ (Set.range (fun p : {p : G × G // Commute p.1 p.2} ↦
        torusGClosure (width := width) (height := height) U a p.val.1 p.val.2)) := by
  let A := groupBondTensor (torusNativeIncidentSite (width := width) (height := height) a)
  have h := ha.torusParentKernel_eq_commutingClosureSpan_of_isSemiRegular hSemi
    (fun v ↦ canonicalRegionParentInteraction A (torusPlaquetteRegion v))
    (fun v ↦ isRegionParentInteraction_canonical A (torusPlaquetteRegion v))
  rwa [ker_hamiltonian_ofPlace A torusPlaquetteRegion _
    (fun v ↦ isRegionParentInteraction_canonical A (torusPlaquetteRegion v))] at h

/-- **Simple-graph torus canonical parent ground-space dimension (`width, height ≥ 3`):**
equals the number of simultaneous conjugacy classes of commuting pairs in `G × G`.
Source: SCP10, Theorem 5.9. -/
theorem IsGInjective.finrank_torusParentGroundSpace_of_isSemiRegular
    {G X : Type*} [Group G] [Finite G] [Fintype X] [DecidableEq X] {d : ℕ}
    {U : G →* Matrix X X ℂ} {a : X → X → X → X → Fin d → ℂ}
    (ha : IsGInjective (torusLegRep U) (siteMap a))
    (hSemi : Representation.IsSemiRegular (Matrix.toLinAlgEquiv'.toMonoidHom.comp U)) :
    Module.finrank ℂ (regionParentGroundSpace
      (groupBondTensor (torusNativeIncidentSite (width := width) (height := height) a))
      torusPlaquetteRegion) = Nat.card (CommutingPairConjugacyClass G) := by
  let A := groupBondTensor (torusNativeIncidentSite (width := width) (height := height) a)
  rw [← ker_hamiltonian_ofPlace A torusPlaquetteRegion _
    (fun v ↦ isRegionParentInteraction_canonical A (torusPlaquetteRegion v))]
  exact ha.finrank_torusParentKernel_of_isSemiRegular hSemi _
    (fun v ↦ isRegionParentInteraction_canonical A (torusPlaquetteRegion v))

/-- Regular-representation specialization of the simple-graph torus parent kernel equality
(`width, height ≥ 3`). Source: SCP10, Theorem 5.7. -/
theorem IsGInjective.torusParentKernel_eq_commutingClosureSpan
    {G : Type*} [Group G] [Fintype G] [DecidableEq G] {d : ℕ}
    {a : G → G → G → G → Fin d → ℂ}
    (ha : IsGInjective (torusLegRep (leftRegularMatrix G)) (siteMap a))
    (P : (v : TV) → Matrix (RegionPhysicalConfig (d := d) (torusPlaquetteRegion v))
      (RegionPhysicalConfig (d := d) (torusPlaquetteRegion v)) ℂ)
    (hP : ∀ v, IsRegionParentInteraction (groupBondTensor (torusIncidentSite a))
      (torusPlaquetteRegion v) (P v)) :
    (Matrix.mulVecLin (ManyBody.Interaction.ofPlace (X := fun _ ↦ Fin d)
        torusPlaquetteRegion P).hamiltonian).ker =
      Submodule.span ℂ (Set.range (fun p : {p : G × G // Commute p.1 p.2} ↦
        torusGClosure (width := width) (height := height)
          (leftRegularMatrix G) a p.val.1 p.val.2)) :=
  ha.torusParentKernel_eq_commutingClosureSpan_of_isSemiRegular
    (isSemiRegular_leftRegularMatrix (G := G)) P hP

/-- Regular-representation specialization of the simple-graph torus parent kernel dimension
(`width, height ≥ 3`). Source: SCP10, Theorem 5.9. -/
theorem IsGInjective.finrank_torusParentKernel
    {G : Type*} [Group G] [Fintype G] [DecidableEq G] {d : ℕ}
    {a : G → G → G → G → Fin d → ℂ}
    (ha : IsGInjective (torusLegRep (leftRegularMatrix G)) (siteMap a))
    (P : (v : TV) → Matrix (RegionPhysicalConfig (d := d) (torusPlaquetteRegion v))
      (RegionPhysicalConfig (d := d) (torusPlaquetteRegion v)) ℂ)
    (hP : ∀ v, IsRegionParentInteraction (groupBondTensor (torusIncidentSite a))
      (torusPlaquetteRegion v) (P v)) :
    Module.finrank ℂ (Matrix.mulVecLin (ManyBody.Interaction.ofPlace (X := fun _ ↦ Fin d)
        torusPlaquetteRegion P).hamiltonian).ker =
      Nat.card (CommutingPairConjugacyClass G) :=
  ha.finrank_torusParentKernel_of_isSemiRegular (isSemiRegular_leftRegularMatrix (G := G)) P hP

end SimpleGraphSpecialization

end TNLean.PEPS
