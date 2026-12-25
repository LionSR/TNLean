/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Torus.Labelled.TorusLabelledPlaquetteParent
import TNLean.PEPS.ParentHamiltonian.Torus.Labelled.TorusLabelledNonuniformParent
import TNLean.PEPS.Injectivity.Closure.PairConjugacyCentralizer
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

These are the case of one tensor and one representation of the site-dependent classification in
`TNLean.PEPS.ParentHamiltonian.Torus.Labelled.TorusLabelledNonuniformParent`. No
`width, height ≥ 3` restriction, no `G`-isometry, and no unitarity assumption on `U` is used.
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
local notation "PB" => torusLabelledPlaquetteBonds (width := width) (height := height)
local notation "RP" => RegionPhysicalConfig (d := d)

/-! ### One tensor on every site as a site-dependent family -/

/-- The outer half-edge at corner `p.1` of a plaquette: its two outer legs in the order top,
right, down, left. -/
private def plaquetteOuterEndpoint (q : TV) : Fin 4 × Fin 2 → Endpoint TB
  | (0, 0) => (((q.1, q.2 - 1), true), false)
  | (0, 1) => (((q.1 - 1, q.2), false), true)
  | (1, 0) => (((q.1 + 1, q.2), false), false)
  | (1, 1) => (((q.1 + 1, q.2 - 1), true), false)
  | (2, 0) => (((q.1 + 1, q.2 + 1), true), true)
  | (2, 1) => (((q.1 + 1, q.2 + 1), false), false)
  | (3, 0) => (((q.1, q.2 + 1), true), true)
  | (3, 1) => (((q.1 - 1, q.2 + 1), false), true)

omit [NeZero width] [NeZero height] in
private theorem plaquetteOuterEndpoint_mem (q : TV) (p : Fin 4 × Fin 2) :
    endpointVertex tTail tHead (plaquetteOuterEndpoint q p) ∈ PR q ∧
      (plaquetteOuterEndpoint q p).1 ∉ PB q := by
  rcases q with ⟨x, y⟩; rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [plaquetteOuterEndpoint, endpointVertex, torusLabelledBondHead, torusLabelledBondTail,
      torusLabelledPlaquetteRegion, torusLabelledPlaquetteBonds, sub_eq_add_neg]

omit [NeZero width] [NeZero height] in
private theorem plaquetteOuterEndpoint_injective (q : TV) :
    Function.Injective (plaquetteOuterEndpoint q) := by
  rintro ⟨i, j⟩ ⟨k, l⟩ h
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    first | rfl | simp [plaquetteOuterEndpoint] at h

omit [NeZero width] [NeZero height] in
/-- For one tensor on every site, the open plaquette contraction of the site-dependent
construction is the open plaquette contraction with the eight outer legs listed by corner. -/
private theorem dependentPlaquetteOpenWeight_const (a : V → V → V → V → Fin d → ℂ) (q : TV)
    (θ : TorusLabelledPlaquetteBoundaryConfig (width := width) (height := height)
      (fun _ ↦ V) q) :
    torusLabelledDependentPlaquetteOpenWeight (fun _ ↦ V) (torusLabelledSiteTensor a) q θ =
      torusLabelledPlaquetteOpenWeight a q
        (fun p ↦ θ ⟨plaquetteOuterEndpoint q p, plaquetteOuterEndpoint_mem q p⟩) := by
  funext σ
  refine (Fintype.sum_equiv ((torusLabelledPlaquetteBondEquiv q).arrowCongr (Equiv.refl V))
    _ _ fun x ↦ Fintype.prod_equiv (torusLabelledPlaquetteCorner q) _ _ fun i ↦ ?_).symm
  have hI (j : Fin 4) {v : {v : TV // v ∈ PR q}} (p : IncidentEndpoint tTail tHead v.val)
      (hp : p.val.1 = (torusLabelledPlaquetteBondEquiv q j).val) :
      torusLabelledDependentPlaquetteLocalConfig (fun _ ↦ V) q θ
        ((torusLabelledPlaquetteBondEquiv q).arrowCongr (Equiv.refl V) x) v p = x j := by
    have h : p.val.1 ∈ PB q := hp ▸ (torusLabelledPlaquetteBondEquiv q j).property
    rw [torusLabelledDependentPlaquetteLocalConfig, dite_eq_left h]
    simp [show (⟨p.val.1, h⟩ : {e : TB // e ∈ PB q}) = torusLabelledPlaquetteBondEquiv q j from
      Subtype.ext hp]
  have hB (r : Fin 4 × Fin 2) {v : {v : TV // v ∈ PR q}} (p : IncidentEndpoint tTail tHead v.val)
      (hp : p.val = plaquetteOuterEndpoint q r) :
      torusLabelledDependentPlaquetteLocalConfig (fun _ ↦ V) q θ
        ((torusLabelledPlaquetteBondEquiv q).arrowCongr (Equiv.refl V) x) v p =
          θ ⟨plaquetteOuterEndpoint q r, plaquetteOuterEndpoint_mem q r⟩ := by
    have h : p.val.1 ∉ PB q := hp ▸ (plaquetteOuterEndpoint_mem q r).2
    rw [torusLabelledDependentPlaquetteLocalConfig, dite_eq_right h]
    exact congrArg θ (Subtype.ext hp)
  have hc : torusLocalTupleEquiv _ (torusLabelledDependentPlaquetteLocalConfig (fun _ ↦ V) q θ
      ((torusLabelledPlaquetteBondEquiv q).arrowCongr (Equiv.refl V) x)
        (torusLabelledPlaquetteCorner q i)) = plaquetteCornerTuple
      (fun p ↦ θ ⟨plaquetteOuterEndpoint q p, plaquetteOuterEndpoint_mem q p⟩) x i := by
    fin_cases i
    · exact congr (congrArg _ (hI 3 _ rfl)) (congr (congrArg _ (hI 0 _ rfl))
        (congr (congrArg _ (hB (0, 0) _ rfl)) (hB (0, 1) _ rfl)))
    · exact congr (congrArg _ (hI 1 _ rfl)) (congr (congrArg _ (hB (1, 0) _ rfl))
        (congr (congrArg _ (hB (1, 1) _ rfl)) (hI 0 _ (by
          simp [torusIncidentEndpoint, torusLabelledPlaquetteCorner,
            torusLabelledPlaquetteBondEquiv]))))
    · exact congr (congrArg _ (hB (2, 0) _ rfl)) (congr (congrArg _ (hB (2, 1) _ rfl))
        (congr (congrArg _ (hI 1 _ (by
          simp [torusIncidentEndpoint, torusLabelledPlaquetteCorner,
            torusLabelledPlaquetteBondEquiv]))) (hI 2 _ (by
          simp [torusIncidentEndpoint, torusLabelledPlaquetteCorner,
            torusLabelledPlaquetteBondEquiv]))))
    · exact congr (congrArg _ (hB (3, 0) _ rfl)) (congr (congrArg _ (hI 2 _ rfl))
        (congr (congrArg _ (hI 3 _ (by
          simp [torusIncidentEndpoint, torusLabelledPlaquetteCorner,
            torusLabelledPlaquetteBondEquiv]))) (hB (3, 1) _ rfl)))
  dsimp only [torusLabelledSiteTensor]
  rw [hc]

omit [NeZero width] [NeZero height] in
/-- For one tensor on every site, the site-dependent plaquette ground space is the plaquette
ground space. -/
private theorem torusLabelledDependentPlaquetteGroundSpace_const
    (a : V → V → V → V → Fin d → ℂ) (q : TV) :
    torusLabelledDependentPlaquetteGroundSpace (fun _ ↦ V) (torusLabelledSiteTensor a) q =
      torusLabelledPlaquetteGroundSpace a q := by
  refine congrArg (Submodule.span ℂ) (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨θ, rfl⟩; exact ⟨_, (dependentPlaquetteOpenWeight_const a q θ).symm⟩
  · rintro _ ⟨θ, rfl⟩
    have hinj : Function.Injective fun p ↦ (⟨plaquetteOuterEndpoint q p,
        plaquetteOuterEndpoint_mem q p⟩ :
        TorusLabelledPlaquetteBoundaryEndpoint (width := width) (height := height) q) :=
      fun _ _ h ↦ plaquetteOuterEndpoint_injective q (congrArg Subtype.val h)
    refine ⟨Function.extend (fun p ↦ ⟨plaquetteOuterEndpoint q p, plaquetteOuterEndpoint_mem q p⟩) θ
      fun _ ↦ θ 0, (dependentPlaquetteOpenWeight_const a q _).trans ?_⟩
    exact congrArg _ (funext fun p ↦ hinj.extend_apply _ _ p)

omit [NeZero width] [NeZero height] in
private theorem isTorusLabelledDependentPlaquetteParent_const {a : V → V → V → V → Fin d → ℂ}
    {q : TV} {P : Matrix (RP (PR q)) (RP (PR q)) ℂ} (hP : IsTorusLabelledPlaquetteParent a q P) :
    IsTorusLabelledDependentPlaquetteParent (fun _ ↦ V) (torusLabelledSiteTensor a) q P :=
  ⟨hP.1, hP.2.trans (torusLabelledDependentPlaquetteGroundSpace_const a q).symm⟩

variable [DecidableEq V]

omit [Fact (1 < width)] [Fact (1 < height)] in
/-- The torus closure of one tensor is the site-dependent labelled-bond closure of that tensor. -/
private theorem torusLabelledDependentClosure_const (U : G →* Matrix V V ℂ)
    (a : V → V → V → V → Fin d → ℂ) (g h : G) :
    torusLabelledDependentClosure (fun _ : TB ↦ V) (fun _ ↦ U) (torusLabelledSiteTensor a) g h =
      torusGClosure (width := width) (height := height) U a g h := by
  rw [torusGClosure_eq_torusLabelledNetworkState]
  refine congrArg (network tTail tHead (fun _ ↦ V) (torusLabelledSiteTensor a)) ?_
  funext ⟨v, b⟩
  cases b <;> simp [torusLabelledBondMatrix, torusBondClosureLabels, torusLabelledClosure]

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
        torusGClosure (width := width) (height := height) U a p.val.1 p.val.2)) := by
  simp_rw [← torusLabelledDependentClosure_const]
  exact ker_torusLabelledDependentPlaquetteParent_eq_commutingClosureSpan (fun _ ↦ V)
    (fun _ ↦ U) (torusLabelledSiteTensor a) P (fun _ ↦ hU)
    (isGInjective_torusLabelledSiteTensor U a ha)
    fun q ↦ isTorusLabelledDependentPlaquetteParent_const (hP q)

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
  exact finrank_ker_torusLabelledDependentPlaquetteParent (fun _ ↦ V)
    (fun _ ↦ U) (torusLabelledSiteTensor a) P (fun _ ↦ hU)
    (isGInjective_torusLabelledSiteTensor U a ha)
    fun q ↦ isTorusLabelledDependentPlaquetteParent_const (hP q)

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
  rw [← torusLabelledDependentClosure_const]
  exact torusLabelledDependentPlaquetteHamiltonian_commutingClosure_iff (fun _ ↦ V)
    (fun _ ↦ U) (torusLabelledSiteTensor a) P (fun _ ↦ hU)
    (isGInjective_torusLabelledSiteTensor U a ha)
    (fun q ↦ isTorusLabelledDependentPlaquetteParent_const (hP q)) g h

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
