/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Reblocking.RegularTwoByTwoNonzero
public import TNLean.PEPS.Injectivity.Regular.TorusTwoByTwoTwistedGeometry
public import TNLean.PEPS.Tensor.Torus.TorusLabelledOpenCoefficient
public import TNLean.PEPS.ParentHamiltonian.Reblocking.RegularMultigraphPhysicalBlocking
import TNLean.PEPS.ParentHamiltonian.Reblocking.RegularMultigraphSurplusSite
import TNLean.PEPS.Injectivity.Regular.TwoByTwoTensorIsometry
import TNLean.PEPS.Injectivity.GInjective.GIsometricSupportCoordinates

/-!
# All-period two-by-two regular PEPS fixed-point renormalization on the labelled torus

Instantiating the directed-multigraph surplus-site and physical-blocking
framework (`RegularMultigraphPhysicalBlocking`, `RegularMultigraphSurplusSite`)
on the labelled torus multigraph `TorusLabelledBond width height` lifts the
two-by-two regular PEPS fixed-point renormalization from `w, h ≥ 3` to **all
positive coarse periods `width, height ≥ 1`**, including self-loop periods
`w = 1` or `h = 1` and parallel-bond periods `w = 2` or `h = 2`:

* `exists_regularTwoByTwoMultigraphPhysicalSupportIsometry`: canonical coarse
  physical separation for heterogeneous regular `G`-isometric fine tensors.
* `exists_regularTwoByTwoMultigraphTwistedTensorIsometry`: uniform closure-
  independent original-tensor fixed-point renormalization for all native closure
  pairs `(g, h)` and arbitrary coherent linear combinations.
* `exists_regularTwoByTwoMultigraphOriginalTensorIsometry`: untwisted
  original-tensor fixed-point renormalization with explicit scalar and unit
  normalization.

**Relation to the ambient unitary.** `exists_regularTwoByTwoInhomogeneousUnitary_torus`
(module `RegularTwoByTwoInhomogeneousUnitary`) gives, for site-dependent tensors, a product of
block unitaries on the whole physical space, with the surplus Bell pairs embedded in the three
remaining physical sites of each block. The isometries here are defined only on the product of the
block supports and carry the Bell pairs on separate registers indexed by the bond ends, so neither
form of the conclusion contains the other as stated. The first theorem moreover has the canonical
coarse tensor as its target and does not return to the physical alphabet `P`.

Source: SCP10, arXiv:1001.3807, Definition 5.6, Theorem 5.9, and
Observations 6.4–6.6, `Papers/1001.3807/paper_v3.tex`, lines 1515–1525,
1582–1621, and 1765–1915.
**Scope restriction (native periodic support):** regular finite-group tensors,
native periodic torus closures, and support-restricted physical isometries
without ambient-space unitary extension; the `w, h ≥ 3` period restriction is
eliminated. See `docs/paper-gaps/scp10_two_by_two_regular_fixed_point.tex` and
`docs/paper-gaps/scp10_twisted_two_by_two_regular_fixed_point.tex`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix
open TNLean.Network.DependentBondNetwork

namespace TNLean.PEPS

open DependentBondNetwork

section TorusLabelledTwoByTwoFixedPoint

/-- Two labels as one distinguished label and one surplus register.
This changes only the label type, not either label's value.
Source: SCP10, two-bond step, lines 1840–1874. -/
def pairUnitBundleEquiv {X : Type*} : (X × X) ≃ (X × (Unit → X)) where
  toFun x := (x.1, fun _ => x.2)
  invFun x := (x.1, x.2 ())
  left_inv _ := rfl
  right_inv x := by
    apply Prod.ext rfl
    funext i
    cases i
    rfl

/-- The permutation on two regular labels is the same matrix as the
one-coordinate regular bundle, including its exact row and column indices.
Source: SCP10, the two-bond construction, lines 1840–1873. -/
theorem regularBundleMatrix_unit_eq_paired {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (g : G) (x y : G × (Unit → G)) :
    regularBundleMatrix Unit g x y = pairedLeftRegularMatrix G g
      (pairUnitBundleEquiv.symm x) (pairUnitBundleEquiv.symm y) := by
  rw [regularBundleMatrix_apply, pairedLeftRegularMatrix_apply]
  have he : pairUnitBundleEquiv.symm (g • y) =
      (g * (pairUnitBundleEquiv.symm y).1, g * (pairUnitBundleEquiv.symm y).2) := rfl
  simp only [← he, Equiv.apply_eq_iff_eq]

variable {width height : ℕ} [NeZero width] [NeZero height]
local notation "TV" => TorusVertex width height
local notation "FV" => TorusVertex (width * 2) (height * 2)
local notation "TB" => TorusLabelledBond width height
local notation "tT" => torusLabelledBondTail (width := width) (height := height)
local notation "tH" => torusLabelledBondHead (width := width) (height := height)

/-- Place a four-leg site tensor `(Fin 4 → X) → P → ℂ` at each vertex of the
labelled torus multigraph `TorusLabelledBond width height` for all positive
periods `width, height ≥ 1`. Source: SCP10, Definition 5.1 and Observation 6.6. -/
def torusLabelledFourLegSite {X P : Type*} [Fintype X] [DecidableEq X]
    (a : TV → (Fin 4 → X) → P → ℂ) (v : TV)
    (η : LocalConfig tT tH (fun _ => X) v) (s : P) : ℂ :=
  let c := torusLocalTupleEquiv v η
  a v ![c.1, c.2.1, c.2.2.1, c.2.2.2] s

/-- Identify the four bundled incident legs at a labelled torus vertex with the
eight separate boundary legs of a `2 × 2` block, for all `width, height ≥ 1`.
Source: SCP10, Observation 6.6, lines 1888–1906. -/
def twoByTwoLabelledBoundaryEquiv {X : Type*} [Fintype X] [DecidableEq X] (v : TV) :
    LocalConfig tT tH (fun _ => X × (Unit → X)) v ≃ (Fin 4 × Fin 2 → X) :=
  (((torusLocalTupleEquiv v).trans (finFourArrowEquiv (X × (Unit → X))).symm).trans
    ((Equiv.refl (Fin 4)).arrowCongr pairUnitBundleEquiv.symm)).trans twoByTwoBoundaryEquiv

/-- The literal four-site `2 × 2` contracted tensor placed on the labelled torus
multigraph `TorusLabelledBond width height` with bundled regular edge alphabet
`X × (Unit → X)`, valid for all `width, height ≥ 1`. Source: SCP10, lines 1888–1906. -/
def twoByTwoBundledLabelledSite {X P : Type*} [Fintype X] [DecidableEq X]
    (a : FV → (Fin 4 → X) → P → ℂ) (v : TV)
    (η : LocalConfig tT tH (fun _ => X × (Unit → X)) v) (σ : Fin 4 → P) : ℂ :=
  twoByTwoTensor (fun i => a (kitaevPeriodicTilingEquiv (v, i)))
    (twoByTwoBoundaryEquiv.symm (twoByTwoLabelledBoundaryEquiv v η)) σ

variable {G P : Type*} [Group G] [Fintype G] [DecidableEq G] [Fintype P]

/-- A four-leg regular `G`-isometric tensor remains `G`-isometric on the
labelled torus multigraph `TorusLabelledBond width height` for all positive
periods `width, height ≥ 1`. Source: SCP10, Observations 6.5–6.6. -/
theorem isGIsometric_torusLabelledFourLegSite
    {a : (Fin 4 → G) → P → ℂ}
    (ha : IsGIsometric (regularLegRepresentation (Fin 4)) (regularSiteMap a)) (v : TV) :
    IsGIsometric
      (incidentRepresentation tT tH (fun _ => G) (fun _ => leftRegularMatrix G) v)
      (localSiteMap tT tH (fun _ => G) (torusLabelledFourLegSite (fun _ => a)) v) := by
  let E : LocalConfig tT tH (fun _ => G) v ≃ (Fin 4 → G) :=
    (torusLocalTupleEquiv v).trans (finFourArrowEquiv G).symm
  have hE_smul (g : G) (η : LocalConfig tT tH (fun _ => G) v) : E (g • η) = g • E η := by
    funext i; fin_cases i <;> rfl
  refine ha.of_coordinateEquiv E (Equiv.refl P) ?_ ?_
  · intro g x; funext θ
    rw [Function.comp_apply, incidentRepresentation_leftRegular_eq_regularLeg,
      regularLegRepresentation_apply, regularLegRepresentation_apply]
    congr 1; exact E.injective (by rw [hE_smul, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
  · intro x; funext s
    change (∑ η, torusLabelledFourLegSite (fun _ => a) v η s * x η) =
      ∑ θ, a θ s * x (E.symm θ)
    rw [← E.sum_comp]
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [Equiv.symm_apply_apply]; rfl

omit [Fintype P] in
/-- The labelled-bond torus contraction with `torusLabelledClosure g h` equals the
native `torusGClosure` for all positive periods `width, height ≥ 1` and all
`g, h : G`. Source: SCP10, Definition 5.6, lines 1515–1525. -/
theorem network_torusLabelledFourLegSite_closure
    (a : (Fin 4 → G) → P → ℂ) (g h : G) (σ : TV → P) :
    network tT tH (fun _ => G) (torusLabelledFourLegSite (fun _ => a))
        (fun e => leftRegularMatrix G (torusLabelledClosure g h e)) σ =
      torusGClosure (width := width) (height := height)
        (leftRegularMatrix G) (fun t r d l => a ![t, r, d, l]) g h σ := by
  have hnet := labelledNetwork_eq_torusBondNetwork (width := width) (height := height)
    (fun v c => a ![c.1, c.2.1, c.2.2.1, c.2.2.2] (σ v))
    (fun e => leftRegularMatrix G (torusLabelledClosure g h e))
  refine hnet.trans ?_
  unfold torusGClosure; congr 1
  · funext v; by_cases hv : v.1 + 1 = 0 <;>
      simp [torusLabelledClosure, torusHorizontalClosure, hv]
  · funext v; by_cases hv : v.2 + 1 = 0 <;>
      simp [torusLabelledClosure, torusVerticalClosure, hv]

/-- Local `G`-isometry of the literal `2 × 2` blocked tensor on
`TorusLabelledBond width height` follows purely from fine-site `G`-isometry,
for all positive periods `width, height ≥ 1`. Source: SCP10, lines 1875–1906. -/
theorem isGIsometric_twoByTwoBundledLabelledSite
    (a : FV → (Fin 4 → G) → P → ℂ)
    (ha : ∀ v, IsGIsometric (regularLegRepresentation (Fin 4)) (regularSiteMap (a v))) (v : TV) :
    IsGIsometric
      (incidentRepresentation tT tH (fun _ => G × (Unit → G))
        (fun _ => regularBundleMatrix Unit) v)
      (localSiteMap tT tH (fun _ => G × (Unit → G)) (twoByTwoBundledLabelledSite a) v) := by
  let E := twoByTwoLabelledBoundaryEquiv (width := width) (height := height) (X := G) v
  have hE_smul (g : G) (η : LocalConfig tT tH (fun _ => G × (Unit → G)) v) :
      E (g • η) = g • E η := by
    funext p; rcases p with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> rfl
  have hsep := isGIsometric_twoByTwoSeparatedTensor
    (fun i => a (kitaevPeriodicTilingEquiv (v, i)))
    (fun i => ha (kitaevPeriodicTilingEquiv (v, i)))
  refine hsep.of_coordinateEquiv E (Equiv.refl (Fin 4 → P)) ?_ ?_
  · intro g x; funext θ
    rw [Function.comp_apply, incidentRepresentation_regularBundle_apply,
      regularLegRepresentation_apply]
    congr 1; exact E.injective (by rw [hE_smul, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
  · intro x; funext s
    change (∑ η, twoByTwoBundledLabelledSite a v η s * x η) =
      ∑ θ, twoByTwoTensor (fun i => a (kitaevPeriodicTilingEquiv (v, i)))
        (twoByTwoBoundaryEquiv.symm θ) s * x (E.symm θ)
    rw [← E.sum_comp]
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [Equiv.symm_apply_apply]; rfl

omit [Fintype P] in
/-- Exact untwisted fine-to-coarse contraction identity on `TorusLabelledBond`
for arbitrary site-dependent fine tensors and all positive coarse periods
`width, height ≥ 1`. Source: SCP10, Observation 6.6, lines 1888–1906. -/
theorem twoByTwoFineState_eq_twoByTwoBundledLabelledSite
    (a : FV → (Fin 4 → G) → P → ℂ) (σ : FV → P) :
    twoByTwoFineState a σ =
      network tT tH (fun _ => G × (Unit → G)) (twoByTwoBundledLabelledSite a)
        (fun _ => regularBundleMatrix Unit 1) (twoByTwoPhysicalEquiv σ) := by
  rw [twoByTwoFineState, torusBondNetwork_eq_twoByTwoBlocked]
  have hnet := labelledNetwork_eq_torusBondNetwork (width := width) (height := height)
    (fun v (c : (G × G) × (G × G) × (G × G) × (G × G)) =>
      twoByTwoTensor (fun i => a (kitaevPeriodicTilingEquiv (v, i)))
        ![c.1, c.2.1, c.2.2.1, c.2.2.2] (twoByTwoPhysicalEquiv σ v))
    (fun _ => (1 : Matrix (G × G) (G × G) ℂ))
  change torusBondNetwork _ (fun _ => 1) (fun _ => 1) = _
  rw [← hnet]
  have hre := network_equiv_alphabet tT tH (fun _ : TB => pairUnitBundleEquiv (X := G))
    (fun v η (_ : PUnit.{1}) =>
      let c := torusLocalTupleEquiv v η
      twoByTwoTensor (fun i => a (kitaevPeriodicTilingEquiv (v, i)))
        ![c.1, c.2.1, c.2.2.1, c.2.2.2] (twoByTwoPhysicalEquiv σ v))
    (fun _ => (1 : Matrix (G × G) (G × G) ℂ)) (fun _ => PUnit.unit.{1})
  rw [← hre]
  have hmat : (fun (_ : TB) (x y : G × (Unit → G)) =>
      (1 : Matrix (G × G) (G × G) ℂ) (pairUnitBundleEquiv.symm x)
        (pairUnitBundleEquiv.symm y)) =
      fun _ => regularBundleMatrix Unit (1 : G) := by
    funext _ x y
    simp [Matrix.one_apply]
  rw [hmat]; rfl

omit [Fintype P] in
/-- Exact native-closure fine-to-coarse contraction identity on
`TorusLabelledBond width height` for all positive coarse periods
`width, height ≥ 1` and all closure pairs `(g, h) : G × G`.
Source: SCP10, Definition 5.6 and Observation 6.6, lines 1515–1525 and 1888–1909. -/
theorem torusGClosure_leftRegular_eq_twoByTwoBundledLabelledSite
    (a : (Fin 4 → G) → P → ℂ) (g h : G) (σ : FV → P) :
    torusGClosure (width := width * 2) (height := height * 2)
        (leftRegularMatrix G) (fun t r d l => a ![t, r, d, l]) g h σ =
      network tT tH (fun _ => G × (Unit → G))
        (twoByTwoBundledLabelledSite (fun _ => a))
        (fun e => regularBundleMatrix Unit (torusLabelledClosure g h e))
        (twoByTwoPhysicalEquiv σ) := by
  have hfour (α : Fin 4 → G) : ![α 0, α 1, α 2, α 3] = α := by
    funext i; fin_cases i <;> rfl
  have hgeo := torusGClosure_leftRegular_eq_twoByTwoBlocked
    (width := width) (height := height) (fun t r b l => a ![t, r, b, l]) g h σ
  simp only [hfour] at hgeo
  rw [hgeo]
  have hnet := labelledNetwork_eq_torusBondNetwork (width := width) (height := height)
    (fun v (c : (G × G) × (G × G) × (G × G) × (G × G)) =>
      twoByTwoTensor (fun _ => a) ![c.1, c.2.1, c.2.2.1, c.2.2.2] (twoByTwoPhysicalEquiv σ v))
    (fun e => pairedLeftRegularMatrix G (torusLabelledClosure g h e))
  have hcl :
      torusGClosure (width := width) (height := height) (pairedLeftRegularMatrix G)
          (fun t r b l => twoByTwoTensor (fun _ => a) ![t, r, b, l]) g h
          (twoByTwoPhysicalEquiv σ) =
        torusBondNetwork (fun v c => twoByTwoTensor (fun _ => a)
            ![c.1, c.2.1, c.2.2.1, c.2.2.2] (twoByTwoPhysicalEquiv σ v))
          (fun v => pairedLeftRegularMatrix G (torusLabelledClosure g h (v, false)))
          (fun v => pairedLeftRegularMatrix G (torusLabelledClosure g h (v, true))) := by
    unfold torusGClosure; congr 1
    · funext v; by_cases hv : v.1 + 1 = 0 <;>
        simp [torusLabelledClosure, torusHorizontalClosure, hv]
    · funext v; by_cases hv : v.2 + 1 = 0 <;>
        simp [torusLabelledClosure, torusVerticalClosure, hv]
  rw [hcl, ← hnet]
  have hre := network_equiv_alphabet tT tH (fun _ : TB => pairUnitBundleEquiv (X := G))
    (fun v η (_ : PUnit.{1}) =>
      let c := torusLocalTupleEquiv v η
      twoByTwoTensor (fun _ => a) ![c.1, c.2.1, c.2.2.1, c.2.2.2] (twoByTwoPhysicalEquiv σ v))
    (fun e => pairedLeftRegularMatrix G (torusLabelledClosure g h e)) (fun _ => PUnit.unit.{1})
  rw [← hre]
  have hmat : (fun (e : TB) (x y : G × (Unit → G)) =>
      pairedLeftRegularMatrix G (torusLabelledClosure g h e)
        (pairUnitBundleEquiv.symm x) (pairUnitBundleEquiv.symm y)) =
      fun (e : TB) => regularBundleMatrix Unit (torusLabelledClosure g h e) := by
    funext e x y; exact (regularBundleMatrix_unit_eq_paired _ _ _).symm
  rw [hmat]; rfl

/-- The full product block physical support pulled back to the fine Hilbert space
via the physical grouping unitary, valid for all positive periods `w, h ≥ 1`.
Source: SCP10, Observations 6.4–6.6. -/
def twoByTwoMultigraphFinePhysicalSupport (a : FV → (Fin 4 → G) → P → ℂ) :
    Submodule ℂ (EuclideanSpace ℂ (FV → P)) :=
  (Matrix.toEuclideanLin (Matrix.piKronecker
    (fun v s η => twoByTwoBundledLabelledSite a v η s))).range.comap
      twoByTwoPhysicalRegroupingIsometry.toLinearEquiv.toLinearMap

/-- Restricting the physical grouping unitary to the fine block support gives an
isometric equivalence onto the coarse block support, for all `w, h ≥ 1`. -/
def twoByTwoMultigraphPhysicalSupportRegrouping (a : FV → (Fin 4 → G) → P → ℂ) :
    twoByTwoMultigraphFinePhysicalSupport a ≃ₗᵢ[ℂ]
      (Matrix.toEuclideanLin (Matrix.piKronecker
        (fun v s η => twoByTwoBundledLabelledSite a v η s))).range :=
  { twoByTwoPhysicalRegroupingIsometry.toLinearEquiv.ofSubmodule' _ with
    norm_map' x := twoByTwoPhysicalRegroupingIsometry.norm_map x.val }

/-- Every untwisted fine state lies in `twoByTwoMultigraphFinePhysicalSupport a`
for all positive coarse periods `width, height ≥ 1`. Source: SCP10, Observations 6.4–6.6. -/
theorem twoByTwoMultigraphFineState_mem_physicalSupport (a : FV → (Fin 4 → G) → P → ℂ) :
    WithLp.toLp 2 (twoByTwoFineState a) ∈ twoByTwoMultigraphFinePhysicalSupport a := by
  change twoByTwoPhysicalRegroupingIsometry (WithLp.toLp 2 (twoByTwoFineState a)) ∈
    (Matrix.toEuclideanLin (Matrix.piKronecker
      (fun v s η => twoByTwoBundledLabelledSite a v η s))).range
  have heq : twoByTwoPhysicalRegroupingIsometry (WithLp.toLp 2 (twoByTwoFineState a)) =
      WithLp.toLp 2 (network tT tH (fun _ => G × (Unit → G)) (twoByTwoBundledLabelledSite a)
        (fun _ => regularBundleMatrix Unit 1)) := by
    apply WithLp.ofLp_injective 2; funext τ
    change twoByTwoFineState a (twoByTwoPhysicalEquiv.symm τ) = _
    rw [twoByTwoFineState_eq_twoByTwoBundledLabelledSite, Equiv.apply_symm_apply]
  rw [heq]
  exact network_mem_euclideanRange_piKronecker_siteMap tT tH
    (twoByTwoBundledLabelledSite a) (fun _ => regularBundleMatrix Unit 1)

/-- Every native fine closure `(g, h)` lies in the same fixed full block physical
support for all positive coarse periods `width, height ≥ 1`.
Source: SCP10, Definition 5.6 and Observations 6.4–6.6. -/
theorem twoByTwoMultigraphFineClosure_mem_physicalSupport
    (a : (Fin 4 → G) → P → ℂ) (g h : G) :
    WithLp.toLp 2 (torusGClosure (width := width * 2) (height := height * 2)
      (leftRegularMatrix G) (fun t r d l => a ![t, r, d, l]) g h) ∈
        twoByTwoMultigraphFinePhysicalSupport (fun _ : FV => a) := by
  change twoByTwoPhysicalRegroupingIsometry (width := width) (height := height)
      (WithLp.toLp 2 (torusGClosure (width := width * 2) (height := height * 2)
        (leftRegularMatrix G) (fun t r d l => a ![t, r, d, l]) g h)) ∈
    (Matrix.toEuclideanLin (Matrix.piKronecker
      (fun v s η => twoByTwoBundledLabelledSite (fun _ : FV => a) v η s))).range
  have heq : twoByTwoPhysicalRegroupingIsometry (width := width) (height := height)
      (WithLp.toLp 2 (torusGClosure (width := width * 2) (height := height * 2)
        (leftRegularMatrix G) (fun t r d l => a ![t, r, d, l]) g h)) =
      WithLp.toLp 2 (network tT tH (fun _ => G × (Unit → G))
        (twoByTwoBundledLabelledSite (fun _ => a))
        (fun e => regularBundleMatrix Unit (torusLabelledClosure g h e))) := by
    apply WithLp.ofLp_injective 2; funext τ
    change torusGClosure (width := width * 2) (height := height * 2)
      (leftRegularMatrix G) (fun t r d l => a ![t, r, d, l]) g h
        (twoByTwoPhysicalEquiv.symm τ) = _
    rw [torusGClosure_leftRegular_eq_twoByTwoBundledLabelledSite, Equiv.apply_symm_apply]
  rw [heq]
  exact network_mem_euclideanRange_piKronecker_siteMap tT tH
    (twoByTwoBundledLabelledSite (fun _ : FV => a))
    (fun e => regularBundleMatrix Unit (torusLabelledClosure g h e))

/-- The actual fine native closure `(g, h)` as an element of the fixed full block
physical support, for all positive coarse periods `width, height ≥ 1`.
Source: SCP10, Definition 5.6 and Observation 6.6. -/
def twoByTwoMultigraphSupportedClosure (a : (Fin 4 → G) → P → ℂ) (g h : G) :
    twoByTwoMultigraphFinePhysicalSupport (fun _ : FV => a) :=
  ⟨WithLp.toLp 2 (torusGClosure (leftRegularMatrix G)
      (fun t r d l => a ![t, r, d, l]) g h),
    twoByTwoMultigraphFineClosure_mem_physicalSupport a g h⟩

/-- The exact positive scalar before state normalization on `TorusLabelledBond`,
valid for all `width, height ≥ 1` (with `|TB| = 2 w h` coarse bonds, retaining
all self-loops and parallel bonds). Source: SCP10, Observation 6.6. -/
def twoByTwoMultigraphOriginalScale (ca cb : TV → ℝ) : ℝ :=
  (∏ v : TV, Real.sqrt (ca v) / Real.sqrt (cb v)) *
    Real.sqrt (Fintype.card G : ℝ) ^ Fintype.card TB

omit [DecidableEq G] in
/-- All block and Bell normalization factors are strictly positive for all
`width, height ≥ 1`. Source: SCP10, Observation 6.6. -/
theorem twoByTwoMultigraphOriginalScale_pos (ca cb : TV → ℝ)
    (ha : ∀ v, 0 < ca v) (hb : ∀ v, 0 < cb v) :
    0 < twoByTwoMultigraphOriginalScale (G := G) ca cb :=
  mul_pos
    (Finset.prod_pos fun v _ => div_pos (Real.sqrt_pos.mpr (ha v)) (Real.sqrt_pos.mpr (hb v)))
    (pow_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) _)

/-- **All-period (`width, height ≥ 1`) canonical-coarse `2 × 2` physical blocking:**
for heterogeneous regular `G`-isometric fine tensors on any doubled torus
`(2w) × (2h)` (`w, h ≥ 1`), the multigraph physical disentangler separates the
fine state into the canonical coarse regular PEPS on `TorusLabelledBond` times
one unit Bell pair per coarse bond. Source: SCP10, Observations 6.5–6.6. -/
theorem exists_regularTwoByTwoMultigraphPhysicalSupportIsometry
    (a : FV → (Fin 4 → G) → P → ℂ)
    (ha : ∀ v, IsGIsometric (regularLegRepresentation (Fin 4)) (regularSiteMap (a v))) :
    ∃ c : TV → ℝ, (∀ v, 0 < c v) ∧
      ∃ I : twoByTwoMultigraphFinePhysicalSupport a →ₗᵢ[ℂ]
        EuclideanSpace ℂ (((v : TV) → LocalConfig tT tH (fun _ => G) v) ×
          ((v : TV) → LocalConfig tT tH (fun _ => Unit → G) v)),
        (∀ x, (I x).ofLp = regularMultigraphPhysicalDisentangler tT tH (fun _ => Unit)
          (twoByTwoBundledLabelledSite a) c
            (fun τ => x.val (twoByTwoPhysicalEquiv.symm τ))) ∧
        I ⟨WithLp.toLp 2 (twoByTwoFineState a),
            twoByTwoMultigraphFineState_mem_physicalSupport a⟩ =
          ((∏ v : TV, (Real.sqrt (c v) : ℂ)) *
            (Real.sqrt (Fintype.card G : ℝ) : ℂ) ^ Fintype.card TB) •
            physicalStateProduct
              (WithLp.toLp 2 (network tT tH (fun _ => G)
                (DependentBondNetwork.averagingSite tT tH (fun _ => G)
                  (fun _ => leftRegularMatrix G))
                (fun _ => leftRegularMatrix G 1)))
              (WithLp.toLp 2 (regularMultigraphNormalizedBell tT tH (fun _ => Unit))) := by
  obtain ⟨c, hc, Im, hIm, hstate⟩ :=
    exists_regularMultigraphPhysicalSupportIsometry tT tH (fun _ => Unit)
      (twoByTwoBundledLabelledSite a) (isGIsometric_twoByTwoBundledLabelledSite a ha)
  refine ⟨c, hc, Im.comp (twoByTwoMultigraphPhysicalSupportRegrouping a).toLinearIsometry,
    fun x => hIm (twoByTwoMultigraphPhysicalSupportRegrouping a x), ?_⟩
  have hgroup : twoByTwoMultigraphPhysicalSupportRegrouping a
      ⟨WithLp.toLp 2 (twoByTwoFineState a), twoByTwoMultigraphFineState_mem_physicalSupport a⟩ =
      ⟨WithLp.toLp 2 (network tT tH (fun _ => G × (Unit → G))
          (twoByTwoBundledLabelledSite a) (fun _ => regularBundleMatrix Unit 1)),
        network_mem_euclideanRange_piKronecker_siteMap tT tH
          (twoByTwoBundledLabelledSite a) (fun _ => regularBundleMatrix Unit 1)⟩ := by
    apply Subtype.ext; apply WithLp.ofLp_injective 2; funext τ
    change twoByTwoFineState a (twoByTwoPhysicalEquiv.symm τ) = _
    rw [twoByTwoFineState_eq_twoByTwoBundledLabelledSite, Equiv.apply_symm_apply]
  change Im (twoByTwoMultigraphPhysicalSupportRegrouping a
    ⟨WithLp.toLp 2 (twoByTwoFineState a), twoByTwoMultigraphFineState_mem_physicalSupport a⟩) = _
  rw [hgroup, hstate (fun _ => (1 : G))]
  congr 1
  simp

/-- **All-period (`width, height ≥ 1`) uniform twisted & coherent `2 × 2` original-tensor
fixed-point renormalization:** for any finite group `G`, any finite physical
alphabet `P`, any homogeneous regular `G`-isometric four-leg tensor `a`, and
**all positive coarse periods `width, height ≥ 1`** (including self-loop periods
`w = 1` or `h = 1` and parallel-bond periods `w = 2` or `h = 2`), one
closure-independent Hilbert-space isometry `I` on the full block physical
support transports every native closure `(g, h)` and every coherent
superposition to the same original coarse tensor `a` tensored with the fixed
unit Bell product `Ω_TB` on all `2 w h` coarse bonds. The version with a unitary on the whole
physical space is `exists_regularTwoByTwoInhomogeneousUnitary_torus`.
Source: SCP10, Definition 5.6, Theorem 5.9, and Observation 6.6. -/
theorem exists_regularTwoByTwoMultigraphTwistedTensorIsometry
    (a : (Fin 4 → G) → P → ℂ)
    (ha : IsGIsometric (regularLegRepresentation (Fin 4)) (regularSiteMap a)) :
    let χ := fun g h => WithLp.toLp 2 (torusGClosure (width := width) (height := height)
      (leftRegularMatrix G) (fun t r d l => a ![t, r, d, l]) g h)
    let ω := WithLp.toLp 2 (regularMultigraphNormalizedBell tT tH (G := G) (fun _ => Unit))
    ‖ω‖ = 1 ∧
      ∃ ca cb : TV → ℝ, (∀ v, 0 < ca v) ∧ (∀ v, 0 < cb v) ∧
        ∃ F : (v : TV) → Matrix (P × LocalConfig tT tH (fun _ => Unit → G) v) (Fin 4 → P) ℂ,
        ∃ I : twoByTwoMultigraphFinePhysicalSupport (fun _ : FV => a) →ₗᵢ[ℂ]
          EuclideanSpace ℂ ((TV → P) × ((v : TV) → LocalConfig tT tH (fun _ => Unit → G) v)),
          (∀ x σ, I x σ = (Matrix.piKronecker F).mulVecLin
            (fun τ => x.val (twoByTwoPhysicalEquiv.symm τ)) (fun v => (σ.1 v, σ.2 v))) ∧
          (∀ g h, twoByTwoMultigraphSupportedClosure (width := width) (height := height) a g h ≠ 0 ∧
            χ g h ≠ 0 ∧
            I (twoByTwoMultigraphSupportedClosure (width := width) (height := height) a g h) =
              (twoByTwoMultigraphOriginalScale (G := G) ca cb : ℂ) •
                physicalStateProduct (χ g h) ω ∧
            I ((‖twoByTwoMultigraphSupportedClosure (width := width) (height := height) a g h‖ :
                  ℂ)⁻¹ •
                twoByTwoMultigraphSupportedClosure (width := width) (height := height) a g h) =
              physicalStateProduct ((‖χ g h‖ : ℂ)⁻¹ • χ g h) ω) ∧
          ∀ c : G × G → ℂ,
            let x := ∑ p, c p •
              twoByTwoMultigraphSupportedClosure (width := width) (height := height) a p.1 p.2
            let y := ∑ p, c p • χ p.1 p.2
            I x = (twoByTwoMultigraphOriginalScale (G := G) ca cb : ℂ) •
                physicalStateProduct y ω ∧
              (x ≠ 0 ↔ y ≠ 0) ∧
              I ((‖x‖ : ℂ)⁻¹ • x) = physicalStateProduct ((‖y‖ : ℂ)⁻¹ • y) ω := by
  classical
  dsimp only
  let A := torusLabelledFourLegSite (width := width) (height := height) (fun _ => a)
  let B := twoByTwoBundledLabelledSite (width := width) (height := height) (fun _ : FV => a)
  obtain ⟨ca, cb, hca, hcb, F, J, hJ, hstate⟩ :=
    exists_regularMultigraphInsertedOriginalTensorIsometry tT tH (fun _ => Unit) A B
      (isGIsometric_torusLabelledFourLegSite ha)
      (isGIsometric_twoByTwoBundledLabelledSite (fun _ => a) (fun _ => ha))
  let I := J.comp (twoByTwoMultigraphPhysicalSupportRegrouping (fun _ : FV => a)).toLinearIsometry
  have hfactor (g h : G) :
      I (twoByTwoMultigraphSupportedClosure (width := width) (height := height) a g h) =
        (twoByTwoMultigraphOriginalScale (G := G) ca cb : ℂ) •
          physicalStateProduct
            (WithLp.toLp 2 (torusGClosure (width := width) (height := height)
              (leftRegularMatrix G) (fun t r d l => a ![t, r, d, l]) g h))
            (WithLp.toLp 2 (regularMultigraphNormalizedBell tT tH (G := G) (fun _ => Unit))) := by
    have hgroup : twoByTwoMultigraphPhysicalSupportRegrouping (fun _ : FV => a)
        (twoByTwoMultigraphSupportedClosure (width := width) (height := height) a g h) =
        ⟨WithLp.toLp 2 (network tT tH (fun _ => G × (Unit → G)) B
            (fun e => regularBundleMatrix Unit (torusLabelledClosure g h e))),
          network_mem_euclideanRange_piKronecker_siteMap tT tH B _⟩ := by
      apply Subtype.ext; apply WithLp.ofLp_injective 2; funext τ
      change torusGClosure (width := width * 2) (height := height * 2)
        (leftRegularMatrix G) (fun t r d l => a ![t, r, d, l]) g h
          (twoByTwoPhysicalEquiv.symm τ) = _
      rw [torusGClosure_leftRegular_eq_twoByTwoBundledLabelledSite, Equiv.apply_symm_apply]
    change J (twoByTwoMultigraphPhysicalSupportRegrouping _ _) = _
    rw [hgroup, hstate (torusLabelledClosure g h)]
    have hsc :
        (((∏ v : TV, Real.sqrt (ca v) / Real.sqrt (cb v)) *
            ∏ _e : TB, Real.sqrt ((Fintype.card G : ℝ) ^ Fintype.card Unit) : ℝ) : ℂ) =
          (twoByTwoMultigraphOriginalScale (G := G) ca cb : ℂ) := by
      simp [twoByTwoMultigraphOriginalScale]
    rw [hsc]
    congr 2
    apply WithLp.ofLp_injective 2; funext σ
    exact network_torusLabelledFourLegSite_closure a g h σ
  have hω := norm_regularMultigraphNormalizedBell tT tH (G := G) (fun _ => Unit)
  refine ⟨hω, ca, cb, hca, hcb, F, I,
    fun x σ => hJ (twoByTwoMultigraphPhysicalSupportRegrouping (fun _ : FV => a) x) σ,
    fun g h => ?_, fun c => ?_⟩
  · have hfine : twoByTwoMultigraphSupportedClosure (width := width) (height := height)
        a g h ≠ 0 := by
      intro hz
      apply ha.regularFourLegClosure_ne_zero (width := width * 2) (height := height * 2) g h
      exact congrArg (fun x => WithLp.ofLp x.val) hz
    have hcoarse : WithLp.toLp 2 (torusGClosure (width := width) (height := height)
        (leftRegularMatrix G) (fun t r d l => a ![t, r, d, l]) g h) ≠ 0 := by
      intro hz
      exact ha.regularFourLegClosure_ne_zero g h (congrArg WithLp.ofLp hz)
    exact ⟨hfine, hcoarse, hfactor g h,
      LinearIsometry.normalized_physicalStateProduct I
        (twoByTwoMultigraphSupportedClosure (width := width) (height := height) a g h)
        (WithLp.toLp 2 (torusGClosure (width := width) (height := height)
          (leftRegularMatrix G) (fun t r d l => a ![t, r, d, l]) g h))
        (WithLp.toLp 2 (regularMultigraphNormalizedBell tT tH (G := G) (fun _ => Unit)))
        (twoByTwoMultigraphOriginalScale_pos ca cb hca hcb) hω (hfactor g h)⟩
  · exact LinearIsometry.coherent_physicalStateProduct I
      (fun p : G × G =>
        twoByTwoMultigraphSupportedClosure (width := width) (height := height) a p.1 p.2) _ _
      (twoByTwoMultigraphOriginalScale_pos ca cb hca hcb) hω (fun p => hfactor p.1 p.2) c

/-- **All-period (`width, height ≥ 1`) untwisted `2 × 2` original-tensor fixed-point
renormalization:** specialization of `exists_regularTwoByTwoMultigraphTwistedTensorIsometry`
to the untwisted torus (`g = h = 1`), giving both the unnormalized scalar-exact
and normalized unit-state fixed-point identities for all positive coarse periods
`width, height ≥ 1`. Source: SCP10, Observation 6.6, lines 1888–1909. -/
theorem exists_regularTwoByTwoMultigraphOriginalTensorIsometry
    (a : (Fin 4 → G) → P → ℂ)
    (ha : IsGIsometric (regularLegRepresentation (Fin 4)) (regularSiteMap a)) :
    let ψ := WithLp.toLp 2 (twoByTwoFineState (width := width) (height := height) (fun _ => a))
    let χ := WithLp.toLp 2 (fun σ : TV → P =>
      torusBondNetwork (fun v c => a ![c.1, c.2.1, c.2.2.1, c.2.2.2] (σ v)) 1 1)
    let ω := WithLp.toLp 2 (regularMultigraphNormalizedBell tT tH (G := G) (fun _ => Unit))
    ψ ≠ 0 ∧ χ ≠ 0 ∧ ‖ω‖ = 1 ∧
      ∃ ca cb : TV → ℝ, (∀ v, 0 < ca v) ∧ (∀ v, 0 < cb v) ∧
        ∃ F : (v : TV) → Matrix (P × LocalConfig tT tH (fun _ => Unit → G) v) (Fin 4 → P) ℂ,
        ∃ I : twoByTwoMultigraphFinePhysicalSupport (fun _ : FV => a) →ₗᵢ[ℂ]
          EuclideanSpace ℂ ((TV → P) × ((v : TV) → LocalConfig tT tH (fun _ => Unit → G) v)),
          (∀ x σ, I x σ = (Matrix.piKronecker F).mulVecLin
            (fun τ => x.val (twoByTwoPhysicalEquiv.symm τ)) (fun v => (σ.1 v, σ.2 v))) ∧
          I ⟨ψ, twoByTwoMultigraphFineState_mem_physicalSupport (fun _ => a)⟩ =
            (twoByTwoMultigraphOriginalScale (G := G) ca cb : ℂ) •
              physicalStateProduct χ ω ∧
          I ((‖ψ‖ : ℂ)⁻¹ • ⟨ψ, twoByTwoMultigraphFineState_mem_physicalSupport (fun _ => a)⟩) =
            physicalStateProduct ((‖χ‖ : ℂ)⁻¹ • χ) ω := by
  dsimp only
  obtain ⟨hω, ca, cb, hca, hcb, F, I, hI, hcl, _⟩ :=
    exists_regularTwoByTwoMultigraphTwistedTensorIsometry (width := width) (height := height) a ha
  have hcl_one {w h : ℕ} [NeZero w] [NeZero h] :
      torusGClosure (width := w) (height := h)
          (leftRegularMatrix G) (fun t r d l => a ![t, r, d, l]) 1 1 =
        fun σ : TorusVertex w h → P =>
          torusBondNetwork (fun v c => a ![c.1, c.2.1, c.2.2.1, c.2.2.2] (σ v)) 1 1 := by
    funext σ; unfold torusGClosure; congr 1
    · funext v; simp [torusHorizontalClosure]
    · funext v; simp [torusVerticalClosure]
  obtain ⟨hfine, hcoarse, hfac, hnorm⟩ := hcl 1 1
  dsimp only at hcoarse hfac hnorm
  have hψ_eq :
      twoByTwoMultigraphSupportedClosure (width := width) (height := height) a 1 1 =
        ⟨WithLp.toLp 2 (twoByTwoFineState (width := width) (height := height) (fun _ => a)),
          twoByTwoMultigraphFineState_mem_physicalSupport (fun _ => a)⟩ := by
    apply Subtype.ext
    change WithLp.toLp 2 (torusGClosure (width := width * 2) (height := height * 2)
        (leftRegularMatrix G) (fun t r d l => a ![t, r, d, l]) 1 1) =
      WithLp.toLp 2 (twoByTwoFineState (width := width) (height := height) (fun _ => a))
    exact congrArg (WithLp.toLp 2) (hcl_one (w := width * 2) (h := height * 2))
  have hχ_eq :
      WithLp.toLp 2 (torusGClosure (width := width) (height := height)
          (leftRegularMatrix G) (fun t r d l => a ![t, r, d, l]) 1 1) =
        WithLp.toLp 2 (fun σ : TV → P =>
          torusBondNetwork (fun v c => a ![c.1, c.2.1, c.2.2.1, c.2.2.2] (σ v)) 1 1) :=
    congrArg (WithLp.toLp 2) (hcl_one (w := width) (h := height))
  rw [hψ_eq] at hfine hfac hnorm
  rw [hχ_eq] at hcoarse hfac hnorm
  refine ⟨fun h => hfine (Subtype.ext h), hcoarse, hω, ca, cb, hca, hcb, F, I, hI, hfac, hnorm⟩

end TorusLabelledTwoByTwoFixedPoint

end TNLean.PEPS
