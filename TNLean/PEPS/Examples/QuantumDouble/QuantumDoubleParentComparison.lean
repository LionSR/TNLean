/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Entropy.Renyi.VonNeumannBound
public import TNLean.PEPS.Examples.QuantumDouble.QuantumDouble
public import TNLean.PEPS.Examples.QuantumDouble.QuantumDoubleLatticeHamiltonian
public import TNLean.PEPS.Graph.Cell.TorusRegionRealization
public import TNLean.PEPS.Injectivity.Boundary.PureCutLocalEquivalence
public import TNLean.PEPS.Injectivity.TorusSector.RegularTorusCut
public import TNLean.PEPS.ParentHamiltonian.SemiRegular.TorusOrientedIncidentGInjectivity
import TNLean.PEPS.Examples.QuantumDouble.QuantumDoubleTorusKernel
import TNLean.PEPS.ParentHamiltonian.Torus.Labelled.TorusLabelledParentGroundSpace
import TNLean.PEPS.ParentHamiltonian.Torus.Labelled.TorusLabelledGroundStateEntropy
import QICLean.Representation.Character.SemiRegularGroupAlgebra
import TNLean.PEPS.Graph.Torus.TorusRectangleConnectivity
import TNLean.PEPS.Injectivity.Entropy.TorusRegionDensity

/-!
# Equivalence of the quantum-double and PEPS parent Hamiltonians

SCP10, arXiv:1001.3807v3, Eq. 7.10 / lines 2861–2923, Theorems 5.7, 5.9, 6.7,
and 6.9: the clockwise blocked tensor `K` inherits `G`-isometry (and hence
`G`-injectivity) from the dual tensor via the physical bijection
`quantumDoubleDualToK`, with respect to the unitary semi-regular right-regular
representation `rightRegularMatrix G`. Inverting virtual colors gives an
equivalent left-regular presentation with the same torus closures and parent
ground space.

Consequently, on every native periodic torus (`3 ≤ w, h`), the common kernel of
the explicit three-family quantum-double Hamiltonian is identically equal (not
merely contained in, and not merely locally annihilated by) to the kernel of
every positive plaquette PEPS parent Hamiltonian of `K`, as well as to the
canonical `regionParentGroundSpace`. In particular, all nonzero ground states
of the explicit quantum-double Hamiltonian are locally indistinguishable on
every contiguous simply connected region, related by a stripe unitary, and
carry flat reduced spectrum with Rényi entropies `(b - 1) log |G|`.

**Scope restriction (native simple torus):** Both periods are at least three.
See `docs/paper-gaps/scp10_quantum_double_local_hamiltonian.tex` and
`docs/paper-gaps/rmp_peps_examples_small_torus.tex`.
-/

@[expose] public section

open ManyBody (Edge)
open scoped BigOperators Matrix ComplexOrder

namespace TNLean.PEPS

section RepresentationAndTensor

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- Every right-regular permutation matrix is unitary. -/
theorem rightRegularMatrix_mem_unitaryGroup (g : G) :
    rightRegularMatrix G g ∈ Matrix.unitaryGroup G ℂ :=
  (Equiv.mulRight g).permMatrix_mem_unitaryGroup

/-- The right-regular permutation-matrix representation is semi-regular: its
matrices `{R_g}` are linearly independent over `ℂ`.
SCP10, arXiv:1001.3807v3, Definition 4.5 / lines 1010–1013. -/
theorem isSemiRegular_rightRegularMatrix :
    Representation.IsSemiRegular
      (Matrix.toLinAlgEquiv'.toMonoidHom.comp (rightRegularMatrix G)) := by
  apply Representation.isSemiRegular_of_linearIndependent
  rw [Fintype.linearIndependent_iff]
  intro c hc g
  have hv := congrFun (LinearMap.congr_fun hc (Pi.single g 1)) (1 : G)
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
    smul_eq_mul, LinearMap.zero_apply, Pi.zero_apply] at hv
  change ∑ k : G, c k * (rightRegularMatrix G k *ᵥ Pi.single g 1) 1 = 0 at hv
  simp only [Matrix.mulVec_single] at hv
  have hR (k : G) : rightRegularMatrix G k 1 g = if k = g then 1 else 0 := by
    simp [rightRegularMatrix, PEquiv.toMatrix_apply]
  simpa [hR] using hv

/-- Virtual color inversion `a ↦ a⁻¹` intertwines the left-regular and
right-regular matrix representations entrywise. -/
theorem leftRegularMatrix_inv_eq_rightRegularMatrix (g a b : G) :
    leftRegularMatrix G g a⁻¹ b⁻¹ = rightRegularMatrix G g a b := by
  have hiff : a⁻¹ = g * b⁻¹ ↔ a * g = b := by
    constructor <;> intro h
    · have := congrArg Inv.inv h
      simp only [mul_inv_rev, inv_inv] at this
      calc
        a * g = (b * g⁻¹) * g := by rw [this]
        _ = b := by group
    · subst h; group
  simp [rightRegularMatrix, PEquiv.toMatrix_apply, leftRegularMatrix_apply, hiff]

omit [Fintype G] [DecidableEq G] in
private theorem isGIsometric_siteMap_comp_equiv {X Phys₁ Phys₂ : Type*}
    [Fintype X] [Fintype Phys₁] [Fintype Phys₂]
    {ρ : Representation ℂ G ((X × X × X × X) → ℂ)}
    {a : X → X → X → X → Phys₁ → ℂ}
    (ha : IsGIsometric ρ (siteMap a)) (e : Phys₂ ≃ Phys₁) :
    IsGIsometric ρ (siteMap (fun t r b l s => a t r b l (e s))) := by
  have hmap (x : (X × X × X × X) → ℂ) (s : Phys₂) :
      siteMap (fun t r b l y => a t r b l (e y)) x s = siteMap a x (e s) := rfl
  refine ⟨⟨fun g => ?_, fun x hx hTx => ?_⟩, ?_⟩
  · refine LinearMap.ext fun x => funext fun s => ?_
    exact congrFun (LinearMap.congr_fun (ha.invariant g) x) (e s)
  · apply ha.injOn_invariants x hx
    funext s
    simpa [hmap, e.apply_symm_apply] using congrFun hTx (e.symm s)
  · obtain ⟨c, hc, hinner⟩ := ha.exists_inner_eq
    refine ⟨c, hc, fun x hx y hy => ?_⟩
    have hdot :
        dotProduct (star (siteMap (fun t r b l s => a t r b l (e s)) x))
            (siteMap (fun t r b l s => a t r b l (e s)) y) =
          dotProduct (star (siteMap a x)) (siteMap a y) := by
      simp only [dotProduct, Pi.star_apply, hmap]
      exact e.sum_comp fun s => star (siteMap a x s) * siteMap a y s
    rw [hdot, hinner x hx y hy]

/-- The clockwise `K`-tensor of SCP10, arXiv:1001.3807v3, Eq. 7.10 is `G`-isometric
for the right-regular representation `rightRegularMatrix G`, transported from
`quantumDoubleDualTensor` along the physical bijection `quantumDoubleDualToK`. -/
theorem isGIsometric_quantumDoubleKTensor :
    IsGIsometric (torusLegRep (rightRegularMatrix G))
      (siteMap (quantumDoubleKTensor G)) := by
  rw [← colorShiftRep_eq_torusLegRep]
  have hfun : quantumDoubleKTensor G =
      fun t r b l s => quantumDoubleDualTensor G t r b l (quantumDoubleDualToK.symm s) := by
    funext t r b l s
    exact quantumDoubleKTensor_eq_dual t r b l s
  rw [hfun]
  exact isGIsometric_siteMap_comp_equiv isGIsometric_quantumDoubleDualTensor
    quantumDoubleDualToK.symm

/-- The clockwise `K`-tensor is `G`-injective for `rightRegularMatrix G`. -/
theorem isGInjective_quantumDoubleKTensor :
    IsGInjective (torusLegRep (rightRegularMatrix G))
      (siteMap (quantumDoubleKTensor G)) :=
  isGIsometric_quantumDoubleKTensor.toIsGInjective

variable (G) in
/-- The clockwise `K`-tensor with its four-spin physical alphabet enumerated by
`Fin |G⁴|`, as in the parent Hamiltonian of a general torus PEPS. -/
noncomputable def quantumDoubleKSiteTensor (p q r s : G)
    (i : Fin (Fintype.card (G × G × G × G))) : ℂ :=
  quantumDoubleKTensor G p q r s ((Fintype.equivFin (G × G × G × G)).symm i)

/-- The enumerated clockwise `K`-tensor is `G`-isometric for `rightRegularMatrix G`. -/
theorem isGIsometric_quantumDoubleKSiteTensor :
    IsGIsometric (torusLegRep (rightRegularMatrix G))
      (siteMap (quantumDoubleKSiteTensor G)) :=
  isGIsometric_siteMap_comp_equiv isGIsometric_quantumDoubleKTensor
    (Fintype.equivFin (G × G × G × G)).symm

/-- The enumerated clockwise `K`-tensor is `G`-injective for `rightRegularMatrix G`. -/
theorem isGInjective_quantumDoubleKSiteTensor :
    IsGInjective (torusLegRep (rightRegularMatrix G))
      (siteMap (quantumDoubleKSiteTensor G)) :=
  isGIsometric_quantumDoubleKSiteTensor.toIsGInjective

variable (G) in
/-- The clockwise `K`-tensor with inverted virtual colors `(p⁻¹, q⁻¹, r⁻¹, s⁻¹)`,
which realizes the left-regular virtual representation `leftRegularMatrix G`
while preserving the physical tensor network and all torus closures identically. -/
noncomputable def quantumDoubleKLeftRegularSiteTensor (p q r s : G)
    (i : Fin (Fintype.card (G × G × G × G))) : ℂ :=
  quantumDoubleKSiteTensor G p⁻¹ q⁻¹ r⁻¹ s⁻¹ i

/-- Virtual color inversion transports `G`-isometry of `K` from the right-regular
representation to the left-regular representation `leftRegularMatrix G`. -/
theorem isGIsometric_quantumDoubleKLeftRegularSiteTensor :
    IsGIsometric (torusLegRep (leftRegularMatrix G))
      (siteMap (quantumDoubleKLeftRegularSiteTensor G)) := by
  let inv4 : (G × G × G × G) ≃ (G × G × G × G) :=
    (Equiv.inv G).prodCongr ((Equiv.inv G).prodCongr ((Equiv.inv G).prodCongr (Equiv.inv G)))
  have hinv4 (c : G × G × G × G) : inv4 c = (c.1⁻¹, c.2.1⁻¹, c.2.2.1⁻¹, c.2.2.2⁻¹) := rfl
  have hsite (x : (G × G × G × G) → ℂ) :
      siteMap (quantumDoubleKLeftRegularSiteTensor G) x =
        siteMap (quantumDoubleKSiteTensor G) (x ∘ inv4) := by
    funext s
    rw [siteMap_apply, siteMap_apply, ← inv4.sum_comp]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [quantumDoubleKLeftRegularSiteTensor, hinv4]
  have hrep (g : G) (x : (G × G × G × G) → ℂ) :
      (torusLegRep (leftRegularMatrix G) g x) ∘ inv4 =
        torusLegRep (rightRegularMatrix G) g (x ∘ inv4) := by
    funext c
    simp only [Function.comp_apply, torusLegRep_apply, Matrix.mulVec, dotProduct]
    rw [← inv4.sum_comp]
    refine Finset.sum_congr rfl fun c' _ => ?_
    simp only [torusLegMatrix, MonoidHom.coe_mk, OneHom.coe_mk, torusLegKernel_apply,
      hinv4, leftRegularMatrix_inv_eq_rightRegularMatrix]
  have ha := isGIsometric_quantumDoubleKSiteTensor (G := G)
  refine ⟨⟨fun g => ?_, fun x hx hTx => ?_⟩, ?_⟩
  · refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, hsite, hrep]
    exact LinearMap.congr_fun (ha.invariant g) (x ∘ inv4)
  · have hx' : x ∘ inv4 ∈ (torusLegRep (rightRegularMatrix G)).invariants := by
      intro g
      rw [← hrep, hx g]
    have hz := ha.injOn_invariants (x ∘ inv4) hx' (by rwa [← hsite])
    funext c
    simpa [hinv4] using congrFun hz (inv4 c)
  · obtain ⟨c, hc, hinner⟩ := ha.exists_inner_eq
    refine ⟨c, hc, fun x hx y hy => ?_⟩
    have hx' : x ∘ inv4 ∈ (torusLegRep (rightRegularMatrix G)).invariants := fun g => by
      rw [← hrep, hx g]
    have hy' : y ∘ inv4 ∈ (torusLegRep (rightRegularMatrix G)).invariants := fun g => by
      rw [← hrep, hy g]
    rw [hsite, hsite, hinner _ hx' _ hy']
    congr 1
    simp only [dotProduct, Pi.star_apply, Function.comp_apply]
    exact inv4.sum_comp fun θ => star (x θ) * y θ

end RepresentationAndTensor

/-! ### Exact comparison with the generic PEPS parent Hamiltonian on the torus -/

section TorusParentComparison

variable {width height : ℕ} [NeZero width] [NeZero height]
variable [Fact (2 < width)] [Fact (2 < height)]
local notation "TV" => TorusVertex width height
local notation "Γₜ" => torusGraph width height

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

omit [Fact (2 < width)] [Fact (2 < height)] in
/-- Virtual color inversion preserves every torus closure `(g, h)` identically:
the left-regular and right-regular presentations of `K` generate the exact same
torus closure vectors. -/
theorem torusGClosure_quantumDoubleKLeftRegularSiteTensor_eq (g h : G) :
    torusGClosure (width := width) (height := height)
        (leftRegularMatrix G) (quantumDoubleKLeftRegularSiteTensor G) g h =
      torusGClosure (width := width) (height := height)
        (rightRegularMatrix G) (quantumDoubleKSiteTensor G) g h := by
  funext σ
  unfold torusGClosure torusBondNetwork
  let inv4 : (G × G × G × G) ≃ (G × G × G × G) :=
    (Equiv.inv G).prodCongr ((Equiv.inv G).prodCongr ((Equiv.inv G).prodCongr (Equiv.inv G)))
  let eβ : (TV → G × G × G × G) ≃ (TV → G × G × G × G) :=
    Equiv.arrowCongr (Equiv.refl TV) inv4
  rw [← eβ.sum_comp]
  refine Finset.sum_congr rfl fun β _ => ?_
  have hβ (v : TV) : eβ β v = ((β v).1⁻¹, (β v).2.1⁻¹, (β v).2.2.1⁻¹, (β v).2.2.2⁻¹) := rfl
  congr 1
  · refine Finset.prod_congr rfl fun v _ => ?_
    simp only [hβ, torusHorizontalClosure_eq_map_element, torusVerticalClosure_eq_map_element,
      leftRegularMatrix_inv_eq_rightRegularMatrix]
  · refine Finset.prod_congr rfl fun v _ => ?_
    simp [hβ, quantumDoubleKLeftRegularSiteTensor]

/-- Coordinate bijection identifying the four-spin torus configuration space
`(G⁴)^V` with the enumerated physical space `(Fin |G⁴|)^V`. -/
noncomputable def quantumDoubleKConfigEquiv (G : Type*) [Fintype G] (width height : ℕ) :
    QuantumDoubleKLatticeConfig width height G ≃
      (TorusVertex width height → Fin (Fintype.card (G × G × G × G))) :=
  Equiv.arrowCongr (Equiv.refl (TorusVertex width height))
    (Fintype.equivFin (G × G × G × G))

/-- The explicit three-family quantum-double Hamiltonian written in the
enumerated `Fin |G⁴|` physical coordinates of the general PEPS parent Hamiltonian. -/
noncomputable def quantumDoubleKHamiltonianFin (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (width height : ℕ) [NeZero width] [NeZero height] [Fact (2 < width)] [Fact (2 < height)] :
    Matrix (TorusVertex width height → Fin (Fintype.card (G × G × G × G)))
      (TorusVertex width height → Fin (Fintype.card (G × G × G × G))) ℂ :=
  Matrix.reindex (quantumDoubleKConfigEquiv G width height)
    (quantumDoubleKConfigEquiv G width height) (quantumDoubleKHamiltonian G width height)

private theorem mem_ker_quantumDoubleKHamiltonianFin_iff
    (ψ : (TV → Fin (Fintype.card (G × G × G × G))) → ℂ) :
    ψ ∈ (Matrix.mulVecLin (quantumDoubleKHamiltonianFin G width height)).ker ↔
      (ψ ∘ quantumDoubleKConfigEquiv G width height) ∈
        (Matrix.mulVecLin (quantumDoubleKHamiltonian G width height)).ker := by
  let e := quantumDoubleKConfigEquiv G width height
  have hmul : quantumDoubleKHamiltonianFin G width height *ᵥ ψ =
      (quantumDoubleKHamiltonian G width height *ᵥ (ψ ∘ e)) ∘ e.symm := by
    funext σ
    change ((Matrix.reindex e e (quantumDoubleKHamiltonian G width height)) *ᵥ ψ) σ = _
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      Function.comp_apply]
    exact (e.sum_comp fun τ =>
      quantumDoubleKHamiltonian G width height (e.symm σ) (e.symm τ) * ψ τ).symm.trans
      (Finset.sum_congr rfl fun x _ => by simp [e.symm_apply_apply])
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, hmul]
  constructor
  · intro h
    funext x
    simpa [e.symm_apply_apply] using congrFun h (e x)
  · intro h
    funext σ
    exact congrFun h (e.symm σ)

/-- The kernel of the explicit three-family quantum-double Hamiltonian in
enumerated coordinates equals the span of the commuting torus closures of
`quantumDoubleKSiteTensor`. -/
theorem ker_quantumDoubleKHamiltonianFin_eq_span_commutingClosure :
    (Matrix.mulVecLin (quantumDoubleKHamiltonianFin G width height)).ker =
      Submodule.span ℂ (Set.range (fun p : {p : G × G // Commute p.1 p.2} =>
        torusGClosure (width := width) (height := height)
          (rightRegularMatrix G) (quantumDoubleKSiteTensor G) p.val.1 p.val.2)) := by
  let e := quantumDoubleKConfigEquiv G width height
  let E : (QuantumDoubleKLatticeConfig width height G → ℂ) ≃ₗ[ℂ]
      ((TV → Fin (Fintype.card (G × G × G × G))) → ℂ) :=
    LinearEquiv.funCongrLeft ℂ ℂ e.symm
  have hker :
      (Matrix.mulVecLin (quantumDoubleKHamiltonianFin G width height)).ker =
        (Matrix.mulVecLin (quantumDoubleKHamiltonian G width height)).ker.map E.toLinearMap := by
    ext ψ
    rw [Submodule.mem_map]
    constructor
    · intro hψ
      refine ⟨ψ ∘ e, (mem_ker_quantumDoubleKHamiltonianFin_iff ψ).mp hψ, ?_⟩
      funext σ
      exact congrArg ψ (e.apply_symm_apply σ)
    · rintro ⟨φ, hφ, rfl⟩
      rw [mem_ker_quantumDoubleKHamiltonianFin_iff]
      have hcomp : (E φ) ∘ e = φ := funext fun x => congrArg φ (e.symm_apply_apply x)
      change (E φ) ∘ e ∈ _
      rwa [hcomp]
  rw [hker, ker_quantumDoubleKHamiltonian_eq_span_commutingClosure, LinearMap.map_span,
    ← Set.range_comp]
  rfl

/-- **Exact PEPS parent-Hamiltonian equality (right-regular `K`):**
for every positive plaquette parent interaction `P` of the `K`-tensor PEPS on
the `w × h` torus (`3 ≤ w, h`), the common kernel of the explicit three-family
quantum-double Hamiltonian equals the kernel of the generic PEPS parent
Hamiltonian. SCP10, arXiv:1001.3807v3, Eq. 7.10 & Theorem 5.7. -/
theorem ker_quantumDoubleKHamiltonianFin_eq_torusParentKernel
    (P : (v : TV) →
      Matrix (RegionPhysicalConfig (d := Fintype.card (G × G × G × G)) (torusPlaquetteRegion v))
        (RegionPhysicalConfig (d := Fintype.card (G × G × G × G)) (torusPlaquetteRegion v)) ℂ)
    (hP : ∀ v, IsRegionParentInteraction
      (groupBondTensor (torusNativeIncidentSite (quantumDoubleKSiteTensor G)))
      (torusPlaquetteRegion v) (P v)) :
    (Matrix.mulVecLin (quantumDoubleKHamiltonianFin G width height)).ker =
      (Matrix.mulVecLin (ManyBody.Interaction.ofPlace
        (X := fun _ ↦ Fin (Fintype.card (G × G × G × G)))
        torusPlaquetteRegion P).hamiltonian).ker := by
  have ha := isGInjective_quantumDoubleKSiteTensor (G := G)
  rw [ker_quantumDoubleKHamiltonianFin_eq_span_commutingClosure,
    ha.torusParentKernel_eq_commutingClosureSpan_of_isSemiRegular
      isSemiRegular_rightRegularMatrix P hP]

/-- **Exact region-parent ground-space equality:**
the common kernel of the explicit three-family quantum-double Hamiltonian equals
`regionParentGroundSpace` for the `K`-tensor PEPS over all native plaquettes.
SCP10, arXiv:1001.3807v3, Eq. 7.10 & Theorem 5.7. -/
theorem ker_quantumDoubleKHamiltonianFin_eq_regionParentGroundSpace :
    (Matrix.mulVecLin (quantumDoubleKHamiltonianFin G width height)).ker =
      regionParentGroundSpace
        (groupBondTensor (torusNativeIncidentSite (width := width) (height := height)
          (quantumDoubleKSiteTensor G)))
        torusPlaquetteRegion := by
  have ha := isGInjective_quantumDoubleKSiteTensor (G := G)
  rw [ker_quantumDoubleKHamiltonianFin_eq_span_commutingClosure,
    ha.torusParentGroundSpace_eq_commutingClosureSpan_of_isSemiRegular
      isSemiRegular_rightRegularMatrix]

/-- **Exact PEPS parent-Hamiltonian equality (left-regular presentation of `K`):**
the explicit quantum-double common kernel also equals the kernel of every
positive plaquette parent Hamiltonian of the left-regular presentation of `K`. -/
theorem ker_quantumDoubleKHamiltonianFin_eq_leftRegularParentKernel
    (P : (v : TV) →
      Matrix (RegionPhysicalConfig (d := Fintype.card (G × G × G × G)) (torusPlaquetteRegion v))
        (RegionPhysicalConfig (d := Fintype.card (G × G × G × G)) (torusPlaquetteRegion v)) ℂ)
    (hP : ∀ v, IsRegionParentInteraction
      (groupBondTensor (torusIncidentSite (quantumDoubleKLeftRegularSiteTensor G)))
      (torusPlaquetteRegion v) (P v)) :
    (Matrix.mulVecLin (quantumDoubleKHamiltonianFin G width height)).ker =
      (Matrix.mulVecLin (ManyBody.Interaction.ofPlace
        (X := fun _ ↦ Fin (Fintype.card (G × G × G × G)))
        torusPlaquetteRegion P).hamiltonian).ker := by
  have ha := (isGIsometric_quantumDoubleKLeftRegularSiteTensor (G := G)).toIsGInjective
  rw [ker_quantumDoubleKHamiltonianFin_eq_span_commutingClosure,
    ha.torusParentKernel_eq_commutingClosureSpan P hP]
  simp_rw [torusGClosure_quantumDoubleKLeftRegularSiteTensor_eq]

/-- The kernel of the explicit quantum-double Hamiltonian is the ground space of the plaquette
parents of the left-regular presentation of `K` on the torus with labelled bonds. -/
private theorem ker_quantumDoubleKHamiltonianFin_eq_labelledParentKernel :
    (Matrix.mulVecLin (quantumDoubleKHamiltonianFin G width height)).ker =
      (Matrix.mulVecLin (ManyBody.Interaction.ofPlace
        (X := fun _ ↦ Fin (Fintype.card (G × G × G × G))) torusLabelledPlaquetteRegion
        (torusLabelledPlaquetteProjector (width := width) (height := height)
          (quantumDoubleKLeftRegularSiteTensor G))).hamiltonian).ker := by
  have ha := (isGIsometric_quantumDoubleKLeftRegularSiteTensor (G := G)).toIsGInjective
  rw [ker_quantumDoubleKHamiltonianFin_eq_span_commutingClosure,
    ha.torusLabelledPlaquetteParentKernel_eq_commutingClosureSpan _
      fun q => isTorusLabelledPlaquetteParent_projector _ q]
  simp_rw [torusGClosure_quantumDoubleKLeftRegularSiteTensor_eq]

/-- **Topological stripe-unitary equivalence on the explicit quantum-double ground space:**
any two nonzero vectors in the kernel of the explicit three-family quantum-double
Hamiltonian have normalized cuts across the interior rectangle related by a unitary
supported on the two coordinate-zero width-one stripes.
SCP10, arXiv:1001.3807v3, Eq. 7.10 & Theorem 6.7. -/
theorem quantumDoubleKHamiltonianFin_stripe_local_equivalence
    (ψ φ : (TV → Fin (Fintype.card (G × G × G × G))) → ℂ)
    (hψ : ψ ∈ (Matrix.mulVecLin (quantumDoubleKHamiltonianFin G width height)).ker)
    (hφ : φ ∈ (Matrix.mulVecLin (quantumDoubleKHamiltonianFin G width height)).ker)
    (hneψ : ψ ≠ 0) (hneφ : φ ≠ 0) :
    let d := Fintype.card (G × G × G × G)
    let R := torusContiguousRectangle (width := width) (height := height)
      1 1 (width - 1) (height - 1)
    let A : Matrix (RegionPhysicalConfig (d := d) R)
        (RegionPhysicalConfig (d := d) (Finset.univ \ R)) ℂ :=
      fun σ τ => ψ (assembleRegionσ R σ τ)
    let B : Matrix (RegionPhysicalConfig (d := d) R)
        (RegionPhysicalConfig (d := d) (Finset.univ \ R)) ℂ :=
      fun σ τ => φ (assembleRegionσ R σ τ)
    ∃ U : Matrix.unitaryGroup (RegionPhysicalConfig (d := d) (Finset.univ \ R)) ℂ,
      normalizedPureCutMatrix B = normalizedPureCutMatrix A *
        (U : Matrix (RegionPhysicalConfig (d := d) (Finset.univ \ R))
          (RegionPhysicalConfig (d := d) (Finset.univ \ R)) ℂ).transpose := by
  have hw := Fact.out (p := 2 < width)
  have hh := Fact.out (p := 2 < height)
  have heq := ker_quantumDoubleKHamiltonianFin_eq_labelledParentKernel
    (width := width) (height := height) (G := G)
  exact ((isGIsometric_quantumDoubleKLeftRegularSiteTensor
    (G := G)).torusGroundState_local_equivalence _
    (fun q => isTorusLabelledPlaquetteParent_projector _ q) _
    (torusGraph_rectangle_connected 1 1 (width - 1) (height - 1) (by omega) (by omega)
      (by omega) (by omega))
    (isSimplyConnected_torusRegionRealization_rectangle 1 1 (width - 1) (height - 1) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega))
    (heq ▸ hψ) (heq ▸ hφ) hneψ hneφ).2

/-- **Common reduced density and exact area-law Rényi entropy on the explicit
quantum-double ground space:** every nonzero vector in the kernel of the explicit
three-family quantum-double Hamiltonian has the same flat normalized reduced
density on any contiguous simply connected region `R`, with rank `|G|^(b - 1)`
and von Neumann and all Rényi entropies equal to `(b - 1) log |G|`.
SCP10, arXiv:1001.3807v3, Eq. 7.10 & Theorem 6.9. -/
theorem exists_quantumDoubleKHamiltonianFin_common_density_of_isSimplyConnected
    (R : Finset TV) (hR : ((Γₜ).induce (R : Set TV)).Connected)
    (hSC : IsSimplyConnected (torusRegionRealization R)) :
    let d := Fintype.card (G × G × G × G)
    let b := Fintype.card {f : Edge Γₜ // ManyBody.IsRegionBoundaryEdge R f}
    ∃ ρ : Matrix (RegionPhysicalConfig (d := d) R) (RegionPhysicalConfig (d := d) R) ℂ,
      ∀ ψ : (TV → Fin d) → ℂ,
        ψ ∈ (Matrix.mulVecLin (quantumDoubleKHamiltonianFin G width height)).ker →
        ψ ≠ 0 →
        let M : Matrix (RegionPhysicalConfig (d := d) R)
            (RegionPhysicalConfig (d := d) (Finset.univ \ R)) ℂ :=
          fun σ τ => ψ (assembleRegionσ R σ τ)
        0 < (M * M.conjTranspose).trace ∧
          (M * M.conjTranspose).trace⁻¹ • (M * M.conjTranspose) = ρ ∧
          ρ.PosSemidef ∧ ρ.trace = 1 ∧ ρ.rank = Fintype.card G ^ (b - 1) ∧
          ρ * ρ = ((Fintype.card G : ℂ) ^ (b - 1))⁻¹ • ρ ∧
          ∃ hρ : ρ.IsHermitian,
            vonNeumannEntropy ρ hρ = (b - 1 : ℕ) * Real.log (Fintype.card G : ℝ) ∧
              ∀ α : ℝ, 0 ≤ α →
                renyiEntropy ρ hρ α = (b - 1 : ℕ) * Real.log (Fintype.card G : ℝ) := by
  have heq := ker_quantumDoubleKHamiltonianFin_eq_labelledParentKernel
    (width := width) (height := height) (G := G)
  obtain ⟨ρ, hρ⟩ := (isGIsometric_quantumDoubleKLeftRegularSiteTensor
    (G := G)).exists_torusGroundState_common_density _
      (fun q => isTorusLabelledPlaquetteParent_projector _ q) R hR hSC
  rw [← card_torusCrossingBond R]
  exact ⟨ρ, fun ψ hψ hne => hρ ψ (heq ▸ hψ) hne⟩

end TorusParentComparison

end TNLean.PEPS
