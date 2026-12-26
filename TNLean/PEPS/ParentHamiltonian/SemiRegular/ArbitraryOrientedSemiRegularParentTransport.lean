/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.SemiRegular.OrientedCoordinateParentTransport
public import TNLean.PEPS.Injectivity.Regular.RegularTorusSite
public import TNLean.PEPS.ParentHamiltonian.SemiRegular.OrientedCopyParentTransport
import TNLean.PEPS.ParentHamiltonian.SemiRegular.OrientedCopyWeightPhysicalTransport
import TNLean.PEPS.Injectivity.SemiRegular.SemiRegularMatrixBlocks
import TNLean.PEPS.Injectivity.SemiRegular.SemiRegularRegularComparison

/-!
# Arbitrary unitary semi-regular canonical parent spaces

The representation decomposition is derived from the original matrices.
Its actual positive multiplicities are removed by supported bond maps and
invertible physical copy filters. The same irreducible family, with dimension
multiplicities restored, is identified with the genuine regular representation
by a derived normalized Fourier matrix. Thus this result identifies the whole
canonical parent space for arbitrary semi-regular multiplicities.

A constant incidence count supplies finite numbered physical spaces at all
intermediate stages. The region family must cover each edge internally.
Neither a local-range comparison nor a parent-kernel identity is assumed.

Source: SCP10, arXiv:1001.3807, Definition 4.5, Theorem 5.7, and Section 7.
-/

@[expose] public section

open ManyBody (Edge)

noncomputable section
open scoped Matrix
namespace TNLean.PEPS
variable {V : Type*} [Fintype V] [LinearOrder V]
variable {Γ : SimpleGraph V} [DecidableRel Γ.Adj]

/-- A constant incidence count provides a common physical alphabet for any
finite virtual alphabet. -/
def countedIncidentEnumeration (X : Type*) [Fintype X] (k : ℕ)
    (hk : ∀ v : V, Fintype.card (IncidentEdge Γ v) = k) (v : V) :
    (IncidentEdge Γ v → X) ≃ Fin (Fintype.card X ^ k) :=
  (Fintype.equivFin _).trans (finCongr (by rw [Fintype.card_fun, hk v]))

variable {G X : Type*} [Group G] [Fintype G] [DecidableEq G]
variable [Fintype X] [DecidableEq X]

/-- Every unitary semi-regular canonical tensor has the same full parent space
as the regular canonical tensor, up to a constructed linear equivalence.
The actual multiplicities and all representation coordinates are derived. -/
theorem nonempty_canonicalOrientedSemiRegularParentEquiv
    (U : G →* Matrix X X ℂ) (o : Edge Γ → Bool) (hU : ∀ g, U g ∈ Matrix.unitaryGroup X ℂ)
    (hSemi : Representation.IsSemiRegular (Matrix.toLinAlgEquiv'.toMonoidHom.comp U))
    (k : ℕ) (hk : ∀ v : V, Fintype.card (IncidentEdge Γ v) = k) {p : ℕ}
    (eU : (v : V) → (IncidentEdge Γ v → X) ≃ Fin p)
    {ι : Type*} (R : ι → Finset V)
    (hcover : ∀ f : Edge Γ, ∃ i, f.val.1 ∈ R i ∧ f.val.2 ∈ R i) :
    Nonempty (regionParentGroundSpace (numberedGraphOrientedAveragingTensor U 1 o eU) R ≃ₗ[ℂ]
      regionParentGroundSpace (numberedGraphOrientedAveragingTensor (leftRegularMatrix G) 1 o
        (countedIncidentEnumeration G k hk)) R) := by
  classical
  obtain ⟨K, d, m, D, Q, hd, hm, hD, hirr, hcross, hQ, hQU, _, _, hmin⟩ :=
    exists_minimalSemiRegular_matrix U hU hSemi
  obtain ⟨F, hF, _, hFL⟩ :=
    exists_isometry_multiplicityRestored_leftRegular d D hD hirr hcross hmin
  let eX := countedIncidentEnumeration (Σ i, Fin (d i)) k hk
  let eM := countedIncidentEnumeration (Σ i, Fin (d i) × Fin (m i)) k hk
  let eD := countedIncidentEnumeration (Σ i, Fin (d i) × Fin (d i)) k hk
  let E₁ := canonicalOrientedCoordinateParentEquiv Q hQ
    (blockMultiplicityRepresentation d m D) U hQU o eM eU R
  let E₂ := canonicalOrientedMultiplicityChangeParentEquiv d m d o D hm hd eX eM eD R hcover
  let E₃ := canonicalOrientedCoordinateParentEquiv F hF
    (multiplicityRestoredRepresentation d D) (leftRegularMatrix G) hFL o eD
    (countedIncidentEnumeration G k hk) R
  exact ⟨E₁.symm.trans (E₂.trans E₃)⟩

/-- The full canonical parent-space dimension is independent of the original
unitary semi-regular representation and of all its positive multiplicities. -/
theorem finrank_regionParentGroundSpace_arbitraryOrientedSemiRegular_eq
    (U : G →* Matrix X X ℂ) (o : Edge Γ → Bool) (hU : ∀ g, U g ∈ Matrix.unitaryGroup X ℂ)
    (hSemi : Representation.IsSemiRegular (Matrix.toLinAlgEquiv'.toMonoidHom.comp U))
    (k : ℕ) (hk : ∀ v : V, Fintype.card (IncidentEdge Γ v) = k) {p : ℕ}
    (eU : (v : V) → (IncidentEdge Γ v → X) ≃ Fin p)
    {ι : Type*} (R : ι → Finset V)
    (hcover : ∀ f : Edge Γ, ∃ i, f.val.1 ∈ R i ∧ f.val.2 ∈ R i) :
    Module.finrank ℂ (regionParentGroundSpace
      (numberedGraphOrientedAveragingTensor U 1 o eU) R) =
    Module.finrank ℂ (regionParentGroundSpace (numberedGraphOrientedAveragingTensor
      (leftRegularMatrix G) 1 o (countedIncidentEnumeration G k hk)) R) :=
  (nonempty_canonicalOrientedSemiRegularParentEquiv U o hU hSemi k hk eU R hcover).some.finrank_eq

/-- Positive local interactions with the genuine regional kernels have equivalent
full Hamiltonian kernels for an arbitrary unitary semi-regular representation. -/
theorem nonempty_ker_hamiltonian_ofPlace_arbitraryOrientedSemiRegular_equiv
    (U : G →* Matrix X X ℂ) (o : Edge Γ → Bool) (hU : ∀ g, U g ∈ Matrix.unitaryGroup X ℂ)
    (hSemi : Representation.IsSemiRegular (Matrix.toLinAlgEquiv'.toMonoidHom.comp U))
    (k : ℕ) (hk : ∀ v : V, Fintype.card (IncidentEdge Γ v) = k) {p : ℕ}
    (eU : (v : V) → (IncidentEdge Γ v → X) ≃ Fin p)
    {ι : Type*} [Fintype ι] (R : ι → Finset V)
    (hcover : ∀ f : Edge Γ, ∃ i, f.val.1 ∈ R i ∧ f.val.2 ∈ R i)
    (H : (i : ι) → Matrix (RegionPhysicalConfig (d := p) (R i))
      (RegionPhysicalConfig (d := p) (R i)) ℂ)
    (K : (i : ι) → Matrix (RegionPhysicalConfig (d := Fintype.card G ^ k) (R i))
      (RegionPhysicalConfig (d := Fintype.card G ^ k) (R i)) ℂ)
    (hH : ∀ i, IsRegionParentInteraction
      (numberedGraphOrientedAveragingTensor U 1 o eU) (R i) (H i))
    (hK : ∀ i, IsRegionParentInteraction (numberedGraphOrientedAveragingTensor
      (leftRegularMatrix G) 1 o (countedIncidentEnumeration G k hk)) (R i) (K i)) :
    Nonempty ((Matrix.mulVecLin
        (ManyBody.Interaction.ofPlace (X := fun _ ↦ Fin p) R H).hamiltonian).ker ≃ₗ[ℂ]
      (Matrix.mulVecLin
        (ManyBody.Interaction.ofPlace (X := fun _ ↦ Fin _) R K).hamiltonian).ker) := by
  rw [ker_hamiltonian_ofPlace _ R H hH, ker_hamiltonian_ofPlace _ R K hK]
  exact nonempty_canonicalOrientedSemiRegularParentEquiv U o hU hSemi k hk eU R hcover

section ExplicitFourier

variable {I : Type*} [Fintype I] [DecidableEq I] {p q r : ℕ} {ι : Type*}

/-- The explicit physical operation from weighted single-copy irreducible coordinates
through repeated blocks into the genuine regular group basis, for arbitrary edge orientations. -/
def orientedSemiRegularFourierParentMap
    (d : I → ℕ) (Q : Matrix G (Σ i, Fin (d i) × Fin (d i)) ℂ) (o : Edge Γ → Bool)
    (eX : (v : V) → (IncidentEdge Γ v → Σ i, Fin (d i)) ≃ Fin p)
    (eR : (v : V) → (IncidentEdge Γ v → Σ i, Fin (d i) × Fin (d i)) ≃ Fin q)
    (eG : (v : V) → (IncidentEdge Γ v → G) ≃ Fin r) :
    ((V → Fin p) → ℂ) →ₗ[ℂ] ((V → Fin r) → ℂ) :=
  Matrix.mulVecLin (graphNumberedBondFamilyMatrix eR eG (graphOrientedBondCoordinateMatrix Q o)) ∘ₗ
    Matrix.mulVecLin (graphNumberedBondMatrix eX eR
      (fullMultiplicityBondMap (fun i => Fin (d i)) (fun i => Fin (d i))))

/-- The full canonical parent space is mapped onto the regular parent space for arbitrary
edge orientations whenever every bond lies inside some chosen region. -/
theorem map_regionParentGroundSpace_orientedSemiRegular_fourier_eq
    (d : I → ℕ) (D : ∀ i, G →* Matrix (Fin (d i)) (Fin (d i)) ℂ)
    (hd : ∀ i, 0 < d i) (Q : Matrix G (Σ i, Fin (d i) × Fin (d i)) ℂ)
    (hQ : Q.IsIsometry)
    (hreg : ∀ g, leftRegularMatrix G g =
      Q * multiplicityRestoredRepresentation d D g * Q.conjTranspose)
    (o : Edge Γ → Bool)
    (eX : (v : V) → (IncidentEdge Γ v → Σ i, Fin (d i)) ≃ Fin p)
    (eR : (v : V) → (IncidentEdge Γ v → Σ i, Fin (d i) × Fin (d i)) ≃ Fin q)
    (eG : (v : V) → (IncidentEdge Γ v → G) ≃ Fin r)
    (R : ι → Finset V)
    (hcover : ∀ f : Edge Γ, ∃ i, f.val.1 ∈ R i ∧ f.val.2 ∈ R i) :
    (regionParentGroundSpace (numberedGraphOrientedAveragingTensor
      (blockMatrixRepresentation d D) (blockFourthRootWeight d) o eX) R).map
        (orientedSemiRegularFourierParentMap d Q o eX eR eG) =
      regionParentGroundSpace
        (numberedGraphOrientedAveragingTensor (leftRegularMatrix G) 1 o eG) R := by
  rw [orientedSemiRegularFourierParentMap, Submodule.map_comp,
    show blockFourthRootWeight d = blockMultiplicityRootWeight d d from rfl,
    map_regionParentGroundSpace_oriented_copy_eq o d d D hd eX eR R hcover]
  exact map_regionParentGroundSpace_oriented_coordinates_eq Q hQ
    (multiplicityRestoredRepresentation d D) (leftRegularMatrix G) hreg o eR eG R

/-- The actual weighted canonical parent and the genuine regular canonical parent have
linearly equivalent full ground spaces for arbitrary edge orientations. -/
def canonicalOrientedSemiRegularFourierParentEquiv
    (d : I → ℕ) (D : ∀ i, G →* Matrix (Fin (d i)) (Fin (d i)) ℂ)
    (hd : ∀ i, 0 < d i) (Q : Matrix G (Σ i, Fin (d i) × Fin (d i)) ℂ)
    (hQ : Q.IsIsometry)
    (hreg : ∀ g, leftRegularMatrix G g =
      Q * multiplicityRestoredRepresentation d D g * Q.conjTranspose)
    (o : Edge Γ → Bool)
    (eX : (v : V) → (IncidentEdge Γ v → Σ i, Fin (d i)) ≃ Fin p)
    (eR : (v : V) → (IncidentEdge Γ v → Σ i, Fin (d i) × Fin (d i)) ≃ Fin q)
    (eG : (v : V) → (IncidentEdge Γ v → G) ≃ Fin r)
    (R : ι → Finset V)
    (hcover : ∀ f : Edge Γ, ∃ i, f.val.1 ∈ R i ∧ f.val.2 ∈ R i) :
    regionParentGroundSpace (numberedGraphOrientedAveragingTensor
      (blockMatrixRepresentation d D) (blockFourthRootWeight d) o eX) R ≃ₗ[ℂ]
      regionParentGroundSpace
        (numberedGraphOrientedAveragingTensor (leftRegularMatrix G) 1 o eG) R :=
  (canonicalOrientedCopyParentEquiv o d d D hd eX eR R hcover).trans
    (canonicalOrientedCoordinateParentEquiv Q hQ (multiplicityRestoredRepresentation d D)
      (leftRegularMatrix G) hreg o eR eG R)

/-- The regular basis has the same full canonical ground-space dimension for any orientation. -/
theorem finrank_regionParentGroundSpace_orientedSemiRegular_fourier_eq
    (d : I → ℕ) (D : ∀ i, G →* Matrix (Fin (d i)) (Fin (d i)) ℂ)
    (hd : ∀ i, 0 < d i) (Q : Matrix G (Σ i, Fin (d i) × Fin (d i)) ℂ)
    (hQ : Q.IsIsometry)
    (hreg : ∀ g, leftRegularMatrix G g =
      Q * multiplicityRestoredRepresentation d D g * Q.conjTranspose)
    (o : Edge Γ → Bool)
    (eX : (v : V) → (IncidentEdge Γ v → Σ i, Fin (d i)) ≃ Fin p)
    (eR : (v : V) → (IncidentEdge Γ v → Σ i, Fin (d i) × Fin (d i)) ≃ Fin q)
    (eG : (v : V) → (IncidentEdge Γ v → G) ≃ Fin r)
    (R : ι → Finset V)
    (hcover : ∀ f : Edge Γ, ∃ i, f.val.1 ∈ R i ∧ f.val.2 ∈ R i) :
    Module.finrank ℂ (regionParentGroundSpace
      (numberedGraphOrientedAveragingTensor (leftRegularMatrix G) 1 o eG) R) =
      Module.finrank ℂ (regionParentGroundSpace (numberedGraphOrientedAveragingTensor
        (blockMatrixRepresentation d D) (blockFourthRootWeight d) o eX) R) :=
  (canonicalOrientedSemiRegularFourierParentEquiv
    d D hd Q hQ hreg o eX eR eG R hcover).symm.finrank_eq

/-- The composed physical operation identifies every ground vector in the full kernels of
arbitrary positive canonical parent Hamiltonians for arbitrary edge orientations. -/
theorem map_ker_hamiltonian_ofPlace_orientedSemiRegular_fourier_eq [Fintype ι]
    (d : I → ℕ) (D : ∀ i, G →* Matrix (Fin (d i)) (Fin (d i)) ℂ)
    (hd : ∀ i, 0 < d i) (Q : Matrix G (Σ i, Fin (d i) × Fin (d i)) ℂ)
    (hQ : Q.IsIsometry)
    (hreg : ∀ g, leftRegularMatrix G g =
      Q * multiplicityRestoredRepresentation d D g * Q.conjTranspose)
    (o : Edge Γ → Bool)
    (eX : (v : V) → (IncidentEdge Γ v → Σ i, Fin (d i)) ≃ Fin p)
    (eR : (v : V) → (IncidentEdge Γ v → Σ i, Fin (d i) × Fin (d i)) ≃ Fin q)
    (eG : (v : V) → (IncidentEdge Γ v → G) ≃ Fin r)
    (R : ι → Finset V)
    (hcover : ∀ f : Edge Γ, ∃ i, f.val.1 ∈ R i ∧ f.val.2 ∈ R i)
    (H : (i : ι) → Matrix (RegionPhysicalConfig (d := p) (R i))
      (RegionPhysicalConfig (d := p) (R i)) ℂ)
    (K : (i : ι) → Matrix (RegionPhysicalConfig (d := r) (R i))
      (RegionPhysicalConfig (d := r) (R i)) ℂ)
    (hH : ∀ i, IsRegionParentInteraction (numberedGraphOrientedAveragingTensor
      (blockMatrixRepresentation d D) (blockFourthRootWeight d) o eX) (R i) (H i))
    (hK : ∀ i, IsRegionParentInteraction
      (numberedGraphOrientedAveragingTensor (leftRegularMatrix G) 1 o eG) (R i) (K i)) :
    (Matrix.mulVecLin
        (ManyBody.Interaction.ofPlace (X := fun _ ↦ Fin p) R H).hamiltonian).ker.map
      (orientedSemiRegularFourierParentMap d Q o eX eR eG) =
      (Matrix.mulVecLin
        (ManyBody.Interaction.ofPlace (X := fun _ ↦ Fin r) R K).hamiltonian).ker := by
  rw [ker_hamiltonian_ofPlace _ R H hH, ker_hamiltonian_ofPlace _ R K hK]
  exact map_regionParentGroundSpace_orientedSemiRegular_fourier_eq
    d D hd Q hQ hreg o eX eR eG R hcover

end ExplicitFourier

end TNLean.PEPS
