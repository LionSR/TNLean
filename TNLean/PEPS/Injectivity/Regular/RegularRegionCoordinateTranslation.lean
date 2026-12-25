/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Injectivity.Regular.RegularProjectorTwistedRegion
public import TNLean.PEPS.Graph.Holonomy.RegularRegionTreeWalk
import TNLean.PEPS.Injectivity.Closure.RegularTorusGramExpansion
import TNLean.PEPS.Injectivity.Regular.RegularPhysicalUnitaryTransport
import QICLean.Algebra.Combinatorics.DependentProducts

/-!
# Vertex translations in spanning-tree coordinates

Independent left translations of the physical half-edge labels at the vertices of a region have
an explicit action on its spanning-tree coordinates. The product of the local regular projectors
is the average of these translations. A permutation of the coordinates that commutes with all of
them therefore commutes with the projector and preserves the locally invariant physical support.

Source: Schuch, Cirac, and Pérez-García, arXiv:1001.3807, accessible virtual
coordinates and complementary disentangling, lines 1765–1920 and 1935–1990.

## References

- [arXiv:1001.3807](https://arxiv.org/abs/1001.3807) -- N. Schuch, J. I. Cirac,
  D. Pérez-García, *PEPS as ground states: degeneracy and topology*
-/

@[expose] public section

open ManyBody (Edge)

open scoped BigOperators Matrix

namespace TNLean.PEPS

variable {V : Type*} [LinearOrder V] {Γ : SimpleGraph V}
variable {G : Type*} [Group G] [Fintype G]

/-- Independent vertex translation in actual spanning-tree coordinates.
The reference labels transform by the root translation, and the cycles by
its conjugation. Source: SCP10, accessible coordinates, lines 1765–1920. -/
def regularRegionCoordinateTranslation (R : Finset V)
    (T : SimpleGraph {v : V // v ∈ R}) (o : {v : V // v ∈ R})
    (ℓ : {v : V // v ∈ R} → G)
    (c : RegularRegionCoordinates (Γ := Γ) (G := G) R T o) :
    RegularRegionCoordinates (Γ := Γ) (G := G) R T o :=
  (fun f => ℓ o * c.1 f, fun e => ℓ o * c.2.1 e,
    ⟨fun v => ℓ v * c.2.2.1.val v * (ℓ o)⁻¹, by simp [c.2.2.1.property]⟩,
    fun e => ℓ o * c.2.2.2 e * (ℓ o)⁻¹)

/-- Reconstructing translated coordinates gives the independent left
translations of the original physical half-edge labels. Source: SCP10,
actual regular coordinates, lines 1765–1920. -/
theorem regularRegionCoordinatesEquiv_symm_coordinateTranslation (R : Finset V)
    (T : SimpleGraph {v : V // v ∈ R}) [DecidableRel T.Adj]
    (hT : T ≤ Γ.induce (R : Set V)) (htree : T.IsTree) (o : {v : V // v ∈ R})
    (ℓ : {v : V // v ∈ R} → G)
    (c : RegularRegionCoordinates (Γ := Γ) (G := G) R T o) :
    (regularRegionCoordinatesEquiv R T hT htree o).symm
        (regularRegionCoordinateTranslation R T o ℓ c) =
      regularRegionGaugePhysicalLabels R (fun v => (ℓ v)⁻¹)
        ((regularRegionCoordinatesEquiv R T hT htree o).symm c) := by
  funext v e
  rcases e with ⟨f, hf⟩
  by_cases hi : f.val.1 ∈ R ∧ f.val.2 ∈ R
  · rcases hf with ht | hh
    · have hv : v = ⟨f.val.1, hi.1⟩ := Subtype.ext ht.symm
      subst v
      rw [regularRegionCoordinatesEquiv_symm_internal_tail R T hT htree o _ ⟨f, hi⟩,
        regularRegionGaugePhysicalLabels_apply,
        regularRegionCoordinatesEquiv_symm_internal_tail R T hT htree o _ ⟨f, hi⟩]
      dsimp only [regularRegionCoordinateTranslation]
      group
    · have hv : v = ⟨f.val.2, hi.2⟩ := Subtype.ext hh.symm
      subst v
      rw [regularRegionCoordinatesEquiv_symm_internal_head R T hT htree o _ ⟨f, hi⟩,
        regularRegionGaugePhysicalLabels_apply,
        regularRegionCoordinatesEquiv_symm_internal_head R T hT htree o _ ⟨f, hi⟩]
      dsimp only [regularRegionCoordinateTranslation]
      split_ifs <;> group
  · rcases hf with ht | hh
    · have htail : f.val.1 ∈ R := by simpa only [ht] using v.property
      have hhead : f.val.2 ∉ R := fun h => hi ⟨htail, h⟩
      have hv : v = ⟨f.val.1, htail⟩ := Subtype.ext ht.symm
      subst v
      rw [regularRegionCoordinatesEquiv_symm_boundary_tail R T hT htree o _ f htail hhead,
        regularRegionGaugePhysicalLabels_apply,
        regularRegionCoordinatesEquiv_symm_boundary_tail R T hT htree o _ f htail hhead]
      dsimp only [regularRegionCoordinateTranslation]
      group
    · have hhead : f.val.2 ∈ R := by simpa only [hh] using v.property
      have htail : f.val.1 ∉ R := fun h => hi ⟨h, hhead⟩
      have hv : v = ⟨f.val.2, hhead⟩ := Subtype.ext hh.symm
      subst v
      rw [regularRegionCoordinatesEquiv_symm_boundary_head R T hT htree o _ f htail hhead,
        regularRegionGaugePhysicalLabels_apply,
        regularRegionCoordinatesEquiv_symm_boundary_head R T hT htree o _ f htail hhead]
      dsimp only [regularRegionCoordinateTranslation]
      group

variable [Fintype V] [DecidableRel Γ.Adj] [DecidableEq G]

/-- The native physical permutation matrix of independent vertex left
translations. It acts on the original half-edge labels. -/
noncomputable def regularRegionVertexTranslationMatrix (R : Finset V)
    (ℓ : {v : V // v ∈ R} → G) :
    Matrix (RegionHalfEdgeConfig (Γ := Γ) G R) (RegionHalfEdgeConfig (Γ := Γ) G R) ℂ :=
  Matrix.permMatrixHom (R := ℂ) (regularRegionGaugePhysicalLabels R (fun v => (ℓ v)⁻¹))

/-- Conjugate an accessible-coordinate permutation by the actual coordinate
identification. Source: SCP10, lines 1765–1920. -/
noncomputable def regularRegionCoordinatePhysicalPermutation (R : Finset V)
    (T : SimpleGraph {v : V // v ∈ R}) [DecidableRel T.Adj]
    (hT : T ≤ Γ.induce (R : Set V)) (htree : T.IsTree) (o : {v : V // v ∈ R})
    (C : Equiv.Perm (RegularRegionCoordinates (Γ := Γ) (G := G) R T o)) :
    Equiv.Perm (RegionHalfEdgeConfig (Γ := Γ) G R) :=
  (regularRegionCoordinatesEquiv R T hT htree o).trans
    (C.trans (regularRegionCoordinatesEquiv R T hT htree o).symm)

/-- Translation-equivariant coordinate permutations preserve the genuine local
invariant projector. Source: SCP10, accessible systems, lines 1765–1920. -/
theorem regularRegionCoordinatePhysicalPermutation_commute_vertexTranslation
    (R : Finset V) (T : SimpleGraph {v : V // v ∈ R}) [DecidableRel T.Adj]
    (hT : T ≤ Γ.induce (R : Set V)) (htree : T.IsTree) (o : {v : V // v ∈ R})
    (C : Equiv.Perm (RegularRegionCoordinates (Γ := Γ) (G := G) R T o))
    (hC : ∀ ℓ c, C (regularRegionCoordinateTranslation R T o ℓ c) =
      regularRegionCoordinateTranslation R T o ℓ (C c))
    (ℓ : {v : V // v ∈ R} → G) :
    Commute (Matrix.permMatrixHom (R := ℂ)
      (regularRegionCoordinatePhysicalPermutation R T hT htree o C))
      (regularRegionVertexTranslationMatrix (Γ := Γ) R ℓ) := by
  let E := regularRegionCoordinatesEquiv (G := G) R T hT htree o
  let τ := regularRegionGaugePhysicalLabels (Γ := Γ) R (fun v => (ℓ v)⁻¹)
  have hE (α : RegionHalfEdgeConfig (Γ := Γ) G R) :
      E (τ α) = regularRegionCoordinateTranslation R T o ℓ (E α) := by
    have h := congrArg E
      (regularRegionCoordinatesEquiv_symm_coordinateTranslation R T hT htree o ℓ (E α))
    simpa only [E, Equiv.symm_apply_apply, Equiv.apply_symm_apply] using h.symm
  have hperm : Commute (regularRegionCoordinatePhysicalPermutation R T hT htree o C) τ := by
    apply Equiv.ext
    intro α
    change E.symm (C (E (τ α))) = τ (E.symm (C (E α)))
    rw [hE, hC, regularRegionCoordinatesEquiv_symm_coordinateTranslation]
  exact hperm.map (Matrix.permMatrixHom (R := ℂ))

/-- The native translation matrix has the delta kernel of independent vertex
left translations on the actual half-edge labels. -/
theorem regularRegionVertexTranslationMatrix_apply (R : Finset V)
    (ℓ : {v : V // v ∈ R} → G) (α β : RegionHalfEdgeConfig (Γ := Γ) G R) :
    regularRegionVertexTranslationMatrix R ℓ α β =
      if α = (fun v e => ℓ v * β v e) then 1 else 0 := by
  rw [regularRegionVertexTranslationMatrix, permMatrixHom_apply_eq_ite]
  have h : regularRegionGaugePhysicalLabels R (fun v => (ℓ v)⁻¹) β =
      (fun v e => ℓ v * β v e) := by
    funext v e
    simp only [regularRegionGaugePhysicalLabels_apply, inv_inv]
  rw [h]

/-- Averaging the actual independent vertex translations is precisely the
existing product of the local regular projectors. Source: SCP10,
accessible invariant physical systems, lines 1765–1820. -/
theorem regionPhysicalProductMatrix_regularLegProjector_eq_sum_vertexTranslation
    (R : Finset V) :
    regionPhysicalProductMatrix R (fun v => regularLegProjector (G := G) (IncidentEdge Γ v)) =
      ((Fintype.card G : ℂ)⁻¹ ^ R.card) •
        ∑ ℓ : {v : V // v ∈ R} → G, regularRegionVertexTranslationMatrix (Γ := Γ) R ℓ := by
  classical
  ext α β
  simp only [regionPhysicalProductMatrix, regularLegProjector_apply, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_coe, Matrix.smul_apply, smul_eq_mul]
  rw [Fintype.prod_sum_boole]
  congr 1
  simp only [Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro ℓ _
  rw [regularRegionVertexTranslationMatrix_apply]
  simp only [funext_iff, Pi.smul_apply, smul_eq_mul]

/-- Commutation with every independent vertex translation implies commutation
with the actual product of local regular averaging projectors.
Source: SCP10, accessible invariant physical systems, lines 1765–1820. -/
theorem commute_regionLocalProjector_of_vertexTranslation (R : Finset V)
    (U : Matrix (RegionHalfEdgeConfig (Γ := Γ) G R)
      (RegionHalfEdgeConfig (Γ := Γ) G R) ℂ)
    (hcomm : ∀ ℓ : {v : V // v ∈ R} → G,
      Commute U (regularRegionVertexTranslationMatrix (Γ := Γ) R ℓ)) :
    Commute U (regionPhysicalProductMatrix R
      (fun v => regularLegProjector (G := G) (IncidentEdge Γ v))) := by
  rw [regionPhysicalProductMatrix_regularLegProjector_eq_sum_vertexTranslation]
  apply Commute.smul_right
  exact Commute.sum_right Finset.univ _ _ (fun ℓ _ => hcomm ℓ)

/-- Translation-equivariant coordinate permutations preserve the genuine local
invariant projector. Source: SCP10, accessible systems, lines 1765–1920. -/
theorem regularRegionCoordinatePhysicalPermutation_commute_localProjector
    (R : Finset V) (T : SimpleGraph {v : V // v ∈ R}) [DecidableRel T.Adj]
    (hT : T ≤ Γ.induce (R : Set V)) (htree : T.IsTree) (o : {v : V // v ∈ R})
    (C : Equiv.Perm (RegularRegionCoordinates (Γ := Γ) (G := G) R T o))
    (hC : ∀ ℓ c, C (regularRegionCoordinateTranslation R T o ℓ c) =
      regularRegionCoordinateTranslation R T o ℓ (C c)) :
    Commute (Matrix.permMatrixHom (R := ℂ)
      (regularRegionCoordinatePhysicalPermutation R T hT htree o C))
      (regionPhysicalProductMatrix R
        (fun v => regularLegProjector (G := G) (IncidentEdge Γ v))) := by
  exact commute_regionLocalProjector_of_vertexTranslation R _ (fun ℓ =>
    regularRegionCoordinatePhysicalPermutation_commute_vertexTranslation
      R T hT htree o C hC ℓ)

variable {κ : V → Type*} [∀ v, Fintype (κ v)] [∀ v, DecidableEq (κ v)]

end TNLean.PEPS
