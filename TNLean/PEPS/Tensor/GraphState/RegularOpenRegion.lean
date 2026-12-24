/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Combinatorics.FinSumPermutation
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import TNLean.PEPS.Tensor.Region.OpenRegionContraction
public import TNLean.PEPS.Tensor.GraphState.RegularBoundaryState

/-!
# Regular-group boundary symmetry of an actual region contraction

A tensor whose regular-basis coefficients are invariant under simultaneous left
translation of its virtual labels induces an open-region tensor with the same
boundary symmetry. The assertion follows by translating every internal bond label
in the finite contraction. In the dual regular basis the contragredient action has
the same permutation of labels, so incoming and outgoing legs obey this rule.

This is the boundary symmetry step in Schuch, Cirac, and Pérez-García,
arXiv:1001.3807, proof of Theorem 6.9 (local source lines 1935–1980 and 2043–2072).
It does not assert that a region containing loops is isometric on its invariant
boundary space, and does not establish the physical entropy formula.

## References

- [arXiv:1001.3807](https://arxiv.org/abs/1001.3807) -- N. Schuch, J. I. Cirac,
  D. Pérez-García, *PEPS as ground states: degeneracy and topology*

## A physical operation on all boundary columns acts on the actual cut

If a physical matrix acts with the same scalar on every open-region boundary
column, it acts with that scalar on the coefficient matrix of the actual
bipartite contraction. The conclusion follows from the actual factorization
into the open-region matrix and the transpose of its complementary matrix.

Source: SCP10, arXiv:1001.3807, cut contraction in lines 1935–1957 and flux
measurement in Theorem 6.15, lines 2217–2267. No unitary or eigenstate
hypothesis on the global contraction is used.

### References

- [arXiv:1001.3807](https://arxiv.org/abs/1001.3807) -- N. Schuch, J. I. Cirac,
  D. Pérez-García, *PEPS as ground states: degeneracy and topology*
-/

@[expose] public section

section

open ManyBody (Edge)

open scoped BigOperators Matrix
open Module Representation

namespace TNLean.PEPS

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {Γ : SimpleGraph V} [DecidableRel Γ.Adj] {d : ℕ}
variable {G : Type*} [Group G] [Fintype G]

/-- A PEPS with group labels on every virtual bond, expressed in the finite-index
coordinates of `Tensor`. Source: SCP10, regular representation basis in §6. -/
noncomputable abbrev groupBondTensor
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ) : Tensor Γ d where
  bondDim _ := Fintype.card G
  component v η s := a v (fun e => (Fintype.equivFin G).symm (η e)) s

/-- Simultaneous left translation of any finite family of regular-bond labels. -/
noncomputable def regularLabelTranslation {ι : Type*} (g : G) :
    (ι → Fin (Fintype.card G)) ≃ (ι → Fin (Fintype.card G)) :=
  Equiv.piCongrRight fun _ =>
    (Fintype.equivFin G).symm.trans ((Equiv.mulLeft g).trans (Fintype.equivFin G))

@[simp]
theorem regularLabelTranslation_apply {ι : Type*} (g : G)
    (η : ι → Fin (Fintype.card G)) (i : ι) :
    regularLabelTranslation g η i =
      Fintype.equivFin G (g * (Fintype.equivFin G).symm (η i)) := rfl

omit [Fintype V] in
/-- Translating incident labels translates their restriction to the crossing bonds. -/
theorem regionIncidentBoundaryLabel_translation
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ) (R : Finset V)
    (g : G) (η : RegionIncidentConfig (groupBondTensor a) R) :
    regionIncidentBoundaryLabel (groupBondTensor a) R (regularLabelTranslation g η) =
      regularLabelTranslation g (regionIncidentBoundaryLabel (groupBondTensor a) R η) := rfl

omit [Fintype V] in
/-- Local regular-basis symmetry is preserved by the product of tensors in a region. -/
theorem regionIncidentWeight_translation
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ)
    (ha : ∀ g v η s, a v (fun e => g * η e) s = a v η s)
    (R : Finset V) (g : G) (η : RegionIncidentConfig (groupBondTensor a) R)
    (σ : RegionPhysicalConfig (d := d) R) :
    regionIncidentWeight (groupBondTensor a) R (regularLabelTranslation g η) σ =
      regionIncidentWeight (groupBondTensor a) R η σ := by
  unfold regionIncidentWeight
  apply Finset.prod_congr rfl
  intro w _
  simp only [regularLabelTranslation_apply, Equiv.symm_apply_apply]
  exact ha g w.val _ (σ w)

/-- Source: SCP10, region contraction in the proof of Theorem 6.9, lines 1935–1980.
The genuine open-region tensor is invariant under simultaneous left translation of
its crossing labels; all internal labels are translated in the summation. -/
theorem openRegionWeight_translation
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ)
    (ha : ∀ g v η s, a v (fun e => g * η e) s = a v η s)
    (R : Finset V) (g : G) (μ : RegionBoundaryConfig (groupBondTensor a) R)
    (σ : RegionPhysicalConfig (d := d) R) :
    openRegionWeight (groupBondTensor a) R (regularLabelTranslation g μ) σ =
      openRegionWeight (groupBondTensor a) R μ σ := by
  classical
  unfold openRegionWeight
  rw [← Equiv.sum_comp (regularLabelTranslation g)]
  apply Finset.sum_congr rfl
  intro η _
  simp only [regionIncidentBoundaryLabel_translation,
    (regularLabelTranslation g).injective.eq_iff,
    regionIncidentWeight_translation a ha]

/-- An enumeration of the crossing bonds identifies their regular labels with
ordered group configurations. -/
noncomputable def regularRegionBoundaryConfigEquiv
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ) (R : Finset V)
    {b : ℕ} (e : {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} ≃ Fin b) :
    (Fin b → G) ≃ RegionBoundaryConfig (groupBondTensor a) R :=
  e.symm.arrowCongr (Fintype.equivFin G)

/-- The actual open-region matrix in ordered regular group coordinates. -/
noncomputable def regularOpenRegionMatrix
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ) (R : Finset V)
    {b : ℕ} (e : {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} ≃ Fin b) :
    Matrix (RegionPhysicalConfig (d := d) R) (Fin b → G) ℂ :=
  fun σ x => openRegionWeight (groupBondTensor a) R
    (regularRegionBoundaryConfigEquiv a R e x) σ

/-- Local regular symmetry passes to the columns of the ordered open-region matrix. -/
theorem regularOpenRegionMatrix_translation
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ)
    (ha : ∀ g v η s, a v (fun f => g * η f) s = a v η s)
    (R : Finset V) {b : ℕ} (e : {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} ≃ Fin b)
    (g : G) (σ : RegionPhysicalConfig (d := d) R) (x : Fin b → G) :
    regularOpenRegionMatrix a R e σ (g • x) = regularOpenRegionMatrix a R e σ x := by
  have h : regularRegionBoundaryConfigEquiv a R e (g • x) =
      regularLabelTranslation g (regularRegionBoundaryConfigEquiv a R e x) := by
    funext f
    simp [regularRegionBoundaryConfigEquiv, Equiv.arrowCongr, Pi.smul_apply,
      regularLabelTranslation_apply]
  unfold regularOpenRegionMatrix
  rw [h, openRegionWeight_translation a ha]

variable [DecidableEq G]

/-- A matrix invariant under simultaneous regular translation is unchanged by
inserting the invariant-boundary projector on its virtual side. -/
theorem matrix_mul_regularBoundaryProjector_of_translation
    {α : Type*} (n : ℕ) (M : Matrix α (Fin (n + 1) → G) ℂ)
    (hM : ∀ (g : G) σ x, M σ (g • x) = M σ x) :
    M * regularBoundaryProjector (n + 1) = M := by
  ext σ x
  have hi : (fun y => M σ y) ∈
      (regularBoundaryRepresentation (G := G) (n + 1)).invariants := by
    intro g
    funext y
    simpa only [regularBoundaryRepresentation_apply] using hM g⁻¹ σ y
  have hid := (regularBoundaryRepresentation (G := G) (n + 1)).averageMap_id _ hi
  have hvec : regularBoundaryProjector (n + 1) *ᵥ (fun y => M σ y) = fun y => M σ y := by
    simpa only [regularBoundaryProjector, ← Matrix.mulVecLin_apply,
      LinearMap.mulVecLin_toMatrix'] using hid
  rw [Matrix.mul_apply]
  calc
    _ = ∑ y, regularBoundaryProjector (n + 1) x y * M σ y := by
      apply Finset.sum_congr rfl
      intro y _
      have hsym : regularBoundaryProjector (G := G) (n + 1) y x =
          regularBoundaryProjector (n + 1) x y :=
        congrArg (fun Q : Matrix (Fin (n + 1) → G) (Fin (n + 1) → G) ℂ => Q x y)
          (regularBoundaryProjector_transpose n)
      rw [hsym, mul_comm]
    _ = M σ x := congrFun hvec x

/-- Source: SCP10, proof of Theorem 6.9, lines 2043–2072. The actual region
contraction factors through the invariant regular-boundary projector. -/
theorem regularOpenRegionMatrix_mul_projector
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ)
    (ha : ∀ g v η s, a v (fun f => g * η f) s = a v η s)
    (R : Finset V) (n : ℕ)
    (e : {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} ≃ Fin (n + 1)) :
    regularOpenRegionMatrix a R e * regularBoundaryProjector (n + 1) =
      regularOpenRegionMatrix a R e := by
  apply matrix_mul_regularBoundaryProjector_of_translation
  exact regularOpenRegionMatrix_translation a ha R e

/-- The complementary open-region matrix, with crossing bonds ordered by the
same enumeration as the first region. -/
noncomputable def regularOpenComplementMatrix
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ) (R : Finset V)
    {b : ℕ} (e : {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} ≃ Fin b) :
    Matrix (RegionPhysicalConfig (d := d) (Finset.univ \ R)) (Fin b → G) ℂ :=
  fun τ x => openRegionWeight (groupBondTensor a) (Finset.univ \ R)
    (regionComplementBoundaryConfig (groupBondTensor a) R
      (regularRegionBoundaryConfigEquiv a R e x)) τ

/-- The coefficient matrix of the actual physical PEPS across a finite region cut. -/
noncomputable def regularPhysicalCutMatrix
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ) (R : Finset V) :
    Matrix (RegionPhysicalConfig (d := d) R)
      (RegionPhysicalConfig (d := d) (Finset.univ \ R)) ℂ :=
  fun σ τ => stateCoeff (groupBondTensor a) (assembleRegionσ R σ τ)

omit [DecidableEq G] in
/-- The exact physical cut is the contraction of the two actual open-region maps.
This uses unnormalized regular bonds. Source: SCP10, lines 1935–1980. -/
theorem regularPhysicalCutMatrix_eq_mul_transpose
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ) (R : Finset V)
    {b : ℕ} (e : {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} ≃ Fin b) :
    regularPhysicalCutMatrix a R =
      regularOpenRegionMatrix a R e * (regularOpenComplementMatrix a R e).transpose := by
  ext σ τ
  rw [regularPhysicalCutMatrix,
    stateCoeff_eq_openRegionComplement_of_regularBonds (H := G)
      (groupBondTensor a) R (fun _ => rfl)]
  rw [← Equiv.sum_comp (regularRegionBoundaryConfigEquiv a R e)]
  rfl

/-- Source: SCP10, proof of Theorem 6.9, lines 2043–2072. Simultaneous boundary
symmetry inserts the regular averaging projector in the exact physical cut.
No assumption about the isometry of either region map is made. -/
theorem regularPhysicalCutMatrix_eq_mul_projector_mul_transpose
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ)
    (ha : ∀ g v η s, a v (fun f => g * η f) s = a v η s)
    (R : Finset V) (n : ℕ)
    (e : {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} ≃ Fin (n + 1)) :
    regularPhysicalCutMatrix a R = regularOpenRegionMatrix a R e *
      regularBoundaryProjector (n + 1) * (regularOpenComplementMatrix a R e).transpose := by
  rw [regularOpenRegionMatrix_mul_projector a ha R n e]
  exact regularPhysicalCutMatrix_eq_mul_transpose a R e

/-- Source: SCP10, virtual boundary-state transport in the proof of Theorem 6.9,
lines 2043–2072. Applying the actual open-region maps to the normalized virtual
matrix `C = P / sqrt(|G|^n)` gives the exact physical cut multiplied by that
reciprocal square root. The resulting physical vector need not be normalized
until the Gram operators of the region maps have been computed. -/
theorem regularOpenRegionMatrix_mul_schmidtMatrix_mul_transpose
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ)
    (ha : ∀ g v η s, a v (fun f => g * η f) s = a v η s)
    (R : Finset V) (n : ℕ)
    (e : {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} ≃ Fin (n + 1)) :
    regularOpenRegionMatrix a R e * regularBoundarySchmidtMatrix n *
        (regularOpenComplementMatrix a R e).transpose =
      (Real.sqrt (Fintype.card G ^ n : ℝ) : ℂ)⁻¹ • regularPhysicalCutMatrix a R := by
  rw [regularBoundarySchmidtMatrix, Matrix.mul_smul, Matrix.smul_mul,
    ← regularPhysicalCutMatrix_eq_mul_projector_mul_transpose a ha R n e]

end TNLean.PEPS

end

section

open ManyBody (Edge)

open scoped Matrix
namespace TNLean.PEPS
variable {V : Type*} [Fintype V] [LinearOrder V]
variable {Γ : SimpleGraph V} [DecidableRel Γ.Adj] {d : ℕ}
variable {G : Type*} [Group G] [Fintype G]

/-- A uniform eigenidentity on actual open columns passes to the actual physical
cut matrix. Source: SCP10, lines 1935–1957 and Theorem 6.15, lines 2217–2267. -/
theorem mul_regularPhysicalCutMatrix_eq_smul_of_openRegion_eigen
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ) (R : Finset V)
    (Q : Matrix (RegionPhysicalConfig (d := d) R) (RegionPhysicalConfig (d := d) R) ℂ)
    (z : ℂ) (hQ : ∀ μ : RegionBoundaryConfig (groupBondTensor a) R,
      Q *ᵥ openRegionWeight (groupBondTensor a) R μ =
        z • openRegionWeight (groupBondTensor a) R μ) :
    Q * regularPhysicalCutMatrix a R = z • regularPhysicalCutMatrix a R := by
  classical
  let E := Fintype.equivFin {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f}
  have hQB : Q * regularOpenRegionMatrix a R E = z • regularOpenRegionMatrix a R E := by
    ext σ x
    exact congrFun (hQ (regularRegionBoundaryConfigEquiv a R E x)) σ
  rw [regularPhysicalCutMatrix_eq_mul_transpose a R E, ← Matrix.mul_assoc, hQB,
    Matrix.smul_mul]

/-- A conditional identity on every actual group-valued boundary column gives
that conditional identity on the actual physical cut. The numbering of boundary
labels and the indicator scalar are derived internally. Source: SCP10,
Theorem 6.15, lines 2217–2267, and joint measurement, lines 2380–2415. -/
theorem mul_regularPhysicalCutMatrix_eq_ite_of_openRegion_eigen
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ) (R : Finset V)
    (Q : Matrix (RegionPhysicalConfig (d := d) R) (RegionPhysicalConfig (d := d) R) ℂ)
    (P : Prop) [Decidable P]
    (hQ : ∀ θ : {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} → G,
      Q *ᵥ openRegionWeight (groupBondTensor a) R
          (fun f => Fintype.equivFin G (θ f)) =
        if P then openRegionWeight (groupBondTensor a) R
          (fun f => Fintype.equivFin G (θ f)) else 0) :
    Q * regularPhysicalCutMatrix a R = if P then regularPhysicalCutMatrix a R else 0 := by
  classical
  let z : ℂ := if P then 1 else 0
  have haction : Q * regularPhysicalCutMatrix a R = z • regularPhysicalCutMatrix a R := by
    apply mul_regularPhysicalCutMatrix_eq_smul_of_openRegion_eigen
    intro μ
    let θ := fun f => (Fintype.equivFin G).symm (μ f)
    simpa only [θ, Equiv.apply_symm_apply, z, ite_smul, one_smul, zero_smul] using hQ θ
  simpa only [z, ite_smul, one_smul, zero_smul] using haction

end TNLean.PEPS

end

section LocalGramExpansion

open ManyBody (Edge)

open scoped BigOperators Matrix

namespace TNLean.PEPS

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {Γ : SimpleGraph V} [DecidableRel Γ.Adj] {d : ℕ}

/-- The local physical pairing of two virtual configurations at one vertex.
Source: SCP10, local isometric contraction in the proof of Theorem 6.9,
lines 2062–2072. -/
noncomputable def tensorSiteGram (A : Tensor Γ d) (v : V)
    (η θ : (e : IncidentEdge Γ v) → Fin (A.bondDim e.val)) : ℂ :=
  ∑ s : Fin d, star (A.component v η s) * A.component v θ s

omit [Fintype V] in
/-- Summing the physical configurations factors the pairing of the region vertex
products into their individual site Gram kernels. -/
theorem sum_star_regionIncidentWeight_mul
    (A : Tensor Γ d) (R : Finset V) (η θ : RegionIncidentConfig A R) :
    (∑ σ : RegionPhysicalConfig (d := d) R,
      star (regionIncidentWeight A R η σ) * regionIncidentWeight A R θ σ) =
      ∏ w : {w : V // w ∈ R}, tensorSiteGram A w.val
        (fun e => η ⟨e.val, isRegionIncidentEdge_of_regionVertex R w e⟩)
        (fun e => θ ⟨e.val, isRegionIncidentEdge_of_regionVertex R w e⟩) := by
  classical
  simp only [regionIncidentWeight, star_prod, ← Finset.prod_mul_distrib, tensorSiteGram]
  exact (Fintype.prod_sum (fun (w : {w : V // w ∈ R}) (s : Fin d) =>
    star (A.component w.val
      (fun e => η ⟨e.val, isRegionIncidentEdge_of_regionVertex R w e⟩) s) *
    A.component w.val (fun e => θ ⟨e.val, isRegionIncidentEdge_of_regionVertex R w e⟩) s)).symm

/-- Source: SCP10, proof of Theorem 6.9, lines 1935–1957 and 2062–2072.
The Gram matrix of the actual open-region map is the double contraction of its
incident bond labels, with each physical sum replaced by a site Gram kernel. -/
theorem openRegionCoefficientMatrix_gram_apply
    (A : Tensor Γ d) (R : Finset V) (μ ν : RegionBoundaryConfig A R) :
    ((openRegionCoefficientMatrix A R).conjTranspose *
        openRegionCoefficientMatrix A R) μ ν =
      ∑ η : RegionIncidentConfig A R, ∑ θ : RegionIncidentConfig A R,
        if regionIncidentBoundaryLabel A R η = μ ∧
            regionIncidentBoundaryLabel A R θ = ν then
          ∏ w : {w : V // w ∈ R}, tensorSiteGram A w.val
            (fun e => η ⟨e.val, isRegionIncidentEdge_of_regionVertex R w e⟩)
            (fun e => θ ⟨e.val, isRegionIncidentEdge_of_regionVertex R w e⟩)
        else 0 := by
  classical
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
    openRegionCoefficientMatrix, openRegionWeight, star_sum,
    Finset.sum_mul, Finset.mul_sum]
  rw [Fintype.sum_reverse_three]
  apply Finset.sum_congr₂
  intro η _ θ _
  by_cases hη : regionIncidentBoundaryLabel A R η = μ <;>
    by_cases hθ : regionIncidentBoundaryLabel A R θ = ν <;>
    simp only [hη, hθ, true_and, false_and, and_false, ite_true, ite_false,
      star_zero, mul_zero, zero_mul, Finset.sum_const_zero]
  exact sum_star_regionIncidentWeight_mul A R η θ

/-- Group coordinates for the configurations of the edges touching a region. -/
noncomputable def regularRegionIncidentConfigEquiv
    {G : Type*} [Group G] [Fintype G]
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ) (R : Finset V) :
    ({f : Edge Γ // ManyBody.IsRegionIncidentEdge R f} → G) ≃
      RegionIncidentConfig (groupBondTensor a) R :=
  Equiv.piCongrRight fun _ => Fintype.equivFin G

omit [Fintype V] in
/-- Decoding the fixed boundary in an incident configuration gives its group restriction. -/
theorem regionIncidentBoundaryLabel_regular_iff
    {G : Type*} [Group G] [Fintype G]
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ) (R : Finset V)
    {b : ℕ} (e : {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} ≃ Fin b)
    (η : {f : Edge Γ // ManyBody.IsRegionIncidentEdge R f} → G) (x : Fin b → G) :
    regionIncidentBoundaryLabel (groupBondTensor a) R
        (regularRegionIncidentConfigEquiv a R η) = regularRegionBoundaryConfigEquiv a R e x ↔
      (fun f : {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} =>
        η ⟨f.val, ManyBody.isRegionBoundaryEdge_touches R f.property⟩) = fun f => x (e f) := by
  constructor
  · intro h
    funext f
    exact (Fintype.equivFin G).injective (congrFun h f)
  · intro h
    funext f
    exact congrArg (Fintype.equivFin G) (congrFun h f)

end TNLean.PEPS

end LocalGramExpansion
