/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Tensor.GraphState.RegularOpenRegion
public import TNLean.PEPS.Graph.Holonomy.RegularRegionConnectivity
public import TNLean.PEPS.Graph.Holonomy.RegularWalkHolonomy
public import QICLean.Algebra.Combinatorics.FinSumPermutation
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-!
# Regular-bond operators in an actual open-region contraction

An edge is oriented from its smaller endpoint to its larger endpoint. Inserting
left multiplication by a group element on that bond changes the label at the
larger endpoint and leaves the label at the smaller endpoint unchanged. Applying
this change to the site coefficients gives an ordinary `groupBondTensor`; its
open-region map is the existing contraction over internal bonds.

The cross-Gram expansion below uses the original local Gram kernels, evaluated
on these changed labels. It is an auxiliary calculation for the twisted-region
argument of Schuch, Cirac, and Pérez-García, arXiv:1001.3807,
`eq:2d:peps-with-ug-uh` and proof of Theorem 6.9, lines 1935–1990 and 2062–2072.
No entropy or parent-Hamiltonian assertion is made here.

## References

- [arXiv:1001.3807](https://arxiv.org/abs/1001.3807) -- N. Schuch, J. I. Cirac,
  D. Pérez-García, *PEPS as ground states: degeneracy and topology*
-/

@[expose] public section

open ManyBody (Edge)

open scoped BigOperators Matrix

namespace TNLean.PEPS

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {Γ : SimpleGraph V} [DecidableRel Γ.Adj] {d : ℕ}
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- The original site coefficient with regular-bond operators inserted at the
larger endpoints. Source: SCP10, `eq:2d:peps-with-ug-uh`. -/
def regularTwistedSite
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ) (u : Edge Γ → G)
    (v : V) (η : IncidentEdge Γ v → G) (s : Fin d) : ℂ :=
  a v (regularTwistedLabels u v η) s

omit [Fintype V] [DecidableRel Γ.Adj] [Fintype G] [DecidableEq G] in
/-- Inserting the identity on every regular bond leaves the site coefficient unchanged.
Source: SCP10, `eq:2d:peps-with-ug-uh`. -/
theorem regularTwistedSite_one (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ) :
    regularTwistedSite a (fun _ => 1) = a := by
  funext v η s
  exact congrArg (a v · s) (funext fun f => by simp only [regularTwistedLabels, one_mul, ite_self])

/-- The actual open-region contraction with inserted regular-bond operators.
It is the existing region matrix of the transformed `groupBondTensor`.
Source: SCP10, twisted-region contraction, lines 1935–1990. -/
noncomputable abbrev regularTwistedOpenRegionMatrix
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ) (u : Edge Γ → G)
    (R : Finset V) {b : ℕ}
    (e : {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} ≃ Fin b) :=
  regularOpenRegionMatrix (regularTwistedSite a u) R e

open scoped Classical in
/-- The actual regular-region coefficient, with only incident group labels summed.
Source: SCP10, region contraction in the proof of Theorem 6.9, lines 1935–1957. -/
theorem regularOpenRegionMatrix_apply_group
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ)
    (R : Finset V) {b : ℕ}
    (e : {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} ≃ Fin b)
    (σ : RegionPhysicalConfig (d := d) R) (x : Fin b → G) :
    regularOpenRegionMatrix a R e σ x =
      ∑ η : {f : Edge Γ // ManyBody.IsRegionIncidentEdge R f} → G,
        if (fun f : {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} =>
            η ⟨f.val, ManyBody.isRegionBoundaryEdge_touches R f.property⟩) = (fun f => x (e f)) then
          ∏ v : {v : V // v ∈ R},
            a v.val (fun f => η ⟨f.val, isRegionIncidentEdge_of_regionVertex R v f⟩) (σ v)
        else 0 := by
  classical
  unfold regularOpenRegionMatrix openRegionWeight
  rw [← Equiv.sum_comp (regularRegionIncidentConfigEquiv a R)]
  apply Finset.sum_congr rfl
  intro η _
  simp only [regionIncidentBoundaryLabel_regular_iff]
  simp only [regionIncidentWeight, groupBondTensor, regularRegionIncidentConfigEquiv,
    Equiv.piCongrRight_apply, Pi.map_apply, Equiv.symm_apply_apply]

open scoped Classical in
/-- Cross pairing of two actual regular-region maps, factored into the original
site pairings. Source: SCP10, proof of Theorem 6.9, lines 1935–1990 and 2062–2072. -/
theorem regularOpenRegionMatrix_crossGram_apply_group
    (a a' : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ)
    (R : Finset V) {b : ℕ}
    (e : {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} ≃ Fin b) (x y : Fin b → G) :
    ((regularOpenRegionMatrix a R e).conjTranspose * regularOpenRegionMatrix a' R e) x y =
      ∑ η : {f : Edge Γ // ManyBody.IsRegionIncidentEdge R f} → G,
        ∑ θ : {f : Edge Γ // ManyBody.IsRegionIncidentEdge R f} → G,
          if (fun f : {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} =>
                η ⟨f.val, ManyBody.isRegionBoundaryEdge_touches R f.property⟩) =
                (fun f => x (e f)) ∧
              (fun f : {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} =>
                θ ⟨f.val, ManyBody.isRegionBoundaryEdge_touches R f.property⟩) =
                (fun f => y (e f)) then
            ∏ v : {v : V // v ∈ R}, ∑ s : Fin d,
              star (a v.val
                (fun f => η ⟨f.val, isRegionIncidentEdge_of_regionVertex R v f⟩) s) *
              a' v.val (fun f => θ ⟨f.val, isRegionIncidentEdge_of_regionVertex R v f⟩) s
          else 0 := by
  classical
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
    regularOpenRegionMatrix_apply_group, star_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Fintype.sum_reverse_three]
  apply Finset.sum_congr₂
  intro η _ θ _
  by_cases hη : (fun f : {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} =>
    η ⟨f.val, ManyBody.isRegionBoundaryEdge_touches R f.property⟩) = (fun f => x (e f)) <;>
    by_cases hθ : (fun f : {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} =>
      θ ⟨f.val, ManyBody.isRegionBoundaryEdge_touches R f.property⟩) = (fun f => y (e f)) <;>
    simp only [hη, hθ, true_and, false_and, and_false, ite_true, ite_false,
      star_zero, mul_zero, zero_mul, Finset.sum_const_zero]
  simp only [star_prod, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (v : {v : V // v ∈ R}) (s : Fin d) =>
    star (a v.val (fun f => η ⟨f.val, isRegionIncidentEdge_of_regionVertex R v f⟩) s) *
      a' v.val (fun f => θ ⟨f.val, isRegionIncidentEdge_of_regionVertex R v f⟩) s)).symm

open scoped Classical in
/-- Expanding the original local group-average kernels after bond insertion
retains their exact normalization. Source: SCP10, lines 1935–1990 and 2062–2072. -/
theorem prod_twistedSiteGram_eq_sum_compatible
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ) (c : V → ℂ)
    (R : Finset V) (u w : Edge Γ → G)
    (hlocal : ∀ (v : {v : V // v ∈ R}) (η θ : IncidentEdge Γ v.val → G),
      (∑ s : Fin d, star (a v.val η s) * a v.val θ s) =
        (c v.val / (Fintype.card G : ℂ)) *
          ∑ g : G, if η = (fun f => g * θ f) then (1 : ℂ) else 0)
    (η θ : {f : Edge Γ // ManyBody.IsRegionIncidentEdge R f} → G) :
    (∏ v : {v : V // v ∈ R}, ∑ s : Fin d,
      star (regularTwistedSite a u v.val
        (fun f => η ⟨f.val, isRegionIncidentEdge_of_regionVertex R v f⟩) s) *
      regularTwistedSite a w v.val
        (fun f => θ ⟨f.val, isRegionIncidentEdge_of_regionVertex R v f⟩) s) =
      ((∏ v : {v : V // v ∈ R}, c v.val) / (Fintype.card G : ℂ) ^ R.card) *
        ∑ q : {v : V // v ∈ R} → G,
          if IsTwistedRegionLabelCompatible R u w q η θ then (1 : ℂ) else 0 := by
  classical
  simp only [regularTwistedSite, hlocal, Finset.prod_mul_distrib,
    Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  congr 1
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro q _
  simp only [Fintype.prod_boole, IsTwistedRegionLabelCompatible]
  rfl

open scoped Classical in
/-- The actual twisted-region cross-Gram matrix is a sum over compatible local
translations, with the two boundary configurations fixed. This derives the
matrix from the original site kernels; it assumes no region Gram identity.
Source: SCP10, proof of Theorem 6.9, lines 1935–1990 and 2062–2072. -/
theorem regularTwistedOpenRegionMatrix_crossGram_eq_sum_compatible
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ) (c : V → ℂ)
    (R : Finset V) (u w : Edge Γ → G) {b : ℕ}
    (e : {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} ≃ Fin b)
    (hlocal : ∀ (v : {v : V // v ∈ R}) (η θ : IncidentEdge Γ v.val → G),
      (∑ s : Fin d, star (a v.val η s) * a v.val θ s) =
        (c v.val / (Fintype.card G : ℂ)) *
          ∑ g : G, if η = (fun f => g * θ f) then (1 : ℂ) else 0)
    (x y : Fin b → G) :
    ((regularTwistedOpenRegionMatrix a u R e).conjTranspose *
        regularTwistedOpenRegionMatrix a w R e) x y =
      ∑ η : {f : Edge Γ // ManyBody.IsRegionIncidentEdge R f} → G,
        ∑ θ : {f : Edge Γ // ManyBody.IsRegionIncidentEdge R f} → G,
          if (fun f : {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} =>
                η ⟨f.val, ManyBody.isRegionBoundaryEdge_touches R f.property⟩) =
                (fun f => x (e f)) ∧
              (fun f : {f : Edge Γ // ManyBody.IsRegionBoundaryEdge R f} =>
                θ ⟨f.val, ManyBody.isRegionBoundaryEdge_touches R f.property⟩) =
                (fun f => y (e f)) then
            ((∏ v : {v : V // v ∈ R}, c v.val) / (Fintype.card G : ℂ) ^ R.card) *
              ∑ q : {v : V // v ∈ R} → G,
                if IsTwistedRegionLabelCompatible R u w q η θ then (1 : ℂ) else 0
          else 0 := by
  classical
  rw [regularOpenRegionMatrix_crossGram_apply_group]
  simp only [prod_twistedSiteGram_eq_sum_compatible a c R u w hlocal]

omit [DecidableEq G] in
/-- Local regular invariance on a vertex subset `S` makes vertex gauges supported
in `S` preserve the closed graph-PEPS physical vector, leaving site tensors
outside `S` completely arbitrary. Source: SCP10, Lemma 6.14. -/
theorem sameState_regularVertexGauge_of_invariant_on
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ)
    (S : Set V) (k : V → G) (hk : ∀ v, v ∉ S → k v = 1)
    (ha : ∀ v ∈ S, ∀ g η s, a v (fun e => g * η e) s = a v η s)
    (u : Edge Γ → G) :
    SameState (groupBondTensor (regularTwistedSite a u))
      (groupBondTensor (regularTwistedSite a (regularVertexGaugeOperators k u))) := by
  classical
  intro σ
  let E : (Edge Γ → G) ≃ VirtualConfig (groupBondTensor a) :=
    Equiv.piCongrRight fun _ => Fintype.equivFin G
  let F : (Edge Γ → G) ≃ (Edge Γ → G) :=
    Equiv.piCongrRight fun e => Equiv.mulLeft (k e.val.1)⁻¹
  unfold stateCoeff
  rw [← Equiv.sum_comp E, ← Equiv.sum_comp E]
  simp only [groupBondTensor, E, Equiv.piCongrRight_apply, Pi.map_apply,
    Equiv.symm_apply_apply]
  conv_rhs => rw [← Equiv.sum_comp F]
  apply Finset.sum_congr rfl
  intro η _
  apply Finset.prod_congr rfl
  intro v _
  have hlabels : regularTwistedLabels (regularVertexGaugeOperators k u) v
      (fun e => F η e.val) = fun e => (k v)⁻¹ * regularTwistedLabels u v
        (fun e => η e.val) e := by
    funext e
    simp only [regularTwistedLabels, F, Equiv.piCongrRight_apply, Pi.map_apply,
      regularVertexGaugeOperators]
    by_cases hh : v = e.val.val.2
    · simp [hh, mul_assoc]
    · have ht : e.val.val.1 = v := e.property.resolve_right (Ne.symm hh)
      simp [hh, ht]
  simp only [regularTwistedSite, hlabels]
  by_cases hv : v ∈ S
  · exact (ha v hv (k v)⁻¹ _ _).symm
  · simp [hk v hv]

omit [DecidableEq G] in
/-- Local regular invariance makes the original and gauged closed contractions
equal as physical PEPS vectors. Source: SCP10, `eq:2d:move-strings`,
lines 1622–1647. -/
theorem sameState_regularVertexGauge
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ)
    (ha : ∀ g v η s, a v (fun e => g * η e) s = a v η s)
    (k : V → G) (u : Edge Γ → G) :
    SameState (groupBondTensor (regularTwistedSite a u))
      (groupBondTensor (regularTwistedSite a (regularVertexGaugeOperators k u))) := by
  exact sameState_regularVertexGauge_of_invariant_on a Set.univ k
    (fun v hv => (hv (Set.mem_univ v)).elim) (fun v _ g η s => ha g v η s) u

end TNLean.PEPS
