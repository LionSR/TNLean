/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Tensor.GraphState.RegularTwistedRegion
public import QICLean.ManyBody.Sites.RegionMatrix
public import TNLean.PEPS.Graph.Holonomy.RegularRegionTreeGauge
public import TNLean.PEPS.Injectivity.Regular.RegularSiteGram
import TNLean.PEPS.Graph.Holonomy.RegularTreeGaugeTransport
import TNLean.PEPS.Injectivity.Charge.RegularTwistedStateNonzero
import QICLean.Channel.Schmidt.MaximalOverlap

/-!
# Reduced densities for central and anchored complementary twists

This module gathers the general finite-graph regular-isometry results used to
compare observed regional reduced density matrices with the vacuum:

1. **Central insertions:** central bond labels commute with simultaneous local
   regular translations and therefore preserve every open-region Gram matrix.
   When central insertions vanish on bonds incident to an observation region,
   the unnormalized and normalized reduced matrices equal the vacuum ones
   without connectivity or spanning-tree hypotheses.
2. **Anchored tree gauges:** in a connected region, extending a spanning forest
   of an untwisted subgraph to a spanning tree yields a root-normalized gauge
   that equals the identity on the entire root component of the untwisted
   subgraph while removing all tree-edge twists. On a complement whose boundary
   endpoints lie in one rooted untwisted component, extending by the identity
   on the observed region preserves all incident operators and the closed state.
3. **Noncentral anchored twist density:** combining the anchored complementary
   gauge with the projected mixed Gram calculation shows that noncentral twists
   leaving a connected observed region's incident bonds and one complementary
   boundary component untwisted give nonzero cuts with the vacuum normalized
   reduced density.
4. **Subregion marginals:** the row Gram matrix of an arbitrary physical
   coefficient cut is its regional partial trace, so equality of trace-normalized
   reduced densities and nonvanishing of cuts pass to every subregion.

Source: SCP10, arXiv:1001.3807v3, Definition 6.1, Theorem 6.7, Theorem 6.9, and
Lemma 6.14, local source lines 1692–1700, 1935–1990, and 2199–2214.

**Scope restriction (supplied complementary structure):** Centrality, incident
identity, and the untwisted boundary component are explicit graph hypotheses
here; constructing them from native dual-path geometry on the torus is carried
out separately. See `docs/paper-gaps/scp10_dual_flux_string_deformation.tex`.
-/

@[expose] public section

open ManyBody (Edge IsRegionBoundaryEdge IsRegionIncidentEdge)

noncomputable section
open scoped BigOperators Matrix ComplexOrder
open Matrix

namespace TNLean.PEPS

section CentralTwistDensity

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {Γ : SimpleGraph V} [DecidableRel Γ.Adj] {d : ℕ}
variable {G : Type*} [Group G] [Fintype G]

omit [Fintype V] [DecidableRel Γ.Adj] [Fintype G] in
private theorem twisted_translation_iff
    (u : Edge Γ → G) (hu : ∀ f g, Commute (u f) g) (v : V)
    (η θ : IncidentEdge Γ v → G) (g : G) :
    regularTwistedLabels u v η = g • regularTwistedLabels u v θ ↔ η = g • θ := by
  have hf (f : IncidentEdge Γ v) :
      regularTwistedLabels u v η f = g * regularTwistedLabels u v θ f ↔
        η f = g * θ f := by
    by_cases hv : v = f.val.val.2
    · simp only [regularTwistedLabels, hv, ite_true]
      rw [← mul_assoc, ← (hu f.val g).eq, mul_assoc, mul_left_cancel_iff]
    · simp only [regularTwistedLabels, hv, ite_false]
  simp only [funext_iff, Pi.smul_apply, smul_eq_mul, hf]

private theorem site_gram_eq
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ)
    (ha : ∀ v, IsGIsometric (regularLegRepresentation (IncidentEdge Γ v))
      (regularSiteMap (a v))) (u : Edge Γ → G) (hu : ∀ f g, Commute (u f) g)
    (v : V) (η θ : IncidentEdge Γ v → G) :
    (∑ s : Fin d, star (regularTwistedSite a u v η s) * regularTwistedSite a u v θ s) =
      ∑ s : Fin d, star (a v η s) * a v θ s := by
  classical
  obtain ⟨c, _, h⟩ := (ha v).exists_regularSiteGram
  simp only [regularTwistedSite, h, twisted_translation_iff u hu]

/-- Central native edge insertions preserve the Gram matrix of the actual
open-region contraction. All local Gram identities are derived from regular
G-isometry. Source: SCP10, Definition 6.1 and Lemma 6.14. -/
theorem regularTwistedOpenRegionMatrix_gram_eq_of_central
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ)
    (ha : ∀ v, IsGIsometric (regularLegRepresentation (IncidentEdge Γ v))
      (regularSiteMap (a v))) (u : Edge Γ → G) (hu : ∀ f g, Commute (u f) g)
    (R : Finset V) {b : ℕ} (e : {f : Edge Γ // IsRegionBoundaryEdge R f} ≃ Fin b) :
    (regularTwistedOpenRegionMatrix a u R e).conjTranspose *
        regularTwistedOpenRegionMatrix a u R e =
      (regularOpenRegionMatrix a R e).conjTranspose * regularOpenRegionMatrix a R e := by
  classical
  ext x y
  rw [regularOpenRegionMatrix_crossGram_apply_group,
    regularOpenRegionMatrix_crossGram_apply_group]
  apply Finset.sum_congr rfl
  intro η _
  apply Finset.sum_congr rfl
  intro θ _
  split_ifs
  · apply Finset.prod_congr rfl
    intro v _
    exact site_gram_eq a ha u hu v.val _ _
  · rfl

/-- Central insertions supported away from every incident physical bond leave
the actual regional reduced matrix equal to the vacuum one. No topology or
nonzero-cut hypothesis is required for this unnormalized identity.
Source: SCP10, the regular-isometric subcase of Lemma 6.14. -/
theorem regularPhysicalCutMatrix_reduced_eq_of_central
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ)
    (ha : ∀ v, IsGIsometric (regularLegRepresentation (IncidentEdge Γ v))
      (regularSiteMap (a v))) (u : Edge Γ → G) (hu : ∀ f g, Commute (u f) g)
    (R : Finset V) (hR : ∀ f : Edge Γ, IsRegionIncidentEdge R f → u f = 1) :
    let M := regularPhysicalCutMatrix (regularTwistedSite a u) R
    let M₀ := regularPhysicalCutMatrix a R
    M * M.conjTranspose = M₀ * M₀.conjTranspose := by
  classical
  let e := Fintype.equivFin {f : Edge Γ // IsRegionBoundaryEdge R f}
  let ec := (regionBoundaryEdgeComplEquiv (G := Γ) R).symm.trans e
  have hM := regularTwistedOpenRegionMatrix_eq_of_trivial_on_incident a u R hR e
  change regularOpenRegionMatrix (regularTwistedSite a u) R e =
    regularOpenRegionMatrix a R e at hM
  have hN := regularTwistedOpenRegionMatrix_gram_eq_of_central a ha u hu
    (Finset.univ \ R) ec
  have hNt :
      (regularOpenComplementMatrix (regularTwistedSite a u) R e).transpose *
          (regularOpenComplementMatrix (regularTwistedSite a u) R e).transpose.conjTranspose =
        (regularOpenComplementMatrix a R e).transpose *
          (regularOpenComplementMatrix a R e).transpose.conjTranspose := by
    simpa only [regularOpenComplementMatrix_eq_regularOpenRegionMatrix,
      Matrix.transpose_mul, Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,
      ec] using congrArg Matrix.transpose hN
  dsimp only
  rw [regularPhysicalCutMatrix_eq_mul_transpose _ R e,
    regularPhysicalCutMatrix_eq_mul_transpose a R e, hM]
  simp only [Matrix.conjTranspose_mul]
  calc
    _ = regularOpenRegionMatrix a R e *
        ((regularOpenComplementMatrix (regularTwistedSite a u) R e).transpose *
          (regularOpenComplementMatrix (regularTwistedSite a u) R e).transpose.conjTranspose) *
        (regularOpenRegionMatrix a R e).conjTranspose := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hNt]; simp only [Matrix.mul_assoc]

/-- Normalizing the actual reduced matrices preserves the vacuum equality
for central complementary insertions. Source: SCP10, Lemma 6.14. -/
theorem regularPhysicalCutMatrix_normalized_reduced_eq_of_central
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ)
    (ha : ∀ v, IsGIsometric (regularLegRepresentation (IncidentEdge Γ v))
      (regularSiteMap (a v))) (u : Edge Γ → G) (hu : ∀ f g, Commute (u f) g)
    (R : Finset V) (hR : ∀ f : Edge Γ, IsRegionIncidentEdge R f → u f = 1) :
    let M := regularPhysicalCutMatrix (regularTwistedSite a u) R
    let M₀ := regularPhysicalCutMatrix a R
    (M * M.conjTranspose).trace⁻¹ • (M * M.conjTranspose) =
      (M₀ * M₀.conjTranspose).trace⁻¹ • (M₀ * M₀.conjTranspose) := by
  dsimp only
  rw [regularPhysicalCutMatrix_reduced_eq_of_central a ha u hu R hR]

end CentralTwistDensity

section AnchoredTreeGauge

variable {V : Type*} [LinearOrder V] {Γ : SimpleGraph V}
variable {G : Type*} [Group G]

/-- Construct a root-normalized tree gauge that fixes the whole root component
of an untwisted subgraph and removes every internal tree operator. The tree,
forest and gauge are derived internally; no commutativity is required.
Auxiliary noncentral contraction step for SCP10, Lemma 6.14 and Theorem 6.9. -/
theorem exists_regularRegionTreeGauge_fixed_on_untwisted_component
    [Finite G]
    (R : Finset V) (hR : (Γ.induce (R : Set V)).Connected)
    (U : SimpleGraph {v : V // v ∈ R}) (hU : U ≤ Γ.induce (R : Set V))
    (o : {v : V // v ∈ R}) (u : Edge Γ → G)
    (hu : ∀ {v w : {v : V // v ∈ R}} (h : U.Adj v w),
      regularDirectedTransport u (hU h) = 1) :
    ∃ (T : SimpleGraph {v : V // v ∈ R}) (k : {v : V // v ∈ R} → G),
      T ≤ Γ.induce (R : Set V) ∧ T.IsTree ∧ k o = 1 ∧
        (∀ v, U.Reachable o v → k v = 1) ∧
        ∀ e : {e : Edge Γ // e.val.1 ∈ R ∧ e.val.2 ∈ R},
          T.Adj ⟨e.val.val.1, e.property.1⟩ ⟨e.val.val.2, e.property.2⟩ →
            regularRegionGaugeResidual R k u e = 1 := by
  classical
  let : Fintype G := Fintype.ofFinite G
  obtain ⟨F, hFU, hFacyclic, hFreach⟩ := U.exists_isAcyclic_reachable_eq_le
  obtain ⟨T, hFT, hT, htree⟩ :=
    hR.exists_isTree_le_of_le_of_isAcyclic (hFU.trans hU) hFacyclic
  let k := (regularRegionTreeGauge R T hT htree o u).val
  have hedge {v w : {v : V // v ∈ R}} (h : F.Adj v w) : k w = k v := by
    have hg := regularRegionTreeGauge_directedTransport R T hT htree o u (v := v) (w := w)
      (hFT h) (hU (hFU h))
    have hz := hu (v := v) (w := w) (hFU h)
    have hg' : 1 = k w * (k v)⁻¹ := hz.symm.trans hg
    have hm := congrArg (fun z : G => z * k v) hg'
    simpa only [one_mul, mul_assoc, inv_mul_cancel, mul_one] using hm.symm
  have hwalk {v w : {v : V // v ∈ R}} (p : F.Walk v w) : k w = k v := by
    induction p with
    | nil => rfl
    | cons h p ih => exact ih.trans (hedge h)
  refine ⟨T, k, hT, htree, regularRegionTreeGauge_root R T hT htree o u, ?_, ?_⟩
  · intro v hv
    have hvF : F.Reachable o v := by rw [hFreach]; exact hv
    obtain ⟨p⟩ := hvF
    exact (hwalk p).trans (regularRegionTreeGauge_root R T hT htree o u)
  · intro e he
    exact regularRegionGaugeResidual_eq_one_of_tree R T hT htree o u e he

variable [Fintype G] [Fintype V] [DecidableRel Γ.Adj] {d : ℕ}

/-- If every complementary boundary endpoint belongs to the root's untwisted
component, construct a global gauge fixing the observation region and all its
incident operators while removing a complementary spanning tree. The actual
closed PEPS vector is preserved by local regular invariance. No centrality or
desired density identity is assumed. Auxiliary step for SCP10, Lemma 6.14. -/
theorem exists_regularComplementGauge_fixed_on_incident
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ)
    (ha : ∀ g v η s, a v (fun e => g * η e) s = a v η s)
    (R : Finset V) (hS : (Γ.induce ((Finset.univ \ R : Finset V) : Set V)).Connected)
    (U : SimpleGraph {v : V // v ∈ Finset.univ \ R})
    (hU : U ≤ Γ.induce ((Finset.univ \ R : Finset V) : Set V))
    (o : {v : V // v ∈ Finset.univ \ R}) (u : Edge Γ → G)
    (hu : ∀ {v w : {v : V // v ∈ Finset.univ \ R}} (h : U.Adj v w),
      regularDirectedTransport u (hU h) = 1)
    (hboundary : ∀ v : {v : V // v ∈ Finset.univ \ R},
      (∃ w ∈ R, Γ.Adj v.val w) → U.Reachable o v)
    (hincident : ∀ e : Edge Γ, IsRegionIncidentEdge R e → u e = 1) :
    ∃ (T : SimpleGraph {v : V // v ∈ Finset.univ \ R}) (k : V → G),
      T ≤ Γ.induce ((Finset.univ \ R : Finset V) : Set V) ∧ T.IsTree ∧
        (∀ v ∈ R, k v = 1) ∧
        (∀ e : Edge Γ, IsRegionIncidentEdge R e →
          regularVertexGaugeOperators k u e = 1) ∧
        (∀ e : {e : Edge Γ // e.val.1 ∈ Finset.univ \ R ∧ e.val.2 ∈ Finset.univ \ R},
          T.Adj ⟨e.val.val.1, e.property.1⟩ ⟨e.val.val.2, e.property.2⟩ →
            regularVertexGaugeOperators k u e.val = 1) ∧
        SameState (groupBondTensor (regularTwistedSite a u))
          (groupBondTensor (regularTwistedSite a (regularVertexGaugeOperators k u))) := by
  classical
  let S := Finset.univ \ R
  obtain ⟨T, kS, hT, htree, _, hfixed, hremove⟩ :=
    exists_regularRegionTreeGauge_fixed_on_untwisted_component S hS U hU o u hu
  let k : V → G := fun v => if hv : v ∈ S then kS ⟨v, hv⟩ else 1
  have hkR (v : V) (hv : v ∈ R) : k v = 1 := by simp [k, S, hv]
  have hkB (v : V) (hv : ∃ w ∈ R, Γ.Adj v w) : k v = 1 := by
    by_cases hvR : v ∈ R
    · exact hkR v hvR
    · have hvS : v ∈ S := by simp [S, hvR]
      have hh := hfixed ⟨v, hvS⟩ (hboundary ⟨v, hvS⟩ hv)
      simpa only [k, dite_eq_left hvS] using hh
  refine ⟨T, k, hT, htree, hkR, ?_, ?_, sameState_regularVertexGauge a ha k u⟩
  · intro e he
    have ht : k e.val.1 = 1 := by
      rcases he with ht | hh
      · exact hkR _ ht
      · exact hkB _ ⟨e.val.2, hh, e.property.2⟩
    have hh : k e.val.2 = 1 := by
      rcases he with ht | hh
      · exact hkB _ ⟨e.val.1, ht, e.property.2.symm⟩
      · exact hkR _ hh
    simp only [regularVertexGaugeOperators, ht, hh, hincident e he, inv_one, one_mul]
  · intro e he
    have h := hremove e he
    have ht : e.val.val.1 ∈ S := e.property.1
    have hh : e.val.val.2 ∈ S := e.property.2
    change (k e.val.val.2)⁻¹ * u e.val * k e.val.val.1 = 1
    dsimp only [k]
    rw [dite_eq_left hh, dite_eq_left ht]
    exact h

end AnchoredTreeGauge

section AnchoredTwistDensity

/-- A nonzero coefficient matrix with a scalar common reduced matrix normalizes
to that density. Positivity of the normalization is derived from the matrix. -/
private theorem normalized_reducedMatrix_eq_of_scalar
    {P Q : Type*} [Fintype P] [Fintype Q]
    (C : Matrix P Q ℂ) (ρ : Matrix P P ℂ) (hρ : ρ.trace = 1)
    (a : ℂ) (hC : C * C.conjTranspose = a • ρ) (hne : C ≠ 0) :
    0 < (C * C.conjTranspose).trace ∧
      (C * C.conjTranspose).trace⁻¹ • (C * C.conjTranspose) = ρ := by
  classical
  have ha : (C * C.conjTranspose).trace = a := by
    rw [hC, trace_smul, hρ, smul_eq_mul, mul_one]
  have hn : (C * C.conjTranspose).trace ≠ 0 :=
    mt Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp hne
  refine ⟨lt_of_le_of_ne (Matrix.posSemidef_self_mul_conjTranspose C).trace_nonneg
    (Ne.symm hn), ?_⟩
  rw [ha, hC, smul_smul, inv_mul_cancel₀ (ha ▸ hn), one_smul]

private theorem normalized_reduced_of_scaled_state
    {P Q : Type*} [Fintype P] [Fintype Q]
    (M : Matrix P Q ℂ) (ρ : Matrix P P ℂ) (hρ : ρ.trace = 1)
    (z : ℝ) (hz : 0 < z) (hne : M ≠ 0)
    (h : partialTraceRight (vecMulVec ((z : ℂ) • fun p : P × Q => M p.1 p.2)
      (star ((z : ℂ) • fun p : P × Q => M p.1 p.2))) = ρ) :
    (M * M.conjTranspose).trace⁻¹ • (M * M.conjTranspose) = ρ := by
  rw [Matrix.partialTraceRight_vecMulVec_eq] at h
  change ((z : ℂ) • M) * ((z : ℂ) • M).conjTranspose = ρ at h
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at h
  have hzC : (z : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hz
  have hk : star (z : ℂ) * (z : ℂ) ≠ 0 := mul_ne_zero (star_ne_zero.mpr hzC) hzC
  have hraw : M * M.conjTranspose = (star (z : ℂ) * (z : ℂ))⁻¹ • ρ := by
    rw [← h, smul_smul, inv_mul_cancel₀ hk, one_smul]
  exact (normalized_reducedMatrix_eq_of_scalar M ρ hρ _ hraw hne).2

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {Γ Δ : SimpleGraph V} [DecidableRel Γ.Adj] {d : ℕ}
variable {G : Type*} [Group G] [Fintype G]

private theorem actual_cut_ne_zero
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ)
    (ha : ∀ v, IsGIsometric (regularLegRepresentation (IncidentEdge Γ v)) (regularSiteMap (a v)))
    (u : Edge Γ → G) (R : Finset V) :
    regularPhysicalCutMatrix (regularTwistedSite a u) R ≠ 0 := by
  intro hz
  apply stateCoeff_regularTwistedSite_ne_zero_of_isGInjective a
    (fun v => (ha v).toIsGInjective) u
  funext σ
  have h := congrFun (congrFun hz (fun v => σ v.val)) (fun v => σ v.val)
  have hres : assembleRegionσ (V := V) (d := d) R (fun v => σ v.val) (fun v => σ v.val) = σ :=
    (regionConfigEquiv (V := V) (d := d) R).left_inv σ
  simpa only [regularPhysicalCutMatrix, hres, Matrix.zero_apply, Pi.zero_apply] using h

private theorem normalized_reduced_eq_of_common_untwisted
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ)
    (ha : ∀ v, IsGIsometric (regularLegRepresentation (IncidentEdge Γ v)) (regularSiteMap (a v)))
    (R : Finset V) (hR : (Γ.induce (R : Set V)).Connected)
    (u : Edge Γ → G) (hu : ∀ e : Edge Γ, IsRegionIncidentEdge R e → u e = 1)
    (hΔ : Δ ≤ Γ) (hS : (Δ.induce ((Finset.univ \ R : Finset V) : Set V)).Connected)
    (huΔ : ∀ e : Edge Γ, Δ.Adj e.val.1 e.val.2 → u e = 1)
    {n : ℕ} (e : {f : Edge Γ // IsRegionBoundaryEdge R f} ≃ Fin (n + 1))
    (hne : regularPhysicalCutMatrix (regularTwistedSite a u) R ≠ 0)
    (hne₀ : regularPhysicalCutMatrix a R ≠ 0) :
    let M := regularPhysicalCutMatrix (regularTwistedSite a u) R
    let M₀ := regularPhysicalCutMatrix a R
    (M * M.conjTranspose).trace⁻¹ • (M * M.conjTranspose) =
      (M₀ * M₀.conjTranspose).trace⁻¹ • (M₀ * M₀.conjTranspose) := by
  classical
  let uB : Bool → Edge Γ → G := fun b => if b then u else fun _ => 1
  have hincident : ∀ b f, IsRegionIncidentEdge R f → uB b f = 1 := by
    intro b f hf
    cases b <;> simp only [uB, Bool.false_eq_true, ↓reduceIte]
    exact hu f hf
  have htree : ∀ b (f : Edge Γ), Δ.Adj f.val.1 f.val.2 →
      f.val.1 ∉ R → f.val.2 ∉ R → uB b f = 1 := by
    intro b f hf _ _
    cases b <;> simp only [uB, Bool.false_eq_true, ↓reduceIte]
    exact huΔ f hf
  obtain ⟨cA, hcA, hA, hnormalize⟩ :=
    exists_normalization_regularTwistedPhysicalCutSuperposition n a ha R hR uB
      hincident hΔ hS htree e
  let ρ := physicalRegularBoundaryDensity n
    (normalizedRegularBoundaryMap cA (regularOpenRegionMatrix a R e))
  have hρ : ρ.trace = 1 := trace_physicalRegularBoundaryDensity n _
    (normalizedRegularBoundaryMap_conjTranspose_mul n _ hcA hA)
  have hd (b : Bool) (hb : regularPhysicalCutMatrix (regularTwistedSite a (uB b)) R ≠ 0) :
      let M := regularPhysicalCutMatrix (regularTwistedSite a (uB b)) R
      (M * M.conjTranspose).trace⁻¹ • (M * M.conjTranspose) = ρ := by
    have hs : regularTwistedPhysicalCutSuperposition a uB (Pi.single b 1) R =
        regularPhysicalCutState (regularTwistedSite a (uB b)) R := by
      cases b <;> simp [regularTwistedPhysicalCutSuperposition, Pi.single_apply]
    have hsne : regularTwistedPhysicalCutSuperposition a uB (Pi.single b 1) R ≠ 0 := by
      rw [hs]
      intro hz
      apply hb
      ext σ τ
      exact congrFun hz (σ, τ)
    obtain ⟨z, hz, hresult⟩ := hnormalize (Pi.single b 1) hsne
    rw [hs] at hresult
    exact normalized_reduced_of_scaled_state _ ρ hρ z hz hb hresult.1
  have hone := regularTwistedSite_one a
  have htrue := hd true (by simpa only [uB, ↓reduceIte] using hne)
  have hfalse := hd false (by simpa only [uB, Bool.false_eq_true, ↓reduceIte, hone] using hne₀)
  simpa only [uB, Bool.false_eq_true, ↓reduceIte, hone] using htrue.trans hfalse.symm

/-- Noncentral vacuum density from one untwisted complementary boundary
component. The tree and global gauge are derived, and every Gram identity is
obtained from actual regular G-isometric sites. Connectedness of the observed
and complementary graphs and a nonempty boundary are explicit. Nonvanishing
of both actual cuts is derived from regular G-isometry. Conditional
contraction step for SCP10, Lemma 6.14. -/
theorem regularPhysicalCutMatrix_normalized_reduced_eq_of_untwisted_boundary_component
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ)
    (ha : ∀ v, IsGIsometric (regularLegRepresentation (IncidentEdge Γ v)) (regularSiteMap (a v)))
    (R : Finset V) (hR : (Γ.induce (R : Set V)).Connected)
    (hS : (Γ.induce ((Finset.univ \ R : Finset V) : Set V)).Connected)
    (hB : Nonempty {e : Edge Γ // IsRegionBoundaryEdge R e})
    (U : SimpleGraph {v : V // v ∈ Finset.univ \ R})
    (hU : U ≤ Γ.induce ((Finset.univ \ R : Finset V) : Set V))
    (o : {v : V // v ∈ Finset.univ \ R}) (u : Edge Γ → G)
    (hu : ∀ {v w : {v : V // v ∈ Finset.univ \ R}} (h : U.Adj v w),
      regularDirectedTransport u (hU h) = 1)
    (hboundary : ∀ v : {v : V // v ∈ Finset.univ \ R},
      (∃ w ∈ R, Γ.Adj v.val w) → U.Reachable o v)
    (hincident : ∀ e : Edge Γ, IsRegionIncidentEdge R e → u e = 1) :
    let M := regularPhysicalCutMatrix (regularTwistedSite a u) R
    let M₀ := regularPhysicalCutMatrix a R
    M ≠ 0 ∧ M₀ ≠ 0 ∧
      (M * M.conjTranspose).trace⁻¹ • (M * M.conjTranspose) =
        (M₀ * M₀.conjTranspose).trace⁻¹ • (M₀ * M₀.conjTranspose) := by
  classical
  have hne := actual_cut_ne_zero a ha u R
  have hne₀ : regularPhysicalCutMatrix a R ≠ 0 := by
    simpa only [regularTwistedSite_one] using actual_cut_ne_zero a ha (fun _ => 1) R
  refine ⟨hne, hne₀, ?_⟩
  have hinv : ∀ g v η s, a v (fun f => g * η f) s = a v η s := by
    intro g v η s
    exact (ha v).toIsGInjective.regularSiteMap_translation g η s
  obtain ⟨T, k, hT, htree, _, hincident', hremove, hstate⟩ :=
    exists_regularComplementGauge_fixed_on_incident a hinv R hS U hU o u hu hboundary hincident
  let S := Finset.univ \ R
  let f : {v : V // v ∈ S} ↪ V := Function.Embedding.subtype _
  let Δ := T.map f
  have hΔ : Δ ≤ Γ := by
    intro v w hvw
    obtain ⟨v', w', hadj, rfl, rfl⟩ := (SimpleGraph.map_adj f T v w).mp hvw
    exact hT hadj
  have hΔS : Δ.induce (S : Set V) = T := by
    ext v w
    exact SimpleGraph.map_adj_apply
  have hconn : (Δ.induce (S : Set V)).Connected := by rw [hΔS]; exact htree.connected
  have htrivial (e : Edge Γ) (he : Δ.Adj e.val.1 e.val.2) :
      regularVertexGaugeOperators k u e = 1 := by
    obtain ⟨v, w, hadj, hv, hw⟩ := (SimpleGraph.map_adj f T _ _).mp he
    have ht : e.val.1 ∈ S := hv ▸ v.property
    have hh : e.val.2 ∈ S := hw ▸ w.property
    have hv' : (⟨e.val.1, ht⟩ : {v : V // v ∈ S}) = v := Subtype.ext hv.symm
    have hw' : (⟨e.val.2, hh⟩ : {v : V // v ∈ S}) = w := Subtype.ext hw.symm
    exact hremove ⟨e, ht, hh⟩ (by rw [hv', hw']; exact hadj)
  have hcut : regularPhysicalCutMatrix (regularTwistedSite a u) R =
      regularPhysicalCutMatrix (regularTwistedSite a (regularVertexGaugeOperators k u)) R := by
    ext σ τ
    exact hstate (assembleRegionσ R σ τ)
  let β := {e : Edge Γ // IsRegionBoundaryEdge R e}
  let : Nonempty β := hB
  have hc : 1 ≤ Fintype.card β := Fintype.card_pos
  let e : β ≃ Fin (Fintype.card β - 1 + 1) :=
    Fintype.equivFinOfCardEq (Nat.sub_add_cancel hc).symm
  rw [hcut]
  exact normalized_reduced_eq_of_common_untwisted a ha R hR _ hincident' hΔ hconn htrivial e
    (hcut ▸ hne) hne₀

end AnchoredTwistDensity

section PhysicalCutMarginal

variable {V : Type*} [Fintype V] [LinearOrder V] {d : ℕ}

/-- The actual coefficient matrix of an arbitrary finite physical vector
across a region and its complement. This cut describes regional observations in
SCP10, Lemma 6.14, without any tensor-network assumption. -/
def regionPhysicalCutMatrix (ψ : (V → Fin d) → ℂ) (R : Finset V) :
    Matrix (RegionPhysicalConfig (d := d) R)
      (RegionPhysicalConfig (d := d) (Finset.univ \ R)) ℂ :=
  fun σ τ => ψ (assembleRegionσ R σ τ)

/-- A physical coefficient cut is nonzero exactly when the original vector
is nonzero, independently of the cut. -/
theorem regionPhysicalCutMatrix_ne_zero_iff (ψ : (V → Fin d) → ℂ) (R : Finset V) :
    regionPhysicalCutMatrix ψ R ≠ 0 ↔ ψ ≠ 0 := by
  constructor
  · intro h hψ
    apply h
    subst ψ
    rfl
  · intro h hM
    apply h
    funext σ
    have he := congrFun (congrFun hM (fun v => σ v.val)) (fun v => σ v.val)
    have hres : assembleRegionσ (V := V) (d := d) R (fun v => σ v.val) (fun v => σ v.val) = σ :=
      (regionConfigEquiv (V := V) (d := d) R).left_inv σ
    simpa only [regionPhysicalCutMatrix, hres, Matrix.zero_apply, Pi.zero_apply] using he

/-- The actual row Gram matrix of the physical coefficient cut is the
regional partial trace of the pure coefficient matrix. -/
theorem regionPhysicalCutMatrix_mul_conjTranspose (ψ : (V → Fin d) → ℂ) (R : Finset V) :
    regionPhysicalCutMatrix ψ R * (regionPhysicalCutMatrix ψ R).conjTranspose =
      ManyBody.regionMatrix (β := fun _ : V => Fin d)
        (Matrix.vecMulVec ψ (star ψ)) R := by
  ext σ τ
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, regionPhysicalCutMatrix,
    ManyBody.regionMatrix_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  let e : RegionPhysicalConfig (d := d) (Finset.univ \ R) ≃
      ManyBody.ComplConfig (fun _ : V => Fin d) R :=
    Equiv.piCongrLeft' (fun _ => Fin d) (Equiv.subtypeEquivRight fun v => by simp)
  rw [← e.symm.sum_comp]
  apply Finset.sum_congr rfl
  intro c _
  have hEq (σ' : RegionPhysicalConfig (d := d) R) :
      assembleRegionσ R σ' (e.symm c) =
        (ManyBody.cutEquiv (fun _ : V => Fin d) R).symm (σ', c) := by
    funext v
    by_cases hv : v ∈ R
    · simp [assembleRegionσ, hv]
    · simp [assembleRegionσ, hv, e]
      rfl
  rw [hEq σ, hEq τ]

private theorem reduction_smul (c : ℂ) (ρ : Matrix (V → Fin d) (V → Fin d) ℂ)
    (R : Finset V) :
    ManyBody.regionMatrix (β := fun _ : V => Fin d) (c • ρ) R =
      c • ManyBody.regionMatrix (β := fun _ : V => Fin d) ρ R := by
  ext σ τ
  simp only [ManyBody.regionMatrix_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum]

private theorem reduction_eq_of_subset
    (ρ κ : Matrix (V → Fin d) (V → Fin d) ℂ) {R S : Finset V} (hRS : R ⊆ S)
    (h : ManyBody.regionMatrix (β := fun _ : V => Fin d) ρ S =
      ManyBody.regionMatrix (β := fun _ : V => Fin d) κ S) :
    ManyBody.regionMatrix (β := fun _ : V => Fin d) ρ R =
      ManyBody.regionMatrix (β := fun _ : V => Fin d) κ R := by
  have hdis : Disjoint R (S \ R) := disjoint_sdiff_self_right
  have hU : R ∪ (S \ R) = S := Finset.union_sdiff_of_subset hRS
  have h' : ManyBody.regionMatrix (β := fun _ : V => Fin d) ρ (R ∪ (S \ R)) =
      ManyBody.regionMatrix (β := fun _ : V => Fin d) κ (R ∪ (S \ R)) := by
    exact hU.symm ▸ h
  let e := (ManyBody.regionUnionEquiv (β := fun _ : V => Fin d) hdis).symm
  have hm := congrArg (fun M => Matrix.partialTraceRight (M.submatrix e e)) h'
  simpa only [e, ManyBody.partialTraceRight_regionMatrix_union] using hm

/-- Equality of normalized physical reduced densities passes to every
subregion by the actual partial trace. No topology, connectedness or nonzero
premise is needed for this matrix identity. -/
theorem regionPhysicalCutMatrix_normalized_reduced_eq_of_subset
    (ψ φ : (V → Fin d) → ℂ) {R S : Finset V} (hRS : R ⊆ S)
    (h : let M := regionPhysicalCutMatrix ψ S
      let N := regionPhysicalCutMatrix φ S
      (M * M.conjTranspose).trace⁻¹ • (M * M.conjTranspose) =
        (N * N.conjTranspose).trace⁻¹ • (N * N.conjTranspose)) :
    let M := regionPhysicalCutMatrix ψ R
    let N := regionPhysicalCutMatrix φ R
    (M * M.conjTranspose).trace⁻¹ • (M * M.conjTranspose) =
      (N * N.conjTranspose).trace⁻¹ • (N * N.conjTranspose) := by
  dsimp only at h ⊢
  simp only [regionPhysicalCutMatrix_mul_conjTranspose,
    ManyBody.trace_regionMatrix] at h ⊢
  rw [← reduction_smul, ← reduction_smul] at h ⊢
  exact reduction_eq_of_subset _ _ hRS h

end PhysicalCutMarginal

end TNLean.PEPS
