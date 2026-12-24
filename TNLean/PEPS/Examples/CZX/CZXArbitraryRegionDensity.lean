/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Entropy.Renyi.VonNeumannBound
public import TNLean.PEPS.Examples.CZX.CZXSimpleRegionSupport
public import TNLean.PEPS.ParentHamiltonian.Region.RegionReducedDensity
import QICLean.Entropy.Renyi.FlatDensityEntropy
import TNLean.Tactic.MatrixReciprocalSmul

/-!
# Arbitrary-region reduced density, flat spectrum, and entanglement entropy of the CZX PEPS

For any `R : Finset (TorusVertex width height)` on the torus (`width, height ≥ 3`), plaquettes
partition into interior `I_R`, boundary `∂_plaq R`, and exterior `E_R`. The map `F_R` satisfies:
* `F_Rᴴ * F_R = 2 ^ |I_R| • 1`, `V_R = 2 ^ (-|I_R| / 2) • F_R` is an isometry, and
  `P_R = V_R * V_Rᴴ` projects onto `im F_R` (equal to `im A_R` if `R` has no checkerboard pinch).
* `ρ_R = 2 ^ |E_R| • (F_R * F_Rᴴ)`, `tr(ρ_R) = 2 ^ (width * height)`, and
  `ρ_R^norm = 2 ^ (-|∂_plaq R|) • P_R = 2 ^ (-(|I_R| + |∂_plaq R|)) • (F_R * F_Rᴴ)`.
* Flat spectrum with rank `2 ^ |∂_plaq R|`, von Neumann / Rényi-`α` (`α ≥ 0`) entropies
  `|∂_plaq R| * log 2`, intertwiner `U_R * V_R = V_R * U_{∂R}^eff`, and `SimpleDualBoundary`.

**Scope restriction (simple torus graph):** `width, height ≥ 3`;
`docs/paper-gaps/rmp_peps_examples_small_torus.tex`.
**Local fix (CZX bond orientation):** `docs/paper-gaps/rmp_peps_czx_bond_orientation.tex`.
Source: arXiv:1106.4752, §§III–IV, lines 283–365; arXiv:2011.12127, Appendix A.
-/

@[expose] public section

noncomputable section
open ManyBody (Edge)
open scoped BigOperators Matrix ComplexOrder
namespace TNLean.PEPS
section PlaquettePartition
variable {width height : ℕ}

/-- The four torus sites surrounding plaquette `p`. Source: arXiv:1106.4752, lines 303–321. -/
def czxPlaquetteCorners (p : TorusVertex width height) : Finset (TorusVertex width height) :=
  {(p.1 - 1, p.2 - 1), (p.1, p.2 - 1), (p.1 - 1, p.2), p}

/-- Plaquette membership written from the site perspective. -/
theorem mem_czxPlaquetteCorners_iff (p v : TorusVertex width height) :
    v ∈ czxPlaquetteCorners p ↔
      p = v ∨ p = (v.1 + 1, v.2) ∨ p = (v.1, v.2 + 1) ∨ p = (v.1 + 1, v.2 + 1) := by
  simp only [czxPlaquetteCorners, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
  constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
    simp [eq_sub_iff_add_eq.mp, h1, h2]

/-- Reading the corner qubit of `czxPlaquettePhysical q v` at a plaquette `p` recovers `q p`. -/
theorem czxPlaquettePhysical_corner_eq {q₁ q₂ : TorusVertex width height → Fin 2}
    {p v : TorusVertex width height} (hv : v ∈ czxPlaquetteCorners p)
    (heq : czxPlaquettePhysical q₁ v = czxPlaquettePhysical q₂ v) : q₁ p = q₂ p := by
  rcases (mem_czxPlaquetteCorners_iff p v).mp hv with rfl | rfl | rfl | rfl
  · simpa [czxPlaquettePhysical, czxBottomLeft] using congrArg czxBottomLeft heq
  · simpa [czxPlaquettePhysical, czxBottomRight] using congrArg czxBottomRight heq
  · simpa [czxPlaquettePhysical, czxTopLeft] using congrArg czxTopLeft heq
  · simpa [czxPlaquettePhysical, czxTopRight] using congrArg czxTopRight heq

/-- A plaquette `p` is a four-valent checkerboard pinch of `R` if its four corners alternate. -/
def IsCheckerboardPlaquette (R : Finset (TorusVertex width height))
    (p : TorusVertex width height) : Prop :=
  ((p.1 - 1, p.2) ∈ R ∧ p ∉ R ∧ (p.1, p.2 - 1) ∈ R ∧ (p.1 - 1, p.2 - 1) ∉ R) ∨
    ((p.1 - 1, p.2) ∉ R ∧ p ∈ R ∧ (p.1, p.2 - 1) ∉ R ∧ (p.1 - 1, p.2 - 1) ∈ R)

variable [NeZero width] [NeZero height]
/-- Interior plaquettes of `R` (all four corner sites in `R`). -/
def czxInteriorPlaquettes (R : Finset (TorusVertex width height)) :=
  Finset.univ.filter fun p ↦ czxPlaquetteCorners p ⊆ R
/-- Exterior plaquettes of `R` (disjoint from `R`). -/
def czxExteriorPlaquettes (R : Finset (TorusVertex width height)) :=
  Finset.univ.filter fun p ↦ Disjoint (czxPlaquetteCorners p) R
/-- Boundary plaquettes of `R` (meeting both `R` and its complement). -/
def czxBoundaryPlaquettes (R : Finset (TorusVertex width height)) :=
  Finset.univ.filter fun p ↦
    (∃ v ∈ czxPlaquetteCorners p, v ∈ R) ∧ (∃ v ∈ czxPlaquetteCorners p, v ∉ R)
/-- Plaquettes touching `R` (disjoint union of interior and boundary plaquettes). -/
def czxTouchedPlaquettes (R : Finset (TorusVertex width height)) :=
  Finset.univ.filter fun p ↦ ∃ v ∈ czxPlaquetteCorners p, v ∈ R

theorem mem_czxInteriorPlaquettes (R : Finset (TorusVertex width height)) (p) :
    p ∈ czxInteriorPlaquettes R ↔ czxPlaquetteCorners p ⊆ R := by simp [czxInteriorPlaquettes]
theorem mem_czxExteriorPlaquettes (R : Finset (TorusVertex width height)) (p) :
    p ∈ czxExteriorPlaquettes R ↔ ∀ v ∈ czxPlaquetteCorners p, v ∉ R := by
  simp [czxExteriorPlaquettes, Finset.disjoint_left]
theorem mem_czxBoundaryPlaquettes (R : Finset (TorusVertex width height)) (p) :
    p ∈ czxBoundaryPlaquettes R ↔
      (∃ v ∈ czxPlaquetteCorners p, v ∈ R) ∧ (∃ v ∈ czxPlaquetteCorners p, v ∉ R) := by
  simp [czxBoundaryPlaquettes]
theorem mem_czxTouchedPlaquettes (R : Finset (TorusVertex width height)) (p) :
    p ∈ czxTouchedPlaquettes R ↔ ∃ v ∈ czxPlaquetteCorners p, v ∈ R := by
  simp [czxTouchedPlaquettes]
theorem czxInteriorPlaquettes_sdiff (R : Finset (TorusVertex width height)) :
    czxInteriorPlaquettes (Finset.univ \ R) = czxExteriorPlaquettes R := by
  ext p
  simp [czxInteriorPlaquettes, czxExteriorPlaquettes, Finset.subset_iff, Finset.disjoint_left]
theorem czxBoundaryPlaquettes_sdiff (R : Finset (TorusVertex width height)) :
    czxBoundaryPlaquettes (Finset.univ \ R) = czxBoundaryPlaquettes R := by
  ext p; simp only [czxBoundaryPlaquettes, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_sdiff, not_not]
  exact and_comm
theorem disjoint_czxInterior_czxBoundary (R : Finset (TorusVertex width height)) :
    Disjoint (czxInteriorPlaquettes R) (czxBoundaryPlaquettes R) :=
  Finset.disjoint_left.mpr fun p hI hB ↦
    let ⟨_, _, hv, hvR⟩ := (mem_czxBoundaryPlaquettes R p).mp hB
    hvR ((mem_czxInteriorPlaquettes R p).mp hI hv)
theorem czxTouchedPlaquettes_eq_union (R : Finset (TorusVertex width height)) :
    czxTouchedPlaquettes R = czxInteriorPlaquettes R ∪ czxBoundaryPlaquettes R := by
  ext p; simp only [mem_czxTouchedPlaquettes, Finset.mem_union, mem_czxInteriorPlaquettes,
    mem_czxBoundaryPlaquettes]
  refine ⟨fun ⟨v, hv, hvR⟩ ↦ if hsub : czxPlaquetteCorners p ⊆ R then Or.inl hsub else
    Or.inr ⟨⟨v, hv, hvR⟩, Finset.not_subset.mp hsub⟩, fun h ↦ h.elim
    (fun hsub ↦ ⟨p, by simp [czxPlaquetteCorners], hsub (by simp [czxPlaquetteCorners])⟩) And.left⟩
theorem disjoint_czxTouched_czxExterior (R : Finset (TorusVertex width height)) :
    Disjoint (czxTouchedPlaquettes R) (czxExteriorPlaquettes R) :=
  Finset.disjoint_left.mpr fun p hT hE ↦
    let ⟨v, hv, hvR⟩ := (mem_czxTouchedPlaquettes R p).mp hT
    (mem_czxExteriorPlaquettes R p).mp hE v hv hvR
/-- The torus plaquettes partition into interior, boundary, and exterior plaquettes of `R`. -/
theorem card_czxPlaquettes_partition (R : Finset (TorusVertex width height)) :
    (czxInteriorPlaquettes R).card + (czxBoundaryPlaquettes R).card +
        (czxExteriorPlaquettes R).card = width * height := by
  have huniv : czxTouchedPlaquettes R ∪ czxExteriorPlaquettes R = Finset.univ := by
    ext p; simp only [Finset.mem_union, mem_czxTouchedPlaquettes, mem_czxExteriorPlaquettes,
      Finset.mem_univ, iff_true]
    exact if h : ∃ v ∈ czxPlaquetteCorners p, v ∈ R then Or.inl h
      else Or.inr (by push Not at h; exact h)
  have h1 := Finset.card_union_of_disjoint (disjoint_czxTouched_czxExterior R)
  have h2 := Finset.card_union_of_disjoint (disjoint_czxInterior_czxBoundary R)
  rw [huniv, Finset.card_univ, Fintype.card_prod, ZMod.card, ZMod.card] at h1
  rw [← czxTouchedPlaquettes_eq_union] at h2; omega

/-- Combine interior bits `qI` and boundary bits `c` into a global plaquette assignment. -/
def czxRegionPlaquetteAssign (R : Finset (TorusVertex width height))
    (qI : {p // p ∈ czxInteriorPlaquettes R} → Fin 2)
    (c : {p // p ∈ czxBoundaryPlaquettes R} → Fin 2) (p : TorusVertex width height) : Fin 2 :=
  if hI : p ∈ czxInteriorPlaquettes R then qI ⟨p, hI⟩
  else if hB : p ∈ czxBoundaryPlaquettes R then c ⟨p, hB⟩ else 0

/-- Physical configuration on `R` determined by interior bits `qI` and boundary bits `c`. -/
def czxRegionPlaquettePhysical (R : Finset (TorusVertex width height))
    (qI : {p // p ∈ czxInteriorPlaquettes R} → Fin 2)
    (c : {p // p ∈ czxBoundaryPlaquettes R} → Fin 2) : RegionPhysicalConfig (d := 16) R :=
  fun v ↦ czxPlaquettePhysical (czxRegionPlaquetteAssign R qI c) v.val

theorem czxRegionPlaquettePhysical_eq_of_eq (R : Finset (TorusVertex width height))
    (q : TorusVertex width height → Fin 2) (qI : {p // p ∈ czxInteriorPlaquettes R} → Fin 2)
    (c : {p // p ∈ czxBoundaryPlaquettes R} → Fin 2) (hI : ∀ p, q p.val = qI p)
    (hB : ∀ p, q p.val = c p) :
    (fun v : {v // v ∈ R} ↦ czxPlaquettePhysical q v.val) = czxRegionPlaquettePhysical R qI c := by
  have hT (p) (hp : p ∈ czxTouchedPlaquettes R) : q p = czxRegionPlaquetteAssign R qI c p := by
    rcases Finset.mem_union.mp ((czxTouchedPlaquettes_eq_union R) ▸ hp) with hIp | hBp
    · simp [czxRegionPlaquetteAssign, hIp, hI ⟨p, hIp⟩]
    · simp [czxRegionPlaquetteAssign,
        Finset.disjoint_right.mp (disjoint_czxInterior_czxBoundary R) hBp, hBp, hB ⟨p, hBp⟩]
  funext v; simp only [czxRegionPlaquettePhysical, czxPlaquettePhysical]
  have hc (p) (h : p = v.val ∨ p = (v.val.1 + 1, v.val.2) ∨ p = (v.val.1, v.val.2 + 1) ∨
      p = (v.val.1 + 1, v.val.2 + 1)) := hT p
    ((mem_czxTouchedPlaquettes R p).mpr
      ⟨v.val, (mem_czxPlaquetteCorners_iff p v.val).mpr h, v.property⟩)
  rw [hc _ (by simp), hc _ (by simp), hc _ (by simp), hc _ (by simp)]

/-- Distinct `(qI, c)` pairs produce distinct physical configurations on `R`. -/
theorem czxRegionPlaquettePhysical_injective (R : Finset (TorusVertex width height))
    {qI₁ qI₂ : {p // p ∈ czxInteriorPlaquettes R} → Fin 2}
    {c₁ c₂ : {p // p ∈ czxBoundaryPlaquettes R} → Fin 2}
    (h : czxRegionPlaquettePhysical R qI₁ c₁ = czxRegionPlaquettePhysical R qI₂ c₂) :
    qI₁ = qI₂ ∧ c₁ = c₂ := by
  have hT (p) (hp : p ∈ czxTouchedPlaquettes R) :
      czxRegionPlaquetteAssign R qI₁ c₁ p = czxRegionPlaquetteAssign R qI₂ c₂ p :=
    let ⟨v, hv, hvR⟩ := (mem_czxTouchedPlaquettes R p).mp hp
    czxPlaquettePhysical_corner_eq hv (congrFun h ⟨v, hvR⟩)
  refine ⟨funext fun p ↦ ?_, funext fun p ↦ ?_⟩
  · simpa [czxRegionPlaquetteAssign, p.property] using
      hT p.val ((czxTouchedPlaquettes_eq_union R).symm ▸ Finset.mem_union_left _ p.property)
  · simpa [czxRegionPlaquetteAssign,
      Finset.disjoint_right.mp (disjoint_czxInterior_czxBoundary R) p.property, p.property] using
      hT p.val ((czxTouchedPlaquettes_eq_union R).symm ▸ Finset.mem_union_right _ p.property)

end PlaquettePartition

/- Unification of spin configurations over these plaquette sets must not unfold the sets, and
unification of open-region weights must not unfold their defining sums. -/
attribute [local irreducible] czxInteriorPlaquettes czxExteriorPlaquettes czxBoundaryPlaquettes
  czxTouchedPlaquettes openRegionWeight

variable {width height : ℕ} [NeZero width] [NeZero height]
variable [Fact (2 < width)] [Fact (2 < height)]

/-! ### Boundary-edge incidence with boundary plaquettes -/

theorem isRegionBoundaryEdge_sdiff_iff (R : Finset (TorusVertex width height))
    (e : Edge (torusGraph width height)) :
    ManyBody.IsRegionBoundaryEdge (Finset.univ \ R) e ↔ ManyBody.IsRegionBoundaryEdge R e := by
  simp only [ManyBody.IsRegionBoundaryEdge, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
  tauto

theorem czxBoundaryHeadPlaquette_eq_tail_sdiff (R : Finset (TorusVertex width height))
    (e : Edge (torusGraph width height)) :
    czxBoundaryHeadPlaquette R e = czxBoundaryTailPlaquette (Finset.univ \ R) e := by
  obtain ⟨v | v, rfl⟩ := torusEdgeEquiv.surjective e
  · change czxBoundaryHeadPlaquette R (torusRightEdge v) =
      czxBoundaryTailPlaquette _ (torusRightEdge v); by_cases hv : v ∈ R <;> simp [hv]
  · change czxBoundaryHeadPlaquette R (torusUpEdge v) =
      czxBoundaryTailPlaquette _ (torusUpEdge v); by_cases hv : v ∈ R <;> simp [hv]

/-- Every crossing edge of `R` has its tail plaquette in `czxBoundaryPlaquettes R`. -/
theorem czxBoundaryTailPlaquette_mem_czxBoundaryPlaquettes (R : Finset (TorusVertex width height))
    {e : Edge (torusGraph width height)} (he : ManyBody.IsRegionBoundaryEdge R e) :
    czxBoundaryTailPlaquette R e ∈ czxBoundaryPlaquettes R := by
  have hm {p u : TorusVertex width height}
      (h : p = u ∨ p = (u.1 + 1, u.2) ∨ p = (u.1, u.2 + 1) ∨ p = (u.1 + 1, u.2 + 1)) :=
    (mem_czxPlaquetteCorners_iff p u).mpr h
  obtain ⟨v | v, rfl⟩ := torusEdgeEquiv.surjective e
  · change ManyBody.IsRegionBoundaryEdge R (torusRightEdge v) at he
    rw [isRegionBoundaryEdge_torusRightEdge_iff] at he
    change czxBoundaryTailPlaquette R (torusRightEdge v) ∈ czxBoundaryPlaquettes R
    rw [mem_czxBoundaryPlaquettes, czxBoundaryTailPlaquette_right]
    rcases he with ⟨hv, hw⟩ | ⟨hv, hw⟩ <;> simp only [hv, ↓reduceIte]
    · exact ⟨⟨v, hm (by simp), hv⟩, ⟨(v.1 + 1, v.2), hm (by simp), hw⟩⟩
    · exact ⟨⟨(v.1 + 1, v.2), hm (by simp), hw⟩, ⟨v, hm (by simp), hv⟩⟩
  · change ManyBody.IsRegionBoundaryEdge R (torusUpEdge v) at he
    rw [isRegionBoundaryEdge_torusUpEdge_iff] at he
    change czxBoundaryTailPlaquette R (torusUpEdge v) ∈ czxBoundaryPlaquettes R
    rw [mem_czxBoundaryPlaquettes, czxBoundaryTailPlaquette_up]
    rcases he with ⟨hv, hw⟩ | ⟨hv, hw⟩ <;> simp only [hv, ↓reduceIte]
    · exact ⟨⟨v, hm (by simp), hv⟩, ⟨(v.1, v.2 + 1), hm (by simp), hw⟩⟩
    · exact ⟨⟨(v.1, v.2 + 1), hm (by simp), hw⟩, ⟨v, hm (by simp), hv⟩⟩

/-- Every crossing edge of `R` has its head plaquette in `czxBoundaryPlaquettes R`. -/
theorem czxBoundaryHeadPlaquette_mem_czxBoundaryPlaquettes (R : Finset (TorusVertex width height))
    {e : Edge (torusGraph width height)} (he : ManyBody.IsRegionBoundaryEdge R e) :
    czxBoundaryHeadPlaquette R e ∈ czxBoundaryPlaquettes R := by
  rw [czxBoundaryHeadPlaquette_eq_tail_sdiff, ← czxBoundaryPlaquettes_sdiff]
  exact czxBoundaryTailPlaquette_mem_czxBoundaryPlaquettes _
    ((isRegionBoundaryEdge_sdiff_iff R e).mpr he)

/-- Every boundary plaquette of `R` is the clockwise tail plaquette of some crossing edge. -/
theorem exists_boundaryEdge_tail_eq (R : Finset (TorusVertex width height))
    {p : TorusVertex width height} (hp : p ∈ czxBoundaryPlaquettes R) :
    ∃ e : Edge (torusGraph width height),
      ManyBody.IsRegionBoundaryEdge R e ∧ czxBoundaryTailPlaquette R e = p := by
  rw [mem_czxBoundaryPlaquettes] at hp
  by_cases h1 : (p.1 - 1, p.2 - 1) ∈ R ∧ (p.1, p.2 - 1) ∉ R
  · exact ⟨torusRightEdge _, (isRegionBoundaryEdge_torusRightEdge_iff R _).mpr
      (Or.inl ⟨h1.1, by simpa using h1.2⟩), by simp [h1.1]⟩
  by_cases h2 : (p.1, p.2 - 1) ∈ R ∧ p ∉ R
  · exact ⟨torusUpEdge _, (isRegionBoundaryEdge_torusUpEdge_iff R _).mpr
      (Or.inl ⟨h2.1, by simpa using h2.2⟩), by simp [h2.1]⟩
  by_cases h3 : p ∈ R ∧ (p.1 - 1, p.2) ∉ R
  · exact ⟨torusRightEdge _, (isRegionBoundaryEdge_torusRightEdge_iff R _).mpr
      (Or.inr ⟨h3.2, by simpa using h3.1⟩), by simp [h3.2]⟩
  by_cases h4 : (p.1 - 1, p.2) ∈ R ∧ (p.1 - 1, p.2 - 1) ∉ R
  · exact ⟨torusUpEdge _, (isRegionBoundaryEdge_torusUpEdge_iff R _).mpr
      (Or.inr ⟨h4.2, by simpa using h4.1⟩), by simp [h4.2]⟩
  exfalso; obtain ⟨⟨u, hu, huR⟩, ⟨v, hv, hvR⟩⟩ := hp
  rw [not_and_not_right] at h1 h2 h3 h4
  have hall : ∀ w ∈ czxPlaquetteCorners p, (w ∈ R ↔ p ∈ R) := fun w hw ↦ by
    simp only [czxPlaquetteCorners, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact ⟨fun h ↦ h2 (h1 h), fun h ↦ h4 (h3 h)⟩
    · exact ⟨h2, fun h ↦ h1 (h4 (h3 h))⟩
    · exact ⟨fun h ↦ h2 (h1 (h4 h)), h3⟩
    · exact Iff.rfl
  exact hvR ((hall v hv).2 ((hall u hu).1 huR))

/-! ### Closed-state plaquette characterization and arbitrary-region map `F_R` -/

/-- The closed CZX PEPS coefficient is the indicator of `czxPlaquettePhysical q`. -/
theorem stateCoeff_czxPEPS_eq_ite (σ : TorusVertex width height → Fin 16) :
    stateCoeff (czxPEPS width height) σ =
      if ∃ q : TorusVertex width height → Fin 2, σ = czxPlaquettePhysical q then 1 else 0 := by
  classical
  rw [stateCoeff_czxPEPS, Finset.prod_boole]
  have hiff : (∀ v ∈ (Finset.univ : Finset (TorusVertex width height)),
        czxTopRight (σ v) = czxTopLeft (σ (v.1 + 1, v.2)) ∧
        czxTopRight (σ v) = czxBottomRight (σ (v.1, v.2 + 1)) ∧
        czxTopRight (σ v) = czxBottomLeft (σ (v.1 + 1, v.2 + 1))) ↔
      ∃ q : TorusVertex width height → Fin 2, σ = czxPlaquettePhysical q := by
    refine ⟨fun h ↦ ⟨fun p ↦ czxBottomLeft (σ p), funext fun v ↦ ?_⟩, fun ⟨q, hq⟩ v _ ↦ by
      simp [hq, czxPlaquettePhysical, czxTopLeft, czxTopRight, czxBottomRight, czxBottomLeft]⟩
    have h1 := h (v.1 - 1, v.2) (Finset.mem_univ _); have h2 := h v (Finset.mem_univ _)
    have h3 := h (v.1, v.2 - 1) (Finset.mem_univ _); simp only [sub_add_cancel] at h1 h3
    apply czxQubits.symm.injective
    change ((czxTopLeft (σ v), czxTopRight (σ v)), (czxBottomRight (σ v), czxBottomLeft (σ v))) = _
    simp only [czxPlaquettePhysical, Equiv.symm_apply_apply]
    exact Prod.ext (Prod.ext (h1.1.symm.trans h1.2.2) h2.2.2)
      (Prod.ext (h3.2.1.symm.trans h3.2.2) rfl)
  split_ifs with h1 h2 h2 <;>
    first | rfl | exact absurd (hiff.mp h1) h2 | exact absurd (hiff.mpr h2) h1

/-- Native crossing-bond assignment determined by boundary-plaquette spins `c`. -/
noncomputable def czxRegionEffectiveBoundaryConfig (R : Finset (TorusVertex width height))
    (c : {p // p ∈ czxBoundaryPlaquettes R} → Fin 2) :
    RegionBoundaryConfig (czxPEPS width height) R :=
  fun e ↦ czxPlaquetteBondConfig (czxRegionPlaquetteAssign R (fun _ ↦ 0) c) e.val

theorem czxOrientBoundaryBond_effective (R : Finset (TorusVertex width height))
    (c : {p // p ∈ czxBoundaryPlaquettes R} → Fin 2)
    (e : {e : Edge (torusGraph width height) // ManyBody.IsRegionBoundaryEdge R e}) :
    czxOrientBoundaryBond R e.val (czxRegionEffectiveBoundaryConfig R c e) =
      czxBond (c ⟨czxBoundaryTailPlaquette R e.val,
          czxBoundaryTailPlaquette_mem_czxBoundaryPlaquettes R e.property⟩,
        c ⟨czxBoundaryHeadPlaquette R e.val,
          czxBoundaryHeadPlaquette_mem_czxBoundaryPlaquettes R e.property⟩) := by
  rw [czxRegionEffectiveBoundaryConfig, czxBoundaryOrientedPlaquetteBond]
  have ht := czxBoundaryTailPlaquette_mem_czxBoundaryPlaquettes R e.property
  have hh := czxBoundaryHeadPlaquette_mem_czxBoundaryPlaquettes R e.property
  simp [czxRegionPlaquetteAssign, Finset.disjoint_right.mp (disjoint_czxInterior_czxBoundary R) ht,
    Finset.disjoint_right.mp (disjoint_czxInterior_czxBoundary R) hh, ht, hh]

theorem czxRegionEffectiveBoundaryConfig_injective (R : Finset (TorusVertex width height)) :
    Function.Injective (czxRegionEffectiveBoundaryConfig R) := by
  intro c₁ c₂ h; funext p; obtain ⟨e, he, htail⟩ := exists_boundaryEdge_tail_eq R p.property
  let eb : {e // ManyBody.IsRegionBoundaryEdge R e} := ⟨e, he⟩
  have hv := congrArg (fun x ↦ (czxBond.symm (czxOrientBoundaryBond R eb.val x)).1) (congrFun h eb)
  rw [czxOrientBoundaryBond_effective, czxOrientBoundaryBond_effective] at hv
  simp only [Equiv.symm_apply_apply] at hv
  rwa [show (⟨czxBoundaryTailPlaquette R eb.val,
    czxBoundaryTailPlaquette_mem_czxBoundaryPlaquettes R eb.property⟩ :
      {p // p ∈ czxBoundaryPlaquettes R}) = p from Subtype.ext htail] at hv

/-- Boundary-to-bulk matrix `F_R` of open-region columns indexed by `∂_plaq R → Fin 2`. -/
noncomputable def czxRegionBoundaryMatrix (R : Finset (TorusVertex width height)) :
    Matrix (RegionPhysicalConfig (d := 16) R)
      ({p // p ∈ czxBoundaryPlaquettes R} → Fin 2) ℂ :=
  fun σ c ↦ openRegionWeight (czxPEPS width height) R (czxRegionEffectiveBoundaryConfig R c) σ

/-- **Exact entrywise formula for `F_R`**: entry `(σ, c)` is `1` iff `σ` arises from `c` and some
interior-plaquette assignment `qI`, and `0` otherwise. Holds for every subset `R`. -/
theorem czxRegionBoundaryMatrix_apply_eq_ite (R : Finset (TorusVertex width height))
    (σ : RegionPhysicalConfig (d := 16) R) (c : {p // p ∈ czxBoundaryPlaquettes R} → Fin 2) :
    czxRegionBoundaryMatrix R σ c =
      if ∃ qI : {p // p ∈ czxInteriorPlaquettes R} → Fin 2,
        σ = czxRegionPlaquettePhysical R qI c then 1 else 0 := by
  classical
  let q₀ := czxRegionPlaquetteAssign R (fun _ ↦ 0) c
  rw [show czxRegionBoundaryMatrix R σ c = stateCoeff (czxPEPS width height)
      (assembleRegionσ R σ (fun v ↦ czxPlaquettePhysical q₀ v.val)) from
    (stateCoeff_czxPlaquetteComplement R q₀ σ).symm, stateCoeff_czxPEPS_eq_ite]
  suffices hiff : (∃ q : TorusVertex width height → Fin 2,
        assembleRegionσ R σ (fun v ↦ czxPlaquettePhysical q₀ v.val) = czxPlaquettePhysical q) ↔
      ∃ qI : {p // p ∈ czxInteriorPlaquettes R} → Fin 2,
        σ = czxRegionPlaquettePhysical R qI c by
    split_ifs with h1 h2 h2 <;>
      first | rfl | exact absurd (hiff.mp h1) h2 | exact absurd (hiff.mpr h2) h1
  refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun ⟨qI, hσ⟩ ↦ ?_⟩
  · have hB (p : {p // p ∈ czxBoundaryPlaquettes R}) : q p.val = c p := by
      obtain ⟨_, v, hv, hvR⟩ := (mem_czxBoundaryPlaquettes R p.val).mp p.property
      have hqp := czxPlaquettePhysical_corner_eq hv
        (by simpa [assembleRegionσ, hvR] using (congrFun hq v).symm)
      simpa [q₀, czxRegionPlaquetteAssign, Finset.disjoint_right.mp
        (disjoint_czxInterior_czxBoundary R) p.property, p.property] using hqp
    exact ⟨fun p ↦ q p.val, (funext fun v : {v // v ∈ R} ↦ by
        simpa [assembleRegionσ, v.property] using congrFun hq v.val).trans
      (czxRegionPlaquettePhysical_eq_of_eq R q _ c (fun _ ↦ rfl) hB)⟩
  · subst hσ; refine ⟨czxRegionPlaquetteAssign R qI c, funext fun v ↦ ?_⟩
    by_cases hv : v ∈ R
    · simp [assembleRegionσ, hv, czxRegionPlaquettePhysical]
    · simp only [assembleRegionσ, hv, ↓reduceDIte, q₀, czxPlaquettePhysical]
      have hc (p) (h : p = v ∨ p = (v.1 + 1, v.2) ∨ p = (v.1, v.2 + 1) ∨
          p = (v.1 + 1, v.2 + 1)) : czxRegionPlaquetteAssign R (fun _ ↦ 0) c p =
          czxRegionPlaquetteAssign R qI c p := by
        have hnotI : p ∉ czxInteriorPlaquettes R := fun hI ↦
          hv ((mem_czxInteriorPlaquettes R p).mp hI ((mem_czxPlaquetteCorners_iff p v).mpr h))
        simp [czxRegionPlaquetteAssign, hnotI]
      rw [hc _ (by simp), hc _ (by simp), hc _ (by simp), hc _ (by simp)]

/-! ### Exact Gram normalization, isometry `V_R`, and orthogonal projector `P_R` -/

private theorem inv_sqrt_two_pow_mul_self (n : ℕ) :
    ((Real.sqrt ((2 : ℝ) ^ n) : ℂ)⁻¹) * ((Real.sqrt ((2 : ℝ) ^ n) : ℂ)⁻¹) =
      ((2 : ℂ) ^ n)⁻¹ := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le, Complex.ofReal_pow]; norm_num

/-- **Exact Gram identity for arbitrary regions:** `F_Rᴴ * F_R = 2 ^ |I_R| • 1`. -/
theorem czxRegionBoundaryMatrix_conjTranspose_mul_self (R : Finset (TorusVertex width height)) :
    (czxRegionBoundaryMatrix R)ᴴ * czxRegionBoundaryMatrix R =
      ((2 : ℂ) ^ (czxInteriorPlaquettes R).card) • 1 := by
  classical
  ext c₁ c₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hc : c₁ = c₂
  · subst hc; simp only [↓reduceIte]
    have hterm (σ) : star (czxRegionBoundaryMatrix R σ c₁) * czxRegionBoundaryMatrix R σ c₁ =
        if ∃ qI, σ = czxRegionPlaquettePhysical R qI c₁ then (1 : ℂ) else 0 := by
      rw [czxRegionBoundaryMatrix_apply_eq_ite]; split_ifs <;> simp
    simp_rw [hterm, Finset.sum_boole]
    rw [show (Finset.univ.filter fun σ : RegionPhysicalConfig (d := 16) R ↦
          ∃ qI, σ = czxRegionPlaquettePhysical R qI c₁) =
        Finset.univ.image (fun qI ↦ czxRegionPlaquettePhysical R qI c₁) from by
          ext σ; simp [eq_comm],
      Finset.card_image_of_injective _ (fun _ _ h ↦ (czxRegionPlaquettePhysical_injective R h).1),
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]; norm_cast
  · simp only [hc, ↓reduceIte]
    exact Finset.sum_eq_zero fun σ _ ↦ openRegionWeight_czxPEPS_disjoint R _ _
      (fun h ↦ hc (czxRegionEffectiveBoundaryConfig_injective R h)) σ

/-- Isometric bulk-boundary map `V_R = 2 ^ (-|I_R| / 2) • F_R` for any region `R`. -/
noncomputable def czxRegionBoundaryIsometry (R : Finset (TorusVertex width height)) :=
  ((Real.sqrt ((2 : ℝ) ^ (czxInteriorPlaquettes R).card) : ℂ)⁻¹) •
    czxRegionBoundaryMatrix R

/-- **Exact isometry property:** `V_Rᴴ * V_R = 1` for every subset `R` of the torus. -/
theorem czxRegionBoundaryIsometry_conjTranspose_mul_self (R : Finset (TorusVertex width height)) :
    (czxRegionBoundaryIsometry R)ᴴ * czxRegionBoundaryIsometry R = 1 := by
  rw [czxRegionBoundaryIsometry, Matrix.conjTranspose_smul, star_inv₀, Complex.star_def,
    Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_sqrt_two_pow_mul_self,
    czxRegionBoundaryMatrix_conjTranspose_mul_self, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0)), one_smul]

/-- Orthogonal projector `P_R = V_R * V_Rᴴ = 2 ^ (-|I_R|) • (F_R * F_Rᴴ)` onto `im F_R`. -/
noncomputable def czxRegionSupportProjector (R : Finset (TorusVertex width height)) :=
  czxRegionBoundaryIsometry R * (czxRegionBoundaryIsometry R)ᴴ

theorem czxRegionSupportProjector_eq_smul (R : Finset (TorusVertex width height)) :
    czxRegionSupportProjector R = ((2 : ℂ) ^ (czxInteriorPlaquettes R).card)⁻¹ •
      (czxRegionBoundaryMatrix R * (czxRegionBoundaryMatrix R)ᴴ) := by
  rw [czxRegionSupportProjector, czxRegionBoundaryIsometry, Matrix.conjTranspose_smul, star_inv₀,
    Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    inv_sqrt_two_pow_mul_self]
theorem czxRegionSupportProjector_mul_self (R : Finset (TorusVertex width height)) :
    czxRegionSupportProjector R * czxRegionSupportProjector R = czxRegionSupportProjector R := by
  rw [czxRegionSupportProjector, Matrix.mul_assoc,
    ← Matrix.mul_assoc (czxRegionBoundaryIsometry R)ᴴ,
    czxRegionBoundaryIsometry_conjTranspose_mul_self, Matrix.one_mul]
theorem czxRegionSupportProjector_isStarProjection (R : Finset (TorusVertex width height)) :
    IsStarProjection (czxRegionSupportProjector R) :=
  isStarProjection_iff'.mpr ⟨czxRegionSupportProjector_mul_self R,
    by simp [czxRegionSupportProjector, Matrix.star_eq_conjTranspose]⟩
theorem range_czxRegionSupportProjector (R : Finset (TorusVertex width height)) :
    (Matrix.mulVecLin (czxRegionSupportProjector R)).range =
      (Matrix.mulVecLin (czxRegionBoundaryMatrix R)).range := by
  classical
  have h1 : (Matrix.mulVecLin (czxRegionSupportProjector R)).range =
      (Matrix.mulVecLin (czxRegionBoundaryIsometry R)).range :=
    Submodule.eq_of_le_of_finrank_eq
      (by rw [czxRegionSupportProjector, Matrix.mulVecLin_mul]
          exact LinearMap.range_comp_le_range _ _)
      (by rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin,
            czxRegionSupportProjector, Matrix.rank_self_mul_conjTranspose])
  rw [h1, show Matrix.mulVecLin (czxRegionBoundaryIsometry R) =
      ((Real.sqrt ((2 : ℝ) ^ (czxInteriorPlaquettes R).card) : ℂ)⁻¹) •
        Matrix.mulVecLin (czxRegionBoundaryMatrix R) from
      LinearMap.ext fun x ↦ Matrix.smul_mulVec _ _ x,
    LinearMap.range_smul _ _ (inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)))]
theorem trace_czxRegionSupportProjector (R : Finset (TorusVertex width height)) :
    (czxRegionSupportProjector R).trace = (2 : ℂ) ^ (czxBoundaryPlaquettes R).card := by
  rw [czxRegionSupportProjector, Matrix.trace_mul_comm,
    czxRegionBoundaryIsometry_conjTranspose_mul_self, Matrix.trace_one,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]; norm_cast
theorem rank_czxRegionSupportProjector (R : Finset (TorusVertex width height)) :
    (czxRegionSupportProjector R).rank = 2 ^ (czxBoundaryPlaquettes R).card := by
  rw [czxRegionSupportProjector, Matrix.rank_self_mul_conjTranspose,
    ← Matrix.rank_conjTranspose_mul_self, czxRegionBoundaryIsometry_conjTranspose_mul_self,
    Matrix.rank_one, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]

/-! ### Exact reduced density matrix, flat spectrum, and entanglement entropies -/

/-- Exact boundary-spin factorization of the closed CZX state across any bipartition `R | Rᶜ`. -/
theorem stateCoeff_assemble_eq_czxRegionBoundaryMatrix_mul
    (R : Finset (TorusVertex width height)) (σ : RegionPhysicalConfig (d := 16) R)
    (τ : RegionPhysicalConfig (d := 16) (Finset.univ \ R)) :
    stateCoeff (czxPEPS width height) (assembleRegionσ R σ τ) =
      ∑ c : {p // p ∈ czxBoundaryPlaquettes R} → Fin 2, czxRegionBoundaryMatrix R σ c *
        star (czxRegionBoundaryMatrix (Finset.univ \ R) τ
          (fun p ↦ c ⟨p.val, (czxBoundaryPlaquettes_sdiff R) ▸ p.property⟩)) := by
  classical
  rw [stateCoeff_czxPEPS_eq_ite]
  by_cases hex : ∃ q : TorusVertex width height → Fin 2,
      assembleRegionσ R σ τ = czxPlaquettePhysical q
  · rw [ite_eq_left hex]; obtain ⟨q, hq⟩ := hex
    let c₀ : {p // p ∈ czxBoundaryPlaquettes R} → Fin 2 := fun p ↦ q p.val
    have hσ : σ = czxRegionPlaquettePhysical R (fun p ↦ q p.val) c₀ :=
      (funext fun v ↦ by simpa [assembleRegionσ, v.property] using congrFun hq v.val).trans
        (czxRegionPlaquettePhysical_eq_of_eq R q _ c₀ (fun _ ↦ rfl) (fun _ ↦ rfl))
    have hτ : τ = czxRegionPlaquettePhysical (Finset.univ \ R) (fun p ↦ q p.val)
        (fun p ↦ c₀ ⟨p.val, (czxBoundaryPlaquettes_sdiff R) ▸ p.property⟩) :=
      (funext fun v ↦ by
        simpa [assembleRegionσ, (Finset.mem_sdiff.mp v.property).2] using congrFun hq v.val).trans
        (czxRegionPlaquettePhysical_eq_of_eq _ q _ _ (fun _ ↦ rfl) (fun _ ↦ rfl))
    rw [Finset.sum_eq_single c₀ (fun c _ hc ↦ by
        rw [czxRegionBoundaryMatrix_apply_eq_ite]; split_ifs with h1
        · exact absurd (czxRegionPlaquettePhysical_injective R (h1.choose_spec.symm.trans hσ)).2 hc
        · simp) (by simp),
      czxRegionBoundaryMatrix_apply_eq_ite, czxRegionBoundaryMatrix_apply_eq_ite,
      ite_eq_left ⟨fun p ↦ q p.val, hσ⟩, ite_eq_left ⟨fun p ↦ q p.val, hτ⟩]; simp
  · rw [ite_eq_right hex]; symm; refine Finset.sum_eq_zero fun c _ ↦ ?_
    rw [czxRegionBoundaryMatrix_apply_eq_ite, czxRegionBoundaryMatrix_apply_eq_ite]
    split_ifs with h1 h2
    · exfalso; obtain ⟨qI, hσ⟩ := h1; obtain ⟨qE, hτ⟩ := h2
      let q : TorusVertex width height → Fin 2 := fun p ↦
        if hIp : p ∈ czxInteriorPlaquettes R then qI ⟨p, hIp⟩
        else if hBp : p ∈ czxBoundaryPlaquettes R then c ⟨p, hBp⟩
        else if hEp : p ∈ czxInteriorPlaquettes (Finset.univ \ R) then qE ⟨p, hEp⟩ else 0
      have hqR := (czxRegionPlaquettePhysical_eq_of_eq R q qI c (fun p ↦ by simp [q, p.property])
        (fun p ↦ by
          simp [q, Finset.disjoint_right.mp (disjoint_czxInterior_czxBoundary R) p.property,
            p.property])).trans hσ.symm
      have hqS := (czxRegionPlaquettePhysical_eq_of_eq (Finset.univ \ R) q qE
        (fun p ↦ c ⟨p.val, (czxBoundaryPlaquettes_sdiff R) ▸ p.property⟩)
        (fun p ↦ by
          have hpnotT := Finset.disjoint_right.mp (disjoint_czxTouched_czxExterior R)
            (by simpa [czxInteriorPlaquettes_sdiff] using p.property)
          rw [czxTouchedPlaquettes_eq_union, Finset.mem_union, not_or] at hpnotT
          simp [q, hpnotT.1, hpnotT.2, p.property])
        (fun p ↦ by
          have hpB : p.val ∈ czxBoundaryPlaquettes R := (czxBoundaryPlaquettes_sdiff R) ▸ p.property
          simp [q, Finset.disjoint_right.mp (disjoint_czxInterior_czxBoundary R) hpB, hpB])).trans
        hτ.symm
      refine hex ⟨q, funext fun v ↦ ?_⟩
      by_cases hv : v ∈ R
      · simpa [assembleRegionσ, hv] using (congrFun hqR ⟨v, hv⟩).symm
      · simpa [assembleRegionσ, hv] using
          (congrFun hqS ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩).symm
    · simp only [star_zero, mul_zero]
    · simp only [zero_mul]
    · simp only [zero_mul]

/-- **Exact unnormalized reduced density formula:** `ρ_R = 2 ^ |E_R| • (F_R * F_Rᴴ)`. -/
theorem regionReducedDensity_czxPEPS_eq (R : Finset (TorusVertex width height)) :
    regionReducedDensity (czxPEPS width height) R =
      ((2 : ℂ) ^ (czxExteriorPlaquettes R).card) •
        (czxRegionBoundaryMatrix R * (czxRegionBoundaryMatrix R)ᴴ) := by
  classical
  let eB : ({p // p ∈ czxBoundaryPlaquettes (Finset.univ \ R)} → Fin 2) ≃
      ({p // p ∈ czxBoundaryPlaquettes R} → Fin 2) := Equiv.arrowCongr
    (Equiv.subtypeEquivRight fun _ ↦ by rw [czxBoundaryPlaquettes_sdiff R]) (Equiv.refl _)
  let G := (czxRegionBoundaryMatrix (Finset.univ \ R)).submatrix id eB.symm
  have hG : Gᴴ * G = ((2 : ℂ) ^ (czxExteriorPlaquettes R).card) • 1 := by
    ext c₁ c₂
    have h := congrFun (congrFun (czxRegionBoundaryMatrix_conjTranspose_mul_self (Finset.univ \ R))
      (eB.symm c₁)) (eB.symm c₂)
    rw [czxInteriorPlaquettes_sdiff] at h
    simpa [G, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
      Matrix.one_apply, eB.symm.injective.eq_iff] using h
  let M : Matrix (RegionPhysicalConfig (d := 16) R)
      (RegionPhysicalConfig (d := 16) (Finset.univ \ R)) ℂ :=
    fun σ τ ↦ stateCoeff (czxPEPS width height) (assembleRegionσ R σ τ)
  have hM : M = czxRegionBoundaryMatrix R * Gᴴ := by
    ext σ τ; dsimp only [M]
    rw [Matrix.mul_apply, stateCoeff_assemble_eq_czxRegionBoundaryMatrix_mul]
    exact Finset.sum_congr rfl fun c _ ↦ by
      simp only [G, eB, Matrix.conjTranspose_apply, Matrix.submatrix_apply]; rfl
  rw [regionReducedDensity_eq_mul_conjTranspose]; change M * Mᴴ = _
  rw [hM, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc Gᴴ, hG, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul]

/-- The unnormalized reduced density on any region `R` has trace `2 ^ (width * height)`. -/
theorem trace_regionReducedDensity_czxPEPS (R : Finset (TorusVertex width height)) :
    (regionReducedDensity (czxPEPS width height) R).trace = (2 : ℂ) ^ (width * height) := by
  rw [regionReducedDensity_czxPEPS_eq, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm,
    czxRegionBoundaryMatrix_conjTranspose_mul_self, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, smul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat, ← pow_add, ← pow_add]
  congr 1; have := card_czxPlaquettes_partition R; omega

theorem trace_regionReducedDensity_czxPEPS_ne_zero (R : Finset (TorusVertex width height)) :
    (regionReducedDensity (czxPEPS width height) R).trace ≠ 0 := by
  rw [trace_regionReducedDensity_czxPEPS]; exact pow_ne_zero _ (by norm_num)

/-- Trace-normalized reduced density matrix of the CZX PEPS on an arbitrary region `R`. -/
noncomputable def czxNormalizedRegionReducedDensity (R : Finset (TorusVertex width height)) :=
  (regionReducedDensity (czxPEPS width height) R).trace⁻¹ •
    regionReducedDensity (czxPEPS width height) R

/-- **Exact projector formula for `ρ_R^norm`**: `ρ_R^norm = 2 ^ (-|∂_plaq R|) • P_R`. -/
theorem czxNormalizedRegionReducedDensity_eq_smul_projector
    (R : Finset (TorusVertex width height)) :
    czxNormalizedRegionReducedDensity R =
      ((2 : ℂ) ^ (czxBoundaryPlaquettes R).card)⁻¹ • czxRegionSupportProjector R := by
  rw [czxNormalizedRegionReducedDensity, trace_regionReducedDensity_czxPEPS,
    regionReducedDensity_czxPEPS_eq, czxRegionSupportProjector_eq_smul, smul_smul, smul_smul]
  congr 1; have hpart := card_czxPlaquettes_partition R
  rw [show (2 : ℂ) ^ (width * height) = (2 : ℂ) ^ (czxExteriorPlaquettes R).card *
      ((2 : ℂ) ^ (czxBoundaryPlaquettes R).card * (2 : ℂ) ^ (czxInteriorPlaquettes R).card) from by
    rw [← pow_add, ← pow_add]; congr 1; omega]
  field_simp [pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0)]

/-- **Exact boundary-map formula:** `ρ_R^norm = 2 ^ (-(|I_R| + |∂_plaq R|)) • (F_R * F_Rᴴ)`. -/
theorem czxNormalizedRegionReducedDensity_eq_smul_boundaryMatrix
    (R : Finset (TorusVertex width height)) :
    czxNormalizedRegionReducedDensity R =
      ((2 : ℂ) ^ ((czxInteriorPlaquettes R).card + (czxBoundaryPlaquettes R).card))⁻¹ •
        (czxRegionBoundaryMatrix R * (czxRegionBoundaryMatrix R)ᴴ) := by
  rw [czxNormalizedRegionReducedDensity_eq_smul_projector, czxRegionSupportProjector_eq_smul,
    smul_smul, pow_add, mul_inv, mul_comm]

theorem czxNormalizedRegionReducedDensity_posSemidef (R : Finset (TorusVertex width height)) :
    (czxNormalizedRegionReducedDensity R).PosSemidef := by
  let s : ℂ := ((Real.sqrt ((2 : ℝ) ^ (czxBoundaryPlaquettes R).card) : ℂ)⁻¹)
  rw [show czxNormalizedRegionReducedDensity R =
      (s • czxRegionBoundaryIsometry R) * (s • czxRegionBoundaryIsometry R)ᴴ from by
    rw [czxNormalizedRegionReducedDensity_eq_smul_projector, czxRegionSupportProjector,
      Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp only [s, star_inv₀, Complex.star_def, Complex.conj_ofReal, inv_sqrt_two_pow_mul_self]]
  exact Matrix.posSemidef_self_mul_conjTranspose _
theorem trace_czxNormalizedRegionReducedDensity (R : Finset (TorusVertex width height)) :
    (czxNormalizedRegionReducedDensity R).trace = 1 := by
  rw [czxNormalizedRegionReducedDensity, Matrix.trace_smul, smul_eq_mul,
    inv_mul_cancel₀ (trace_regionReducedDensity_czxPEPS_ne_zero R)]
/-- **Flat-spectrum quadratic identity:** `(ρ_R^norm)^2 = 2 ^ (-|∂_plaq R|) • ρ_R^norm`. -/
theorem czxNormalizedRegionReducedDensity_mul_self (R : Finset (TorusVertex width height)) :
    czxNormalizedRegionReducedDensity R * czxNormalizedRegionReducedDensity R =
      ((2 : ℂ) ^ (czxBoundaryPlaquettes R).card)⁻¹ •
        czxNormalizedRegionReducedDensity R := by
  simp only [czxNormalizedRegionReducedDensity_eq_smul_projector, Matrix.smul_mul, Matrix.mul_smul,
    czxRegionSupportProjector_mul_self, smul_smul]
theorem range_czxNormalizedRegionReducedDensity (R : Finset (TorusVertex width height)) :
    (Matrix.mulVecLin (czxNormalizedRegionReducedDensity R)).range =
      (Matrix.mulVecLin (czxRegionBoundaryMatrix R)).range := by
  rw [show Matrix.mulVecLin (czxNormalizedRegionReducedDensity R) =
      ((2 : ℂ) ^ (czxBoundaryPlaquettes R).card)⁻¹ •
        Matrix.mulVecLin (czxRegionSupportProjector R) from LinearMap.ext fun x ↦ by
      rw [czxNormalizedRegionReducedDensity_eq_smul_projector]; exact Matrix.smul_mulVec _ _ x,
    LinearMap.range_smul _ _ (inv_ne_zero (pow_ne_zero _ (by norm_num))),
    range_czxRegionSupportProjector]
theorem rank_czxNormalizedRegionReducedDensity (R : Finset (TorusVertex width height)) :
    (czxNormalizedRegionReducedDensity R).rank = 2 ^ (czxBoundaryPlaquettes R).card := by
  rw [czxNormalizedRegionReducedDensity_eq_smul_projector, Matrix.rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero (pow_ne_zero _ (by norm_num)))),
    rank_czxRegionSupportProjector]

/-- **Flat entanglement spectrum:** every eigenvalue is `0` or `2 ^ (-|∂_plaq R|)`. -/
theorem eigenvalues_czxNormalizedRegionReducedDensity (R : Finset (TorusVertex width height))
    (i : RegionPhysicalConfig (d := 16) R) :
    (czxNormalizedRegionReducedDensity_posSemidef R).isHermitian.eigenvalues i = 0 ∨
      (czxNormalizedRegionReducedDensity_posSemidef R).isHermitian.eigenvalues i =
        ((2 : ℝ) ^ (czxBoundaryPlaquettes R).card)⁻¹ :=
  (czxNormalizedRegionReducedDensity_posSemidef R).isHermitian
    |>.eigenvalues_eq_zero_or_inv_of_mul_self_eq_inv_smul
      (by simpa only [Complex.ofReal_pow, Complex.ofReal_ofNat] using
        czxNormalizedRegionReducedDensity_mul_self R) i

/-- **Exact nonzero eigenvalue multiplicity:** `2 ^ (-|∂_plaq R|)` has multiplicity
`2 ^ |∂_plaq R|`. -/
theorem card_eigenvalues_czxNormalizedRegionReducedDensity_eq_inv
    (R : Finset (TorusVertex width height)) :
    (Finset.univ.filter fun i : RegionPhysicalConfig (d := 16) R ↦
        (czxNormalizedRegionReducedDensity_posSemidef R).isHermitian.eigenvalues i =
          ((2 : ℝ) ^ (czxBoundaryPlaquettes R).card)⁻¹).card =
      2 ^ (czxBoundaryPlaquettes R).card := by
  classical
  have hne : ((2 : ℝ) ^ (czxBoundaryPlaquettes R).card)⁻¹ ≠ 0 := by positivity
  rw [show (Finset.univ.filter fun i : RegionPhysicalConfig (d := 16) R ↦
        (czxNormalizedRegionReducedDensity_posSemidef R).isHermitian.eigenvalues i =
          ((2 : ℝ) ^ (czxBoundaryPlaquettes R).card)⁻¹) =
      Finset.univ.filter fun i : RegionPhysicalConfig (d := 16) R ↦
        (czxNormalizedRegionReducedDensity_posSemidef R).isHermitian.eigenvalues i ≠ 0 from by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases eigenvalues_czxNormalizedRegionReducedDensity R i with h | h <;>
        simp [h, hne, hne.symm], ← Fintype.card_subtype,
    ← (czxNormalizedRegionReducedDensity_posSemidef R).isHermitian.rank_eq_card_non_zero_eigs,
    rank_czxNormalizedRegionReducedDensity]

/-- **Exact Rényi-`α` entanglement entropy (`α ≥ 0`):** `S_α(ρ_R^norm) = |∂_plaq R| * log 2`. -/
theorem renyiEntropy_czxNormalizedRegionReducedDensity (R : Finset (TorusVertex width height))
    {α : ℝ} (hα : 0 ≤ α) :
    renyiEntropy (czxNormalizedRegionReducedDensity R)
        (czxNormalizedRegionReducedDensity_posSemidef R).isHermitian α =
      ((czxBoundaryPlaquettes R).card : ℝ) * Real.log 2 := by
  rw [renyiEntropy_of_mul_self_eq_inv_smul_of_rank (r := (2 : ℝ) ^ (czxBoundaryPlaquettes R).card)
      (czxNormalizedRegionReducedDensity_posSemidef R)
      (trace_czxNormalizedRegionReducedDensity R) (by positivity) hα
      (by simpa only [Complex.ofReal_pow, Complex.ofReal_ofNat] using
        czxNormalizedRegionReducedDensity_mul_self R)
      (by rw [rank_czxNormalizedRegionReducedDensity]; norm_cast), Real.log_pow]

/-- **Exact von Neumann entanglement entropy:** `S(ρ_R^norm) = |∂_plaq R| * log 2`. -/
theorem vonNeumannEntropy_czxNormalizedRegionReducedDensity
    (R : Finset (TorusVertex width height)) :
    vonNeumannEntropy (czxNormalizedRegionReducedDensity R)
        (czxNormalizedRegionReducedDensity_posSemidef R).isHermitian =
      ((czxBoundaryPlaquettes R).card : ℝ) * Real.log 2 := by
  simpa [renyiEntropy] using renyiEntropy_czxNormalizedRegionReducedDensity R zero_le_one

/-! ### Arbitrary-region on-site CZX symmetry intertwiner -/

/-- Flip every boundary-plaquette spin of `R`. -/
def czxRegionEffectiveSymmetryFlip (R : Finset (TorusVertex width height)) :
    Equiv.Perm ({p // p ∈ czxBoundaryPlaquettes R} → Fin 2) :=
  Equiv.piCongrRight fun _ ↦ Fin.revPerm

/-- Product of controlled-`Z` phases over all crossing edges of `R`. -/
noncomputable def czxRegionEffectiveSymmetryPhase (R : Finset (TorusVertex width height))
    (c : {p // p ∈ czxBoundaryPlaquettes R} → Fin 2) : ℂ :=
  czxRegionBoundaryPhase R (czxRegionEffectiveBoundaryConfig R c)

/-- Unitary effective boundary symmetry on the `|∂_plaq R|` boundary plaquette spins of `R`. -/
noncomputable def czxRegionEffectiveSymmetry (R : Finset (TorusVertex width height)) :=
  Matrix.monomial (czxRegionEffectiveSymmetryFlip R) (czxRegionEffectiveSymmetryPhase R)

theorem czxRegionEffectiveSymmetryPhase_eq_prod (R : Finset (TorusVertex width height))
    (c : {p // p ∈ czxBoundaryPlaquettes R} → Fin 2) :
    czxRegionEffectiveSymmetryPhase R c =
      ∏ e : {e : Edge (torusGraph width height) // ManyBody.IsRegionBoundaryEdge R e},
        czxLegPhase (czxBond (c ⟨czxBoundaryTailPlaquette R e.val,
            czxBoundaryTailPlaquette_mem_czxBoundaryPlaquettes R e.property⟩,
          c ⟨czxBoundaryHeadPlaquette R e.val,
            czxBoundaryHeadPlaquette_mem_czxBoundaryPlaquettes R e.property⟩)) := by
  classical
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [← czxOrientBoundaryBond_effective, czxOrientBoundaryBond]; split_ifs
  · exact (czxLegPhase_swap _).symm
  · rfl

private theorem czxRegionBoundaryFlip_effective (R : Finset (TorusVertex width height))
    (c : {p // p ∈ czxBoundaryPlaquettes R} → Fin 2) :
    czxRegionBoundaryFlip R (czxRegionEffectiveBoundaryConfig R c) =
      czxRegionEffectiveBoundaryConfig R (czxRegionEffectiveSymmetryFlip R c) := by
  funext e; apply (czxOrientBoundaryBond R e.val).injective
  have hcomm : czxOrientBoundaryBond R e.val (czxLegFlip (czxRegionEffectiveBoundaryConfig R c e)) =
      czxLegFlip (czxOrientBoundaryBond R e.val (czxRegionEffectiveBoundaryConfig R c e)) := by
    rw [czxOrientBoundaryBond]; split_ifs
    · exact (czxLegFlip_swap _).symm
    · rfl
  change czxOrientBoundaryBond R e.val (czxLegFlip (czxRegionEffectiveBoundaryConfig R c e)) = _
  rw [hcomm, czxOrientBoundaryBond_effective, czxOrientBoundaryBond_effective, czxLegFlip_czxBond]
  rfl

/-- The arbitrary-region effective boundary symmetry is unitary. -/
theorem czxRegionEffectiveSymmetry_mul_conjTranspose (R : Finset (TorusVertex width height)) :
    czxRegionEffectiveSymmetry R * (czxRegionEffectiveSymmetry R)ᴴ = 1 := by
  classical
  ext c₁ c₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, czxRegionEffectiveSymmetry,
    Matrix.monomial_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single ((czxRegionEffectiveSymmetryFlip R).symm c₁)
    (fun c _ hne ↦ by simp [show c₁ ≠ czxRegionEffectiveSymmetryFlip R c from
      fun h ↦ hne ((Equiv.symm_apply_eq _).mpr h).symm]) (by simp)]
  by_cases hc : c₁ = c₂
  · subst hc; simp only [Equiv.apply_symm_apply, ↓reduceIte, czxRegionEffectiveSymmetryPhase,
      czxRegionBoundaryPhase]
    rw [star_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun _ _ ↦ by
      simp only [czxLegPhase, star_pow, star_neg, star_one]; rw [← pow_add, ← two_mul, pow_mul]
      norm_num
  · simp [Equiv.apply_symm_apply, hc, Ne.symm hc]

/-- **Arbitrary-region symmetry intertwining:** `U_R * F_R = F_R * U_{∂R}^eff`. -/
theorem regionPhysicalProductMatrix_czxRegionBoundaryMatrix_intertwines
    (R : Finset (TorusVertex width height)) :
    regionPhysicalProductMatrix R (fun _ ↦ czxOnSite) * czxRegionBoundaryMatrix R =
      czxRegionBoundaryMatrix R * czxRegionEffectiveSymmetry R := by
  classical
  ext σ c
  have hphys := congrFun (regionPhysicalMap_czxOnSite_openRegionWeight R
    (czxRegionEffectiveBoundaryConfig R c)) σ
  rw [czxRegionBoundaryFlip_effective] at hphys
  simpa [regionPhysicalMap_apply, regionPhysicalProductMatrix, Matrix.mul_apply,
    czxRegionBoundaryMatrix, czxRegionEffectiveSymmetry, czxRegionEffectiveSymmetryPhase,
    Matrix.monomial_apply, mul_ite, mul_comm, -Finset.univ_eq_empty, -forall_const] using hphys

/-- **Arbitrary-region symmetry intertwining on `V_R`:** `U_R * V_R = V_R * U_{∂R}^eff`. -/
theorem regionPhysicalProductMatrix_czxRegionBoundaryIsometry_intertwines
    (R : Finset (TorusVertex width height)) :
    regionPhysicalProductMatrix R (fun _ ↦ czxOnSite) * czxRegionBoundaryIsometry R =
      czxRegionBoundaryIsometry R * czxRegionEffectiveSymmetry R := by
  rw [czxRegionBoundaryIsometry, Matrix.mul_smul, Matrix.smul_mul,
    regionPhysicalProductMatrix_czxRegionBoundaryMatrix_intertwines]
/-- **Exact boundary projection of `U_R`:** `V_Rᴴ * U_R * V_R = U_{∂R}^eff`. -/
theorem czxRegionBoundaryIsometry_conjTranspose_mul_onSite_mul
    (R : Finset (TorusVertex width height)) :
    (czxRegionBoundaryIsometry R)ᴴ * regionPhysicalProductMatrix R (fun _ ↦ czxOnSite) *
        czxRegionBoundaryIsometry R = czxRegionEffectiveSymmetry R := by
  rw [Matrix.mul_assoc, regionPhysicalProductMatrix_czxRegionBoundaryIsometry_intertwines,
    ← Matrix.mul_assoc, czxRegionBoundaryIsometry_conjTranspose_mul_self, Matrix.one_mul]
/-- Regional CZX invariance of `ρ_R^norm`: `U_R * ρ_R^norm * U_Rᴴ = ρ_R^norm`. -/
theorem regionPhysicalProductMatrix_conj_czxNormalizedRegionReducedDensity
    (R : Finset (TorusVertex width height)) :
    regionPhysicalProductMatrix R (fun _ ↦ czxOnSite) * czxNormalizedRegionReducedDensity R *
        (regionPhysicalProductMatrix R (fun _ ↦ czxOnSite))ᴴ =
      czxNormalizedRegionReducedDensity R := by
  rw [czxNormalizedRegionReducedDensity_eq_smul_projector, Matrix.mul_smul, Matrix.smul_mul]
  congr 1; rw [czxRegionSupportProjector, ← Matrix.mul_assoc,
    regionPhysicalProductMatrix_czxRegionBoundaryIsometry_intertwines, Matrix.mul_assoc,
    Matrix.mul_assoc, ← Matrix.conjTranspose_mul,
    regionPhysicalProductMatrix_czxRegionBoundaryIsometry_intertwines, Matrix.conjTranspose_mul,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (czxRegionBoundaryIsometry R),
    czxRegionEffectiveSymmetry_mul_conjTranspose, Matrix.mul_one]
theorem range_czxNormalizedRegionReducedDensity_le_openRegionMap
    (R : Finset (TorusVertex width height)) :
    (Matrix.mulVecLin (czxNormalizedRegionReducedDensity R)).range ≤
      (openRegionMap (czxPEPS width height) R).range := by
  rw [czxNormalizedRegionReducedDensity,
    show Matrix.mulVecLin ((regionReducedDensity (czxPEPS width height) R).trace⁻¹ •
          regionReducedDensity (czxPEPS width height) R) =
        (regionReducedDensity (czxPEPS width height) R).trace⁻¹ •
          Matrix.mulVecLin (regionReducedDensity (czxPEPS width height) R) from
      LinearMap.ext fun x ↦ Matrix.smul_mulVec _ _ x,
    LinearMap.range_smul _ _ (inv_ne_zero (trace_regionReducedDensity_czxPEPS_ne_zero R))]
  exact range_regionReducedDensity_le _ _

/-- **Non-checkerboard open-region support theorem:** if `R` has no checkerboard plaquette, then
`(openRegionMap (czxPEPS width height) R).range = im F_R = ran ρ_R^norm`. -/
theorem range_openRegionMap_eq_range_czxRegionBoundaryMatrix_of_noCheckerboard
    (R : Finset (TorusVertex width height)) (hnc : ∀ p, ¬ IsCheckerboardPlaquette R p) :
    (openRegionMap (czxPEPS width height) R).range =
      (Matrix.mulVecLin (czxRegionBoundaryMatrix R)).range := by
  classical
  refine le_antisymm ?_ (range_czxNormalizedRegionReducedDensity R ▸
    range_czxNormalizedRegionReducedDensity_le_openRegionMap R)
  rw [← regionGroundSpace, regionGroundSpace_le_iff]; intro μ
  by_cases hzero : openRegionWeight (czxPEPS width height) R μ = 0
  · rw [hzero]; exact Submodule.zero_mem _
  · obtain ⟨σ, hσ⟩ := Function.ne_iff.mp hzero; rw [openRegionWeight_czxPEPS] at hσ
    obtain ⟨η, hημ, hηw⟩ : ∃ η : RegionIncidentConfig (czxPEPS width height) R,
        regionIncidentBoundaryLabel (czxPEPS width height) R η = μ ∧
          regionIncidentWeight (czxPEPS width height) R η σ ≠ 0 := by
      by_contra hc; exact hσ (ite_eq_right hc)
    let ζ : Edge (torusGraph width height) → Fin 4 :=
      fun e ↦ if he : ManyBody.IsRegionIncidentEdge R e then η ⟨e, he⟩ else 0
    let σext : TorusVertex width height → Fin 16 := fun v ↦ if hv : v ∈ R then σ ⟨v, hv⟩ else 0
    have hcomp : ∀ v ∈ R, (czxPEPS width height).component v (fun e ↦ ζ e.val) (σext v) ≠ 0 :=
      fun v hv ↦ by
        have hζ : (fun e : IncidentEdge (torusGraph width height) v ↦ ζ e.val) =
            fun e ↦ η ⟨e.val, isRegionIncidentEdge_of_regionVertex R ⟨v, hv⟩ e⟩ :=
          funext fun e ↦ dite_eq_left (isRegionIncidentEdge_of_regionVertex R ⟨v, hv⟩ e)
        simpa [σext, hv, hζ] using (Finset.prod_ne_zero_iff.mp hηw) ⟨v, hv⟩ (Finset.mem_univ _)
    have hζμ : ∀ e : {e // ManyBody.IsRegionBoundaryEdge R e}, ζ e.val = μ e := fun e ↦
      (dite_eq_left (ManyBody.isRegionBoundaryEdge_touches R e.property)).trans (congrFun hημ e)
    let c : {p // p ∈ czxBoundaryPlaquettes R} → Fin 2 := fun p ↦
      let h := exists_boundaryEdge_tail_eq R p.property
      (czxBond.symm (czxOrientBoundaryBond R h.choose (μ ⟨h.choose, h.choose_spec.1⟩))).1
    have hμ_eq : μ = czxRegionEffectiveBoundaryConfig R c := by
      funext e; apply (czxOrientBoundaryBond R e.val).injective
      rw [czxOrientBoundaryBond_effective,
        ← Equiv.apply_symm_apply czxBond (czxOrientBoundaryBond R e.val (μ e))]
      apply congrArg czxBond; apply Prod.ext
      · have ht := czxBoundaryTailPlaquette_mem_czxBoundaryPlaquettes R e.property
        obtain ⟨eIn, heIn, htIn⟩ := exists_boundaryEdge_tail_eq (Finset.univ \ R)
          ((czxBoundaryPlaquettes_sdiff R).symm ▸ ht)
        have hnc_t := not_or.mp (hnc (czxBoundaryTailPlaquette R e.val))
        have hexT := exists_boundaryEdge_tail_eq R ht
        have hq1 := czx_plaquette_qubit_eq_of_not_checkerboard R ζ σext hcomp _ hnc_t.1 hnc_t.2
          eIn e.val ((isRegionBoundaryEdge_sdiff_iff R eIn).mp heIn) e.property
          ((czxBoundaryHeadPlaquette_eq_tail_sdiff R eIn).trans htIn) rfl
        have hq2 := czx_plaquette_qubit_eq_of_not_checkerboard R ζ σext hcomp _ hnc_t.1 hnc_t.2
          eIn hexT.choose ((isRegionBoundaryEdge_sdiff_iff R eIn).mp heIn) hexT.choose_spec.1
          ((czxBoundaryHeadPlaquette_eq_tail_sdiff R eIn).trans htIn) hexT.choose_spec.2
        rw [hζμ e] at hq1; rw [hζμ ⟨hexT.choose, hexT.choose_spec.1⟩] at hq2
        exact hq1.symm.trans hq2
      · have hnc_h := not_or.mp (hnc (czxBoundaryHeadPlaquette R e.val))
        have hexH := exists_boundaryEdge_tail_eq R
          (czxBoundaryHeadPlaquette_mem_czxBoundaryPlaquettes R e.property)
        have hq := czx_plaquette_qubit_eq_of_not_checkerboard R ζ σext hcomp _ hnc_h.1 hnc_h.2
          e.val hexH.choose e.property hexH.choose_spec.1 rfl hexH.choose_spec.2
        rwa [hζμ e, hζμ ⟨hexH.choose, hexH.choose_spec.1⟩] at hq
    exact ⟨Pi.single c 1, funext fun σ' ↦ by
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, hμ_eq]; rfl⟩

/-! ### Specialization to `SimpleDualBoundary` regions -/

namespace SimpleDualBoundary
variable {R : Finset (TorusVertex width height)} {P : ℕ} [NeZero P]

/-- Bijection between `Fin P` and the boundary plaquettes of a `SimpleDualBoundary` region. -/
noncomputable def boundaryPlaquetteEquiv (B : SimpleDualBoundary R P) :
    Fin P ≃ {p // p ∈ czxBoundaryPlaquettes R} :=
  Equiv.ofBijective
    (fun i ↦ ⟨B.plaquette i, B.tail_eq i ▸
      czxBoundaryTailPlaquette_mem_czxBoundaryPlaquettes R (B.edgeEquiv i).property⟩)
    ⟨fun _ _ h ↦ B.plaquette.injective (congrArg Subtype.val h), fun p ↦ by
      obtain ⟨e, he, htail⟩ := exists_boundaryEdge_tail_eq R p.property
      exact ⟨B.edgeEquiv.symm ⟨e, he⟩, Subtype.ext (by
        change B.plaquette (B.edgeEquiv.symm ⟨e, he⟩) = p.val
        rw [← B.tail_eq, Equiv.apply_symm_apply, htail])⟩⟩

/-- A `SimpleDualBoundary` of perimeter `P` has exactly `P` boundary plaquettes. -/
theorem card_czxBoundaryPlaquettes (B : SimpleDualBoundary R P) :
    (czxBoundaryPlaquettes R).card = P := by
  rw [← Fintype.card_coe, ← Fintype.card_fin P]
  exact (Fintype.card_congr B.boundaryPlaquetteEquiv).symm

/-- **Exact Gram identity on any `SimpleDualBoundary` region:**
`B.boundaryMatrixᴴ * B.boundaryMatrix = 2 ^ |I_R| • 1`. -/
theorem boundaryMatrix_conjTranspose_mul_self (B : SimpleDualBoundary R P) :
    B.boundaryMatrixᴴ * B.boundaryMatrix = ((2 : ℂ) ^ (czxInteriorPlaquettes R).card) • 1 := by
  let e : (Fin P → Fin 2) ≃ ({p // p ∈ czxBoundaryPlaquettes R} → Fin 2) :=
    Equiv.arrowCongr B.boundaryPlaquetteEquiv (Equiv.refl _)
  have hsub : B.boundaryMatrix = (czxRegionBoundaryMatrix R).submatrix id e := by
    ext σ c; refine congrArg (fun μ ↦ openRegionWeight (czxPEPS width height) R μ σ) ?_
    apply B.coordinatesEquiv.injective
    rw [SimpleDualBoundary.effectiveBoundaryConfig, Equiv.apply_symm_apply]; funext i
    change czxBond (c i, c (i + 1)) = czxOrientBoundaryBond R (B.edgeEquiv i).val
      (czxRegionEffectiveBoundaryConfig R (e c) (B.edgeEquiv i))
    rw [czxOrientBoundaryBond_effective,
      show (⟨czxBoundaryTailPlaquette R (B.edgeEquiv i).val,
        czxBoundaryTailPlaquette_mem_czxBoundaryPlaquettes R (B.edgeEquiv i).property⟩ :
          {p // p ∈ czxBoundaryPlaquettes R}) = B.boundaryPlaquetteEquiv i from
        Subtype.ext (B.tail_eq i),
      show (⟨czxBoundaryHeadPlaquette R (B.edgeEquiv i).val,
        czxBoundaryHeadPlaquette_mem_czxBoundaryPlaquettes R (B.edgeEquiv i).property⟩ :
          {p // p ∈ czxBoundaryPlaquettes R}) = B.boundaryPlaquetteEquiv (i + 1) from
        Subtype.ext (B.head_eq i)]; simp [e, -map_add]
  rw [hsub]; ext c₁ c₂
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, Matrix.one_apply,
    e.injective.eq_iff] using congrFun (congrFun
    (czxRegionBoundaryMatrix_conjTranspose_mul_self R) (e c₁)) (e c₂)

/-- **Exact Rényi-`α` entanglement entropy on any `SimpleDualBoundary` region (`α ≥ 0`).** -/
theorem renyiEntropy_czxNormalizedRegionReducedDensity (B : SimpleDualBoundary R P)
    {α : ℝ} (hα : 0 ≤ α) :
    renyiEntropy (czxNormalizedRegionReducedDensity R)
        (czxNormalizedRegionReducedDensity_posSemidef R).isHermitian α = (P : ℝ) * Real.log 2 := by
  rw [TNLean.PEPS.renyiEntropy_czxNormalizedRegionReducedDensity R hα, B.card_czxBoundaryPlaquettes]

/-- **Exact von Neumann entanglement entropy on any `SimpleDualBoundary` region.** -/
theorem vonNeumannEntropy_czxNormalizedRegionReducedDensity (B : SimpleDualBoundary R P) :
    vonNeumannEntropy (czxNormalizedRegionReducedDensity R)
        (czxNormalizedRegionReducedDensity_posSemidef R).isHermitian = (P : ℝ) * Real.log 2 := by
  rw [TNLean.PEPS.vonNeumannEntropy_czxNormalizedRegionReducedDensity R,
    B.card_czxBoundaryPlaquettes]

end SimpleDualBoundary
end TNLean.PEPS
