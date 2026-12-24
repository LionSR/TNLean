/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Graph.Region.InjectiveRegion
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Tactic.Group

/-!
# Synchronization of regular group labels in a connected region

In a connected region (or a connected common untwisted spanning subgraph), equality
of group labels at the two ends of every internal edge implies that all vertex labels
agree. With regular bond operators inserted at the larger endpoints
(`regularTwistedLabels` and `IsTwistedRegionLabelCompatible`), intertwining equations
along a connected common untwisted subgraph synchronize all local translations to a
single group element tested on the remaining internal bonds.

Source: Schuch, Cirac, and Pérez-García, arXiv:1001.3807, lines 1935–1990.
Connectedness of the region or common untwisted subgraph is stated explicitly.
No region isometry or entropy assertion is made here.

## References

- [arXiv:1001.3807](https://arxiv.org/abs/1001.3807) -- N. Schuch, J. I. Cirac,
  D. Pérez-García, *PEPS as ground states: degeneracy and topology*
-/

@[expose] public section

open ManyBody (Edge)

namespace TNLean.PEPS

variable {V : Type*} [LinearOrder V] {Γ Δ : SimpleGraph V} {G : Type*}

/-- Source: SCP10, finite-region contraction, lines 1935–1957. Labels equal at
the endpoints of every internal edge agree throughout a connected region. -/
theorem regionLabels_eq_of_internalEdge_eq (R : Finset V)
    (hR : (Γ.induce (R : Set V)).Connected) (q : {v : V // v ∈ R} → G)
    (hq : ∀ (e : Edge Γ) (h₁ : e.val.1 ∈ R) (h₂ : e.val.2 ∈ R),
      q ⟨e.val.1, h₁⟩ = q ⟨e.val.2, h₂⟩) (u v : {v : V // v ∈ R}) :
    q u = q v := by
  have hAdj (u v : {v : V // v ∈ R}) (h : Γ.Adj u.val v.val) : q u = q v := by
    let e := ManyBody.Edge.ofAdj h
    rcases ManyBody.Edge.ofAdj_endpoints h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · have hu : e.val.1 ∈ R := by rw [show e.val.1 = u.val from h₁]; exact u.property
      have hv : e.val.2 ∈ R := by rw [show e.val.2 = v.val from h₂]; exact v.property
      have hu' : (⟨e.val.1, hu⟩ : {v : V // v ∈ R}) = u := Subtype.ext h₁
      have hv' : (⟨e.val.2, hv⟩ : {v : V // v ∈ R}) = v := Subtype.ext h₂
      simpa only [hu', hv'] using hq e hu hv
    · have hv : e.val.1 ∈ R := by rw [show e.val.1 = v.val from h₁]; exact v.property
      have hu : e.val.2 ∈ R := by rw [show e.val.2 = u.val from h₂]; exact u.property
      have hu' : (⟨e.val.2, hu⟩ : {v : V // v ∈ R}) = u := Subtype.ext h₂
      have hv' : (⟨e.val.1, hv⟩ : {v : V // v ∈ R}) = v := Subtype.ext h₁
      simpa only [hu', hv'] using (hq e hv hu).symm
  obtain ⟨p⟩ := hR u v
  induction p with
  | nil => rfl
  | cons h _ ih => exact (hAdj _ _ h).trans ih

/-- Source: SCP10, finite-region contraction, lines 1935–1957. A group-valued
vertex labelling of a nonempty connected region is constant exactly when it
agrees at both endpoints of every internal edge. -/
theorem regionLabels_constant_iff_internalEdge_eq (R : Finset V)
    (hR : (Γ.induce (R : Set V)).Connected) (q : {v : V // v ∈ R} → G) :
    (∃ g : G, ∀ v, q v = g) ↔
      ∀ (e : Edge Γ) (h₁ : e.val.1 ∈ R) (h₂ : e.val.2 ∈ R),
        q ⟨e.val.1, h₁⟩ = q ⟨e.val.2, h₂⟩ := by
  constructor
  · rintro ⟨g, hg⟩ e h₁ h₂
    rw [hg, hg]
  · intro hq
    obtain ⟨v⟩ := hR.nonempty
    exact ⟨q v, fun w => regionLabels_eq_of_internalEdge_eq R hR q hq w v⟩

/-- Labels agreeing on a connected spanning subgraph agree throughout the
region. Source: SCP10, regular contraction, lines 1935–1957. -/
theorem regionLabels_eq_of_subgraph_internalEdge_eq (R : Finset V)
    (hΔ : Δ ≤ Γ) (hR : (Δ.induce (R : Set V)).Connected)
    (q : {v : V // v ∈ R} → G)
    (hq : ∀ (e : Edge Γ), Δ.Adj e.val.1 e.val.2 →
      ∀ (h₁ : e.val.1 ∈ R) (h₂ : e.val.2 ∈ R), q ⟨e.val.1, h₁⟩ = q ⟨e.val.2, h₂⟩)
    (u v : {v : V // v ∈ R}) : q u = q v := by
  apply regionLabels_eq_of_internalEdge_eq R hR q
  intro e h₁ h₂
  exact hq ⟨e.val, e.property.1, hΔ e.property.2⟩ e.property.2 h₁ h₂

/-! ### Regular labels with inserted bond operators -/

section TwistedLabels

variable [Group G]

/-- Source: SCP10, bond operators in `eq:2d:peps-with-ug-uh`.
The head label of an oriented regular bond is its group operator times its tail label. -/
def regularTwistedLabels (u : Edge Γ → G) (v : V) (η : IncidentEdge Γ v → G) :
    IncidentEdge Γ v → G :=
  fun f => if v = f.val.val.2 then u f.val * η f else η f

/-- The local translation equations after the two bond operators are inserted.
Source: SCP10, twisted-sector contraction, lines 1935–1990. -/
def IsTwistedRegionLabelCompatible (R : Finset V) (u w : Edge Γ → G)
    (q : {v : V // v ∈ R} → G)
    (η θ : {f : Edge Γ // ManyBody.IsRegionIncidentEdge R f} → G) : Prop :=
  ∀ (v : {v : V // v ∈ R}),
    regularTwistedLabels u v.val
        (fun f => η ⟨f.val, isRegionIncidentEdge_of_regionVertex R v f⟩) =
      fun f => q v * regularTwistedLabels w v.val
        (fun f => θ ⟨f.val, isRegionIncidentEdge_of_regionVertex R v f⟩) f

instance [Fintype V] [DecidableRel Γ.Adj] [DecidableEq G]
    (R : Finset V) (u w : Edge Γ → G) (q : {v : V // v ∈ R} → G)
    (η θ : {f : Edge Γ // ManyBody.IsRegionIncidentEdge R f} → G) :
    Decidable (IsTwistedRegionLabelCompatible R u w q η θ) :=
  inferInstanceAs (Decidable (∀ (v : {v : V // v ∈ R}),
    regularTwistedLabels u v.val
        (fun f => η ⟨f.val, isRegionIncidentEdge_of_regionVertex R v f⟩) =
      fun f => q v * regularTwistedLabels w v.val
        (fun f => θ ⟨f.val, isRegionIncidentEdge_of_regionVertex R v f⟩) f))

/-- Compatibility at a tail leaves its group label unchanged by the bond
operator. Source: SCP10, oriented regular bonds, lines 1935–1957. -/
theorem IsTwistedRegionLabelCompatible.tail_eq {R : Finset V} {u w : Edge Γ → G}
    {q : {v : V // v ∈ R} → G}
    {η θ : {f : Edge Γ // ManyBody.IsRegionIncidentEdge R f} → G}
    (hc : IsTwistedRegionLabelCompatible R u w q η θ) (e : Edge Γ) (h₁ : e.val.1 ∈ R) :
    η ⟨e, Or.inl h₁⟩ = q ⟨e.val.1, h₁⟩ * θ ⟨e, Or.inl h₁⟩ := by
  have h := congrFun (hc ⟨e.val.1, h₁⟩) ⟨e, Or.inl rfl⟩
  simpa only [regularTwistedLabels, ne_of_lt e.property.1, ite_false] using h

/-- Compatibility at a head includes the inserted regular group elements.
Source: SCP10, oriented regular bonds, lines 1935–1957. -/
theorem IsTwistedRegionLabelCompatible.head_eq {R : Finset V} {u w : Edge Γ → G}
    {q : {v : V // v ∈ R} → G}
    {η θ : {f : Edge Γ // ManyBody.IsRegionIncidentEdge R f} → G}
    (hc : IsTwistedRegionLabelCompatible R u w q η θ) (e : Edge Γ) (h₂ : e.val.2 ∈ R) :
    u e * η ⟨e, Or.inr h₂⟩ = q ⟨e.val.2, h₂⟩ * (w e * θ ⟨e, Or.inr h₂⟩) := by
  have h := congrFun (hc ⟨e.val.2, h₂⟩) ⟨e, Or.inr rfl⟩
  simpa only [regularTwistedLabels, ite_true] using h

/-- The two local translations on an internal bond intertwine its group
operators. Source: SCP10, twisted regular contraction, lines 1935–1990. -/
theorem IsTwistedRegionLabelCompatible.internalEdge_intertwining
    {R : Finset V} {u w : Edge Γ → G} {q : {v : V // v ∈ R} → G}
    {η θ : {f : Edge Γ // ManyBody.IsRegionIncidentEdge R f} → G}
    (hc : IsTwistedRegionLabelCompatible R u w q η θ)
    (e : Edge Γ) (h₁ : e.val.1 ∈ R) (h₂ : e.val.2 ∈ R) :
    u e * q ⟨e.val.1, h₁⟩ = q ⟨e.val.2, h₂⟩ * w e := by
  apply mul_right_cancel (b := θ ⟨e, Or.inl h₁⟩)
  simpa only [hc.tail_eq e h₁, mul_assoc] using hc.head_eq e h₂

/-- A connected common untwisted subgraph synchronizes all vertex translations.
Source: SCP10, twisted regular contraction, lines 1935–1990. -/
theorem IsTwistedRegionLabelCompatible.exists_common_label
    {R : Finset V} {u w : Edge Γ → G} {q : {v : V // v ∈ R} → G}
    {η θ : {f : Edge Γ // ManyBody.IsRegionIncidentEdge R f} → G}
    (hc : IsTwistedRegionLabelCompatible R u w q η θ)
    (hΔ : Δ ≤ Γ) (hR : (Δ.induce (R : Set V)).Connected)
    (hUntwisted : ∀ e : Edge Γ, Δ.Adj e.val.1 e.val.2 → u e = 1 ∧ w e = 1) :
    ∃ x : G, ∀ v, q v = x := by
  obtain ⟨v⟩ := hR.nonempty
  refine ⟨q v, fun z => regionLabels_eq_of_subgraph_internalEdge_eq R hΔ hR q ?_ z v⟩
  intro e he h₁ h₂
  simpa only [(hUntwisted e he).1, (hUntwisted e he).2, one_mul, mul_one] using
    hc.internalEdge_intertwining e h₁ h₂

/-- With identity bond operators at the boundary, compatibility is exactly a
common translation and one intertwining equation for each internal bond.
Source: SCP10, twisted-region contraction, lines 1935–1990. -/
theorem isTwistedRegionLabelCompatible_iff_exists_translation
    (R : Finset V) (u w : Edge Γ → G) (q : {v : V // v ∈ R} → G)
    (η θ : {f : Edge Γ // ManyBody.IsRegionIncidentEdge R f} → G)
    (hΔ : Δ ≤ Γ) (hR : (Δ.induce (R : Set V)).Connected)
    (hUntwisted : ∀ e : Edge Γ, Δ.Adj e.val.1 e.val.2 → u e = 1 ∧ w e = 1)
    (hBoundary : ∀ e : Edge Γ, ManyBody.IsRegionBoundaryEdge R e → u e = 1 ∧ w e = 1) :
    IsTwistedRegionLabelCompatible R u w q η θ ↔
      ∃ x : G, (∀ v, q v = x) ∧ η = (fun e => x * θ e) ∧
        ∀ (e : Edge Γ), e.val.1 ∈ R → e.val.2 ∈ R → u e * x = x * w e := by
  constructor
  · intro hc
    obtain ⟨x, hx⟩ := hc.exists_common_label hΔ hR hUntwisted
    refine ⟨x, hx, funext fun e => ?_, fun e h₁ h₂ => ?_⟩
    · by_cases h₁ : e.val.val.1 ∈ R
      · simpa only [hx] using hc.tail_eq e.val h₁
      · have h₂ : e.val.val.2 ∈ R := e.property.resolve_left h₁
        have hb := hBoundary e.val (Or.inr ⟨h₁, h₂⟩)
        simpa only [hb.1, hb.2, one_mul, hx] using hc.head_eq e.val h₂
    · simpa only [hx] using hc.internalEdge_intertwining e h₁ h₂
  · rintro ⟨x, hx, rfl, hi⟩ v
    funext f
    change (if v.val = f.val.val.2 then u f.val * (x * θ _) else x * θ _) =
      q v * (if v.val = f.val.val.2 then w f.val * θ _ else θ _)
    rw [hx]
    split_ifs with hv
    · have h₂ : f.val.val.2 ∈ R := by rw [← hv]; exact v.property
      by_cases h₁ : f.val.val.1 ∈ R
      · rw [← mul_assoc, hi f.val h₁ h₂, mul_assoc]
      · have hb := hBoundary f.val (Or.inr ⟨h₁, h₂⟩)
        simp only [hb.1, hb.2, one_mul]
    · rfl

open scoped BigOperators in
/-- The finite sum over compatible vertex translations reduces to a sum over
common internal-bond intertwiners. Source: SCP10, lines 1935–1990. -/
theorem sum_twistedRegionLabelCompatible_eq_sum_translation
    [Fintype V] [DecidableRel Γ.Adj] [Fintype G] [DecidableEq G]
    (R : Finset V) (u w : Edge Γ → G)
    (η θ : {f : Edge Γ // ManyBody.IsRegionIncidentEdge R f} → G)
    (hΔ : Δ ≤ Γ) (hR : (Δ.induce (R : Set V)).Connected)
    (hUntwisted : ∀ e : Edge Γ, Δ.Adj e.val.1 e.val.2 → u e = 1 ∧ w e = 1)
    (hBoundary : ∀ e : Edge Γ, ManyBody.IsRegionBoundaryEdge R e → u e = 1 ∧ w e = 1) :
    (∑ q : {v : V // v ∈ R} → G,
      if IsTwistedRegionLabelCompatible R u w q η θ then (1 : ℂ) else 0) =
      ∑ x : G, if η = (fun e => x * θ e) ∧
        (∀ e : Edge Γ, e.val.1 ∈ R → e.val.2 ∈ R → u e * x = x * w e)
        then (1 : ℂ) else 0 := by
  classical
  obtain ⟨v⟩ := hR.nonempty
  refine (Fintype.sum_of_injective (fun x : G => fun _ : {v : V // v ∈ R} => x)
    (fun x y hxy => congrFun hxy v) _ _ ?_ ?_).symm
  · intro q hq
    split_ifs with hc
    · obtain ⟨x, hx⟩ := hc.exists_common_label hΔ hR hUntwisted
      exact (hq ⟨x, (funext hx).symm⟩).elim
    · rfl
  · intro x
    have hc : IsTwistedRegionLabelCompatible R u w (fun _ => x) η θ ↔
        η = (fun e => x * θ e) ∧
          (∀ e : Edge Γ, e.val.1 ∈ R → e.val.2 ∈ R → u e * x = x * w e) := by
      rw [isTwistedRegionLabelCompatible_iff_exists_translation
        R u w _ η θ hΔ hR hUntwisted hBoundary]
      constructor
      · rintro ⟨y, hy, ht, hi⟩
        simpa only [← hy v] using And.intro ht hi
      · rintro ⟨ht, hi⟩
        exact ⟨x, fun _ => rfl, ht, hi⟩
    simp only [hc]

end TwistedLabels

end TNLean.PEPS
