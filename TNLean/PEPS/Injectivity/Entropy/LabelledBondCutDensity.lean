/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Network.DependentBond.DependentBondNetwork
public import TNLean.PEPS.Injectivity.Boundary.BoundaryNormalization
public import QICLean.Entropy.Renyi.VonNeumannBound
import QICLean.Entropy.Renyi.FlatDensityEntropy
import TNLean.PEPS.Injectivity.Regular.RegularSiteGram

/-!
# The reduced density of twisted regular networks with parallel bonds

The bonds are labelled, so that two sites may be joined by several of them. Every bond end carries
a group element, the two ends of the bond `e` are related by left multiplication by a twist `u e`,
and every site tensor has the Gram matrix of a tensor that is `G`-isometric for the regular
representation. The reduced density of a superposition of twisted states on a set `D` of sites
is computed under two conditions on the twists:

* on the bonds inside `D` each twist is removed by a choice of one group element per site;
* every assignment of group elements to the sites outside `D` that intertwines two twists on the
  bonds outside `D` extends to all sites and all bonds.

The Gram matrix of the sites outside `D` is a sum over assignments of group elements to them. The
second condition turns each assignment into a change of variables on all bond ends, which the site
tensors in `D` do not see. The reduced density is therefore a multiple of `T * Tᴴ`, where `T` is the
contraction of the untwisted sites of `D`, for every superposition.

Source: SCP10, arXiv:1001.3807, §6.3 and Theorem 6.9
(`Papers/1001.3807/paper_v3.tex`, lines 1935–1990 and 2027–2076).

## References

- [arXiv:1001.3807](https://arxiv.org/abs/1001.3807) -- N. Schuch, J. I. Cirac,
  D. Pérez-García, *PEPS as ground states: degeneracy and topology*
-/

@[expose] public section

open scoped Matrix ComplexOrder BigOperators
open TNLean.Network.DependentBondNetwork

namespace TNLean.PEPS

variable {V E G P : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable [Group G] [Fintype G] [DecidableEq G] [Fintype P]
variable (tail head : E → V)

/-- The two ends of every bond are related by the twist of the bond. -/
def IsTwistedBondConfig (u : E → G) (β : Endpoint E → G) : Prop :=
  ∀ e, β (e, true) = u e * β (e, false)

instance (u : E → G) (β : Endpoint E → G) : Decidable (IsTwistedBondConfig u β) :=
  inferInstanceAs (Decidable (∀ e, β (e, true) = u e * β (e, false)))

/-- The labels at the bond ends of one site. -/
def siteBondLabels (β : Endpoint E → G) (v : V) : IncidentEndpoint tail head v → G :=
  fun p => β p.val

variable (a : (v : V) → (IncidentEndpoint tail head v → G) → P → ℂ)

/-- The product of the site tensors in `S`. -/
def regionSiteWeight (S : Finset V) (β : Endpoint E → G) (σ : {v // v ∈ S} → P) : ℂ :=
  ∏ v : {v // v ∈ S}, a v.val (siteBondLabels tail head β v.val) (σ v)

/-- The twisted state in the physical coordinates of `D` and of its complement. -/
def twistedCutMatrix (u : E → G) (D : Finset V) :
    Matrix ({v // v ∈ D} → P) ({v // v ∈ Finset.univ \ D} → P) ℂ :=
  fun σ τ => ∑ β : Endpoint E → G, if IsTwistedBondConfig u β then
    regionSiteWeight tail head a D β σ * regionSiteWeight tail head a (Finset.univ \ D) β τ else 0

/-- A bond with exactly one end in `D`. -/
def IsCrossingBond (D : Finset V) (e : E) : Prop := ¬(tail e ∈ D ↔ head e ∈ D)

instance (D : Finset V) (e : E) : Decidable (IsCrossingBond tail head D e) :=
  inferInstanceAs (Decidable (¬_))

/-- The contraction of the untwisted sites of `D` as a map from the labels of the crossing bonds.
The labels of the bonds outside `D` are summed freely. -/
def untwistedRegionMatrix (D : Finset V) :
    Matrix ({v // v ∈ D} → P) ({e // IsCrossingBond tail head D e} → G) ℂ :=
  fun σ θ => ∑ β : Endpoint E → G,
    if IsTwistedBondConfig 1 β ∧ ∀ e : {e // IsCrossingBond tail head D e},
      β (e.val, false) = θ e then regionSiteWeight tail head a D β σ else 0

variable {tail head a}

/-- Left multiplication of all labels, bond end by bond end. -/
private def mulLabels (γ : Endpoint E → G) : (Endpoint E → G) ≃ (Endpoint E → G) :=
  Equiv.mulLeft γ

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G]
  [Fintype P] in
private theorem regionSiteWeight_mulLabels
    (hinv : ∀ v (x : G) η s, a v (x • η) s = a v η s) (S : Finset V) (γ : Endpoint E → G)
    (κ : V → G) (hγ : ∀ p : Endpoint E, endpointVertex tail head p ∈ S →
      γ p = κ (endpointVertex tail head p)) (β : Endpoint E → G) (σ : {v // v ∈ S} → P) :
    regionSiteWeight tail head a S (γ * β) σ = regionSiteWeight tail head a S β σ := by
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← hinv v.val (κ v.val) (siteBondLabels tail head β v.val)]
  congr 1
  funext p
  have hp : endpointVertex tail head p.val = v.val := p.property
  change γ p.val * β p.val = κ v.val * β p.val
  rw [hγ p.val (by rw [hp]; exact v.property), hp]

omit [Fintype V] [DecidableEq E] in
/-- The Gram matrix of the sites of `S` is a sum over assignments of group elements to them. -/
private theorem sum_regionSiteWeight_mul_star {c : V → ℂ}
    (hgram : ∀ v η η', ∑ s, a v η s * star (a v η' s) =
      c v * ∑ x : G, if η = x • η' then 1 else 0)
    (S : Finset V) (β β' : Endpoint E → G) :
    ∑ σ : {v // v ∈ S} → P, regionSiteWeight tail head a S β σ *
        star (regionSiteWeight tail head a S β' σ) =
      (∏ v : {v // v ∈ S}, c v.val) * ∑ k : {v // v ∈ S} → G,
        if ∀ v, siteBondLabels tail head β v.val = k v • siteBondLabels tail head β' v.val
          then 1 else 0 := by
  classical
  simp only [regionSiteWeight, star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (v : {v // v ∈ S}) s =>
    a v.val (siteBondLabels tail head β v.val) s *
      star (a v.val (siteBondLabels tail head β' v.val) s))]
  simp only [hgram, Finset.prod_mul_distrib]
  rw [Fintype.prod_sum (fun (v : {v // v ∈ S}) x =>
    if siteBondLabels tail head β v.val = x • siteBondLabels tail head β' v.val
      then (1 : ℂ) else 0)]
  simp only [Fintype.prod_boole]

/-- Pairs of label configurations which agree at the bond ends outside `D`. -/
private def pairKernel (a : (v : V) → (IncidentEndpoint tail head v → G) → P → ℂ)
    (u : E → G) (D : Finset V) (σ σ' : {v // v ∈ D} → P) : ℂ :=
  ∑ β : Endpoint E → G, ∑ β' : Endpoint E → G,
    if IsTwistedBondConfig u β ∧ IsTwistedBondConfig u β' ∧
      ∀ p, endpointVertex tail head p ∉ D → β p = β' p then
      regionSiteWeight tail head a D β σ * star (regionSiteWeight tail head a D β' σ') else 0

/-- Assignments outside `D` which intertwine two twists on the bonds outside `D`. -/
def IsOuterIntertwiner (tail head : E → V) (D : Finset V) (u u' : E → G) (k : V → G) : Prop :=
  ∀ e, tail e ∉ D → head e ∉ D → u e * k (tail e) = k (head e) * u' e

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G] in
private theorem forall_siteBondLabels_iff (S : Finset V) (β β' : Endpoint E → G)
    (k : {v // v ∈ S} → G) :
    (∀ v, siteBondLabels tail head β v.val = k v • siteBondLabels tail head β' v.val) ↔
      ∀ p (hp : endpointVertex tail head p ∈ S), β p = k ⟨_, hp⟩ * β' p := by
  constructor
  · intro h p hp
    exact congrFun (h ⟨_, hp⟩) ⟨p, rfl⟩
  · rintro h ⟨v, hv⟩
    funext ⟨p, hp⟩
    change endpointVertex tail head p = v at hp
    subst hp
    exact h p hv

/-- The mixed reduced matrix of two twisted states is a multiple of the pair kernel of the second.
-/
private theorem twistedCutMatrix_mul_conjTranspose {c : V → ℂ}
    (hinv : ∀ v (x : G) η s, a v (x • η) s = a v η s)
    (hgram : ∀ v η η', ∑ s, a v η s * star (a v η' s) =
      c v * ∑ x : G, if η = x • η' then 1 else 0)
    (D : Finset V) (u u' : E → G)
    (hext : ∀ k : V → G, IsOuterIntertwiner tail head D u u' k →
      ∃ K : V → G, (∀ v, v ∉ D → K v = k v) ∧ ∀ e, u e * K (tail e) = K (head e) * u' e) :
    ∃ m : ℂ, twistedCutMatrix tail head a u D * (twistedCutMatrix tail head a u' D)ᴴ =
      m • Matrix.of (pairKernel a u' D) := by
  classical
  let S := Finset.univ \ D
  have hS {v : V} : v ∈ S ↔ v ∉ D := by simp [S]
  let C : ℂ := ∏ v : {v // v ∈ S}, c v.val
  let ext (k : {v // v ∈ S} → G) (v : V) : G := if h : v ∈ S then k ⟨v, h⟩ else 1
  refine ⟨C * ∑ k : {v // v ∈ S} → G,
    if IsOuterIntertwiner tail head D u u' (ext k) then 1 else 0, ?_⟩
  ext σ σ'
  have expand : (twistedCutMatrix tail head a u D * (twistedCutMatrix tail head a u' D)ᴴ) σ σ' =
      ∑ β : Endpoint E → G, ∑ β' : Endpoint E → G,
        if IsTwistedBondConfig u β ∧ IsTwistedBondConfig u' β' then
          regionSiteWeight tail head a D β σ * star (regionSiteWeight tail head a D β' σ') *
            ∑ τ, regionSiteWeight tail head a S β τ * star (regionSiteWeight tail head a S β' τ)
        else 0 := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, twistedCutMatrix, star_sum,
      Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β' _ => ?_
    by_cases h : IsTwistedBondConfig u β <;> by_cases h' : IsTwistedBondConfig u' β'
    · simp only [h, h', ite_true, and_self, star_mul', Finset.mul_sum]
      exact Finset.sum_congr rfl fun τ _ => by ring
    all_goals simp [h, h']
  rw [expand]
  simp only [sum_regionSiteWeight_mul_star hgram, forall_siteBondLabels_iff]
  rw [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  have term (k : {v // v ∈ S} → G) :
      (∑ β : Endpoint E → G, ∑ β' : Endpoint E → G,
        if IsTwistedBondConfig u β ∧ IsTwistedBondConfig u' β' ∧
          ∀ p (hp : endpointVertex tail head p ∈ S), β p = k ⟨_, hp⟩ * β' p then
          regionSiteWeight tail head a D β σ * star (regionSiteWeight tail head a D β' σ') else 0) =
        (if IsOuterIntertwiner tail head D u u' (ext k) then 1 else 0) *
          pairKernel a u' D σ σ' := by
    split_ifs with hk
    · obtain ⟨K, hKk, hK⟩ := hext _ hk
      rw [one_mul, pairKernel, ← (mulLabels fun p => K (endpointVertex tail head p)).sum_comp]
      refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun β' _ => ?_
      have htw : IsTwistedBondConfig u
          (mulLabels (fun p => K (endpointVertex tail head p)) β) ↔ IsTwistedBondConfig u' β := by
        refine forall_congr' fun e => ?_
        change K (head e) * β (e, true) = u e * (K (tail e) * β (e, false)) ↔ _
        rw [← mul_assoc, hK e, mul_assoc]
        exact mul_right_inj _
      have hag : (∀ p (hp : endpointVertex tail head p ∈ S),
          mulLabels (fun p => K (endpointVertex tail head p)) β p = k ⟨_, hp⟩ * β' p) ↔
          ∀ p, endpointVertex tail head p ∉ D → β p = β' p := by
        refine forall_congr' fun p => ?_
        constructor
        · intro h hp
          have h := h (hS.mpr hp)
          have hkp := hKk _ hp
          simp only [ext, hS.mpr hp, dite_true] at hkp
          change K _ * β p = _ at h
          rw [hkp] at h
          exact mul_left_cancel h
        · intro h hp
          have hkp := hKk _ (hS.mp hp)
          simp only [ext, hp, dite_true] at hkp
          change K _ * β p = _
          rw [hkp, h (hS.mp hp)]
      simp only [htw, hag]
      rw [mulLabels, Equiv.coe_mulLeft, regionSiteWeight_mulLabels hinv D _ K (fun _ _ => rfl)]
    · rw [zero_mul]
      refine Finset.sum_eq_zero fun β _ => Finset.sum_eq_zero fun β' _ => ite_eq_right ?_
      rintro ⟨h, h', hkk⟩
      refine hk fun e ht hh => ?_
      have h1 := hkk (e, false) (hS.mpr ht)
      have h2 := hkk (e, true) (hS.mpr hh)
      have h3 := h e
      rw [h1, h2, h' e, ← mul_assoc, ← mul_assoc] at h3
      have hte : ext k (tail e) = k ⟨_, hS.mpr ht⟩ := dite_eq_left (hS.mpr ht)
      have hhe : ext k (head e) = k ⟨_, hS.mpr hh⟩ := dite_eq_left (hS.mpr hh)
      rw [hte, hhe]
      exact (mul_right_cancel h3).symm
  rw [mul_assoc, Finset.sum_mul]
  simp only [← term]
  conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β' _ => ?_
  by_cases h : IsTwistedBondConfig u β ∧ IsTwistedBondConfig u' β'
  · simp only [h, ite_true, true_and, Finset.mul_sum, mul_ite, mul_one, mul_zero]
    exact Finset.sum_congr rfl fun k _ => by split_ifs <;> [exact mul_comm _ _; rfl]
  · rw [ite_eq_right h]
    exact (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ =>
      ite_eq_right fun hk => h ⟨hk.1, hk.2.1⟩)).symm

omit [Fintype V] [Fintype P] in
/-- The pair kernel does not depend on a twist which is removable inside `D`. -/
private theorem pairKernel_eq_one
    (hinv : ∀ v (x : G) η s, a v (x • η) s = a v η s) (D : Finset V) (u : E → G) (κ : V → G)
    (hκ : ∀ e, tail e ∈ D → head e ∈ D → u e * κ (tail e) = κ (head e)) :
    pairKernel a u D = pairKernel a 1 D := by
  classical
  let r (e : E) : G := if tail e ∈ D then κ (tail e) else
    if head e ∈ D then (u e)⁻¹ * κ (head e) else 1
  let γ : Endpoint E → G := fun p => if p.2 then u p.1 * r p.1 else r p.1
  have hγ (p : Endpoint E) (hp : endpointVertex tail head p ∈ D) :
      γ p = κ (endpointVertex tail head p) := by
    obtain ⟨e, b⟩ := p
    cases b
    · change tail e ∈ D at hp
      simp [γ, r, hp, endpointVertex]
    · change head e ∈ D at hp
      by_cases ht : tail e ∈ D
      · simp [γ, r, ht, endpointVertex, hκ e ht hp]
      · simp [γ, r, ht, hp, endpointVertex]
  funext σ σ'
  rw [pairKernel, ← (mulLabels γ).sum_comp]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [← (mulLabels γ).sum_comp]
  refine Finset.sum_congr rfl fun β' _ => ?_
  have htw (β : Endpoint E → G) :
      IsTwistedBondConfig u (mulLabels γ β) ↔ IsTwistedBondConfig 1 β := by
    refine forall_congr' fun e => ?_
    change u e * r e * β (e, true) = u e * (r e * β (e, false)) ↔ _ = 1 * _
    rw [mul_assoc, one_mul]
    exact (mul_right_inj _).trans (mul_right_inj _)
  have hag : (∀ p, endpointVertex tail head p ∉ D → mulLabels γ β p = mulLabels γ β' p) ↔
      ∀ p, endpointVertex tail head p ∉ D → β p = β' p :=
    forall_congr' fun p => imp_congr_right fun _ => mul_right_inj (γ p)
  simp only [htw, hag]
  rw [mulLabels, Equiv.coe_mulLeft, regionSiteWeight_mulLabels hinv D γ κ hγ,
    regionSiteWeight_mulLabels hinv D γ κ hγ]

omit [Fintype V] [Fintype P] in
/-- The pair kernel is a multiple of `T * Tᴴ`: the labels of the bonds outside `D` are summed
twice in `T * Tᴴ` and once in the kernel. -/
private theorem card_smul_pairKernel
    (hinv : ∀ v (x : G) η s, a v (x • η) s = a v η s) (D : Finset V) :
    (Fintype.card ({e // tail e ∉ D ∧ head e ∉ D} → G) : ℂ) • Matrix.of (pairKernel a 1 D) =
      untwistedRegionMatrix tail head a D * (untwistedRegionMatrix tail head a D)ᴴ := by
  classical
  let O := {e // tail e ∉ D ∧ head e ∉ D}
  let ext (δ : O → G) (p : Endpoint E) : G :=
    if h : tail p.1 ∉ D ∧ head p.1 ∉ D then δ ⟨p.1, h⟩ else 1
  ext σ σ'
  have hshift (δ : O → G) : pairKernel a 1 D σ σ' =
      ∑ β : Endpoint E → G, ∑ β' : Endpoint E → G,
        if IsTwistedBondConfig 1 β ∧ IsTwistedBondConfig 1 β' ∧
          ∀ p, endpointVertex tail head p ∉ D → β p = ext δ p * β' p then
          regionSiteWeight tail head a D β σ * star (regionSiteWeight tail head a D β' σ')
        else 0 := by
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← (mulLabels (ext δ)).sum_comp]
    refine Finset.sum_congr rfl fun β' _ => ?_
    have htw : IsTwistedBondConfig 1 (mulLabels (ext δ) β') ↔ IsTwistedBondConfig 1 β' := by
      refine forall_congr' fun e => ?_
      change ext δ (e, true) * _ = 1 * (ext δ (e, true) * _) ↔ _ = 1 * _
      rw [one_mul, one_mul]
      exact mul_right_inj _
    have hD (p : Endpoint E) (hp : endpointVertex tail head p ∈ D) : ext δ p = 1 := by
      refine dite_eq_right fun h => ?_
      obtain ⟨e, b⟩ := p
      cases b
      · exact h.1 hp
      · exact h.2 hp
    simp only [htw]
    rw [mulLabels, Equiv.coe_mulLeft,
      regionSiteWeight_mulLabels hinv D _ (fun _ => 1) hD]
    rfl
  have hcount (β β' : Endpoint E → G) (h : IsTwistedBondConfig 1 β)
      (h' : IsTwistedBondConfig 1 β') :
      (∑ δ : O → G, if ∀ p, endpointVertex tail head p ∉ D → β p = ext δ p * β' p
        then (1 : ℂ) else 0) =
      if ∀ e : {e // IsCrossingBond tail head D e}, β (e.val, false) = β' (e.val, false)
        then 1 else 0 := by
    have h1 (e : E) : β (e, true) = β (e, false) := (h e).trans (one_mul _)
    have h1' (e : E) : β' (e, true) = β' (e, false) := (h' e).trans (one_mul _)
    split_ifs with hc
    · rw [Finset.sum_eq_single fun e : O => β (e.val, false) * (β' (e.val, false))⁻¹]
      · refine ite_eq_left fun ⟨e, b⟩ hp => ?_
        have hb : β (e, b) = β (e, false) := by cases b <;> [rfl; exact h1 e]
        have hb' : β' (e, b) = β' (e, false) := by cases b <;> [rfl; exact h1' e]
        rw [hb, hb']
        by_cases ho : tail e ∉ D ∧ head e ∉ D
        · simp [ext, ho]
        · have he : IsCrossingBond tail head D e := by
            intro hi
            cases b
            · exact ho ⟨hp, fun h => hp (hi.mpr h)⟩
            · exact ho ⟨fun h => hp (hi.mp h), hp⟩
          simp [ext, ho, hc ⟨e, he⟩]
      · intro δ _ hδ
        refine ite_eq_right fun hp => hδ (funext fun e => ?_)
        have := hp (e.val, false) e.property.1
        simp only [ext, e.property, not_false_eq_true, and_self, dite_true] at this
        rw [this, mul_inv_cancel_right]
      · exact fun h => (h (Finset.mem_univ _)).elim
    · refine Finset.sum_eq_zero fun δ _ => ite_eq_right fun hp => hc fun ⟨e, he⟩ => ?_
      have hx (b : Bool) : ext δ (e, b) = 1 :=
        dite_eq_right fun h => he ⟨fun ht => (h.1 ht).elim, fun hh => (h.2 hh).elim⟩
      by_cases ht : tail e ∈ D
      · have := hp (e, true) fun hh => he ⟨fun _ => hh, fun _ => ht⟩
        rwa [hx, one_mul, h1, h1'] at this
      · simpa [hx] using hp (e, false) ht
  have expand : (untwistedRegionMatrix tail head a D *
      (untwistedRegionMatrix tail head a D)ᴴ) σ σ' =
      ∑ β : Endpoint E → G, ∑ β' : Endpoint E → G,
        if IsTwistedBondConfig 1 β ∧ IsTwistedBondConfig 1 β' ∧
          ∀ e : {e // IsCrossingBond tail head D e}, β (e.val, false) = β' (e.val, false) then
          regionSiteWeight tail head a D β σ * star (regionSiteWeight tail head a D β' σ')
        else 0 := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, untwistedRegionMatrix, star_sum,
      Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β' _ => ?_
    rw [Finset.sum_eq_single fun e => β (e.val, false)]
    · by_cases h : IsTwistedBondConfig 1 β
      · rw [ite_eq_left ⟨h, fun _ => rfl⟩]
        by_cases h' : IsTwistedBondConfig 1 β' ∧
            ∀ e : {e // IsCrossingBond tail head D e}, β' (e.val, false) = β (e.val, false)
        · rw [ite_eq_left h', ite_eq_left ⟨h, h'.1, fun e => (h'.2 e).symm⟩]
        · rw [ite_eq_right h', star_zero, mul_zero,
            ite_eq_right fun hk => h' ⟨hk.2.1, fun e => (hk.2.2 e).symm⟩]
      · rw [ite_eq_right fun hk => h hk.1, zero_mul, ite_eq_right fun hk => h hk.1]
    · intro θ _ hθ
      rw [ite_eq_right fun h => hθ (funext fun e => (h.2 e).symm), zero_mul]
    · exact fun h => (h (Finset.mem_univ _)).elim
  rw [expand, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ← Finset.card_univ,
    Finset.cast_card, Finset.sum_mul]
  simp only [one_mul]
  rw [Finset.sum_congr rfl fun δ _ => hshift δ, Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β' _ => ?_
  by_cases h : IsTwistedBondConfig 1 β ∧ IsTwistedBondConfig 1 β'
  · have := hcount β β' h.1 h.2
    simp only [h, true_and]
    rw [← mul_one (regionSiteWeight tail head a D β σ * _), ← mul_ite_zero, ← this,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun δ _ => by simp only [mul_ite_zero, mul_one]
  · rw [ite_eq_right fun hk => h ⟨hk.1, hk.2.1⟩]
    exact Finset.sum_eq_zero fun δ _ => ite_eq_right fun hk => h ⟨hk.1, hk.2.1⟩

omit [Fintype V] in
/-- The contraction of the sites of `D` has a positive multiple of the invariant projector as
its Gram matrix when the bonds inside `D` connect its sites. -/
private theorem exists_gram_untwistedRegionMatrix {c : V → ℝ} (hc : ∀ v, 0 < c v)
    (hgram : ∀ v η η', ∑ s, a v η s * star (a v η' s) =
      (c v : ℂ) * ∑ x : G, if η = x • η' then 1 else 0)
    (D : Finset V) {o : V} (ho : o ∈ D)
    (hconn : ∀ k : V → G, (∀ e, tail e ∈ D → head e ∈ D → k (tail e) = k (head e)) →
      ∀ v ∈ D, k v = k o) :
    ∃ m : ℝ, 0 < m ∧ ∀ θ θ',
      ((untwistedRegionMatrix tail head a D)ᴴ * untwistedRegionMatrix tail head a D) θ θ' =
        (m : ℂ) * ∑ x : G, if θ' = x • θ then 1 else 0 := by
  classical
  let B := {e // IsCrossingBond tail head D e}
  let Q (θ : B → G) (β β' : Endpoint E → G) : Prop :=
    IsTwistedBondConfig 1 β ∧ IsTwistedBondConfig 1 β' ∧ (∀ e : B, β (e.val, false) = θ e) ∧
      ∀ p, endpointVertex tail head p ∈ D → β' p = β p
  let N (θ : B → G) : ℕ := ∑ β, ∑ β', if Q θ β β' then 1 else 0
  have h1 {β : Endpoint E → G} (h : IsTwistedBondConfig 1 β) (e : E) :
      β (e, true) = β (e, false) := (h e).trans (one_mul _)
  have hN (θ : B → G) : N θ = N 1 := by
    let γ (p : Endpoint E) : G := if h : IsCrossingBond tail head D p.1 then θ ⟨p.1, h⟩ else 1
    simp only [N]
    rw [← (mulLabels γ).sum_comp]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← (mulLabels γ).sum_comp]
    refine Finset.sum_congr rfl fun β' _ => ?_
    have htw (β : Endpoint E → G) :
        IsTwistedBondConfig 1 (mulLabels γ β) ↔ IsTwistedBondConfig 1 β := by
      refine forall_congr' fun e => ?_
      change γ (e, true) * _ = 1 * (γ (e, true) * _) ↔ _ = 1 * _
      rw [one_mul, one_mul]
      exact mul_right_inj _
    have hb : (∀ e : B, mulLabels γ β (e.val, false) = θ e) ↔
        ∀ e : B, β (e.val, false) = (1 : B → G) e := by
      refine forall_congr' fun e => ?_
      have he : γ (e.val, false) = θ e := dite_eq_left e.property
      change γ (e.val, false) * _ = _ ↔ _
      rw [he, mul_eq_left, Pi.one_apply]
    have hag : (∀ p, endpointVertex tail head p ∈ D → mulLabels γ β' p = mulLabels γ β p) ↔
        ∀ p, endpointVertex tail head p ∈ D → β' p = β p :=
      forall_congr' fun p => imp_congr_right fun _ => mul_right_inj (γ p)
    simp only [Q, htw, hb, hag]
  have hpos : 0 < N 1 := by
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, Finset.mem_univ _, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, Finset.mem_univ _, ?_⟩
    rw [ite_eq_left]
    · exact Nat.one_pos
    · exact ⟨fun _ => (one_mul _).symm, fun _ => (one_mul _).symm, fun _ => rfl, fun _ _ => rfl⟩
  refine ⟨(∏ v : {v // v ∈ D}, c v.val) * N 1,
    mul_pos (Finset.prod_pos fun v _ => hc v.val) (Nat.cast_pos.mpr hpos), fun θ θ' => ?_⟩
  have expand : ((untwistedRegionMatrix tail head a D)ᴴ *
      untwistedRegionMatrix tail head a D) θ θ' =
      ∑ β : Endpoint E → G, ∑ β' : Endpoint E → G,
        if (IsTwistedBondConfig 1 β ∧ ∀ e : B, β (e.val, false) = θ e) ∧
          (IsTwistedBondConfig 1 β' ∧ ∀ e : B, β' (e.val, false) = θ' e) then
          ∑ σ, regionSiteWeight tail head a D β' σ * star (regionSiteWeight tail head a D β σ)
        else 0 := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, untwistedRegionMatrix, star_sum,
      Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β' _ => ?_
    by_cases h : IsTwistedBondConfig 1 β ∧ ∀ e : B, β (e.val, false) = θ e
    · by_cases h' : IsTwistedBondConfig 1 β' ∧ ∀ e : B, β' (e.val, false) = θ' e
      · rw [ite_eq_left ⟨h, h'⟩]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [ite_eq_left h, ite_eq_left h', mul_comm]
      · rw [ite_eq_right fun hk => h' hk.2]
        exact Finset.sum_eq_zero fun σ _ => by rw [ite_eq_right h', mul_zero]
    · rw [ite_eq_right fun hk => h hk.1]
      exact Finset.sum_eq_zero fun σ _ => by rw [ite_eq_right h, star_zero, zero_mul]
  -- For fixed boundary labels the assignments on `D` are constant.
  have hinner (C : ℂ) (β β' : Endpoint E → G) :
      (if (IsTwistedBondConfig 1 β ∧ ∀ e : B, β (e.val, false) = θ e) ∧
          (IsTwistedBondConfig 1 β' ∧ ∀ e : B, β' (e.val, false) = θ' e) then
        C * ∑ k : {v // v ∈ D} → G,
          (if ∀ p (hp : endpointVertex tail head p ∈ D), β' p = k ⟨_, hp⟩ * β p
            then (1 : ℂ) else 0) else 0) =
        C * ∑ x : G, if (IsTwistedBondConfig 1 β ∧ ∀ e : B, β (e.val, false) = θ e) ∧
          (IsTwistedBondConfig 1 β' ∧ ∀ e : B, β' (e.val, false) = θ' e) ∧
          ∀ p, endpointVertex tail head p ∈ D → β' p = x * β p then 1 else 0 := by
    split_ifs with h
    · congr 1
      simp only [h, true_and]
      symm
      refine Finset.sum_of_injOn (fun x _ => x) (fun x _ y _ hxy => congrFun hxy ⟨o, ho⟩)
        (fun _ _ => Finset.mem_univ _) (fun k _ hk => ite_eq_right fun hp => hk ?_)
        fun _ _ => by simp
      refine ⟨k ⟨o, ho⟩, Finset.mem_univ _, funext fun v => ?_⟩
      let k' (v : V) : G := if h : v ∈ D then k ⟨v, h⟩ else 1
      have hk' {v : V} (hv : v ∈ D) : k' v = k ⟨v, hv⟩ := dite_eq_left hv
      have := hconn k' (fun e ht hh => ?_) v.val v.property
      · rw [hk' v.property, hk' ho] at this
        exact this.symm
      · have e1 := hp (e, false) ht
        have e2 := hp (e, true) hh
        rw [h1 h.1.1, h1 h.2.1, e1] at e2
        rw [hk' ht, hk' hh]
        exact mul_right_cancel e2
    · rw [Finset.sum_eq_zero, mul_zero]
      exact fun x _ => ite_eq_right fun hk => h ⟨hk.1, hk.2.1⟩
  have hx (x : G) : (∑ β : Endpoint E → G, ∑ β' : Endpoint E → G,
      if (IsTwistedBondConfig 1 β ∧ ∀ e : B, β (e.val, false) = θ e) ∧
          (IsTwistedBondConfig 1 β' ∧ ∀ e : B, β' (e.val, false) = θ' e) ∧
          ∀ p, endpointVertex tail head p ∈ D → β' p = x * β p then (1 : ℂ) else 0) =
        N 1 * if θ' = x • θ then 1 else 0 := by
    have hb {β β' : Endpoint E → G} (h : IsTwistedBondConfig 1 β)
        (h' : IsTwistedBondConfig 1 β')
        (hp : ∀ p, endpointVertex tail head p ∈ D → β' p = x * β p) (e : B) :
        β' (e.val, false) = x * β (e.val, false) := by
      by_cases ht : tail e.val ∈ D
      · exact hp (e.val, false) ht
      · have hh : head e.val ∈ D := by
          by_contra hh
          exact e.property ⟨fun h => (ht h).elim, fun h => (hh h).elim⟩
        rw [← h1 h, ← h1 h']
        exact hp (e.val, true) hh
    split_ifs with hθ
    · rw [mul_one, ← hN θ, Nat.cast_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Nat.cast_sum, ← (mulLabels fun _ => x).sum_comp]
      refine Finset.sum_congr rfl fun β' _ => ?_
      rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      have htw : IsTwistedBondConfig 1 (mulLabels (fun _ => x) β') ↔
          IsTwistedBondConfig 1 β' := by
        refine forall_congr' fun e => ?_
        change x * _ = 1 * (x * _) ↔ _ = 1 * _
        rw [one_mul, one_mul]
        exact mul_right_inj _
      have hag : (∀ p, endpointVertex tail head p ∈ D → mulLabels (fun _ => x) β' p = x * β p) ↔
          ∀ p, endpointVertex tail head p ∈ D → β' p = β p :=
        forall_congr' fun p => imp_congr_right fun _ => mul_right_inj x
      refine ite_congr (propext ⟨fun h => ⟨h.1.1, htw.mp h.2.1.1, h.1.2, hag.mp h.2.2⟩,
        fun h => ⟨⟨h.1, h.2.2.1⟩, ⟨htw.mpr h.2.1, fun e => ?_⟩, hag.mpr h.2.2.2⟩⟩)
        (fun _ => rfl) fun _ => rfl
      rw [hb h.1 (htw.mpr h.2.1) (hag.mpr h.2.2.2) e, h.2.2.1 e, hθ]
      rfl
    · rw [mul_zero]
      refine Finset.sum_eq_zero fun β _ => Finset.sum_eq_zero fun β' _ => ite_eq_right fun h => ?_
      refine hθ (funext fun e => ?_)
      rw [← h.2.1.2 e, hb h.1.1 h.2.1.1 h.2.2 e, h.1.2 e]
      rfl
  rw [expand]
  simp only [sum_regionSiteWeight_mul_star hgram, forall_siteBondLabels_iff]
  simp only [hinner, ← Finset.mul_sum]
  rw [Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_natCast, mul_assoc]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_congr rfl fun x _ => hx x]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun β _ => Finset.sum_comm

/-- **The common reduced density of twisted regular networks.** Let the bonds inside `D` connect
its sites, let every twist in `U` be removable on them, and let every intertwiner of two twists in
`U` on the bonds outside `D` extend to all bonds. Then all nonzero superpositions of the states
twisted by elements of `U` have the same normalized reduced density on `D`. For `n + 1` crossing
bonds its rank is `|G| ^ n`, its spectrum is flat, and all its entropies are `n * log |G|`.
Source: SCP10, Theorem 6.9, lines 1935–1990 and 2027–2076. -/
theorem exists_twistedCutMatrix_common_density [DecidableEq P] {c : V → ℝ} (hc : ∀ v, 0 < c v)
    (hinv : ∀ v (x : G) η s, a v (x • η) s = a v η s)
    (hgram : ∀ v η η', ∑ s, a v η s * star (a v η' s) =
      (c v : ℂ) * ∑ x : G, if η = x • η' then 1 else 0)
    (D : Finset V) {o : V} (ho : o ∈ D)
    (hconn : ∀ k : V → G, (∀ e, tail e ∈ D → head e ∈ D → k (tail e) = k (head e)) →
      ∀ v ∈ D, k v = k o)
    (U : Set (E → G))
    (hflat : ∀ u ∈ U, ∃ κ : V → G, ∀ e, tail e ∈ D → head e ∈ D → u e * κ (tail e) = κ (head e))
    (hext : ∀ u ∈ U, ∀ u' ∈ U, ∀ k : V → G, IsOuterIntertwiner tail head D u u' k →
      ∃ K : V → G, (∀ v, v ∉ D → K v = k v) ∧ ∀ e, u e * K (tail e) = K (head e) * u' e)
    {n : ℕ} (e : {e // IsCrossingBond tail head D e} ≃ Fin (n + 1)) :
    ∃ ρ : Matrix ({v // v ∈ D} → P) ({v // v ∈ D} → P) ℂ,
      ρ.PosSemidef ∧ ρ.trace = 1 ∧ ρ.rank = Fintype.card G ^ n ∧
      ρ * ρ = ((Fintype.card G : ℂ) ^ n)⁻¹ • ρ ∧
      (∃ hρ : ρ.IsHermitian, vonNeumannEntropy ρ hρ = n * Real.log (Fintype.card G : ℝ) ∧
        ∀ α : ℝ, 0 ≤ α → renyiEntropy ρ hρ α = n * Real.log (Fintype.card G : ℝ)) ∧
      ∀ {I : Type*} [Fintype I] (u : I → E → G) (_ : ∀ i, u i ∈ U) (μ : I → ℂ),
        let M := ∑ i, μ i • twistedCutMatrix tail head a (u i) D
        M ≠ 0 → 0 < (M * Mᴴ).trace ∧ (M * Mᴴ).trace⁻¹ • (M * Mᴴ) = ρ := by
  let T := untwistedRegionMatrix tail head a D
  obtain ⟨m, hm, hT⟩ := exists_gram_untwistedRegionMatrix hc hgram D ho hconn
  let T' : Matrix ({v // v ∈ D} → P) (Fin (n + 1) → G) ℂ :=
    T.submatrix (Equiv.refl _) (Equiv.arrowCongr e (Equiv.refl G)).symm
  have hq : 0 < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let r : ℝ := m * Fintype.card G
  have hr : 0 < r := mul_pos hm hq
  have hgramT : T'ᴴ * T' = (r : ℂ) • regularBoundaryProjector (n + 1) := by
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
    ext θ θ'
    rw [Matrix.submatrix_apply, hT, Matrix.smul_apply, ← regularLegProjector_fin,
      regularLegProjector_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_natCast,
      mul_assoc, mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    congr 1
    refine Fintype.sum_equiv (Equiv.inv G) _ _ fun x =>
      ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
    rw [Equiv.inv_apply, eq_inv_smul_iff, eq_comm]
    constructor
    · intro h
      funext i
      simpa using congrFun h (e.symm i)
    · intro h
      funext i
      exact congrFun h (e i)
  let A := normalizedRegularBoundaryMap r T'
  have hA := normalizedRegularBoundaryMap_conjTranspose_mul n T' hr hgramT
  let ρ := physicalRegularBoundaryDensity n A
  have hpsd : ρ.PosSemidef := physicalRegularBoundaryDensity_posSemidef n A
  have htr : ρ.trace = 1 := trace_physicalRegularBoundaryDensity n A hA
  have hrank : ρ.rank = Fintype.card G ^ n := rank_physicalRegularBoundaryDensity n A hA
  have hsq : ρ * ρ = ((Fintype.card G : ℂ) ^ n)⁻¹ • ρ :=
    physicalRegularBoundaryDensity_mul_self n A hA
  have hTproj : T' * regularBoundaryProjector (n + 1) = T' := by
    rw [← sub_eq_zero, ← Matrix.conjTranspose_mul_self_eq_zero]
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      regularBoundaryProjector_conjTranspose, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc T'ᴴ T', hgramT]
    simp only [Matrix.smul_mul, Matrix.mul_smul, regularBoundaryProjector_mul_self, sub_self]
  obtain ⟨z, hz⟩ : ∃ z : ℂ, ρ = z • (T * Tᴴ) := by
    refine ⟨((Fintype.card G : ℂ) ^ n)⁻¹ * (star (Real.sqrt r : ℂ)⁻¹ * (Real.sqrt r : ℂ)⁻¹), ?_⟩
    have hTT : T' * T'ᴴ = T * Tᴴ := by
      rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
      rfl
    simp only [ρ, physicalRegularBoundaryDensity, physicalRegularBoundaryProjector, A,
      normalizedRegularBoundaryMap, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      hTproj, hTT, smul_smul]
  refine ⟨ρ, hpsd, htr, hrank, hsq, ⟨hpsd.isHermitian,
    vonNeumannEntropy_physicalRegularBoundaryDensity n A hA, fun α hα => ?_⟩, ?_⟩
  · rw [← Real.log_pow]
    exact renyiEntropy_of_mul_self_eq_inv_smul_of_rank hpsd htr (pow_pos hq n) hα
      (by rw [hsq, Complex.ofReal_pow, Complex.ofReal_natCast]) (by rw [hrank, Nat.cast_pow])
  intro I _ u hu μ M hM
  have hpair (i j : I) : ∃ y : ℂ, twistedCutMatrix tail head a (u i) D *
      (twistedCutMatrix tail head a (u j) D)ᴴ = y • (T * Tᴴ) := by
    obtain ⟨y, hy⟩ := twistedCutMatrix_mul_conjTranspose hinv hgram D (u i) (u j)
      (hext _ (hu i) _ (hu j))
    obtain ⟨κ, hκ⟩ := hflat _ (hu j)
    refine ⟨y * (Fintype.card ({e // tail e ∉ D ∧ head e ∉ D} → G) : ℂ)⁻¹, ?_⟩
    rw [hy, pairKernel_eq_one hinv D (u j) κ hκ, ← card_smul_pairKernel hinv D, smul_smul,
      inv_mul_cancel_right₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  choose y hy using hpair
  have hMM : M * Mᴴ = (∑ i, ∑ j, μ i * star (μ j) * y i j) • (T * Tᴴ) := by
    simp only [M, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.sum_mul,
      Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, hy, smul_smul, Finset.sum_smul,
      Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    ring
  have hpos : 0 < (M * Mᴴ).trace :=
    lt_of_le_of_ne (Matrix.posSemidef_self_mul_conjTranspose M).trace_nonneg
      (Ne.symm (mt Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp hM))
  refine ⟨hpos, ?_⟩
  set w := ∑ i, ∑ j, μ i * star (μ j) * y i j
  have hne := hpos.ne'
  rw [hMM, Matrix.trace_smul, smul_eq_mul] at hne
  have hzt : z * (T * Tᴴ).trace = 1 := by rw [← smul_eq_mul, ← Matrix.trace_smul, ← hz, htr]
  rw [hMM, hz, Matrix.trace_smul, smul_eq_mul, smul_smul, mul_inv, mul_right_comm,
    inv_mul_cancel₀ (left_ne_zero_of_mul hne), one_mul, eq_inv_of_mul_eq_one_left hzt]

end TNLean.PEPS
