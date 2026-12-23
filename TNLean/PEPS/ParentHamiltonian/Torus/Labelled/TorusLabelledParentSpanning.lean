/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.PEPS.ParentHamiltonian.Torus.Labelled.TorusLabelledFluxDetection
import TNLean.PEPS.Injectivity.CutSpace.DependentCutCoefficientSupport

/-!
# Spanning of the labelled-bond torus plaquette parent kernel (`width, height ≥ 2`)

For every finite group `G`, every semi-regular representation `U`, every `G`-injective four-leg
site tensor `a`, and every labelled-bond torus `TorusLabelledBond width height` with
`width, height ≥ 2` (including parallel-bond tori `2 × 2`, `2 × h`, and `w × 2`), every vector in
the common kernel of any family of positive four-spin labelled plaquette parent interactions lies
in the span of the commuting torus closures `torusGClosure U a g h` (`Commute g h`).

The proof applies local `G`-injective left inverses at all sites to map an arbitrary parent ground
vector `Ψ` into the canonical averaging space. Each four-spin plaquette ground-space condition
places the exposed vector `χ` in the dependent-bond cut space leaving the four internal labelled
bonds of that plaquette uncut. Since these uncut plaquette bonds cover every labelled bond of the
torus, `χ` expands coherently in the bond-representation product basis; each plaquette cut forces
all non-flat bond-label coefficients to vanish; and gauge reduction of flat labelled-bond
assignments to commuting seam closures reconstructs `Ψ` in the commuting closure span.

No `width, height ≥ 3` restriction, no `G`-isometry, and no unitarity hypothesis on `U` is used.

Source: Schuch, Cirac, and Pérez-García (SCP10), arXiv:1001.3807, Theorems 5.5 and 5.7,
`Papers/1001.3807/paper_v3.tex`, lines 1421–1560.
-/

noncomputable section
open scoped BigOperators Matrix ComplexOrder
open TNLean.Network.DependentBondNetwork TNLean.PEPS.DependentBondNetwork

namespace TNLean.PEPS

/-! ### Labelled-bond plaquette cut geometry (`width, height ≥ 2`) -/

section PlaquetteCutGeometry

variable {width height : ℕ} [NeZero width] [NeZero height]
local notation "TV" => TorusVertex width height
local notation "TB" => TorusLabelledBond width height
local notation "tTail" => torusLabelledBondTail (width := width) (height := height)
local notation "tHead" => torusLabelledBondHead (width := width) (height := height)

/-- All labelled torus bonds outside the four internal bonds of plaquette `q`.
Source: SCP10, Theorems 5.5 and 5.7. -/
def torusLabelledPlaquetteCutBonds (q : TV) : Finset TB :=
  Finset.univ \ torusLabelledPlaquetteBonds q

@[simp]
theorem mem_torusLabelledPlaquetteCutBonds_iff (q : TV) (e : TB) :
    e ∈ torusLabelledPlaquetteCutBonds q ↔ e ∉ torusLabelledPlaquetteBonds q := by
  simp [torusLabelledPlaquetteCutBonds]

/-- Every labelled torus bond is uncut in the plaquette anchored at its base vertex. -/
theorem exists_not_mem_torusLabelledPlaquetteCutBonds (e : TB) :
    ∃ q : TV, e ∉ torusLabelledPlaquetteCutBonds q :=
  ⟨e.1, by rcases e with ⟨v, _ | _⟩ <;>
    simp [torusLabelledPlaquetteCutBonds, torusLabelledPlaquetteBonds]⟩

/-- If a bond-label assignment is a vertex coboundary on the four uncut bonds of plaquette `q`,
then it satisfies the native plaquette flatness relation at `q`, for all positive `width, height`.
Source: SCP10, Theorem 5.5, lines 1470–1514. -/
theorem torusLabelledPlaquette_flat_of_relative {G : Type*} [Group G]
    (p : TB → G) (r : TV → G) (q : TV)
    (hp : ∀ e, e ∉ torusLabelledPlaquetteCutBonds q →
      p e = r (tHead e) * (r (tTail e))⁻¹) :
    (torusLabelledBondPair p).2 (q.1 + 1, q.2) * (torusLabelledBondPair p).1 (q.1, q.2 + 1) =
      (torusLabelledBondPair p).1 q * (torusLabelledBondPair p).2 q := by
  change p ((q.1 + 1, q.2), true) * p ((q.1, q.2 + 1), false) = p (q, false) * p (q, true)
  rw [hp ((q.1 + 1, q.2), true) (by simp [torusLabelledPlaquetteBonds]),
    hp ((q.1, q.2 + 1), false) (by simp [torusLabelledPlaquetteBonds]),
    hp (q, false) (by simp [torusLabelledPlaquetteBonds]),
    hp (q, true) (by simp [torusLabelledPlaquetteBonds])]
  simp only [torusLabelledBondHead, torusLabelledBondTail, Bool.false_eq_true, ↓reduceIte,
    mul_assoc, inv_mul_cancel_left]

variable [Fact (1 < width)] [Fact (1 < height)]
local notation "PR" => torusLabelledPlaquetteRegion (width := width) (height := height)

omit [Fact (1 < width)] [Fact (1 < height)] in
private theorem outside_bond_mem_cutBonds (q v : TV) (hv : v ∉ PR q)
    (p : IncidentEndpoint tTail tHead v) :
    p.val.1 ∈ torusLabelledPlaquetteCutBonds q := by
  rw [mem_torusLabelledPlaquetteCutBonds_iff]
  intro he; apply hv; rw [← p.property]; rcases p with ⟨⟨e, b⟩, _⟩
  simp only [torusLabelledPlaquetteBonds, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl <;> cases b <;>
    simp [endpointVertex, torusLabelledBondHead, torusLabelledBondTail,
      torusLabelledPlaquetteRegion]

private def plaquetteOuterEndpointRaw (q : TV) : Fin 4 × Fin 2 → Endpoint TB
  | (0, 0) => (((q.1, q.2 - 1), true), false)
  | (0, 1) => (((q.1 - 1, q.2), false), true)
  | (1, 0) => (((q.1 + 1, q.2), false), false)
  | (1, 1) => (((q.1 + 1, q.2 - 1), true), false)
  | (2, 0) => (((q.1 + 1, q.2 + 1), true), true)
  | (2, 1) => (((q.1 + 1, q.2 + 1), false), false)
  | (3, 0) => (((q.1, q.2 + 1), true), true)
  | (3, 1) => (((q.1 - 1, q.2 + 1), false), true)

private def plaquetteOuterEndpoint (q : TV) (p : Fin 4 × Fin 2) :
    CutEndpoint (torusLabelledPlaquetteCutBonds q) :=
  (⟨(plaquetteOuterEndpointRaw q p).1, by
      rcases q with ⟨x, y⟩; rcases p with ⟨i, j⟩
      fin_cases i <;> fin_cases j <;>
        simp [plaquetteOuterEndpointRaw, torusLabelledPlaquetteCutBonds,
          torusLabelledPlaquetteBonds, sub_eq_add_neg]⟩,
    (plaquetteOuterEndpointRaw q p).2)

private def plaquetteCutEndpointToSum (q : TV)
    (p : CutEndpoint (torusLabelledPlaquetteCutBonds q)) :
    (Fin 4 × Fin 2) ⊕ (Σ v : {v : TV // v ∉ PR q}, IncidentEndpoint tTail tHead v.val) :=
  let ep : Endpoint TB := (p.1.val, p.2)
  let v : TV := endpointVertex tTail tHead ep
  if hv : v ∈ PR q then
    match (torusLabelledPlaquetteCorner q).symm ⟨v, hv⟩, p.1.val.2, p.2 with
    | 0, true, false => Sum.inl (0, 0)
    | 0, false, true => Sum.inl (0, 1)
    | 1, false, false => Sum.inl (1, 0)
    | 1, true, false => Sum.inl (1, 1)
    | 2, true, true => Sum.inl (2, 0)
    | 2, false, false => Sum.inl (2, 1)
    | 3, true, true => Sum.inl (3, 0)
    | 3, false, true => Sum.inl (3, 1)
    | _, _, _ => Sum.inl (0, 0)
  else
    Sum.inr ⟨⟨v, hv⟩, ⟨ep, rfl⟩⟩

private def plaquetteCutEndpointOfSum (q : TV) :
    (Fin 4 × Fin 2) ⊕ (Σ v : {v : TV // v ∉ PR q}, IncidentEndpoint tTail tHead v.val) →
      CutEndpoint (torusLabelledPlaquetteCutBonds q)
  | Sum.inl p => plaquetteOuterEndpoint q p
  | Sum.inr ⟨v, ep⟩ => (⟨ep.val.1, outside_bond_mem_cutBonds q v.val v.property ep⟩, ep.val.2)

private def plaquetteCutEndpointEquiv (q : TV) :
    CutEndpoint (torusLabelledPlaquetteCutBonds q) ≃
      (Fin 4 × Fin 2) ⊕ (Σ v : {v : TV // v ∉ PR q}, IncidentEndpoint tTail tHead v.val) where
  toFun := plaquetteCutEndpointToSum q
  invFun := plaquetteCutEndpointOfSum q
  left_inv p := by
    rcases p with ⟨⟨e, he⟩, b⟩
    dsimp only [plaquetteCutEndpointToSum]
    set v := endpointVertex tTail tHead (e, b)
    by_cases hv : v ∈ PR q
    · rw [dite_eq_left hv]
      have hvi_gen (i : Fin 4) (hi : (torusLabelledPlaquetteCorner q).symm ⟨v, hv⟩ = i) :
          v = (torusLabelledPlaquetteCorner q i).val := by
        rw [← hi]
        exact congrArg Subtype.val ((torusLabelledPlaquetteCorner q).apply_symm_apply ⟨v, hv⟩).symm
      generalize hi : (torusLabelledPlaquetteCorner q).symm ⟨v, hv⟩ = i
      have hvi := hvi_gen i hi
      have hep : (e, b) = (torusIncidentEndpoint v (e.2, b)).val :=
        (congrArg Subtype.val ((torusIncidentEndpointEquiv v).left_inv ⟨(e, b), rfl⟩)).symm
      rw [hvi] at hep
      have he' : e ∉ torusLabelledPlaquetteBonds q :=
        (mem_torusLabelledPlaquetteCutBonds_iff q e).mp he
      fin_cases i <;> cases hd : e.2 <;> cases hb : b
      all_goals
        dsimp only [Fin.isValue] at hep ⊢
        rw [hd, hb] at hep
        have he_eq : e = (torusIncidentEndpoint _ _).val.1 := congrArg Prod.fst hep
        simp only [torusLabelledPlaquetteCorner, Equiv.coe_fn_mk, torusIncidentEndpoint,
          add_sub_cancel_right] at he_eq
      all_goals
        first
        | (exfalso; apply he'; rw [he_eq]; simp [torusLabelledPlaquetteBonds]; done)
        | (apply Prod.ext
           · apply Subtype.ext
             simpa [plaquetteCutEndpointOfSum, plaquetteOuterEndpoint,
               plaquetteOuterEndpointRaw] using he_eq.symm
           · simp [plaquetteCutEndpointOfSum, plaquetteOuterEndpoint,
               plaquetteOuterEndpointRaw])
    · simp [hv, plaquetteCutEndpointOfSum, v]
  right_inv s := by
    rcases s with ⟨i, j⟩ | ⟨⟨v, hv⟩, ⟨⟨e, b⟩, hep⟩⟩
    · dsimp only [plaquetteCutEndpointOfSum, plaquetteCutEndpointToSum, plaquetteOuterEndpoint]
      have hvert : endpointVertex tTail tHead (plaquetteOuterEndpointRaw q (i, j)) =
          (torusLabelledPlaquetteCorner q i).val := by
        fin_cases i <;> fin_cases j <;>
          simp [plaquetteOuterEndpointRaw, endpointVertex, torusLabelledBondHead,
            torusLabelledBondTail, torusLabelledPlaquetteCorner]
      have hmem : endpointVertex tTail tHead (plaquetteOuterEndpointRaw q (i, j)) ∈ PR q :=
        hvert.symm ▸ (torusLabelledPlaquetteCorner q i).property
      rw [dite_eq_left hmem,
        show (⟨endpointVertex tTail tHead (plaquetteOuterEndpointRaw q (i, j)), hmem⟩ :
            {v : TV // v ∈ PR q}) = torusLabelledPlaquetteCorner q i from Subtype.ext hvert,
        (torusLabelledPlaquetteCorner q).symm_apply_apply]
      fin_cases i <;> fin_cases j <;> rfl
    · dsimp only [plaquetteCutEndpointOfSum, plaquetteCutEndpointToSum]
      have hnot : endpointVertex tTail tHead (e, b) ∉ PR q := by rwa [hep]
      rw [dite_eq_right hnot]
      dsimp only at hep; subst hep; rfl

private def plaquetteEndpointSplit (V : Type*) (q : TV) :
    EndpointConfig (fun _ : TB ↦ V) ≃
      (Fin 4 → V × V) ×
        ((Fin 4 × Fin 2 → V) ×
          ((v : {v : TV // v ∉ PR q}) → LocalConfig tTail tHead (fun _ ↦ V) v.val)) :=
  let e1 : EndpointConfig (fun _ : TB ↦ V) ≃
      ({p : Endpoint TB // p.1 ∈ torusLabelledPlaquetteBonds q} → V) ×
        ({p : Endpoint TB // p.1 ∉ torusLabelledPlaquetteBonds q} → V) :=
    Equiv.piEquivPiSubtypeProd (fun p : Endpoint TB ↦ p.1 ∈ torusLabelledPlaquetteBonds q)
      (fun _ ↦ V)
  let eInt : {p : Endpoint TB // p.1 ∈ torusLabelledPlaquetteBonds q} ≃ Fin 4 × Bool :=
    { toFun := fun p ↦ ((torusLabelledPlaquetteBondEquiv q).symm ⟨p.val.1, p.property⟩, p.val.2)
      invFun := fun z ↦ ⟨((torusLabelledPlaquetteBondEquiv q z.1).val, z.2),
        (torusLabelledPlaquetteBondEquiv q z.1).property⟩
      left_inv := fun ⟨⟨e, b⟩, he⟩ ↦ by simp
      right_inv := fun ⟨i, b⟩ ↦ by simp }
  let eIntFn : ({p : Endpoint TB // p.1 ∈ torusLabelledPlaquetteBonds q} → V) ≃ (Fin 4 → V × V) :=
    (eInt.arrowCongr (Equiv.refl V)).trans
      { toFun := fun f i ↦ (f (i, true), f (i, false))
        invFun := fun g z ↦ if z.2 then (g z.1).1 else (g z.1).2
        left_inv := fun f ↦ by funext ⟨i, b⟩; cases b <;> rfl
        right_inv := fun g ↦ by funext i; rfl }
  let eCutDom : {p : Endpoint TB // p.1 ∉ torusLabelledPlaquetteBonds q} ≃
      CutEndpoint (torusLabelledPlaquetteCutBonds q) :=
    { toFun := fun p ↦
        (⟨p.val.1, (mem_torusLabelledPlaquetteCutBonds_iff q p.val.1).mpr p.property⟩, p.val.2)
      invFun := fun p ↦
        ⟨(p.1.val, p.2), (mem_torusLabelledPlaquetteCutBonds_iff q p.1.val).mp p.1.property⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  let eSig :
      ((Σ v : {v : TV // v ∉ PR q}, IncidentEndpoint tTail tHead v.val) → V) ≃
        ((v : {v : TV // v ∉ PR q}) → LocalConfig tTail tHead (fun _ ↦ V) v.val) :=
    { toFun := fun f v ep ↦ f ⟨v, ep⟩
      invFun := fun g p ↦ g p.1 p.2
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eCutFn : ({p : Endpoint TB // p.1 ∉ torusLabelledPlaquetteBonds q} → V) ≃
      (Fin 4 × Fin 2 → V) ×
        ((v : {v : TV // v ∉ PR q}) → LocalConfig tTail tHead (fun _ ↦ V) v.val) :=
    ((eCutDom.trans (plaquetteCutEndpointEquiv q)).arrowCongr (Equiv.refl V)).trans
      ((Equiv.sumArrowEquivProdArrow _ _ V).trans (Equiv.prodCongr (Equiv.refl _) eSig))
  e1.trans (Equiv.prodCongr eIntFn eCutFn)

end PlaquetteCutGeometry

/-! ### Local inverse reconstruction and plaquette cut-space membership -/

section PlaquetteCutMembership

variable {width height : ℕ} [NeZero width] [NeZero height]
variable [Fact (1 < width)] [Fact (1 < height)]
variable {G V : Type*} [Group G] [Fintype G] [Fintype V] [DecidableEq V] {d : ℕ}
local notation "TV" => TorusVertex width height
local notation "TB" => TorusLabelledBond width height
local notation "tTail" => torusLabelledBondTail (width := width) (height := height)
local notation "tHead" => torusLabelledBondHead (width := width) (height := height)
local notation "PR" => torusLabelledPlaquetteRegion (width := width) (height := height)
local notation "RP" => RegionPhysicalConfig (d := d)

omit [Group G] [Fintype G] [DecidableEq V] in
/-- Every vector whose plaquette slices at `v` lie in `torusLabelledPlaquetteGroundSpace a v`
has every single-site physical slice at `v` in the range of `localSiteMap` at `v`. -/
theorem torusLabelledPlaquetteGroundSpace_singleSite_slice_mem_range
    (a : V → V → V → V → Fin d → ℂ) (v : TV) (Ψ : (TV → Fin d) → ℂ)
    (hslice : ∀ τ : RP (Finset.univ \ PR v),
      (fun σ ↦ Ψ (assembleRegionσ (PR v) σ τ)) ∈ torusLabelledPlaquetteGroundSpace a v)
    (η : TV → Fin d) :
    (fun s ↦ Ψ (Function.update η v s)) ∈
      LinearMap.range (localSiteMap tTail tHead (fun _ ↦ V) (torusLabelledSiteTensor a) v) := by
  classical
  let τ : RP (Finset.univ \ PR v) := fun w ↦ η w.val
  let σ₀ : RP (PR v) := fun w ↦ η w.val
  let L : (RP (PR v) → ℂ) →ₗ[ℂ] (Fin d → ℂ) :=
    { toFun := fun φ s ↦ φ (Function.update σ₀ (torusLabelledPlaquetteCorner v 0) s)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hupd : (fun s ↦ Ψ (Function.update η v s)) =
      L (fun σ ↦ Ψ (assembleRegionσ (PR v) σ τ)) := by
    funext s; change Ψ (Function.update η v s) = Ψ _
    congr 1; funext w
    by_cases hw : w ∈ PR v
    · rw [assembleRegionσ_mem (PR v) _ τ ⟨w, hw⟩]
      by_cases hvw : w = v
      · subst hvw
        have h0 : (⟨w, hw⟩ : {u : TV // u ∈ PR w}) = torusLabelledPlaquetteCorner w 0 := rfl
        rw [h0, Function.update_self, Function.update_self]
      · have hne : (⟨w, hw⟩ : {u : TV // u ∈ PR v}) ≠ torusLabelledPlaquetteCorner v 0 :=
          fun h ↦ hvw (congrArg Subtype.val h)
        rw [Function.update_of_ne hvw, Function.update_of_ne hne]
    · have hvw : w ≠ v := fun h ↦ hw (h ▸ (torusLabelledPlaquetteCorner v 0).property)
      rw [Function.update_of_ne hvw, assembleRegionσ_notMem (PR v) _ τ ⟨w, by simp [hw]⟩]
  rw [hupd]
  let Rng : Submodule ℂ (Fin d → ℂ) :=
    LinearMap.range (localSiteMap tTail tHead (fun _ ↦ V) (torusLabelledSiteTensor a) v)
  have hle : torusLabelledPlaquetteGroundSpace a v ≤ Rng.comap L := by
    rw [torusLabelledPlaquetteGroundSpace, Submodule.span_le]
    rintro _ ⟨θ, rfl⟩
    change L (torusLabelledPlaquetteOpenWeight a v θ) ∈ Rng
    have hsum : L (torusLabelledPlaquetteOpenWeight a v θ) =
        ∑ x : Fin 4 → V,
          (∏ i ∈ Finset.univ.erase (0 : Fin 4),
            let c := plaquetteCornerTuple θ x i
            a c.1 c.2.1 c.2.2.1 c.2.2.2 (σ₀ (torusLabelledPlaquetteCorner v i))) •
          (localSiteMap tTail tHead (fun _ ↦ V) (torusLabelledSiteTensor a) v
            (Pi.single ((torusLocalTupleEquiv v).symm (plaquetteCornerTuple θ x 0)) 1)) := by
      funext s
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, torusLabelledPlaquetteOpenWeight,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, localSiteMap_apply, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        torusLabelledSiteTensor, Equiv.apply_symm_apply]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin 4)), Function.update_self, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hne : torusLabelledPlaquetteCorner v i ≠ torusLabelledPlaquetteCorner v 0 :=
        fun h ↦ (Finset.ne_of_mem_erase hi) ((torusLabelledPlaquetteCorner v).injective h)
      rw [Function.update_of_ne hne]
    rw [hsum]
    exact Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem _ _ ⟨_, rfl⟩
  exact hle (hslice τ)

private def plaquetteHalfAvgSite (U : G →* Matrix V V ℂ) (q : TV) (v : TV)
    (η s : LocalConfig tTail tHead (fun _ ↦ V) v) : ℂ :=
  if v ∈ PR q then
    DependentBondNetwork.representationAveragingSite tTail tHead (fun _ ↦ V)
      (incidentRepresentation tTail tHead (fun _ ↦ V) (fun _ ↦ U)) v η s
  else
    identitySite tTail tHead (fun _ ↦ V) v η s

omit [Fact (1 < width)] [Fact (1 < height)] in
private theorem physicalMapSite_averaging_plaquetteHalfAvgSite (U : G →* Matrix V V ℂ) (q : TV) :
    DependentBondNetwork.physicalMapSite tTail tHead (fun _ ↦ V)
      (fun v ↦ LinearMap.toMatrix' (localSiteMap tTail tHead (fun _ ↦ V)
        (DependentBondNetwork.representationAveragingSite tTail tHead (fun _ ↦ V)
          (incidentRepresentation tTail tHead (fun _ ↦ V) (fun _ ↦ U))) v))
      (plaquetteHalfAvgSite U q) =
    DependentBondNetwork.representationAveragingSite tTail tHead (fun _ ↦ V)
      (incidentRepresentation tTail tHead (fun _ ↦ V) (fun _ ↦ U)) := by
  classical
  apply localSiteMap_family_injective
  intro v
  by_cases hv : v ∈ PR q
  · have hEq : localSiteMap tTail tHead (fun _ ↦ V) (plaquetteHalfAvgSite U q) v =
        localSiteMap tTail tHead (fun _ ↦ V)
          (DependentBondNetwork.representationAveragingSite tTail tHead (fun _ ↦ V)
            (incidentRepresentation tTail tHead (fun _ ↦ V) (fun _ ↦ U))) v := by
      unfold localSiteMap; congr 1; funext s η; simp [plaquetteHalfAvgSite, hv]
    rw [localSiteMap_physicalMapSite, hEq]
    change (LinearMap.toMatrix' _).mulVecLin ∘ₗ _ = _
    rw [LinearMap.mulVecLin_toMatrix', localSiteMap_representationAveragingSite]
    have hinv := (isGInjective_representationAveragingSite tTail tHead (fun _ ↦ V)
      (incidentRepresentation tTail tHead (fun _ ↦ V) (fun _ ↦ U)) v).invariant
    rw [localSiteMap_representationAveragingSite] at hinv
    exact LinearMap.ext fun x ↦ apply_averageMap_of_forall_comp_eq hinv x
  · ext x s
    simp only [localSiteMap_representationAveragingSite, Representation.averageMap,
      LinearMap.coe_comp, LinearMap.coe_single, Function.comp_apply, localSiteMap_apply,
      DependentBondNetwork.physicalMapSite, LinearMap.toMatrix'_apply, plaquetteHalfAvgSite, hv,
      ↓reduceIte, identitySite, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      Pi.single_apply, Finset.sum_ite_eq']

omit [Fintype V] [DecidableEq V] in
/-- At the `i`-th corner of a plaquette, the four local legs of a configuration with equal internal
bond labels carry the two internal and the two outer labels meeting that corner. -/
private theorem endpointSiteEquiv_plaquetteEndpointSplit_symm_corner (q : TV)
    (x : Fin 4 → V) (θ : Fin 4 × Fin 2 → V)
    (α : (v : {v : TV // v ∉ PR q}) → LocalConfig tTail tHead (fun _ ↦ V) v.val) (i : Fin 4) :
    endpointSiteEquiv tTail tHead (fun _ ↦ V)
        ((plaquetteEndpointSplit V q).symm (fun j ↦ (x j, x j), θ, α))
        (torusLabelledPlaquetteCorner q i).val =
      (torusLocalTupleEquiv (torusLabelledPlaquetteCorner q i).val).symm
        (plaquetteCornerTuple θ x i) := by
  let eCut := plaquetteCutEndpointEquiv (width := width) (height := height) q
  let eS := plaquetteEndpointSplit (width := width) (height := height) V q
  let eInt := torusLabelledPlaquetteBondEquiv (width := width) (height := height) q
  apply (torusLocalTupleEquiv (torusLabelledPlaquetteCorner q i).val).injective
  rw [Equiv.apply_symm_apply]
  let γ := eS.symm (fun j ↦ (x j, x j), θ, α)
  have hIn (j : Fin 4) (b : Bool) : γ ((eInt j).val, b) = x j := by
    cases b <;> simp [γ, eS, plaquetteEndpointSplit, eInt, (eInt j).property]
  have hOut (p : Fin 4 × Fin 2) : γ (plaquetteOuterEndpointRaw q p) = θ p := by
    have hnot : (plaquetteOuterEndpointRaw q p).1 ∉ torusLabelledPlaquetteBonds q :=
      (mem_torusLabelledPlaquetteCutBonds_iff q _).mp (plaquetteOuterEndpoint q p).1.property
    have hcut : eCut (plaquetteOuterEndpoint q p) = Sum.inl p :=
      eCut.apply_symm_apply (Sum.inl p)
    simpa [γ, eS, plaquetteEndpointSplit, eCut, plaquetteOuterEndpoint, hnot,
      Equiv.sumArrowEquivProdArrow] using
      congrArg (fun z ↦ Sum.elim θ (fun p ↦ α p.1 p.2) z) hcut
  have htuple (v : TV) :
      torusLocalTupleEquiv v (endpointSiteEquiv tTail tHead (fun _ ↦ V) γ v) =
        (γ ((v, true), true), γ ((v, false), false), γ (((v.1, v.2 - 1), true), false),
          γ (((v.1 - 1, v.2), false), true)) := rfl
  rw [htuple]
  have hsx : q.1 + 1 - 1 = q.1 := add_sub_cancel_right q.1 1
  have hsy : q.2 + 1 - 1 = q.2 := add_sub_cancel_right q.2 1
  fin_cases i
  · change (γ (((q.1, q.2), true), true), γ (((q.1, q.2), false), false),
        γ (((q.1, q.2 - 1), true), false), γ (((q.1 - 1, q.2), false), true)) =
      (x 3, x 0, θ (0, 0), θ (0, 1))
    exact Prod.ext (hIn 3 true) (Prod.ext (hIn 0 false) (Prod.ext (hOut (0, 0)) (hOut (0, 1))))
  · change (γ (((q.1 + 1, q.2), true), true), γ (((q.1 + 1, q.2), false), false),
        γ (((q.1 + 1, q.2 - 1), true), false), γ (((q.1 + 1 - 1, q.2), false), true)) =
      (x 1, θ (1, 0), θ (1, 1), x 0)
    rw [hsx]
    exact Prod.ext (hIn 1 true) (Prod.ext (hOut (1, 0)) (Prod.ext (hOut (1, 1)) (hIn 0 true)))
  · change (γ (((q.1 + 1, q.2 + 1), true), true), γ (((q.1 + 1, q.2 + 1), false), false),
        γ (((q.1 + 1, q.2 + 1 - 1), true), false), γ (((q.1 + 1 - 1, q.2 + 1), false), true)) =
      (θ (2, 0), θ (2, 1), x 1, x 2)
    rw [hsx, hsy]
    exact Prod.ext (hOut (2, 0)) (Prod.ext (hOut (2, 1)) (Prod.ext (hIn 1 false) (hIn 2 true)))
  · change (γ (((q.1, q.2 + 1), true), true), γ (((q.1, q.2 + 1), false), false),
        γ (((q.1, q.2 + 1 - 1), true), false), γ (((q.1 - 1, q.2 + 1), false), true)) =
      (θ (3, 0), x 2, x 3, θ (3, 1))
    rw [hsy]
    exact Prod.ext (hOut (3, 0)) (Prod.ext (hIn 2 false) (Prod.ext (hIn 3 false) (hOut (3, 1))))

omit [Fintype V] [DecidableEq V] in
/-- At a site outside a plaquette, the local legs of a split endpoint configuration carry the
outside labels at that site. -/
private theorem endpointSiteEquiv_plaquetteEndpointSplit_symm_outside (q : TV)
    (ξ : Fin 4 → V × V) (θ : Fin 4 × Fin 2 → V)
    (α : (v : {v : TV // v ∉ PR q}) → LocalConfig tTail tHead (fun _ ↦ V) v.val)
    (v : {v : TV // v ∉ PR q}) :
    endpointSiteEquiv tTail tHead (fun _ ↦ V)
      ((plaquetteEndpointSplit V q).symm (ξ, θ, α)) v.val = α v := by
  let eCut := plaquetteCutEndpointEquiv (width := width) (height := height) q
  let eS := plaquetteEndpointSplit (width := width) (height := height) V q
  funext ep
  have hnot : ep.val.1 ∉ torusLabelledPlaquetteBonds q :=
    (mem_torusLabelledPlaquetteCutBonds_iff q ep.val.1).mp
        (outside_bond_mem_cutBonds q v.val v.property ep)
  change eS.symm (ξ, θ, α) ep.val = α v ep
  have hcut : eCut (⟨ep.val.1, outside_bond_mem_cutBonds q v.val v.property ep⟩, ep.val.2) =
      Sum.inr ⟨v, ep⟩ := eCut.apply_symm_apply (Sum.inr ⟨v, ep⟩)
  simp [eS, plaquetteEndpointSplit, eCut, hnot, hcut]

/-- If the physical maps `F` invert the site tensor up to averaging, then summing the averaged
corner tensors over the internal labels gives the image under `F` of the open plaquette weight. -/
private theorem sum_prod_representationAveragingSite_corner
    (U : G →* Matrix V V ℂ) (a : V → V → V → V → Fin d → ℂ)
    (F : (v : TV) → Matrix (LocalConfig tTail tHead (fun _ ↦ V) v) (Fin d) ℂ)
    (hF : DependentBondNetwork.physicalMapSite tTail tHead (fun _ ↦ V) F
        (torusLabelledSiteTensor a) =
      DependentBondNetwork.representationAveragingSite tTail tHead (fun _ ↦ V)
        (incidentRepresentation tTail tHead (fun _ ↦ V) (fun _ ↦ U)))
    (q : TV) (β : (v : TV) → LocalConfig tTail tHead (fun _ ↦ V) v)
    (θ : Fin 4 × Fin 2 → V) :
    (∑ x : Fin 4 → V, ∏ i : Fin 4,
      DependentBondNetwork.representationAveragingSite tTail tHead (fun _ ↦ V)
        (incidentRepresentation tTail tHead (fun _ ↦ V) (fun _ ↦ U))
        (torusLabelledPlaquetteCorner q i).val
        ((torusLocalTupleEquiv (torusLabelledPlaquetteCorner q i).val).symm
          (plaquetteCornerTuple θ x i))
        (β (torusLabelledPlaquetteCorner q i).val)) =
    ∑ σ : RP (PR q),
      (∏ i : Fin 4, F (torusLabelledPlaquetteCorner q i).val
        (β (torusLabelledPlaquetteCorner q i).val) (σ (torusLabelledPlaquetteCorner q i))) *
      torusLabelledPlaquetteOpenWeight a q θ σ := by
  have hstep (x : Fin 4 → V) :
      (∏ i : Fin 4,
        DependentBondNetwork.representationAveragingSite tTail tHead (fun _ ↦ V)
          (incidentRepresentation tTail tHead (fun _ ↦ V) (fun _ ↦ U))
          (torusLabelledPlaquetteCorner q i).val
          ((torusLocalTupleEquiv (torusLabelledPlaquetteCorner q i).val).symm
            (plaquetteCornerTuple θ x i))
          (β (torusLabelledPlaquetteCorner q i).val)) =
      ∑ σ : RP (PR q),
        (∏ i : Fin 4, F (torusLabelledPlaquetteCorner q i).val
          (β (torusLabelledPlaquetteCorner q i).val) (σ (torusLabelledPlaquetteCorner q i))) *
        ∏ i : Fin 4,
          let c := plaquetteCornerTuple θ x i
          a c.1 c.2.1 c.2.2.1 c.2.2.2 (σ (torusLabelledPlaquetteCorner q i)) := by
    have hFA (i : Fin 4) :
        DependentBondNetwork.representationAveragingSite tTail tHead (fun _ ↦ V)
          (incidentRepresentation tTail tHead (fun _ ↦ V) (fun _ ↦ U))
          (torusLabelledPlaquetteCorner q i).val
          ((torusLocalTupleEquiv (torusLabelledPlaquetteCorner q i).val).symm
            (plaquetteCornerTuple θ x i))
          (β (torusLabelledPlaquetteCorner q i).val) =
        ∑ t : Fin d, F (torusLabelledPlaquetteCorner q i).val
          (β (torusLabelledPlaquetteCorner q i).val) t *
          let c := plaquetteCornerTuple θ x i
          a c.1 c.2.1 c.2.2.1 c.2.2.2 t := by
      rw [← hF]
      simp [DependentBondNetwork.physicalMapSite, torusLabelledSiteTensor]
    simp_rw [hFA]
    rw [Fintype.prod_sum]
    let eReg : (Fin 4 → Fin d) ≃ RP (PR q) :=
      Equiv.piCongrLeft' (fun _ ↦ Fin d) (torusLabelledPlaquetteCorner q)
    refine Fintype.sum_equiv eReg _ _ fun s ↦ ?_
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [eReg, Equiv.piCongrLeft']
  simp_rw [hstep]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [torusLabelledPlaquetteOpenWeight, Finset.mul_sum]

omit [DecidableEq V] in
/-- If the plaquette slices of `Ψ` have open-weight coefficients `c`, then contracting the physical
maps `F` with these expansions gives the contraction of `F` with `Ψ` over all configurations. -/
private theorem sum_prod_mul_openWeight_expansion
    (a : V → V → V → V → Fin d → ℂ)
    (F : (v : TV) → Matrix (LocalConfig tTail tHead (fun _ ↦ V) v) (Fin d) ℂ)
    (q : TV) (Ψ : (TV → Fin d) → ℂ)
    (c : RP (Finset.univ \ PR q) → (Fin 4 × Fin 2 → V) → ℂ)
    (hc : ∀ τ σ, Ψ (assembleRegionσ (PR q) σ τ) =
      ∑ θ : Fin 4 × Fin 2 → V, c τ θ * torusLabelledPlaquetteOpenWeight a q θ σ)
    (β : (v : TV) → LocalConfig tTail tHead (fun _ ↦ V) v) :
    (∑ θ : Fin 4 × Fin 2 → V,
      (∑ τ : RP (Finset.univ \ PR q),
        (∏ v : {v : TV // v ∉ PR q}, F v.val (β v.val) (τ ⟨v.val, by simp [v.property]⟩)) *
            c τ θ) *
      ∑ σ : RP (PR q),
        (∏ i : Fin 4, F (torusLabelledPlaquetteCorner q i).val
          (β (torusLabelledPlaquetteCorner q i).val) (σ (torusLabelledPlaquetteCorner q i))) *
        torusLabelledPlaquetteOpenWeight a q θ σ) =
    ∑ p : RP (PR q) × RP (Finset.univ \ PR q),
      (∏ v : TV, F v (β v) (assembleRegionσ (PR q) p.1 p.2 v)) *
        Ψ (assembleRegionσ (PR q) p.1 p.2) := by
  rw [Fintype.sum_prod_type]
  have hinner (σ : RP (PR q)) (τ : RP (Finset.univ \ PR q)) :
      (∏ v : TV, F v (β v) (assembleRegionσ (PR q) σ τ v)) *
          Ψ (assembleRegionσ (PR q) σ τ) =
        ∑ θ : Fin 4 × Fin 2 → V,
          ((∏ v : {v : TV // v ∉ PR q}, F v.val (β v.val) (τ ⟨v.val, by simp [v.property]⟩)) *
              c τ θ) *
          ((∏ i : Fin 4, F (torusLabelledPlaquetteCorner q i).val
            (β (torusLabelledPlaquetteCorner q i).val) (σ (torusLabelledPlaquetteCorner q i))) *
            torusLabelledPlaquetteOpenWeight a q θ σ) := by
    rw [hc τ σ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    rw [← Fintype.prod_subtype_mul_prod_subtype (· ∈ PR q),
      Subsingleton.elim (Subtype.fintype _) (Finset.Subtype.fintype _),
      ← (torusLabelledPlaquetteCorner q).prod_comp]
    have h1 : (∏ i : Fin 4, F (torusLabelledPlaquetteCorner q i).val
          (β (torusLabelledPlaquetteCorner q i).val)
          (assembleRegionσ (PR q) σ τ (torusLabelledPlaquetteCorner q i).val)) =
        ∏ i : Fin 4, F (torusLabelledPlaquetteCorner q i).val
          (β (torusLabelledPlaquetteCorner q i).val) (σ (torusLabelledPlaquetteCorner q i)) :=
      Finset.prod_congr rfl fun i _ ↦ by
        rw [assembleRegionσ_mem (PR q) σ τ (torusLabelledPlaquetteCorner q i)]
    have h2 : (∏ v : {v : TV // v ∉ PR q}, F v.val (β v.val) (assembleRegionσ (PR q) σ τ v.val)) =
        ∏ v : {v : TV // v ∉ PR q}, F v.val (β v.val) (τ ⟨v.val, by simp [v.property]⟩) :=
      Finset.prod_congr rfl fun v _ ↦ by
        rw [assembleRegionσ_notMem (PR q) σ τ ⟨v.val, by simp [v.property]⟩]
    rw [h1, h2]; ring
  simp_rw [hinner]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [Finset.sum_comm]

private theorem plaquetteHalfAvgSite_cut_eq_exposed
    (U : G →* Matrix V V ℂ) (a : V → V → V → V → Fin d → ℂ)
    (F : (v : TV) → Matrix (LocalConfig tTail tHead (fun _ ↦ V) v) (Fin d) ℂ)
    (hF : DependentBondNetwork.physicalMapSite tTail tHead (fun _ ↦ V) F
        (torusLabelledSiteTensor a) =
      DependentBondNetwork.representationAveragingSite tTail tHead (fun _ ↦ V)
        (incidentRepresentation tTail tHead (fun _ ↦ V) (fun _ ↦ U)))
    (q : TV) (Ψ : (TV → Fin d) → ℂ)
    (hslice : ∀ τ : RP (Finset.univ \ PR q),
      (fun σ ↦ Ψ (assembleRegionσ (PR q) σ τ)) ∈ torusLabelledPlaquetteGroundSpace a q) :
    ∃ M : CutConfig (torusLabelledPlaquetteCutBonds q) (fun _ ↦ V) → ℂ,
      cutMap tTail tHead (fun _ ↦ V) (plaquetteHalfAvgSite U q)
        (torusLabelledPlaquetteCutBonds q) M =
      (Matrix.piKronecker F).mulVecLin Ψ := by
  classical
  have hcoeff : ∀ τ : RP (Finset.univ \ PR q),
      ∃ c : (Fin 4 × Fin 2 → V) → ℂ, ∀ σ,
        Ψ (assembleRegionσ (PR q) σ τ) =
          ∑ θ : Fin 4 × Fin 2 → V, c θ * torusLabelledPlaquetteOpenWeight a q θ σ := by
    intro τ
    obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (hslice τ)
    rw [Finsupp.sum_fintype f _ (by intro _; simp)] at hf
    refine ⟨fun θ ↦ f θ, fun σ ↦ ?_⟩
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hf.symm σ
  choose c hc using hcoeff
  let eCut := plaquetteCutEndpointEquiv (width := width) (height := height) q
  let M : CutConfig (torusLabelledPlaquetteCutBonds q) (fun _ ↦ V) → ℂ := fun η ↦
    ∑ τ : RP (Finset.univ \ PR q),
      (∏ v : {v : TV // v ∉ PR q},
        F v.val (fun ep ↦ η (eCut.symm (Sum.inr ⟨v, ep⟩))) (τ ⟨v.val, by simp [v.property]⟩)) *
      c τ (fun p ↦ η (eCut.symm (Sum.inl p)))
  refine ⟨M, ?_⟩
  funext β
  let eS := plaquetteEndpointSplit (width := width) (height := height) V q
  let eInt := torusLabelledPlaquetteBondEquiv (width := width) (height := height) q
  change cutCoeff tTail tHead (fun _ ↦ V) (plaquetteHalfAvgSite U q)
    (torusLabelledPlaquetteCutBonds q) M β = _
  unfold cutCoeff
  rw [← eS.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type]
  have hweight (ξ : Fin 4 → V × V) (θ : Fin 4 × Fin 2 → V)
      (α : (v : {v : TV // v ∉ PR q}) → LocalConfig tTail tHead (fun _ ↦ V) v.val) :
      cutInteriorWeight (fun _ : TB ↦ V) (torusLabelledPlaquetteCutBonds q)
          (eS.symm (ξ, θ, α)) =
        ∏ i : Fin 4, (1 : Matrix V V ℂ) (ξ i).1 (ξ i).2 := by
    unfold cutInteriorWeight
    rw [← Fintype.prod_subtype_mul_prod_subtype (· ∈ torusLabelledPlaquetteBonds q)]
    rw [Finset.prod_eq_one (s := Finset.univ)
      (f := fun e : {e : TB // e ∉ torusLabelledPlaquetteBonds q} ↦
        if e.val ∈ torusLabelledPlaquetteCutBonds q then (1 : ℂ)
        else (1 : Matrix V V ℂ) (eS.symm (ξ, θ, α) (e.val, true))
            (eS.symm (ξ, θ, α) (e.val, false)))
      (fun e _ ↦ by simp [e.property]), mul_one,
      Subsingleton.elim (Subtype.fintype _) (Finset.Subtype.fintype _), ← eInt.prod_comp]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [mem_torusLabelledPlaquetteCutBonds_iff, (eInt i).property, not_true_eq_false,
        ↓reduceIte]
    have ht : eS.symm (ξ, θ, α) ((eInt i).val, true) = (ξ i).1 := by
      simp [eS, plaquetteEndpointSplit, eInt, (eInt i).property]
    have hf : eS.symm (ξ, θ, α) ((eInt i).val, false) = (ξ i).2 := by
      simp [eS, plaquetteEndpointSplit, eInt, (eInt i).property]
    rw [ht, hf]
  have hM (ξ : Fin 4 → V × V) (θ : Fin 4 × Fin 2 → V)
      (α : (v : {v : TV // v ∉ PR q}) → LocalConfig tTail tHead (fun _ ↦ V) v.val) :
      M (cutRestriction (fun _ : TB ↦ V) (torusLabelledPlaquetteCutBonds q)
          (eS.symm (ξ, θ, α))) =
        ∑ τ : RP (Finset.univ \ PR q),
          (∏ v : {v : TV // v ∉ PR q}, F v.val (α v) (τ ⟨v.val, by simp [v.property]⟩)) *
              c τ θ := by
    dsimp only [M, cutRestriction]
    have h1 (p : Fin 4 × Fin 2) :
        eS.symm (ξ, θ, α) ((eCut.symm (Sum.inl p)).1.val, (eCut.symm (Sum.inl p)).2) = θ p := by
      have hnot : (eCut.symm (Sum.inl p)).1.val ∉ torusLabelledPlaquetteBonds q :=
        (mem_torusLabelledPlaquetteCutBonds_iff q _).mp (eCut.symm (Sum.inl p)).1.property
      simp [eS, plaquetteEndpointSplit, eCut, hnot]
    have h2 (v : {v : TV // v ∉ PR q}) (ep : IncidentEndpoint tTail tHead v.val) :
        eS.symm (ξ, θ, α)
            ((eCut.symm (Sum.inr ⟨v, ep⟩)).1.val, (eCut.symm (Sum.inr ⟨v, ep⟩)).2) = α v ep := by
      have hnot : (eCut.symm (Sum.inr ⟨v, ep⟩)).1.val ∉ torusLabelledPlaquetteBonds q :=
        (mem_torusLabelledPlaquetteCutBonds_iff q _).mp (eCut.symm (Sum.inr ⟨v, ep⟩)).1.property
      simp [eS, plaquetteEndpointSplit, eCut, hnot]
    simp_rw [h1, h2]
  simp_rw [hweight, hM]
  let ePair := Equiv.arrowProdEquivProdArrow (Fin 4) (fun _ ↦ V) (fun _ ↦ V)
  have hcollapse (θ : Fin 4 × Fin 2 → V)
      (α : (v : {v : TV // v ∉ PR q}) → LocalConfig tTail tHead (fun _ ↦ V) v.val) :
      (∑ ξ : Fin 4 → V × V,
        ((∑ τ : RP (Finset.univ \ PR q),
            (∏ v : {v : TV // v ∉ PR q}, F v.val (α v) (τ ⟨v.val, by simp [v.property]⟩)) * c τ θ) *
          ∏ i : Fin 4, (1 : Matrix V V ℂ) (ξ i).1 (ξ i).2) *
        ∏ v : TV, plaquetteHalfAvgSite U q v
          (endpointSiteEquiv tTail tHead (fun _ ↦ V) (eS.symm (ξ, θ, α)) v) (β v)) =
      ∑ x : Fin 4 → V,
        (∑ τ : RP (Finset.univ \ PR q),
            (∏ v : {v : TV // v ∉ PR q}, F v.val (α v) (τ ⟨v.val, by simp [v.property]⟩)) * c τ θ) *
        ∏ v : TV, plaquetteHalfAvgSite U q v
          (endpointSiteEquiv tTail tHead (fun _ ↦ V)
            (eS.symm (fun i ↦ (x i, x i), θ, α)) v) (β v) := by
    rw [← ePair.symm.sum_comp, Fintype.sum_prod_type]
    simp only [ePair, Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk, Matrix.one_apply,
      Fintype.prod_boole, ← funext_iff, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp_rw [hcollapse]
  have hprod_split (x : Fin 4 → V) (θ : Fin 4 × Fin 2 → V)
      (α : (v : {v : TV // v ∉ PR q}) → LocalConfig tTail tHead (fun _ ↦ V) v.val) :
      (∏ v : TV, plaquetteHalfAvgSite U q v
          (endpointSiteEquiv tTail tHead (fun _ ↦ V)
            (eS.symm (fun i ↦ (x i, x i), θ, α)) v) (β v)) =
        (∏ i : Fin 4,
          DependentBondNetwork.representationAveragingSite tTail tHead (fun _ ↦ V)
            (incidentRepresentation tTail tHead (fun _ ↦ V) (fun _ ↦ U))
            (torusLabelledPlaquetteCorner q i).val
            ((torusLocalTupleEquiv (torusLabelledPlaquetteCorner q i).val).symm
              (plaquetteCornerTuple θ x i))
            (β (torusLabelledPlaquetteCorner q i).val)) *
        if α = (fun (v : {v : TV // v ∉ PR q}) ↦ β v.val) then 1 else 0 := by
    rw [← Fintype.prod_subtype_mul_prod_subtype (· ∈ PR q)]
    congr 1
    · rw [Subsingleton.elim (Subtype.fintype _) (Finset.Subtype.fintype _),
        ← (torusLabelledPlaquetteCorner q).prod_comp]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [plaquetteHalfAvgSite, (torusLabelledPlaquetteCorner q i).property, ↓reduceIte]
      congr 1
      exact endpointSiteEquiv_plaquetteEndpointSplit_symm_corner q x θ α i
    · have hout (v : {v : TV // v ∉ PR q}) :
          plaquetteHalfAvgSite U q v.val
            (endpointSiteEquiv tTail tHead (fun _ ↦ V)
              (eS.symm (fun i ↦ (x i, x i), θ, α)) v.val) (β v.val) =
            if α v = β v.val then 1 else 0 := by
        rw [endpointSiteEquiv_plaquetteEndpointSplit_symm_outside]
        simp [plaquetteHalfAvgSite, v.property, identitySite]
      simp [hout, Fintype.prod_boole, ← funext_iff]
  simp_rw [hprod_split, ← mul_assoc, mul_ite, mul_one, mul_zero]
  have hcollapse_out (θ : Fin 4 × Fin 2 → V) :
      (∑ α : (v : {v : TV // v ∉ PR q}) → LocalConfig tTail tHead (fun _ ↦ V) v.val,
        ∑ x : Fin 4 → V,
          if α = (fun (v : {v : TV // v ∉ PR q}) ↦ β v.val) then
            (∑ τ : RP (Finset.univ \ PR q),
                (∏ v : {v : TV // v ∉ PR q}, F v.val (α v) (τ ⟨v.val, by simp [v.property]⟩)) *
                    c τ θ) *
            ∏ i : Fin 4,
              DependentBondNetwork.representationAveragingSite tTail tHead (fun _ ↦ V)
                (incidentRepresentation tTail tHead (fun _ ↦ V) (fun _ ↦ U))
                (torusLabelledPlaquetteCorner q i).val
                ((torusLocalTupleEquiv (torusLabelledPlaquetteCorner q i).val).symm
                  (plaquetteCornerTuple θ x i))
                (β (torusLabelledPlaquetteCorner q i).val)
          else 0) =
      (∑ τ : RP (Finset.univ \ PR q),
          (∏ v : {v : TV // v ∉ PR q}, F v.val (β v.val) (τ ⟨v.val, by simp [v.property]⟩)) *
              c τ θ) *
      ∑ x : Fin 4 → V, ∏ i : Fin 4,
        DependentBondNetwork.representationAveragingSite tTail tHead (fun _ ↦ V)
          (incidentRepresentation tTail tHead (fun _ ↦ V) (fun _ ↦ U))
          (torusLabelledPlaquetteCorner q i).val
          ((torusLocalTupleEquiv (torusLabelledPlaquetteCorner q i).val).symm
            (plaquetteCornerTuple θ x i))
          (β (torusLabelledPlaquetteCorner q i).val) := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
  simp_rw [hcollapse_out]
  simp_rw [sum_prod_representationAveragingSite_corner U a F hF q β]
  rw [sum_prod_mul_openWeight_expansion a F q Ψ c hc β]
  have hcomp := (regionConfigEquiv (d := d) (PR q)).symm.sum_comp
    (fun η : TV → Fin d ↦ (∏ v : TV, F v (β v) (η v)) * Ψ η)
  simpa only [Matrix.mulVecLin_apply, Matrix.piKronecker_mulVec_apply, regionConfigEquiv,
    Equiv.coe_fn_symm_mk] using hcomp

/-- Applying local `G`-injective inverses to any vector satisfying all `2 × 2` labelled plaquette
ground-space constraints gives an exposed vector `χ` that reconstructs `Ψ`, is fixed by the
sitewise averaging projector, and lies in every plaquette cut space `cutSpace ... C_q`.
Source: SCP10, Theorems 5.5 and 5.7, lines 1421–1560. -/
theorem IsGInjective.exists_torusLabelledParent_exposed_cutSpace
    {U : G →* Matrix V V ℂ} {a : V → V → V → V → Fin d → ℂ}
    (ha : IsGInjective (torusLegRep U) (siteMap a))
    (Ψ : (TV → Fin d) → ℂ)
    (hslice : ∀ q : TV, ∀ τ : RP (Finset.univ \ PR q),
      (fun σ ↦ Ψ (assembleRegionσ (PR q) σ τ)) ∈ torusLabelledPlaquetteGroundSpace a q) :
    ∃ χ : ((v : TV) → LocalConfig tTail tHead (fun _ ↦ V) v) → ℂ,
      (Matrix.piKronecker (fun v ↦ LinearMap.toMatrix'
        (localSiteMap tTail tHead (fun _ ↦ V) (torusLabelledSiteTensor a) v))).mulVecLin χ = Ψ ∧
      averagingProjector tTail tHead (fun _ ↦ V)
        (incidentRepresentation tTail tHead (fun _ ↦ V) (fun _ ↦ U)) χ = χ ∧
      ∀ q : TV, χ ∈ cutSpace tTail tHead (fun _ ↦ V)
        (DependentBondNetwork.averagingSite tTail tHead (fun _ ↦ V) (fun _ ↦ U))
        (torusLabelledPlaquetteCutBonds q) := by
  have hA : ∀ v : TV, IsGInjective
      (incidentRepresentation tTail tHead (fun _ ↦ V) (fun _ ↦ U) v)
      (localSiteMap tTail tHead (fun _ ↦ V) (torusLabelledSiteTensor a) v) :=
    isGInjective_torusLabelledSiteTensor U a ha
  obtain ⟨F, hF⟩ := exists_physicalMap_to_representationAveragingSite tTail tHead (fun _ ↦ V)
    (incidentRepresentation tTail tHead (fun _ ↦ V) (fun _ ↦ U)) (torusLabelledSiteTensor a) hA
  have hFA (v : TV) :
      F v * LinearMap.toMatrix' (localSiteMap tTail tHead (fun _ ↦ V)
          (torusLabelledSiteTensor a) v) =
        LinearMap.toMatrix' (localSiteMap tTail tHead (fun _ ↦ V)
          (DependentBondNetwork.representationAveragingSite tTail tHead (fun _ ↦ V)
            (incidentRepresentation tTail tHead (fun _ ↦ V) (fun _ ↦ U))) v) := by
    have hcomp := localSiteMap_physicalMapSite tTail tHead (fun _ ↦ V) F
      (torusLabelledSiteTensor a) v
    rw [hF] at hcomp
    have hlin : (F v * LinearMap.toMatrix' (localSiteMap tTail tHead (fun _ ↦ V)
          (torusLabelledSiteTensor a) v)).mulVecLin =
        localSiteMap tTail tHead (fun _ ↦ V)
          (DependentBondNetwork.representationAveragingSite tTail tHead (fun _ ↦ V)
            (incidentRepresentation tTail tHead (fun _ ↦ V) (fun _ ↦ U))) v := by
      rw [Matrix.mulVecLin_mul, LinearMap.mulVecLin_toMatrix']; exact hcomp.symm
    rw [← hlin, Matrix.toMatrix'_mulVecLin]
  have hrec : (Matrix.piKronecker (fun v ↦ LinearMap.toMatrix' (localSiteMap tTail tHead (fun _ ↦ V)
        (torusLabelledSiteTensor a) v))).mulVecLin ((Matrix.piKronecker F).mulVecLin Ψ) = Ψ := by
    change Matrix.piKronecker _ *ᵥ (Matrix.piKronecker F *ᵥ Ψ) = Ψ
    rw [Matrix.mulVec_mulVec, Matrix.piKronecker_mul]
    refine Matrix.piKronecker_mulVec_eq_self_of_slice _ Ψ fun v η ↦ ?_
    obtain ⟨x, hx⟩ := torusLabelledPlaquetteGroundSpace_singleSite_slice_mem_range a v Ψ
      (hslice v) η
    have hAmat_eq (y : LocalConfig tTail tHead (fun _ ↦ V) v → ℂ) :
        localSiteMap tTail tHead (fun _ ↦ V) (torusLabelledSiteTensor a) v y =
        LinearMap.toMatrix' (localSiteMap tTail tHead (fun _ ↦ V)
          (torusLabelledSiteTensor a) v) *ᵥ y := by
      rw [← Matrix.mulVecLin_apply, LinearMap.mulVecLin_toMatrix']
    have hAvg_eq : LinearMap.toMatrix' (localSiteMap tTail tHead (fun _ ↦ V)
          (DependentBondNetwork.representationAveragingSite tTail tHead (fun _ ↦ V)
            (incidentRepresentation tTail tHead (fun _ ↦ V) (fun _ ↦ U))) v) *ᵥ x =
        (incidentRepresentation tTail tHead (fun _ ↦ V) (fun _ ↦ U) v).averageMap x := by
      rw [← Matrix.mulVecLin_apply, LinearMap.mulVecLin_toMatrix',
        localSiteMap_representationAveragingSite]
    rw [← hx]
    calc (LinearMap.toMatrix' (localSiteMap tTail tHead (fun _ ↦ V)
            (torusLabelledSiteTensor a) v) * F v) *ᵥ
            localSiteMap tTail tHead (fun _ ↦ V) (torusLabelledSiteTensor a) v x
        = (LinearMap.toMatrix' (localSiteMap tTail tHead (fun _ ↦ V)
            (torusLabelledSiteTensor a) v) * F v) *ᵥ
            (LinearMap.toMatrix' (localSiteMap tTail tHead (fun _ ↦ V)
              (torusLabelledSiteTensor a) v) *ᵥ x) := by rw [hAmat_eq x]
      _ = LinearMap.toMatrix' (localSiteMap tTail tHead (fun _ ↦ V)
            (torusLabelledSiteTensor a) v) *ᵥ
            ((F v * LinearMap.toMatrix' (localSiteMap tTail tHead (fun _ ↦ V)
              (torusLabelledSiteTensor a) v)) *ᵥ x) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = LinearMap.toMatrix' (localSiteMap tTail tHead (fun _ ↦ V)
            (torusLabelledSiteTensor a) v) *ᵥ
            ((incidentRepresentation tTail tHead (fun _ ↦ V) (fun _ ↦ U) v).averageMap x) := by
          rw [hFA v, hAvg_eq]
      _ = localSiteMap tTail tHead (fun _ ↦ V) (torusLabelledSiteTensor a) v
            ((incidentRepresentation tTail tHead (fun _ ↦ V) (fun _ ↦ U) v).averageMap x) :=
          (hAmat_eq _).symm
      _ = localSiteMap tTail tHead (fun _ ↦ V) (torusLabelledSiteTensor a) v x :=
          apply_averageMap_of_forall_comp_eq (hA v).invariant x
  have hfixed : averagingProjector tTail tHead (fun _ ↦ V)
        (incidentRepresentation tTail tHead (fun _ ↦ V) (fun _ ↦ U))
        ((Matrix.piKronecker F).mulVecLin Ψ) =
      (Matrix.piKronecker F).mulVecLin Ψ := by
    have hstep : (Matrix.piKronecker F).mulVecLin
          ((Matrix.piKronecker (fun v ↦ LinearMap.toMatrix' (localSiteMap tTail tHead (fun _ ↦ V)
            (torusLabelledSiteTensor a) v))).mulVecLin ((Matrix.piKronecker F).mulVecLin Ψ)) =
        (Matrix.piKronecker F).mulVecLin Ψ :=
      congrArg (Matrix.piKronecker F).mulVecLin hrec
    change Matrix.piKronecker F *ᵥ (Matrix.piKronecker _ *ᵥ _) = _ at hstep
    rw [Matrix.mulVec_mulVec, Matrix.piKronecker_mul] at hstep
    change Matrix.piKronecker _ *ᵥ _ = _
    simpa only [hFA] using hstep
  refine ⟨(Matrix.piKronecker F).mulVecLin Ψ, hrec, hfixed, fun q ↦ ?_⟩
  obtain ⟨M, hM⟩ := plaquetteHalfAvgSite_cut_eq_exposed U a F hF q Ψ (hslice q)
  refine ⟨M, ?_⟩
  have hproj := congrArg (averagingProjector tTail tHead (fun _ ↦ V)
    (incidentRepresentation tTail tHead (fun _ ↦ V) (fun _ ↦ U))) hM
  rw [hfixed] at hproj
  rw [← hproj, averagingProjector, physicalMap_cutMap]
  exact congrArg (fun S ↦ cutMap tTail tHead (fun _ ↦ V) S (torusLabelledPlaquetteCutBonds q) M)
    (physicalMapSite_averaging_plaquetteHalfAvgSite U q).symm

end PlaquetteCutMembership

/-! ### Global spanning of the labelled plaquette parent kernel (`width, height ≥ 2`) -/

section GlobalSpanning

variable {width height : ℕ} [NeZero width] [NeZero height]
variable [Fact (1 < width)] [Fact (1 < height)]
variable {G V : Type*} [Group G] [Fintype V] [DecidableEq V] {d : ℕ}
local notation "TV" => TorusVertex width height
local notation "TB" => TorusLabelledBond width height
local notation "tTail" => torusLabelledBondTail (width := width) (height := height)
local notation "tHead" => torusLabelledBondHead (width := width) (height := height)
local notation "PR" => torusLabelledPlaquetteRegion (width := width) (height := height)
local notation "RP" => RegionPhysicalConfig (d := d)

omit [Fact (1 < width)] [Fact (1 < height)] in
/-- Non-flat bond-label coefficients vanish on any canonical vector lying in all labelled
plaquette cut spaces, for all `width, height ≥ 2` and every semi-regular representation `U`.
Source: SCP10, Theorem 5.5, lines 1470–1514. -/
theorem bondCoefficientExtraction_eq_zero_of_mem_plaquetteCutSpaces_not_flat [Fintype G]
    (U : G →* Matrix V V ℂ)
    (hU : Representation.IsSemiRegular (Matrix.toLinAlgEquiv'.toMonoidHom.comp U))
    (p : TB → G)
    (hp : ¬ IsTorusFlat (torusLabelledBondPair p).1 (fun v ↦ ((torusLabelledBondPair p).2 v)⁻¹))
    {χ : ((v : TV) → LocalConfig tTail tHead (fun _ ↦ V) v) → ℂ}
    (hχ : ∀ q : TV, χ ∈ cutSpace tTail tHead (fun _ ↦ V)
      (DependentBondNetwork.averagingSite tTail tHead (fun _ ↦ V) (fun _ ↦ U))
      (torusLabelledPlaquetteCutBonds q)) :
    bondCoefficientExtraction tTail tHead (fun _ ↦ V) (fun _ ↦ U) p χ = 0 := by
  classical
  rw [isTorusFlat_iff_bond] at hp
  obtain ⟨q, hq⟩ := not_forall.mp hp
  by_contra hne
  obtain ⟨r, hr⟩ := exists_vertexLabels_of_bondCoefficientExtraction_ne_zero
    tTail tHead (fun _ ↦ V) (fun _ ↦ U) (fun _ ↦ hU)
    (torusLabelledPlaquetteCutBonds q) p (hχ q) hne
  exact hq (torusLabelledPlaquette_flat_of_relative p r q hr)

omit [Fact (1 < width)] [Fact (1 < height)] in
private theorem recover_flat_bondProduct_mem_commutingClosureSpan [Fintype G]
    {U : G →* Matrix V V ℂ} {a : V → V → V → V → Fin d → ℂ}
    (ha : IsGInjective (torusLegRep U) (siteMap a)) (p : TB → G)
    (hp : IsTorusFlat (torusLabelledBondPair p).1 (fun v ↦ ((torusLabelledBondPair p).2 v)⁻¹)) :
    (Matrix.piKronecker (fun v ↦ LinearMap.toMatrix'
        (localSiteMap tTail tHead (fun _ ↦ V) (torusLabelledSiteTensor a) v))).mulVecLin
      (averagingProjector tTail tHead (fun _ ↦ V)
        (incidentRepresentation tTail tHead (fun _ ↦ V) (fun _ ↦ U))
        (representationBondProduct tTail tHead (fun _ ↦ V) (fun _ ↦ U) p)) ∈
      Submodule.span ℂ (Set.range (fun q : {q : G × G // Commute q.1 q.2} ↦
        torusGClosure (width := width) (height := height) U a q.val.1 q.val.2)) := by
  obtain ⟨r, g, h, hgh, hr⟩ := exists_torusLabelledBondGauge_eq_closure p hp
  have hbare : representationBondProduct tTail tHead (fun _ ↦ V) (fun _ ↦ U) p =
      network tTail tHead (fun _ ↦ V) (identitySite tTail tHead (fun _ ↦ V))
        (fun e ↦ U (p e)) := by
    funext σ; rw [network_identitySite]; rfl
  have hnet : averagingProjector tTail tHead (fun _ ↦ V)
        (incidentRepresentation tTail tHead (fun _ ↦ V) (fun _ ↦ U))
        (representationBondProduct tTail tHead (fun _ ↦ V) (fun _ ↦ U) p) =
      network tTail tHead (fun _ ↦ V)
        (DependentBondNetwork.representationAveragingSite tTail tHead (fun _ ↦ V)
          (incidentRepresentation tTail tHead (fun _ ↦ V) (fun _ ↦ U)))
        (fun e ↦ U (torusLabelledClosure g h e)) := by
    rw [hbare, averagingProjector_network_identitySite]
    funext σ
    have hg := network_averagingSite_vertexGauge tTail tHead (fun _ ↦ V) (fun _ ↦ U) p r σ
    simp_rw [hr] at hg
    exact hg.symm
  have hrec_p : (Matrix.piKronecker (fun v ↦ LinearMap.toMatrix'
        (localSiteMap tTail tHead (fun _ ↦ V) (torusLabelledSiteTensor a) v))).mulVecLin
        (network tTail tHead (fun _ ↦ V)
          (DependentBondNetwork.representationAveragingSite tTail tHead (fun _ ↦ V)
            (incidentRepresentation tTail tHead (fun _ ↦ V) (fun _ ↦ U)))
          (fun e ↦ U (torusLabelledClosure g h e))) =
      torusGClosure (width := width) (height := height) U a g h := by
    rw [physicalMap_network,
      physicalMap_recover_representationAveragingSite tTail tHead (fun _ ↦ V)
        (incidentRepresentation tTail tHead (fun _ ↦ V) (fun _ ↦ U))
        (torusLabelledSiteTensor a)
        (fun v ↦ (isGInjective_torusLabelledSiteTensor U a ha v).invariant),
      torusGClosure_eq_torusLabelledNetworkState]
    unfold torusLabelledNetworkState
    congr 1; funext ⟨v, b⟩
    cases b <;> simp [torusLabelledBondMatrix, torusBondClosureLabels, torusLabelledClosure]
  rw [hnet, hrec_p]
  exact Submodule.subset_span ⟨⟨(g, h), hgh⟩, rfl⟩

/-- **Spanning of the labelled-bond plaquette parent kernel for all `width, height ≥ 2`
(semi-regular representation):** for any finite group `G`, any semi-regular virtual
representation `U` (no unitarity needed), any `G`-injective site tensor `a`, and any family of
positive four-spin labelled plaquette parent terms `P`, every vector in the total parent
Hamiltonian kernel lies in the span of commuting torus closures.
Source: SCP10, Theorem 5.7, `Papers/1001.3807/paper_v3.tex`, lines 1526–1560. -/
theorem IsGInjective.torusLabelledPlaquetteParent_le_commutingClosureSpan_of_isSemiRegular
    [Finite G] {U : G →* Matrix V V ℂ} {a : V → V → V → V → Fin d → ℂ}
    (ha : IsGInjective (torusLegRep U) (siteMap a))
    (hU : Representation.IsSemiRegular (Matrix.toLinAlgEquiv'.toMonoidHom.comp U))
    (P : (q : TV) → Matrix (RP (PR q)) (RP (PR q)) ℂ)
    (hP : ∀ q, IsTorusLabelledPlaquetteParent a q (P q)) :
    (Matrix.mulVecLin (ManyBody.Interaction.ofPlace (X := fun _ ↦ Fin d)
        torusLabelledPlaquetteRegion P).hamiltonian).ker ≤
      Submodule.span ℂ (Set.range (fun p : {p : G × G // Commute p.1 p.2} ↦
        torusGClosure (width := width) (height := height) U a p.val.1 p.val.2)) := by
  let := Fintype.ofFinite G
  intro Ψ hΨ
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hΨ
  have hpsd : ∀ q : TV,
      ((ManyBody.Interaction.ofPlace (X := fun _ ↦ Fin d)
        torusLabelledPlaquetteRegion P).term q).PosSemidef := fun q ↦ by
    change (ManyBody.place (X := fun _ ↦ Fin d) (PR q) (P q)).PosSemidef
    exact ManyBody.posSemidef_place (hP q).1
  have hlocal : ∀ q : TV, ManyBody.place (X := fun _ ↦ Fin d) (PR q) (P q) *ᵥ Ψ = 0 :=
    (ManyBody.Interaction.hamiltonian_mulVec_eq_zero_iff hpsd).mp hΨ
  have hslice : ∀ q : TV, ∀ τ : RP (Finset.univ \ PR q),
      (fun σ ↦ Ψ (assembleRegionσ (PR q) σ τ)) ∈ torusLabelledPlaquetteGroundSpace a q :=
    fun q ↦ (place_torusLabelledPlaquetteParent_mulVec_eq_zero_iff a q (hP q) Ψ).mp (hlocal q)
  obtain ⟨χ, hrec, hfixed, hcuts⟩ := ha.exists_torusLabelledParent_exposed_cutSpace Ψ hslice
  have hexpand := eq_sum_extracted_bondProducts_of_mem_cutSpaces tTail tHead (fun _ ↦ V)
    (fun _ ↦ U) (fun _ ↦ hU) torusLabelledPlaquetteCutBonds
    exists_not_mem_torusLabelledPlaquetteCutBonds hcuts
  have hproj : χ = ∑ p : TB → G,
      bondCoefficientExtraction tTail tHead (fun _ ↦ V) (fun _ ↦ U) p χ •
        averagingProjector tTail tHead (fun _ ↦ V)
          (incidentRepresentation tTail tHead (fun _ ↦ V) (fun _ ↦ U))
          (representationBondProduct tTail tHead (fun _ ↦ V) (fun _ ↦ U) p) := by
    conv_lhs => rw [← hfixed, hexpand]
    rw [map_sum]; simp_rw [map_smul]
  rw [← hrec, hproj, map_sum]
  refine Submodule.sum_mem _ fun p _ ↦ ?_
  rw [map_smul]
  rcases Classical.em
      (IsTorusFlat (torusLabelledBondPair p).1 (fun v ↦ ((torusLabelledBondPair p).2 v)⁻¹)) with
    hp | hp
  · exact Submodule.smul_mem _ _ (recover_flat_bondProduct_mem_commutingClosureSpan ha p hp)
  · rw [bondCoefficientExtraction_eq_zero_of_mem_plaquetteCutSpaces_not_flat U hU p hp hcuts,
      zero_smul]
    exact Submodule.zero_mem _

/-- **Spanning of the labelled-bond plaquette parent kernel for all `width, height ≥ 2`
(regular representation):** specialization of
`torusLabelledPlaquetteParent_le_commutingClosureSpan_of_isSemiRegular` to `leftRegularMatrix G`.
Source: SCP10, Theorem 5.7, lines 1526–1560. -/
theorem IsGInjective.torusLabelledPlaquetteParent_le_commutingClosureSpan
    [Fintype G] [DecidableEq G] {a : G → G → G → G → Fin d → ℂ}
    (ha : IsGInjective (torusLegRep (leftRegularMatrix G)) (siteMap a))
    (P : (q : TV) → Matrix (RP (PR q)) (RP (PR q)) ℂ)
    (hP : ∀ q, IsTorusLabelledPlaquetteParent a q (P q)) :
    (Matrix.mulVecLin (ManyBody.Interaction.ofPlace (X := fun _ ↦ Fin d)
        torusLabelledPlaquetteRegion P).hamiltonian).ker ≤
      Submodule.span ℂ (Set.range (fun p : {p : G × G // Commute p.1 p.2} ↦
        torusGClosure (width := width) (height := height)
          (leftRegularMatrix G) a p.val.1 p.val.2)) :=
  ha.torusLabelledPlaquetteParent_le_commutingClosureSpan_of_isSemiRegular
    (isSemiRegular_leftRegularMatrix (G := G)) P hP

end GlobalSpanning

end TNLean.PEPS
