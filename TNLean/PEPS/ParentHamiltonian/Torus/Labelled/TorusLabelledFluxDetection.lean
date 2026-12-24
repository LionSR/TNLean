/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Torus.Labelled.TorusLabelledPlaquetteParent
public import TNLean.PEPS.FundamentalTheorem.Normal.RegionInsertion.AbsorbedEquality
public import TNLean.PEPS.Injectivity.CutSpace.DependentBondLocalInverse
public import TNLean.PEPS.Injectivity.Regular.RegularTorusSite
public import QICLean.ManyBody.Hamiltonian.FrustrationFree

/-!
# Labelled-bond torus flux detection and small-torus ground-state membership (`width, height ≥ 2`)

Extends Schuch, Cirac, and Pérez-García (SCP10), Theorem 6.15, Lemma 6.14, and Theorem 5.5 from
simple-graph tori (`width, height ≥ 3`) to all labelled-bond tori `TorusLabelledBond width height`
with `width, height ≥ 2` (including parallel-bond tori `width = 2` or `height = 2`):
* Nonvanishing (`width, height ≥ 1`) of regular `G`-injective states, cuts, strings, and closures.
* Direct four-spin clockwise projective measurement (`width, height ≥ 2`) reading
  `ConjClasses.mk (torusBondPlaquetteHolonomy p q)` and fixing the ground space in `[1]`.
* Strict local plaquette parent detection, strictly positive energy, endpoint immobility, zero
  energy of closed loops, and `H_tot *ᵥ torusGClosure = 0 ↔ Commute g h` for all `w, h ≥ 2`.

Source: Schuch, Cirac, and Pérez-García (SCP10), arXiv:1001.3807, Theorem 5.5, Definition 5.6,
Definition 6.13, Lemma 6.14, and Theorem 6.15, local source lines 1440–1525 and 2174–2267.
-/

@[expose] public section

noncomputable section
open scoped BigOperators Matrix ComplexOrder MatrixOrder
open TNLean.Network.DependentBondNetwork TNLean.PEPS.DependentBondNetwork

namespace TNLean.PEPS

/-! ### Nonvanishing of regular labelled-bond torus states for all `width, height ≥ 1` -/

section LabelledNonvanishing

variable {width height : ℕ} [NeZero width] [NeZero height]
variable {G : Type*} [Group G]
local notation "TV" => TorusVertex width height
local notation "TB" => TorusLabelledBond width height

private theorem incidentMatrix_torusLabelled_eq {V : Type*} [Fintype V] [DecidableEq V]
    (U : G →* Matrix V V ℂ) (v : TV) (g : G)
    (σ η : LocalConfig torusLabelledBondTail torusLabelledBondHead (fun _ ↦ V) v) :
    incidentMatrix torusLabelledBondTail torusLabelledBondHead
        (fun _ ↦ V) (fun _ ↦ U) v g σ η =
      torusLegMatrix U g (torusLocalTupleEquiv v σ) (torusLocalTupleEquiv v η) := by
  classical
  unfold incidentMatrix
  rw [← (torusIncidentEndpointEquiv v).symm.prod_comp, Fintype.prod_prod_type]
  simp only [Fintype.prod_bool, torusIncidentEndpointEquiv, Equiv.coe_fn_symm_mk,
    torusIncidentEndpoint, Bool.false_eq_true, ↓reduceIte, torusLegMatrix, MonoidHom.coe_mk,
    OneHom.coe_mk, torusLegKernel_apply, torusLocalTupleEquiv, Equiv.coe_fn_mk]
  ring

/-- `G`-injectivity of a four-leg site tensor `a` transfers to every site of
`TorusLabelledBond width height` for all `width, height ≥ 1`. Source: SCP10, Definition 5.1. -/
theorem isGInjective_torusLabelledSiteTensor {V Phys : Type*} [Fintype V] [DecidableEq V]
    (U : G →* Matrix V V ℂ) (a : V → V → V → V → Phys → ℂ)
    (ha : IsGInjective (torusLegRep U) (siteMap a)) (v : TV) :
    IsGInjective
      (incidentRepresentation torusLabelledBondTail torusLabelledBondHead
        (fun _ ↦ V) (fun _ ↦ U) v)
      (localSiteMap torusLabelledBondTail torusLabelledBondHead
        (fun _ ↦ V) (torusLabelledSiteTensor a) v) := by
  classical
  let e := torusLocalTupleEquiv (width := width) (height := height) (V := V) v
  let L :
      (LocalConfig torusLabelledBondTail torusLabelledBondHead (fun _ ↦ V) v → ℂ) ≃ₗ[ℂ]
        (V × V × V × V → ℂ) := LinearEquiv.funCongrLeft ℂ ℂ e.symm
  have hmap : localSiteMap torusLabelledBondTail torusLabelledBondHead
      (fun _ ↦ V) (torusLabelledSiteTensor a) v = siteMap a ∘ₗ L.toLinearMap := by
    ext x s; simp only [LinearMap.comp_apply, localSiteMap_apply, siteMap_apply, L,
      LinearEquiv.coe_toLinearMap, LinearEquiv.funCongrLeft_apply]
    refine Fintype.sum_equiv e _ _ fun η ↦ ?_; simp [torusLabelledSiteTensor, e]
  have hinter (g : G) :
      L.toLinearMap ∘ₗ incidentRepresentation torusLabelledBondTail torusLabelledBondHead
        (fun _ ↦ V) (fun _ ↦ U) v g =
      torusLegRep U g ∘ₗ L.toLinearMap := by
    ext x c
    simp only [LinearMap.comp_apply, incidentRepresentation_apply, torusLegRep_apply, L,
      LinearEquiv.coe_toLinearMap, LinearEquiv.funCongrLeft_apply, Matrix.mulVec, dotProduct]
    refine Fintype.sum_equiv e _ _ fun η ↦ ?_
    dsimp only; rw [incidentMatrix_torusLabelled_eq]; simp [e]
  refine ⟨fun g ↦ ?_, fun x hx hzero ↦ ?_⟩
  · rw [hmap, LinearMap.comp_assoc, hinter g, ← LinearMap.comp_assoc, ha.invariant g]
  · have hLx : L x ∈ (torusLegRep U).invariants := fun g ↦ by
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hx g] using
        (LinearMap.congr_fun (hinter g) x).symm
    have h0 : siteMap a (L x) = 0 := by
      simpa only [hmap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] using hzero
    exact L.injective ((ha.injOn_invariants (L x) hLx h0).trans L.map_zero.symm)

variable [Fintype G] [DecidableEq G]

/-- Every regular `G`-injective labelled-bond torus PEPS contraction with arbitrary bond group
labels is nonzero, for all `width, height ≥ 1` (including `width = 2` or `height = 2`).
Source: SCP10, Definition 6.13 and Theorem 6.15. -/
theorem IsGInjective.torusLabelledRegular_state_ne_zero {d : ℕ}
    {a : G → G → G → G → Fin d → ℂ}
    (ha : IsGInjective (torusLegRep (leftRegularMatrix G)) (siteMap a))
    (p : TorusBondLabels width height G) :
    torusLabelledNetworkState a (torusLabelledBondMatrix (leftRegularMatrix G) p) ≠ 0 := by
  classical
  have : Invertible (Fintype.card G : ℂ) := Representation.invertibleFintypeCardComplex
  obtain ⟨F, hF⟩ := exists_physicalMap_to_representationAveragingSite
    torusLabelledBondTail torusLabelledBondHead (fun _ ↦ G) (Phys := fun _ : TV ↦ Fin d)
    (incidentRepresentation torusLabelledBondTail torusLabelledBondHead
      (fun _ ↦ G) (fun _ ↦ leftRegularMatrix G))
    (torusLabelledSiteTensor a) (isGInjective_torusLabelledSiteTensor (leftRegularMatrix G) a ha)
  intro hzero
  have havg : network torusLabelledBondTail torusLabelledBondHead (fun _ ↦ G)
      (DependentBondNetwork.averagingSite torusLabelledBondTail torusLabelledBondHead
        (fun _ ↦ G) (fun _ ↦ leftRegularMatrix G))
      (torusLabelledBondMatrix (leftRegularMatrix G) p) = 0 := by
    have h1 := physicalMap_network torusLabelledBondTail torusLabelledBondHead (fun _ ↦ G)
      (Phys := fun _ : TV ↦ Fin d) F (torusLabelledSiteTensor a)
      (torusLabelledBondMatrix (leftRegularMatrix G) p)
    have hnet : network torusLabelledBondTail torusLabelledBondHead (fun _ ↦ G)
        (torusLabelledSiteTensor a) (torusLabelledBondMatrix (leftRegularMatrix G) p) = 0 := hzero
    rw [hnet, map_zero, hF] at h1; exact h1.symm
  let lbl : TB → G := fun e ↦ if e.2 then p.2 e.1 else p.1 e.1
  let β₀ : EndpointConfig (fun _ : TB ↦ G) := fun pe ↦ if pe.2 then lbl pe.1 else 1
  let term (r : TV → G) : ℂ := ∏ e : TB,
    (leftRegularMatrix G (r (torusLabelledBondHead e)) *
      torusLabelledBondMatrix (leftRegularMatrix G) p e *
      leftRegularMatrix G (r (torusLabelledBondTail e))⁻¹) (β₀ (e, true)) (β₀ (e, false))
  have heval := congrFun havg
    (endpointSiteEquiv torusLabelledBondTail torusLabelledBondHead (fun _ ↦ G) β₀)
  rw [network_averagingSite, Equiv.symm_apply_apply] at heval
  have hfac : ((Fintype.card G : ℂ)⁻¹ ^ Fintype.card TV) ≠ 0 :=
    pow_ne_zero _ (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
  have hsum0 : ∑ r : TV → G, term r = 0 := (mul_eq_zero.mp heval).resolve_left hfac
  have hterm (r : TV → G) : term r =
      if ∀ e : TB, lbl e =
          r (torusLabelledBondHead e) * lbl e * (r (torusLabelledBondTail e))⁻¹
      then (1 : ℂ) else 0 := by
    have hB (e : TB) : torusLabelledBondMatrix (leftRegularMatrix G) p e =
        leftRegularMatrix G (lbl e) := by
      rcases e with ⟨v, _ | _⟩ <;> simp [torusLabelledBondMatrix, lbl]
    dsimp only [term]; simp_rw [hB, ← map_mul, leftRegularMatrix_apply]
    simp [β₀, Fintype.prod_boole]
  have hre : (0 : ℝ) < (∑ r : TV → G, term r).re := by
    rw [Complex.re_sum]
    have hnn : ∀ r ∈ (Finset.univ : Finset (TV → G)), 0 ≤ (term r).re := fun r _ ↦ by
      rw [hterm r]; split_ifs <;> norm_num
    have hone : (term 1).re = 1 := by rw [hterm 1]; simp
    calc (0 : ℝ) < 1 := by norm_num
      _ = (term 1).re := hone.symm
      _ ≤ _ := Finset.single_le_sum hnn (Finset.mem_univ (1 : TV → G))
  rw [hsum0, Complex.zero_re] at hre; exact lt_irrefl 0 hre

/-- Every regular `G`-injective dual flux-string state on the torus is nonzero for all
`width, height ≥ 1`. Source: SCP10, Definition 6.13 and Theorem 6.15. -/
theorem IsGInjective.torusLabelledDualFlux_state_ne_zero {d : ℕ}
    {a : G → G → G → G → Fin d → ℂ}
    (ha : IsGInjective (torusLegRep (leftRegularMatrix G)) (siteMap a))
    (g : G) {a₀ b₀ : TV} (p : TorusDualPath a₀ b₀) :
    torusDualFluxState (leftRegularMatrix G) (fun _ ↦ a) g p ≠ 0 := by
  rw [← torusLabelledNetworkState_dualFlux_eq_torusDualFluxState]
  exact ha.torusLabelledRegular_state_ne_zero (torusDualFluxLabels g p)

/-- Every regular `G`-injective torus closure `torusGClosure` is nonzero for all
`width, height ≥ 1` (including `2 × 2`, `2 × h`, `w × 2`). Source: SCP10, Theorem 5.5. -/
theorem IsGInjective.torusLabelledGClosure_ne_zero {d : ℕ}
    {a : G → G → G → G → Fin d → ℂ}
    (ha : IsGInjective (torusLegRep (leftRegularMatrix G)) (siteMap a)) (g h : G) :
    torusGClosure (width := width) (height := height) (leftRegularMatrix G) a g h ≠ 0 := by
  rw [torusGClosure_eq_torusLabelledNetworkState]
  exact ha.torusLabelledRegular_state_ne_zero (torusBondClosureLabels g h)

/-- Physical bipartition matrix of the regular labelled-bond torus state across a region `R`,
valid for all `width, height ≥ 1`. Source: SCP10, Theorem 6.15. -/
def torusLabelledRegularPhysicalCutMatrix {d : ℕ}
    (a : G → G → G → G → Fin d → ℂ) (p : TorusBondLabels width height G)
    (R : Finset TV) :
    Matrix (RegionPhysicalConfig (d := d) R)
      (RegionPhysicalConfig (d := d) (Finset.univ \ R)) ℂ :=
  fun σ τ ↦ torusLabelledNetworkState a (torusLabelledBondMatrix (leftRegularMatrix G) p)
    (assembleRegionσ R σ τ)

/-- Every physical cut matrix of a regular `G`-injective labelled-bond torus state is nonzero for
all `width, height ≥ 1`. Source: SCP10, Theorem 6.15. -/
theorem IsGInjective.torusLabelledRegular_cutMatrix_ne_zero {d : ℕ}
    {a : G → G → G → G → Fin d → ℂ}
    (ha : IsGInjective (torusLegRep (leftRegularMatrix G)) (siteMap a))
    (p : TorusBondLabels width height G) (R : Finset TV) :
    torusLabelledRegularPhysicalCutMatrix a p R ≠ 0 := by
  intro hz; apply ha.torusLabelledRegular_state_ne_zero p; funext η
  have h := congrFun (congrFun hz (fun w ↦ η w.val)) (fun w ↦ η w.val)
  simpa only [torusLabelledRegularPhysicalCutMatrix, assembleRegionσ_restrict,
    Matrix.zero_apply, Pi.zero_apply] using h

end LabelledNonvanishing

/-! ### Four-spin clockwise projective measurement for all `width, height ≥ 2` -/

section VirtualHolonomy

variable {G : Type*} [Group G]

/-- Gauge-invariant clockwise holonomy computed directly from the four virtual `(top, right, down,
left)` corner tuples around a `2 × 2` plaquette. Source: SCP10, Theorem 6.15, lines 2217–2267. -/
def plaquetteVirtualHolonomy (α : Fin 4 → G × G × G × G) : G :=
  (α 1).2.2.2⁻¹ * (α 1).1 * ((α 2).2.2.1⁻¹ * (α 2).2.2.2) *
    ((α 3).2.1⁻¹ * (α 3).2.2.1) * ((α 0).1⁻¹ * (α 0).2.1)

/-- Independent left `G`-translations on the four corner tuples leave `plaquetteVirtualHolonomy`
strictly invariant. Source: SCP10, Theorem 6.15. -/
theorem plaquetteVirtualHolonomy_smul (k : Fin 4 → G) (α : Fin 4 → G × G × G × G) :
    plaquetteVirtualHolonomy (fun i ↦ k i • α i) = plaquetteVirtualHolonomy α := by
  have h (g x y : G) : (g * x)⁻¹ * (g * y) = x⁻¹ * y := by simp [mul_assoc]
  change (k 1 * (α 1).2.2.2)⁻¹ * (k 1 * (α 1).1) *
      ((k 2 * (α 2).2.2.1)⁻¹ * (k 2 * (α 2).2.2.2)) *
      ((k 3 * (α 3).2.1)⁻¹ * (k 3 * (α 3).2.2.1)) *
      ((k 0 * (α 0).1)⁻¹ * (k 0 * (α 0).2.1)) = _
  rw [h, h, h, h]; rfl

/-- Every identity-bond open plaquette tuple `plaquetteCornerTuple θ x` has trivial holonomy. -/
theorem plaquetteVirtualHolonomy_plaquetteCornerTuple
    (θ : Fin 4 × Fin 2 → G) (x : Fin 4 → G) :
    plaquetteVirtualHolonomy (plaquetteCornerTuple θ x) = 1 := by
  simp [plaquetteVirtualHolonomy, plaquetteCornerTuple, mul_assoc]

private theorem plaquetteVirtualHolonomy_isConj_of_bonds {width height : ℕ}
    (p : TorusBondLabels width height G) (q : TorusVertex width height)
    (α : Fin 4 → G × G × G × G)
    (h0 : (α 1).2.2.2 = p.1 (q.1, q.2) * (α 0).2.1)
    (h1 : (α 1).1 = p.2 (q.1 + 1, q.2) * (α 2).2.2.1)
    (h2 : (α 2).2.2.2 = p.1 (q.1, q.2 + 1) * (α 3).2.1)
    (h3 : (α 0).1 = p.2 (q.1, q.2) * (α 3).2.2.1) :
    ConjClasses.mk (plaquetteVirtualHolonomy α) =
      ConjClasses.mk (torusBondPlaquetteHolonomy p q) := by
  have hval : plaquetteVirtualHolonomy α =
      (α 0).2.1⁻¹ * torusBondPlaquetteHolonomy p q * (α 0).2.1 := by
    simp only [plaquetteVirtualHolonomy, torusBondPlaquetteHolonomy, h0, h1, h2, h3, mul_inv_rev]
    simp only [mul_assoc, mul_inv_cancel_left]
  rw [hval, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
  exact ⟨(α 0).2.1, by simp [mul_assoc]⟩

end VirtualHolonomy

section FourSpinMeasurement

variable {width height : ℕ} [NeZero width] [NeZero height]
variable [Fact (1 < width)] [Fact (1 < height)]
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {d : ℕ}
local notation "TV" => TorusVertex width height
local notation "TB" => TorusLabelledBond width height
local notation "PR" => torusLabelledPlaquetteRegion
local notation "RP" => RegionPhysicalConfig (d := d)

private def plaquetteSiteMatrix (a : G → G → G → G → Fin d → ℂ) (q : TV) :
    Matrix (RP (PR q)) (Fin 4 → G × G × G × G) ℂ :=
  fun σ α ↦ ∏ i : Fin 4,
    let c := α i; a c.1 c.2.1 c.2.2.1 c.2.2.2 (σ (torusLabelledPlaquetteCorner q i))

private def plaquetteAvgMatrix :
    Matrix (Fin 4 → G × G × G × G) (Fin 4 → G × G × G × G) ℂ :=
  fun α β ↦ ((Fintype.card G : ℂ)⁻¹ ^ 4) *
    ∑ k : Fin 4 → G, if α = (fun i ↦ k i • β i) then (1 : ℂ) else 0

private def plaquetteClassDiag (C : ConjClasses G) :
    Matrix (Fin 4 → G × G × G × G) (Fin 4 → G × G × G × G) ℂ :=
  Matrix.diagonal fun α ↦
    if ConjClasses.mk (plaquetteVirtualHolonomy α) = C then (1 : ℂ) else 0

private theorem site_smul_eq_of_invariant {a : G → G → G → G → Fin d → ℂ}
    (ha : ∀ g, siteMap a ∘ₗ torusLegRep (leftRegularMatrix G) g = siteMap a)
    (g : G) (c : G × G × G × G) (s : Fin d) :
    a (g • c).1 (g • c).2.1 (g • c).2.2.1 (g • c).2.2.2 s =
      a c.1 c.2.1 c.2.2.1 c.2.2.2 s := by
  have h := congrFun (LinearMap.congr_fun (ha g) (Pi.single c 1)) s
  have h1 : torusLegRep (leftRegularMatrix G) g (Pi.single c (1 : ℂ)) =
      Pi.single (g • c) 1 := by
    funext η; rw [torusLegRep_leftRegularMatrix_apply, Pi.single_apply, Pi.single_apply]
    have heq : η = g • c ↔ g⁻¹ • η = c := by rw [inv_smul_eq_iff]
    simp [heq]
  rw [LinearMap.comp_apply, h1] at h; simpa [siteMap_apply, Pi.single_apply] using h

omit [NeZero width] [NeZero height] in
private theorem plaquetteSiteMatrix_conjTranspose_mul_self
    {a : G → G → G → G → Fin d → ℂ}
    (ha : IsGIsometric (torusLegRep (leftRegularMatrix G)) (siteMap a)) (q : TV) :
    ∃ c : ℝ, 0 < c ∧ (plaquetteSiteMatrix a q)ᴴ * plaquetteSiteMatrix a q =
      ((c : ℂ) ^ 4) • plaquetteAvgMatrix (G := G) := by
  obtain ⟨c, hc, hgram⟩ := ha.exists_torusRegularSiteGram
  refine ⟨c, hc, ?_⟩; ext α β
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
    plaquetteSiteMatrix, plaquetteAvgMatrix]
  let eReg : (Fin 4 → Fin d) ≃ RP (PR q) :=
    Equiv.piCongrLeft' (fun _ ↦ Fin d) (torusLabelledPlaquetteCorner q)
  rw [← eReg.sum_comp, show (∑ s : Fin 4 → Fin d,
      star (∏ i : Fin 4, a (α i).1 (α i).2.1 (α i).2.2.1 (α i).2.2.2
          (eReg s (torusLabelledPlaquetteCorner q i))) *
        ∏ i : Fin 4, a (β i).1 (β i).2.1 (β i).2.2.1 (β i).2.2.2
          (eReg s (torusLabelledPlaquetteCorner q i))) =
      ∏ i : Fin 4, ∑ s : Fin d, star (a (α i).1 (α i).2.1 (α i).2.2.1 (α i).2.2.2 s) *
        a (β i).1 (β i).2.1 (β i).2.2.1 (β i).2.2.2 s by
    rw [Fintype.prod_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [star_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [eReg, Equiv.piCongrLeft']]
  simp_rw [hgram, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Fintype.prod_sum, show (∑ k : Fin 4 → G, ∏ i : Fin 4,
      if α i = k i • β i then (1 : ℂ) else 0) =
      ∑ k : Fin 4 → G, if α = (fun i ↦ k i • β i) then (1 : ℂ) else 0 from
    Finset.sum_congr rfl fun k _ ↦ by simp [Fintype.prod_boole, funext_iff]]
  rw [div_eq_mul_inv, mul_pow]; ring

omit [NeZero width] [NeZero height] in
private theorem plaquetteSiteMatrix_mul_avg {a : G → G → G → G → Fin d → ℂ}
    (ha : ∀ g, siteMap a ∘ₗ torusLegRep (leftRegularMatrix G) g = siteMap a) (q : TV) :
    plaquetteSiteMatrix a q * plaquetteAvgMatrix (G := G) = plaquetteSiteMatrix a q := by
  ext σ β; simp only [Matrix.mul_apply, plaquetteAvgMatrix, Finset.mul_sum]; rw [Finset.sum_comm]
  have hinner (k : Fin 4 → G) : (∑ α : Fin 4 → G × G × G × G,
      plaquetteSiteMatrix a q σ α *
        (((Fintype.card G : ℂ)⁻¹ ^ 4) * if α = (fun i ↦ k i • β i) then 1 else 0)) =
      ((Fintype.card G : ℂ)⁻¹ ^ 4) * plaquetteSiteMatrix a q σ β := by
    rw [show (∑ α : Fin 4 → G × G × G × G, plaquetteSiteMatrix a q σ α *
        (((Fintype.card G : ℂ)⁻¹ ^ 4) * if α = (fun i ↦ k i • β i) then 1 else 0)) =
        ((Fintype.card G : ℂ)⁻¹ ^ 4) * plaquetteSiteMatrix a q σ (fun i ↦ k i • β i) by
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring]
    exact congrArg _ (Finset.prod_congr rfl fun i _ ↦ site_smul_eq_of_invariant ha (k i) (β i) _)
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
  have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hG, one_pow, one_mul]

private theorem plaquetteAvgMatrix_comm_classDiag (C : ConjClasses G) :
    plaquetteAvgMatrix (G := G) * plaquetteClassDiag C =
      plaquetteClassDiag C * plaquetteAvgMatrix (G := G) := by
  ext α β
  simp only [plaquetteClassDiag, Matrix.mul_diagonal, Matrix.diagonal_mul, plaquetteAvgMatrix,
    Finset.sum_mul, Finset.mul_sum]
  by_cases hC : ConjClasses.mk (plaquetteVirtualHolonomy α) = C <;>
    by_cases hC' : ConjClasses.mk (plaquetteVirtualHolonomy β) = C
  · simp [hC, hC']
  · simp only [hC, hC', ↓reduceIte, mul_zero, one_mul, Finset.sum_const_zero]
    symm; refine Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs with heq
    · exact False.elim (hC' (by rw [← hC, heq, plaquetteVirtualHolonomy_smul]))
    · simp
  · simp only [hC, hC', ↓reduceIte, mul_one, zero_mul, Finset.sum_const_zero]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs with heq
    · exact False.elim (hC (by rw [heq, plaquetteVirtualHolonomy_smul, hC']))
    · simp
  · simp [hC, hC']

private theorem torusLabelledRegularPhysicalCutMatrix_factor
    (a : G → G → G → G → Fin d → ℂ) (p : TorusBondLabels width height G) (q : TV) :
    ∃ W : Matrix (Fin 4 → G × G × G × G) (RP (Finset.univ \ PR q)) ℂ,
      torusLabelledRegularPhysicalCutMatrix a p (PR q) = plaquetteSiteMatrix a q * W ∧
      ∀ C : ConjClasses G, plaquetteClassDiag C * W =
        if C = ConjClasses.mk (torusBondPlaquetteHolonomy p q) then W else 0 := by
  classical
  let B := torusLabelledBondMatrix (leftRegularMatrix G) p
  let cornerTuple (β : EndpointConfig (fun _ : TB ↦ G)) (i : Fin 4) : G × G × G × G :=
    torusLocalTupleEquiv (torusLabelledPlaquetteCorner q i).val
      (endpointSiteEquiv torusLabelledBondTail torusLabelledBondHead (fun _ ↦ G) β
        (torusLabelledPlaquetteCorner q i).val)
  let extProd (β : EndpointConfig (fun _ : TB ↦ G)) (τ : RP (Finset.univ \ PR q)) : ℂ :=
    ∏ v : {v : TV // v ∉ PR q}, torusLabelledSiteTensor a v.val
      (endpointSiteEquiv torusLabelledBondTail torusLabelledBondHead (fun _ ↦ G) β v.val)
      (τ ⟨v.val, by simp [v.property]⟩)
  let W : Matrix (Fin 4 → G × G × G × G) (RP (Finset.univ \ PR q)) ℂ :=
    fun α τ ↦ ∑ β : EndpointConfig (fun _ : TB ↦ G),
      (if cornerTuple β = α then (1 : ℂ) else 0) * bondWeight (fun _ : TB ↦ G) B β *
        extProd β τ
  refine ⟨W, ?_, ?_⟩
  · ext σ τ; rw [Matrix.mul_apply]
    simp only [torusLabelledRegularPhysicalCutMatrix, torusLabelledNetworkState, network, W,
      Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ ↦ ?_
    have hsplit : (∏ v : TV, torusLabelledSiteTensor a v
          (endpointSiteEquiv torusLabelledBondTail torusLabelledBondHead (fun _ ↦ G) β v)
          (assembleRegionσ (PR q) σ τ v)) =
        plaquetteSiteMatrix a q σ (cornerTuple β) * extProd β τ := by
      rw [← Fintype.prod_subtype_mul_prod_subtype (· ∈ PR q)]; congr 1
      · rw [Subsingleton.elim (Subtype.fintype _) (Finset.Subtype.fintype _),
          ← (torusLabelledPlaquetteCorner q).prod_comp]
        exact Finset.prod_congr rfl fun i _ ↦ by rw [assembleRegionσ_mem (PR q) σ τ _]; rfl
      · exact Finset.prod_congr rfl fun v _ ↦ by
          rw [assembleRegionσ_notMem (PR q) σ τ ⟨v.val, by simp [v.property]⟩]
    rw [hsplit]
    have hite (α : Fin 4 → G × G × G × G) : plaquetteSiteMatrix a q σ α *
        ((if cornerTuple β = α then (1 : ℂ) else 0) * bondWeight (fun _ : TB ↦ G) B β *
          extProd β τ) =
        if cornerTuple β = α then bondWeight (fun _ : TB ↦ G) B β *
          (plaquetteSiteMatrix a q σ α * extProd β τ) else 0 := by split_ifs <;> ring
    simp only [hite, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; rfl
  · intro C; ext α τ; simp only [plaquetteClassDiag, Matrix.diagonal_mul]
    have hW0 (hneq : ConjClasses.mk (plaquetteVirtualHolonomy α) ≠
        ConjClasses.mk (torusBondPlaquetteHolonomy p q)) : W α τ = 0 := by
      refine Finset.sum_eq_zero fun β _ ↦ ?_
      by_cases hα : cornerTuple β = α
      · by_cases hbw : bondWeight (fun _ : TB ↦ G) B β = 0
        · simp [hbw]
        · exfalso; apply hneq
          have hbond (e : TB) :
              β (e, true) = (if e.2 then p.2 e.1 else p.1 e.1) * β (e, false) := by
            have hne : B e (β (e, true)) (β (e, false)) ≠ 0 :=
              fun hz ↦ hbw (Finset.prod_eq_zero (Finset.mem_univ e) hz)
            rcases e with ⟨v, b⟩; cases b <;>
              simp only [B, torusLabelledBondMatrix, Bool.false_eq_true, ↓reduceIte,
                leftRegularMatrix_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
                not_not] at hne ⊢ <;> exact hne
          have hx : q.1 + 1 - 1 = q.1 := add_sub_cancel_right q.1 1
          have hy : q.2 + 1 - 1 = q.2 := add_sub_cancel_right q.2 1
          refine plaquetteVirtualHolonomy_isConj_of_bonds p q α ?_ ?_ ?_ ?_
          · rw [← hα]; change β (((q.1 + 1 - 1, q.2), false), true) =
              p.1 (q.1, q.2) * β (((q.1, q.2), false), false)
            rw [hx]; simpa using hbond ((q.1, q.2), false)
          · rw [← hα]; change β (((q.1 + 1, q.2), true), true) =
              p.2 (q.1 + 1, q.2) * β (((q.1 + 1, q.2 + 1 - 1), true), false)
            rw [hy]; simpa using hbond ((q.1 + 1, q.2), true)
          · rw [← hα]; change β (((q.1 + 1 - 1, q.2 + 1), false), true) =
              p.1 (q.1, q.2 + 1) * β (((q.1, q.2 + 1), false), false)
            rw [hx]; simpa using hbond ((q.1, q.2 + 1), false)
          · rw [← hα]; change β (((q.1, q.2), true), true) =
              p.2 (q.1, q.2) * β (((q.1, q.2 + 1 - 1), true), false)
            rw [hy]; simpa using hbond ((q.1, q.2), true)
      · simp [hα]
    by_cases hα : ConjClasses.mk (plaquetteVirtualHolonomy α) =
        ConjClasses.mk (torusBondPlaquetteHolonomy p q)
    · by_cases hC : C = ConjClasses.mk (torusBondPlaquetteHolonomy p q)
      · subst hC; simp [hα]
      · simp [hC, show ConjClasses.mk (plaquetteVirtualHolonomy α) ≠ C from
          fun h ↦ hC (hα ▸ h).symm]
    · split_ifs <;> simp [hW0 hα]

/-- **Direct four-spin clockwise projective measurement on all labelled-bond tori
`width, height ≥ 2`:** for any regular `G`-isometric site tensor and plaquette `q`, one fixed
complete orthogonal projective measurement `Q` on `torusLabelledPlaquetteRegion q` fixes
`torusLabelledPlaquetteGroundSpace a q` in class `[1]` and reads
`ConjClasses.mk (torusBondPlaquetteHolonomy p q)` on every physical cut matrix (including
`width = 2` or `height = 2`). Source: SCP10, Def. 6.13 and Thm. 6.15, lines 2174–2267. -/
theorem IsGIsometric.exists_torusLabelledPlaquette_clockwise_cutMeasurement
    {a : G → G → G → G → Fin d → ℂ}
    (ha : IsGIsometric (torusLegRep (leftRegularMatrix G)) (siteMap a)) (q : TV) :
    ∃ Q : Option (ConjClasses G) → Matrix (RP (PR q)) (RP (PR q)) ℂ,
      (∀ o, (Q o).IsHermitian ∧ (Q o).PosSemidef) ∧
      (∀ o₁ o₂, Q o₁ * Q o₂ = if o₁ = o₂ then Q o₁ else 0) ∧ (∑ o, Q o = 1) ∧
      (∀ v ∈ torusLabelledPlaquetteGroundSpace a q, Q (some (ConjClasses.mk 1)) *ᵥ v = v) ∧
      ∀ (p : TorusBondLabels width height G) (o : Option (ConjClasses G)),
        Q o * torusLabelledRegularPhysicalCutMatrix a p (PR q) =
          if o = some (ConjClasses.mk (torusBondPlaquetteHolonomy p q))
          then torusLabelledRegularPhysicalCutMatrix a p (PR q) else 0 := by
  classical
  obtain ⟨c, hc, hgram⟩ := plaquetteSiteMatrix_conjTranspose_mul_self ha q
  let T := plaquetteSiteMatrix a q; let P := plaquetteAvgMatrix (G := G)
  have hTP : T * P = T := plaquetteSiteMatrix_mul_avg ha.invariant q
  have hc4c : ((c : ℂ) ^ 4) ≠ 0 := pow_ne_zero 4 (Complex.ofReal_ne_zero.mpr hc.ne')
  let r : ℝ := (c ^ 4)⁻¹
  let Qs : ConjClasses G → Matrix (RP (PR q)) (RP (PR q)) ℂ :=
    fun C ↦ (r : ℂ) • (T * plaquetteClassDiag C * Tᴴ)
  let Q : Option (ConjClasses G) → Matrix (RP (PR q)) (RP (PR q)) ℂ
    | some C => Qs C
    | none => 1 - ∑ C : ConjClasses G, Qs C
  have hD_herm (C : ConjClasses G) : (plaquetteClassDiag C)ᴴ = plaquetteClassDiag C := by
    ext α β; simp only [plaquetteClassDiag, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : β = α; · subst h; split_ifs <;> simp
    · simp [h, Ne.symm h]
  have hD_mul (C C' : ConjClasses G) : plaquetteClassDiag C * plaquetteClassDiag C' =
      if C = C' then plaquetteClassDiag C else 0 := by
    ext α β; simp only [plaquetteClassDiag, Matrix.diagonal_mul_diagonal]
    by_cases hC : C = C'
    · subst hC; simp only [↓reduceIte, Matrix.diagonal_apply]; split_ifs <;> simp
    · simp only [hC, ↓reduceIte, Matrix.zero_apply, Matrix.diagonal_apply]
      split_ifs with h1 h2 h3
      · exact False.elim (hC (h2.symm.trans h3))
      all_goals simp
  have hD_sum : ∑ C : ConjClasses G, plaquetteClassDiag C = 1 := by
    ext α β; simp only [Matrix.sum_apply, plaquetteClassDiag, Matrix.diagonal_apply,
      Matrix.one_apply]
    by_cases h : α = β; · subst h; simp
    · simp [h]
  have hQs_T (C : ConjClasses G) : Qs C * T = T * plaquetteClassDiag C := by
    change ((r : ℂ) • (T * plaquetteClassDiag C * Tᴴ)) * T = _
    rw [Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, hgram, Matrix.mul_smul,
      Matrix.mul_smul, smul_smul, show (r : ℂ) * (c : ℂ) ^ 4 = 1 by
        simp [r, Complex.ofReal_inv, Complex.ofReal_pow, inv_mul_cancel₀ hc4c], one_smul,
      ← plaquetteAvgMatrix_comm_classDiag, ← Matrix.mul_assoc, hTP]
  have hQs_mul (C C' : ConjClasses G) : Qs C * Qs C' = if C = C' then Qs C else 0 := by
    have h1 : Qs C * Qs C' = (r : ℂ) • ((Qs C * T) * plaquetteClassDiag C' * Tᴴ) := by
      simp only [Qs, Matrix.mul_smul, Matrix.mul_assoc]
    rw [h1, hQs_T, Matrix.mul_assoc T, hD_mul]; split_ifs <;> simp [Qs]
  have hQs_psd (C : ConjClasses G) : (Qs C).PosSemidef := by
    have hDD : plaquetteClassDiag C * (plaquetteClassDiag C)ᴴ = plaquetteClassDiag C := by
      rw [hD_herm, hD_mul]; simp
    have hcore : (T * plaquetteClassDiag C * Tᴴ).PosSemidef := by
      rw [show T * plaquetteClassDiag C * Tᴴ =
          (T * plaquetteClassDiag C) * (T * plaquetteClassDiag C)ᴴ by
        rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc (T * plaquetteClassDiag C),
          Matrix.mul_assoc T (plaquetteClassDiag C) (plaquetteClassDiag C)ᴴ, hDD]]
      exact Matrix.posSemidef_self_mul_conjTranspose _
    simpa [Qs, Complex.real_smul] using hcore.smul (inv_nonneg.mpr (pow_pos hc 4).le)
  have hS_herm : (∑ C : ConjClasses G, Qs C).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun C _ ↦ (hQs_psd C).isHermitian
  have hS_idem : (∑ C : ConjClasses G, Qs C) * (∑ C : ConjClasses G, Qs C) =
      ∑ C : ConjClasses G, Qs C := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun C _ ↦ by rw [Finset.mul_sum]; simp [hQs_mul]
  have hQnone_herm : (Q none).IsHermitian := by
    change (1 - ∑ C : ConjClasses G, Qs C)ᴴ = _
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hS_herm]
  have hQnone_idem : Q none * Q none = Q none := by
    change (1 - ∑ C : ConjClasses G, Qs C) * (1 - ∑ C : ConjClasses G, Qs C) = _
    simp [sub_mul, mul_sub, hS_idem, Q]
  have hQnone_psd : (Q none).PosSemidef := by
    rw [show Q none = Q none * (Q none)ᴴ by rw [hQnone_herm, hQnone_idem]]
    exact Matrix.posSemidef_self_mul_conjTranspose _
  refine ⟨Q, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | C)
    exacts [⟨hQnone_herm, hQnone_psd⟩, ⟨(hQs_psd C).isHermitian, hQs_psd C⟩]
  · rintro (_ | C) (_ | C')
    · simpa using hQnone_idem
    · simp only [Q, reduceCtorEq, ↓reduceIte, sub_mul, one_mul, Finset.sum_mul, hQs_mul,
        Finset.sum_ite_eq', Finset.mem_univ, sub_self]
    · simp only [Q, reduceCtorEq, ↓reduceIte, mul_sub, mul_one, Finset.mul_sum, hQs_mul,
        Finset.sum_ite_eq, Finset.mem_univ, sub_self]
    · simpa [Q] using hQs_mul C C'
  · rw [Fintype.sum_option]; simp [Q]
  · intro v hv
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ by
      simp [Matrix.mulVec_add, hx, hy]) (fun s x _ hx ↦ by simp [Matrix.mulVec_smul, hx]) hv
    rintro _ ⟨θ, rfl⟩
    let w : (Fin 4 → G × G × G × G) → ℂ := fun α ↦
      ∑ x : Fin 4 → G, if α = plaquetteCornerTuple θ x then 1 else 0
    have hTw : torusLabelledPlaquetteOpenWeight a q θ = T *ᵥ w := by
      funext σ
      simp only [torusLabelledPlaquetteOpenWeight, Matrix.mulVec, dotProduct, w, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, T,
        plaquetteSiteMatrix]
    have hDw : plaquetteClassDiag (ConjClasses.mk 1) *ᵥ w = w := by
      funext α; simp only [plaquetteClassDiag, Matrix.mulVec_diagonal, w]
      by_cases h1 : ConjClasses.mk (plaquetteVirtualHolonomy α) = ConjClasses.mk 1
      · simp [h1]
      · simp only [h1, ↓reduceIte, zero_mul]; symm; refine Finset.sum_eq_zero fun x _ ↦ ?_
        split_ifs with heq
        · exact False.elim (h1 (by rw [heq, plaquetteVirtualHolonomy_plaquetteCornerTuple]))
        · rfl
    rw [hTw, Matrix.mulVec_mulVec]; change (Qs (ConjClasses.mk 1) * T) *ᵥ w = _
    rw [hQs_T, ← Matrix.mulVec_mulVec, hDw]
  · intro p o
    obtain ⟨W, hfac, hDW⟩ := torusLabelledRegularPhysicalCutMatrix_factor a p q
    rw [hfac, ← Matrix.mul_assoc]
    rcases o with _ | C
    · have hQT : Q none * T = 0 := by
        change (1 - ∑ C : ConjClasses G, Qs C) * T = 0
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sum_mul]; simp_rw [hQs_T]
        rw [← Matrix.mul_sum, hD_sum, Matrix.mul_one, sub_self]
      change (Q none * T) * W = _; simp [hQT]
    · change (Qs C * T) * W = _
      rw [hQs_T, Matrix.mul_assoc, hDW C]; simp only [Option.some.injEq]
      split_ifs <;> simp [T]

/-- The same fixed four-spin clockwise projective measurement directly detects the endpoint
holonomies `C[g]` and `C[g⁻¹]` of every finite dual flux string on all labelled-bond tori
`width, height ≥ 2`. Source: SCP10, Definition 6.13 and Theorem 6.15. -/
theorem IsGIsometric.exists_torusLabelledDualFlux_clockwise_cutMeasurement
    {a : G → G → G → G → Fin d → ℂ}
    (ha : IsGIsometric (torusLegRep (leftRegularMatrix G)) (siteMap a)) (q : TV) :
    ∃ Q : Option (ConjClasses G) → Matrix (RP (PR q)) (RP (PR q)) ℂ,
      (∀ o, (Q o).IsHermitian ∧ (Q o).PosSemidef) ∧
      (∀ o₁ o₂, Q o₁ * Q o₂ = if o₁ = o₂ then Q o₁ else 0) ∧ (∑ o, Q o = 1) ∧
      ∀ (g : G) (a₀ b₀ : TV) (p : TorusDualPath a₀ b₀) (o : Option (ConjClasses G)),
        Q o * torusLabelledRegularPhysicalCutMatrix a (torusDualFluxLabels g p) (PR q) =
          if o = some (ConjClasses.mk (g ^ (torusPointMass a₀ q - torusPointMass b₀ q)))
          then torusLabelledRegularPhysicalCutMatrix a (torusDualFluxLabels g p) (PR q)
          else 0 := by
  obtain ⟨Q, hQh, hQm, hQsum, _, hQact⟩ :=
    ha.exists_torusLabelledPlaquette_clockwise_cutMeasurement q
  exact ⟨Q, hQh, hQm, hQsum, fun g a₀ b₀ p o ↦ by
    simpa only [torusBondPlaquetteHolonomy_torusDualFluxLabels] using
      hQact (torusDualFluxLabels g p) o⟩

end FourSpinMeasurement

/-! ### Plaquette parent detection, positive energy, immobility, and ground-state membership -/

section DetectionAndDegeneracy

variable {width height : ℕ} [NeZero width] [NeZero height]
variable [Fact (1 < width)] [Fact (1 < height)]
variable {G : Type*} [Group G] {d : ℕ}
local notation "TV" => TorusVertex width height
local notation "PR" => torusLabelledPlaquetteRegion
local notation "RP" => RegionPhysicalConfig (d := d)

omit [NeZero width] [NeZero height] [Fact (1 < width)] [Fact (1 < height)] in
private theorem holonomy_dualFlux_ne_one_of_endpoint {g : G} (hg : g ≠ 1)
    {a₀ b₀ : TV} (hab : a₀ ≠ b₀) (p : TorusDualPath a₀ b₀) {q : TV}
    (hq : q = a₀ ∨ q = b₀) :
    torusBondPlaquetteHolonomy (torusDualFluxLabels g p) q ≠ 1 := by
  rcases hq with rfl | rfl
  · rw [torusBondPlaquetteHolonomy_torusDualFluxLabels_source g p hab]; exact hg
  · rw [torusBondPlaquetteHolonomy_torusDualFluxLabels_target g p hab]; exact inv_ne_one.mpr hg

private theorem posSemidef_plaquetteInteractionTerm {V : Type*} [Fintype V]
    {a : V → V → V → V → Fin d → ℂ}
    (H : ∀ q : TV, Matrix (RP (PR q)) (RP (PR q)) ℂ)
    (hH : ∀ q, IsTorusLabelledPlaquetteParent a q (H q)) (q : TV) :
    ((ManyBody.Interaction.ofPlace (X := fun _ ↦ Fin d) PR H).term q).PosSemidef := by
  change (ManyBody.place (X := fun _ ↦ Fin d) (PR q) (H q)).PosSemidef
  exact ManyBody.posSemidef_place (hH q).1

section RegularDetection

variable [Fintype G] [DecidableEq G]

private theorem plaquette_slice_orthogonal_of_holonomy_ne_one
    {a : G → G → G → G → Fin d → ℂ}
    (ha : IsGIsometric (torusLegRep (leftRegularMatrix G)) (siteMap a))
    {p : TorusBondLabels width height G} {q : TV}
    (hp : torusBondPlaquetteHolonomy p q ≠ 1)
    (τ : RP (Finset.univ \ PR q)) {v : RP (PR q) → ℂ}
    (hv : v ∈ torusLabelledPlaquetteGroundSpace a q) :
    star v ⬝ᵥ (fun σ ↦ torusLabelledNetworkState a
      (torusLabelledBondMatrix (leftRegularMatrix G) p) (assembleRegionσ (PR q) σ τ)) = 0 := by
  obtain ⟨Q, hQh, _, _, hQgnd, hQact⟩ :=
    ha.exists_torusLabelledPlaquette_clockwise_cutMeasurement q
  let C₀ : Option (ConjClasses G) := some (ConjClasses.mk (1 : G))
  have hneq : C₀ ≠ some (ConjClasses.mk (torusBondPlaquetteHolonomy p q)) := fun h ↦
    hp (isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp (Option.some.inj h)).symm)
  have hQ0 : Q C₀ * torusLabelledRegularPhysicalCutMatrix a p (PR q) = 0 := by
    simpa [hneq] using hQact p C₀
  have hcol : Q C₀ *ᵥ (fun σ ↦ torusLabelledNetworkState a
      (torusLabelledBondMatrix (leftRegularMatrix G) p) (assembleRegionσ (PR q) σ τ)) = 0 :=
    funext fun σ ↦ by
      simpa only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.mul_apply,
        torusLabelledRegularPhysicalCutMatrix, Matrix.zero_apply]
        using congrFun (congrFun hQ0 σ) τ
  calc star v ⬝ᵥ _
      = star (Q C₀ *ᵥ v) ⬝ᵥ _ := by rw [hQgnd v hv]
    _ = star v ⬝ᵥ (Q C₀ *ᵥ _) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul',
          Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show star (Q C₀ j i) = Q C₀ i j from congrFun (congrFun (hQh C₀).1.eq i) j]; ring
    _ = 0 := by rw [hcol, dotProduct_zero]

/-- **Canonical plaquette projector eigenvalue `1` for all `width, height ≥ 2`:** whenever a
labelled-bond regular `G`-isometric torus state has nontrivial clockwise holonomy at plaquette
`q`, the placed canonical plaquette projector fixes the state (exact eigenvalue `1`, nonzero).
Source: SCP10, Theorem 6.15, local source lines 2217–2267. -/
theorem IsGIsometric.torusLabelledPlaquetteProjector_mulVec_eq_self_of_holonomy_ne_one
    {a : G → G → G → G → Fin d → ℂ}
    (ha : IsGIsometric (torusLegRep (leftRegularMatrix G)) (siteMap a))
    {p : TorusBondLabels width height G} {q : TV}
    (hp : torusBondPlaquetteHolonomy p q ≠ 1) :
    ManyBody.place (X := fun _ ↦ Fin _) (PR q) (torusLabelledPlaquetteProjector a q) *ᵥ
      torusLabelledNetworkState a (torusLabelledBondMatrix (leftRegularMatrix G) p) =
      torusLabelledNetworkState a (torusLabelledBondMatrix (leftRegularMatrix G) p) := by
  funext η
  obtain ⟨⟨σ, τ⟩, rfl⟩ := (regionConfigEquiv (d := d) (PR q)).symm.surjective η
  change (ManyBody.place (X := fun _ ↦ Fin _) (PR q)
      (torusLabelledPlaquetteProjector a q) *ᵥ _) (assembleRegionσ (PR q) σ τ) = _
  rw [place_mulVec_assemble]
  exact congrFun (torusLabelledPlaquetteProjector_mulVec_eq_self_of_orthogonal a q
    fun v hv ↦ plaquette_slice_orthogonal_of_holonomy_ne_one ha hp τ hv) σ

/-- **Strict plaquette parent detection and strictly positive energy for `width, height ≥ 2`:**
at any plaquette `q` carrying nontrivial holonomy `torusBondPlaquetteHolonomy p q ≠ 1`, every
positive local four-spin plaquette parent `P` acts non-trivially and assigns strictly positive
energy to the state. Source: SCP10, Lemma 6.14 and Theorem 6.15. -/
theorem IsGIsometric.torusLabelledPlaquetteParent_ne_zero_of_holonomy_ne_one
    {a : G → G → G → G → Fin d → ℂ}
    (ha : IsGIsometric (torusLegRep (leftRegularMatrix G)) (siteMap a))
    {p : TorusBondLabels width height G} {q : TV}
    (hp : torusBondPlaquetteHolonomy p q ≠ 1)
    (P : Matrix (RP (PR q)) (RP (PR q)) ℂ) (hP : IsTorusLabelledPlaquetteParent a q P) :
    let ψ := torusLabelledNetworkState a (torusLabelledBondMatrix (leftRegularMatrix G) p)
    let H := ManyBody.place (X := fun _ ↦ Fin _) (PR q) P
    H *ᵥ ψ ≠ 0 ∧ 0 < (star ψ ⬝ᵥ (H *ᵥ ψ)).re ∧
      (star ψ ⬝ᵥ (H *ᵥ ψ)).im = 0 := by
  dsimp only
  set ψ := torusLabelledNetworkState a (torusLabelledBondMatrix (leftRegularMatrix G) p)
  set H := ManyBody.place (X := fun _ ↦ Fin _) (PR q) P
  have hH_ne : H *ᵥ ψ ≠ 0 := by
    intro hzero
    have hslices := (place_torusLabelledPlaquetteParent_mulVec_eq_zero_iff a q hP ψ).mp hzero
    apply ha.toIsGInjective.torusLabelledRegular_state_ne_zero p; funext η
    obtain ⟨⟨σ, τ⟩, rfl⟩ := (regionConfigEquiv (d := d) (PR q)).symm.surjective η
    let w : RP (PR q) → ℂ := fun σ' ↦ ψ (assembleRegionσ (PR q) σ' τ)
    have hw0 : w = 0 := dotProduct_star_self_eq_zero.mp
      (plaquette_slice_orthogonal_of_holonomy_ne_one ha hp τ (hslices τ))
    exact congrFun hw0 σ
  have hH_psd : H.PosSemidef := ManyBody.posSemidef_place hP.1
  have ⟨hre_nn, him0⟩ := Complex.nonneg_iff.mp (hH_psd.dotProduct_mulVec_nonneg ψ)
  have hnz : star ψ ⬝ᵥ (H *ᵥ ψ) ≠ 0 :=
    fun hz ↦ hH_ne (hH_psd.dotProduct_mulVec_zero_iff.mp hz)
  exact ⟨hH_ne, lt_of_le_of_ne hre_nn fun h0 ↦ hnz (Complex.ext h0.symm him0.symm), him0.symm⟩

/-- **Endpoint local plaquette parent detection on labelled-bond tori `width, height ≥ 2`:**
at either distinct endpoint `q ∈ {a₀, b₀}` of a flux string carrying `g ≠ 1`, every positive
plaquette parent interaction detects the endpoint with strictly positive energy.
Source: SCP10, Lemma 6.14 and Theorem 6.15, local source lines 2199–2267. -/
theorem IsGIsometric.torusLabelledDualFlux_plaquetteParent_detects_endpoint
    {a : G → G → G → G → Fin d → ℂ}
    (ha : IsGIsometric (torusLegRep (leftRegularMatrix G)) (siteMap a))
    {g : G} (hg : g ≠ 1) {a₀ b₀ : TV} (hab : a₀ ≠ b₀) (p : TorusDualPath a₀ b₀)
    {q : TV} (hq : q = a₀ ∨ q = b₀)
    (P : Matrix (RP (PR q)) (RP (PR q)) ℂ) (hP : IsTorusLabelledPlaquetteParent a q P) :
    let ψ := torusDualFluxState (leftRegularMatrix G) (fun _ ↦ a) g p
    let H := ManyBody.place (X := fun _ ↦ Fin _) (PR q) P
    H *ᵥ ψ ≠ 0 ∧ 0 < (star ψ ⬝ᵥ (H *ᵥ ψ)).re ∧
      (star ψ ⬝ᵥ (H *ᵥ ψ)).im = 0 := by
  have hp := holonomy_dualFlux_ne_one_of_endpoint hg hab p hq
  have hst : torusDualFluxState (leftRegularMatrix G) (fun _ ↦ a) g p =
      torusLabelledNetworkState a
        (torusLabelledBondMatrix (leftRegularMatrix G) (torusDualFluxLabels g p)) :=
    (torusLabelledNetworkState_dualFlux_eq_torusDualFluxState _ a g p).symm
  dsimp only; rw [hst]
  exact ha.torusLabelledPlaquetteParent_ne_zero_of_holonomy_ne_one hp P hP

/-- Two dual flux strings with distinct clockwise holonomy classes at plaquette `q` have nonzero
and distinct four-spin normalized reduced densities at `q`, and non-collinear physical cuts, for
all `width, height ≥ 2`. Source: SCP10, Lemma 6.14 and Theorem 6.15. -/
theorem IsGIsometric.torusLabelledDualFlux_plaquette_density_ne_of_holonomy_class_ne
    {a : G → G → G → G → Fin d → ℂ}
    (ha : IsGIsometric (torusLegRep (leftRegularMatrix G)) (siteMap a))
    {g g' : G} {a₀ b₀ a' b' : TV} (p : TorusDualPath a₀ b₀) (p' : TorusDualPath a' b')
    (q : TV)
    (hc : ConjClasses.mk (torusBondPlaquetteHolonomy (torusDualFluxLabels g p) q) ≠
      ConjClasses.mk (torusBondPlaquetteHolonomy (torusDualFluxLabels g' p') q)) :
    let M := torusLabelledRegularPhysicalCutMatrix a (torusDualFluxLabels g p) (PR q)
    let N := torusLabelledRegularPhysicalCutMatrix a (torusDualFluxLabels g' p') (PR q)
    M ≠ 0 ∧ N ≠ 0 ∧
      (M * Mᴴ).trace⁻¹ • (M * Mᴴ) ≠ (N * Nᴴ).trace⁻¹ • (N * Nᴴ) ∧
      ∀ c : ℂ, M ≠ c • N := by
  dsimp only
  set M := torusLabelledRegularPhysicalCutMatrix a (torusDualFluxLabels g p) (PR q)
  set N := torusLabelledRegularPhysicalCutMatrix a (torusDualFluxLabels g' p') (PR q)
  obtain ⟨Q, _, _, _, _, hQ⟩ := ha.exists_torusLabelledPlaquette_clockwise_cutMeasurement q
  let C := some (ConjClasses.mk (torusBondPlaquetteHolonomy (torusDualFluxLabels g p) q))
  have hM : M ≠ 0 := ha.toIsGInjective.torusLabelledRegular_cutMatrix_ne_zero _ _
  have hN : N ≠ 0 := ha.toIsGInjective.torusLabelledRegular_cutMatrix_ne_zero _ _
  have hQM : Q C * M = M := by simpa [C, M] using hQ (torusDualFluxLabels g p) C
  have hQN : Q C * N = 0 := by
    simpa [C, N, Option.some.injEq, ite_eq_right hc] using hQ (torusDualFluxLabels g' p') C
  refine ⟨hM, hN, ?_, ?_⟩
  · intro he
    have ht : (M * Mᴴ).trace ≠ 0 := mt Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp hM
    have hmul := congrArg (fun K ↦ Q C * K) he
    rw [Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hQM, hQN, Matrix.zero_mul, smul_zero] at hmul
    exact hM (Matrix.self_mul_conjTranspose_eq_zero.mp
      ((smul_eq_zero.mp hmul).resolve_left (inv_ne_zero ht)))
  · intro c hEq
    have hmul := congrArg (fun K ↦ Q C * K) hEq
    rw [hQM, Matrix.mul_smul, hQN, smul_zero] at hmul; exact hM hmul

/-- **Endpoint immobility on all labelled-bond tori `width, height ≥ 2`:** for any regular
`G`-isometric site tensor and any nonidentity flux `g ≠ 1`, an open dual flux string with
`a₀ ≠ b₀` cannot have an endpoint moved away without changing both the four-spin reduced
density at the unshared endpoint plaquette and the global physical ray.
Source: SCP10, Lemma 6.14 and Theorem 6.15, lines 2199–2267. -/
theorem IsGIsometric.torusLabelledDualFlux_endpoint_immobile
    {a : G → G → G → G → Fin d → ℂ}
    (ha : IsGIsometric (torusLegRep (leftRegularMatrix G)) (siteMap a))
    {g g' : G} (hg : g ≠ 1) {a₀ b₀ a' b' : TV} (hab : a₀ ≠ b₀)
    (p : TorusDualPath a₀ b₀) (p' : TorusDualPath a' b') (q : TV)
    (hq : (q = a₀ ∨ q = b₀) ∧ (a' = b' ∨ (q ≠ a' ∧ q ≠ b'))) :
    let M := torusLabelledRegularPhysicalCutMatrix a (torusDualFluxLabels g p) (PR q)
    let N := torusLabelledRegularPhysicalCutMatrix a (torusDualFluxLabels g' p') (PR q)
    (M * Mᴴ).trace⁻¹ • (M * Mᴴ) ≠ (N * Nᴴ).trace⁻¹ • (N * Nᴴ) ∧
    ∀ c : ℂ, torusDualFluxState (leftRegularMatrix G) (fun _ ↦ a) g p ≠
      c • torusDualFluxState (leftRegularMatrix G) (fun _ ↦ a) g' p' := by
  have hpq := holonomy_dualFlux_ne_one_of_endpoint hg hab p hq.1
  have hp'q : torusBondPlaquetteHolonomy (torusDualFluxLabels g' p') q = 1 := by
    rcases hq.2 with rfl | ⟨hqa', hqb'⟩
    · exact torusBondPlaquetteHolonomy_torusDualFluxLabels_loop g' p' q
    · exact torusBondPlaquetteHolonomy_torusDualFluxLabels_of_ne g' p' q hqa' hqb'
  have hc : ConjClasses.mk (torusBondPlaquetteHolonomy (torusDualFluxLabels g p) q) ≠
      ConjClasses.mk (torusBondPlaquetteHolonomy (torusDualFluxLabels g' p') q) := by
    rw [hp'q, ne_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_one_left]; exact hpq
  obtain ⟨_, _, hdens, hcut⟩ :=
    ha.torusLabelledDualFlux_plaquette_density_ne_of_holonomy_class_ne p p' q hc
  refine ⟨hdens, fun c hstate ↦ hcut c ?_⟩
  ext σ τ
  have h1 : torusDualFluxState (leftRegularMatrix G) (fun _ ↦ a) g p =
      torusLabelledNetworkState a
        (torusLabelledBondMatrix (leftRegularMatrix G) (torusDualFluxLabels g p)) :=
    (torusLabelledNetworkState_dualFlux_eq_torusDualFluxState _ a g p).symm
  have h2 : torusDualFluxState (leftRegularMatrix G) (fun _ ↦ a) g' p' =
      torusLabelledNetworkState a
        (torusLabelledBondMatrix (leftRegularMatrix G) (torusDualFluxLabels g' p')) :=
    (torusLabelledNetworkState_dualFlux_eq_torusDualFluxState _ a g' p').symm
  rw [h1, h2] at hstate; exact congrFun hstate (assembleRegionσ (PR q) σ τ)

/-- **Small-torus topological ground-state criterion for commuting closures
(`width, height ≥ 2`):** for any family of positive labelled four-spin plaquette parent terms
across all plaquettes of a torus with `width, height ≥ 2` (including `2 × 2`, `2 × h`, and
`w × 2`), the total plaquette parent Hamiltonian annihilates
`torusGClosure (leftRegularMatrix G) a g h` iff `Commute g h`.
Source: SCP10, Theorem 5.5, Definition 5.6, and Theorem 6.15. -/
theorem IsGIsometric.torusLabelledPlaquetteHamiltonian_commutingClosure_iff
    {a : G → G → G → G → Fin d → ℂ}
    (ha : IsGIsometric (torusLegRep (leftRegularMatrix G)) (siteMap a))
    (H : ∀ q : TV, Matrix (RP (PR q)) (RP (PR q)) ℂ)
    (hH : ∀ q, IsTorusLabelledPlaquetteParent a q (H q)) (g h : G) :
    (ManyBody.Interaction.ofPlace (X := fun _ ↦ Fin d) PR H).hamiltonian *ᵥ
      torusGClosure (width := width) (height := height) (leftRegularMatrix G) a g h = 0 ↔
      Commute g h := by
  rw [ManyBody.Interaction.hamiltonian_mulVec_eq_zero_iff
    (posSemidef_plaquetteInteractionTerm H hH)]
  constructor
  · intro hall; by_contra hnc
    have hq : torusBondPlaquetteHolonomy
        (torusBondClosureLabels (width := width) (height := height) g h) (-1, -1) ≠ 1 := by
      rw [torusBondPlaquetteHolonomy_closureLabels]
      simp only [neg_add_cancel, and_self, ↓reduceIte]
      intro h1; apply hnc; unfold Commute SemiconjBy
      simpa [mul_assoc] using congrArg (fun x ↦ h * x * g) h1
    have hne := (ha.torusLabelledPlaquetteParent_ne_zero_of_holonomy_ne_one hq
      (H (-1, -1)) (hH (-1, -1))).1
    rw [← torusGClosure_eq_torusLabelledNetworkState] at hne
    exact hne (hall (-1, -1))
  · intro hgh q
    exact torusLabelledPlaquetteParent_annihilates_commutingClosure
      (leftRegularMatrix G) a ha.invariant hgh q (H q) (hH q)

end RegularDetection

/-- **Closed dual loops have zero total plaquette parent energy on all `width, height ≥ 2`:**
every closed dual loop (contractible or non-contractible winding loop) is annihilated by the
total labelled plaquette parent Hamiltonian. Source: SCP10, Definition 5.6 and Lemma 6.14. -/
theorem torusLabelledPlaquetteHamiltonian_dualFlux_loop_eq_zero
    {V : Type*} [Fintype V] [DecidableEq V] (U : G →* Matrix V V ℂ)
    (a : V → V → V → V → Fin d → ℂ)
    (ha : ∀ g, siteMap a ∘ₗ torusLegRep U g = siteMap a)
    (H : ∀ q : TV, Matrix (RP (PR q)) (RP (PR q)) ℂ)
    (hH : ∀ q, IsTorusLabelledPlaquetteParent a q (H q))
    (g : G) {a₀ : TV} (p : TorusDualPath a₀ a₀) :
    (ManyBody.Interaction.ofPlace (X := fun _ ↦ Fin d) PR H).hamiltonian *ᵥ
      torusDualFluxState U (fun _ ↦ a) g p = 0 := by
  rw [ManyBody.Interaction.hamiltonian_mulVec_eq_zero_iff
    (posSemidef_plaquetteInteractionTerm H hH)]
  exact fun q ↦ torusLabelledPlaquetteParent_annihilates_dualFlux_loop U a ha g p q (H q) (hH q)

end DetectionAndDegeneracy

end TNLean.PEPS
