/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.PEPS.ParentHamiltonian.Reblocking.RegularMultigraphPhysicalBlocking

/-!
# Directed-multigraph surplus sites and uniform original-tensor transport

On any finite directed multigraph `(tail, head)` — allowing self-loops, parallel
edges, isolated vertices, and edge-dependent surplus index sets
`K : Edge → Type*` — adjoining relative surplus physical registers to any
regular `G`-isometric site tensor preserves local `G`-isometry and factors every
edge-closure contraction into the original closure contraction tensored with the
untwisted surplus Bell product. Combining this with uniform physical-support
transport gives a single Hilbert-space isometry carrying every bundled
edge-closure state to the original single-bond tensor network times the fixed
unit Bell product `Ω_K`, retaining all positive site and Bell factors.

Source: SCP10, arXiv:1001.3807, Definition 5.6 and Observations 6.4–6.6,
`Papers/1001.3807/paper_v3.tex`, lines 1515–1525 and 1765–1909.
-/

noncomputable section

open scoped BigOperators Matrix
open TNLean.Network.DependentBondNetwork

namespace TNLean.PEPS

open DependentBondNetwork

section MultigraphSurplusTransport

variable {Vertex Edge : Type*} (tail head : Edge → Vertex)

/-- Bijectively reindexing each virtual edge alphabet leaves any dependent-bond
network contraction unchanged, for arbitrary directed multigraphs and inserted
bond matrices. Source: SCP10, Observations 6.5–6.6, lines 1840–1909. -/
theorem network_equiv_alphabet [Fintype Vertex] [Fintype Edge] [DecidableEq Edge]
    {D₁ D₂ : Edge → Type*} [∀ e, Fintype (D₁ e)] [∀ e, Fintype (D₂ e)]
    {Phys : Vertex → Type*} (E : (e : Edge) → D₁ e ≃ D₂ e)
    (A : (v : Vertex) → LocalConfig tail head D₁ v → Phys v → ℂ)
    (B : (e : Edge) → Matrix (D₁ e) (D₁ e) ℂ) (σ : (v : Vertex) → Phys v) :
    network tail head D₂
        (fun v η s => A v (fun p => (E p.val.1).symm (η p)) s)
        (fun e x y => B e ((E e).symm x) ((E e).symm y)) σ =
      network tail head D₁ A B σ := by
  let F : EndpointConfig D₁ ≃ EndpointConfig D₂ :=
    Equiv.piCongrRight fun p => E p.1
  unfold network
  rw [← F.sum_comp]
  refine Finset.sum_congr rfl fun β _ => ?_
  congr 1
  · unfold bondWeight
    exact Finset.prod_congr rfl fun e _ => by
      simp [F, Equiv.symm_apply_apply]
  · refine Finset.prod_congr rfl fun v _ => ?_
    dsimp only
    congr 1
    funext p
    simp [F, endpointSiteEquiv, Equiv.symm_apply_apply]

/-- Uniform physical-support transport between any two families of `G`-isometric
site tensors carrying the same unitary virtual representation at every vertex of
an arbitrary finite directed multigraph. One Hilbert-space isometry `I` on
`ran(⨂_v T_{A,v})` transports every inserted bond-matrix contraction `M` with
the same positive site-factor ratio. Source: SCP10, Observations 6.4–6.6. -/
theorem exists_multigraphGIsometricPhysicalSupportTransport
    [Fintype Vertex] [Fintype Edge] [DecidableEq Vertex] [DecidableEq Edge]
    {D : Edge → Type*} [∀ e, Fintype (D e)] [∀ e, DecidableEq (D e)]
    {G : Type*} [Group G] [Finite G]
    {Phys Out : Vertex → Type*} [∀ v, Fintype (Phys v)] [∀ v, Fintype (Out v)]
    (ρ : (v : Vertex) → Representation ℂ G (LocalConfig tail head D v → ℂ))
    (A : (v : Vertex) → LocalConfig tail head D v → Phys v → ℂ)
    (B : (v : Vertex) → LocalConfig tail head D v → Out v → ℂ)
    (hA : ∀ v, IsGIsometric (ρ v) (localSiteMap tail head D A v))
    (hB : ∀ v, IsGIsometric (ρ v) (localSiteMap tail head D B v))
    (hU : ∀ v g x y, star (ρ v g x) ⬝ᵥ ρ v g y = star x ⬝ᵥ y) :
    ∃ ca cb : Vertex → ℝ, (∀ v, 0 < ca v) ∧ (∀ v, 0 < cb v) ∧
      ∃ F : (v : Vertex) → Matrix (Out v) (Phys v) ℂ,
        ∃ I : (Matrix.toEuclideanLin
            (Matrix.piKronecker (fun v s η => A v η s))).range →ₗᵢ[ℂ]
          EuclideanSpace ℂ ((v : Vertex) → Out v),
          (∀ x, (I x).ofLp = (Matrix.piKronecker F).mulVecLin x.val.ofLp) ∧
          ∀ M : (e : Edge) → Matrix (D e) (D e) ℂ,
            I ⟨WithLp.toLp 2 (network tail head D A M),
                network_mem_euclideanRange_piKronecker_siteMap tail head A M⟩ =
              (∏ v, (Real.sqrt (ca v) : ℂ) / (Real.sqrt (cb v) : ℂ)) •
                WithLp.toLp 2 (network tail head D B M) := by
  classical
  choose ca cb hca hcb Flin hFA hF using fun v =>
    (hA v).exists_physicalSupportTransport (hB v) (hU v)
  let F : (v : Vertex) → Matrix (Out v) (Phys v) ℂ := fun v => LinearMap.toMatrix' (Flin v)
  have hGram (v : Vertex) :
      (F v * (Matrix.of fun s η => A v η s))ᴴ * (F v * (Matrix.of fun s η => A v η s)) =
        (Matrix.of fun s η => A v η s)ᴴ * (Matrix.of fun s η => A v η s) := by
    ext η ξ
    let T : Matrix (Phys v) (LocalConfig tail head D v) ℂ := Matrix.of fun s α => A v α s
    have hη : T.col η ∈ (localSiteMap tail head D A v).range :=
      ⟨Pi.single η 1, Matrix.mulVec_single_one T η⟩
    have hξ : T.col ξ ∈ (localSiteMap tail head D A v).range :=
      ⟨Pi.single ξ 1, Matrix.mulVec_single_one T ξ⟩
    change star ((F v * T).col η) ⬝ᵥ (F v * T).col ξ = star (T.col η) ⬝ᵥ T.col ξ
    rw [Matrix.col_mul_eq_mulVec_col, Matrix.col_mul_eq_mulVec_col]
    simpa only [F, LinearMap.toMatrix'_mulVec] using hF v _ hη _ hξ
  have hglobal (ψ) (hψ : ψ ∈ (Matrix.piKronecker (fun v s η => A v η s)).mulVecLin.range)
      (φ) (hφ : φ ∈ (Matrix.piKronecker (fun v s η => A v η s)).mulVecLin.range) :
      star ((Matrix.piKronecker F).mulVecLin ψ) ⬝ᵥ
          (Matrix.piKronecker F).mulVecLin φ = star ψ ⬝ᵥ φ :=
    piKronecker_dotProduct_on_range F (fun v s η => A v η s) hGram ψ φ hψ hφ
  let M_A : Matrix ((v : Vertex) → Phys v) ((v : Vertex) → LocalConfig tail head D v) ℂ :=
    Matrix.piKronecker (fun v s η => A v η s)
  obtain ⟨I, hI⟩ : ∃ I : (Matrix.toEuclideanLin M_A).range →ₗᵢ[ℂ]
      EuclideanSpace ℂ ((v : Vertex) → Out v),
      ∀ x, (I x).ofLp = (Matrix.piKronecker F).mulVecLin x.val.ofLp := by
    rw [show Matrix.toEuclideanLin M_A =
      Matrix.toEuclideanLin (LinearMap.toMatrix' M_A.mulVecLin) by rw [Matrix.toMatrix'_mulVecLin]]
    exact ⟨coordinateSupportIsometry M_A.mulVecLin (Matrix.piKronecker F).mulVecLin hglobal,
      coordinateSupportIsometry_apply _ _ hglobal⟩
  have hsite : DependentBondNetwork.physicalMapSite tail head D F A =
      fun v η s => ((Real.sqrt (ca v) : ℂ) / (Real.sqrt (cb v) : ℂ)) * B v η s := by
    apply localSiteMap_family_injective tail head D
    intro v
    rw [localSiteMap_physicalMapSite]
    have hFl : Matrix.mulVecLin (F v) = Flin v := LinearMap.mulVecLin_toMatrix' (Flin v)
    rw [hFl, hFA v]
    apply LinearMap.ext; intro x; funext s
    simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, localSiteMap_apply,
      Finset.mul_sum, mul_assoc]
  refine ⟨ca, cb, hca, hcb, F, I, hI, fun M => ?_⟩
  apply WithLp.ofLp_injective 2; funext σ
  have hApply : (I ⟨WithLp.toLp 2 (network tail head D A M),
      network_mem_euclideanRange_piKronecker_siteMap tail head A M⟩).ofLp =
      (Matrix.piKronecker F).mulVecLin (network tail head D A M) := hI _
  rw [hApply, physicalMap_network, hsite]
  simpa only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_toLp] using
    network_mul tail head D (fun v => (Real.sqrt (ca v) : ℂ) / (Real.sqrt (cb v) : ℂ)) B M σ

variable {G : Type*} [Group G] (K : Edge → Type*)

/-- Simultaneous left translation affects only the distinguished regular label
under `regularMultigraphLocalBlockingEquiv`. Source: SCP10, lines 1840–1873. -/
theorem regularMultigraphLocalBlockingEquiv_smul (v : Vertex) (g : G)
    (η : LocalConfig tail head (fun e => G × (K e → G)) v) :
    regularMultigraphLocalBlockingEquiv tail head K v (g • η) =
      (g • (regularMultigraphLocalBlockingEquiv tail head K v η).1,
        (regularMultigraphLocalBlockingEquiv tail head K v η).2) := by
  apply Prod.ext
  · rfl
  · funext p k
    simp only [regularMultigraphLocalBlockingEquiv, RegularRepresentation.blockingFamilyEquiv_apply,
      Equiv.coe_fn_mk, Pi.smul_apply, Prod.smul_fst, smul_eq_mul, mul_inv_rev, Prod.smul_snd,
      mul_assoc, inv_mul_cancel_left]

/-- On any finite directed multigraph, the oriented incident matrix of the
left-regular representation is simultaneous left translation on all incident
endpoints (including self-loops and parallel edges). Source: SCP10, lines 1830–1864. -/
theorem incidentMatrix_leftRegular_apply [Fintype Edge] [DecidableEq Vertex]
    [Fintype G] [DecidableEq G] (v : Vertex) (g : G)
    (σ η : LocalConfig tail head (fun _ => G) v) :
    incidentMatrix tail head (fun _ => G) (fun _ => leftRegularMatrix G) v g σ η =
      if σ = g • η then 1 else 0 := by
  have h (p : IncidentEndpoint tail head v) :
      (if p.val.2 then leftRegularMatrix G g (σ p) (η p)
        else leftRegularMatrix G g⁻¹ (η p) (σ p)) =
          if σ p = g * η p then 1 else 0 := by
    cases p.val.2
    · simp only [Bool.false_eq_true, ↓reduceIte, leftRegularMatrix_apply,
        eq_inv_mul_iff_mul_eq, eq_comm]
    · simp only [↓reduceIte, leftRegularMatrix_apply]
  simp only [incidentMatrix, h, Fintype.prod_boole, ← funext_iff]
  rfl

/-- The oriented incident representation of `leftRegularMatrix G` on any
directed multigraph equals `regularLegRepresentation` on the vertex's incident
endpoints. Source: SCP10, lines 1830–1864. -/
theorem incidentRepresentation_leftRegular_eq_regularLeg [Fintype Edge]
    [DecidableEq Vertex] [DecidableEq Edge] [Fintype G] [DecidableEq G] (v : Vertex) :
    incidentRepresentation tail head (fun _ => G) (fun _ => leftRegularMatrix G) v =
      regularLegRepresentation (IncidentEndpoint tail head v) := by
  ext g x σ
  have he (η : LocalConfig tail head (fun _ => G) v) : σ = g • η ↔ η = g⁻¹ • σ := by
    rw [eq_inv_smul_iff, eq_comm]
  simp [incidentRepresentation_apply, regularLegRepresentation_apply,
    Matrix.mulVec, dotProduct, incidentMatrix_leftRegular_apply, he]

variable {Phys : Vertex → Type*}

/-- Original single-regular-bond site tensor adjoined with identity physical
registers recording every relative surplus half-edge label on an arbitrary
directed multigraph with edge-dependent surplus sets `K e`.
Source: SCP10, Observations 6.5–6.6, lines 1825–1909. -/
def regularMultigraphSurplusSite [DecidableEq G] [∀ e, DecidableEq (K e)]
    [DecidableEq Vertex] [DecidableEq Edge] [Fintype Edge]
    (A : (v : Vertex) → LocalConfig tail head (fun _ => G) v → Phys v → ℂ)
    (v : Vertex) (η : LocalConfig tail head (fun e => G × (K e → G)) v)
    (s : Phys v × LocalConfig tail head (fun e => K e → G) v) : ℂ :=
  letI := Classical.decEq (LocalConfig tail head (fun e => K e → G) v)
  A v (regularMultigraphLocalBlockingEquiv tail head K v η).1 s.1 *
    if s.2 = (regularMultigraphLocalBlockingEquiv tail head K v η).2 then 1 else 0

attribute [local instance] Representation.invertibleFintypeCardComplex

/-- Adjoining relative surplus registers preserves local `G`-isometry on any
directed multigraph (including self-loops, parallel edges, and edge-dependent
surplus sets `K e`). Source: SCP10, Observations 6.5–6.6, lines 1825–1909. -/
theorem isGIsometric_regularMultigraphSurplusSite
    [Fintype Edge] [DecidableEq Vertex] [DecidableEq Edge]
    [Fintype G] [DecidableEq G] [∀ e, Fintype (K e)] [∀ e, DecidableEq (K e)]
    [∀ v, Fintype (Phys v)]
    (A : (v : Vertex) → LocalConfig tail head (fun _ => G) v → Phys v → ℂ)
    (hA : ∀ v, IsGIsometric
      (incidentRepresentation tail head (fun _ => G) (fun _ => leftRegularMatrix G) v)
      (localSiteMap tail head (fun _ => G) A v)) (v : Vertex) :
    IsGIsometric
      (incidentRepresentation tail head (fun e => G × (K e → G))
        (fun e => regularBundleMatrix (K e)) v)
      (localSiteMap tail head (fun e => G × (K e → G))
        (regularMultigraphSurplusSite tail head K A) v) := by
  classical
  have hAv : IsGIsometric (regularLegRepresentation (IncidentEndpoint tail head v))
      (regularSiteMap (A v)) := by
    rw [← incidentRepresentation_leftRegular_eq_regularLeg tail head v]
    exact hA v
  obtain ⟨c, hc, hgram⟩ := hAv.exists_regularSiteGram
  have htrans (g : G) (η : LocalConfig tail head (fun e => G × (K e → G)) v)
      (s : Phys v × LocalConfig tail head (fun e => K e → G) v) :
      regularMultigraphSurplusSite tail head K A v (g • η) s =
        regularMultigraphSurplusSite tail head K A v η s := by
    simp only [regularMultigraphSurplusSite, regularMultigraphLocalBlockingEquiv_smul]
    rw [hAv.toIsGInjective.regularSiteMap_translation]
    convert rfl
  have hinv (g : G) :
      localSiteMap tail head (fun e => G × (K e → G))
          (regularMultigraphSurplusSite tail head K A) v ∘ₗ
        incidentRepresentation tail head (fun e => G × (K e → G))
          (fun e => regularBundleMatrix (K e)) v g =
        localSiteMap tail head (fun e => G × (K e → G))
          (regularMultigraphSurplusSite tail head K A) v := by
    apply LinearMap.ext; intro x; funext s
    change (∑ η, regularMultigraphSurplusSite tail head K A v η s *
        incidentRepresentation tail head (fun e => G × (K e → G))
          (fun e => regularBundleMatrix (K e)) v g x η) =
      ∑ η, regularMultigraphSurplusSite tail head K A v η s * x η
    simp only [incidentRepresentation_regularBundle_apply]
    rw [← Equiv.sum_comp
      (MulAction.toPermHom G (LocalConfig tail head (fun e => G × (K e → G)) v) g)]
    simp only [MulAction.toPermHom_apply, MulAction.toPerm_apply, inv_smul_smul, htrans]
  apply isGIsometric_of_coordinateAdjoint_comp hinv hc
  apply LinearMap.toMatrix'.injective
  simp only [LinearMap.toMatrix'_comp, coordinateAdjoint, map_smul]
  rw [show Matrix.toLin' (LinearMap.toMatrix'
        (localSiteMap tail head (fun e => G × (K e → G))
          (regularMultigraphSurplusSite tail head K A) v))ᴴ =
      (LinearMap.toMatrix' (localSiteMap tail head (fun e => G × (K e → G))
        (regularMultigraphSurplusSite tail head K A) v))ᴴ.mulVecLin from rfl,
    Matrix.toMatrix'_mulVecLin]
  rw [← localSiteMap_averagingSite]
  ext η θ
  have hL : (LinearMap.toMatrix' (localSiteMap tail head (fun e => G × (K e → G))
        (regularMultigraphSurplusSite tail head K A) v))ᴴ *
      LinearMap.toMatrix' (localSiteMap tail head (fun e => G × (K e → G))
        (regularMultigraphSurplusSite tail head K A) v) =
      Matrix.of fun α β => ∑ s, star (regularMultigraphSurplusSite tail head K A v α s) *
        regularMultigraphSurplusSite tail head K A v β s := by
    have hT : LinearMap.toMatrix' (localSiteMap tail head (fun e => G × (K e → G))
        (regularMultigraphSurplusSite tail head K A) v) =
        Matrix.of fun s η => regularMultigraphSurplusSite tail head K A v η s := by
      ext s η; rw [LinearMap.toMatrix'_apply, localSiteMap_apply]; simp [Pi.single_apply]
    rw [hT]; ext α β; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      RCLike.star_def]
  have hR : LinearMap.toMatrix' (localSiteMap tail head (fun e => G × (K e → G))
        (DependentBondNetwork.averagingSite tail head (fun e => G × (K e → G))
          (fun e => regularBundleMatrix (K e))) v) =
      Matrix.of fun α β => DependentBondNetwork.averagingSite tail head (fun e => G × (K e → G))
        (fun e => regularBundleMatrix (K e)) v β α := by
    ext α β; rw [LinearMap.toMatrix'_apply, localSiteMap_apply]; simp [Pi.single_apply]
  rw [hL, hR]
  change (∑ s : Phys v × LocalConfig tail head (fun e => K e → G) v,
      star (regularMultigraphSurplusSite tail head K A v η s) *
        regularMultigraphSurplusSite tail head K A v θ s) =
    (c : ℂ) * DependentBondNetwork.averagingSite tail head (fun e => G × (K e → G))
      (fun e => regularBundleMatrix (K e)) v θ η
  have hsum :
      (∑ s : Phys v × LocalConfig tail head (fun e => K e → G) v,
        star (regularMultigraphSurplusSite tail head K A v η s) *
          regularMultigraphSurplusSite tail head K A v θ s) =
      (∑ s : Phys v,
        star (A v (regularMultigraphLocalBlockingEquiv tail head K v η).1 s) *
          A v (regularMultigraphLocalBlockingEquiv tail head K v θ).1 s) *
        if (regularMultigraphLocalBlockingEquiv tail head K v η).2 =
            (regularMultigraphLocalBlockingEquiv tail head K v θ).2
          then 1 else 0 := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [regularMultigraphSurplusSite]
    rw [Finset.sum_eq_single (regularMultigraphLocalBlockingEquiv tail head K v η).2]
    · simp only [ite_true, mul_one]; split_ifs <;> simp
    · intro r _ hr; simp [hr]
    · simp
  rw [hsum, hgram, DependentBondNetwork.averagingSite_apply]
  simp_rw [incidentMatrix_regularBundle_apply]
  have htr (g : G) : η = g • θ ↔
      (regularMultigraphLocalBlockingEquiv tail head K v η).1 =
          g • (regularMultigraphLocalBlockingEquiv tail head K v θ).1 ∧
        (regularMultigraphLocalBlockingEquiv tail head K v η).2 =
          (regularMultigraphLocalBlockingEquiv tail head K v θ).2 := by
    rw [← (regularMultigraphLocalBlockingEquiv tail head K v).injective.eq_iff,
      regularMultigraphLocalBlockingEquiv_smul, Prod.ext_iff]
  simp_rw [htr]
  by_cases hr : (regularMultigraphLocalBlockingEquiv tail head K v η).2 =
      (regularMultigraphLocalBlockingEquiv tail head K v θ).2
  · simp only [hr, and_true, ite_true, mul_one, div_eq_mul_inv, mul_assoc]
  · simp only [hr, and_false, ite_false, mul_zero, Finset.sum_const_zero]

/-- Exact factorization of the surplus-augmented network on an arbitrary finite
directed multigraph for any edge-closure family `h : Edge → G`, retaining all
self-loops, parallel edges, and edge-dependent surplus sets `K e`.
Source: SCP10, Observations 6.5–6.6 and Definition 5.6, lines 1515–1525 and 1840–1909. -/
theorem network_regularMultigraphSurplusSite
    [Fintype Vertex] [Fintype Edge] [DecidableEq Vertex] [DecidableEq Edge]
    [Fintype G] [DecidableEq G] [∀ e, Fintype (K e)] [∀ e, DecidableEq (K e)]
    (A : (v : Vertex) → LocalConfig tail head (fun _ => G) v → Phys v → ℂ)
    (h : Edge → G) (σ : (v : Vertex) → Phys v)
    (τ : (v : Vertex) → LocalConfig tail head (fun e => K e → G) v) :
    network tail head (fun e => G × (K e → G))
        (regularMultigraphSurplusSite tail head K A)
        (fun e => regularBundleMatrix (K e) (h e)) (fun v => (σ v, τ v)) =
      network tail head (fun _ => G) A (fun e => leftRegularMatrix G (h e)) σ *
        regularMultigraphResidualBell tail head K τ := by
  classical
  let E : (EndpointConfig (fun _ : Edge => G) × EndpointConfig (fun e : Edge => K e → G)) ≃
      EndpointConfig (fun e : Edge => G × (K e → G)) :=
    (Equiv.arrowProdEquivProdArrow (Endpoint Edge)
      (fun _ => G) (fun p => K p.1 → G)).symm.trans
      (Equiv.piCongrRight fun p => RegularRepresentation.blockingFamilyEquiv (K p.1))
  unfold network
  rw [← E.sum_comp, Fintype.sum_prod_type]
  have hterm (α : EndpointConfig (fun _ : Edge => G))
      (ρ : EndpointConfig (fun e : Edge => K e → G)) :
      bondWeight (fun e => G × (K e → G)) (fun e => regularBundleMatrix (K e) (h e)) (E (α, ρ)) *
        (∏ v, regularMultigraphSurplusSite tail head K A v
          (endpointSiteEquiv tail head (fun e => G × (K e → G)) (E (α, ρ)) v) (σ v, τ v)) =
      (bondWeight (fun _ => G) (fun e => leftRegularMatrix G (h e)) α *
          ∏ v, A v (endpointSiteEquiv tail head (fun _ => G) α v) (σ v)) *
        ((∏ e : Edge, if ρ (e, true) = ρ (e, false) then (1 : ℂ) else 0) *
          if ρ = (endpointSiteEquiv tail head (fun e => K e → G)).symm τ then 1 else 0) := by
    have hbw :
        bondWeight (fun e => G × (K e → G)) (fun e => regularBundleMatrix (K e) (h e))
            (E (α, ρ)) =
          bondWeight (fun _ => G) (fun e => leftRegularMatrix G (h e)) α *
            ∏ e : Edge, if ρ (e, true) = ρ (e, false) then (1 : ℂ) else 0 := by
      unfold bondWeight
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun e _ => ?_
      exact regularBundleMatrix_blocking (K e) (h e) (α (e, true), ρ (e, true))
        (α (e, false), ρ (e, false))
    have hsite (v : Vertex) :
        regularMultigraphLocalBlockingEquiv tail head K v
          (endpointSiteEquiv tail head (fun e => G × (K e → G)) (E (α, ρ)) v) =
        (endpointSiteEquiv tail head (fun _ => G) α v,
          endpointSiteEquiv tail head (fun e => K e → G) ρ v) := by
      apply (regularMultigraphLocalBlockingEquiv tail head K v).symm.injective
      rw [Equiv.symm_apply_apply]; rfl
    have hprod :
        (∏ v, regularMultigraphSurplusSite tail head K A v
          (endpointSiteEquiv tail head (fun e => G × (K e → G)) (E (α, ρ)) v) (σ v, τ v)) =
        (∏ v, A v (endpointSiteEquiv tail head (fun _ => G) α v) (σ v)) *
          if ρ = (endpointSiteEquiv tail head (fun e => K e → G)).symm τ then 1 else 0 := by
      simp_rw [regularMultigraphSurplusSite, hsite, Finset.prod_mul_distrib]
      congr 1
      have hiff : (∀ v, τ v = endpointSiteEquiv tail head (fun e => K e → G) ρ v) ↔
          ρ = (endpointSiteEquiv tail head (fun e => K e → G)).symm τ := by
        rw [← funext_iff, eq_comm, ← Equiv.eq_symm_apply]
      simp only [Fintype.prod_boole, hiff]
    rw [hbw, hprod]; ring
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
  congr 1
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rfl

/-- Unitary regrouping separating the original physical registers from the
surplus half-edge registers on an arbitrary finite directed multigraph.
Source: SCP10, Observation 6.6. -/
def regularMultigraphOriginalOutputRegrouping
    [Fintype Vertex] [Fintype Edge] [DecidableEq Vertex] [DecidableEq Edge]
    [Fintype G] [∀ e, Fintype (K e)] [∀ e, DecidableEq (K e)] [∀ v, Fintype (Phys v)] :
    EuclideanSpace ℂ ((v : Vertex) → Phys v × LocalConfig tail head (fun e => K e → G) v) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (((v : Vertex) → Phys v) ×
        ((v : Vertex) → LocalConfig tail head (fun e => K e → G) v)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (Equiv.arrowProdEquivProdArrow Vertex Phys
      (fun v => LocalConfig tail head (fun e => K e → G) v))

/-- On any finite directed multigraph with edge-dependent surplus sets `K e`,
one Hilbert-space support isometry transports every bundled edge-closure state
to the original single-bond tensor network tensored with the fixed unit Bell
product `Ω_K`, with all positive site and Bell factors retained.
Source: SCP10, Observations 6.5–6.6 and Definition 5.6, lines 1515–1525 and 1840–1909. -/
theorem exists_regularMultigraphInsertedOriginalTensorIsometry
    [Fintype Vertex] [Fintype Edge] [DecidableEq Vertex] [DecidableEq Edge]
    [Fintype G] [DecidableEq G] [∀ e, Fintype (K e)] [∀ e, DecidableEq (K e)]
    {Out : Vertex → Type*} [∀ v, Fintype (Phys v)] [∀ v, Fintype (Out v)]
    (A : (v : Vertex) → LocalConfig tail head (fun _ => G) v → Phys v → ℂ)
    (B : (v : Vertex) → LocalConfig tail head (fun e => G × (K e → G)) v → Out v → ℂ)
    (hA : ∀ v, IsGIsometric
      (incidentRepresentation tail head (fun _ => G) (fun _ => leftRegularMatrix G) v)
      (localSiteMap tail head (fun _ => G) A v))
    (hB : ∀ v, IsGIsometric
      (incidentRepresentation tail head (fun e => G × (K e → G))
        (fun e => regularBundleMatrix (K e)) v)
      (localSiteMap tail head (fun e => G × (K e → G)) B v)) :
    ∃ ca cb : Vertex → ℝ, (∀ v, 0 < ca v) ∧ (∀ v, 0 < cb v) ∧
      ∃ F : (v : Vertex) → Matrix (Phys v × LocalConfig tail head (fun e => K e → G) v) (Out v) ℂ,
      ∃ I : (Matrix.toEuclideanLin
          (Matrix.piKronecker (fun v s η => B v η s))).range →ₗᵢ[ℂ]
        EuclideanSpace ℂ (((v : Vertex) → Phys v) ×
          ((v : Vertex) → LocalConfig tail head (fun e => K e → G) v)),
        (∀ x σ, I x σ = (Matrix.piKronecker F).mulVecLin x.val.ofLp (fun v => (σ.1 v, σ.2 v))) ∧
        ∀ h : Edge → G,
          I ⟨WithLp.toLp 2 (network tail head (fun e => G × (K e → G)) B
                (fun e => regularBundleMatrix (K e) (h e))),
              network_mem_euclideanRange_piKronecker_siteMap tail head B _⟩ =
            (((∏ v, Real.sqrt (ca v) / Real.sqrt (cb v)) *
                ∏ e : Edge, Real.sqrt ((Fintype.card G : ℝ) ^ Fintype.card (K e)) : ℝ) : ℂ) •
              physicalStateProduct
                (WithLp.toLp 2 (network tail head (fun _ => G) A
                  (fun e => leftRegularMatrix G (h e))))
                (WithLp.toLp 2 (regularMultigraphNormalizedBell tail head K)) := by
  classical
  let C := regularMultigraphSurplusSite tail head K A
  obtain ⟨ca, cb, hca, hcb, F, J, hJ, hstate⟩ :=
    exists_multigraphGIsometricPhysicalSupportTransport tail head
      (incidentRepresentation tail head (fun e => G × (K e → G))
        (fun e => regularBundleMatrix (K e)))
      B C hB (isGIsometric_regularMultigraphSurplusSite tail head K A hA)
      (incidentRepresentation_regularBundle_unitary tail head K)
  let I := (regularMultigraphOriginalOutputRegrouping tail head (G := G) K).toLinearIsometry.comp J
  refine ⟨ca, cb, hca, hcb, F, I, fun x σ => congrFun (hJ x) (fun v => (σ.1 v, σ.2 v)), fun h => ?_⟩
  change regularMultigraphOriginalOutputRegrouping tail head K (J _) = _
  rw [hstate]
  apply WithLp.ofLp_injective 2; funext σ
  change (∏ v, (Real.sqrt (ca v) : ℂ) / (Real.sqrt (cb v) : ℂ)) *
      network tail head (fun e => G × (K e → G)) C
        (fun e => regularBundleMatrix (K e) (h e)) (fun v => (σ.1 v, σ.2 v)) = _
  rw [network_regularMultigraphSurplusSite]
  have hcancel :
      (∏ e : Edge, (Real.sqrt ((Fintype.card G : ℝ) ^ Fintype.card (K e)) : ℂ)) *
        (∏ e : Edge, (Real.sqrt ((Fintype.card G : ℝ) ^ Fintype.card (K e)) : ℂ)⁻¹) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun e _ =>
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity)))
  simp only [physicalStateProduct, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    regularMultigraphNormalizedBell, Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_div]
  calc
    _ = ((∏ v, (Real.sqrt (ca v) : ℂ) / (Real.sqrt (cb v) : ℂ)) *
        network tail head (fun _ => G) A (fun e => leftRegularMatrix G (h e)) σ.1 *
        regularMultigraphResidualBell tail head K σ.2) *
      ((∏ e : Edge, (Real.sqrt ((Fintype.card G : ℝ) ^ Fintype.card (K e)) : ℂ)) *
        (∏ e : Edge, (Real.sqrt ((Fintype.card G : ℝ) ^ Fintype.card (K e)) : ℂ)⁻¹)) := by
          rw [hcancel, mul_one, mul_assoc]
    _ = _ := by ring

end MultigraphSurplusTransport

end TNLean.PEPS
