/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.PEPS.Injectivity.CutSpace.DependentBondLocalInverse
import QICLean.Representation.Permutation.RegularBlocking
import TNLean.PEPS.Injectivity.Multiplicity.GraphAveragingBondState
import TNLean.PEPS.Injectivity.Regular.RegularTorusSite
import QICLean.Algebra.Kronecker.MaximallyEntangled
import TNLean.PEPS.Injectivity.GInjective.GIsometricSupportCoordinates
import TNLean.PEPS.Injectivity.Boundary.PhysicalStateNormalization

/-!
# Physical bond separation on directed multigraphs with edge-dependent bundles

On any finite directed multigraph `(tail, head)` — allowing parallel edges,
self-loops, isolated vertices, disconnected components, and empty vertex or
edge sets — let `G` be a finite group and let `K : Edge → Type*` assign an
independently chosen finite surplus index set (possibly empty) to each edge.
Each edge `e` carries the bundled alphabet `G × (K e → G)` with simultaneous
left-regular translation `regularBundleMatrix (K e)`.

Applying `(a, b) ↦ (a, a⁻¹ • b)` locally on every incident half-edge at each
vertex and regrouping the distinguished and surplus physical registers defines
a full-space physical unitary `U = regularMultigraphBlockingIsometry tail head K`.
For every edge-dependent closure family `h : Edge → G`,

  `U Ψ_{K, h} = (∏ e, √(|G|^{|K e|})) • (Ψ_{0, h} ⊗ Ω_K),  ‖Ω_K‖ = 1`,

where `Ψ_{0, h}` is the single-regular-bond averaging network with edge closures
`h` and `Ω_K` is the `h`-independent unit-normalized product of maximally
entangled pairs over all surplus bonds `(e, k)`.

For arbitrary vertex-dependent finite physical spaces `Phys v` and local
`G`-isometric site tensors `A v` (no ambient surjectivity assumed), composing
`U` with the product of normalized local adjoints `J_v = c_v^{-1/2} T_vᴴ`
restricts to one Hilbert-space isometry `I` on `S = ran(⨂_v T_v)`. Every
inserted contraction `Ψ_{A, h}` lies in `S`, and `I` simultaneously separates
all closures `h` and their coherent superpositions with all positive local and
Bell factors retained.

Source: SCP10, arXiv:1001.3807, Observations 6.4–6.5,
`Papers/1001.3807/paper_v3.tex`, lines 1765–1880, and oriented insertions in
Definition 5.6, lines 1515–1525.
See `docs/paper-gaps/scp10_general_group_physical_blocking.tex`.
-/

noncomputable section

open scoped BigOperators Matrix
open TNLean.Network.DependentBondNetwork

namespace TNLean.PEPS

open DependentBondNetwork

section RegularBundleMatrix

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
variable (K : Type*) [Fintype K] [DecidableEq K]

/-- Simultaneous regular translation on one distinguished bond and a finite
family of additional bonds. Source: SCP10, lines 1830–1848. -/
def regularBundleMatrix : G →* Matrix (G × (K → G)) (G × (K → G)) ℂ :=
  Matrix.permMatrixHom.comp (MulAction.toPermHom G (G × (K → G)))

/-- The bundled representation is simultaneous translation in the physical
coordinate basis. Source: SCP10, lines 1830–1848. -/
theorem regularBundleMatrix_apply (g : G) (x y : G × (K → G)) :
    regularBundleMatrix K g x y = if x = g • y then 1 else 0 := by
  simp [regularBundleMatrix, Matrix.permMatrixHom_apply, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_apply, MulAction.toPerm_symm_apply, eq_inv_smul_iff, eq_comm]

/-- The explicit physical relative coordinates separate the matrix element
into one regular factor and an identity factor. Source: SCP10, lines 1840–1873. -/
theorem regularBundleMatrix_blocking (g : G) (x y : G × (K → G)) :
    regularBundleMatrix K g (RegularRepresentation.blockingFamilyEquiv K x)
        (RegularRepresentation.blockingFamilyEquiv K y) =
      leftRegularMatrix G g x.1 y.1 * (if x.2 = y.2 then 1 else 0) := by
  rw [regularBundleMatrix_apply, leftRegularMatrix_apply]
  have he : RegularRepresentation.blockingFamilyEquiv K x =
      g • RegularRepresentation.blockingFamilyEquiv K y ↔ x.1 = g * y.1 ∧ x.2 = y.2 := by
    rw [← RegularRepresentation.blockingFamilyEquiv_smul,
      Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  simp only [he, ite_zero_mul_ite_zero, mul_one]

end RegularBundleMatrix

section RelativeCoordinates

variable {Vertex Edge : Type*} (tail head : Edge → Vertex)
variable {G : Type*} [Group G] (K : Edge → Type*)

/-- Vertex-local relative-coordinate permutation `(a, b) ↦ (a, a⁻¹ • b)` on all
incident half-edges of a vertex, with edge-dependent surplus sets `K e`.
Source: SCP10, Observation 6.5, lines 1840–1873. -/
def regularMultigraphLocalBlockingEquiv (v : Vertex) :
    LocalConfig tail head (fun e => G × (K e → G)) v ≃
      (LocalConfig tail head (fun _ => G) v ×
        LocalConfig tail head (fun e => K e → G) v) where
  toFun σ := (fun p => (σ p).1, fun p => (σ p).1⁻¹ • (σ p).2)
  invFun τ p := RegularRepresentation.blockingFamilyEquiv (K p.val.1) (τ.1 p, τ.2 p)
  left_inv σ := by funext p; simp [RegularRepresentation.blockingFamilyEquiv]
  right_inv τ := by
    apply Prod.ext
    · rfl
    · funext p k
      simp [RegularRepresentation.blockingFamilyEquiv, Pi.smul_apply, smul_eq_mul]

/-- The vertex-local relative-coordinate unitary matrix `U_v` mapping the
incident bundled basis at `v` to its separated distinguished and surplus
registers. Source: SCP10, Observation 6.5, lines 1840–1873. -/
def regularMultigraphLocalBlockingMatrix (v : Vertex) :
    Matrix
      (LocalConfig tail head (fun _ => G) v ×
        LocalConfig tail head (fun e => K e → G) v)
      (LocalConfig tail head (fun e => G × (K e → G)) v) ℂ :=
  fun τ σ =>
    letI := Classical.decEq (LocalConfig tail head (fun _ => G) v ×
      LocalConfig tail head (fun e => K e → G) v)
    if regularMultigraphLocalBlockingEquiv tail head K v σ = τ then 1 else 0

/-- Every vertex-local relative-coordinate matrix `U_v` is unitary between its
input and output local physical spaces. Source: SCP10, lines 1851–1864. -/
theorem regularMultigraphLocalBlockingMatrix_isUnitaryBetween
    [Fintype Edge] [DecidableEq Vertex] [DecidableEq Edge]
    [Fintype G] [DecidableEq G] [∀ e, Fintype (K e)] [∀ e, DecidableEq (K e)] (v : Vertex) :
    (regularMultigraphLocalBlockingMatrix tail head (G := G) K v).IsUnitaryBetween := by
  classical
  let e := regularMultigraphLocalBlockingEquiv tail head (G := G) K v
  have hApply (τ) (σ) :
      regularMultigraphLocalBlockingMatrix tail head (G := G) K v τ σ =
        if e σ = τ then 1 else 0 := by
    dsimp only [regularMultigraphLocalBlockingMatrix, e]; convert rfl
  constructor
  · ext σ₁ σ₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hApply]
    rw [Finset.sum_eq_single (e σ₁)]
    · simp [e.injective.eq_iff, eq_comm]
    · intro τ _ hτ; simp [Ne.symm hτ]
    · simp
  · ext τ₁ τ₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hApply]
    rw [Finset.sum_eq_single (e.symm τ₁)]
    · simp [e.apply_symm_apply]
    · intro σ _ hσ
      have hne : e σ ≠ τ₁ := fun h => hσ (by rw [← h, e.symm_apply_apply])
      simp [hne]
    · simp

/-- Global physical relative-coordinate bijection: apply the vertex-local
coordinate change at every vertex and regroup the distinguished and surplus
physical registers. Source: SCP10, Observation 6.5, lines 1851–1873. -/
def regularMultigraphBlockingEquiv :
    ((v : Vertex) → LocalConfig tail head (fun e => G × (K e → G)) v) ≃
      (((v : Vertex) → LocalConfig tail head (fun _ => G) v) ×
        ((v : Vertex) → LocalConfig tail head (fun e => K e → G) v)) :=
  (Equiv.piCongrRight (regularMultigraphLocalBlockingEquiv tail head K)).trans
    (Equiv.arrowProdEquivProdArrow Vertex _ _)

/-- The same physical unitary on coefficient functions.
Source: SCP10, Observation 6.5, lines 1851–1873. -/
def regularMultigraphBlocking :
    (((v : Vertex) → LocalConfig tail head (fun e => G × (K e → G)) v) → ℂ) ≃ₗ[ℂ]
      ((((v : Vertex) → LocalConfig tail head (fun _ => G) v) ×
        ((v : Vertex) → LocalConfig tail head (fun e => K e → G) v)) → ℂ) :=
  LinearEquiv.piCongrLeft' ℂ (fun _ => ℂ) (regularMultigraphBlockingEquiv tail head K)

section FiniteBlocking

variable [Fintype Vertex] [Fintype Edge] [DecidableEq Vertex] [DecidableEq Edge]
variable [Fintype G] [∀ e, Fintype (K e)] [∀ e, DecidableEq (K e)]

/-- The full-space physical relative-coordinate unitary `U` on the multigraph
Hilbert space, isometric and surjective on the entire physical space.
Source: SCP10, Observation 6.5, lines 1851–1864. -/
def regularMultigraphBlockingIsometry :
    EuclideanSpace ℂ
        ((v : Vertex) → LocalConfig tail head (fun e => G × (K e → G)) v) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ
        (((v : Vertex) → LocalConfig tail head (fun _ => G) v) ×
          ((v : Vertex) → LocalConfig tail head (fun e => K e → G) v)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (regularMultigraphBlockingEquiv tail head K)

/-- The Hilbert-space unitary and the coefficient operation are the same map.
Source: SCP10, Observation 6.5, lines 1851–1864. -/
theorem regularMultigraphBlockingIsometry_apply
    (ψ : EuclideanSpace ℂ
      ((v : Vertex) → LocalConfig tail head (fun e => G × (K e → G)) v))
    (σ : ((v : Vertex) → LocalConfig tail head (fun _ => G) v) ×
      ((v : Vertex) → LocalConfig tail head (fun e => K e → G) v)) :
    regularMultigraphBlockingIsometry tail head K ψ σ =
      regularMultigraphBlocking tail head K (fun x => ψ x) σ := rfl

/-- The global physical unitary `U` is the Kronecker product `⨂_v U_v` of the
vertex-local unitaries followed by regrouping the output registers.
Source: SCP10, Observation 6.5, lines 1851–1864. -/
theorem regularMultigraphBlocking_eq_piKronecker
    (ψ : ((v : Vertex) → LocalConfig tail head (fun e => G × (K e → G)) v) → ℂ)
    (σ : ((v : Vertex) → LocalConfig tail head (fun _ => G) v) ×
      ((v : Vertex) → LocalConfig tail head (fun e => K e → G) v)) :
    regularMultigraphBlocking tail head K ψ σ =
      (Matrix.piKronecker (regularMultigraphLocalBlockingMatrix tail head K) *ᵥ ψ)
        (fun v => (σ.1 v, σ.2 v)) := by
  classical
  rw [Matrix.piKronecker_mulVec_apply]
  have hprod (x : (v : Vertex) → LocalConfig tail head (fun e => G × (K e → G)) v) :
      (∏ v, regularMultigraphLocalBlockingMatrix tail head K v (σ.1 v, σ.2 v) (x v)) =
        if x = (regularMultigraphBlockingEquiv tail head K).symm σ then 1 else 0 := by
    have hpt (v : Vertex) :
        regularMultigraphLocalBlockingMatrix tail head K v (σ.1 v, σ.2 v) (x v) =
          if x v = (regularMultigraphBlockingEquiv tail head K).symm σ v then 1 else 0 := by
      dsimp only [regularMultigraphLocalBlockingMatrix]
      have hiff : regularMultigraphLocalBlockingEquiv tail head K v (x v) = (σ.1 v, σ.2 v) ↔
          x v = (regularMultigraphBlockingEquiv tail head K).symm σ v := by
        simpa [regularMultigraphBlockingEquiv] using
          (regularMultigraphLocalBlockingEquiv tail head K v).eq_symm_apply.symm
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (hiff.mp h1) h2
      · exact absurd (hiff.mpr h2) h1
      · rfl
    simp_rw [hpt]
    simp only [Fintype.prod_boole, ← funext_iff]
  simp_rw [hprod]
  simp [regularMultigraphBlocking]

/-- The physical coordinate change preserves every inner product on the full
physical space. Source: SCP10, Observation 6.5, lines 1851–1864. -/
theorem regularMultigraphBlocking_dotProduct
    (ψ φ : ((v : Vertex) → LocalConfig tail head (fun e => G × (K e → G)) v) → ℂ) :
    star (regularMultigraphBlocking tail head K ψ) ⬝ᵥ
        regularMultigraphBlocking tail head K φ = star ψ ⬝ᵥ φ :=
  (regularMultigraphBlockingEquiv tail head K).symm.sum_comp (fun σ => star (ψ σ) * φ σ)

end FiniteBlocking

end RelativeCoordinates

section CanonicalSeparation

variable {Vertex Edge : Type*} [Fintype Edge] (tail head : Edge → Vertex)
variable {G : Type*} [DecidableEq G] (K : Edge → Type*) [∀ e, Fintype (K e)]

/-- Unnormalized product of endpoint-equality Bell vectors on all edge-dependent
surplus registers, keeping both endpoint registers distinct even on self-loops.
Source: SCP10, Observation 6.5, lines 1865–1874. -/
def regularMultigraphResidualBell
    (τ : (v : Vertex) → LocalConfig tail head (fun e => K e → G) v) : ℂ :=
  ∏ e : Edge,
    if (endpointSiteEquiv tail head (fun e => K e → G)).symm τ (e, true) =
        (endpointSiteEquiv tail head (fun e => K e → G)).symm τ (e, false)
      then 1 else 0

/-- Every individual surplus bond `(e, k)` supplies a separate endpoint-equality
factor before normalization. Source: SCP10, lines 1865–1874. -/
theorem regularMultigraphResidualBell_eq_prod
    (τ : (v : Vertex) → LocalConfig tail head (fun e => K e → G) v) :
    regularMultigraphResidualBell tail head K τ =
      ∏ e : Edge, ∏ k : K e,
        if (endpointSiteEquiv tail head (fun e => K e → G)).symm τ (e, true) k =
            (endpointSiteEquiv tail head (fun e => K e → G)).symm τ (e, false) k
          then 1 else 0 := by
  simp only [regularMultigraphResidualBell, Fintype.prod_boole, ← funext_iff]

/-- The squared norm of the unnormalized surplus Bell product is the product of
the edge-dependent surplus dimensions `|G|^{|K e|}`.
Source: SCP10, Observation 6.5, lines 1865–1874. -/
theorem regularMultigraphResidualBell_dotProduct
    [Fintype Vertex] [DecidableEq Vertex] [DecidableEq Edge]
    [Fintype G] [∀ e, DecidableEq (K e)] :
    star (regularMultigraphResidualBell tail head (G := G) K) ⬝ᵥ
        regularMultigraphResidualBell tail head K =
      ∏ e : Edge, (Fintype.card G : ℂ) ^ Fintype.card (K e) := by
  classical
  change (∑ τ, star (regularMultigraphResidualBell tail head K τ) *
      regularMultigraphResidualBell tail head K τ) = _
  rw [← (endpointSiteEquiv tail head (fun e => K e → G)).sum_comp]
  simp only [regularMultigraphResidualBell, Equiv.symm_apply_apply,
    star_prod, ← Finset.prod_mul_distrib]
  have h (e : Edge) (a b : K e → G) :
      star (if a = b then (1 : ℂ) else 0) * (if a = b then 1 else 0) =
        if a = b then 1 else 0 := by split_ifs <;> simp
  simp_rw [h]
  rw [sum_endpoint_prod_eq_prod_sum (fun e => K e → G)
    (fun e a b => if a = b then (1 : ℂ) else 0)]
  exact Finset.prod_congr rfl fun e _ => by simp

/-- Unit-normalized product of Bell pairs over all edge-dependent surplus bonds,
independent of any edge closure assignment `h`. Source: SCP10, lines 1865–1874. -/
def regularMultigraphNormalizedBell [Fintype G]
    (τ : (v : Vertex) → LocalConfig tail head (fun e => K e → G) v) : ℂ :=
  (∏ e : Edge, (Real.sqrt ((Fintype.card G : ℝ) ^ Fintype.card (K e)) : ℂ)⁻¹) *
    regularMultigraphResidualBell tail head K τ

/-- The normalized surplus Bell state equals the literal product of unit
maximally entangled vectors `|Ω_{|G|}⟩` over all surplus bonds `(e, k)`.
Source: SCP10, Observation 6.5, lines 1865–1874. -/
theorem regularMultigraphNormalizedBell_eq_prod_omegaVec [Fintype G]
    (τ : (v : Vertex) → LocalConfig tail head (fun e => K e → G) v) :
    regularMultigraphNormalizedBell tail head K τ =
      ∏ e : Edge, ∏ k : K e,
        Matrix.omegaVec (Fintype.card G)
          (Fintype.equivFin G
            ((endpointSiteEquiv tail head (fun e => K e → G)).symm τ (e, true) k),
           Fintype.equivFin G
            ((endpointSiteEquiv tail head (fun e => K e → G)).symm τ (e, false) k)) := by
  simp only [Matrix.omegaVec_apply, Equiv.apply_eq_iff_eq, one_div]
  have hpt (a b : G) :
      (if a = b then (Real.sqrt (Fintype.card G : ℝ) : ℂ)⁻¹ else 0) =
        (Real.sqrt (Fintype.card G : ℝ) : ℂ)⁻¹ * (if a = b then 1 else 0) := by
    split_ifs <;> simp
  simp_rw [hpt, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rw [regularMultigraphNormalizedBell, regularMultigraphResidualBell_eq_prod]
  congr 1
  refine Finset.prod_congr rfl fun e _ => ?_
  have hsq : Real.sqrt ((Fintype.card G : ℝ) ^ Fintype.card (K e)) =
      (Real.sqrt (Fintype.card G : ℝ)) ^ Fintype.card (K e) := by
    rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) _), ← pow_mul, mul_comm, pow_mul,
      Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [hsq, Complex.ofReal_pow, inv_pow]

section FiniteGroupCanonical

variable [Fintype Vertex] [DecidableEq Vertex] [DecidableEq Edge]
variable [Group G] [Fintype G] [∀ e, DecidableEq (K e)]

/-- The normalized surplus Bell product has unit squared norm, for every finite
group, finite directed multigraph, and edge-dependent surplus family `K`.
Source: SCP10, Observation 6.5, lines 1865–1874. -/
theorem regularMultigraphNormalizedBell_dotProduct :
    star (regularMultigraphNormalizedBell tail head (G := G) K) ⬝ᵥ
        regularMultigraphNormalizedBell tail head K = 1 := by
  let r : Edge → ℂ := fun e =>
    (Real.sqrt ((Fintype.card G : ℝ) ^ Fintype.card (K e)) : ℂ)⁻¹
  have hr (e : Edge) : star (r e) = r e := by simp [r]
  have hrr (e : Edge) : r e * r e = ((Fintype.card G : ℂ) ^ Fintype.card (K e))⁻¹ := by
    simpa only [r, Complex.ofReal_pow, Complex.ofReal_natCast] using
      Complex.ofReal_sqrt_inv_mul_self
        ((Fintype.card G : ℝ) ^ Fintype.card (K e)) (by positivity)
  change star ((∏ e, r e) • regularMultigraphResidualBell tail head K) ⬝ᵥ
      ((∏ e, r e) • regularMultigraphResidualBell tail head K) = 1
  rw [star_smul, smul_dotProduct, dotProduct_smul, regularMultigraphResidualBell_dotProduct]
  simp only [smul_eq_mul, star_prod, hr, ← mul_assoc, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun e _ => ?_
  rw [hrr e, inv_mul_cancel₀]
  exact pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- The normalized surplus Bell product is a unit vector in Hilbert space.
Source: SCP10, Observation 6.5, lines 1865–1874. -/
theorem norm_regularMultigraphNormalizedBell :
    ‖WithLp.toLp 2 (regularMultigraphNormalizedBell tail head (G := G) K)‖ = 1 := by
  have h :
      ‖WithLp.toLp 2 (regularMultigraphNormalizedBell tail head (G := G) K)‖ ^ 2 = 1 := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm,
      WithLp.ofLp_toLp, regularMultigraphNormalizedBell_dotProduct]
    rfl
  nlinarith [norm_nonneg (WithLp.toLp 2 (regularMultigraphNormalizedBell tail head (G := G) K))]

/-- Exact unnormalized Bell-pair separation for the canonical averaging network
on an arbitrary finite directed multigraph with edge-dependent surplus sets
`K e` and arbitrary simultaneous edge closures `h : Edge → G`.
Source: SCP10, Observation 6.5 and Definition 5.6, lines 1840–1880 and 1515–1525. -/
theorem regularMultigraphBlocking_averagingSite (h : Edge → G) :
    regularMultigraphBlocking tail head K
        (network tail head (fun e => G × (K e → G))
          (DependentBondNetwork.averagingSite tail head (fun e => G × (K e → G))
            (fun e => regularBundleMatrix (K e)))
          (fun e => regularBundleMatrix (K e) (h e))) =
      fun σ =>
        network tail head (fun _ => G)
          (DependentBondNetwork.averagingSite tail head (fun _ => G)
            (fun _ => leftRegularMatrix G))
          (fun e => leftRegularMatrix G (h e)) σ.1 *
          regularMultigraphResidualBell tail head K σ.2 := by
  funext σ
  change network tail head (fun e => G × (K e → G))
      (DependentBondNetwork.averagingSite tail head (fun e => G × (K e → G))
        (fun e => regularBundleMatrix (K e)))
      (fun e => regularBundleMatrix (K e) (h e))
      ((regularMultigraphBlockingEquiv tail head K).symm σ) = _
  rw [network_averagingSite, network_averagingSite]
  have hsymm (v : Vertex) (p : IncidentEndpoint tail head v) :
      (regularMultigraphBlockingEquiv tail head K).symm σ v p =
        RegularRepresentation.blockingFamilyEquiv (K p.val.1) (σ.1 v p, σ.2 v p) := rfl
  have hpt (q : Vertex → G) (e : Edge) :
      (regularBundleMatrix (K e) (q (head e)) * regularBundleMatrix (K e) (h e) *
          regularBundleMatrix (K e) (q (tail e))⁻¹)
        ((endpointSiteEquiv tail head (fun e => G × (K e → G))).symm
          ((regularMultigraphBlockingEquiv tail head K).symm σ) (e, true))
        ((endpointSiteEquiv tail head (fun e => G × (K e → G))).symm
          ((regularMultigraphBlockingEquiv tail head K).symm σ) (e, false)) =
        (leftRegularMatrix G (q (head e)) * leftRegularMatrix G (h e) *
            leftRegularMatrix G (q (tail e))⁻¹)
          ((endpointSiteEquiv tail head (fun _ => G)).symm σ.1 (e, true))
          ((endpointSiteEquiv tail head (fun _ => G)).symm σ.1 (e, false)) *
          if (endpointSiteEquiv tail head (fun e => K e → G)).symm σ.2 (e, true) =
              (endpointSiteEquiv tail head (fun e => K e → G)).symm σ.2 (e, false)
            then 1 else 0 := by
    simp only [← map_mul, endpointSiteEquiv_symm_apply, hsymm]
    exact regularBundleMatrix_blocking (K e) (q (head e) * h e * (q (tail e))⁻¹) _ _
  simp_rw [hpt, Finset.prod_mul_distrib]
  simp only [regularMultigraphResidualBell, ← Finset.sum_mul, ← mul_assoc]

/-- Normalized coefficient-level Bell-pair separation on an arbitrary finite
directed multigraph with edge-dependent surplus sets `K e` and arbitrary edge
closures `h : Edge → G`. Source: SCP10, Observation 6.5, lines 1840–1880. -/
theorem regularMultigraphBlocking_averagingSite_normalized (h : Edge → G) :
    regularMultigraphBlocking tail head K
        (network tail head (fun e => G × (K e → G))
          (DependentBondNetwork.averagingSite tail head (fun e => G × (K e → G))
            (fun e => regularBundleMatrix (K e)))
          (fun e => regularBundleMatrix (K e) (h e))) =
      fun σ =>
        (∏ e : Edge, (Real.sqrt ((Fintype.card G : ℝ) ^ Fintype.card (K e)) : ℂ)) *
          network tail head (fun _ => G)
            (DependentBondNetwork.averagingSite tail head (fun _ => G)
              (fun _ => leftRegularMatrix G))
            (fun e => leftRegularMatrix G (h e)) σ.1 *
          regularMultigraphNormalizedBell tail head K σ.2 := by
  rw [regularMultigraphBlocking_averagingSite]
  funext σ
  have hcancel :
      (∏ e : Edge, (Real.sqrt ((Fintype.card G : ℝ) ^ Fintype.card (K e)) : ℂ)) *
        (∏ e : Edge,
          (Real.sqrt ((Fintype.card G : ℝ) ^ Fintype.card (K e)) : ℂ)⁻¹) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun e _ =>
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity)))
  simp only [regularMultigraphNormalizedBell, ← mul_assoc]
  rw [mul_right_comm _ (network _ _ _ _ _ σ.1), hcancel, one_mul]

/-- Hilbert-space form of canonical Bell-pair separation: the full-space
physical unitary `U` maps `Ψ_{K, h}` to the scaled tensor product of `Ψ_{0, h}`
with the `h`-independent unit Bell state `Ω_K`.
Source: SCP10, Observation 6.5, lines 1840–1880. -/
theorem regularMultigraphBlockingIsometry_averagingSite (h : Edge → G) :
    regularMultigraphBlockingIsometry tail head K
        (WithLp.toLp 2 (network tail head (fun e => G × (K e → G))
          (DependentBondNetwork.averagingSite tail head (fun e => G × (K e → G))
            (fun e => regularBundleMatrix (K e)))
          (fun e => regularBundleMatrix (K e) (h e)))) =
      (∏ e : Edge, (Real.sqrt ((Fintype.card G : ℝ) ^ Fintype.card (K e)) : ℂ)) •
        physicalStateProduct
          (WithLp.toLp 2 (network tail head (fun _ => G)
            (DependentBondNetwork.averagingSite tail head (fun _ => G)
              (fun _ => leftRegularMatrix G))
            (fun e => leftRegularMatrix G (h e))))
          (WithLp.toLp 2 (regularMultigraphNormalizedBell tail head K)) := by
  apply WithLp.ofLp_injective 2
  funext σ
  have heq := congrFun (regularMultigraphBlocking_averagingSite_normalized tail head K h) σ
  simpa only [regularMultigraphBlockingIsometry_apply, WithLp.ofLp_toLp, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul, physicalStateProduct, mul_assoc] using heq

end FiniteGroupCanonical

end CanonicalSeparation

section SupportTransport

variable {Vertex Edge : Type*} (tail head : Edge → Vertex)

/-- Both incoming and outgoing legs of a bundled regular edge carry the same
simultaneous left translation in the coordinate basis.
Source: SCP10, Observation 6.5, lines 1830–1864. -/
theorem incidentMatrix_regularBundle_apply
    [Fintype Edge] [DecidableEq Vertex]
    {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (K : Edge → Type*) [∀ e, Fintype (K e)] [∀ e, DecidableEq (K e)]
    (v : Vertex) (g : G)
    (σ η : LocalConfig tail head (fun e => G × (K e → G)) v) :
    incidentMatrix tail head (fun e => G × (K e → G))
        (fun e => regularBundleMatrix (K e)) v g σ η =
      if σ = g • η then 1 else 0 := by
  have h (p : IncidentEndpoint tail head v) :
      (if p.val.2 then regularBundleMatrix (K p.val.1) g (σ p) (η p)
        else regularBundleMatrix (K p.val.1) g⁻¹ (η p) (σ p)) =
          if σ p = g • η p then 1 else 0 := by
    cases p.val.2
    · simp only [Bool.false_eq_true, ↓reduceIte, regularBundleMatrix_apply,
        eq_inv_smul_iff, eq_comm]
    · simp only [↓reduceIte, regularBundleMatrix_apply]
  simp only [incidentMatrix, h, Fintype.prod_boole, ← funext_iff]
  rfl

/-- The incident bundled representation permutes the full local virtual basis
by simultaneous left translation. Source: SCP10, lines 1830–1864. -/
theorem incidentRepresentation_regularBundle_apply
    [Fintype Edge] [DecidableEq Vertex] [DecidableEq Edge]
    {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (K : Edge → Type*) [∀ e, Fintype (K e)] [∀ e, DecidableEq (K e)]
    (v : Vertex) (g : G)
    (x : LocalConfig tail head (fun e => G × (K e → G)) v → ℂ)
    (σ : LocalConfig tail head (fun e => G × (K e → G)) v) :
    incidentRepresentation tail head (fun e => G × (K e → G))
        (fun e => regularBundleMatrix (K e)) v g x σ = x (g⁻¹ • σ) := by
  rw [incidentRepresentation_apply]
  have he (η : LocalConfig tail head (fun e => G × (K e → G)) v) :
      σ = g • η ↔ η = g⁻¹ • σ := by rw [eq_inv_smul_iff, eq_comm]
  simp [Matrix.mulVec, dotProduct, incidentMatrix_regularBundle_apply, he]

/-- Unitarity of the bundled incident action at every vertex (including isolated
vertices, self-loops, and parallel edges). Source: SCP10, lines 1830–1864. -/
theorem incidentRepresentation_regularBundle_unitary
    [Fintype Edge] [DecidableEq Vertex] [DecidableEq Edge]
    {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (K : Edge → Type*) [∀ e, Fintype (K e)] [∀ e, DecidableEq (K e)]
    (v : Vertex) (g : G)
    (x y : LocalConfig tail head (fun e => G × (K e → G)) v → ℂ) :
    star (incidentRepresentation tail head (fun e => G × (K e → G))
        (fun e => regularBundleMatrix (K e)) v g x) ⬝ᵥ
      incidentRepresentation tail head (fun e => G × (K e → G))
        (fun e => regularBundleMatrix (K e)) v g y = star x ⬝ᵥ y := by
  simp only [dotProduct, Pi.star_apply, incidentRepresentation_regularBundle_apply]
  exact Equiv.sum_comp
    (MulAction.toPermHom G (LocalConfig tail head (fun e => G × (K e → G)) v) g⁻¹)
    (fun σ => star (x σ) * y σ)

/-- Every contracted network state on a directed multigraph with arbitrary
inserted bond matrices lies in the product of the local site-map ranges.
Source: SCP10, Observation 6.4, lines 1765–1820. -/
theorem network_mem_range_piKronecker_siteMap
    [Fintype Vertex] [Fintype Edge] [DecidableEq Vertex] [DecidableEq Edge]
    {D : Edge → Type*} [∀ e, Fintype (D e)] {Phys : Vertex → Type*}
    (A : (v : Vertex) → LocalConfig tail head D v → Phys v → ℂ)
    (B : (e : Edge) → Matrix (D e) (D e) ℂ) :
    network tail head D A B ∈
      LinearMap.range (Matrix.piKronecker (fun v s η => A v η s)).mulVecLin := by
  classical
  refine ⟨∑ β : EndpointConfig D,
    bondWeight D B β • Pi.single (endpointSiteEquiv tail head D β) 1, ?_⟩
  simp only [map_sum, map_smul, Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
  ext σ
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, network]
  rfl

/-- Hilbert-space physical-range membership for arbitrary inserted multigraph
contractions. Source: SCP10, Observation 6.4, lines 1765–1820. -/
theorem network_mem_euclideanRange_piKronecker_siteMap
    [Fintype Vertex] [Fintype Edge] [DecidableEq Vertex] [DecidableEq Edge]
    {D : Edge → Type*} [∀ e, Fintype (D e)] [∀ e, DecidableEq (D e)]
    {Phys : Vertex → Type*}
    (A : (v : Vertex) → LocalConfig tail head D v → Phys v → ℂ)
    (B : (e : Edge) → Matrix (D e) (D e) ℂ) :
    WithLp.toLp 2 (network tail head D A B) ∈
      (Matrix.toEuclideanLin (Matrix.piKronecker (fun v s η => A v η s))).range := by
  obtain ⟨x, hx⟩ := network_mem_range_piKronecker_siteMap tail head A B
  exact ⟨WithLp.toLp 2 x, congrArg (WithLp.toLp 2) hx⟩

/-- Local Gram equalities preserve every physical inner product on the product
of local site ranges, with no ambient surjectivity assumption.
Source: SCP10, Observation 6.4, lines 1765–1820. -/
theorem piKronecker_dotProduct_on_range
    [Fintype Vertex] [DecidableEq Vertex] {P Q I : Vertex → Type*}
    [∀ v, Fintype (P v)] [∀ v, Fintype (Q v)] [∀ v, Fintype (I v)]
    (F : (v : Vertex) → Matrix (Q v) (P v) ℂ)
    (T : (v : Vertex) → Matrix (P v) (I v) ℂ)
    (h : ∀ v, (F v * T v)ᴴ * (F v * T v) = (T v)ᴴ * T v)
    (ψ φ : ((v : Vertex) → P v) → ℂ)
    (hψ : ψ ∈ LinearMap.range (Matrix.piKronecker T).mulVecLin)
    (hφ : φ ∈ LinearMap.range (Matrix.piKronecker T).mulVecLin) :
    star (Matrix.piKronecker F *ᵥ ψ) ⬝ᵥ
      (Matrix.piKronecker F *ᵥ φ) = star ψ ⬝ᵥ φ := by
  obtain ⟨x, rfl⟩ := hψ
  obtain ⟨y, rfl⟩ := hφ
  have hGram :
      (Matrix.piKronecker F * Matrix.piKronecker T)ᴴ *
          (Matrix.piKronecker F * Matrix.piKronecker T) =
        (Matrix.piKronecker T)ᴴ * Matrix.piKronecker T := by
    simp only [Matrix.piKronecker_mul, Matrix.conjTranspose_piKronecker, h]
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.star_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hGram]

variable {G : Type*} (K : Edge → Type*) {Phys : Vertex → Type*}

/-- The explicit local normalized adjoint `J_v = c_v^{-1/2} T_vᴴ` at each
vertex of the directed multigraph. Source: SCP10, Observation 6.4, lines 1765–1820. -/
def regularMultigraphSupportMatrix
    (A : (v : Vertex) → LocalConfig tail head (fun e => G × (K e → G)) v → Phys v → ℂ)
    (c : Vertex → ℝ) (v : Vertex) :
    Matrix (LocalConfig tail head (fun e => G × (K e → G)) v) (Phys v) ℂ :=
  (Real.sqrt (c v) : ℂ)⁻¹ • (Matrix.of fun s η => A v η s)ᴴ

/-- The normalized adjoint entries are scaled complex conjugates of the site
tensor entries. Source: SCP10, Observation 6.4, lines 1770–1788. -/
theorem regularMultigraphSupportMatrix_apply
    (A : (v : Vertex) → LocalConfig tail head (fun e => G × (K e → G)) v → Phys v → ℂ)
    (c : Vertex → ℝ) (v : Vertex)
    (α : LocalConfig tail head (fun e => G × (K e → G)) v) (s : Phys v) :
    regularMultigraphSupportMatrix tail head K A c v α s =
      (Real.sqrt (c v) : ℂ)⁻¹ * star (A v α s) := rfl

/-- The full physical disentangler `U ∘ (⨂_v J_v)`: apply normalized local
adjoints at every vertex, then apply the local relative-coordinate unitary.
Source: SCP10, Observations 6.4–6.5, lines 1765–1880. -/
def regularMultigraphPhysicalDisentangler
    [Fintype Vertex] [DecidableEq Vertex] [Group G] [∀ v, Fintype (Phys v)]
    (A : (v : Vertex) → LocalConfig tail head (fun e => G × (K e → G)) v → Phys v → ℂ)
    (c : Vertex → ℝ) :
    (((v : Vertex) → Phys v) → ℂ) →ₗ[ℂ]
      ((((v : Vertex) → LocalConfig tail head (fun _ => G) v) ×
        ((v : Vertex) → LocalConfig tail head (fun e => K e → G) v)) → ℂ) :=
  (regularMultigraphBlocking tail head K).toLinearMap ∘ₗ
    (Matrix.piKronecker (regularMultigraphSupportMatrix tail head K A c)).mulVecLin

/-- The physical disentangler acts as the vertexwise Kronecker product
`⨂_v (U_v J_v)` followed by regrouping the two output registers.
Source: SCP10, Observations 6.4–6.5, lines 1765–1880. -/
theorem regularMultigraphPhysicalDisentangler_apply_eq_piKronecker
    [Fintype Vertex] [Fintype Edge] [DecidableEq Vertex] [DecidableEq Edge]
    [Group G] [Fintype G] [∀ e, Fintype (K e)] [∀ e, DecidableEq (K e)]
    [∀ v, Fintype (Phys v)]
    (A : (v : Vertex) → LocalConfig tail head (fun e => G × (K e → G)) v → Phys v → ℂ)
    (c : Vertex → ℝ) (ψ : ((v : Vertex) → Phys v) → ℂ)
    (σ : ((v : Vertex) → LocalConfig tail head (fun _ => G) v) ×
      ((v : Vertex) → LocalConfig tail head (fun e => K e → G) v)) :
    regularMultigraphPhysicalDisentangler tail head K A c ψ σ =
      (Matrix.piKronecker (fun v =>
          regularMultigraphLocalBlockingMatrix tail head K v *
            regularMultigraphSupportMatrix tail head K A c v) *ᵥ ψ)
        (fun v => (σ.1 v, σ.2 v)) := by
  simp only [regularMultigraphPhysicalDisentangler, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, Matrix.mulVecLin_apply,
    regularMultigraphBlocking_eq_piKronecker, Matrix.mulVec_mulVec, Matrix.piKronecker_mul]

section Capstones

variable [Fintype Vertex] [Fintype Edge] [DecidableEq Vertex] [DecidableEq Edge]
variable [Group G] [Fintype G] [DecidableEq G]
variable [∀ e, Fintype (K e)] [∀ e, DecidableEq (K e)] [∀ v, Fintype (Phys v)]

/-- Local `G`-isometry on an arbitrary finite directed multigraph with
edge-dependent surplus sets `K e` gives one vertex-local physical disentangler
preserving all inner products on `S = ran(⨂_v T_v)` and simultaneously
separating every edge-closure contraction `Ψ_{A, h}` into `Ψ_{0, h} ⊗ Ω_K`,
retaining every positive local and Bell factor.
Source: SCP10, Observations 6.4–6.5 and Definition 5.6, lines 1765–1880 and 1515–1525. -/
theorem exists_regularMultigraphPhysicalDisentangler
    (A : (v : Vertex) → LocalConfig tail head (fun e => G × (K e → G)) v → Phys v → ℂ)
    (hA : ∀ v, IsGIsometric
      (incidentRepresentation tail head
        (fun e => G × (K e → G)) (fun e => regularBundleMatrix (K e)) v)
      (localSiteMap tail head (fun e => G × (K e → G)) A v)) :
    ∃ c : Vertex → ℝ, (∀ v, 0 < c v) ∧
      (∀ v,
        ∀ x ∈ (localSiteMap tail head (fun e => G × (K e → G)) A v).range,
        ∀ y ∈ (localSiteMap tail head (fun e => G × (K e → G)) A v).range,
        star (regularMultigraphSupportMatrix tail head K A c v *ᵥ x) ⬝ᵥ
          (regularMultigraphSupportMatrix tail head K A c v *ᵥ y) = star x ⬝ᵥ y) ∧
      (∀ ψ ∈ LinearMap.range (Matrix.piKronecker (fun v s η => A v η s)).mulVecLin,
        ∀ φ ∈ LinearMap.range (Matrix.piKronecker (fun v s η => A v η s)).mulVecLin,
        star (regularMultigraphPhysicalDisentangler tail head K A c ψ) ⬝ᵥ
          regularMultigraphPhysicalDisentangler tail head K A c φ = star ψ ⬝ᵥ φ) ∧
      ∀ h : Edge → G,
        (star (regularMultigraphPhysicalDisentangler tail head K A c
            (network tail head (fun e => G × (K e → G)) A
              (fun e => regularBundleMatrix (K e) (h e)))) ⬝ᵥ
          regularMultigraphPhysicalDisentangler tail head K A c
            (network tail head (fun e => G × (K e → G)) A
              (fun e => regularBundleMatrix (K e) (h e))) =
          star (network tail head (fun e => G × (K e → G)) A
              (fun e => regularBundleMatrix (K e) (h e))) ⬝ᵥ
            network tail head (fun e => G × (K e → G)) A
              (fun e => regularBundleMatrix (K e) (h e))) ∧
        regularMultigraphPhysicalDisentangler tail head K A c
            (network tail head (fun e => G × (K e → G)) A
              (fun e => regularBundleMatrix (K e) (h e))) =
          fun σ =>
            (∏ v, (Real.sqrt (c v) : ℂ)) *
              (∏ e : Edge, (Real.sqrt ((Fintype.card G : ℝ) ^ Fintype.card (K e)) : ℂ)) *
              network tail head (fun _ => G)
                (DependentBondNetwork.averagingSite tail head (fun _ => G)
                  (fun _ => leftRegularMatrix G))
                (fun e => leftRegularMatrix G (h e)) σ.1 *
              regularMultigraphNormalizedBell tail head K σ.2 := by
  classical
  choose c hc hacc using fun v => (hA v).exists_accessibleCoordinates
    (incidentRepresentation_regularBundle_unitary tail head K v)
  have hJmat (v : Vertex) :
      regularMultigraphSupportMatrix tail head K A c v =
        LinearMap.toMatrix' ((Real.sqrt (c v) : ℂ)⁻¹ •
          coordinateAdjoint (localSiteMap tail head (fun e => G × (K e → G)) A v)) := by
    simp only [regularMultigraphSupportMatrix, map_smul, coordinateAdjoint]
    change _ = (Real.sqrt (c v) : ℂ)⁻¹ •
      LinearMap.toMatrix' (LinearMap.toMatrix' _).conjTranspose.mulVecLin
    rw [Matrix.toMatrix'_mulVecLin]
    congr 2; ext s η
    rw [LinearMap.toMatrix'_apply, localSiteMap_apply]; simp [Pi.single_apply]
  have hlocal (v : Vertex)
      (x) (hx : x ∈ (localSiteMap tail head (fun e => G × (K e → G)) A v).range)
      (y) (hy : y ∈ (localSiteMap tail head (fun e => G × (K e → G)) A v).range) :
      star (regularMultigraphSupportMatrix tail head K A c v *ᵥ x) ⬝ᵥ
        (regularMultigraphSupportMatrix tail head K A c v *ᵥ y) = star x ⬝ᵥ y := by
    rw [hJmat v, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
    exact (hacc v).2 x hx y hy
  have hGram (v : Vertex) :
      (regularMultigraphSupportMatrix tail head K A c v * (Matrix.of fun s η => A v η s))ᴴ *
        (regularMultigraphSupportMatrix tail head K A c v * (Matrix.of fun s η => A v η s)) =
      (Matrix.of fun s η => A v η s)ᴴ * (Matrix.of fun s η => A v η s) := by
    ext η ξ
    let T : Matrix (Phys v) (LocalConfig tail head (fun e => G × (K e → G)) v) ℂ :=
      Matrix.of fun s α => A v α s
    have hη : T.col η ∈ (localSiteMap tail head (fun e => G × (K e → G)) A v).range :=
      ⟨Pi.single η 1, Matrix.mulVec_single_one T η⟩
    have hξ : T.col ξ ∈ (localSiteMap tail head (fun e => G × (K e → G)) A v).range :=
      ⟨Pi.single ξ 1, Matrix.mulVec_single_one T ξ⟩
    change star ((regularMultigraphSupportMatrix tail head K A c v * T).col η) ⬝ᵥ
      (regularMultigraphSupportMatrix tail head K A c v * T).col ξ =
        star (T.col η) ⬝ᵥ T.col ξ
    rw [Matrix.col_mul_eq_mulVec_col, Matrix.col_mul_eq_mulVec_col]
    exact hlocal v _ hη _ hξ
  have hglobal
      (ψ) (hψ : ψ ∈ LinearMap.range (Matrix.piKronecker (fun v s η => A v η s)).mulVecLin)
      (φ) (hφ : φ ∈ LinearMap.range (Matrix.piKronecker (fun v s η => A v η s)).mulVecLin) :
      star (regularMultigraphPhysicalDisentangler tail head K A c ψ) ⬝ᵥ
        regularMultigraphPhysicalDisentangler tail head K A c φ = star ψ ⬝ᵥ φ := by
    simp only [regularMultigraphPhysicalDisentangler, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, Matrix.mulVecLin_apply, regularMultigraphBlocking_dotProduct]
    exact piKronecker_dotProduct_on_range _ _ hGram ψ φ hψ hφ
  have hsite : DependentBondNetwork.physicalMapSite tail head (fun e => G × (K e → G))
      (regularMultigraphSupportMatrix tail head K A c) A =
      fun v η s => (Real.sqrt (c v) : ℂ) *
        DependentBondNetwork.averagingSite tail head (fun e => G × (K e → G))
          (fun e => regularBundleMatrix (K e)) v η s := by
    apply localSiteMap_family_injective tail head (fun e => G × (K e → G))
    intro v
    rw [localSiteMap_physicalMapSite, hJmat v,
      show Matrix.mulVecLin (LinearMap.toMatrix' ((Real.sqrt (c v) : ℂ)⁻¹ •
        coordinateAdjoint (localSiteMap tail head (fun e => G × (K e → G)) A v))) =
        (Real.sqrt (c v) : ℂ)⁻¹ •
          coordinateAdjoint (localSiteMap tail head (fun e => G × (K e → G)) A v) from
        LinearMap.mulVecLin_toMatrix' _, (hacc v).1, ← localSiteMap_averagingSite]
    apply LinearMap.ext; intro x; funext s
    simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, localSiteMap_apply,
      Finset.mul_sum, mul_assoc]
  refine ⟨c, hc, hlocal, hglobal, fun h => ⟨?_, ?_⟩⟩
  · exact hglobal _ (network_mem_range_piKronecker_siteMap tail head A _)
      _ (network_mem_range_piKronecker_siteMap tail head A _)
  · have hnet :
        (Matrix.piKronecker (regularMultigraphSupportMatrix tail head K A c)).mulVecLin
            (network tail head (fun e => G × (K e → G)) A
              (fun e => regularBundleMatrix (K e) (h e))) =
          (∏ v, (Real.sqrt (c v) : ℂ)) •
            network tail head (fun e => G × (K e → G))
              (DependentBondNetwork.averagingSite tail head (fun e => G × (K e → G))
                (fun e => regularBundleMatrix (K e)))
              (fun e => regularBundleMatrix (K e) (h e)) := by
      rw [physicalMap_network, hsite]
      funext σ
      simpa only [Pi.smul_apply, smul_eq_mul] using
        network_mul tail head (fun e => G × (K e → G)) (fun v => (Real.sqrt (c v) : ℂ))
          (DependentBondNetwork.averagingSite tail head (fun e => G × (K e → G))
            (fun e => regularBundleMatrix (K e)))
          (fun e => regularBundleMatrix (K e) (h e)) σ
    simp only [regularMultigraphPhysicalDisentangler, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, hnet, map_smul,
      regularMultigraphBlocking_averagingSite_normalized]
    ext σ
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- Capstone Hilbert-space isometry for Observations 6.4–6.5 on arbitrary finite
directed multigraphs with edge-dependent surplus sets `K e` and arbitrary edge
closures `h : Edge → G`. One Hilbert-space isometry `I` on `S = ran(⨂_v T_v)`
simultaneously disentangles every `Ψ_{A, h} ∈ S` into `Ψ_{0, h} ⊗ Ω_K` with all
positive local and Bell factors retained and no ambient surjectivity hypothesis.
Source: SCP10, Observations 6.4–6.5 and Definition 5.6, lines 1765–1880 and 1515–1525. -/
theorem exists_regularMultigraphPhysicalSupportIsometry
    (A : (v : Vertex) → LocalConfig tail head (fun e => G × (K e → G)) v → Phys v → ℂ)
    (hA : ∀ v, IsGIsometric
      (incidentRepresentation tail head
        (fun e => G × (K e → G)) (fun e => regularBundleMatrix (K e)) v)
      (localSiteMap tail head (fun e => G × (K e → G)) A v)) :
    ∃ c : Vertex → ℝ, (∀ v, 0 < c v) ∧
      ∃ I : (Matrix.toEuclideanLin
          (Matrix.piKronecker (fun v s η => A v η s))).range →ₗᵢ[ℂ]
        EuclideanSpace ℂ
          (((v : Vertex) → LocalConfig tail head (fun _ => G) v) ×
            ((v : Vertex) → LocalConfig tail head (fun e => K e → G) v)),
        (∀ x, (I x).ofLp =
          regularMultigraphPhysicalDisentangler tail head K A c x.val.ofLp) ∧
        ∀ h : Edge → G,
          I ⟨WithLp.toLp 2 (network tail head (fun e => G × (K e → G)) A
                (fun e => regularBundleMatrix (K e) (h e))),
              network_mem_euclideanRange_piKronecker_siteMap tail head A _⟩ =
            ((∏ v, (Real.sqrt (c v) : ℂ)) *
              (∏ e : Edge,
                (Real.sqrt ((Fintype.card G : ℝ) ^ Fintype.card (K e)) : ℂ))) •
              physicalStateProduct
                (WithLp.toLp 2 (network tail head (fun _ => G)
                  (DependentBondNetwork.averagingSite tail head (fun _ => G)
                    (fun _ => leftRegularMatrix G))
                  (fun e => leftRegularMatrix G (h e))))
                (WithLp.toLp 2 (regularMultigraphNormalizedBell tail head K)) := by
  classical
  obtain ⟨c, hc, _, hglobal, hfactor⟩ :=
    exists_regularMultigraphPhysicalDisentangler tail head K A hA
  let M : Matrix ((v : Vertex) → Phys v)
      ((v : Vertex) → LocalConfig tail head (fun e => G × (K e → G)) v) ℂ :=
    Matrix.piKronecker (fun v s η => A v η s)
  let I0 := coordinateSupportIsometry M.mulVecLin
    (regularMultigraphPhysicalDisentangler tail head K A c) hglobal
  have hM : LinearMap.toMatrix' M.mulVecLin = M := Matrix.toMatrix'_mulVecLin M
  have hEq : (Matrix.toEuclideanLin M).range =
      (Matrix.toEuclideanLin (LinearMap.toMatrix' M.mulVecLin)).range := by rw [hM]
  let I := I0.comp (LinearIsometryEquiv.ofEq _ _ hEq).toLinearIsometry
  refine ⟨c, hc, I, fun x => coordinateSupportIsometry_apply _ _ hglobal _, fun h => ?_⟩
  apply WithLp.ofLp_injective 2
  funext σ
  have hApply : (I ⟨WithLp.toLp 2 (network tail head (fun e => G × (K e → G)) A
      (fun e => regularBundleMatrix (K e) (h e))),
      network_mem_euclideanRange_piKronecker_siteMap tail head A _⟩).ofLp =
      regularMultigraphPhysicalDisentangler tail head K A c
        (network tail head (fun e => G × (K e → G)) A
          (fun e => regularBundleMatrix (K e) (h e))) :=
    coordinateSupportIsometry_apply _ _ hglobal _
  have hσ := congrFun ((hfactor h).2) σ
  simpa only [hApply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    physicalStateProduct, WithLp.ofLp_toLp, mul_assoc] using hσ

/-- Uniformity in edge closures `h` transports arbitrary coherent
superpositions of edge-closure contractions with one isometry `I`, positive
scalar, and fixed unit Bell state `Ω_K`, preserving nonvanishing and normalized
states. Source: SCP10, Observations 6.4–6.5 and Theorem 5.9, lines 1765–1880. -/
theorem exists_regularMultigraphPhysicalSupportIsometry_coherent {ι : Type*} [Fintype ι]
    (A : (v : Vertex) → LocalConfig tail head (fun e => G × (K e → G)) v → Phys v → ℂ)
    (hA : ∀ v, IsGIsometric
      (incidentRepresentation tail head
        (fun e => G × (K e → G)) (fun e => regularBundleMatrix (K e)) v)
      (localSiteMap tail head (fun e => G × (K e → G)) A v))
    (H : ι → Edge → G) :
    ∃ c : Vertex → ℝ, (∀ v, 0 < c v) ∧
      ∃ I : (Matrix.toEuclideanLin
          (Matrix.piKronecker (fun v s η => A v η s))).range →ₗᵢ[ℂ]
        EuclideanSpace ℂ
          (((v : Vertex) → LocalConfig tail head (fun _ => G) v) ×
            ((v : Vertex) → LocalConfig tail head (fun e => K e → G) v)),
        (∀ x, (I x).ofLp =
          regularMultigraphPhysicalDisentangler tail head K A c x.val.ofLp) ∧
        ∀ z : ι → ℂ,
          let r : ℝ := (∏ v, Real.sqrt (c v)) *
            ∏ e : Edge, Real.sqrt ((Fintype.card G : ℝ) ^ Fintype.card (K e))
          let x := ∑ i, z i •
            (⟨WithLp.toLp 2 (network tail head (fun e => G × (K e → G)) A
                (fun e => regularBundleMatrix (K e) (H i e))),
              network_mem_euclideanRange_piKronecker_siteMap tail head A _⟩ :
              (Matrix.toEuclideanLin (Matrix.piKronecker (fun v s η => A v η s))).range)
          let y := ∑ i, z i •
            WithLp.toLp 2 (network tail head (fun _ => G)
              (DependentBondNetwork.averagingSite tail head (fun _ => G)
                (fun _ => leftRegularMatrix G))
              (fun e => leftRegularMatrix G (H i e)))
          let ω := WithLp.toLp 2 (regularMultigraphNormalizedBell tail head K)
          I x = (r : ℂ) • physicalStateProduct y ω ∧ (x ≠ 0 ↔ y ≠ 0) ∧
            I ((‖x‖ : ℂ)⁻¹ • x) =
              physicalStateProduct ((‖y‖ : ℂ)⁻¹ • y) ω := by
  obtain ⟨c, hc, I, hI, hstate⟩ :=
    exists_regularMultigraphPhysicalSupportIsometry tail head K A hA
  refine ⟨c, hc, I, hI, fun z => ?_⟩
  let r : ℝ := (∏ v, Real.sqrt (c v)) *
    ∏ e : Edge, Real.sqrt ((Fintype.card G : ℝ) ^ Fintype.card (K e))
  have hr : 0 < r := mul_pos
    (Finset.prod_pos fun v _ => Real.sqrt_pos.mpr (hc v))
    (Finset.prod_pos fun e _ => Real.sqrt_pos.mpr (by positivity))
  have hrc : (r : ℂ) = (∏ v, (Real.sqrt (c v) : ℂ)) *
      ∏ e : Edge, (Real.sqrt ((Fintype.card G : ℝ) ^ Fintype.card (K e)) : ℂ) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_prod, r]
  refine LinearIsometry.coherent_physicalStateProduct I
    (fun i => ⟨WithLp.toLp 2 (network tail head (fun e => G × (K e → G)) A
        (fun e => regularBundleMatrix (K e) (H i e))),
      network_mem_euclideanRange_piKronecker_siteMap tail head A _⟩)
    (fun i => WithLp.toLp 2 (network tail head (fun _ => G)
      (DependentBondNetwork.averagingSite tail head (fun _ => G)
        (fun _ => leftRegularMatrix G))
      (fun e => leftRegularMatrix G (H i e))))
    (WithLp.toLp 2 (regularMultigraphNormalizedBell tail head K))
    hr (norm_regularMultigraphNormalizedBell tail head K)
    (fun i => by simpa only [hrc] using hstate (H i)) z

end Capstones

end SupportTransport

end TNLean.PEPS
