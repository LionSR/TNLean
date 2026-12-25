/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Sites.Product.ProductVector
public import TNLean.MPS.Symmetry.QuasiLocalFlow.SymmetricCircuit
public import QICLean.Circuit.Model.Unitary
import TNLean.MPS.Tensor.Words.CyclicTrace
import TNLean.MPS.Symmetry.QuasiLocalFlow.UnitaryCircuitGates
import TNLean.MPS.Symmetry.QuasiLocalFlow.ArcEdgeFamily

/-!
# States of nontrivial class cannot be prepared by symmetric circuits from product states

Let `B` be a normal tensor, symmetric under an on-site unitary representation, whose class in
`H²(G, ℂˣ)` is not zero. Then circuits of symmetric gates of fixed range do not carry any
translation-invariant product state close to the periodic state of `B` on long rings.

The product state is not assumed to be symmetric. If a circuit of symmetric gates carries it close
to a symmetric state, then the product state on the ring is itself almost symmetric; the
expectation of the symmetry in the product state is a power of its expectation on one site, so on
long rings the vector of one site is an eigenvector of the symmetry. The product state is then the
periodic state of a symmetric tensor of bond dimension one, of class zero.

## Main definitions

* `MPSTensor.productTensor`: the tensor of bond dimension one of a vector at one site.

## Main results

* `MPSTensor.toEuclideanCLM_eq_inner_smul_of_commute`: the vector at one site is an eigenvector of
  the symmetry.
* `MPSTensor.exists_lt_norm_sub_of_isSymmetricCircuit`: states of nontrivial class are not prepared
  from product states.
* `MPSTensor.exists_lt_norm_sub_of_unitaryCircuit`: the same for unitary circuits of bounded depth
  on a geometry of the ring.

## References

* Chen, Gu and Wen, arXiv:1008.3745.
* Schuch, Pérez-García and Cirac, arXiv:1010.3732, Section II.F.
-/

@[expose] public section

open scoped Matrix InnerProductSpace Topology Matrix.Norms.L2Operator
open MPTensor Matrix ManyBody QuantumCircuit Filter

namespace MPSTensor

variable {d D N : ℕ}

/-! ### Symmetric circuits are symmetric unitaries -/

section Circuit

variable {G : Type*} {u : G → Matrix (Fin d) (Fin d) ℂ} {s : ℕ}
  {M : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ}

theorem IsSymmetricCircuit.mem_unitaryGroup (h : IsSymmetricCircuit u s M) :
    M ∈ unitaryGroup (Fin N → Fin d) ℂ := by
  induction h with
  | one => exact one_mem _
  | layer hL _ ih => exact mul_mem hL.prod_mem_unitaryGroup ih

theorem IsSymmetricCircuit.commute (h : IsSymmetricCircuit u s M) (g : G) :
    Commute M (piKronecker fun _ : Fin N ↦ u g) := by
  induction h with
  | one => exact Commute.one_left _
  | layer hL _ ih => exact (hL.prod_commute g).mul_left ih

end Circuit

/-! ### Product states -/

/-- The tensor of bond dimension one whose periodic states are the powers of the vector `v`. -/
def productTensor (v : EuclideanSpace ℂ (Fin d)) : MPSTensor d 1 := fun i ↦ v i • 1

theorem mpv_productTensor (v : EuclideanSpace ℂ (Fin d)) :
    mpv (N := N) (productTensor v) = productVector fun _ : Fin N ↦ v.ofLp := by
  funext σ
  have h : ∀ (n : ℕ) (f : Fin n → ℂ),
      (List.ofFn fun x ↦ f x • (1 : Matrix (Fin 1) (Fin 1) ℂ)).prod = (∏ x, f x) • 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro f
      rw [List.ofFn_succ, List.prod_cons, ih fun x ↦ f x.succ, smul_mul_smul_comm, one_mul,
        Fin.prod_univ_succ]
  rw [mpv_eq, coeff_eq, evalWord_ofFn_eq_prod]
  simp only [productTensor]
  rw [h N fun x ↦ v (σ x), Matrix.trace_smul, Matrix.trace_one]
  simp [productVector]

theorem isInjective_productTensor {v : EuclideanSpace ℂ (Fin d)} (hv : v ≠ 0) :
    Kraus.IsInjective (productTensor v) := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (PiLp.ext h)
  refine Submodule.eq_top_iff'.mpr fun X ↦ ?_
  have hX : X = (X 0 0 * (v i)⁻¹) • productTensor v i := by
    ext a b
    fin_cases a
    fin_cases b
    simp [productTensor, hi]
  rw [hX]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The state `v ⊗ ⋯ ⊗ v` on the ring of `N` sites. -/
noncomputable def productState (v : EuclideanSpace ℂ (Fin d)) (N : ℕ) : MPVSpace (Fin d) N :=
  WithLp.toLp 2 (productVector fun _ : Fin N ↦ v.ofLp)

theorem inner_productState (v w : EuclideanSpace ℂ (Fin d)) :
    ⟪productState v N, productState w N⟫_ℂ = ⟪v, w⟫_ℂ ^ N := by
  rw [productState, productState, EuclideanSpace.inner_toLp_toLp, dotProduct_comm,
    star_productVector_dotProduct, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

theorem norm_productState {v : EuclideanSpace ℂ (Fin d)} (hv : ‖v‖ = 1) :
    ‖productState v N‖ = 1 := by
  have h := inner_productState (N := N) v v
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hv] at h
  have h' : ‖productState v N‖ ^ 2 = 1 := by
    have : ((‖productState v N‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
      push_cast
      simpa using h
    exact_mod_cast this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h'

theorem normalizedMPVState_productTensor {v : EuclideanSpace ℂ (Fin d)} (hv : ‖v‖ = 1) :
    normalizedMPVState (productTensor v) N = productState v N := by
  have h : mpvState (productTensor v) N = productState v N :=
    congrArg (WithLp.toLp 2) (mpv_productTensor v)
  rw [normalizedMPVState, h, norm_productState hv, Complex.ofReal_one, inv_one, one_smul]

/-- A product operator acts on a product state site by site. -/
theorem toEuclideanCLM_piKronecker_productState (w : Matrix (Fin d) (Fin d) ℂ)
    (v : EuclideanSpace ℂ (Fin d)) :
    toEuclideanCLM (n := Fin N → Fin d) (𝕜 := ℂ) (piKronecker fun _ : Fin N ↦ w)
      (productState v N) = productState (toEuclideanCLM (n := Fin d) (𝕜 := ℂ) w v) N :=
  congrArg (WithLp.toLp 2)
    (piKronecker_mulVec_productVector (fun _ : Fin N ↦ w) fun _ : Fin N ↦ v.ofLp)

/-! ### The symmetry of the periodic state -/

/-- A one-site operator that acts on a tensor as `χ V B V⁻¹` multiplies the normalized periodic
state by `χ ^ N`. -/
theorem toEuclideanCLM_piKronecker_normalizedMPVState {B : MPSTensor d D}
    {w : Matrix (Fin d) (Fin d) ℂ} {χ : ℂ} {V : GL (Fin D) ℂ}
    (hw : rotatePhysical w B = fun i ↦ χ • ((V : Matrix (Fin D) (Fin D) ℂ) * B i * invMat V)) :
    toEuclideanCLM (n := Fin N → Fin d) (𝕜 := ℂ) (piKronecker fun _ : Fin N ↦ w)
      (normalizedMPVState B N) = χ ^ N • normalizedMPVState B N := by
  have h : (piKronecker fun _ : Fin N ↦ w) *ᵥ mpv B =
      χ ^ N • ((1 : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ) *ᵥ mpv B) := by
    rw [Matrix.one_mulVec, ← siteMpv_const, piKronecker_mulVec_siteMpv]
    simp only [hw]
    rw [siteMpv_smul (fun _ ↦ χ) fun _ i ↦ (V : Matrix (Fin D) (Fin D) ℂ) * B i * invMat V,
      siteMpv_gauge (fun _ ↦ V) rfl (fun _ ↦ B), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  rw [toEuclideanCLM_normalizedMPVState_eq_smul h, map_one, one_apply_eq_self]

/-- **A product state close to a symmetric state is symmetric.** Let the one-site unitary `u g` act
on the normal tensor `B` as `χ V B V⁻¹`. If on arbitrarily long rings unitaries that commute with
the product of `u g` over the ring carry the product state of a unit vector `v` to within `1 / 8` of
the periodic state of `B`, up to a phase, then `v` is an eigenvector of `u g`. -/
theorem toEuclideanCLM_eq_inner_smul_of_commute [NeZero D] {B : MPSTensor d D}
    (hB : Kraus.IsNormal B) {w : Matrix (Fin d) (Fin d) ℂ} (hwu : w ∈ unitaryGroup (Fin d) ℂ)
    {χ : ℂ} {V : GL (Fin D) ℂ}
    (hw : rotatePhysical w B = fun i ↦ χ • ((V : Matrix (Fin D) (Fin D) ℂ) * B i * invMat V))
    {v : EuclideanSpace ℂ (Fin d)} (hv : ‖v‖ = 1)
    (h : ∀ N₀ : ℕ, ∃ N, N₀ ≤ N ∧ ∃ (M : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ) (θ : ℂ),
      M ∈ unitaryGroup (Fin N → Fin d) ℂ ∧ Commute M (piKronecker fun _ : Fin N ↦ w) ∧ ‖θ‖ = 1 ∧
        ‖toEuclideanLin M (productState v N) - θ • normalizedMPVState B N‖ ≤ 1 / 8) :
    toEuclideanCLM (n := Fin d) (𝕜 := ℂ) w v =
      ⟪v, toEuclideanCLM (n := Fin d) (𝕜 := ℂ) w v⟫_ℂ • v := by
  set c : ℂ := ⟪v, toEuclideanCLM (n := Fin d) (𝕜 := ℂ) w v⟫_ℂ with hc
  have hχ : ‖χ‖ = 1 := norm_eq_one_of_rotatePhysical_eq_smul hB hwu hw
  have hwv : ‖toEuclideanCLM (n := Fin d) (𝕜 := ℂ) w v‖ = 1 := by
    rw [ContinuousLinearMap.norm_map_of_mem_unitary
      (Unitary.map_mem (toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) hwu), hv]
  -- the expectation of the symmetry on one site has modulus one
  have hc1 : 1 ≤ ‖c‖ := by
    by_contra hlt
    push Not at hlt
    obtain ⟨N₀, hN₀⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg c) hlt).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists_forall_of_atTop
    obtain ⟨N, hN, M, θ, hM, hcomm, hθ, herr⟩ := h N₀
    set T := toEuclideanCLM (n := Fin N → Fin d) (𝕜 := ℂ) (piKronecker fun _ : Fin N ↦ w)
    set Y := toEuclideanCLM (n := Fin N → Fin d) (𝕜 := ℂ) M
    have hT : T ∈ unitary _ :=
      toEuclideanCLM_mem_unitary (piKronecker_mem_unitaryGroup fun _ : Fin N ↦ hwu)
    have hY : Y ∈ unitary _ := toEuclideanCLM_mem_unitary hM
    have hTY : ∀ x, Y (T x) = T (Y x) := fun x ↦ by
      have h1 : Y * T = T * Y := by rw [← map_mul, ← map_mul, hcomm.eq]
      exact congrArg (fun S : MPVSpace (Fin d) N →L[ℂ] MPVSpace (Fin d) N ↦ S x) h1
    set ψ := productState v N
    set φ := normalizedMPVState B N
    have hTφ : T φ = χ ^ N • φ := toEuclideanCLM_piKronecker_normalizedMPVState hw
    have herr' : ‖Y ψ - θ • φ‖ ≤ 1 / 8 := herr
    have h2 : ‖T ψ - χ ^ N • ψ‖ ≤ 1 / 4 := by
      rw [← ContinuousLinearMap.norm_map_of_mem_unitary hY, map_sub, map_smul, hTY]
      have e : T (Y ψ) - χ ^ N • Y ψ = T (Y ψ - θ • φ) - χ ^ N • (Y ψ - θ • φ) := by
        rw [map_sub, map_smul, hTφ, smul_sub, smul_comm θ]
        abel
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      rw [ContinuousLinearMap.norm_map_of_mem_unitary hT, norm_smul, norm_pow, hχ, one_pow,
        one_mul]
      linarith
    have h3 : ⟪ψ, T ψ⟫_ℂ = c ^ N := by
      rw [toEuclideanCLM_piKronecker_productState, inner_productState]
    have h4 : ‖c ^ N - χ ^ N‖ ≤ 1 / 4 := by
      have e : c ^ N - χ ^ N = ⟪ψ, T ψ - χ ^ N • ψ⟫_ℂ := by
        rw [inner_sub_right, h3, inner_smul_right, inner_self_eq_norm_sq_to_K, norm_productState hv]
        simp
      rw [e]
      refine (norm_inner_le_norm _ _).trans ?_
      rwa [norm_productState hv, one_mul]
    have h5 : 1 ≤ ‖c‖ ^ N + 1 / 4 := by
      have := norm_sub_norm_le (χ ^ N) (c ^ N)
      rw [norm_sub_rev, norm_pow, norm_pow, hχ, one_pow] at this
      linarith
    linarith [hN₀ N hN]
  -- equality in the Cauchy–Schwarz inequality
  have h6 : ‖toEuclideanCLM (n := Fin d) (𝕜 := ℂ) w v - c • v‖ ^ 2 = 1 - ‖c‖ ^ 2 := by
    have h7 : ⟪toEuclideanCLM (n := Fin d) (𝕜 := ℂ) w v, c • v⟫_ℂ = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_smul_right, ← inner_conj_symm, ← hc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [@norm_sub_sq ℂ, h7, hwv, norm_smul, hv]
    simp only [RCLike.re_to_complex, Complex.ofReal_re]
    ring
  have h8 : ‖toEuclideanCLM (n := Fin d) (𝕜 := ℂ) w v - c • v‖ = 0 := by
    have : 1 ≤ ‖c‖ ^ 2 := one_le_pow₀ hc1
    nlinarith [norm_nonneg (toEuclideanCLM (n := Fin d) (𝕜 := ℂ) w v - c • v)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h8)

/-! ### No preparation from product states -/

/-- The trivial representation on a bond space of dimension one. -/
def trivialProjectiveRepresentation (G : Type) [Group G] :
    ProjectiveRepresentation (D := 1) (1 : ScalarCocycle G) where
  X _ := 1
  map_mul' g k := by simp

/-- A representation multiplies a common eigenvector by a character. -/
theorem exists_character_of_forall_exists_mulVec_eq_smul {G : Type*} [Monoid G]
    {u : G →* Matrix (Fin d) (Fin d) ℂ} {v : Fin d → ℂ} (hv : v ≠ 0)
    (h : ∀ g, ∃ c : ℂ, u g *ᵥ v = c • v) : ∃ χ : G →* ℂ, ∀ g, u g *ᵥ v = χ g • v := by
  choose c hc using h
  refine ⟨{ toFun := c, map_one' := ?_, map_mul' := fun g k ↦ ?_ }, hc⟩
  · exact smul_left_injective ℂ hv (by simp [← hc])
  · refine smul_left_injective ℂ hv ?_
    change c (g * k) • v = (c g * c k) • v
    rw [← hc, map_mul, ← mulVec_mulVec, hc k, mulVec_smul, hc g, smul_smul, mul_comm]

/-- If the vector `v` is multiplied by the character `χ` under the on-site symmetry, then so is the
tensor of the product state of `v`, with the trivial action on the bonds. -/
theorem twistedTensor_productTensor {G : Type} [Group G] {u : G →* Matrix (Fin d) (Fin d) ℂ}
    {χ : G →* ℂ} {v : EuclideanSpace ℂ (Fin d)} (hv : ∀ g, u g *ᵥ v.ofLp = χ g • v.ofLp) (g : G)
    (i : Fin d) :
    twistedTensor (productTensor v) u g i =
      χ g • (((trivialProjectiveRepresentation G).X g⁻¹ : Matrix (Fin 1) (Fin 1) ℂ) *
        productTensor v i *
        ((((trivialProjectiveRepresentation G).X g⁻¹)⁻¹ : GL (Fin 1) ℂ) :
          Matrix (Fin 1) (Fin 1) ℂ)) := by
  have h1 : ∑ j, u g i j * v j = χ g * v i := congrFun (hv g) i
  simp only [trivialProjectiveRepresentation, inv_one, Units.val_one, Matrix.one_mul,
    Matrix.mul_one, twistedTensor, productTensor, smul_smul, ← Finset.sum_smul, h1]

open groupCohomology ScalarCohomology in
/-- **States of nontrivial class cannot be prepared by symmetric circuits.** Let `B` be a normal
tensor, symmetric under the on-site unitary representation `u` up to a character, with virtual
projective representation `ρ` whose factor system has nonzero class in `H²(G, ℂˣ)`. For every unit
vector `v` at one site and every range `s` there are `ε > 0` and `N₀` such that on every ring of
`N ≥ N₀` sites every circuit of symmetric gates of range `s` leaves the product state `v ⊗ ⋯ ⊗ v` at
distance more than `ε` from the periodic state of `B`, for every choice of the phase. A circuit of
depth `T` with gates of diameter at most `r` has range `T r`. Compare Chen, Gu and Wen,
arXiv:1008.3745. -/
theorem exists_lt_norm_sub_of_isSymmetricCircuit {G : Type} [Group G] {B : MPSTensor d D}
    (hB : Kraus.IsNormal B) (hD : 0 < D) {u : G →* Matrix (Fin d) (Fin d) ℂ}
    (huu : ∀ g, u g ∈ unitaryGroup (Fin d) ℂ) {χ : G →* ℂ} {ω : ScalarCocycle G}
    {ρ : ProjectiveRepresentation (D := D) ω}
    (hρ : ∀ g i, twistedTensor B u g i =
      χ g • ((ρ.X g⁻¹ : Matrix (Fin D) (Fin D) ℂ) * B i *
        (((ρ.X g⁻¹)⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)))
    (hω : H2π _ (cocyclesOfIsMulCocycle₂ (ScalarCocycle.isMulCocycle₂_of_projRep ρ hD)) ≠ 0)
    {v : EuclideanSpace ℂ (Fin d)} (hv : ‖v‖ = 1) (s : ℕ) :
    ∃ ε > 0, ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∀ (M : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ) (θ : ℂ),
      IsSymmetricCircuit u s M → ‖θ‖ = 1 →
        ε < ‖toEuclideanLin M (productState v N) - θ • normalizedMPVState B N‖ := by
  by_contra hcon
  push Not at hcon
  have : NeZero D := ⟨hD.ne'⟩
  have heig : ∀ g, toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (u g) v =
      ⟪v, toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (u g) v⟫_ℂ • v := fun g ↦ by
    refine toEuclideanCLM_eq_inner_smul_of_commute hB (huu g) (funext (hρ g)) hv fun N₀ ↦ ?_
    obtain ⟨N, hN, M, θ, hM, hθ, h⟩ := hcon (1 / 8) (by norm_num) N₀
    exact ⟨N, hN, M, θ, hM.mem_unitaryGroup, hM.commute g, hθ, h⟩
  have hv0 : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; exact one_ne_zero)
  obtain ⟨κ, hκ⟩ := exists_character_of_forall_exists_mulVec_eq_smul (u := u)
    ((WithLp.ofLp_eq_zero 2).not.mpr hv0) fun g ↦ ⟨_, congrArg WithLp.ofLp (heig g)⟩
  have hρ₁ := twistedTensor_productTensor hκ
  have h := cohomologousTo_of_isSymmetricCircuit (isInjective_productTensor hv0).isNormal hB
    one_pos hD huu hρ₁ hρ s fun ε hε N₀ ↦ by
      obtain ⟨N, hN, M, θ, hM, hθ, h⟩ := hcon ε hε N₀
      exact ⟨N, hN, M, θ, hM, hθ, by rwa [normalizedMPVState_productTensor hv]⟩
  rw [← h] at hω
  exact hω ((H2π_eq_zero_iff_isMulCoboundary₂ _).mpr ⟨1, by simp⟩)

open groupCohomology ScalarCohomology in
/-- **States of nontrivial class cannot be prepared by symmetric circuits of bounded depth.** The
statement of `MPSTensor.exists_lt_norm_sub_of_isSymmetricCircuit` for unitary circuits of depth at
most `T` on geometries of the ring whose cells have positive cost and diameter at most `r`, all of
whose gates and one-site unitaries commute with the symmetry. The bounds `ε` and `N₀` do not depend
on the circuit or on the geometry. -/
theorem exists_lt_norm_sub_of_unitaryCircuit {G : Type} [Group G] {B : MPSTensor d D}
    (hB : Kraus.IsNormal B) (hD : 0 < D) {u : G →* Matrix (Fin d) (Fin d) ℂ}
    (huu : ∀ g, u g ∈ unitaryGroup (Fin d) ℂ) {χ : G →* ℂ} {ω : ScalarCocycle G}
    {ρ : ProjectiveRepresentation (D := D) ω}
    (hρ : ∀ g i, twistedTensor B u g i =
      χ g • ((ρ.X g⁻¹ : Matrix (Fin D) (Fin D) ℂ) * B i *
        (((ρ.X g⁻¹)⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)))
    (hω : H2π _ (cocyclesOfIsMulCocycle₂ (ScalarCocycle.isMulCocycle₂_of_projRep ρ hD)) ≠ 0)
    {v : EuclideanSpace ℂ (Fin d)} (hv : ‖v‖ = 1) (T r : ℕ) :
    ∃ ε > 0, ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∀ (Γ : Geometry (Fin N))
      (c : UnitaryCircuit Γ fun _ : Fin N ↦ Fin d) (θ : ℂ), (∀ b, 0 < Γ.cost b) →
        (∀ b, ∀ x ∈ Γ.cell b, ∀ y ∈ Γ.cell b, (SimpleGraph.cycleGraph N).edist x y ≤ r) →
        (∀ L ∈ c.layers, ∀ (β : L.Block) (j : L.BlockIndex β) (g : G),
          Commute (place (L.region β) (L.blockKraus KrausGate.ev β j))
            (piKronecker fun _ : Fin N ↦ u g)) →
        c.depth ≤ T → ‖θ‖ = 1 →
          ε < ‖toEuclideanLin c.op (productState v N) - θ • normalizedMPVState B N‖ := by
  obtain ⟨ε, hε, N₀, h⟩ :=
    exists_lt_norm_sub_of_isSymmetricCircuit hB hD huu hρ hω hv (T * r)
  exact ⟨ε, hε, N₀, fun N hN Γ c θ hcost hdiam hsym hT hθ ↦ h N hN c.op θ
    ((isSymmetricCircuit_op c hcost hdiam hsym).mono (Nat.mul_le_mul_right r hT)) hθ⟩

end MPSTensor
