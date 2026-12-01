/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.CanonicalForm.Correlation.ZeroCorrelationLength
import TNLean.MPS.MPDO.GaugeInvariantSubspace

/-!
# Concrete FBC25 defect covariance and state-level gauging from locally orthogonal blocks

This module supplies the source-to-abstraction bridge for state-level gauging in FBC25
(arXiv:2502.20257, Section `sec:state_level`, `Papers/2502.20257/main.tex` lines 4215--4335),
resolving the scope restriction recorded in
`docs/paper-gaps/fbc25_state_level_gauging_covariance.tex`.

Starting from concrete finite-group gauging data:

* a finite family of MPS blocks `A_x` (`x : X`, bond dimension `dim x`) with a left `G`-action on
  `X`, satisfying exact local orthogonality `Kraus.mixedMapLM (A x) (A y) = 0` for `x ≠ y`
  (arXiv:2502.20257, lines 4216--4231);
* sector-shifting single-site defect matrices `M(g, i)` on `⨁_{x : X} ℂ^{dim x}` whose identity
  defect `M(1, i)` is the block-diagonal direct sum of `A_x^i` (arXiv:2502.20257,
  `eq:gauged_tensor_dw`, lines 3503--3530);
* unmodified unitary right-fusion operators `λ^R_{g,h} ∈ U(ℂ^d ⊗ ℂ^d)` and unit-modulus
  `L`-symbols `L^x_{g,h} ∈ U(1)` satisfying `eq:fusop2`,
  `λ^R_{g,h} v(g, h, x) = L^x_{g,h} v(e, gh, x)` (arXiv:2502.20257,
  Proposition `prop:unitarity_and_gauges`, lines 3268--3346);

we derive all hypotheses of `TNLean/MPS/MPDO/GaugeInvariantSubspace.lean` rather than assuming them:

1. **Sector orthogonality and modified fusion (`lemma:modif`, lines 4215--4326):** local
   orthogonality and unitarity of `λ^R_{a,b}` make the two-site defect sectors `K_{a,b,x}`
   pairwise orthogonal across distinct `x : X`. Combining the orthogonal sector projections
   `P_{a,b,x}` with `star (L^x_{a,b}) • λ^R_{a,b}` constructs canonical partial-isometry
   prescribed defect maps `D_{a,b}` satisfying `D_{a,b} v(a, b, x) = v(e, ab, x)` without any
   `L`-symbol factor, hence a `GaussLaw.DefectMaps` family whose unitary completions `R ∈ ℭ(D)`
   exist and are characterized exactly by `eq:withoutL`.
2. **Concrete gauged MPS, local defect support, and exact defect covariance (lines 3503--3530 and
   4327--4335):** the periodic vector of the gauged tensor `eq:gauged_tensor_dw` equals
   `gaugedVector d G Ψ` for the concrete matter defect states `Ψ_α(m) = tr(∏_k M(α_k, m_k))`.
   Cyclic trace rotation splits any two-site window `(j, j + 1)` from its complementary
   environment matrix, proving both `HasDefectSupport` and `HasPrescribedDefectCovariance` without
   any extra assumptions.
3. **Invariance under modified Gauss laws (lines 4327--4335):** specializing the universal-vector
   theorems of `TNLean/MPS/MPDO/GaugeInvariantSubspace.lean`, every unitary completion `R ∈ ℭ(D)`
   fixes the gauged MPS under every placed modified Gauss operator and projector, placing the
   gauged MPS in `gaugeInvariantSubspace`. Projecting all gauge legs onto `|1⟩` recovers the
   original block-sum MPS `∑_x mpv (A x)`, so nonvanishing of the original MPS at length `N`
   forces `1 ≤ finrank (gaugeInvariantSubspace d G N hN R)`.
-/

noncomputable section

open scoped BigOperators Matrix InnerProductSpace

namespace MPOTensor

/-! ### Orthogonal projection matrices of coordinate submodules -/

section SubmoduleProjection

private def coordToEuclidean {n : Type*} (K : Submodule ℂ (n → ℂ)) :
    Submodule ℂ (EuclideanSpace ℂ n) :=
  K.map (WithLp.linearEquiv 2 ℂ (n → ℂ)).symm.toLinearMap

private lemma mem_coordToEuclidean_iff {n : Type*} (K : Submodule ℂ (n → ℂ))
    (v : EuclideanSpace ℂ n) : v ∈ coordToEuclidean K ↔ v.ofLp ∈ K :=
  ⟨fun ⟨_, hξ, h⟩ ↦ h ▸ hξ, fun hv ↦ ⟨v.ofLp, hv, rfl⟩⟩

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The matrix representing the orthogonal projection onto a coordinate submodule `K` of `n → ℂ`,
equipped with the standard inner product `⟨ξ, η⟩ = star ξ ⬝ᵥ η`. -/
def submoduleStarProjectionMatrix (K : Submodule ℂ (n → ℂ)) : Matrix n n ℂ :=
  Matrix.toEuclideanLin.symm (coordToEuclidean K).starProjection.toLinearMap

private lemma toEuclideanLin_submoduleStarProjectionMatrix (K : Submodule ℂ (n → ℂ)) :
    Matrix.toEuclideanLin (submoduleStarProjectionMatrix K) =
      (coordToEuclidean K).starProjection.toLinearMap :=
  LinearEquiv.apply_symm_apply Matrix.toEuclideanLin _

/-- The orthogonal projection matrix of a submodule is Hermitian. -/
theorem submoduleStarProjectionMatrix_conjTranspose (K : Submodule ℂ (n → ℂ)) :
    (submoduleStarProjectionMatrix K)ᴴ = submoduleStarProjectionMatrix K := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    toEuclideanLin_submoduleStarProjectionMatrix]
  ext1 v
  refine ext_inner_left ℂ fun u ↦ ?_
  rw [LinearMap.adjoint_inner_right]
  exact (coordToEuclidean K).starProjection_isSymmetric u v

/-- The orthogonal projection matrix of a submodule is idempotent. -/
theorem submoduleStarProjectionMatrix_mul_self (K : Submodule ℂ (n → ℂ)) :
    submoduleStarProjectionMatrix K * submoduleStarProjectionMatrix K =
      submoduleStarProjectionMatrix K := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul_same, toEuclideanLin_submoduleStarProjectionMatrix]
  ext1 v
  exact Submodule.starProjection_eq_self_iff.mpr
    (Submodule.starProjection_apply_mem (coordToEuclidean K) v)

/-- The orthogonal projection matrix fixes every vector in the submodule. -/
theorem submoduleStarProjectionMatrix_mulVec_of_mem {K : Submodule ℂ (n → ℂ)} {ξ : n → ℂ}
    (hξ : ξ ∈ K) : submoduleStarProjectionMatrix K *ᵥ ξ = ξ := by
  have hmem : WithLp.toLp 2 ξ ∈ coordToEuclidean K :=
    (mem_coordToEuclidean_iff K (WithLp.toLp 2 ξ)).2 hξ
  have happly : Matrix.toEuclideanLin (submoduleStarProjectionMatrix K) (WithLp.toLp 2 ξ) =
      WithLp.toLp 2 ξ := by
    rw [toEuclideanLin_submoduleStarProjectionMatrix]
    exact Submodule.starProjection_eq_self_iff.mpr hmem
  exact congrArg WithLp.ofLp happly

/-- The orthogonal projection matrix annihilates every vector orthogonal to the submodule. -/
theorem submoduleStarProjectionMatrix_mulVec_of_orthog {K : Submodule ℂ (n → ℂ)} {ξ : n → ℂ}
    (horth : ∀ η ∈ K, star η ⬝ᵥ ξ = 0) : submoduleStarProjectionMatrix K *ᵥ ξ = 0 := by
  have hmem : WithLp.toLp 2 ξ ∈ (coordToEuclidean K)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    exact horth u.ofLp ((mem_coordToEuclidean_iff K u).1 hu)
  rw [← Submodule.ker_starProjection (coordToEuclidean K)] at hmem
  have happly : Matrix.toEuclideanLin (submoduleStarProjectionMatrix K) (WithLp.toLp 2 ξ) = 0 := by
    rw [toEuclideanLin_submoduleStarProjectionMatrix]
    exact hmem
  exact congrArg WithLp.ofLp happly

/-- Orthogonal projection matrices onto mutually orthogonal submodules have zero product. -/
theorem submoduleStarProjectionMatrix_mul_eq_zero {K₁ K₂ : Submodule ℂ (n → ℂ)}
    (horth : ∀ η₁ ∈ K₁, ∀ η₂ ∈ K₂, star η₁ ⬝ᵥ η₂ = 0) :
    submoduleStarProjectionMatrix K₁ * submoduleStarProjectionMatrix K₂ = 0 := by
  apply Matrix.ext_iff_mulVec.2
  intro ξ
  rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
  have hmem₂ : submoduleStarProjectionMatrix K₂ *ᵥ ξ ∈ K₂ := by
    have hv := Submodule.starProjection_apply_mem (coordToEuclidean K₂) (WithLp.toLp 2 ξ)
    have hfun : (coordToEuclidean K₂).starProjection (WithLp.toLp 2 ξ) =
        Matrix.toEuclideanLin (submoduleStarProjectionMatrix K₂) (WithLp.toLp 2 ξ) :=
      (congrArg (fun f : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n ↦ f (WithLp.toLp 2 ξ))
        (toEuclideanLin_submoduleStarProjectionMatrix K₂)).symm
    rw [hfun, mem_coordToEuclidean_iff] at hv
    exact hv
  exact submoduleStarProjectionMatrix_mulVec_of_orthog fun η₁ hη₁ ↦ horth η₁ hη₁ _ hmem₂

end SubmoduleProjection

/-! ### Entrywise local orthogonality and direct-sum defect matrices -/

section LocalOrthogonalityHelpers

/-- Exact local orthogonality `Kraus.mixedMapLM A B = 0` implies entrywise vanishing
`∑ i, star (B i α' β') * A i α β = 0` for all open virtual legs, the single-site contraction drawn
in FBC25 (arXiv:2502.20257, lines 4216--4231). -/
theorem sum_star_mul_eq_zero_of_mixedMapLM_eq_zero {d D₁ D₂ : ℕ}
    {A : MPSTensor d D₁} {B : MPSTensor d D₂}
    (h : Kraus.mixedMapLM A B = 0) (α β : Fin D₁) (α' β' : Fin D₂) :
    ∑ i : Fin d, star (B i α' β') * A i α β = 0 := by
  have happ := congrFun₂ (congrArg (fun f ↦ f (Matrix.single β β' (1 : ℂ))) h) α α'
  simp only [Kraus.mixedMapLM_apply, LinearMap.zero_apply, Matrix.zero_apply,
    Matrix.sum_apply] at happ
  rw [← happ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_apply]
  have hsingle : ∀ k : Fin D₂,
      (A i * Matrix.single β β' (1 : ℂ)) α k * (B i)ᴴ k α' =
        if k = β' then A i α β * star (B i α' β') else 0 := by
    intro k
    rw [Matrix.mul_apply]
    simp only [Matrix.single_apply, Matrix.conjTranspose_apply, mul_ite, mul_one, mul_zero]
    by_cases hk : k = β'
    · subst hk; simp
    · simp [hk, Ne.symm hk]
  simp only [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_comm]

variable {d : ℕ} {G X : Type*} [Group G] [DecidableEq X] [MulAction G X] {dim : X → ℕ}

/-- Assemble a direct-sum single-site defect matrix on `Σ x : X, Fin (dim x)` from a family of
rectangular defect tensors `T g x i : Matrix (Fin (dim (g • x))) (Fin (dim x)) ℂ`.

This is the block-monomial tensor `eq:gauged_tensor_dw` of FBC25
(arXiv:2502.20257, lines 3503--3530). -/
def defectBlockMatrix
    (T : (g : G) → (x : X) → Fin d → Matrix (Fin (dim (g • x))) (Fin (dim x)) ℂ)
    (g : G) (i : Fin d) :
    Matrix (Σ x : X, Fin (dim x)) (Σ x : X, Fin (dim x)) ℂ :=
  fun u v ↦ if h : u.1 = g • v.1 then T g v.1 i (h ▸ u.2) v.2 else 0

/-- A direct-sum defect matrix assembled from rectangular defect tensors maps right sector `x`
strictly to left sector `g • x`. -/
theorem defectBlockMatrix_sector
    (T : (g : G) → (x : X) → Fin d → Matrix (Fin (dim (g • x))) (Fin (dim x)) ℂ)
    (g : G) (i : Fin d) (u v : Σ x : X, Fin (dim x)) (huv : u.1 ≠ g • v.1) :
    defectBlockMatrix T g i u v = 0 := by
  simp [defectBlockMatrix, huv]

/-- When the identity-label rectangular defect agrees with the block tensor `A_x` (transported along
`1 • x = x`), the direct-sum defect matrix at `g = 1` is `Matrix.blockDiagonal' (fun x ↦ A x i)`. -/
theorem defectBlockMatrix_one
    (blocks : (x : X) → MPSTensor d (dim x))
    (T : (g : G) → (x : X) → Fin d → Matrix (Fin (dim (g • x))) (Fin (dim x)) ℂ)
    (hone : ∀ (x : X) (i : Fin d) (α β : Fin (dim x)),
      T 1 x i ((one_smul G x).symm ▸ α) β = blocks x i α β)
    (i : Fin d) :
    defectBlockMatrix T 1 i = Matrix.blockDiagonal' (fun x ↦ blocks x i) := by
  ext ⟨y, α⟩ ⟨x, β⟩
  by_cases h : y = x
  · subst h
    have h1 : y = (1 : G) • y := (one_smul G y).symm
    rw [defectBlockMatrix, dite_eq_left h1, Matrix.blockDiagonal'_apply_eq]
    exact hone y i α β
  · have h1 : y ≠ (1 : G) • x := by simpa only [one_smul] using h
    rw [defectBlockMatrix_sector T 1 i _ _ h1, Matrix.blockDiagonal'_apply_ne _ _ _ h]

/-- The two-site defect vector `v(a, b, x)_{u, v}` extracted from a pair of direct-sum single-site
defect matrices on two consecutive sites, evaluated at open virtual legs `u` (left) and `v`
(right). This is the vector `v(g, h, x)` of FBC25, Lemma `lemma:modif`
(arXiv:2502.20257, lines 4233--4247). -/
def twoSiteDefectVector [Fintype X]
    (M : G → Fin d → Matrix (Σ x : X, Fin (dim x)) (Σ x : X, Fin (dim x)) ℂ)
    (a b : G) (u v : Σ x : X, Fin (dim x)) : (Fin 2 → Fin d) → ℂ :=
  fun m ↦ (M a (m 0) * M b (m 1)) u v

end LocalOrthogonalityHelpers

/-! ### Concrete locally orthogonal FBC25 defect systems -/

/-- Concrete state-level gauging data from FBC25 (arXiv:2502.20257, Proposition
`prop:unitarity_and_gauges`, lines 3268--3346; `eq:gauged_tensor_dw`, lines 3503--3530; and
Lemma `lemma:modif`, lines 4215--4335): a locally orthogonal family of MPS block tensors on a
finite block set `X` with a left `G`-action, sector-shifting single-site defect matrices whose
identity defect is the direct sum of the blocks, and unitary right-fusion operators satisfying
`eq:fusop2` with unit-modulus `L`-symbols. -/
structure LocallyOrthogonalDefectSystem (d : ℕ) (G X : Type*)
    [Group G] [Fintype X] [DecidableEq X] [MulAction G X]
    (dim : X → ℕ) where
  /-- The MPS block tensors `A_x` for each block `x ∈ X`. -/
  blocks : (x : X) → MPSTensor d (dim x)
  /-- Exact local orthogonality of distinct blocks: `∑_i A_x^i ⊗ conj(A_y^i) = 0` for `x ≠ y`
  (arXiv:2502.20257, lines 4216--4231). -/
  locallyOrthogonal : ∀ x y : X, x ≠ y → Kraus.mixedMapLM (blocks x) (blocks y) = 0
  /-- Direct-sum single-site defect matrices on `⨁_{x ∈ X} ℂ^{dim x}`
  (arXiv:2502.20257, `eq:gauged_tensor_dw`, lines 3503--3530). -/
  defectMat : G → Fin d → Matrix (Σ x : X, Fin (dim x)) (Σ x : X, Fin (dim x)) ℂ
  /-- The defect tensor `g[x]` maps right virtual sector `x` to left virtual sector `g • x`. -/
  defectMat_sector : ∀ g i u v, u.1 ≠ g • v.1 → defectMat g i u v = 0
  /-- The identity defect `e[x]` is the block tensor `A_x` itself. -/
  defectMat_one : ∀ i, defectMat 1 i = Matrix.blockDiagonal' (fun x ↦ blocks x i)
  /-- The unmodified unitary right-fusion operators `λ^R_{g,h} ∈ U(ℂ^d ⊗ ℂ^d)` of
  Proposition `prop:unitarity_and_gauges`(ii) (arXiv:2502.20257, lines 3303--3346). -/
  fusionOp : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ
  /-- The `L`-symbols `L^x_{g,h}` of `eq:fusop2` (arXiv:2502.20257, lines 3318--3345). -/
  lSymbol : X → G → G → ℂ
  /-- Each `L`-symbol has unit modulus (`L^x_{g,h} ∈ U(1)`, Proposition
  `prop:unitarity_and_gauges`(i), arXiv:2502.20257, line 3341). -/
  lSymbol_unit : ∀ x g h, star (lSymbol x g h) * lSymbol x g h = 1
  /-- The right-fusion identity `eq:fusop2`: `λ^R_{g,h} v(g, h, x) = L^x_{g,h} v(e, gh, x)` for
  all open virtual legs (arXiv:2502.20257, lines 3303--3332). -/
  fusion_eq : ∀ (g h : G) (u v : Σ x : X, Fin (dim x)),
    (fusionOp g h : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ) *ᵥ
        twoSiteDefectVector defectMat g h u v =
      lSymbol v.1 g h • twoSiteDefectVector defectMat 1 (g * h) u v

namespace LocallyOrthogonalDefectSystem

variable {d : ℕ} {G X : Type*} [Group G] [Fintype X] [DecidableEq X] [MulAction G X]
  {dim : X → ℕ}

/-- When the block index set is `Fin g`, the local-orthogonality field is precisely
`MPSTensor.IsBNTLocallyOrthogonal`. -/
theorem isBNTLocallyOrthogonal_blocks {g : ℕ} [MulAction G (Fin g)] {dim' : Fin g → ℕ}
    (S : LocallyOrthogonalDefectSystem d G (Fin g) dim') :
    MPSTensor.IsBNTLocallyOrthogonal S.blocks :=
  S.locallyOrthogonal

variable (S : LocallyOrthogonalDefectSystem d G X dim)

/-- The two-site defect vector `v(a, b, x)_{u, v}` of the system `S`
(arXiv:2502.20257, Lemma `lemma:modif`, lines 4233--4247). -/
abbrev defectVec (a b : G) (u v : Σ x : X, Fin (dim x)) : (Fin 2 → Fin d) → ℂ :=
  twoSiteDefectVector S.defectMat a b u v

/-- A two-site defect vector vanishes unless the left virtual sector equals `(a * b) • v.1`. -/
theorem defectVec_eq_zero_of_ne (a b : G) (u v : Σ x : X, Fin (dim x))
    (huv : u.1 ≠ (a * b) • v.1) : S.defectVec a b u v = 0 := by
  funext m
  simp only [defectVec, twoSiteDefectVector, Matrix.mul_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  by_cases hw : w.1 = b • v.1
  · rw [S.defectMat_sector a (m 0) u w (by rw [hw, ← mul_smul]; exact huv), zero_mul]
  · rw [S.defectMat_sector b (m 1) w v hw, mul_zero]

private lemma defectMat_one_mul_apply (k : G) (w z : Σ x : X, Fin (dim x)) (i₀ i₁ : Fin d) :
    (S.defectMat 1 i₀ * S.defectMat k i₁) w z =
      ∑ γ : Fin (dim w.1), S.blocks w.1 i₀ w.2 γ * S.defectMat k i₁ ⟨w.1, γ⟩ z := by
  rw [Matrix.mul_apply, S.defectMat_one, Fintype.sum_sigma, Finset.sum_eq_single w.1]
  · exact Finset.sum_congr rfl fun γ _ ↦ by rw [Matrix.blockDiagonal'_apply_eq]
  · intro s _ hsw
    exact Finset.sum_eq_zero fun γ _ ↦ by
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hsw), zero_mul]
  · intro hw
    exact (hw (Finset.mem_univ w.1)).elim

/-- Two fused defect vectors `v(e, k, x)` and `v(e, k, y)` from distinct blocks `x ≠ y` are
orthogonal in the two-site physical Hilbert space, directly from local orthogonality of the MPS
blocks on the first physical site. -/
theorem star_defectVec_one_dotProduct_eq_zero (k : G) {u v u' v' : Σ x : X, Fin (dim x)}
    (hvv' : v.1 ≠ v'.1) :
    star (S.defectVec 1 k u' v') ⬝ᵥ S.defectVec 1 k u v = 0 := by
  by_cases hu : u.1 = k • v.1
  · by_cases hu' : u'.1 = k • v'.1
    · have huu' : u.1 ≠ u'.1 := by
        rw [hu, hu']
        exact fun h ↦ hvv' (MulAction.injective k h)
      calc
        star (S.defectVec 1 k u' v') ⬝ᵥ S.defectVec 1 k u v
            = ∑ p : Fin d × Fin d,
                star ((S.defectMat 1 p.1 * S.defectMat k p.2) u' v') *
                  (S.defectMat 1 p.1 * S.defectMat k p.2) u v := by
              change ∑ m : Fin 2 → Fin d,
                star ((S.defectMat 1 (m 0) * S.defectMat k (m 1)) u' v') *
                  (S.defectMat 1 (m 0) * S.defectMat k (m 1)) u v = _
              rw [← Equiv.sum_comp (finTwoArrowEquiv (Fin d)).symm]; rfl
        _ = ∑ i₀ : Fin d, ∑ i₁ : Fin d,
              (∑ γ' : Fin (dim u'.1),
                star (S.blocks u'.1 i₀ u'.2 γ') * star (S.defectMat k i₁ ⟨u'.1, γ'⟩ v')) *
              (∑ γ : Fin (dim u.1),
                S.blocks u.1 i₀ u.2 γ * S.defectMat k i₁ ⟨u.1, γ⟩ v) := by
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun i₀ _ ↦ Finset.sum_congr rfl fun i₁ _ ↦ ?_
              rw [S.defectMat_one_mul_apply k u' v', S.defectMat_one_mul_apply k u v, star_sum]
              simp only [star_mul']
        _ = ∑ γ' : Fin (dim u'.1), ∑ γ : Fin (dim u.1),
              (∑ i₀ : Fin d, star (S.blocks u'.1 i₀ u'.2 γ') * S.blocks u.1 i₀ u.2 γ) *
              (∑ i₁ : Fin d,
                star (S.defectMat k i₁ ⟨u'.1, γ'⟩ v') * S.defectMat k i₁ ⟨u.1, γ⟩ v) := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              conv_lhs => arg 2; ext i₁; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun γ' _ ↦ ?_
              rw [Finset.sum_comm]
              conv_lhs => arg 2; ext i₀; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun γ _ ↦
                Finset.sum_congr rfl fun i₀ _ ↦ Finset.sum_congr rfl fun i₁ _ ↦ by ring
        _ = 0 := by
              refine Finset.sum_eq_zero fun γ' _ ↦ Finset.sum_eq_zero fun γ _ ↦ ?_
              rw [sum_star_mul_eq_zero_of_mixedMapLM_eq_zero
                (S.locallyOrthogonal u.1 u'.1 huu') u.2 γ u'.2 γ', zero_mul]
    · simp [S.defectVec_eq_zero_of_ne 1 k u' v' (by simpa only [one_mul] using hu')]
  · simp [S.defectVec_eq_zero_of_ne 1 k u v (by simpa only [one_mul] using hu)]

/-- **Sector orthogonality of two-site defect vectors** (arXiv:2502.20257, proof of
Lemma `lemma:modif`, lines 4257--4325): for any label pair `(a, b)` and any two open virtual pairs
coming from distinct right sectors `v.1 ≠ v'.1`, the vectors `v(a, b, v.1)` and `v(a, b, v'.1)` are
orthogonal. -/
theorem star_defectVec_dotProduct_eq_zero (a b : G) {u v u' v' : Σ x : X, Fin (dim x)}
    (hvv' : v.1 ≠ v'.1) :
    star (S.defectVec a b u' v') ⬝ᵥ S.defectVec a b u v = 0 := by
  set U : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ := (S.fusionOp a b).1
  have hUstar : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.1 (S.fusionOp a b).2
  calc
    star (S.defectVec a b u' v') ⬝ᵥ S.defectVec a b u v
        = star (S.defectVec a b u' v') ⬝ᵥ ((Uᴴ * U) *ᵥ S.defectVec a b u v) := by
          rw [hUstar, Matrix.one_mulVec]
    _ = star (U *ᵥ S.defectVec a b u' v') ⬝ᵥ (U *ᵥ S.defectVec a b u v) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
            star_star]
    _ = star (S.lSymbol v'.1 a b • S.defectVec 1 (a * b) u' v') ⬝ᵥ
          (S.lSymbol v.1 a b • S.defectVec 1 (a * b) u v) := by
          rw [S.fusion_eq a b u' v', S.fusion_eq a b u v]
    _ = star (S.lSymbol v'.1 a b) * S.lSymbol v.1 a b *
          (star (S.defectVec 1 (a * b) u' v') ⬝ᵥ S.defectVec 1 (a * b) u v) := by
          rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
    _ = 0 := by
          rw [S.star_defectVec_one_dotProduct_eq_zero (a * b) hvv', mul_zero]

/-! ### Defect subspaces, canonical prescribed maps, and the modified fusion lemma -/

/-- The sector defect subspace `K_{a,b,x}` spanned by the two-site defect vectors `v(a, b, x)` over
all open virtual legs attached to the right block `x`. -/
def sectorDefectSubspace (a b : G) (x : X) : Submodule ℂ ((Fin 2 → Fin d) → ℂ) :=
  Submodule.span ℂ
    {ξ | ∃ (u : Σ z : X, Fin (dim z)) (β : Fin (dim x)), ξ = S.defectVec a b u ⟨x, β⟩}

/-- The total defect subspace `K_{a,b} = span {v(a, b, x) : x ∈ X}` on which the modified fusion
operator `R_{a,b}` is prescribed by FBC25, Lemma `lemma:modif`
(arXiv:2502.20257, lines 4215--4326). -/
def defectSubspace (a b : G) : Submodule ℂ ((Fin 2 → Fin d) → ℂ) :=
  Submodule.span ℂ {ξ | ∃ u v : Σ z : X, Fin (dim z), ξ = S.defectVec a b u v}

theorem defectVec_mem_sectorDefectSubspace (a b : G) (u v : Σ z : X, Fin (dim z)) :
    S.defectVec a b u v ∈ S.sectorDefectSubspace a b v.1 := by
  refine Submodule.subset_span ⟨u, v.2, ?_⟩
  cases v; rfl

theorem defectVec_mem_defectSubspace (a b : G) (u v : Σ z : X, Fin (dim z)) :
    S.defectVec a b u v ∈ S.defectSubspace a b :=
  Submodule.subset_span ⟨u, v, rfl⟩

/-- Distinct sector defect subspaces `K_{a,b,x}` and `K_{a,b,y}` (`x ≠ y`) are mutually orthogonal
in the two-site physical space. -/
theorem sectorDefectSubspace_orthogonal (a b : G) {x y : X} (hxy : x ≠ y)
    {ξ η : (Fin 2 → Fin d) → ℂ} (hξ : ξ ∈ S.sectorDefectSubspace a b x)
    (hη : η ∈ S.sectorDefectSubspace a b y) :
    star ξ ⬝ᵥ η = 0 := by
  refine Submodule.span_induction
    (p := fun ξ _ ↦ ∀ η ∈ S.sectorDefectSubspace a b y, star ξ ⬝ᵥ η = 0)
    ?_ (fun _ _ ↦ by simp) (fun _ _ _ _ h₁ h₂ η hη ↦ by
      rw [star_add, add_dotProduct, h₁ η hη, h₂ η hη, add_zero])
    (fun _ _ _ h η hη ↦ by rw [star_smul, smul_dotProduct, h η hη, smul_zero]) hξ η hη
  rintro _ ⟨u', β', rfl⟩ η hη
  refine Submodule.span_induction
    (p := fun η _ ↦ star (S.defectVec a b u' ⟨x, β'⟩) ⬝ᵥ η = 0)
    ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [dotProduct_add, h₁, h₂, add_zero])
    (fun _ _ _ h ↦ by rw [dotProduct_smul, h, smul_zero]) hη
  rintro _ ⟨u, β, rfl⟩
  exact S.star_defectVec_dotProduct_eq_zero a b (Ne.symm hxy)

/-- The canonical prescribed defect map
`D_{a,b} = ∑_{x ∈ X} star (L^x_{a,b}) • λ^R_{a,b} P_{a,b,x}` removing the block-dependent
`L`-symbol on each orthogonal defect sector `K_{a,b,x}`.

This is the partial-isometry prescription of FBC25, Lemma `lemma:modif`
(arXiv:2502.20257, lines 4215--4326). -/
def prescribedDefectMap (a b : G) : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ :=
  ∑ x : X, star (S.lSymbol x a b) •
    ((S.fusionOp a b : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ) *
      submoduleStarProjectionMatrix (S.sectorDefectSubspace a b x))

/-- **Modified fusion identity on the prescribed defect map** (arXiv:2502.20257, `eq:withoutL`,
lines 4249--4253): `D_{a,b} v(a, b, x) = v(e, ab, x)` without any `L`-symbol factor. -/
theorem prescribedDefectMap_mulVec_defectVec (a b : G) (u v : Σ z : X, Fin (dim z)) :
    S.prescribedDefectMap a b *ᵥ S.defectVec a b u v = S.defectVec 1 (a * b) u v := by
  rw [prescribedDefectMap, Matrix.sum_mulVec, Finset.sum_eq_single v.1]
  · rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
      submoduleStarProjectionMatrix_mulVec_of_mem (S.defectVec_mem_sectorDefectSubspace a b u v),
      S.fusion_eq a b u v, smul_smul, S.lSymbol_unit v.1 a b, one_smul]
  · intro y _ hyv
    rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
      submoduleStarProjectionMatrix_mulVec_of_orthog
        (fun η hη ↦ S.sectorDefectSubspace_orthogonal a b hyv hη
          (S.defectVec_mem_sectorDefectSubspace a b u v)),
      Matrix.mulVec_zero, smul_zero]
  · intro hv
    exact (hv (Finset.mem_univ v.1)).elim

/-- `D_{a,b}† D_{a,b}` is the sum of the orthogonal sector projections `∑_x P_{a,b,x}`. -/
theorem star_prescribedDefectMap_mul_self (a b : G) :
    star (S.prescribedDefectMap a b) * S.prescribedDefectMap a b =
      ∑ x : X, submoduleStarProjectionMatrix (S.sectorDefectSubspace a b x) := by
  set U : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ := (S.fusionOp a b).1
  have hUstar : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.1 (S.fusionOp a b).2
  rw [prescribedDefectMap, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_eq_single y]
  · rw [Matrix.conjTranspose_smul, star_star, Matrix.conjTranspose_mul,
      submoduleStarProjectionMatrix_conjTranspose, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      show S.lSymbol y a b * star (S.lSymbol y a b) = 1 by
        rw [mul_comm]; exact S.lSymbol_unit y a b,
      one_smul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hUstar, Matrix.one_mul,
      submoduleStarProjectionMatrix_mul_self]
  · intro x _ hxy
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      submoduleStarProjectionMatrix_conjTranspose, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hUstar, Matrix.one_mul,
      submoduleStarProjectionMatrix_mul_eq_zero
        (fun η₁ hη₁ η₂ hη₂ ↦ S.sectorDefectSubspace_orthogonal a b (Ne.symm hxy) hη₁ hη₂),
      smul_zero, smul_zero]
  · intro hy
    exact (hy (Finset.mem_univ y)).elim

/-- Each prescribed defect map `D_{a,b}` is an isometry on its defect subspace `K_{a,b}`. -/
theorem prescribedDefectMap_isometry_on_defectSubspace (a b : G) :
    ∀ ξ ∈ S.defectSubspace a b,
      (star (S.prescribedDefectMap a b) * S.prescribedDefectMap a b) *ᵥ ξ = ξ := by
  intro ξ hξ
  rw [S.star_prescribedDefectMap_mul_self]
  refine Submodule.span_induction
    (p := fun ξ _ ↦
      (∑ x : X, submoduleStarProjectionMatrix (S.sectorDefectSubspace a b x)) *ᵥ ξ = ξ)
    ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [Matrix.mulVec_add, h₁, h₂])
    (fun _ _ _ h ↦ by rw [Matrix.mulVec_smul, h]) hξ
  rintro _ ⟨u, v, rfl⟩
  rw [Matrix.sum_mulVec, Finset.sum_eq_single v.1]
  · exact submoduleStarProjectionMatrix_mulVec_of_mem (S.defectVec_mem_sectorDefectSubspace a b u v)
  · intro y _ hyv
    exact submoduleStarProjectionMatrix_mulVec_of_orthog
      (fun η hη ↦ S.sectorDefectSubspace_orthogonal a b hyv hη
        (S.defectVec_mem_sectorDefectSubspace a b u v))
  · intro hv
    exact (hv (Finset.mem_univ v.1)).elim

/-- The concrete `GaussLaw.DefectMaps` family induced by a locally orthogonal FBC25 defect system
(arXiv:2502.20257, Lemma `lemma:modif`, lines 4215--4326). -/
def defectMaps : GaussLaw.DefectMaps G (Fin 2 → Fin d) where
  domain := S.defectSubspace
  prescribed := S.prescribedDefectMap
  isometry_on_domain := S.prescribedDefectMap_isometry_on_defectSubspace

/-- A unitary family `R` belongs to the completion class of `S.defectMaps` if and only if it
satisfies the modified fusion equation `eq:withoutL`, `R_{a,b} v(a, b, x) = v(e, ab, x)`, on every
two-site defect vector (arXiv:2502.20257, lines 4249--4254). -/
theorem isCompletion_iff (R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ) :
    S.defectMaps.IsCompletion R ↔
      ∀ (a b : G) (u v : Σ z : X, Fin (dim z)),
        (R a b : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ) *ᵥ S.defectVec a b u v =
          S.defectVec 1 (a * b) u v := by
  constructor
  · intro hR a b u v
    rw [hR a b (S.defectVec a b u v) (S.defectVec_mem_defectSubspace a b u v)]
    exact S.prescribedDefectMap_mulVec_defectVec a b u v
  · intro hR a b ξ hξ
    refine Submodule.span_induction
      (p := fun ξ _ ↦
        (R a b : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ) *ᵥ ξ =
          S.prescribedDefectMap a b *ᵥ ξ)
      ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [Matrix.mulVec_add, Matrix.mulVec_add, h₁, h₂])
      (fun _ _ _ h ↦ by rw [Matrix.mulVec_smul, Matrix.mulVec_smul, h]) hξ
    rintro _ ⟨u, v, rfl⟩
    rw [hR a b u v, S.prescribedDefectMap_mulVec_defectVec a b u v]

/-- **Modified-fusion lemma** (arXiv:2502.20257, Lemma `lemma:modif`, lines 4215--4326): for every
locally orthogonal defect system, there exists a family of unitary operators
`R_{a,b} ∈ U(ℂ^d ⊗ ℂ^d)` satisfying `R_{a,b} v(a, b, x) = v(e, ab, x)` without `L`-symbols. -/
theorem exists_modifiedFusionOperators :
    ∃ R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ,
      ∀ (a b : G) (u v : Σ z : X, Fin (dim z)),
        (R a b : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ) *ᵥ S.defectVec a b u v =
          S.defectVec 1 (a * b) u v := by
  obtain ⟨R, hR⟩ := S.defectMaps.exists_completion
  exact ⟨R, (S.isCompletion_iff R).1 hR⟩

/-! ### Concrete matter defect states and cyclic window factorization -/

private theorem evalWord_ofFn_eq_prod_general {α V : Type*} [Fintype V] [DecidableEq V]
    (A : MPTensor α V) {N : ℕ} (σ : Fin N → α) :
    Kraus.evalWord A (List.ofFn σ) = (List.ofFn fun n ↦ A (σ n)).prod := by
  induction N with
  | zero => simp only [List.ofFn_zero, Kraus.evalWord_nil, List.prod_nil]
  | succ n ih =>
    simp only [List.ofFn_succ, Kraus.evalWord_cons, List.prod_cons]
    exact congrArg (A (σ 0) * ·) (ih (σ ∘ Fin.succ))

/-- The concrete matter defect state `|Ψ_α⟩` indexed by a gauge-label configuration `α : Fin N → G`,
given by the periodic trace `Ψ_α(m) = tr(∏_k M(α_k, m_k))` (arXiv:2502.20257, `eq:gauged_tensor_dw`,
lines 3503--3530 and 4325--4335). -/
def matterDefectState (N : ℕ) (α : Fin N → G) (m : Fin N → Fin d) : ℂ :=
  Matrix.trace (List.ofFn fun k : Fin N ↦ S.defectMat (α k) (m k)).prod

/-- Projecting all gauge degrees of freedom onto the identity label `1 : G` recovers the original
block-sum MPS `∑_{x ∈ X} mpv (A_x)` (arXiv:2502.20257, lines 3494 and 4335). -/
theorem matterDefectState_const_one (N : ℕ) (m : Fin N → Fin d) :
    S.matterDefectState N (fun _ ↦ 1) m = ∑ x : X, MPTensor.mpv (S.blocks x) m := by
  have hprod : ∀ (M : ℕ) (f : Fin M → (x : X) → Matrix (Fin (dim x)) (Fin (dim x)) ℂ),
      (List.ofFn fun k : Fin M ↦ Matrix.blockDiagonal' (f k)).prod =
        Matrix.blockDiagonal' (fun x ↦ (List.ofFn fun k : Fin M ↦ f k x).prod) := by
    intro M
    induction M with
    | zero =>
      intro f
      rw [List.ofFn_zero, List.prod_nil]
      have h1 : (fun x ↦ (List.ofFn fun k : Fin 0 ↦ f k x).prod) =
          (1 : (x : X) → Matrix (Fin (dim x)) (Fin (dim x)) ℂ) :=
        funext fun _ ↦ by rw [List.ofFn_zero, List.prod_nil]; rfl
      rw [h1, Matrix.blockDiagonal'_one]
    | succ M ih =>
      intro f
      rw [List.ofFn_succ, List.prod_cons, ih (fun k ↦ f k.succ), ← Matrix.blockDiagonal'_mul]
      exact congrArg Matrix.blockDiagonal' (funext fun x ↦ by rw [List.ofFn_succ, List.prod_cons])
  rw [matterDefectState]
  simp only [S.defectMat_one]
  rw [hprod N (fun k x ↦ S.blocks x (m k)), Matrix.trace_blockDiagonal']
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [MPTensor.mpv_eq, MPTensor.coeff_eq, evalWord_ofFn_eq_prod_general]

private theorem trace_list_ofFn_rotate_split_two {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ}
    (hN : 2 ≤ N) (f : Fin N → Matrix V V ℂ) (j : Fin N) :
    Matrix.trace (List.ofFn f).prod =
      Matrix.trace (f ⟨(j.val + 0) % N, Nat.mod_lt _ (by omega)⟩ *
        f ⟨(j.val + 1) % N, Nat.mod_lt _ (by omega)⟩ *
        (List.ofFn fun r : Fin (N - 2) ↦
          f ⟨(j.val + (r.val + 2)) % N, Nat.mod_lt _ (by omega)⟩).prod) := by
  have hrot : (List.ofFn f).drop j.val ++ (List.ofFn f).take j.val =
      f ⟨(j.val + 0) % N, Nat.mod_lt _ (by omega)⟩ ::
        f ⟨(j.val + 1) % N, Nat.mod_lt _ (by omega)⟩ ::
        List.ofFn fun r : Fin (N - 2) ↦
          f ⟨(j.val + (r.val + 2)) % N, Nat.mod_lt _ (by omega)⟩ := by
    refine List.ext_getElem ?_ fun k hk₁ hk₂ ↦ ?_
    · simp only [List.length_append, List.length_drop, List.length_take, List.length_ofFn,
        List.length_cons]
      omega
    · have hkN : k < N := by
        simp only [List.length_append, List.length_drop, List.length_take, List.length_ofFn] at hk₁
        omega
      have hlhs : ((List.ofFn f).drop j.val ++ (List.ofFn f).take j.val)[k]'hk₁ =
          f ⟨(j.val + k) % N, Nat.mod_lt _ (by omega)⟩ := by
        by_cases hlt : k < N - j.val
        · have hlen : k < ((List.ofFn f).drop j.val).length := by
            simpa only [List.length_drop, List.length_ofFn] using hlt
          rw [List.getElem_append_left hlen, List.getElem_drop, List.getElem_ofFn]
          exact congrArg f (Fin.ext (Nat.mod_eq_of_lt (by omega)).symm)
        · have hlen : ((List.ofFn f).drop j.val).length ≤ k := by
            simpa only [List.length_drop, List.length_ofFn] using Nat.le_of_not_lt hlt
          rw [List.getElem_append_right hlen, List.getElem_take, List.getElem_ofFn]
          have hdrop : ((List.ofFn f).drop j.val).length = N - j.val := by
            simp only [List.length_drop, List.length_ofFn]
          apply congrArg f (Fin.ext ?_)
          dsimp only
          rw [hdrop, Nat.mod_eq_sub_mod (by omega : N ≤ j.val + k),
            Nat.mod_eq_of_lt (by omega : j.val + k - N < N)]
          omega
      rw [hlhs]
      rcases k with _ | _ | r
      · rfl
      · rfl
      · simp only [List.getElem_cons_succ, List.getElem_ofFn]
  calc
    Matrix.trace (List.ofFn f).prod
        = Matrix.trace ((List.ofFn f).take j.val ++ (List.ofFn f).drop j.val).prod := by
          rw [List.take_append_drop]
    _ = Matrix.trace (((List.ofFn f).drop j.val).prod * ((List.ofFn f).take j.val).prod) := by
          rw [List.prod_append, Matrix.trace_mul_comm]
    _ = Matrix.trace ((List.ofFn f).drop j.val ++ (List.ofFn f).take j.val).prod := by
          rw [List.prod_append]
    _ = _ := by rw [hrot, List.prod_cons, List.prod_cons, Matrix.mul_assoc]

private lemma replaceWindow_two_outside {α : Type*} {N : ℕ} (hN : 2 ≤ N) (j : Fin N)
    (σ : Fin N → α) (τ : Fin 2 → α) (r : Fin (N - 2)) :
    MPSTensor.replaceWindow 2 hN j σ τ ⟨(j.val + (r.val + 2)) % N, Nat.mod_lt _ (by omega)⟩ =
      σ ⟨(j.val + (r.val + 2)) % N, Nat.mod_lt _ (by omega)⟩ := by
  have hoff : (((j.val + (r.val + 2)) % N) + N - j.val) % N = r.val + 2 :=
    MPSTensor.offset_mod_eq j.isLt (by omega : r.val + 2 < N)
  have hnotlt : ¬ (((j.val + (r.val + 2)) % N) + N - j.val) % N < 2 := by rw [hoff]; omega
  simp only [MPSTensor.replaceWindow, hnotlt, ↓reduceDIte]

/-- The virtual environment matrix of the sites complementary to the periodic two-site window
`(j, j + 1)` for gauge labels `α` and matter configuration `x`. -/
def windowEnvironment {N : ℕ} (hN : 2 ≤ N) (j : Fin N) (α : Fin N → G) (x : Fin N → Fin d) :
    Matrix (Σ z : X, Fin (dim z)) (Σ z : X, Fin (dim z)) ℂ :=
  (List.ofFn fun r : Fin (N - 2) ↦
    S.defectMat
      (α ⟨(j.val + (r.val + 2)) % N, Nat.mod_lt _ (by omega)⟩)
      (x ⟨(j.val + (r.val + 2)) % N, Nat.mod_lt _ (by omega)⟩)).prod

/-- Moving the two gauge labels on the window `(j, j + 1)` leaves the complementary environment
matrix unchanged. -/
theorem windowEnvironment_chainLabelAction {N : ℕ} (hN : 2 ≤ N) (j : Fin N) (g : G)
    (α : Fin N → G) (x : Fin N → Fin d) :
    S.windowEnvironment hN j (chainLabelAction hN j g α) x = S.windowEnvironment hN j α x := by
  unfold windowEnvironment
  exact congrArg List.prod (List.ofFn_inj.mpr (funext fun r ↦ by
    rw [chainLabelAction, replaceWindow_two_outside hN j α _ r]))

/-- Every two-site matter slice of `S.matterDefectState N α` over the window `(j, j + 1)` expands
as an explicit linear combination of the two-site defect vectors `v(a_j, a_{j+1}, x)` weighted by
the complementary environment matrix. -/
theorem matterDefectState_replaceWindow_eq_sum {N : ℕ} (hN : 2 ≤ N) (j : Fin N)
    (α : Fin N → G) (x : Fin N → Fin d) :
    (fun m : Fin 2 → Fin d ↦ S.matterDefectState N α (MPSTensor.replaceWindow 2 hN j x m)) =
      ∑ u : Σ z : X, Fin (dim z), ∑ v : Σ z : X, Fin (dim z),
        S.windowEnvironment hN j α x v u •
          S.defectVec (MPSTensor.extractWindow 2 j α 0) (MPSTensor.extractWindow 2 j α 1) u v := by
  funext m
  set x' : Fin N → Fin d := MPSTensor.replaceWindow 2 hN j x m
  rw [matterDefectState, trace_list_ofFn_rotate_split_two hN
    (fun k : Fin N ↦ S.defectMat (α k) (x' k)) j]
  have h0 : x' ⟨(j.val + 0) % N, Nat.mod_lt _ (by omega)⟩ = m 0 := by
    simpa only [x', MPSTensor.extractWindow, Fin.val_zero] using
      congrFun (MPSTensor.extractWindow_replaceWindow 2 hN j x m) 0
  have h1 : x' ⟨(j.val + 1) % N, Nat.mod_lt _ (by omega)⟩ = m 1 := by
    simpa only [x', MPSTensor.extractWindow, Fin.val_one] using
      congrFun (MPSTensor.extractWindow_replaceWindow 2 hN j x m) 1
  have htail :
      (List.ofFn fun r : Fin (N - 2) ↦
          S.defectMat (α ⟨(j.val + (r.val + 2)) % N, Nat.mod_lt _ (by omega)⟩)
            (x' ⟨(j.val + (r.val + 2)) % N, Nat.mod_lt _ (by omega)⟩)).prod =
        S.windowEnvironment hN j α x := by
    unfold windowEnvironment
    exact congrArg List.prod (List.ofFn_inj.mpr (funext fun r ↦ by
      rw [show x' _ = _ from replaceWindow_two_outside hN j x m r]))
  rw [h0, h1, htail]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, defectVec, twoSiteDefectVector, MPSTensor.extractWindow, Fin.val_zero,
    Fin.val_one]
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ mul_comm _ _

/-! ### Local defect support and exact defect covariance -/

/-- **Derivation of local defect support** (arXiv:2502.20257, lines 4215--4335): for every gauge
configuration `α`, every window `(j, j + 1)`, and every exterior matter configuration `x`, the
two-site matter slice of `|Ψ_α⟩` lies in the concrete defect subspace `K_{a_j, a_{j+1}}`. -/
theorem hasDefectSupport {N : ℕ} (hN : 2 ≤ N) :
    HasDefectSupport d G hN S.defectMaps (S.matterDefectState N) := by
  intro α j x
  rw [S.matterDefectState_replaceWindow_eq_sum hN j α x]
  exact Submodule.sum_mem _ fun u _ ↦ Submodule.sum_mem _ fun v _ ↦
    Submodule.smul_mem _ _ (S.defectVec_mem_defectSubspace _ _ u v)

/-- **Derivation of exact defect covariance** (arXiv:2502.20257, lines 4215--4335): for every
gauge configuration `α`, every window `(j, j + 1)`, and every `g ∈ G`,
`(D_{a,b} ⊗ I)|Ψ_α⟩ = (D_{a g⁻¹, g b} ⊗ I)|Ψ_{T_{j,g} α}⟩`. -/
theorem hasPrescribedDefectCovariance {N : ℕ} (hN : 2 ≤ N) :
    HasPrescribedDefectCovariance d G hN S.defectMaps (S.matterDefectState N) := by
  intro α j g
  funext x
  have hrep : x = MPSTensor.replaceWindow 2 hN j x (MPSTensor.extractWindow 2 j x) :=
    (MPSTensor.replaceWindow_extractWindow 2 hN j x).symm
  conv_lhs => rw [hrep]
  conv_rhs => rw [hrep]
  rw [placeAlong_ringWindow_mulVec_replaceWindow, placeAlong_ringWindow_mulVec_replaceWindow]
  have hslice :
      S.defectMaps.prescribed (MPSTensor.extractWindow 2 j α 0)
          (MPSTensor.extractWindow 2 j α 1) *ᵥ
          (fun m ↦ S.matterDefectState N α (MPSTensor.replaceWindow 2 hN j x m)) =
        S.defectMaps.prescribed (MPSTensor.extractWindow 2 j α 0 * g⁻¹)
          (g * MPSTensor.extractWindow 2 j α 1) *ᵥ
          (fun m ↦ S.matterDefectState N (chainLabelAction hN j g α)
            (MPSTensor.replaceWindow 2 hN j x m)) := by
    rw [S.matterDefectState_replaceWindow_eq_sum hN j α x,
      S.matterDefectState_replaceWindow_eq_sum hN j (chainLabelAction hN j g α) x,
      S.windowEnvironment_chainLabelAction hN j g α x,
      extractWindow_chainLabelAction_zero, extractWindow_chainLabelAction_one]
    set a : G := MPSTensor.extractWindow 2 j α 0
    set b : G := MPSTensor.extractWindow 2 j α 1
    have hab : a * g⁻¹ * (g * b) = a * b := by group
    simp only [defectMaps, Matrix.mulVec_sum, Matrix.mulVec_smul,
      S.prescribedDefectMap_mulVec_defectVec, hab]
  exact congrFun hslice (MPSTensor.extractWindow 2 j x)

/-! ### Concrete gauged MPS tensor and specialization of universal-vector invariance -/

section Gauging

variable [Fintype G]

/-- The gauged MPS tensor `eq:gauged_tensor_dw` of FBC25 (arXiv:2502.20257, lines 3503--3530):
at a site carrying matter index `i` and gauge label `a`, its virtual matrix on
`⨁_{x ∈ X} ℂ^{dim x}` is `S.defectMat a i`. -/
def gaugedTensor :
    MPTensor (Fin (Fintype.card (Fin d × G))) (Σ x : X, Fin (dim x)) :=
  fun s ↦
    let p := (Fintype.equivFin (Fin d × G)).symm s
    S.defectMat p.2 p.1

/-- The periodic vector of the concrete gauged MPS tensor `eq:gauged_tensor_dw` equals
`gaugedVector d G (S.matterDefectState N) = ∑_α |Ψ_α⟩ ⊗ |α⟩`. -/
theorem mpv_gaugedTensor_eq_gaugedVector (N : ℕ) :
    (fun σ : Fin N → Fin (Fintype.card (Fin d × G)) ↦ MPTensor.mpv S.gaugedTensor σ) =
      gaugedVector d G (S.matterDefectState N) := by
  funext σ
  rw [MPTensor.mpv_eq, MPTensor.coeff_eq, evalWord_ofFn_eq_prod_general, gaugedVector_apply,
    matterDefectState]
  rfl

variable [DecidableEq G]

/-- **Modified Gauss-law invariance of the concrete gauged MPS** (arXiv:2502.20257,
lines 4327--4335): for every unitary completion `R` of `S.defectMaps` (equivalently, every unitary
family satisfying `eq:withoutL`), every placed modified Gauss operator fixes the periodic vector
of the concrete gauged tensor `eq:gauged_tensor_dw`. -/
theorem placedGaussOperator_mulVec_gaugedMPS {N : ℕ} (hN : 2 ≤ N)
    {R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ} (hR : S.defectMaps.IsCompletion R)
    (j : Fin N) (g : G) :
    placedGaussOperator d G N hN j R g *ᵥ
        (fun σ ↦ MPTensor.mpv S.gaugedTensor σ) =
      fun σ ↦ MPTensor.mpv S.gaugedTensor σ := by
  rw [S.mpv_gaugedTensor_eq_gaugedVector N]
  exact placedGaussOperator_mulVec_gaugedVector hN hR (S.hasDefectSupport hN)
    (S.hasPrescribedDefectCovariance hN) j g

/-- Every placed modified Gauss projector of every unitary completion `R` fixes the periodic vector
of the concrete gauged MPS tensor `eq:gauged_tensor_dw`. -/
theorem placedGaussProjector_mulVec_gaugedMPS {N : ℕ} (hN : 2 ≤ N)
    {R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ} (hR : S.defectMaps.IsCompletion R)
    (j : Fin N) :
    placedGaussProjector d G N hN j R *ᵥ
        (fun σ ↦ MPTensor.mpv S.gaugedTensor σ) =
      fun σ ↦ MPTensor.mpv S.gaugedTensor σ := by
  rw [S.mpv_gaugedTensor_eq_gaugedVector N]
  exact placedGaussProjector_mulVec_gaugedVector hN hR (S.hasDefectSupport hN)
    (S.hasPrescribedDefectCovariance hN) j

/-- The periodic vector of the concrete gauged MPS tensor `eq:gauged_tensor_dw` lies in the
gauge-invariant subspace of every unitary completion `R`. -/
theorem gaugedMPS_mem_gaugeInvariantSubspace {N : ℕ} (hN : 2 ≤ N)
    {R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ} (hR : S.defectMaps.IsCompletion R) :
    (fun σ ↦ MPTensor.mpv S.gaugedTensor σ) ∈ gaugeInvariantSubspace d G N hN R := by
  rw [S.mpv_gaugedTensor_eq_gaugedVector N]
  exact gaugedVector_mem_gaugeInvariantSubspace hN hR (S.hasDefectSupport hN)
    (S.hasPrescribedDefectCovariance hN)

/-- If the original block-sum MPS `∑_x mpv (A_x)` does not vanish at chain length `N ≥ 2`, then
the gauged MPS does not vanish either and the gauge-invariant subspace of every unitary completion
`R` has dimension at least one (arXiv:2502.20257, lines 4327--4335). -/
theorem one_le_finrank_gaugeInvariantSubspace_of_originalMPS_ne_zero {N : ℕ} (hN : 2 ≤ N)
    {R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ} (hR : S.defectMaps.IsCompletion R)
    (hne : ∃ m : Fin N → Fin d, ∑ x : X, MPTensor.mpv (S.blocks x) m ≠ 0) :
    1 ≤ Module.finrank ℂ (gaugeInvariantSubspace d G N hN R) := by
  obtain ⟨m, hm⟩ := hne
  refine one_le_finrank_gaugeInvariantSubspace hN hR (S.hasDefectSupport hN)
    (S.hasPrescribedDefectCovariance hN) ?_
  intro hzero
  let σ : Fin N → Fin (Fintype.card (Fin d × G)) :=
    fun k ↦ Fintype.equivFin (Fin d × G) (m k, 1)
  have hval := congrFun hzero σ
  have hlab : gaugedLabel d G σ = fun _ ↦ (1 : G) := funext fun k ↦ by simp [gaugedLabel, σ]
  have hmat : gaugedMatter d G σ = m := funext fun k ↦ by simp [gaugedMatter, σ]
  rw [gaugedVector_apply, hlab, hmat, S.matterDefectState_const_one N m] at hval
  exact hm hval

/-- **End-to-end state-level gauging theorem** (arXiv:2502.20257, Lemma `lemma:modif` and
lines 4327--4335): every locally orthogonal FBC25 defect system admits a family of unitary
modified fusion operators `R` satisfying `eq:withoutL`, and for every such family the modified
Gauss operators and projectors at every window `(j, j + 1)` fix the periodic vector of the gauged
MPS tensor `eq:gauged_tensor_dw`. -/
theorem exists_modifiedGaussLaw_fixing_gaugedMPS {N : ℕ} (hN : 2 ≤ N) :
    ∃ R : G → G → Matrix.unitaryGroup (Fin 2 → Fin d) ℂ,
      (∀ (a b : G) (u v : Σ z : X, Fin (dim z)),
        (R a b : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ) *ᵥ S.defectVec a b u v =
          S.defectVec 1 (a * b) u v) ∧
      (∀ (j : Fin N) (g : G),
        placedGaussOperator d G N hN j R g *ᵥ (fun σ ↦ MPTensor.mpv S.gaugedTensor σ) =
          fun σ ↦ MPTensor.mpv S.gaugedTensor σ) ∧
      (fun σ ↦ MPTensor.mpv S.gaugedTensor σ) ∈ gaugeInvariantSubspace d G N hN R := by
  obtain ⟨R, hR⟩ := S.defectMaps.exists_completion
  exact ⟨R, (S.isCompletion_iff R).1 hR,
    fun j g ↦ S.placedGaussOperator_mulVec_gaugedMPS hN hR j g,
    S.gaugedMPS_mem_gaugeInvariantSubspace hN hR⟩

end Gauging

end LocallyOrthogonalDefectSystem

end MPOTensor
