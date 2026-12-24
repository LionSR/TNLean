/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Kronecker.PiKronecker
public import TNLean.PEPS.FundamentalTheorem.Injective.EdgeInsertion
public import TNLean.PEPS.FundamentalTheorem.Injective.EdgeGaugeMatrix
public import TNLean.PEPS.Graph.Region.EdgeScalarSolve

/-!
# Absorbing vertex scalars into edge gauges

If two PEPS tensors with the same nonzero state agree at every vertex up to an edge-gauge
family and a scalar `c_v`, then `∏_v c_v = 1`. When edge scalars `s` realize `c_v⁻¹` as
oriented products around the vertices, `s` and the gauges combine into one gauge family with
no vertex scalars left.

Source: arXiv:1804.04964, Section 3, the passage after `eq:inj_equal_edge`; see
`docs/paper-gaps/peps_gaugeConsistency_connectivity_gap.tex`.
-/

@[expose] public section

open ManyBody (Edge)

open scoped BigOperators Matrix

namespace TNLean
namespace PEPS

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

/-- Recombining a linearly independent family by an invertible matrix preserves linear
independence. -/
theorem linearIndependent_recombine {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Type*}
    [AddCommGroup M] [Module ℂ M]
    (f : ι → M) (hf : LinearIndependent ℂ f)
    (K : Matrix ι ι ℂ) (hK : IsUnit K) :
    LinearIndependent ℂ (fun i => ∑ j, K i j • f j) := by
  rw [Fintype.linearIndependent_iff] at hf ⊢
  intro c hc
  have hexpand : ∑ j, (Matrix.vecMul c K) j • f j = 0 := by
    rw [← hc]
    simp_rw [Finset.smul_sum, smul_smul, Matrix.vecMul, dotProduct, Finset.sum_smul]
    exact Finset.sum_comm
  exact congrFun (Matrix.vecMul_injective_of_isUnit hK
    ((funext (hf _ hexpand)).trans (Matrix.zero_vecMul K).symm))

/-- Inverting a product kernel. If a family `f` is the product kernel of `M` applied to `g`,
and `Minv` is the per-leg left inverse of `M`, then `g` is the product kernel of `Minv`
applied to `f`. -/
theorem productKernel_invert {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → Type*}
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] {W : Type*} [AddCommGroup W] [Module ℂ W]
    (M Minv : (i : ι) → Matrix (n i) (n i) ℂ)
    (hMr : ∀ i, Minv i * M i = 1)
    (f g : ((i : ι) → n i) → W)
    (h : ∀ η, f η = ∑ η', (∏ i, M i (η i) (η' i)) • g η') :
    ∀ η, g η = ∑ η', (∏ i, Minv i (η i) (η' i)) • f η' := by
  intro η
  have hone : Matrix.piKronecker Minv * Matrix.piKronecker M = 1 := by
    rw [Matrix.piKronecker_mul]
    simp only [hMr, Matrix.piKronecker_one]
  have hval (ξ : (i : ι) → n i) :
      (∑ η' : (i : ι) → n i, (∏ i, Minv i (η i) (η' i)) * ∏ i, M i (η' i) (ξ i)) =
        if η = ξ then 1 else 0 := by
    simpa only [Matrix.mul_apply, Matrix.piKronecker_apply, Matrix.one_apply]
      using congr_fun₂ hone η ξ
  simp_rw [h, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, hval]
  simp

/-- The pointwise inverse of the oriented endpoint gauge `edgeGaugeAt`.

At the lower endpoint it is `(Z_e)⁻¹`; at the upper endpoint it is `(Z_e)ᵀ`,
inverting the `(Z_e⁻¹)ᵀ` used by `edgeGaugeAt`. -/
noncomputable def edgeGaugeAtInv (B : Tensor G d)
    (Z : (e : Edge G) → GL (Fin (B.bondDim e)) ℂ) (v : V) (ie : IncidentEdge G v) :
    Matrix (Fin (B.bondDim ie.val)) (Fin (B.bondDim ie.val)) ℂ :=
  if ie.val.val.1 = v then (↑((Z ie.val)⁻¹)) else (↑(Z ie.val))ᵀ

omit [Fintype V] in
/-- `edgeGaugeAtInv` is a right inverse of `edgeGaugeAt`. -/
theorem edgeGaugeAt_mul_inv (B : Tensor G d) (Z : (e : Edge G) → GL (Fin (B.bondDim e)) ℂ)
    (v : V) (ie : IncidentEdge G v) :
    edgeGaugeAt B Z v ie * edgeGaugeAtInv (G := G) B Z v ie = 1 := by
  unfold edgeGaugeAt edgeGaugeAtInv
  by_cases h : ie.val.val.1 = v
  · simp only [ite_eq_left h]
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  · simp only [ite_eq_right h]
    rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.transpose_one]

omit [Fintype V] in
/-- `edgeGaugeAtInv` is a left inverse of `edgeGaugeAt`. -/
theorem edgeGaugeAtInv_mul (B : Tensor G d) (Z : (e : Edge G) → GL (Fin (B.bondDim e)) ℂ)
    (v : V) (ie : IncidentEdge G v) :
    edgeGaugeAtInv (G := G) B Z v ie * edgeGaugeAt B Z v ie = 1 := by
  unfold edgeGaugeAt edgeGaugeAtInv
  by_cases h : ie.val.val.1 = v
  · simp only [ite_eq_left h]
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  · simp only [ite_eq_right h]
    rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.transpose_one]

omit [Fintype V] in
/-- Reindexing a PEPS tensor along a bond-dimension equality preserves vertex
injectivity: the local coefficient family of the reindexed tensor is the
original family precomposed with the bondwise index recast, an injective
reindexing of the configuration type. -/
theorem isVertexInjective_reindexTensor (B : Tensor G d) {bd : Edge G → ℕ}
    (h : bd = B.bondDim) (hB : IsVertexInjective B) :
    IsVertexInjective (reindexTensor (G := G) B h) := by
  intro v
  have heq : (reindexTensor (G := G) B h).component v
      = (B.component v) ∘ (Equiv.piCongrRight (fun ie : IncidentEdge G v =>
          finCongr (congr_fun h ie.val))) := by
    funext η; rfl
  rw [heq]
  exact (hB v).comp _ (Equiv.piCongrRight _).injective

/-- The global gauge family built from edge scalars `s` and the absorbed edge
gauges `Z`: on each edge, the transported inverse `Z_e⁻¹` scaled by `s_e`. -/
noncomputable def globalGauge (A B : Tensor G d) (hbd : A.bondDim = B.bondDim)
    (Z : (e : Edge G) → GL (Fin (B.bondDim e)) ℂ) (s : Edge G → ℂˣ) :
    (e : Edge G) → GL (Fin (A.bondDim e)) ℂ :=
  fun e => Matrix.GeneralLinearGroup.scalar (Fin (A.bondDim e)) (s e) *
    glReindex (congr_fun hbd e).symm ((Z e)⁻¹)

omit [Fintype V] in
/-- The oriented endpoint action of the global gauge at an incident edge equals
the endpoint scalar times the transported inverse endpoint gauge of `Z`. This is
the matrix identity that absorbs the per-vertex scalar into the edge gauges. -/
theorem edgeGaugeAt_globalGauge (A B : Tensor G d) (hbd : A.bondDim = B.bondDim)
    (Z : (e : Edge G) → GL (Fin (B.bondDim e)) ℂ) (s : Edge G → ℂˣ)
    (v : V) (ie : IncidentEdge G v) :
    edgeGaugeAt A (globalGauge A B hbd Z s) v ie =
      (edgeScalarUnit (G := G) s v ie : ℂ) •
        Matrix.reindexAlgEquiv ℂ ℂ (finCongr (congr_fun hbd ie.val).symm)
          (edgeGaugeAtInv (G := G) B Z v ie) := by
  unfold edgeGaugeAt edgeGaugeAtInv globalGauge edgeScalarUnit
  by_cases h : ie.val.val.1 = v
  · simp only [ite_eq_left h]
    rw [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, glReindex_coe,
      Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul]
  · simp only [ite_eq_right h]
    have hdet : IsUnit (Matrix.reindexAlgEquiv ℂ ℂ (finCongr (congr_fun hbd ie.val).symm)
        (↑((Z ie.val)⁻¹) : Matrix (Fin (B.bondDim ie.val)) (Fin (B.bondDim ie.val)) ℂ)).det := by
      rw [← glReindex_coe]
      exact (Matrix.isUnit_iff_isUnit_det _).mp
        (glReindex (congr_fun hbd ie.val).symm ((Z ie.val)⁻¹)).isUnit
    have hXinv :
        ((Matrix.GeneralLinearGroup.scalar (Fin (A.bondDim ie.val)) (s ie.val) *
            glReindex (congr_fun hbd ie.val).symm ((Z ie.val)⁻¹))⁻¹ :
          Matrix (Fin (A.bondDim ie.val)) (Fin (A.bondDim ie.val)) ℂ) =
          (↑(s ie.val) : ℂ)⁻¹ •
            Matrix.reindexAlgEquiv ℂ ℂ (finCongr (congr_fun hbd ie.val).symm)
              (↑(Z ie.val) : Matrix _ _ ℂ) := by
      rw [Matrix.GeneralLinearGroup.coe_scalar, glReindex_coe,
        Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul]
      have hinv :
          ((↑(s ie.val) : ℂ) • Matrix.reindexAlgEquiv ℂ ℂ
            (finCongr (congr_fun hbd ie.val).symm)
              (↑((Z ie.val)⁻¹) : Matrix _ _ ℂ))⁻¹ =
            (↑(s ie.val) : ℂ)⁻¹ •
              (Matrix.reindexAlgEquiv ℂ ℂ (finCongr (congr_fun hbd ie.val).symm)
                (↑((Z ie.val)⁻¹) : Matrix _ _ ℂ))⁻¹ := by
        simpa only [Units.smul_def, Units.val_inv_eq_inv_val] using
          Matrix.inv_smul'
            (Matrix.reindexAlgEquiv ℂ ℂ (finCongr (congr_fun hbd ie.val).symm)
              (↑((Z ie.val)⁻¹) : Matrix _ _ ℂ)) (s ie.val) hdet
      rw [hinv]
      congr 1
      rw [← glReindex_coe, ← glReindex_coe, ← Matrix.GeneralLinearGroup.coe_inv,
        ← map_inv, inv_inv]
    rw [Matrix.GeneralLinearGroup.coe_inv, Units.val_mul, hXinv, Matrix.transpose_smul,
      Units.val_inv_eq_inv_val]
    simp only [Matrix.coe_reindexAlgEquiv, Matrix.transpose_reindex]

/-- **Per-vertex global-gauge identity.** At a vertex `v`, the per-vertex scalar
relation `A_v = c · gaugeVertex B Z v` together with `∏ s_e = c⁻¹` (oriented
incidence) gives `B_v = gaugeVertex A (globalGauge …) v`. The absorbed gauge `Z`
is inverted by the product-kernel inversion, and the scalar `c⁻¹` is distributed
edgewise as the oriented incidence product of the edge scalars `s`.

Source: arXiv:1804.04964, Section 3, the passage after `eq:inj_equal_edge`. -/
theorem perVertex_gauge_identity (A B : Tensor G d)
    (hbd : A.bondDim = B.bondDim)
    (Z : (e : Edge G) → GL (Fin (B.bondDim e)) ℂ)
    (s : Edge G → ℂˣ)
    (v : V)
    (c : ℂ) (hc : c ≠ 0)
    (hcs : ∏ ie : IncidentEdge G v, (edgeScalarUnit (G := G) s v ie : ℂ) = c⁻¹)
    (hPV : ∀ (η : (ie : IncidentEdge G v) → Fin (A.bondDim ie.val)) (σ : Fin d),
      A.component v η σ =
        c * gaugeVertex B Z v (fun ie => Fin.cast (congr_fun hbd ie.val) (η ie)) σ) :
    ∀ (η : (ie : IncidentEdge G v) → Fin (A.bondDim ie.val)) (σ : Fin d),
      B.component v (fun ie => Fin.cast (congr_fun hbd ie.val) (η ie)) σ =
        gaugeVertex A (globalGauge A B hbd Z s) v η σ := by
  classical
  set M : (ie : IncidentEdge G v) →
      Matrix (Fin (A.bondDim ie.val)) (Fin (A.bondDim ie.val)) ℂ :=
    fun ie => Matrix.reindexAlgEquiv ℂ ℂ (finCongr (congr_fun hbd ie.val).symm)
      (edgeGaugeAt B Z v ie) with hM
  set Minv : (ie : IncidentEdge G v) →
      Matrix (Fin (A.bondDim ie.val)) (Fin (A.bondDim ie.val)) ℂ :=
    fun ie => Matrix.reindexAlgEquiv ℂ ℂ (finCongr (congr_fun hbd ie.val).symm)
      (edgeGaugeAtInv (G := G) B Z v ie) with hMinv
  have hMr : ∀ ie, Minv ie * M ie = 1 := by
    intro ie
    rw [hM, hMinv]
    simp only
    rw [← map_mul, edgeGaugeAtInv_mul, map_one]
  set g : ((ie : IncidentEdge G v) → Fin (A.bondDim ie.val)) → (Fin d → ℂ) :=
    fun η => fun σ => B.component v (fun ie => Fin.cast (congr_fun hbd ie.val) (η ie)) σ with hg
  set f : ((ie : IncidentEdge G v) → Fin (A.bondDim ie.val)) → (Fin d → ℂ) :=
    fun η => fun σ => c⁻¹ * A.component v η σ with hf
  have hfMg : ∀ η, f η = ∑ η', (∏ ie, M ie (η ie) (η' ie)) • g η' := by
    intro η
    funext σ
    rw [hf]
    simp only
    rw [hPV η σ]
    rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    rw [gaugeVertex]
    rw [← Equiv.sum_comp (Equiv.piCongrRight
      (fun ie : IncidentEdge G v => finCongr (congr_fun hbd ie.val)))]
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl (fun η' _ => ?_)
    simp only [Pi.smul_apply, smul_eq_mul]
    rfl
  have hgMinv := productKernel_invert M Minv hMr f g hfMg
  intro η σ
  have hgval : g η σ =
      B.component v (fun ie => Fin.cast (congr_fun hbd ie.val) (η ie)) σ := by rw [hg]
  rw [← hgval, hgMinv η]
  rw [Finset.sum_apply]
  rw [gaugeVertex]
  refine Finset.sum_congr rfl (fun η' _ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hf]
  simp only
  have hprodX : (∏ ie, edgeGaugeAt A (globalGauge A B hbd Z s) v ie (η ie) (η' ie))
      = c⁻¹ * ∏ ie, Minv ie (η ie) (η' ie) := by
    have hpw : ∀ ie, edgeGaugeAt A (globalGauge A B hbd Z s) v ie (η ie) (η' ie)
        = (edgeScalarUnit (G := G) s v ie : ℂ) * Minv ie (η ie) (η' ie) := by
      intro ie
      rw [edgeGaugeAt_globalGauge, Matrix.smul_apply, smul_eq_mul, hMinv]
    rw [Finset.prod_congr rfl (fun ie _ => hpw ie), Finset.prod_mul_distrib, hcs]
  rw [hprodX]
  ring

/-- The state coefficient is invariant under reindexing a tensor along a
bond-dimension equality. -/
theorem stateCoeff_reindexTensor (B : Tensor G d) {bd : Edge G → ℕ}
    (h : bd = B.bondDim) (σ : V → Fin d) :
    stateCoeff (reindexTensor (G := G) B h) σ = stateCoeff B σ := by
  unfold stateCoeff
  refine Fintype.sum_equiv
    (Equiv.piCongrRight (fun e => finCongr (congr_fun h e))) _ _ (fun η => ?_)
  refine Finset.prod_congr rfl (fun v _ => ?_)
  rw [reindexTensor_component]
  rfl

/-- **The vertex scalars multiply to one, given one nonvanishing state coefficient.** If
the vertex scalars `c` relate `A` to the absorbed second tensor family
(`A_v = c_v · gaugeVertex B Z v`) and some state coefficient of `A` is nonzero, then the state
equality forces `∏_v c_v = 1`. The proof substitutes the per-vertex relation into the state
contraction, factors out `∏_v c_v`, and cancels using gauge-state invariance
(`applyGauge_stateCoeff`) against that nonzero coefficient.

The nonvanishing coefficient is the source's standing assumption that the state is not the zero
vector; `exists_stateCoeff_ne_zero_of_regionInjective` supplies it from injectivity of a region and
its complement.

Source: arXiv:1804.04964, Section 3, the passage after `eq:inj_equal_edge`. -/
theorem prod_perVertexScalar_eq_one_of_exists_stateCoeff_ne_zero (A B : Tensor G d)
    (hne : ∃ σ : V → Fin d, stateCoeff A σ ≠ 0)
    (hAB : SameState A B)
    (Z : (e : Edge G) → GL (Fin (B.bondDim e)) ℂ)
    (hbd : A.bondDim = B.bondDim)
    (c : V → ℂ)
    (hPV : ∀ (v : V) (η : (ie : IncidentEdge G v) → Fin (A.bondDim ie.val)) (σ : Fin d),
      A.component v η σ =
        c v * gaugeVertex B Z v (fun ie => Fin.cast (congr_fun hbd ie.val) (η ie)) σ) :
    (∏ v, c v) = 1 := by
  classical
  have hkey : ∀ σ : V → Fin d,
      stateCoeff A σ = (∏ v, c v) * stateCoeff (applyGauge B Z) σ := by
    intro σ
    have hAcoeff : stateCoeff A σ
        = ∑ η : VirtualConfig A,
            (∏ v, c v) * ∏ v, gaugeVertex B Z v
              (fun ie => Fin.cast (congr_fun hbd ie.val) (η ie.val)) (σ v) := by
      unfold stateCoeff
      refine Finset.sum_congr rfl (fun η _ => ?_)
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun v _ => ?_)
      exact hPV v (fun ie => η ie.val) (σ v)
    rw [hAcoeff, ← Finset.mul_sum]
    have hsum : (∑ η : VirtualConfig A, ∏ v, gaugeVertex B Z v
            (fun ie => Fin.cast (congr_fun hbd ie.val) (η ie.val)) (σ v))
        = stateCoeff (applyGauge B Z) σ := by
      unfold stateCoeff
      refine Fintype.sum_equiv
        (Equiv.piCongrRight (fun e => finCongr (congr_fun hbd e)))
        (fun η : VirtualConfig A => ∏ v, gaugeVertex B Z v
            (fun ie => Fin.cast (congr_fun hbd ie.val) (η ie.val)) (σ v))
        (fun ηB => ∏ v, (applyGauge B Z).component v (fun ie => ηB ie.val) (σ v))
        (fun η => ?_)
      refine Finset.prod_congr rfl (fun v _ => ?_)
      rfl
    rw [hsum]
  obtain ⟨σ, hσ⟩ := hne
  have hBσ : stateCoeff (applyGauge B Z) σ = stateCoeff A σ := by
    rw [applyGauge_stateCoeff B Z σ, ← hAB σ]
  have h1 : stateCoeff A σ = (∏ v, c v) * stateCoeff A σ :=
    (hkey σ).trans (by rw [hBσ])
  have h2 : (∏ v, c v) * stateCoeff A σ = 1 * stateCoeff A σ := by
    rw [one_mul]; exact h1.symm
  exact mul_right_cancel₀ hσ h2

end PEPS
end TNLean
