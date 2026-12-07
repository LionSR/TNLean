/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.PEPS.ParentHamiltonian.Reblocking.SemiRegularTwoByTwoRenormalization

/-!
# Parent ground-space conjugation and non-abelian dichotomy for semi-regular `2 × 2` RG

Using the 3-layer constant-depth local `2 × 2` renormalization `semiRegularTwoByTwoRenormMatrix`
(`SemiRegularTwoByTwoRenormalization`) and the virtual fixed-point no-go
`not_tensorSelf_equiv_tensorTrivial_minimalSemiRegular_of_not_comm` (`NonRegularTwoByTwoRigidity`),
this module establishes:

1. **Exact two-sided orthogonal-projector conjugation from mutual support isometry
   (`twoSided_projector_conj_of_mutual_isometry`):** any matrix `M` sending `K` onto `L` with
   `Mᴴ M = 1` on `K` and `M Mᴴ = 1` on `L` satisfies BOTH `M * proj_K * Mᴴ = proj_L` and
   `Mᴴ * proj_L * M = proj_K` on the full ambient spaces.
2. **Parent ground-space and two-sided projector conjugation (`w, h ≥ 2`):**
   `exists_semiRegularTwoByTwoRenormalization_parentGroundSpace` (arbitrary complete positive
   four-spin labelled plaquette parent Hamiltonians) and
   `exists_semiRegularTwoByTwoRenormalization_plaquetteProjectorGroundSpace` (canonical plaquette
   projector specialization) for every unitary semi-regular representation `U` with fourth-root
   site weight `Θ`.
3. **Non-abelian minimal semi-regular dichotomy
   (`exists_nonAbelian_minimalSemiRegular_rgDichotomy`):** every non-abelian finite group `G`
   admits a faithful unitary minimal semi-regular representation `V` of dimension `< |G|` that
   simultaneously fails `V ⊗ V ≅ V ⊗ 𝟙_m` for all `m` yet admits exact 3-layer constant-depth
   local `2 × 2` RG on all closures & coherent superpositions (`w, h ≥ 1`) and exact parent
   ground-space & two-sided orthogonal-projector conjugation (`w, h ≥ 2`).

Source: Schuch, Cirac, and Pérez-García (SCP10), arXiv:1001.3807, Observations 6.5–6.6 (including
the Observation 6.6 footnote, `paper_v3.tex`, lines 1904–1908), Theorems 5.7 and 5.9 (lines
1515–1621), and §7 (lines 2938–3019). See
`docs/paper-gaps/scp10_two_by_two_regular_fixed_point.tex`,
`docs/paper-gaps/scp10_twisted_two_by_two_regular_fixed_point.tex`, and
`docs/paper-gaps/rmp_peps_quantum_double_g_isometry.tex`.
-/

noncomputable section
open scoped BigOperators Matrix Kronecker InnerProductSpace Matrix.Norms.L2Operator
namespace TNLean.PEPS

section TwoSidedProjectorConjugation

private theorem projector_conj_one_side {γ δ : Type*} [Fintype γ] [Fintype δ]
    [DecidableEq γ] [DecidableEq δ] (A : Matrix δ γ ℂ)
    (S : Submodule ℂ (EuclideanSpace ℂ γ)) (T : Submodule ℂ (EuclideanSpace ℂ δ))
    (hST : ∀ x ∈ S, Matrix.toEuclideanLin A x ∈ T)
    (hTS : ∀ y ∈ T, Matrix.toEuclideanLin Aᴴ y ∈ S ∧
      Matrix.toEuclideanLin A (Matrix.toEuclideanLin Aᴴ y) = y) :
    A * Matrix.toEuclideanLin.symm S.starProjection.toLinearMap * Aᴴ =
      Matrix.toEuclideanLin.symm T.starProjection.toLinearMap := by
  apply Matrix.toEuclideanLin.injective; ext1 z
  simp only [Matrix.toLpLin_mul_same, LinearMap.comp_apply, LinearEquiv.apply_symm_apply]
  have hsplit : z = T.starProjection z + (z - T.starProjection z) := (add_sub_cancel _ _).symm
  have hyT : T.starProjection z ∈ T := Submodule.coe_mem _
  have hyperp : z - T.starProjection z ∈ Tᗮ := Submodule.sub_starProjection_mem_orthogonal z
  have hAperp : Matrix.toEuclideanLin Aᴴ (z - T.starProjection z) ∈ Sᗮ := by
    rw [Submodule.mem_orthogonal]; intro s hs
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
    exact (Submodule.mem_orthogonal T _).mp hyperp _ (hST s hs)
  conv_lhs => rw [hsplit]
  rw [map_add, map_add]
  change Matrix.toEuclideanLin A (S.starProjection (Matrix.toEuclideanLin Aᴴ (T.starProjection z)) +
    S.starProjection (Matrix.toEuclideanLin Aᴴ (z - T.starProjection z))) = T.starProjection z
  have hzero : S.starProjection (Matrix.toEuclideanLin Aᴴ (z - T.starProjection z)) = 0 := by
    rw [Submodule.starProjection_apply,
      Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hAperp, Submodule.coe_zero]
  rw [Submodule.starProjection_eq_self_iff.mpr (hTS _ hyT).1, hzero, add_zero, (hTS _ hyT).2]

/-- **Two-sided orthogonal-projector conjugation from mutual support isometry:** if `M` sends `K`
into `L`, `Mᴴ` sends `L` into `K`, `Mᴴ M = 1` on `K`, and `M Mᴴ = 1` on `L`, then `M` conjugates
the orthogonal projectors in BOTH directions on the full ambient spaces. Source: SCP10, §7. -/
theorem twoSided_projector_conj_of_mutual_isometry {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (M : Matrix β α ℂ)
    (K : Submodule ℂ (EuclideanSpace ℂ α)) (L : Submodule ℂ (EuclideanSpace ℂ β))
    (hKL : ∀ x ∈ K, Matrix.toEuclideanLin M x ∈ L ∧
      Matrix.toEuclideanLin Mᴴ (Matrix.toEuclideanLin M x) = x)
    (hLK : ∀ y ∈ L, Matrix.toEuclideanLin Mᴴ y ∈ K ∧
      Matrix.toEuclideanLin M (Matrix.toEuclideanLin Mᴴ y) = y) :
    let pK := Matrix.toEuclideanLin.symm K.starProjection.toLinearMap
    let pL := Matrix.toEuclideanLin.symm L.starProjection.toLinearMap
    M * pK * Mᴴ = pL ∧ Mᴴ * pL * M = pK :=
  ⟨projector_conj_one_side M K L (fun x hx ↦ (hKL x hx).1) hLK,
   by simpa [Matrix.conjTranspose_conjTranspose] using
     projector_conj_one_side Mᴴ L K (fun y hy ↦ (hLK y hy).1)
       (fun x hx ↦ by simpa [Matrix.conjTranspose_conjTranspose] using hKL x hx)⟩

end TwoSidedProjectorConjugation

section SemiRegularParentGroundSpace
variable {G X : Type*} [Group G] [Fintype G] [DecidableEq G] [Fintype X] [DecidableEq X]
variable {w h : ℕ} [NeZero w] [NeZero h] [Fact (1 < w)] [Fact (1 < h)]
local instance : Fact (1 < w * 2) := ⟨by have := Fact.out (p := 1 < w); omega⟩
local instance : Fact (1 < h * 2) := ⟨by have := Fact.out (p := 1 < h); omega⟩

private theorem l2_opNorm_le_one_of_mulVec_bound {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] (A : Matrix β α ℂ)
    (hA : ∀ v : EuclideanSpace ℂ α, ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ≤ ‖v‖) :
    ‖A‖ ≤ 1 := by
  classical
  rw [Matrix.l2_opNorm_def]; refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul]; exact hA v

private theorem norm_reindex_mulVec_gs {α β α' β' : Type*} [Fintype α] [Fintype β] [Fintype α']
    [Fintype β'] (e₁ : α ≃ α') (e₂ : β ≃ β') (A : Matrix α β ℂ)
    (hA : ∀ v : EuclideanSpace ℂ β, ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ≤ ‖v‖)
    (x : EuclideanSpace ℂ β') :
    ‖WithLp.toLp 2 (Matrix.reindex e₁ e₂ A *ᵥ x.ofLp)‖ ≤ ‖x‖ := by
  let U₁ := LinearIsometryEquiv.piLpCongrLeft (p := 2) ℂ ℂ e₁
  let U₂ := LinearIsometryEquiv.piLpCongrLeft (p := 2) ℂ ℂ e₂
  have h1 : WithLp.toLp 2 (Matrix.reindex e₁ e₂ A *ᵥ x.ofLp) =
      U₁ (WithLp.toLp 2 (A *ᵥ (U₂.symm x).ofLp)) := by
    apply WithLp.ofLp_injective 2; funext a'
    simp only [U₁, U₂, LinearIsometryEquiv.piLpCongrLeft_apply,
      LinearIsometryEquiv.piLpCongrLeft_symm, Equiv.piCongrLeft'_apply, Matrix.mulVec, dotProduct,
      Matrix.reindex_apply, Matrix.submatrix_apply]
    simpa only [Equiv.symm_apply_apply, Equiv.symm_symm] using
      (e₂.sum_comp fun b' : β' ↦ A (e₁.symm a') (e₂.symm b') * x.ofLp b').symm
  rw [h1, U₁.norm_map]; exact (hA (U₂.symm x)).trans (U₂.symm.norm_map x).le

private theorem reindex_prod_cl {α₁ α₂ α₁' α₂' γ : Type*} [Fintype α₁] [Fintype α₂]
    [Fintype α₁'] [Fintype α₂'] [Fintype γ]
    (e₁ : α₁ ≃ α₁') (e₂ : α₂ ≃ α₂') (M0 : Matrix (α₁ × γ) α₂ ℂ)
    (ψf : α₂ → ℂ) (ψc : α₁ → ℂ) (ψf' : α₂' → ℂ) (ψc' : α₁' → ℂ)
    (Ω : EuclideanSpace ℂ γ) (R : ℂ)
    (hf : ∀ σ, ψf' σ = ψf (e₂.symm σ)) (hc : ∀ σ, ψc' σ = ψc (e₁.symm σ))
    (h1 : WithLp.toLp 2 (M0 *ᵥ ψf) = R • physicalStateProduct (WithLp.toLp 2 ψc) Ω)
    (h2 : WithLp.toLp 2 (M0ᴴ *ᵥ (physicalStateProduct (WithLp.toLp 2 ψc) Ω).ofLp) =
      R⁻¹ • WithLp.toLp 2 ψf) :
    let M := Matrix.reindex (e₁.prodCongr (Equiv.refl γ)) e₂ M0
    WithLp.toLp 2 (M *ᵥ ψf') = R • physicalStateProduct (WithLp.toLp 2 ψc') Ω ∧
      WithLp.toLp 2 (Mᴴ *ᵥ (physicalStateProduct (WithLp.toLp 2 ψc') Ω).ofLp) =
        R⁻¹ • WithLp.toLp 2 ψf' := by
  constructor
  · apply WithLp.ofLp_injective 2; funext ⟨σc, s⟩
    have h0 := congrFun (congrArg WithLp.ofLp h1) (e₁.symm σc, s)
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply,
      Prod.map_apply, hf, hc, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      physicalStateProduct] at h0 ⊢
    rw [← e₂.sum_comp]; simpa only [Equiv.symm_apply_apply] using h0
  · apply WithLp.ofLp_injective 2; funext σf
    have h0 := congrFun (congrArg WithLp.ofLp h2) (e₂.symm σf)
    rw [Matrix.conjTranspose_reindex]
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm, hf, hc, WithLp.ofLp_toLp,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, physicalStateProduct] at h0 ⊢
    rw [← (e₁.prodCongr (Equiv.refl γ)).sum_comp]
    refine (Finset.sum_congr rfl fun ⟨a, b⟩ _ ↦ ?_).trans h0
    simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Equiv.symm_apply_apply]

/-- **Parent ground-space and exact two-sided orthogonal-projector conjugation for arbitrary unitary
semi-regular `Θ`-weighted PEPS (`w, h ≥ 2`):** for any numbering `eX : X⁴ ≃ Fin (|X|⁴)` and any
complete positive four-spin labelled plaquette parent Hamiltonians `H_f, H_c`, the 3-layer
constant-depth local map `M` satisfies `‖M‖ ≤ 1`, `‖Mᴴ‖ ≤ 1`, conjugates `ker H_f` onto
`ker H_c ⊗ ℂ Ω` and satisfies BOTH `M * projF * Mᴴ = projC ⊗ |Ω⟩⟨Ω|` and
`Mᴴ * (projC ⊗ |Ω⟩⟨Ω|) * M = projF`, inducing a Hilbert-space unitary isomorphism
`Φ : ker H_f ≃ₗᵢ[ℂ] ker H_c` of dimension `Nat.card (CommutingPairConjugacyClass G)`.
Source: SCP10, Theorems 5.7, 5.9, §7. -/
theorem exists_semiRegularTwoByTwoRenormalization_parentGroundSpace
    (U : G →* Matrix X X ℂ) (hU : ∀ g, U g ∈ Matrix.unitaryGroup X ℂ)
    (hSemi : Representation.IsSemiRegular (Matrix.toLinAlgEquiv'.toMonoidHom.comp U))
    (eX : (X × X × X × X) ≃ Fin (Fintype.card X ^ 4))
    (Pf : (q : TorusVertex (w * 2) (h * 2)) →
      Matrix (RegionPhysicalConfig (d := Fintype.card X ^ 4) (torusLabelledPlaquetteRegion q))
        (RegionPhysicalConfig (d := Fintype.card X ^ 4) (torusLabelledPlaquetteRegion q)) ℂ)
    (hPf : ∀ q, IsTorusLabelledPlaquetteParent
      (fun t r b l i ↦ thetaWeightedAveragingSite U t r b l (eX.symm i)) q (Pf q))
    (Pc : (q : TorusVertex w h) →
      Matrix (RegionPhysicalConfig (d := Fintype.card X ^ 4) (torusLabelledPlaquetteRegion q))
        (RegionPhysicalConfig (d := Fintype.card X ^ 4) (torusLabelledPlaquetteRegion q)) ℂ)
    (hPc : ∀ q, IsTorusLabelledPlaquetteParent
      (fun t r b l i ↦ thetaWeightedAveragingSite U t r b l (eX.symm i)) q (Pc q)) :
    let dX := Fintype.card X ^ 4
    let Hf := (ManyBody.Interaction.ofPlace (X := fun _ : TorusVertex (w * 2) (h * 2) ↦ Fin dX)
      torusLabelledPlaquetteRegion Pf).hamiltonian
    let Hc := (ManyBody.Interaction.ofPlace (X := fun _ : TorusVertex w h ↦ Fin dX)
      torusLabelledPlaquetteRegion Pc).hamiltonian
    let Gf := (Matrix.toEuclideanLin Hf).ker; let Gc := (Matrix.toEuclideanLin Hc).ker
    ∃ (B : Matrix (G × G) (X × X) ℂ) (ι : (Fin 4 → G) ↪ (Fin 3 → Fin (Fintype.card G ^ 4)))
      (Uloc : Matrix.unitaryGroup (Fin 4 → Fin (Fintype.card G ^ 4)) ℂ),
      let ef := Equiv.piCongrRight fun _ : TorusVertex (w * 2) (h * 2) ↦ eX
      let ec := Equiv.piCongrRight fun _ : TorusVertex w h ↦ eX
      let M := Matrix.reindex (ec.prodCongr (Equiv.refl _)) ef
        (semiRegularTwoByTwoRenormMatrix w h B Uloc)
      let Ω := twoByTwoEmbeddedBellState (width := w) (height := h) ι
      let projF := Matrix.toEuclideanLin.symm Gf.starProjection.toLinearMap
      let projC := Matrix.toEuclideanLin.symm Gc.starProjection.toLinearMap
      ‖M‖ ≤ 1 ∧ ‖Mᴴ‖ ≤ 1 ∧ ‖Ω‖ = 1 ∧
        Submodule.map (Matrix.toEuclideanLin M) Gf =
          Submodule.map (physicalStateProductRight Ω) Gc ∧
        Submodule.map (Matrix.toEuclideanLin Mᴴ)
          (Submodule.map (physicalStateProductRight Ω) Gc) = Gf ∧
        M * projF * Mᴴ =
          Matrix.kroneckerMap (· * ·) projC (Matrix.vecMulVec Ω.ofLp (star Ω.ofLp)) ∧
        Mᴴ * Matrix.kroneckerMap (· * ·) projC (Matrix.vecMulVec Ω.ofLp (star Ω.ofLp)) * M =
          projF ∧
        Module.finrank ℂ Gf = Module.finrank ℂ Gc ∧
        Module.finrank ℂ Gf = Nat.card (CommutingPairConjugacyClass G) ∧
        ∃ Φ : Gf ≃ₗᵢ[ℂ] Gc,
          (∀ x : Gf, Matrix.toEuclideanLin M x.val = physicalStateProduct (Φ x).val Ω) ∧
          (∀ y : Gc, Matrix.toEuclideanLin Mᴴ (physicalStateProduct y.val Ω) = (Φ.symm y).val) := by
  dsimp only
  let dX := Fintype.card X ^ 4
  let aX : X → X → X → X → Fin dX → ℂ := fun t r b l i ↦
    thetaWeightedAveragingSite U t r b l (eX.symm i)
  let Hf := (ManyBody.Interaction.ofPlace (X := fun _ : TorusVertex (w * 2) (h * 2) ↦ Fin dX)
    torusLabelledPlaquetteRegion Pf).hamiltonian
  let Hc := (ManyBody.Interaction.ofPlace (X := fun _ : TorusVertex w h ↦ Fin dX)
    torusLabelledPlaquetteRegion Pc).hamiltonian
  let Gf := (Matrix.toEuclideanLin Hf).ker; let Gc := (Matrix.toEuclideanLin Hc).ker
  obtain ⟨B, ι, Uloc, hMn, hMhn, hω, hcl, _, _⟩ :=
    exists_semiRegularTwoByTwoRenormalization_torus (w := w) (h := h) U hU hSemi
  let ef := Equiv.piCongrRight fun _ : TorusVertex (w * 2) (h * 2) ↦ eX
  let ec := Equiv.piCongrRight fun _ : TorusVertex w h ↦ eX
  let M0 := semiRegularTwoByTwoRenormMatrix w h B Uloc
  let M := Matrix.reindex (ec.prodCongr (Equiv.refl _)) ef M0
  let Ω := twoByTwoEmbeddedBellState (width := w) (height := h) ι
  let R := Real.sqrt (Fintype.card G : ℝ) ^ (3 * (w * h))
  have hRpos : 0 < R := pow_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) _
  have haXInj : IsGInjective (torusLegRep U) (siteMap aX) := by
    have h0 := isGInjective_thetaWeightedAveragingSite U
    refine ⟨fun g ↦ LinearMap.ext fun x ↦ funext fun i ↦ ?_,
      fun x hx hzero ↦ h0.injOn_invariants x hx ?_⟩
    · exact congrFun (LinearMap.congr_fun (h0.invariant g) x) (eX.symm i)
    · funext s; simpa [aX, siteMap, Matrix.mulVec, dotProduct] using congrFun hzero (eX s)
  have hker_eq {w' h' : ℕ} [NeZero w'] [NeZero h'] [Fact (1 < w')] [Fact (1 < h')]
      (P' : (q : TorusVertex w' h') → Matrix (RegionPhysicalConfig (d := dX)
        (torusLabelledPlaquetteRegion q)) _ ℂ)
      (hP' : ∀ q, IsTorusLabelledPlaquetteParent aX q (P' q)) :
      let H := (ManyBody.Interaction.ofPlace (X := fun _ : TorusVertex w' h' ↦ Fin dX)
        torusLabelledPlaquetteRegion P').hamiltonian
      (Matrix.toEuclideanLin H).ker = Submodule.span ℂ (Set.range
          fun p : {p : G × G // Commute p.1 p.2} ↦
            WithLp.toLp 2 (torusGClosure (width := w') (height := h') U aX p.1.1 p.1.2)) ∧
      Module.finrank ℂ (Matrix.toEuclideanLin H).ker =
        Nat.card (CommutingPairConjugacyClass G) := by
    intro H
    have hlift : (Matrix.toEuclideanLin H).ker = Submodule.map
        (WithLp.linearEquiv 2 ℂ ((TorusVertex w' h' → Fin dX) → ℂ)).symm.toLinearMap
        (Matrix.mulVecLin H).ker := by
      ext ψ; exact ⟨fun h0 ↦ ⟨ψ.ofLp, congrArg WithLp.ofLp h0, rfl⟩,
        fun ⟨_, hx, hψ⟩ ↦ hψ ▸ congrArg (WithLp.toLp 2) hx⟩
    exact ⟨by rw [hlift,
          haXInj.torusLabelledPlaquetteParentKernel_eq_commutingClosureSpan_of_isSemiRegular
            hSemi P' hP', Submodule.map_span, ← Set.range_comp]; rfl,
      by rw [hlift, LinearEquiv.finrank_map_eq]
         exact haXInj.finrank_torusLabelledPlaquetteParentKernel_of_isSemiRegular hSemi P' hP'⟩
  obtain ⟨hGf, hdimf⟩ := hker_eq Pf hPf; obtain ⟨hGc, hdimc⟩ := hker_eq Pc hPc
  have hcl_e (g h' : G) :
      Matrix.toEuclideanLin M (WithLp.toLp 2 (torusGClosure (width := w * 2) (height := h * 2)
        U aX g h')) = (R : ℂ) • physicalStateProduct (WithLp.toLp 2
          (torusGClosure (width := w) (height := h) U aX g h')) Ω ∧
      Matrix.toEuclideanLin Mᴴ (physicalStateProduct (WithLp.toLp 2
          (torusGClosure (width := w) (height := h) U aX g h')) Ω) =
        (R : ℂ)⁻¹ • WithLp.toLp 2 (torusGClosure (width := w * 2) (height := h * 2) U aX g h') :=
    reindex_prod_cl ec ef M0 _ _ _ _ Ω R (fun _ ↦ rfl) (fun _ ↦ rfl)
      (hcl g h').2.2.1 (hcl g h').2.2.2.1
  let L := Submodule.map (physicalStateProductRight Ω) Gc
  have hKL : ∀ x ∈ Gf, Matrix.toEuclideanLin M x ∈ L ∧
      Matrix.toEuclideanLin Mᴴ (Matrix.toEuclideanLin M x) = x := by
    intro x hx; rw [show Gf = _ from hGf] at hx
    refine Submodule.span_induction ?_ ⟨by simp, by simp⟩
      (fun u v _ _ hu hv ↦ ⟨by rw [map_add]; exact L.add_mem hu.1 hv.1,
        by rw [map_add, map_add, hu.2, hv.2]⟩)
      (fun c u _ hu ↦ ⟨by rw [map_smul]; exact L.smul_mem c hu.1,
        by rw [map_smul, map_smul, hu.2]⟩) hx
    rintro _ ⟨p, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [(hcl_e p.1.1 p.1.2).1]
      exact L.smul_mem _
        ⟨_, by rw [show Gc = _ from hGc]; exact Submodule.subset_span ⟨p, rfl⟩, rfl⟩
    · rw [(hcl_e p.1.1 p.1.2).1, map_smul, (hcl_e p.1.1 p.1.2).2, smul_smul,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hRpos.ne'), one_smul]
  have hLK : ∀ y ∈ L, Matrix.toEuclideanLin Mᴴ y ∈ Gf ∧
      Matrix.toEuclideanLin M (Matrix.toEuclideanLin Mᴴ y) = y := by
    rintro _ ⟨y, hy, rfl⟩; rw [show Gc = _ from hGc] at hy
    refine Submodule.span_induction ?_ ⟨by simp, by simp⟩
      (fun u v _ _ hu hv ↦ ⟨by rw [map_add, map_add]; exact Gf.add_mem hu.1 hv.1,
        by rw [map_add, map_add, map_add, hu.2, hv.2]⟩)
      (fun c u _ hu ↦ ⟨by rw [map_smul, map_smul]; exact Gf.smul_mem c hu.1,
        by rw [map_smul, map_smul, map_smul, hu.2]⟩) hy
    rintro _ ⟨p, rfl⟩
    refine ⟨?_, ?_⟩
    · change Matrix.toEuclideanLin Mᴴ (physicalStateProduct _ Ω) ∈ Gf
      rw [(hcl_e p.1.1 p.1.2).2]
      exact Gf.smul_mem _ (by rw [show Gf = _ from hGf]; exact Submodule.subset_span ⟨p, rfl⟩)
    · change Matrix.toEuclideanLin M (Matrix.toEuclideanLin Mᴴ (physicalStateProduct _ Ω)) = _
      rw [(hcl_e p.1.1 p.1.2).2, map_smul, (hcl_e p.1.1 p.1.2).1, smul_smul,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hRpos.ne'), one_smul]; rfl
  have hmapF : Submodule.map (Matrix.toEuclideanLin M) Gf = L :=
    le_antisymm (Submodule.map_le_iff_le_comap.mpr fun x hx ↦ (hKL x hx).1)
      fun y hy ↦ ⟨Matrix.toEuclideanLin Mᴴ y, (hLK y hy).1, (hLK y hy).2⟩
  have hmapB : Submodule.map (Matrix.toEuclideanLin Mᴴ) L = Gf :=
    le_antisymm (Submodule.map_le_iff_le_comap.mpr fun y hy ↦ (hLK y hy).1)
      fun x hx ↦ ⟨Matrix.toEuclideanLin M x, (hKL x hx).1, (hKL x hx).2⟩
  obtain ⟨hprojF, hprojB⟩ := twoSided_projector_conj_of_mutual_isometry M Gf L hKL hLK
  rw [toMatrix_starProjection_map_physicalStateProductRight Gc Ω hω] at hprojF hprojB
  let eGL : Gf ≃ₗᵢ[ℂ] L :=
    { toFun := fun x ↦ ⟨Matrix.toEuclideanLin M x.val, (hKL x.val x.2).1⟩
      invFun := fun y ↦ ⟨Matrix.toEuclideanLin Mᴴ y.val, (hLK y.val y.2).1⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _)
      left_inv := fun x ↦ Subtype.ext (hKL x.val x.2).2
      right_inv := fun y ↦ Subtype.ext (hLK y.val y.2).2
      norm_map' := fun x ↦ by
        have hsq : ‖Matrix.toEuclideanLin M x.val‖ ^ 2 = ‖x.val‖ ^ 2 := by
          rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
            InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), ← LinearMap.adjoint_inner_left,
            ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, (hKL x.val x.2).2]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  let J := (physicalStateProductRightIsometry (ι := TorusVertex w h → Fin dX) Ω hω).comp
    Gc.subtypeₗᵢ
  have hJ : LinearMap.range J.toLinearMap = L := by
    ext z; exact ⟨fun ⟨⟨y, hy⟩, hz⟩ ↦ ⟨y, hy, hz⟩, fun ⟨y, hy, hz⟩ ↦ ⟨⟨y, hy⟩, hz⟩⟩
  let Φ : Gf ≃ₗᵢ[ℂ] Gc := (eGL.trans (LinearIsometryEquiv.ofEq _ _ hJ.symm)).trans J.equivRange.symm
  have hnormM : ‖M‖ ≤ 1 :=
    l2_opNorm_le_one_of_mulVec_bound M (norm_reindex_mulVec_gs _ _ M0 hMn)
  have hnormMh : ‖Mᴴ‖ ≤ 1 :=
    l2_opNorm_le_one_of_mulVec_bound Mᴴ (by
      simpa only [M, Matrix.conjTranspose_reindex] using norm_reindex_mulVec_gs _ _ M0ᴴ hMhn)
  refine ⟨B, ι, Uloc, hnormM, hnormMh, hω, hmapF, hmapB, hprojF, hprojB, hdimf.trans hdimc.symm,
    hdimf, Φ, fun x ↦ ?_, fun y ↦ ?_⟩
  · exact (congrArg Subtype.val (LinearIsometryEquiv.apply_symm_apply J.equivRange
      (LinearIsometryEquiv.ofEq _ _ hJ.symm (eGL x)))).symm
  · rfl

/-- **Canonical plaquette-projector parent ground-space specialization for arbitrary unitary
semi-regular `Θ`-weighted PEPS (`w, h ≥ 2`):** instantiates
`exists_semiRegularTwoByTwoRenormalization_parentGroundSpace` with the canonical orthogonal
plaquette-projector Hamiltonians `torusLabelledPlaquetteProjector`. Source: SCP10, §§5.2, 7. -/
theorem exists_semiRegularTwoByTwoRenormalization_plaquetteProjectorGroundSpace
    (U : G →* Matrix X X ℂ) (hU : ∀ g, U g ∈ Matrix.unitaryGroup X ℂ)
    (hSemi : Representation.IsSemiRegular (Matrix.toLinAlgEquiv'.toMonoidHom.comp U))
    (eX : (X × X × X × X) ≃ Fin (Fintype.card X ^ 4)) :
    let dX := Fintype.card X ^ 4
    let aX : X → X → X → X → Fin dX → ℂ := fun t r b l i ↦
      thetaWeightedAveragingSite U t r b l (eX.symm i)
    let Hf := (ManyBody.Interaction.ofPlace (X := fun _ : TorusVertex (w * 2) (h * 2) ↦ Fin dX)
      torusLabelledPlaquetteRegion (torusLabelledPlaquetteProjector aX)).hamiltonian
    let Hc := (ManyBody.Interaction.ofPlace (X := fun _ : TorusVertex w h ↦ Fin dX)
      torusLabelledPlaquetteRegion (torusLabelledPlaquetteProjector aX)).hamiltonian
    let Gf := (Matrix.toEuclideanLin Hf).ker; let Gc := (Matrix.toEuclideanLin Hc).ker
    ∃ (B : Matrix (G × G) (X × X) ℂ) (ι : (Fin 4 → G) ↪ (Fin 3 → Fin (Fintype.card G ^ 4)))
      (Uloc : Matrix.unitaryGroup (Fin 4 → Fin (Fintype.card G ^ 4)) ℂ),
      let ef := Equiv.piCongrRight fun _ : TorusVertex (w * 2) (h * 2) ↦ eX
      let ec := Equiv.piCongrRight fun _ : TorusVertex w h ↦ eX
      let M := Matrix.reindex (ec.prodCongr (Equiv.refl _)) ef
        (semiRegularTwoByTwoRenormMatrix w h B Uloc)
      let Ω := twoByTwoEmbeddedBellState (width := w) (height := h) ι
      let projF := Matrix.toEuclideanLin.symm Gf.starProjection.toLinearMap
      let projC := Matrix.toEuclideanLin.symm Gc.starProjection.toLinearMap
      ‖M‖ ≤ 1 ∧ ‖Mᴴ‖ ≤ 1 ∧ ‖Ω‖ = 1 ∧
        Submodule.map (Matrix.toEuclideanLin M) Gf =
          Submodule.map (physicalStateProductRight Ω) Gc ∧
        M * projF * Mᴴ =
          Matrix.kroneckerMap (· * ·) projC (Matrix.vecMulVec Ω.ofLp (star Ω.ofLp)) ∧
        Mᴴ * Matrix.kroneckerMap (· * ·) projC (Matrix.vecMulVec Ω.ofLp (star Ω.ofLp)) * M =
          projF ∧
        Module.finrank ℂ Gf = Nat.card (CommutingPairConjugacyClass G) := by
  obtain ⟨B, ι, Uloc, hMn, hMhn, hω, hmapF, _, hprojF, hprojB, _, hdimf, _⟩ :=
    exists_semiRegularTwoByTwoRenormalization_parentGroundSpace (w := w) (h := h) U hU hSemi eX
      (torusLabelledPlaquetteProjector _) (fun _ ↦ isTorusLabelledPlaquetteParent_projector _ _)
      (torusLabelledPlaquetteProjector _) (fun _ ↦ isTorusLabelledPlaquetteParent_projector _ _)
  exact ⟨B, ι, Uloc, hMn, hMhn, hω, hmapF, hprojF, hprojB, hdimf⟩

end SemiRegularParentGroundSpace

/-! ### Non-abelian minimal semi-regular RG dichotomy capstone -/

/-- **Non-abelian minimal semi-regular dichotomy (SCP10, Observation 6.6 footnote & §7):**
for every non-abelian finite group `G`, the minimal (multiplicity-one) unitary semi-regular
representation `U = ⨁_i D^i` on `X = Σ i, Fin (d i)` has dimension `0 < |X| < |G|`, is faithful
and semi-regular, and satisfies BOTH:
1. *(Virtual fixed-point no-go):* `ρ ⊗ ρ` is **not** isomorphic to `ρ ⊗ 𝟙_m` for any `m : ℕ`;
2. *(All-period exact constant-depth local `2 × 2` RG):* for every coarse period pair `w, h ≥ 1`,
   the `Θ`-weighted PEPS admits the exact 3-layer constant-depth local `2 × 2` renormalization
   `M = (L_cᴴ ⊗ I_anc) * M_reg * L_f` with `‖M v‖ ≤ ‖v‖`, unit Bell ancilla `Ω`, and exact scale
   `(√|G|)^{3 w h}` on every closure `(g, h')` and arbitrary coherent superposition.

Source: SCP10, Observation 6.6 footnote (`paper_v3.tex`, lines 1904–1908) and
§7 (lines 2938–3019). -/
theorem exists_nonAbelian_minimalSemiRegular_rgDichotomy (G : Type*) [Group G] [Fintype G]
    [DecidableEq G] (hnoncomm : ¬∀ a b : G, a * b = b * a) :
    ∃ (K : ℕ) (d : Fin K → ℕ) (D : ∀ i, G →* Matrix (Fin (d i)) (Fin (d i)) ℂ),
      let X := Σ i, Fin (d i)
      let U := blockMatrixRepresentation d D
      let ρ : Representation ℂ G (X → ℂ) := Matrix.toLinAlgEquiv'.toMonoidHom.comp U
      (∀ i, 0 < d i) ∧ (∀ g, U g ∈ Matrix.unitaryGroup X ℂ) ∧ ρ.IsSemiRegular ∧
      Function.Injective ρ ∧ 0 < Module.finrank ℂ (X → ℂ) ∧
      Module.finrank ℂ (X → ℂ) < Fintype.card G ∧
      (∀ m : ℕ, ¬ Nonempty ((ρ.tprod ρ).Equiv
        (ρ.tprod (Representation.trivial ℂ G (Fin m → ℂ))))) ∧
      ∀ (w h : ℕ) [NeZero w] [NeZero h],
        let ψf := fun g h' ↦ WithLp.toLp 2 (torusGClosure (width := w * 2) (height := h * 2) U
          (thetaWeightedAveragingSite U) g h')
        let ψc := fun g h' ↦ WithLp.toLp 2 (torusGClosure (width := w) (height := h) U
          (thetaWeightedAveragingSite U) g h')
        let R := Real.sqrt (Fintype.card G : ℝ) ^ (3 * (w * h))
        ∃ (B : Matrix (G × G) (X × X) ℂ)
          (ι : (Fin 4 → G) ↪ (Fin 3 → Fin (Fintype.card G ^ 4)))
          (Uloc : Matrix.unitaryGroup (Fin 4 → Fin (Fintype.card G ^ 4)) ℂ),
          let M := semiRegularTwoByTwoRenormMatrix w h B Uloc
          let Ω := twoByTwoEmbeddedBellState (width := w) (height := h) ι
          (∀ v : EuclideanSpace ℂ (TorusVertex (w * 2) (h * 2) → X × X × X × X),
              ‖WithLp.toLp 2 (M *ᵥ v.ofLp)‖ ≤ ‖v‖) ∧ ‖Ω‖ = 1 ∧
            ∀ g h', ψf g h' ≠ 0 ∧ ψc g h' ≠ 0 ∧
              WithLp.toLp 2 (M *ᵥ (ψf g h').ofLp) = (R : ℂ) • physicalStateProduct (ψc g h') Ω ∧
              WithLp.toLp 2 (Mᴴ *ᵥ (physicalStateProduct (ψc g h') Ω).ofLp) =
                (R : ℂ)⁻¹ • ψf g h' := by
  obtain ⟨K, d, D, hd, hUunit, hSemi, hinj, hpos, hlt, hNoSplit⟩ :=
    not_tensorSelf_equiv_tensorTrivial_minimalSemiRegular_of_not_comm (G := G) hnoncomm
  refine ⟨K, d, D, hd, hUunit, hSemi, hinj, hpos, hlt, hNoSplit, fun w h _ _ ↦ ?_⟩
  obtain ⟨B, ι, Uloc, hMn, _, hω, hcl, _, _⟩ :=
    exists_semiRegularTwoByTwoRenormalization_torus (w := w) (h := h)
      (blockMatrixRepresentation d D) hUunit hSemi
  exact ⟨B, ι, Uloc, hMn, hω, fun g h' ↦
    ⟨(hcl g h').1, (hcl g h').2.1, (hcl g h').2.2.1, (hcl g h').2.2.2.1⟩⟩

end TNLean.PEPS
