/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.PEPS.Injectivity.TorusCharge.TorusChargeFluxBraidExperiment
import TNLean.PEPS.Injectivity.SemiRegular.TorusSemiRegularEquivalence
import TNLean.PEPS.Injectivity.SemiRegular.TorusSemiRegularStateNorm
import TNLean.PEPS.Injectivity.SemiRegular.SemiRegularMatrixBlocks
import TNLean.PEPS.Injectivity.SemiRegular.SemiRegularRegularComparison
import TNLean.PEPS.Injectivity.Multiplicity.GraphInsertedBondState
import TNLean.PEPS.Injectivity.Multiplicity.TorusThetaBondState
import TNLean.PEPS.Injectivity.GInjective.TorusIncidentGInjectivity
import TNLean.PEPS.Injectivity.GInjective.GIsometricSupportCoordinates

/-!
# Semi-regular closed-torus charge–flux braiding protocol

Lifts the closed-torus charge–flux braid experiment from regular `G`-isometric tensors to general
unitary semi-regular representations `U` (positive multiplicities `m_i > 0`) with weight `Θ`.
Source: SCP10, arXiv:1001.3807, §§6.6 & 7 (`paper_v3.tex`, lines 2560–2615, 2938–3019).

**Scope restriction (torus periods and fourth-root weighting):** Constructed for `width ≥ 5`,
`height ≥ 4` on `Θ`-weighted semi-regular states; see
`docs/paper-gaps/rmp_peps_quantum_double_g_isometry.tex`.
-/
noncomputable section
open scoped BigOperators Matrix Kronecker Matrix.Norms.L2Operator ComplexOrder
open ManyBody (Edge)
namespace TNLean.PEPS
/-! ## Operator transport through bond maps and `torusSemiRegularBondMap` -/
section OperatorTransport

private theorem dot_re_eq_normSq_sr {α : Type*} [Fintype α] (φ : α → ℂ) :
    (star φ ⬝ᵥ φ).re = ‖WithLp.toLp 2 φ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp only [dotProduct, Pi.star_apply, Complex.re_sum,
    RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Pull back a physical operator along a bond map `V` by `Vᴴ * O * V`. Source: SCP10, §7. -/
def bondConjugate {α β : Type*} [Fintype β] (V : Matrix β α ℂ) (O : Matrix β β ℂ) :
    Matrix α α ℂ := Vᴴ * O * V

/-- Conjugation preserves all matrix elements with respect to the bond map `V`. -/
theorem bondConjugate_dotProduct {α β : Type*} [Fintype α] [Fintype β]
    (V : Matrix β α ℂ) (O : Matrix β β ℂ) (ψ φ : α → ℂ) :
    star ψ ⬝ᵥ (bondConjugate V O *ᵥ φ) = star (V *ᵥ ψ) ⬝ᵥ (O *ᵥ (V *ᵥ φ)) := by
  rw [bondConjugate, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.star_dotProduct_mulVec, Matrix.conjTranspose_conjTranspose]

/-- Conjugating a complete binary positive measurement by a partial isometry yields a complete
binary POVM `{Vᴴ E₁ V, 1 - Vᴴ E₁ V}` on the source space. Source: SCP10, §7. -/
theorem bondConjugate_binaryEffect_posSemidef {α β γ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {V : Matrix β α ℂ} {J : Matrix α γ ℂ} (hJ : J.IsIsometry) (hgram : Vᴴ * V = J * Jᴴ)
    {E₁ E₀ : Matrix β β ℂ} (hE₁ : E₁.PosSemidef) (hE₀ : E₀.PosSemidef)
    (hsum : E₁ + E₀ = 1) :
    (bondConjugate V E₁).PosSemidef ∧ (1 - bondConjugate V E₁).PosSemidef := by
  have hpsd {E : Matrix β β ℂ} (hE : E.PosSemidef) : (bondConjugate V E).PosSemidef := by
    simpa only [bondConjugate, Matrix.mul_assoc] using hE.conjTranspose_mul_mul_same V
  have hJJ : (J * Jᴴ) * (J * Jᴴ) = J * Jᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, hJ, Matrix.one_mul]
  have hcomp : (1 - J * Jᴴ).PosSemidef :=
    (show 1 - J * Jᴴ = (1 - J * Jᴴ)ᴴ * (1 - J * Jᴴ) by
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
        Matrix.mul_one, hJJ, sub_self, sub_zero]) ▸ Matrix.posSemidef_conjTranspose_mul_self _
  have hadd : bondConjugate V E₁ + bondConjugate V E₀ = J * Jᴴ := by
    simp only [bondConjugate, ← Matrix.add_mul, ← Matrix.mul_add, hsum, Matrix.mul_one, hgram]
  exact ⟨hpsd hE₁, (show 1 - bondConjugate V E₁ = (1 - J * Jᴴ) + bondConjugate V E₀ by
    rw [← hadd]; abel) ▸ hcomp.add (hpsd hE₀)⟩

private theorem l2_opNorm_le_one_of_isIsometry {α γ : Type*} [Fintype α] [Fintype γ]
    [DecidableEq γ] {J : Matrix α γ ℂ} (hJ : J.IsIsometry) : ‖J‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]; refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hre := congrArg Complex.re (show star (J *ᵥ x.ofLp) ⬝ᵥ (J *ᵥ x.ofLp) =
      star x.ofLp ⬝ᵥ x.ofLp by
    rw [Matrix.star_dotProduct_mulVec, Matrix.mulVec_mulVec, hJ, Matrix.one_mulVec])
  rw [dot_re_eq_normSq_sr, dot_re_eq_normSq_sr, WithLp.toLp_ofLp] at hre; exact hre.le

/-- Operator properties preserved by conjugation along a partial isometry `V` (`Vᴴ V = J Jᴴ`,
`J` isometric): Hermiticity, positivity, `L²` norm contraction, unitary contraction, and
pushforward projection preservation for isometries. Source: SCP10, §7, lines 2977–3019. -/
theorem bondConjugate_partialIsometry_props {α β γ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ] {V : Matrix β α ℂ}
    {J : Matrix α γ ℂ} (hJ : J.IsIsometry) (hgram : Vᴴ * V = J * Jᴴ) :
    (∀ O : Matrix β β ℂ, O.IsHermitian → (bondConjugate V O).IsHermitian) ∧
    (∀ O : Matrix β β ℂ, O.PosSemidef → (bondConjugate V O).PosSemidef) ∧
    (∀ O : Matrix β β ℂ, ‖bondConjugate V O‖ ≤ ‖O‖) ∧
    (∀ U ∈ Matrix.unitaryGroup β ℂ, ‖bondConjugate V U‖ ≤ 1) ∧
    (V.IsIsometry → ∀ P : Matrix α α ℂ, P * P = P →
      (V * P * Vᴴ) * (V * P * Vᴴ) = V * P * Vᴴ) := by
  have hV : ‖V‖ ≤ 1 := by
    have hJ1 := l2_opNorm_le_one_of_isIsometry hJ
    have hsq : ‖V‖ ^ 2 ≤ 1 := by
      rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, hgram]
      calc ‖J * Jᴴ‖ ≤ ‖J‖ * ‖Jᴴ‖ := Matrix.l2_opNorm_mul _ _
        _ = ‖J‖ * ‖J‖ := by rw [Matrix.l2_opNorm_conjTranspose]
        _ ≤ 1 := by nlinarith [norm_nonneg J]
    nlinarith [norm_nonneg V]
  have hnorm (O : Matrix β β ℂ) : ‖bondConjugate V O‖ ≤ ‖O‖ :=
    calc ‖bondConjugate V O‖ ≤ ‖Vᴴ * O‖ * ‖V‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖Vᴴ‖ * ‖O‖) * ‖V‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ = (‖V‖ * ‖O‖) * ‖V‖ := by rw [Matrix.l2_opNorm_conjTranspose]
      _ ≤ (1 * ‖O‖) * 1 := mul_le_mul (mul_le_mul_of_nonneg_right hV (norm_nonneg _)) hV
          (norm_nonneg _) (by positivity)
      _ = ‖O‖ := by ring
  refine ⟨fun O hO => by simp only [Matrix.IsHermitian, bondConjugate, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, hO.eq],
    fun O hO => by simpa only [bondConjugate, Matrix.mul_assoc] using
      hO.conjTranspose_mul_mul_same V,
    hnorm, fun U hU => (hnorm U).trans (l2_opNorm_le_one_of_isIsometry
      (Matrix.mem_unitaryGroup_iff'.mp hU)), fun hViso P hP => by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Vᴴ V, hViso, Matrix.one_mul, ← Matrix.mul_assoc P P, hP]⟩

private theorem reindex_mul {α β γ α' β' γ' : Type*} [Fintype β] [Fintype β']
    (e₁ : α ≃ α') (e₂ : β ≃ β') (e₃ : γ ≃ γ')
    (A : Matrix α β ℂ) (B : Matrix β γ ℂ) :
    Matrix.reindex e₁ e₃ (A * B) = Matrix.reindex e₁ e₂ A * Matrix.reindex e₂ e₃ B := by
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

private theorem piKronecker_gram {E α β γ : Type*} [Fintype E] [DecidableEq E] [Fintype β]
    [Fintype γ] {F : Matrix β α ℂ} {J : Matrix α γ ℂ} (h : Fᴴ * F = J * Jᴴ) :
    (Matrix.piKronecker (fun _ : E => F))ᴴ * Matrix.piKronecker (fun _ : E => F) =
      Matrix.piKronecker (fun _ : E => J) * (Matrix.piKronecker (fun _ : E => J))ᴴ := by
  rw [Matrix.conjTranspose_piKronecker, Matrix.conjTranspose_piKronecker, Matrix.piKronecker_mul,
    Matrix.piKronecker_mul]; exact congrArg Matrix.piKronecker (funext fun _ => h)

private theorem physicalProductMatrix_eq_piKronecker {E α β : Type*} [Fintype E]
    (M : Matrix β α ℂ) : physicalProductMatrix E M = Matrix.piKronecker (fun _ : E => M) :=
  Matrix.ext fun _ _ => rfl

private theorem physicalProductMap_comp_apply {E α β γ : Type*} [Fintype E] [DecidableEq E]
    [Fintype α] [Fintype β] (M₁ : Matrix γ β ℂ) (M₂ : Matrix β α ℂ)
    (ξ : (E → α) → ℂ) :
    physicalProductMap E M₁ (physicalProductMap E M₂ ξ) =
      Matrix.piKronecker (fun _ : E => M₁ * M₂) *ᵥ ξ := by
  rw [physicalProductMap, physicalProductMap, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
    Matrix.mulVec_mulVec, physicalProductMatrix_mul, physicalProductMatrix_eq_piKronecker]

/-- Sitewise Kronecker conjugation along partial isometries agrees on their matching-sector
support with exact regional conjugation on `S`. Source: SCP10, Section 7, lines 2977–3019. -/
theorem bondConjugate_piKronecker_place_mulVec_of_mem_range {Site : Type*} [Fintype Site]
    [DecidableEq Site] {X Y Z : Site → Type*} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
    [∀ v, Fintype (Z v)] [∀ v, DecidableEq (X v)] [∀ v, DecidableEq (Y v)]
    [∀ v, DecidableEq (Z v)] (S : Finset Site) (m : (v : Site) → Matrix (Y v) (X v) ℂ)
    (J : (v : Site) → Matrix (X v) (Z v) ℂ) (hJ : ∀ v ∉ S, (J v).IsIsometry)
    (hgram : ∀ v ∉ S, (m v)ᴴ * m v = J v * (J v)ᴴ)
    (B : Matrix (ManyBody.RegionConfig Y S) (ManyBody.RegionConfig Y S) ℂ)
    {ψ : ManyBody.Config X → ℂ}
    (hψ : ψ ∈ LinearMap.range (Matrix.piKronecker J).mulVecLin) :
    bondConjugate (Matrix.piKronecker m) (ManyBody.place S B) *ᵥ ψ =
      ManyBody.place S (bondConjugate (Matrix.piKronecker (ι := fun w : {v // v ∈ S} => Y w.val)
        (κ := fun w => X w.val) (fun w => m w.val)) B) *ᵥ ψ := by
  obtain ⟨φ, rfl⟩ := hψ; simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
  let eX := ManyBody.cutEquiv X S; let eY := ManyBody.cutEquiv Y S; let eZ := ManyBody.cutEquiv Z S
  refine congrArg (· *ᵥ φ) ((Matrix.reindex eX eZ).injective ?_)
  let mOut := Matrix.piKronecker (ι := fun w : {v // v ∉ S} => Y w.val) (κ := fun w => X w.val)
    (fun w => m w.val)
  let JOut := Matrix.piKronecker (ι := fun w : {v // v ∉ S} => X w.val) (κ := fun w => Z w.val)
    (fun w => J w.val)
  have hcompl : mOutᴴ * mOut * JOut = JOut := by
    rw [Matrix.conjTranspose_piKronecker, Matrix.piKronecker_mul, Matrix.piKronecker_mul]
    congr 1; funext ⟨w, hw⟩; rw [hgram w hw, Matrix.mul_assoc, hJ w hw, Matrix.mul_one]
  simp only [bondConjugate]
  rw [reindex_mul _ eX _, reindex_mul _ eX _, reindex_mul _ eY _, reindex_mul _ eY _,
    ← Matrix.conjTranspose_reindex, ManyBody.reindex_cutEquiv_piKronecker,
    ManyBody.reindex_cutEquiv_piKronecker,
    show Matrix.reindex eY eY (ManyBody.place S B) = _ from ManyBody.cutOperator_place B,
    show Matrix.reindex eX eX (ManyBody.place S _) = _ from ManyBody.cutOperator_place _,
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    hcompl]

/-- Sitewise Kronecker conjugation preserves exact regional locality globally whenever the sitewise
maps are isometries outside `S`. Source: SCP10, Section 7, lines 2977–3019. -/
theorem bondConjugate_piKronecker_place {Site : Type*} [Fintype Site] [DecidableEq Site]
    {X Y : Site → Type*} [∀ v, Finite (X v)] [∀ v, Fintype (Y v)] [∀ v, DecidableEq (X v)]
    [∀ v, DecidableEq (Y v)] (S : Finset Site) (m : (v : Site) → Matrix (Y v) (X v) ℂ)
    (hm : ∀ v ∉ S, (m v).IsIsometry)
    (B : Matrix (ManyBody.RegionConfig Y S) (ManyBody.RegionConfig Y S) ℂ) :
    bondConjugate (Matrix.piKronecker m) (ManyBody.place S B) =
      ManyBody.place S (bondConjugate (Matrix.piKronecker (ι := fun w : {v // v ∈ S} => Y w.val)
        (κ := fun w => X w.val) (fun w => m w.val)) B) := by
  let := fun v => Fintype.ofFinite (X v); ext x y
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using congrFun
    (bondConjugate_piKronecker_place_mulVec_of_mem_range S m (fun v => (1 : Matrix (X v) (X v) ℂ))
      (fun _ _ => by simp [Matrix.IsIsometry]) (fun v hv => (hm v hv).trans (by simp)) B
      (ψ := Pi.single y 1) ⟨Pi.single y 1, by simp [Matrix.piKronecker_one]⟩) x

/-- Regional operator transport through `torusSemiRegularBondMap d Q` and its isometric extension
`𝒯`: preserves norms, Hermiticity, positivity, projections, overlaps, locality (SCP10 §7). -/
theorem torusSemiRegularBondMap_conjugate_place {G I : Type*} [Group G] [Fintype G]
    [DecidableEq G] [Fintype I] [DecidableEq I] {width height : ℕ} [NeZero width] [NeZero height]
    (d : I → ℕ) (hd : ∀ i, 0 < d i) (Q : Matrix G (Σ i, Fin (d i) × Fin (d i)) ℂ)
    (hQ : Q.IsIsometry) (S : Finset (TorusVertex width height × Bool))
    (B : Matrix (ManyBody.RegionConfig
      (fun _ : TorusVertex width height × Bool => G × G) S) _ ℂ) :
    let TB := TorusVertex width height × Bool
    let F := bondCoordinateMatrix Q *
      fullMultiplicityBondMap (fun i => Fin (d i)) (fun i => Fin (d i))
    let V := Matrix.piKronecker (fun _ : TB => F); let O := ManyBody.place S B
    ‖bondConjugate V O‖ ≤ ‖O‖ ∧ (B.IsHermitian → (bondConjugate V O).IsHermitian) ∧
    (B.PosSemidef → (bondConjugate V O).PosSemidef) ∧
    (B ∈ Matrix.unitaryGroup _ ℂ → ‖bondConjugate V O‖ ≤ 1) ∧
    (∀ ψ φ, star (torusSemiRegularBondMap d Q ψ) ⬝ᵥ
        (O *ᵥ torusSemiRegularBondMap d Q φ) = star ψ ⬝ᵥ (bondConjugate V O *ᵥ φ)) ∧
    (∀ ψ ∈ LinearMap.range (physicalProductMap TB (blockBondInclusion (fun i => Fin (d i)))),
      bondConjugate V O *ᵥ ψ = ManyBody.place S
        (bondConjugate (Matrix.piKronecker (fun _ : {e // e ∈ S} => F)) B) *ᵥ ψ) ∧
    (∀ (T : Matrix ((Σ i, Fin (d i) × Fin (d i)) × (Σ i, Fin (d i) × Fin (d i)))
        ((Σ i, Fin (d i)) × (Σ i, Fin (d i))) ℂ), T.IsIsometry →
      let FT := bondCoordinateMatrix Q * T; let VT := Matrix.piKronecker (fun _ : TB => FT)
      let 𝒯 := physicalProductMap TB (bondCoordinateMatrix Q) ∘ₗ physicalProductMap TB T
      bondConjugate VT O =
        ManyBody.place S (bondConjugate (Matrix.piKronecker (fun _ : {e // e ∈ S} => FT)) B) ∧
      ‖bondConjugate VT O‖ ≤ ‖O‖ ∧
      (∀ P, P * P = P → (VT * P * VTᴴ) * (VT * P * VTᴴ) = VT * P * VTᴴ) ∧
      (∀ ψ φ, star (𝒯 ψ) ⬝ᵥ (O *ᵥ 𝒯 φ) =
        star ψ ⬝ᵥ (bondConjugate VT O *ᵥ φ))) := by
  let : ∀ i, Nonempty (Fin (d i)) := fun i => ⟨⟨0, hd i⟩⟩
  let TB := TorusVertex width height × Bool; let E := blockBondInclusion (fun i => Fin (d i))
  let F := bondCoordinateMatrix Q *
    fullMultiplicityBondMap (fun i => Fin (d i)) (fun i => Fin (d i))
  have hE : E.IsIsometry := blockBondInclusion_isIsometry _
  have hFgram : Fᴴ * F = E * Eᴴ := by
    simp only [F, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc _ (bondCoordinateMatrix Q), bondCoordinateMatrix_isIsometry Q hQ,
      Matrix.one_mul, fullMultiplicityBondMap_initialProjection]
  have hp := bondConjugate_partialIsometry_props
    (Matrix.IsIsometry.piKronecker (fun _ : TB => hE)) (piKronecker_gram hFgram)
  refine ⟨hp.2.2.1 _, fun h => hp.1 _ (ManyBody.isHermitian_place h),
    fun h => hp.2.1 _ (ManyBody.posSemidef_place h),
    fun h => hp.2.2.2.1 _ (ManyBody.place_mem_unitaryGroup h), fun _ _ => by
      simp only [torusSemiRegularBondMap, LinearMap.comp_apply, physicalProductMap_comp_apply,
        bondConjugate_dotProduct], fun ψ hψ => by
      rw [physicalProductMap, physicalProductMatrix_eq_piKronecker] at hψ
      exact bondConjugate_piKronecker_place_mulVec_of_mem_range S (fun _ => F) (fun _ => E)
        (fun _ _ => hE) (fun _ _ => hFgram) B hψ, fun T hT => ?_⟩
  have hFT : (bondCoordinateMatrix Q * T).IsIsometry := by
    rw [Matrix.IsIsometry, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ (bondCoordinateMatrix Q), bondCoordinateMatrix_isIsometry Q hQ,
      Matrix.one_mul, hT]
  have hVT := Matrix.IsIsometry.piKronecker (fun _ : TB => hFT)
  let ιT := TB → (Σ i, Fin (d i)) × (Σ i, Fin (d i))
  have hpT := bondConjugate_partialIsometry_props (J := (1 : Matrix ιT ιT ℂ))
    (by simp [Matrix.IsIsometry]) (hVT.trans (by simp))
  exact ⟨bondConjugate_piKronecker_place S _ (fun _ _ => hFT) B, hpT.2.2.1 _, hpT.2.2.2.2 hVT,
    fun _ _ => by simp only [LinearMap.comp_apply, physicalProductMap_comp_apply,
      bondConjugate_dotProduct]⟩

end OperatorTransport
/-! ## Arbitrary-multiplicity semi-regular bond transport on finite graphs -/
section SemiRegularBondTransport

variable {V : Type*} [Fintype V] [LinearOrder V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {G X : Type*} [Group G] [Fintype G] [DecidableEq G] [Fintype X] [DecidableEq X]

omit [Fintype V] [LinearOrder V] [DecidableRel Γ.Adj] [DecidableEq G] in
/-- In the unitary irreducible block decomposition of `U`, `Θ² U(g)` acts on each block `i` by
`√(dᵢ / mᵢ) • (Dᵢ(g) ⊗ I_{mᵢ})`. Source: SCP10, Section 7, lines 2962–3007. -/
theorem thetaMatrix_sq_mul_eq_blockDiagonal (U : G →* Matrix X X ℂ) {K : ℕ}
    (d m : Fin K → ℕ) (D : ∀ i, G →* Matrix (Fin (d i)) (Fin (d i)) ℂ)
    (Q : Matrix X (Σ i, Fin (d i) × Fin (m i)) ℂ)
    (hirr : ∀ i, Representation.IsIrreducible (Matrix.toLinAlgEquiv'.toMonoidHom.comp (D i)))
    (hQ : Q.IsIsometry) (hreg : ∀ g, U g = Q * blockMultiplicityRepresentation d m D g * Qᴴ)
    (hmult : ∀ i, Representation.characterMultiplicity (Matrix.toLinAlgEquiv'.toMonoidHom.comp U)
      (Representation.character (Matrix.toLinAlgEquiv'.toMonoidHom.comp (D i))) = (m i : ℂ))
    (g : G) :
    thetaMatrix U ^ 2 * U g =
      Q * Matrix.blockDiagonal' (fun i => (Real.sqrt ((d i : ℝ) / (m i : ℝ)) : ℂ) •
        (D i g ⊗ₖ (1 : Matrix (Fin (m i)) (Fin (m i)) ℂ))) * Qᴴ := by
  classical
  let ρ : Representation ℂ G (X → ℂ) := Matrix.toLinAlgEquiv'.toMonoidHom.comp U
  have hcol (i : Fin K) (a : Fin (d i)) (b : Fin (m i)) :
      (thetaMatrix U ^ 2) *ᵥ (Q.col ⟨i, (a, b)⟩) =
        (Real.sqrt ((d i : ℝ) / (m i : ℝ)) : ℂ) • (Q.col ⟨i, (a, b)⟩) := by
    let σ : Representation ℂ G (Fin (d i) → ℂ) :=
      Matrix.toLinAlgEquiv'.toMonoidHom.comp (D i)
    have : σ.IsIrreducible := hirr i
    let emb : (Fin (d i) → ℂ) →ₗ[ℂ] ((Σ j, Fin (d j) × Fin (m j)) → ℂ) :=
      { toFun := fun v x =>
          if h : x.1 = i then if h ▸ x.2.2 = b then v (h ▸ x.2.1) else 0 else 0
        map_add' := fun _ _ => funext fun x => by
          by_cases h : x.1 = i <;> [by_cases h2 : h ▸ x.2.2 = b <;> simp [h, h2]; simp [h]]
        map_smul' := fun _ _ => funext fun x => by
          by_cases h : x.1 = i <;> [by_cases h2 : h ▸ x.2.2 = b <;> simp [h, h2]; simp [h]] }
    have hf_inter (h : G) (v : Fin (d i) → ℂ) :
        (Matrix.mulVecLin Q ∘ₗ emb) (σ h v) = ρ h ((Matrix.mulVecLin Q ∘ₗ emb) v) := by
      change Q *ᵥ emb (D i h *ᵥ v) = U h *ᵥ (Q *ᵥ emb v)
      rw [Matrix.mulVec_mulVec, hreg h, Matrix.mul_assoc, Matrix.mul_assoc, hQ, Matrix.mul_one,
        ← Matrix.mulVec_mulVec]; congr 1; ext ⟨j, c, e⟩
      simp only [Matrix.mulVec, dotProduct, blockMultiplicityRepresentation, MonoidHom.coe_mk,
        OneHom.coe_mk, emb, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hji : j = i
      · subst j; rw [Fintype.sum_sigma, Finset.sum_eq_single i]
        · rw [Fintype.sum_prod_type]; simp only [Matrix.blockDiagonal'_apply_eq,
            Matrix.kronecker_apply, Matrix.one_apply, ↓reduceDIte]
          by_cases heb : e = b
          · subst e; simp only [↓reduceIte, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
              Finset.sum_ite_eq', Finset.mem_univ]
          · simp [heb]
        · exact fun k _ hki => Finset.sum_eq_zero fun _ _ => by
            rw [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hki), zero_mul]
        · simp only [Finset.mem_univ, not_true_eq_false, Matrix.blockDiagonal'_apply_eq,
            Matrix.kroneckerMap_apply, ↓reduceDIte, mul_ite, mul_zero, IsEmpty.forall_iff]
      · rw [dite_eq_right hji, Fintype.sum_sigma]
        refine (Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun _ _ => ?_).symm
        by_cases hkj : j = k
        · subst k; simp [hji]
        · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hkj, zero_mul]
    let F : Representation.IntertwiningMap σ ρ :=
      ⟨Matrix.mulVecLin Q ∘ₗ emb, fun h => LinearMap.ext fun v => hf_inter h v⟩
    have hFinj : Function.Injective F := fun v w hvw => by
      have h : Qᴴ *ᵥ (Q *ᵥ emb v) = Qᴴ *ᵥ (Q *ᵥ emb w) := congrArg (Qᴴ *ᵥ ·) hvw
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec, Matrix.one_mulVec] at h
      ext c; simpa [emb] using congrFun h ⟨i, (c, b)⟩
    let eS : σ.Equiv F.range.toRepresentation := Representation.Equiv.mk
      (LinearEquiv.ofInjective F.toLinearMap hFinj)
      fun h => LinearMap.ext fun v => Subtype.ext (hf_inter h v)
    have hSirr : F.range.toRepresentation.IsIrreducible := by
      rw [Representation.irreducible_iff_isSimpleModule_asModule] at this ⊢
      exact (LinearEquiv.ofBijective (Representation.IntertwiningMap.equivLinearMapAsModule _ _
        eS.toIntertwiningMap) eS.toLinearEquiv.bijective).isSimpleModule_iff.mp ‹_›
    have hsq := Representation.thetaOperator_sq_apply_of_mem ρ F.range ⟨Pi.single a 1, by
      change Q *ᵥ emb (Pi.single a 1) = Q.col ⟨i, (a, b)⟩
      rw [show emb (Pi.single a 1) = Pi.single ⟨i, (a, b)⟩ 1 from by
        ext ⟨j, c, e⟩; by_cases hji : j = i
        · subst j; by_cases heb : e = b <;> simp [emb, heb, Pi.single_apply]
        · simp [emb, hji], Matrix.mulVec_single_one]⟩
    have hchar := (Representation.char_iso eS).symm
    rw [show F.range.toRepresentation.character 1 = (d i : ℂ) by
      rw [hchar, Representation.char_one]; simp only [Module.finrank_fintype_fun_eq_card,
        Fintype.card_fin], hchar, hmult i] at hsq
    rw [show thetaMatrix U ^ 2 = LinearMap.toMatrix' (Representation.thetaOperator ρ ^ 2) by
      rw [pow_two, pow_two, thetaMatrix, ← LinearMap.toMatrix'_comp]; rfl,
      LinearMap.toMatrix'_mulVec, hsq]; simp only [Complex.natCast_re, Nat.cast_nonneg,
        Real.sqrt_div, Complex.ofReal_div]
  have hthetaQ : thetaMatrix U ^ 2 * Q = Q * Matrix.blockDiagonal' (fun i =>
      (Real.sqrt ((d i : ℝ) / (m i : ℝ)) : ℂ) •
        (1 : Matrix (Fin (d i) × Fin (m i)) (Fin (d i) × Fin (m i)) ℂ)) := by
    ext x ⟨i, a, b⟩; have h1 := congrFun (hcol i a b) x
    change ((thetaMatrix U ^ 2 * Q).col ⟨i, (a, b)⟩) x = _ at h1; rw [Matrix.col_apply] at h1
    rw [h1, Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single i]
    · simp only [Matrix.blockDiagonal'_apply_eq, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Pi.smul_apply, Matrix.col_apply]; ring
    · exact fun k _ hki => Finset.sum_eq_zero fun _ _ => by
        rw [Matrix.blockDiagonal'_apply_ne _ _ _ hki, mul_zero]
    · simp only [Finset.mem_univ, not_true_eq_false, Nat.cast_nonneg, Real.sqrt_div,
        Complex.ofReal_div, Matrix.blockDiagonal'_apply_eq, Matrix.smul_apply, smul_eq_mul,
        IsEmpty.forall_iff]
  rw [hreg g, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hthetaQ, Matrix.mul_assoc Q]
  congr 2; simp only [blockMultiplicityRepresentation, MonoidHom.coe_mk, OneHom.coe_mk,
    ← Matrix.blockDiagonal'_mul]; congr 1; funext i; rw [Matrix.smul_mul, Matrix.one_mul]

private theorem bondCoord_mult_incl_isIsometry {Y : Type*} [Fintype Y] {K : ℕ}
    (d μ : Fin K → ℕ) [∀ i, Nonempty (Fin (μ i))]
    (Q : Matrix Y (Σ i, Fin (d i) × Fin (μ i)) ℂ) (hQ : Q.IsIsometry) :
    (bondCoordinateMatrix Q * fullMultiplicityBondMap (fun i => Fin (d i)) (fun i => Fin (μ i)) *
      blockBondInclusion (fun i => Fin (d i))).IsIsometry := by
  classical
  have hE : (blockBondInclusion (fun i => Fin (d i))).IsIsometry := blockBondInclusion_isIsometry _
  rw [Matrix.IsIsometry]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc _ (bondCoordinateMatrix Q), bondCoordinateMatrix_isIsometry Q hQ,
    Matrix.one_mul, ← Matrix.mul_assoc _ (fullMultiplicityBondMap _ _),
    fullMultiplicityBondMap_initialProjection, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc (blockBondInclusion _)ᴴ, hE, Matrix.one_mul, hE]

omit [Fintype V] [LinearOrder V] [DecidableRel Γ.Adj] in
/-- Single-bond partial isometry `B = J_d * J_mᴴ` intertwining `Θ² U(g)` and `L_G(g)` for
unitary semi-regular `U` (graph- and period-independent). SCP10, Section 7, lines 2938–3019. -/
theorem exists_semiRegularSingleBondPartialIsometry (U : G →* Matrix X X ℂ)
    (hU : ∀ g, U g ∈ Matrix.unitaryGroup X ℂ)
    (hSemi : Representation.IsSemiRegular (Matrix.toLinAlgEquiv'.toMonoidHom.comp U)) :
    ∃ (K : ℕ) (d m : Fin K → ℕ) (J_m : Matrix (X × X) (Σ i, Fin (d i) × Fin (d i)) ℂ)
      (J_d : Matrix (G × G) (Σ i, Fin (d i) × Fin (d i)) ℂ)
      (x : G → (Σ i, Fin (d i) × Fin (d i)) → ℂ),
      (∀ i, 0 < d i) ∧ (∀ i, 0 < m i) ∧ J_m.IsIsometry ∧ J_d.IsIsometry ∧
      let B : Matrix (G × G) (X × X) ℂ := J_d * J_mᴴ
      Bᴴ * B = J_m * J_mᴴ ∧ B * Bᴴ = J_d * J_dᴴ ∧ B * J_m = J_d ∧ Bᴴ * J_d = J_m ∧
      (∀ g, J_m *ᵥ x g = fun a ↦ (thetaMatrix U ^ 2 * U g) a.1 a.2) ∧
      (∀ g, J_d *ᵥ x g = fun a ↦ leftRegularMatrix G g a.1 a.2) ∧
      (∀ g, B *ᵥ (fun a ↦ (thetaMatrix U ^ 2 * U g) a.1 a.2) =
        fun a ↦ leftRegularMatrix G g a.1 a.2) ∧
      (∀ g, Bᴴ *ᵥ (fun a ↦ leftRegularMatrix G g a.1 a.2) =
        fun a ↦ (thetaMatrix U ^ 2 * U g) a.1 a.2) := by
  classical
  obtain ⟨K, d, m, D, Q_U, hd, hm, hDunit, hirr, hcross, hQU, hUreg, hmult, _, hSemiBlock⟩ :=
    exists_minimalSemiRegular_matrix U hU hSemi
  obtain ⟨Q_reg, hQreg, _, hLreg⟩ :=
    exists_isometry_multiplicityRestored_leftRegular d D hDunit hirr hcross hSemiBlock
  let : ∀ i, Nonempty (Fin (d i)) := fun i => ⟨⟨0, hd i⟩⟩
  let : ∀ i, Nonempty (Fin (m i)) := fun i => ⟨⟨0, hm i⟩⟩
  let ν := fun i => Fin (d i); let μ := fun i => Fin (m i); let E := blockBondInclusion ν
  let J_m := bondCoordinateMatrix Q_U * fullMultiplicityBondMap ν μ * E
  let J_d := bondCoordinateMatrix Q_reg * fullMultiplicityBondMap ν ν * E
  have hJm := bondCoord_mult_incl_isIsometry d m Q_U hQU
  have hJd := bondCoord_mult_incl_isIsometry d d Q_reg hQreg
  let B : Matrix (G × G) (X × X) ℂ := J_d * J_mᴴ
  have hBm : B * J_m = J_d := by dsimp only [B]; rw [Matrix.mul_assoc, hJm, Matrix.mul_one]
  have hBd : Bᴴ * J_d = J_m := by
    simp only [B, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hJd, Matrix.mul_one]
  let x (g : G) : (Σ i, ν i × ν i) → ℂ :=
    fun c => (Real.sqrt (d c.1 : ℝ) : ℂ) * D c.1 g c.2.1 c.2.2
  have hJm_x (g : G) : J_m *ᵥ x g = fun a => (thetaMatrix U ^ 2 * U g) a.1 a.2 := by
    let α (i : Fin K) : ℂ := Real.sqrt ((d i : ℝ) / (m i : ℝ))
    have hsqrt (i : Fin K) :
        (Real.sqrt (d i : ℝ) : ℂ) = (Real.sqrt (m i : ℝ) : ℂ) * α i := by
      have hmpos : (0 : ℝ) < m i := Nat.cast_pos.mpr (hm i)
      rw [← Complex.ofReal_mul, ← Real.sqrt_mul hmpos.le, mul_div_cancel₀ _ hmpos.ne']
    have hM : fullMultiplicityBondMap ν μ *ᵥ (E *ᵥ x g) = fun r => Matrix.blockDiagonal'
        (fun i => α i • (D i g ⊗ₖ (1 : Matrix (μ i) (μ i) ℂ))) r.1 r.2 := by
      rw [show E *ᵥ x g = fun r => Matrix.blockDiagonal'
            (fun i => (Real.sqrt (m i : ℝ) : ℂ) • (α i • D i g)) r.1 r.2 by
        simpa only [E, x, smul_smul, ← hsqrt, Matrix.smul_apply, smul_eq_mul] using
          blockBondInclusion_mulVec ν (fun i => (Real.sqrt (d i : ℝ) : ℂ) • D i g)]
      simpa only [μ, Fintype.card_fin, Matrix.smul_kronecker] using
        fullMultiplicityBondMap_mulVec_sqrt_blockDiagonal ν μ (fun i => α i • D i g)
    rw [show J_m *ᵥ x g = bondCoordinateMatrix Q_U *ᵥ (fullMultiplicityBondMap ν μ *ᵥ
        (E *ᵥ x g)) by simp only [J_m, Matrix.mulVec_mulVec, Matrix.mul_assoc], hM,
      bondCoordinateMatrix_mulVec,
      thetaMatrix_sq_mul_eq_blockDiagonal U d m D Q_U hirr hQU hUreg hmult g]
  have hJd_x (g : G) : J_d *ᵥ x g = fun a => leftRegularMatrix G g a.1 a.2 := by
    rw [show J_d *ᵥ x g = bondCoordinateMatrix Q_reg *ᵥ (fullMultiplicityBondMap ν ν *ᵥ
        (E *ᵥ x g)) by simp only [J_d, Matrix.mulVec_mulVec, Matrix.mul_assoc],
      show fullMultiplicityBondMap ν ν *ᵥ (E *ᵥ x g) =
          fun r => multiplicityRestoredRepresentation d D g r.1 r.2 by
        rw [show E *ᵥ x g = _ from
          blockBondInclusion_mulVec ν (fun i => (Real.sqrt (d i : ℝ) : ℂ) • D i g)]
        simpa only [ν, Fintype.card_fin, multiplicityRestoredRepresentation, MonoidHom.coe_mk,
          OneHom.coe_mk] using fullMultiplicityBondMap_mulVec_sqrt_blockDiagonal ν ν (D · g),
      bondCoordinateMatrix_mulVec, ← hLreg g]
  refine ⟨K, d, m, J_m, J_d, x, hd, hm, hJm, hJd,
    by simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
       rw [← Matrix.mul_assoc J_dᴴ, hJd, Matrix.one_mul],
    by simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
       rw [← Matrix.mul_assoc J_mᴴ, hJm, Matrix.one_mul],
    hBm, hBd, hJm_x, hJd_x, fun g ↦ by rw [← hJm_x g, Matrix.mulVec_mulVec, hBm, hJd_x g],
    fun g ↦ by rw [← hJd_x g, Matrix.mulVec_mulVec, hBd, hJm_x g]⟩

/-- Arbitrary-multiplicity semi-regular bond transport on finite graphs: any unitary semi-regular
`U` determines a single-bond partial isometry `B = J_d * J_mᴴ` transporting every `Θ`-weighted
flux-inserted state to and from the regular averaging state (SCP10, §7, lines 2938–3019). -/
theorem exists_semiRegularGraphBondTransport (U : G →* Matrix X X ℂ)
    (hU : ∀ g, U g ∈ Matrix.unitaryGroup X ℂ)
    (hSemi : Representation.IsSemiRegular (Matrix.toLinAlgEquiv'.toMonoidHom.comp U)) :
    ∃ (K : ℕ) (d m : Fin K → ℕ) (J_m : Matrix (X × X) (Σ i, Fin (d i) × Fin (d i)) ℂ)
      (J_d : Matrix (G × G) (Σ i, Fin (d i) × Fin (d i)) ℂ),
      (∀ i, 0 < d i) ∧ (∀ i, 0 < m i) ∧ J_m.IsIsometry ∧ J_d.IsIsometry ∧
      let B : Matrix (G × G) (X × X) ℂ := J_d * J_mᴴ
      Bᴴ * B = J_m * J_mᴴ ∧ B * Bᴴ = J_d * J_dᴴ ∧
      (∀ u : Edge Γ → G,
        let Ψ_semi := graphBondRegrouping (Γ := Γ)
          (graphInsertedBondNetwork (fun e => U (u e)) (graphThetaWeightedAveragingSite U))
        let Ψ_reg := graphBondRegrouping (Γ := Γ) (graphInsertedBondNetwork
          (fun e => leftRegularMatrix G (u e)) (graphAveragingSite (leftRegularMatrix G)))
        Ψ_semi ∈ LinearMap.range (physicalProductMap (Edge Γ) J_m) ∧
        physicalProductMap (Edge Γ) B Ψ_semi = Ψ_reg ∧
        physicalProductMap (Edge Γ) Bᴴ Ψ_reg = Ψ_semi) ∧
      (∀ ψ φ, φ ∈ LinearMap.range (physicalProductMap (Edge Γ) J_m) →
        star (physicalProductMap (Edge Γ) B ψ) ⬝ᵥ physicalProductMap (Edge Γ) B φ =
          star ψ ⬝ᵥ φ) := by
  classical
  obtain ⟨K, d, m, J_m, J_d, xvec, hd, hm, hJm, hJd, hgram₁, hgram₂, hBm, hBd, hJm_act,
      hJd_act, _, _⟩ := exists_semiRegularSingleBondPartialIsometry U hU hSemi
  have hcomm (g : G) : Commute (thetaMatrix U) (U g) := by
    let alg := Matrix.toLinAlgEquiv' (n := X) (R := ℂ)
    have hc : Commute (thetaMatrix U) (alg.symm (alg (U g))) :=
      (Representation.thetaOperator_commute (alg.toMonoidHom.comp U) g).map alg.symm
    rwa [alg.symm_apply_apply] at hc
  refine ⟨K, d, m, J_m, J_d, hd, hm, hJm, hJd, hgram₁, hgram₂, fun u => ?_, fun ψ φ hφ =>
    physicalProductMap_dotProduct_of_initialProjection (J_d * J_mᴴ) J_m hJm hgram₁ ψ φ hφ⟩
  let w : (V → G) → ℂ := fun _ => (Fintype.card G : ℂ)⁻¹ ^ Fintype.card V
  let x_u : Edge Γ → (V → G) → (Σ i, Fin (d i) × Fin (d i)) → ℂ :=
    fun e q => xvec (q e.val.2 * u e * (q e.val.1)⁻¹)
  let χ_u : (Edge Γ → (Σ i, Fin (d i) × Fin (d i))) → ℂ :=
    fun β => ∑ q, w q * ∏ e, x_u e q (β e)
  intro Ψ_semi Ψ_reg
  have hmem : physicalProductMap (Edge Γ) J_m χ_u = Ψ_semi := by
    rw [show Ψ_semi = fun β => ∑ q, w q * ∏ e,
        (thetaMatrix U ^ 2 * U (q e.val.2 * u e * (q e.val.1)⁻¹)) (β e).1 (β e).2 from
      funext (graphInsertedBondNetwork_dressedAveragingSite_group U (thetaMatrix U) hcomm u)]
    exact physicalProductMap_sum_prod_eq J_m w x_u
      (fun e q a => (thetaMatrix U ^ 2 * U (q e.val.2 * u e * (q e.val.1)⁻¹)) a.1 a.2)
      fun _ _ => hJm_act _
  have hreg_eq : physicalProductMap (Edge Γ) J_d χ_u = Ψ_reg := by
    rw [show Ψ_reg = fun β => ∑ q, w q * ∏ e,
        leftRegularMatrix G (q e.val.2 * u e * (q e.val.1)⁻¹) (β e).1 (β e).2 from
      funext (graphInsertedBondNetwork_averagingSite_group (leftRegularMatrix G) u)]
    exact physicalProductMap_sum_prod_eq J_d w x_u
      (fun e q a => leftRegularMatrix G (q e.val.2 * u e * (q e.val.1)⁻¹) a.1 a.2)
      fun _ _ => hJd_act _
  refine ⟨⟨χ_u, hmem⟩, by rw [← hmem, ← hreg_eq, physicalProductMap_comp_apply, hBm,
      physicalProductMap, physicalProductMatrix_eq_piKronecker, Matrix.mulVecLin_apply],
    by rw [← hmem, ← hreg_eq, physicalProductMap_comp_apply, hBd,
      physicalProductMap, physicalProductMatrix_eq_piKronecker, Matrix.mulVecLin_apply]⟩

end SemiRegularBondTransport
/-! ## Torus bond coordinates, semi-regular braid protocol, and experiments -/
section SemiRegularBraidExperiment

variable {width height : ℕ} [NeZero width] [NeZero height] [Fact (4 < width)] [Fact (3 < height)]
private local instance : Fact (2 < height) := ⟨by have := Fact.out (p := 3 < height); omega⟩
private local instance : Fact (2 < width) := ⟨by have := Fact.out (p := 4 < width); omega⟩
private local instance : Fact (1 < height) := ⟨by have := Fact.out (p := 3 < height); omega⟩
private local instance : Fact (1 < width) := ⟨by have := Fact.out (p := 4 < width); omega⟩
local notation "TV" => TorusVertex width height
local notation "Γₜ" => torusGraph width height

/-- All torus edges incident to at least one vertex of `R`. -/
def regionIncidentEdges (R : Finset TV) : Finset (Edge Γₜ) :=
  Finset.univ.filter fun e => e.val.1 ∈ R ∨ e.val.2 ∈ R

/-- Regular physical dimension `|G|⁴` of the canonical four-leg averaging site. -/
abbrev torusRegPhysicalDim (G : Type*) [Fintype G] : ℕ := Fintype.card (G × G × G × G)

/-- The canonical regular four-leg averaging site with numbered physical alphabet `Fin (|G|⁴)`. -/
def regularNumberedAveragingSite (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    G → G → G → G → Fin (torusRegPhysicalDim G) → ℂ := fun t r b l s =>
  averagingSite (leftRegularMatrix G) t r b l ((Fintype.equivFin (G × G × G × G)).symm s)

/-- The numbered regular averaging site is `G`-isometric for the regular torus leg action. -/
theorem isGIsometric_regularNumberedAveragingSite (G : Type*) [Group G] [Fintype G]
    [DecidableEq G] :
    IsGIsometric (torusLegRep (leftRegularMatrix G)) (siteMap (regularNumberedAveragingSite G)) :=
  (isGIsometric_averagingSite (leftRegularMatrix G)).of_coordinateEquiv
    (Equiv.refl _) (Fintype.equivFin (G × G × G × G)).symm (fun _ _ => rfl) fun x => by
      ext s; simp [siteMap_apply, regularNumberedAveragingSite]

/-- Global physical coordinate bijection between numbered four-leg torus site spins and
head–tail bond pairs on `Edge Γₜ`. Source: SCP10, Section 7, lines 2977–3019. -/
def torusRegularBondEquiv (G : Type*) [Fintype G] :
    (TV → Fin (torusRegPhysicalDim G)) ≃ (Edge Γₜ → G × G) :=
  ((Equiv.piCongrRight fun v : TV =>
      (torusIncidentCoordinatesEquiv (width := width) (height := height) (G := G) v).trans
        (Fintype.equivFin (G × G × G × G))).symm).trans
    (graphSiteBondEndpointEquiv (Γ := Γₜ) (X := G))

/-- Reindexing the regular braid initial state to bond coordinates gives the regrouped
`graphAveragingSite` flux-string state. -/
theorem torusChargeBraidInitialState_regularNumbered_reindex
    {G : Type*} [Group G] [Fintype G] [DecidableEq G] (v : TV) (k : G) :
    (fun β => torusChargeBraidInitialState (width := width) (height := height)
      (regularNumberedAveragingSite G) v k ((torusRegularBondEquiv G).symm β)) =
      graphBondRegrouping (Γ := Γₜ) (graphInsertedBondNetwork (fun e => leftRegularMatrix G
        (torusSweptStringInitialOperators v k 1 e))
          (graphAveragingSite (leftRegularMatrix G))) := by
  classical
  funext β
  rw [torusChargeBraidInitialState, ← graphInsertedBondNetwork_leftRegular_eq_stateCoeff,
    graphBondRegrouping_apply]; unfold graphInsertedBondNetwork
  refine Finset.sum_congr rfl fun ζ _ => congrArg _ (Finset.prod_congr rfl fun w _ => ?_)
  let η := graphSiteBondEndpointEquiv.symm ζ w; let σ := graphSiteBondEndpointEquiv.symm β w
  change regularNumberedAveragingSite G (η (torusTopLeg w)) (η (torusRightLeg w))
    (η (torusDownLeg w)) (η (torusLeftLeg w))
    ((Fintype.equivFin _) (torusIncidentCoordinatesEquiv w σ)) =
    graphAveragingSite (leftRegularMatrix G) w η σ
  simp only [regularNumberedAveragingSite, Equiv.symm_apply_apply, averagingSite_apply,
    graphAveragingSite, torusLegMatrix_leftRegularMatrix_apply,
    torusIncidentCoordinatesEquiv_apply, torusIncidentCoordinates]
  congr 1; refine Finset.sum_congr rfl fun g _ => ?_
  have hf (f : IncidentEdge Γₜ w) : (if f.val.val.1 = w then leftRegularMatrix G g⁻¹ (η f) (σ f)
      else leftRegularMatrix G g (σ f) (η f)) = if σ f = g * η f then 1 else 0 := by
    by_cases hw : f.val.val.1 = w <;> simp only [hw, ↓reduceIte, leftRegularMatrix_apply]
    exact if_congr (by rw [eq_inv_mul_iff_mul_eq, eq_comm]) rfl rfl
  rw [Finset.prod_congr rfl fun f _ => hf f, Fintype.prod_boole]
  refine if_congr (by
    change torusIncidentCoordinatesEquiv w σ = g • torusIncidentCoordinatesEquiv w η ↔ _
    rw [← torusIncidentCoordinatesEquiv_smul, (torusIncidentCoordinatesEquiv w).injective.eq_iff,
      funext_iff]; simp only [Pi.smul_apply, smul_eq_mul]) rfl rfl

/-- Reindexing `ManyBody.place R M` to bond coordinates gives an operator strictly supported on
`regionIncidentEdges R`. Source: SCP10, Section 7. -/
theorem reindex_torusRegularBondEquiv_place_mem_supportedOperators
    {G : Type*} [Fintype G] [DecidableEq G] (R : Finset TV)
    (M : TorusRegionOp (width := width) (height := height) (torusRegPhysicalDim G) R) :
    Matrix.reindex (torusRegularBondEquiv G) (torusRegularBondEquiv G)
        (ManyBody.place (X := fun _ : TV => Fin (torusRegPhysicalDim G)) R M) ∈
      ManyBody.supportedOperators (fun _ : Edge Γₜ => G × G) (regionIncidentEdges R) := by
  have hsite_eq (σ τ : Edge Γₜ → G × G) (v : TV) :
      (torusRegularBondEquiv G).symm σ v = (torusRegularBondEquiv G).symm τ v ↔
        ∀ f : IncidentEdge Γₜ v,
          graphSiteBondEndpointEquiv.symm σ v f = graphSiteBondEndpointEquiv.symm τ v f := by
    change (Fintype.equivFin _) (torusIncidentCoordinatesEquiv v _) =
      (Fintype.equivFin _) (torusIncidentCoordinatesEquiv v _) ↔ _
    rw [(Fintype.equivFin _).injective.eq_iff, (torusIncidentCoordinatesEquiv v).injective.eq_iff,
      funext_iff]
  have hcoord {σ τ : Edge Γₜ → G × G} {v : TV} (f : IncidentEdge Γₜ v)
      (h : σ f.val = τ f.val) :
      graphSiteBondEndpointEquiv.symm σ v f = graphSiteBondEndpointEquiv.symm τ v f := by
    simp only [graphSiteBondEndpointEquiv, Equiv.coe_fn_symm_mk, h]
  have hR (a b : Edge Γₜ → G × G) (hab : ∀ e ∈ regionIncidentEdges R, a e = b e) :
      (fun v : {v // v ∈ R} => (torusRegularBondEquiv G).symm a v.val) =
        fun v : {v // v ∈ R} => (torusRegularBondEquiv G).symm b v.val :=
    funext fun v => (hsite_eq a b v.val).mpr fun f => hcoord f (hab f.val (by
      simp only [regionIncidentEdges, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases f.property with h | h <;> simp [h, v.property]))
  refine ⟨fun σ τ ⟨e, he, hne⟩ => ?_, fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
  · simp only [regionIncidentEdges, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at he
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, ManyBody.place_apply]
    refine ite_eq_right fun hall => hne (Prod.ext ?_ ?_)
    · have hne' : ¬ e.val.1 = e.val.2 := ne_of_lt e.property.1
      simpa only [graphSiteBondEndpointEquiv, Equiv.coe_fn_symm_mk, edgeRightIncident, hne',
        ↓reduceIte] using (hsite_eq σ τ e.val.2).mp (hall e.val.2 he.2) (edgeRightIncident e)
    · simpa only [graphSiteBondEndpointEquiv, Equiv.coe_fn_symm_mk, edgeLeftIncident,
        ↓reduceIte] using (hsite_eq σ τ e.val.1).mp (hall e.val.1 he.1) (edgeLeftIncident e)
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, ManyBody.place_apply]
    rw [hR σ σ' h1, hR τ τ' h2]; refine if_congr (forall₂_congr fun v _ => ?_) rfl rfl
    rw [hsite_eq σ τ v, hsite_eq σ' τ' v]; refine forall_congr' fun f => ?_
    by_cases hf : f.val ∈ regionIncidentEdges R
    · rw [hcoord f (h1 f.val hf), hcoord f (h2 f.val hf)]
    · exact iff_of_true (hcoord f (h3 f.val hf)) (hcoord f (h4 f.val hf))

/-- The fixed finite union of torus sites touched by the four chronological braid stages at `v`. -/
def torusChargeBraidSiteFootprint (v : TV) : Finset TV :=
  torusChargeBraidPairRegion v ∪ torusChargeBraidHorizontalRegion v false ∪
  torusPlaquetteRegion (v.1 - 1, v.2 - 1) ∪ torusPlaquetteRegion (v.1 - 1, v.2) ∪
  torusChargeBraidHorizontalRegion v true ∪ torusChargeFluxCrossingRegion v

/-- The fixed finite set of torus bonds incident to the braid site footprint at `v`. -/
def torusChargeBraidEdgeFootprint (v : TV) : Finset (Edge Γₜ) :=
  regionIncidentEdges (torusChargeBraidSiteFootprint v)

/-- Initial closed-torus flux-string state for an arbitrary unitary semi-regular representation
`U` with fourth-root weight `Θ`, expressed in bond coordinates. Source: SCP10, §§6.6 & 7. -/
def semiRegularTorusChargeBraidInitialState {G X : Type*} [Group G] [Fintype G] [DecidableEq G]
    [Fintype X] [DecidableEq X] (U : G →* Matrix X X ℂ) (v : TV) (k : G) :
    (Edge Γₜ → X × X) → ℂ :=
  graphBondRegrouping (Γ := Γₜ) (graphInsertedBondNetwork
    (fun e => U (torusSweptStringInitialOperators v k 1 e)) (graphThetaWeightedAveragingSite U))

/-- Chronological closed-torus charge–flux braid protocol on a semi-regular `G`-isometric torus:
single-bond partial-isometry transport `bondLift` paired with the local regular braid protocol
placed on the exact incident-bond footprints. Source: SCP10, §§6.6 & 7. -/
structure SemiRegularTorusChargeFluxBraidProtocol (G X : Type*)
    [Fintype G] [DecidableEq G] [Fintype X] [DecidableEq X] (v : TV) where
  bondLift : Matrix (G × G) (X × X) ℂ
  reg : TorusChargeFluxBraidProtocol (width := width) (height := height)
    (torusRegPhysicalDim G) v

namespace SemiRegularTorusChargeFluxBraidProtocol

variable {G X : Type*} [Fintype G] [DecidableEq G] [Fintype X] [DecidableEq X]
local notation "BR" => Edge Γₜ → G × G
local notation "BS" => Edge Γₜ → X × X
local notation "Prot" => SemiRegularTorusChargeFluxBraidProtocol G X

/-- Single-bond product transport `⨂_e bondLift` from semi-regular to regular bond coordinates. -/
def liftOp {v : TV} (P : Prot v) : Matrix BR BS ℂ :=
  Matrix.piKronecker fun _ : Edge Γₜ => P.bondLift
/-- Local preparation unitary transported to regular bond coordinates. -/
def prepOp {v : TV} (P : Prot v) : Matrix BR BR ℂ :=
  Matrix.reindex (torusRegularBondEquiv G) (torusRegularBondEquiv G) P.reg.prepOp
/-- Chronological four-step local forward charge-transport unitary in bond coordinates. -/
def fwdOp {v : TV} (P : Prot v) : Matrix BR BR ℂ :=
  Matrix.reindex (torusRegularBondEquiv G) (torusRegularBondEquiv G) P.reg.fwdOp
/-- Local correlated crossing unitary transported to regular bond coordinates. -/
def crossOp {v : TV} (P : Prot v) : Matrix BR BR ℂ :=
  Matrix.reindex (torusRegularBondEquiv G) (torusRegularBondEquiv G) P.reg.crossOp
/-- Local binary return-measurement projector (`true` = return) in regular bond coordinates. -/
def measOp {v : TV} (P : Prot v) (b : Bool) : Matrix BR BR ℂ :=
  Matrix.reindex (torusRegularBondEquiv G) (torusRegularBondEquiv G) (P.reg.measOp b)
/-- Full chronological braid unitary `U_fwdᴴ * U_cross * U_fwd * U_prep`. -/
def braidOp {v : TV} (P : Prot v) : Matrix BR BR ℂ :=
  (fwdOp P)ᴴ * crossOp P * fwdOp P * prepOp P
/-- Heisenberg return POVM effect pulled back onto the original semi-regular bond space. -/
def returnEffectOp {v : TV} (P : Prot v) : Matrix BS BS ℂ :=
  bondConjugate (liftOp P) ((braidOp P)ᴴ * measOp P true * braidOp P)
/-- Complementary Heisenberg rejection POVM effect `1 - returnEffectOp` on semi-regular bonds. -/
def rejectEffectOp {v : TV} (P : Prot v) : Matrix BS BS ℂ := 1 - returnEffectOp P

/-- Every stage of `SemiRegularTorusChargeFluxBraidProtocol` is strictly supported on its exact
incident-bond footprint, and the full Heisenberg return observable lies in
`ManyBody.supportedOperators _ (torusChargeBraidEdgeFootprint v)`. Source: SCP10, §§6.6 & 7. -/
theorem stage_mem_supportedOperators {v : TV} (P : Prot v) :
    let supp := ManyBody.supportedOperators (fun _ : Edge Γₜ => G × G)
    P.prepOp ∈ supp (regionIncidentEdges (torusChargeBraidPairRegion v)) ∧
    P.fwdOp ∈ supp (torusChargeBraidEdgeFootprint v) ∧
    P.crossOp ∈ supp (regionIncidentEdges (torusChargeFluxCrossingRegion v)) ∧
    (∀ b, P.measOp b ∈ supp (regionIncidentEdges (torusChargeBraidPairRegion v))) ∧
    P.braidOpᴴ * P.measOp true * P.braidOp ∈ supp (torusChargeBraidEdgeFootprint v) := by
  let eB := torusRegularBondEquiv (width := width) (height := height) G
  let S₀ := ManyBody.supportedOperators (fun _ : Edge Γₜ => G × G)
    (torusChargeBraidEdgeFootprint v)
  have hpl {R : Finset TV} (hR : R ⊆ torusChargeBraidSiteFootprint v) (K) :
      Matrix.reindex eB eB (ManyBody.place (X := fun _ : TV => Fin (torusRegPhysicalDim G)) R K) ∈
        S₀ :=
    ManyBody.supportedOperators_mono (fun _ he => by
      simp only [torusChargeBraidEdgeFootprint, regionIncidentEdges, Finset.mem_filter,
        Finset.mem_univ, true_and] at he ⊢; exact he.imp (fun h => hR h) (fun h => hR h))
      (reindex_torusRegularBondEquiv_place_mem_supportedOperators R K)
  have hU1 : torusChargeBraidPairRegion v ∪ torusChargeBraidHorizontalRegion v false ∪
      torusPlaquetteRegion (v.1 - 1, v.2 - 1) ∪ torusPlaquetteRegion (v.1 - 1, v.2) ∪
      torusChargeBraidHorizontalRegion v true ⊆ torusChargeBraidSiteFootprint v :=
    Finset.subset_union_left
  have hU2 := Finset.subset_union_left.trans hU1; have hU3 := Finset.subset_union_left.trans hU2
  have hU4 := Finset.subset_union_left.trans hU3
  have hfwd : P.fwdOp ∈ S₀ := by
    rw [fwdOp, TorusChargeFluxBraidProtocol.fwdOp, reindex_mul _ eB, reindex_mul _ eB,
      reindex_mul _ eB]
    exact mul_mem (mul_mem (mul_mem (hpl (Finset.subset_union_right.trans hU1) P.reg.h2)
      (hpl (Finset.subset_union_right.trans hU2) P.reg.v2))
      (hpl (Finset.subset_union_right.trans hU3) P.reg.v1))
      (hpl (Finset.subset_union_right.trans hU4) P.reg.h1)
  have hbraid : P.braidOp ∈ S₀ := mul_mem (mul_mem (mul_mem (star_mem hfwd)
    (hpl Finset.subset_union_right P.reg.cross)) hfwd)
    (hpl (Finset.subset_union_left.trans hU4) P.reg.prep)
  have hmeas_s : P.measOp true ∈ S₀ :=
    hpl (Finset.subset_union_left.trans hU4) (P.reg.meas true)
  refine ⟨reindex_torusRegularBondEquiv_place_mem_supportedOperators _ _, hfwd,
    reindex_torusRegularBondEquiv_place_mem_supportedOperators _ _,
    fun _ => reindex_torusRegularBondEquiv_place_mem_supportedOperators _ _, by
      simpa only [Matrix.star_eq_conjTranspose] using
        mul_mem (mul_mem (star_mem hbraid) hmeas_s) hbraid⟩

end SemiRegularTorusChargeFluxBraidProtocol
open SemiRegularTorusChargeFluxBraidProtocol

/-- Every central flux `k ∈ Z(G)` acts by a unimodular scalar on any unitary irreducible
representation, giving `‖χ(k)‖ = dim χ`. Source: SCP10, Section 6.6, lines 2597–2615. -/
theorem norm_character_eq_finrank_of_mem_center {G : Type*} [Group G]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (σ : Representation ℂ G H) [σ.IsIrreducible]
    (hσ : ∀ g, LinearMap.adjoint (σ g) = σ g⁻¹) {k : G} (hk : k ∈ Subgroup.center G) :
    ‖σ.character k‖ = (Module.finrank ℂ H : ℝ) := by
  let f : Representation.IntertwiningMap σ σ := ⟨σ k, fun g => LinearMap.ext fun x => by
    change (σ k * σ g) x = (σ g * σ k) x
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hk g]⟩
  obtain ⟨c, hc⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := σ)).2 f
  have h1 := (norm_character_div_finrank_sq_eq_one_iff σ hσ k).mpr ⟨c, by
    ext x; simpa [f, Algebra.algebraMap_eq_smul_one] using
      congrArg (fun g : Representation.IntertwiningMap σ σ => g.toLinearMap x) hc.symm⟩
  have hd : (0 : ℝ) < Module.finrank ℂ H :=
    Nat.cast_pos.mpr (Representation.finrank_pos_of_isIrreducible σ)
  rw [norm_div, Complex.norm_natCast, div_pow, div_eq_one_iff_eq (pow_ne_zero 2 hd.ne')] at h1
  nlinarith only [h1, norm_nonneg (σ.character k)]

private theorem reindex_mem_unitaryGroup {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) {U : Matrix α α ℂ}
    (hU : U ∈ Matrix.unitaryGroup α ℂ) :
    Matrix.reindex e e U ∈ Matrix.unitaryGroup β ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_reindex,
    ← reindex_mul _ e, ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp hU,
    Matrix.reindex_apply, Matrix.submatrix_one_equiv]

section MainBraidTheorems
variable {G X : Type*} [Group G] [Fintype G] [DecidableEq G] [Fintype X] [DecidableEq X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Complete chronological closed-torus charge–flux braid experiment for arbitrary unitary
semi-regular `U`: one fixed protocol (chosen before `k`) gives probability `‖χ(k)/dim χ‖²`
and a complete Heisenberg binary POVM locally supported on `torusChargeBraidEdgeFootprint v`
on every flux-string state. Source: SCP10, §§6.6 & 7, lines 2560–2615 and 2938–3019. -/
theorem exists_semiRegular_torusChargeFluxBraidExperiment
    (σ : Representation ℂ G H) [σ.IsIrreducible]
    (hσ : ∀ g, LinearMap.adjoint (σ g) = σ g⁻¹)
    (U : G →* Matrix X X ℂ) (hU : ∀ g, U g ∈ Matrix.unitaryGroup X ℂ)
    (hSemi : Representation.IsSemiRegular (Matrix.toLinAlgEquiv'.toMonoidHom.comp U))
    (v : TV) (p : G) : ∃ P : SemiRegularTorusChargeFluxBraidProtocol G X v,
      P.prepOp ∈ Matrix.unitaryGroup _ ℂ ∧ P.fwdOp ∈ Matrix.unitaryGroup _ ℂ ∧
      P.crossOp ∈ Matrix.unitaryGroup _ ℂ ∧ P.braidOp ∈ Matrix.unitaryGroup _ ℂ ∧
      (∀ b, (P.measOp b).IsHermitian ∧ (P.measOp b).PosSemidef) ∧
      (∀ b r, P.measOp b * P.measOp r = if b = r then P.measOp b else 0) ∧
      P.measOp true + P.measOp false = 1 ∧
      P.returnEffectOp.IsHermitian ∧ P.returnEffectOp.PosSemidef ∧
      P.rejectEffectOp.IsHermitian ∧ P.rejectEffectOp.PosSemidef ∧
      P.returnEffectOp + P.rejectEffectOp = 1 ∧
      (∃ E_loc : Matrix (ManyBody.RegionConfig (fun _ : Edge Γₜ => X × X)
          (torusChargeBraidEdgeFootprint v)) _ ℂ,
        ∀ k : G, P.returnEffectOp *ᵥ semiRegularTorusChargeBraidInitialState U v k =
          ManyBody.place (torusChargeBraidEdgeFootprint v) E_loc *ᵥ
            semiRegularTorusChargeBraidInitialState U v k) ∧ ∀ k : G,
        let ψ_init := semiRegularTorusChargeBraidInitialState U v k
        let ψ_lift := P.liftOp *ᵥ ψ_init; let ψ_prep := P.prepOp *ᵥ ψ_lift
        let ψ_trans := P.fwdOp *ᵥ ψ_prep; let ψ_cross := P.crossOp *ᵥ ψ_trans
        let ψ_final := P.braidOp *ᵥ ψ_lift
        ψ_init ≠ 0 ∧ 0 < ‖WithLp.toLp 2 ψ_init‖ ^ 2 ∧
        ‖WithLp.toLp 2 ψ_lift‖ ^ 2 = ‖WithLp.toLp 2 ψ_init‖ ^ 2 ∧
        ‖WithLp.toLp 2 ψ_prep‖ ^ 2 = ‖WithLp.toLp 2 ψ_init‖ ^ 2 ∧
        ‖WithLp.toLp 2 ψ_trans‖ ^ 2 = ‖WithLp.toLp 2 ψ_init‖ ^ 2 ∧
        ‖WithLp.toLp 2 ψ_cross‖ ^ 2 = ‖WithLp.toLp 2 ψ_init‖ ^ 2 ∧
        ‖WithLp.toLp 2 ψ_final‖ ^ 2 = ‖WithLp.toLp 2 ψ_init‖ ^ 2 ∧
        P.measOp true *ᵥ ψ_final =
          (σ.character k⁻¹ / (Module.finrank ℂ H : ℂ)) • ψ_prep ∧
        P.measOp false *ᵥ ψ_final =
          ψ_final - (σ.character k⁻¹ / (Module.finrank ℂ H : ℂ)) • ψ_prep ∧
        ‖WithLp.toLp 2 (P.measOp true *ᵥ ψ_final)‖ ^ 2 =
          ‖σ.character k / (Module.finrank ℂ H : ℂ)‖ ^ 2 *
            ‖WithLp.toLp 2 ψ_init‖ ^ 2 ∧
        ‖WithLp.toLp 2 (P.measOp true *ᵥ ψ_final)‖ ^ 2 / ‖WithLp.toLp 2 ψ_init‖ ^ 2 =
          ‖σ.character k / (Module.finrank ℂ H : ℂ)‖ ^ 2 ∧
        ‖WithLp.toLp 2 (P.measOp false *ᵥ ψ_final)‖ ^ 2 / ‖WithLp.toLp 2 ψ_init‖ ^ 2 =
          1 - ‖σ.character k / (Module.finrank ℂ H : ℂ)‖ ^ 2 ∧
        (star ψ_init ⬝ᵥ (P.returnEffectOp *ᵥ ψ_init)).re / ‖WithLp.toLp 2 ψ_init‖ ^ 2 =
          ‖σ.character k / (Module.finrank ℂ H : ℂ)‖ ^ 2 ∧
        (star ψ_init ⬝ᵥ (P.rejectEffectOp *ᵥ ψ_init)).re / ‖WithLp.toLp 2 ψ_init‖ ^ 2 =
          1 - ‖σ.character k / (Module.finrank ℂ H : ℂ)‖ ^ 2 := by
  classical
  obtain ⟨K, d, m, J_m, J_d, _, _, hJm, _, hgram₁, _, htrans_u, _⟩ :=
    exists_semiRegularGraphBondTransport (Γ := Γₜ) U hU hSemi
  let B_tr : Matrix (G × G) (X × X) ℂ := J_d * J_mᴴ
  obtain ⟨P_reg, hU_p, hU_f, hU_c, hU_b, hM_hp, hM_mul, hM_sum, hexp_reg⟩ :=
    IsGIsometric.exists_torusChargeFluxBraidExperiment (width := width) (height := height)
      σ hσ (isGIsometric_regularNumberedAveragingSite G) v p
  let eB := torusRegularBondEquiv (width := width) (height := height) G
  let P : SemiRegularTorusChargeFluxBraidProtocol G X v := ⟨B_tr, P_reg⟩
  have hbraid_re : P.braidOp = Matrix.reindex eB eB P_reg.braidOp := by
    rw [braidOp, TorusChargeFluxBraidProtocol.braidOp, fwdOp, crossOp, prepOp,
      Matrix.conjTranspose_reindex]
    dsimp only [P]; rw [← reindex_mul _ eB, ← reindex_mul _ eB, ← reindex_mul _ eB]
  have hU_braid : P.braidOp ∈ Matrix.unitaryGroup _ ℂ :=
    hbraid_re ▸ reindex_mem_unitaryGroup eB hU_b
  have hMhp (b : Bool) : (P.measOp b).IsHermitian ∧ (P.measOp b).PosSemidef :=
    have hP : (P.measOp b).PosSemidef := by
      simpa only [measOp, Matrix.reindex_apply] using (hM_hp b).2.submatrix eB.symm
    ⟨hP.isHermitian, hP⟩
  have hMmul (b r : Bool) : P.measOp b * P.measOp r = if b = r then P.measOp b else 0 := by
    rw [measOp, measOp, ← reindex_mul _ eB, hM_mul b r]; split_ifs <;> rfl
  have hMsum : P.measOp true + P.measOp false = 1 := by
    ext i j; simpa only [P, measOp, Matrix.reindex_apply, Matrix.add_apply, Matrix.submatrix_apply,
      Matrix.one_apply, eB.symm.injective.eq_iff] using
      congrFun (congrFun hM_sum (eB.symm i)) (eB.symm j)
  have hPOVM := bondConjugate_binaryEffect_posSemidef
    (Matrix.IsIsometry.piKronecker (fun _ : Edge Γₜ => hJm)) (piKronecker_gram hgram₁)
    (by simpa only [← Matrix.mul_assoc] using (hMhp true).2.conjTranspose_mul_mul_same P.braidOp)
    (by simpa only [← Matrix.mul_assoc] using (hMhp false).2.conjTranspose_mul_mul_same P.braidOp)
    (by rw [← Matrix.add_mul, ← Matrix.mul_add, hMsum, Matrix.mul_one,
          ← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp hU_braid)
  have hretP : P.returnEffectOp.PosSemidef := by rw [returnEffectOp]; exact hPOVM.1
  have hrejP : P.rejectEffectOp.PosSemidef := by rw [rejectEffectOp, returnEffectOp]; exact hPOVM.2
  obtain ⟨K_ret, hK_ret⟩ :=
    ManyBody.exists_eq_place_of_mem_supportedOperators P.stage_mem_supportedOperators.2.2.2.2
  refine ⟨P, reindex_mem_unitaryGroup eB hU_p, reindex_mem_unitaryGroup eB hU_f,
    reindex_mem_unitaryGroup eB hU_c, hU_braid, hMhp, hMmul, hMsum, hretP.isHermitian, hretP,
    hrejP.isHermitian, hrejP, by rw [rejectEffectOp]; exact add_sub_cancel ..,
    ⟨bondConjugate (Matrix.piKronecker (fun _ : {e : Edge Γₜ //
        e ∈ torusChargeBraidEdgeFootprint v} => B_tr)) K_ret, fun k => by
      have hψ := (htrans_u (torusSweptStringInitialOperators v k 1)).1
      rw [physicalProductMap, physicalProductMatrix_eq_piKronecker] at hψ
      rw [returnEffectOp, hK_ret, liftOp]
      exact bondConjugate_piKronecker_place_mulVec_of_mem_range _ (fun _ => B_tr) (fun _ => J_m)
        (fun _ _ => hJm) (fun _ _ => hgram₁) K_ret hψ⟩, ?_⟩
  let toBond : ((TV → Fin (torusRegPhysicalDim G)) → ℂ) → (Edge Γₜ → G × G) → ℂ :=
    fun φ β => φ (eB.symm β)
  have htoBond_norm (φ) : ‖WithLp.toLp 2 (toBond φ)‖ ^ 2 = ‖WithLp.toLp 2 φ‖ ^ 2 := by
    simpa only [dot_re_eq_normSq_sr] using congrArg Complex.re
      (show star (toBond φ) ⬝ᵥ toBond φ = star φ ⬝ᵥ φ by
        simpa only [dotProduct, Pi.star_apply, toBond] using
          eB.symm.sum_comp fun s => star (φ s) * φ s)
  have hre_mv (A : Matrix (TV → Fin (torusRegPhysicalDim G)) _ ℂ) (φ) :
      Matrix.reindex eB eB A *ᵥ toBond φ = toBond (A *ᵥ φ) := funext fun β => by
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply, toBond]
    exact eB.symm.sum_comp fun s => A (eB.symm β) s * φ s
  have hstep {A : Matrix (TV → Fin (torusRegPhysicalDim G)) _ ℂ} {φ χ} (h : φ = toBond χ) :
      Matrix.reindex eB eB A *ᵥ φ = toBond (A *ᵥ χ) := h ▸ hre_mv A χ
  intro k ψ_init ψ_lift ψ_prep ψ_trans ψ_cross ψ_final
  obtain ⟨hmem_k, hV_k, _⟩ := htrans_u (torusSweptStringInitialOperators v k 1)
  obtain ⟨_, hreg_pos, _, _, _, _, hreg_n1, hreg_n2, hreg_n3, hreg_n4,
    hreg_ret, _, hreg_ret_num, _, hreg_rejp⟩ := hexp_reg k
  let ψr_init := torusChargeBraidInitialState (regularNumberedAveragingSite G) v k
  have hψlift : ψ_lift = toBond ψr_init := by
    dsimp only [ψ_lift, P, B_tr, eB, ψ_init, ψr_init, toBond,
      semiRegularTorusChargeBraidInitialState]
    rw [liftOp, ← physicalProductMatrix_eq_piKronecker]
    simpa only [physicalProductMap, Matrix.mulVecLin_apply,
      ← torusChargeBraidInitialState_regularNumbered_reindex (G := G) v k] using hV_k
  have hψprep : ψ_prep = toBond (P_reg.prepOp *ᵥ ψr_init) := hstep hψlift
  have hψtrans : ψ_trans = toBond (P_reg.fwdOp *ᵥ (P_reg.prepOp *ᵥ ψr_init)) := hstep hψprep
  have hψcross : ψ_cross =
      toBond (P_reg.crossOp *ᵥ (P_reg.fwdOp *ᵥ (P_reg.prepOp *ᵥ ψr_init))) := hstep hψtrans
  have hψfinal : ψ_final = toBond (P_reg.braidOp *ᵥ ψr_init) := by
    dsimp only [ψ_final]; rw [hbraid_re]; exact hstep hψlift
  have hmeas (b : Bool) : P.measOp b *ᵥ ψ_final =
      toBond (P_reg.measOp b *ᵥ (P_reg.braidOp *ᵥ ψr_init)) := hstep hψfinal
  have hnorm_init : ‖WithLp.toLp 2 ψ_init‖ ^ 2 = ‖WithLp.toLp 2 ψr_init‖ ^ 2 := by
    have h1 := congrArg Complex.re (physicalProductMap_dotProduct_of_initialProjection B_tr J_m
      hJm hgram₁ ψ_init ψ_init hmem_k)
    rw [show physicalProductMap (Edge Γₜ) B_tr ψ_init = toBond ψr_init by
        rw [physicalProductMap, Matrix.mulVecLin_apply, physicalProductMatrix_eq_piKronecker]
        exact hψlift,
      dot_re_eq_normSq_sr, dot_re_eq_normSq_sr, htoBond_norm] at h1; exact h1.symm
  have hinit_pos : 0 < ‖WithLp.toLp 2 ψ_init‖ ^ 2 := hnorm_init ▸ hreg_pos
  have hret : P.measOp true *ᵥ ψ_final =
      (σ.character k⁻¹ / (Module.finrank ℂ H : ℂ)) • ψ_prep := by
    rw [hmeas true, hψprep, hreg_ret]; rfl
  have hret_num : ‖WithLp.toLp 2 (P.measOp true *ᵥ ψ_final)‖ ^ 2 =
      ‖σ.character k / (Module.finrank ℂ H : ℂ)‖ ^ 2 *
        ‖WithLp.toLp 2 ψ_init‖ ^ 2 := by
    rw [hmeas true, htoBond_norm, hreg_ret_num, hnorm_init]
  have hret_prob :
      ‖WithLp.toLp 2 (P.measOp true *ᵥ ψ_final)‖ ^ 2 / ‖WithLp.toLp 2 ψ_init‖ ^ 2 =
        ‖σ.character k / (Module.finrank ℂ H : ℂ)‖ ^ 2 :=
    by rw [hret_num, mul_div_cancel_right₀ _ hinit_pos.ne']
  have hpovm_ret : (star ψ_init ⬝ᵥ (P.returnEffectOp *ᵥ ψ_init)).re =
      ‖WithLp.toLp 2 (P.measOp true *ᵥ ψ_final)‖ ^ 2 := by
    rw [show star ψ_init ⬝ᵥ (P.returnEffectOp *ᵥ ψ_init) =
        star (P.measOp true *ᵥ ψ_final) ⬝ᵥ (P.measOp true *ᵥ ψ_final) by
      rw [returnEffectOp, bondConjugate_dotProduct, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, Matrix.star_dotProduct_mulVec, Matrix.conjTranspose_conjTranspose]
      conv_lhs => rw [← show (P.measOp true)ᴴ * P.measOp true = P.measOp true by
        rw [(hMhp true).1.eq, hMmul true true, ite_eq_left rfl]]
      rw [← Matrix.mulVec_mulVec, Matrix.star_dotProduct_mulVec,
        Matrix.conjTranspose_conjTranspose], dot_re_eq_normSq_sr]
  refine ⟨fun hz => by rw [hz] at hinit_pos; simp at hinit_pos, hinit_pos,
    by rw [hψlift, htoBond_norm, hnorm_init], by rw [hψprep, htoBond_norm, hreg_n1, hnorm_init],
    by rw [hψtrans, htoBond_norm, hreg_n2, hnorm_init],
    by rw [hψcross, htoBond_norm, hreg_n3, hnorm_init],
    by rw [hψfinal, htoBond_norm, hreg_n4, hnorm_init], hret,
    by rw [eq_sub_iff_add_eq.mpr (by rw [add_comm, hMsum] : P.measOp false + P.measOp true = 1),
      Matrix.sub_mulVec, Matrix.one_mulVec, hret], hret_num, hret_prob,
    by rw [hmeas false, htoBond_norm, hnorm_init, hreg_rejp], by rw [hpovm_ret, hret_prob],
    by rw [rejectEffectOp, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re,
      dot_re_eq_normSq_sr, hpovm_ret, sub_div, div_self hinit_pos.ne', hret_prob]⟩

/-- Three physical regimes of the semi-regular braid experiment: (1) trivial flux `k = 1`
(`p = 1`, unchanged state); (2) abelian/central flux `‖χ(k)‖ = dim χ` (`dim χ = 1` or `k ∈ Z(G)`:
`p = 1`, phase `χ(k⁻¹) / dim χ`); (3) non-abelian interference `‖χ(k)‖ < dim χ` (faithful `σ`,
`k ∉ Z(G)`: `p < 1`, positive rejection, nonzero rejected vector). Source: SCP10, §§6.6 & 7. -/
theorem exists_semiRegular_torusChargeFluxBraidExperiment_regimes
    (σ : Representation ℂ G H) [σ.IsIrreducible]
    (hσ : ∀ g, LinearMap.adjoint (σ g) = σ g⁻¹)
    (U : G →* Matrix X X ℂ) (hU : ∀ g, U g ∈ Matrix.unitaryGroup X ℂ)
    (hSemi : Representation.IsSemiRegular (Matrix.toLinAlgEquiv'.toMonoidHom.comp U))
    (v : TV) (p : G) : ∃ P : SemiRegularTorusChargeFluxBraidProtocol G X v,
      (let ψ₁ := semiRegularTorusChargeBraidInitialState U v 1
        let ψf := P.braidOp *ᵥ (P.liftOp *ᵥ ψ₁)
        ‖WithLp.toLp 2 (P.measOp true *ᵥ ψf)‖ ^ 2 / ‖WithLp.toLp 2 ψ₁‖ ^ 2 = 1 ∧
        P.measOp true *ᵥ ψf = P.prepOp *ᵥ (P.liftOp *ᵥ ψ₁)) ∧
      (∀ k : G, ‖σ.character k‖ = (Module.finrank ℂ H : ℝ) →
        let ψ₀ := semiRegularTorusChargeBraidInitialState U v k
        let ψf := P.braidOp *ᵥ (P.liftOp *ᵥ ψ₀)
        ‖WithLp.toLp 2 (P.measOp true *ᵥ ψf)‖ ^ 2 / ‖WithLp.toLp 2 ψ₀‖ ^ 2 = 1 ∧
        ‖σ.character k⁻¹ / (Module.finrank ℂ H : ℂ)‖ = 1 ∧
        P.measOp true *ᵥ ψf = (σ.character k⁻¹ / (Module.finrank ℂ H : ℂ)) •
          (P.prepOp *ᵥ (P.liftOp *ᵥ ψ₀)) ∧
        (σ.character k ≠ (Module.finrank ℂ H : ℂ) →
          P.measOp true *ᵥ ψf ≠ P.prepOp *ᵥ (P.liftOp *ᵥ ψ₀))) ∧
      ((Module.finrank ℂ H = 1 →
          ∀ k : G, ‖σ.character k‖ = (Module.finrank ℂ H : ℝ)) ∧
        (∀ k ∈ Subgroup.center G, ‖σ.character k‖ = (Module.finrank ℂ H : ℝ))) ∧
      (∀ k : G, ‖σ.character k‖ < (Module.finrank ℂ H : ℝ) →
        let ψ₀ := semiRegularTorusChargeBraidInitialState U v k
        let ψf := P.braidOp *ᵥ (P.liftOp *ᵥ ψ₀)
        ‖WithLp.toLp 2 (P.measOp true *ᵥ ψf)‖ ^ 2 / ‖WithLp.toLp 2 ψ₀‖ ^ 2 < 1 ∧
        0 < ‖WithLp.toLp 2 (P.measOp false *ᵥ ψf)‖ ^ 2 / ‖WithLp.toLp 2 ψ₀‖ ^ 2 ∧
        P.measOp false *ᵥ ψf ≠ 0) ∧
      (Function.Injective σ → ∀ k : G, k ∉ Subgroup.center G →
        ‖σ.character k‖ < (Module.finrank ℂ H : ℝ)) := by
  obtain ⟨P, _, _, _, _, _, _, _, _, _, _, _, _, _, hexp⟩ :=
    exists_semiRegular_torusChargeFluxBraidExperiment (width := width) (height := height)
      σ hσ U hU hSemi v p
  have hd0 := Representation.finrank_pos_of_isIrreducible σ
  have hd_pos : (0 : ℝ) < Module.finrank ℂ H := Nat.cast_pos.mpr hd0
  have hd_ne : (Module.finrank ℂ H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd0.ne'
  refine ⟨P, ?_, ?_,
    ⟨?_, fun _ hk => norm_character_eq_finrank_of_mem_center σ hσ hk⟩, ?_, ?_⟩
  · obtain ⟨_, _, _, _, _, _, _, hret, _, _, hprob, _, _, _⟩ := hexp 1
    exact ⟨by rw [hprob, norm_character_div_finrank_sq_one σ hσ], by
      rw [hret, show σ.character (1 : G)⁻¹ / (Module.finrank ℂ H : ℂ) = 1 by
        simp [Representation.character, LinearMap.trace_one, hd_ne], one_smul]⟩
  · intro k hnorm ψ₀ ψf
    obtain ⟨_, hpos, _, hnprep, _, _, _, hret, _, _, hprob, _, _, _⟩ := hexp k
    have hdiv : ‖σ.character k / (Module.finrank ℂ H : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_natCast, hnorm, div_self hd_pos.ne']
    refine ⟨by rw [hprob, hdiv, one_pow], by
        rw [Representation.character_inv_of_unitary σ hσ k, norm_div, RCLike.star_def,
          Complex.norm_conj, ← norm_div, hdiv], hret, fun hne heq => ?_⟩
    rw [hret] at heq
    have hprep_ne : P.prepOp *ᵥ (P.liftOp *ᵥ ψ₀) ≠ 0 :=
      fun hz => by rw [← hnprep, hz] at hpos; simp at hpos
    have hsc : σ.character k⁻¹ / (Module.finrank ℂ H : ℂ) = 1 :=
      sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, one_smul, heq, sub_self])).resolve_right
        hprep_ne)
    rw [div_eq_one_iff_eq hd_ne, Representation.character_inv_of_unitary σ hσ k] at hsc
    exact hne (by simpa using congrArg star hsc)
  · intro hdim k
    have h1 := (norm_character_div_finrank_sq_eq_one_of_finrank_eq_one σ hσ hdim k).1
    rw [norm_div, Complex.norm_natCast, hdim, Nat.cast_one, div_one] at h1
    rw [hdim, Nat.cast_one]; nlinarith only [h1, norm_nonneg (σ.character k)]
  · intro k hlt ψ₀ ψf
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hprob, hrejp, _, _⟩ := hexp k
    have hsq_lt : ‖σ.character k / (Module.finrank ℂ H : ℂ)‖ ^ 2 < 1 := by
      rw [norm_div, Complex.norm_natCast, div_pow, div_lt_one (pow_pos hd_pos 2)]
      exact pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero
    have hrp :
        0 < ‖WithLp.toLp 2 (P.measOp false *ᵥ ψf)‖ ^ 2 / ‖WithLp.toLp 2 ψ₀‖ ^ 2 :=
      hrejp ▸ by linarith
    exact ⟨hprob ▸ hsq_lt, hrp, fun hz => by rw [hz] at hrp; simp at hrp⟩
  · intro hfaith k hnc
    have hlt_sq :=
      norm_character_div_finrank_sq_lt_one_of_injective_not_mem_center σ hσ hfaith hnc
    rw [norm_div, Complex.norm_natCast, div_pow, div_lt_one (pow_pos hd_pos 2)] at hlt_sq
    exact lt_of_pow_lt_pow_left₀ 2 hd_pos.le hlt_sq

end MainBraidTheorems
end SemiRegularBraidExperiment
end TNLean.PEPS
