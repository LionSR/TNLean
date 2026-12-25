/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Reblocking.MultiplicityRegularTwoByTwoUnitary
import TNLean.PEPS.Injectivity.TorusCharge.SemiRegularTorusChargeBraid
import TNLean.PEPS.Injectivity.Multiplicity.TorusWeightedSiteGInjective
import TNLean.PEPS.Injectivity.GInjective.GIsometricSupportCoordinates
import TNLean.PEPS.Injectivity.Multiplicity.CoherentMultiplicityTransport
import TNLean.PEPS.Injectivity.Multiplicity.SemiRegularBondProductIsometry
import TNLean.PEPS.Injectivity.SemiRegular.TorusSemiRegularStateNorm
import QICLean.Algebra.Matrix.MatrixAux

/-!
# Exact constant-depth local two-by-two RG for arbitrary unitary semi-regular PEPS

By `NonRegularTwoByTwoRigidity`, a faithful virtual representation `U` satisfies the exact virtual
fixed-point splitting `U ⊗ U ≅ U ⊗ 𝟙_m` if and only if `U ≅ L_G^{⊕ r}` (`r ≥ 1`). Nevertheless,
Schuch, Cirac, and Pérez-García (SCP10, §7) show that every unitary semi-regular representation `U`
with fourth-root site weight `Θ` is locally equivalent on every bond to the regular averaging model
via a single-bond partial isometry `B = J_d * J_mᴴ`.

This module composes the all-period (`w, h ≥ 1`) bondwise partial isometries `L_f, L_c` with the
depth-1 regular `2 × 2` ambient unitary (`MultiplicityRegularTwoByTwoUnitary`, `r = 1`) to build
the explicit 3-layer constant-depth local `2 × 2` RG contraction `M = (L_cᴴ ⊗ I_anc) * M_reg * L_f`
with unit Bell ancilla `Ω`, exact scale `R = (√|G|)^{3 w h}`, bidirectional transport on all
closures and coherent superpositions, and inner-product preservation on the closure span. Parent
ground-space conjugation (`w, h ≥ 2`) and the non-abelian dichotomy are proved in
`SemiRegularTwoByTwoGroundSpace`.

Source: SCP10, arXiv:1001.3807, §§6.5 and 7, Obs. 6.5–6.6, Def. 5.6 (`paper_v3.tex`,
lines 1515–1525, 1818–1915, 2938–3019).
See `docs/paper-gaps/scp10_two_by_two_regular_fixed_point.tex`,
`docs/paper-gaps/scp10_twisted_two_by_two_regular_fixed_point.tex`, and
`docs/paper-gaps/rmp_peps_quantum_double_g_isometry.tex`.
-/

@[expose] public section

noncomputable section
open scoped BigOperators Matrix Kronecker InnerProductSpace Matrix.Norms.L2Operator
namespace TNLean.PEPS

/-! ### All-period twisted bond regrouping and single-bond partial isometry -/

section SemiRegularBondLift
variable {G X : Type*} [Group G] [Fintype G] [Fintype X] [DecidableEq X]

/-- Group element carried by oriented torus bond `e : TorusVertex w h × Bool` under vertex gauge
`q` and seam twists `(g, h')`. Source: SCP10, §7, lines 2977–3019. -/
def torusTwistedBondElement {w h : ℕ} [NeZero w] [NeZero h]
    (q : TorusVertex w h → G) (g h' : G) : TorusVertex w h × Bool → G
  | (v, false) => q (v.1 + 1, v.2) * (if v.1 + 1 = 0 then h' else 1) * (q v)⁻¹
  | (v, true) => q v * (if v.2 + 1 = 0 then g else 1) * (q (v.1, v.2 + 1))⁻¹

private theorem torusBondRegrouping_twistedDressedAveragingSite {w h : ℕ} [NeZero w] [NeZero h]
    (U : G →* Matrix X X ℂ) (W : Matrix X X ℂ) (hc : ∀ k, Commute W (U k)) (g h' : G)
    (β : (TorusVertex w h × Bool) → X × X) :
    torusBondRegrouping (torusGClosure (width := w) (height := h) U
        (fun t r b l s ↦ torusDress W W
          (fun c ↦ averagingSite U c.1 c.2.1 c.2.2.1 c.2.2.2 s) (t, r, b, l)) g h') β =
      (Fintype.card G : ℂ)⁻¹ ^ Fintype.card (TorusVertex w h) *
        ∑ q : TorusVertex w h → G, ∏ e : TorusVertex w h × Bool,
          (W ^ 2 * U (torusTwistedBondElement q g h' e)) (β e).1 (β e).2 := by
  have hgauge := torusBondNetwork_gauge
    (fun v c ↦ averagingSite U c.1 c.2.1 c.2.2.1 c.2.2.2 (torusSiteBondEndpointEquiv.symm β v))
    (torusHorizontalClosure U h') (torusVerticalClosure U g) (fun _ ↦ W) (fun _ ↦ W)
  have hHV (p : Prop) [Decidable p] (k : G) :
      W * (if p then U k else 1) * W = W ^ 2 * U (if p then k else 1) := by
    by_cases hp : p
    · simp only [hp, ↓reduceIte]
      rw [Matrix.mul_assoc, (hc k).symm.eq, ← Matrix.mul_assoc, ← pow_two]
    · simp only [hp, ↓reduceIte, map_one, Matrix.mul_one, pow_two]
  rw [torusBondRegrouping_apply, torusGClosure, ← hgauge,
    show (fun v ↦ W * torusHorizontalClosure U h' v * W) =
      fun v ↦ W ^ 2 * U (if v.1 + 1 = 0 then h' else 1) from
        funext fun v ↦ by simpa only [torusHorizontalClosure, mul_ite, mul_one,
          ite_mul] using hHV (v.1 + 1 = 0) h',
    show (fun v ↦ W * torusVerticalClosure U g v * W) =
      fun v ↦ W ^ 2 * U (if v.2 + 1 = 0 then g else 1) from
        funext fun v ↦ by simpa only [torusVerticalClosure, mul_ite, mul_one,
          ite_mul] using hHV (v.2 + 1 = 0) g,
    torusBondNetwork_averagingSite]
  simp only [torusSiteBondEndpointEquiv_symm_apply, add_sub_cancel_right, Prod.mk.eta]
  congr 1; refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← torusBond_product (fun e ↦ (W ^ 2 * U (torusTwistedBondElement q g h' e)) (β e).1 (β e).2)]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  have hcomm2 (k : G) : Commute (W ^ 2) (U k) := (hc k).pow_left 2
  have hfac (a b c : G) : U a * (W ^ 2 * U b) * U c⁻¹ = W ^ 2 * U (a * b * c⁻¹) := by
    rw [← Matrix.mul_assoc, ← (hcomm2 a).eq, Matrix.mul_assoc, Matrix.mul_assoc, ← map_mul,
      ← map_mul, mul_assoc]
  rw [hfac, hfac]; rfl

/-- All-period (`w, h ≥ 1`) twisted `Θ`-weighted torus closure in bond coordinates. SCP10, §7. -/
theorem torusBondRegrouping_twistedThetaWeightedAveragingSite {w h : ℕ} [NeZero w] [NeZero h]
    (U : G →* Matrix X X ℂ) (g h' : G) (β : (TorusVertex w h × Bool) → X × X) :
    torusBondRegrouping (torusGClosure (width := w) (height := h) U
        (thetaWeightedAveragingSite U) g h') β =
      (Fintype.card G : ℂ)⁻¹ ^ Fintype.card (TorusVertex w h) *
        ∑ q : TorusVertex w h → G, ∏ e : TorusVertex w h × Bool,
          (thetaMatrix U ^ 2 * U (torusTwistedBondElement q g h' e)) (β e).1 (β e).2 := by
  refine torusBondRegrouping_twistedDressedAveragingSite U (thetaMatrix U) (fun k ↦ ?_) g h' β
  let alg := Matrix.toLinAlgEquiv' (n := X) (R := ℂ)
  have hc : Commute (thetaMatrix U) (alg.symm (alg (U k))) :=
    (Representation.thetaOperator_commute (alg.toMonoidHom.comp U) k).map alg.symm
  rwa [alg.symm_apply_apply] at hc

/-- All-period (`w, h ≥ 1`) twisted regular averaging-site torus closure in bond coordinates.
Source: SCP10, §7, lines 2977–3019. -/
theorem torusBondRegrouping_twistedRegularAveragingSite [DecidableEq G] {w h : ℕ}
    [NeZero w] [NeZero h] (g h' : G) (β : (TorusVertex w h × Bool) → G × G) :
    torusBondRegrouping (torusGClosure (width := w) (height := h) (leftRegularMatrix G)
        (averagingSite (leftRegularMatrix G)) g h') β =
      (Fintype.card G : ℂ)⁻¹ ^ Fintype.card (TorusVertex w h) *
        ∑ q : TorusVertex w h → G, ∏ e : TorusVertex w h × Bool,
          leftRegularMatrix G (torusTwistedBondElement q g h' e) (β e).1 (β e).2 := by
  have h1 := torusBondRegrouping_twistedDressedAveragingSite (w := w) (h := h)
    (leftRegularMatrix G) 1 (fun _ ↦ Commute.one_left _) g h' β
  have hK1 : torusLegKernel (1 : Matrix G G ℂ) 1 = 1 := by
    ext ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩
    simp only [torusLegKernel_apply, Matrix.one_apply, Prod.mk.injEq, ite_zero_mul_ite_zero,
      one_mul, eq_comm (a := b'), eq_comm (a := c'), and_assoc]
  have hdress : (fun t r b l s ↦ torusDress (1 : Matrix G G ℂ) 1
      (fun c ↦ averagingSite (leftRegularMatrix G) c.1 c.2.1 c.2.2.1 c.2.2.2 s) (t, r, b, l)) =
      averagingSite (leftRegularMatrix G) := by
    funext t r b l s; rw [torusDress, hK1, Matrix.vecMul_one]
  simpa only [hdress, one_pow, Matrix.one_mul] using h1

/-- All-period (`w, h ≥ 1`) bondwise physical lift of a single-bond matrix `B` on the `w × h`
torus, obtained by conjugating `⨂_{e} B` by `torusSiteBondEndpointEquiv`. Source: SCP10, §7. -/
def torusBondLiftMatrix (w h : ℕ) [NeZero w] [NeZero h] {Y : Type*}
    (B : Matrix (Y × Y) (X × X) ℂ) :
    Matrix (TorusVertex w h → Y × Y × Y × Y) (TorusVertex w h → X × X × X × X) ℂ :=
  Matrix.reindex (torusSiteBondEndpointEquiv (V := Y) (width := w) (height := h)).symm
    (torusSiteBondEndpointEquiv (V := X) (width := w) (height := h)).symm
    (Matrix.piKronecker fun _ : TorusVertex w h × Bool ↦ B)

omit [Fintype X] [DecidableEq X] in
private theorem torusBondLiftMatrix_conjTranspose (w h : ℕ) [NeZero w] [NeZero h] {Y : Type*}
    (B : Matrix (Y × Y) (X × X) ℂ) :
    (torusBondLiftMatrix w h B)ᴴ = torusBondLiftMatrix w h Bᴴ := by
  simp only [torusBondLiftMatrix, Matrix.conjTranspose_reindex, Matrix.conjTranspose_piKronecker]

omit [DecidableEq X] in
private theorem torusBondLiftMatrix_mulVec {w h : ℕ} [NeZero w] [NeZero h] {Y : Type*}
    (B : Matrix (Y × Y) (X × X) ℂ) (ψ : (TorusVertex w h → X × X × X × X) → ℂ) :
    torusBondLiftMatrix w h B *ᵥ ψ =
      torusBondRegrouping.symm (physicalProductMap (TorusVertex w h × Bool) B
        (torusBondRegrouping ψ)) := by
  apply torusBondRegrouping.injective
  rw [LinearEquiv.apply_symm_apply]; funext β
  rw [torusBondRegrouping_apply]
  simp only [torusBondLiftMatrix, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_symm, physicalProductMap, physicalProductMatrix,
    Matrix.mulVecLin_apply, Matrix.piKronecker_apply, torusBondRegrouping_apply,
    Equiv.apply_symm_apply]
  rw [← (torusSiteBondEndpointEquiv (V := X) (width := w) (height := h)).symm.sum_comp]
  simp only [Equiv.apply_symm_apply]

private theorem norm_mulVec_le_of_gram_proj {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq γ] {V : Matrix β α ℂ} {J : Matrix α γ ℂ} (hJ : J.IsIsometry)
    (hgram : Vᴴ * V = J * Jᴴ) (v : EuclideanSpace ℂ α) :
    ‖WithLp.toLp 2 (V *ᵥ v.ofLp)‖ ≤ ‖v‖ := by
  classical
  have h1 : ‖Vᴴ * V‖ ≤ 1 := by
    simpa only [bondConjugate, Matrix.mul_one] using
      (bondConjugate_partialIsometry_props hJ hgram).2.2.2.1 (1 : Matrix β β ℂ) (one_mem _)
  have hV : ‖V‖ ≤ 1 := by
    have hsq : ‖V‖ ^ 2 ≤ 1 := by rwa [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self]
    nlinarith only [hsq]
  exact (Matrix.l2_opNorm_mulVec V v).trans (mul_le_of_le_one_left (norm_nonneg v) hV)

private theorem reindex_piKronecker_isIsometry {ι α β α' : Type*} [Fintype ι]
    [Fintype α] [DecidableEq β] [Fintype α']
    (e : (ι → α) ≃ α') (J : Matrix α β ℂ) (hJ : J.IsIsometry) :
    (Matrix.reindex e (Equiv.refl _) (Matrix.piKronecker fun _ : ι ↦ J)).IsIsometry := by
  classical
  rw [Matrix.IsIsometry, Matrix.conjTranspose_reindex, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv _ _ _ e.symm _, Matrix.conjTranspose_piKronecker,
    Matrix.piKronecker_mul, show (fun _ : ι ↦ Jᴴ * J) = fun _ : ι ↦ 1 from funext fun _ ↦ hJ,
    Matrix.piKronecker_one]
  ext a b; simp [Matrix.one_apply]

/-- **All-period (`w, h ≥ 1`) bondwise closure transport:** for `B = J_d * J_mᴴ`,
`L = torusBondLiftMatrix w h B` is a contraction (`‖L v‖ ≤ ‖v‖`, `‖Lᴴ v‖ ≤ ‖v‖`) sending every
twisted `Θ`-weighted semi-regular closure `Ψ_U(g, h')` to `Ψ_reg(g, h')` and back, acting
isometrically on the entire closure span. Source: SCP10, §7, lines 2938–3019. -/
theorem torusBondLiftMatrix_closure_transport [DecidableEq G] {w h : ℕ} [NeZero w] [NeZero h]
    {K : ℕ} {d : Fin K → ℕ}
    {U : G →* Matrix X X ℂ}
    {J_m : Matrix (X × X) (Σ i, Fin (d i) × Fin (d i)) ℂ}
    {J_d : Matrix (G × G) (Σ i, Fin (d i) × Fin (d i)) ℂ}
    {x : G → (Σ i, Fin (d i) × Fin (d i)) → ℂ}
    (hJm : J_m.IsIsometry) (hJd : J_d.IsIsometry)
    (hJm_x : ∀ k, J_m *ᵥ x k = fun a ↦ (thetaMatrix U ^ 2 * U k) a.1 a.2)
    (hJd_x : ∀ k, J_d *ᵥ x k = fun a ↦ leftRegularMatrix G k a.1 a.2) :
    let B : Matrix (G × G) (X × X) ℂ := J_d * J_mᴴ
    let L := torusBondLiftMatrix w h B
    let ψU := fun g h' ↦ torusGClosure (width := w) (height := h) U
      (thetaWeightedAveragingSite U) g h'
    let ψR := fun g h' ↦ torusGClosure (width := w) (height := h) (leftRegularMatrix G)
      (averagingSite (leftRegularMatrix G)) g h'
    (∀ v : EuclideanSpace ℂ (TorusVertex w h → X × X × X × X),
        ‖WithLp.toLp 2 (L *ᵥ v.ofLp)‖ ≤ ‖v‖) ∧
      (∀ v : EuclideanSpace ℂ (TorusVertex w h → G × G × G × G),
        ‖WithLp.toLp 2 (Lᴴ *ᵥ v.ofLp)‖ ≤ ‖v‖) ∧
      (∀ g h', L *ᵥ ψU g h' = ψR g h' ∧ Lᴴ *ᵥ ψR g h' = ψU g h' ∧
        Lᴴ *ᵥ (L *ᵥ ψU g h') = ψU g h' ∧ L *ᵥ (Lᴴ *ᵥ ψR g h') = ψR g h') ∧
      ∀ z₁ z₂ : G × G → ℂ,
        star (∑ p, z₁ p • ψU p.1 p.2) ⬝ᵥ (∑ p, z₂ p • ψU p.1 p.2) =
          star (∑ p, z₁ p • ψR p.1 p.2) ⬝ᵥ (∑ p, z₂ p • ψR p.1 p.2) := by
  classical
  dsimp only
  let B : Matrix (G × G) (X × X) ℂ := J_d * J_mᴴ
  let L := torusBondLiftMatrix w h B
  let TB := TorusVertex w h × Bool
  let ψU := fun g h' ↦ torusGClosure (width := w) (height := h) U
    (thetaWeightedAveragingSite U) g h'
  let ψR := fun g h' ↦ torusGClosure (width := w) (height := h) (leftRegularMatrix G)
    (averagingSite (leftRegularMatrix G)) g h'
  have hgramB : Bᴴ * B = J_m * J_mᴴ := by
    simp only [B, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc J_dᴴ, hJd, Matrix.one_mul]
  have hgramBh : B * Bᴴ = J_d * J_dᴴ := by
    simp only [B, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc J_mᴴ, hJm, Matrix.one_mul]
  have hBm : B * J_m = J_d := by dsimp only [B]; rw [Matrix.mul_assoc, hJm, Matrix.mul_one]
  have hBd : Bᴴ * J_d = J_m := by
    simp only [B, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hJd, Matrix.mul_one]
  let eX := (torusSiteBondEndpointEquiv (V := X) (width := w) (height := h)).symm
  let eG := (torusSiteBondEndpointEquiv (V := G) (width := w) (height := h)).symm
  let JLm := Matrix.reindex eX (Equiv.refl _) (Matrix.piKronecker fun _ : TB ↦ J_m)
  let JLd := Matrix.reindex eG (Equiv.refl _) (Matrix.piKronecker fun _ : TB ↦ J_d)
  have hLgram : Lᴴ * L = JLm * JLmᴴ := by
    simp only [L, JLm, torusBondLiftMatrix, Matrix.reindex_apply, Matrix.conjTranspose_submatrix]
    rw [Matrix.submatrix_mul_equiv _ _ _ eG.symm _,
      Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl _).symm _,
      Matrix.conjTranspose_piKronecker, Matrix.conjTranspose_piKronecker,
      Matrix.piKronecker_mul, Matrix.piKronecker_mul]
    exact congrArg (fun M ↦ M.submatrix eX.symm eX.symm)
      (congrArg Matrix.piKronecker (funext fun _ ↦ hgramB))
  have hLhgram : L * Lᴴ = JLd * JLdᴴ := by
    simp only [L, JLd, torusBondLiftMatrix, Matrix.reindex_apply, Matrix.conjTranspose_submatrix]
    rw [Matrix.submatrix_mul_equiv _ _ _ eX.symm _,
      Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl _).symm _,
      Matrix.conjTranspose_piKronecker, Matrix.conjTranspose_piKronecker,
      Matrix.piKronecker_mul, Matrix.piKronecker_mul]
    exact congrArg (fun M ↦ M.submatrix eG.symm eG.symm)
      (congrArg Matrix.piKronecker (funext fun _ ↦ hgramBh))
  have hcl (g h' : G) : L *ᵥ ψU g h' = ψR g h' ∧ Lᴴ *ᵥ ψR g h' = ψU g h' := by
    let wt : (TorusVertex w h → G) → ℂ :=
      fun _ ↦ (Fintype.card G : ℂ)⁻¹ ^ Fintype.card (TorusVertex w h)
    let x_gh : TB → (TorusVertex w h → G) → (Σ i, Fin (d i) × Fin (d i)) → ℂ :=
      fun e q ↦ x (torusTwistedBondElement q g h' e)
    let χ : (TB → (Σ i, Fin (d i) × Fin (d i))) → ℂ := fun β ↦ ∑ q, wt q * ∏ e, x_gh e q (β e)
    have hmemU : physicalProductMap TB J_m χ = torusBondRegrouping (ψU g h') := by
      have hreg : torusBondRegrouping (ψU g h') = fun β ↦ ∑ q, wt q * ∏ e,
          (thetaMatrix U ^ 2 * U (torusTwistedBondElement q g h' e)) (β e).1 (β e).2 :=
        funext fun β ↦ by
          rw [torusBondRegrouping_twistedThetaWeightedAveragingSite, Finset.mul_sum]
      rw [hreg]
      exact physicalProductMap_sum_prod_eq J_m wt x_gh
        (fun e q a ↦ (thetaMatrix U ^ 2 * U (torusTwistedBondElement q g h' e)) a.1 a.2)
        fun e q ↦ hJm_x (torusTwistedBondElement q g h' e)
    have hmemR : physicalProductMap TB J_d χ = torusBondRegrouping (ψR g h') := by
      have hreg : torusBondRegrouping (ψR g h') = fun β ↦ ∑ q, wt q * ∏ e,
          leftRegularMatrix G (torusTwistedBondElement q g h' e) (β e).1 (β e).2 :=
        funext fun β ↦ by
          rw [torusBondRegrouping_twistedRegularAveragingSite, Finset.mul_sum]
      rw [hreg]
      exact physicalProductMap_sum_prod_eq J_d wt x_gh
        (fun e q a ↦ leftRegularMatrix G (torusTwistedBondElement q g h' e) a.1 a.2)
        fun e q ↦ hJd_x (torusTwistedBondElement q g h' e)
    have h1 := torusBondLiftMatrix_mulVec B (ψU g h')
    have h2 := torusBondLiftMatrix_mulVec Bᴴ (ψR g h')
    have h3 : physicalProductMap TB B (physicalProductMap TB J_m χ) =
        physicalProductMap TB (B * J_m) χ := by
      simp only [physicalProductMap, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
        physicalProductMatrix_mul]
    have h4 : physicalProductMap TB Bᴴ (physicalProductMap TB J_d χ) =
        physicalProductMap TB (Bᴴ * J_d) χ := by
      simp only [physicalProductMap, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
        physicalProductMatrix_mul]
    exact ⟨by change torusBondLiftMatrix w h B *ᵥ ψU g h' = ψR g h'
              rw [h1, ← hmemU, h3, hBm, hmemR, LinearEquiv.symm_apply_apply],
      by change (torusBondLiftMatrix w h B)ᴴ *ᵥ ψR g h' = ψU g h'
         rw [torusBondLiftMatrix_conjTranspose, h2, ← hmemR, h4, hBd, hmemU,
           LinearEquiv.symm_apply_apply]⟩
  refine ⟨norm_mulVec_le_of_gram_proj (reindex_piKronecker_isIsometry eX J_m hJm) hLgram,
    norm_mulVec_le_of_gram_proj (reindex_piKronecker_isIsometry eG J_d hJd)
      (by simpa only [Matrix.conjTranspose_conjTranspose] using hLhgram),
    fun g h' ↦ ⟨(hcl g h').1, (hcl g h').2,
      by rw [(hcl g h').1, (hcl g h').2], by rw [(hcl g h').2, (hcl g h').1]⟩, fun z₁ z₂ ↦ ?_⟩
  have hL1 : L *ᵥ (∑ p, z₁ p • ψU p.1 p.2) = ∑ p, z₁ p • ψR p.1 p.2 := by
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, (hcl _ _).1]
  have hLh2 : Lᴴ *ᵥ (∑ p, z₂ p • ψR p.1 p.2) = ∑ p, z₂ p • ψU p.1 p.2 := by
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, (hcl _ _).2]
  rw [← hL1]
  have h := Matrix.star_dotProduct_mulVec (A := Lᴴ) (x := ∑ p, z₁ p • ψU p.1 p.2)
    (y := ∑ p, z₂ p • ψR p.1 p.2)
  rw [Matrix.conjTranspose_conjTranspose, hLh2] at h
  exact h

end SemiRegularBondLift

/-! ### Constant-depth 3-layer `2 × 2` RG for arbitrary unitary semi-regular PEPS -/

section SemiRegularTwoByTwoRG
variable {G X : Type*} [Group G] [Fintype G] [DecidableEq G] [Fintype X] [DecidableEq X]

/-- Canonical numbering `G⁴ ≃ Fin (|G|⁴)` used for low-depth ancilla registers. SCP10, §7. -/
def regularFourTupleFinEquiv (G : Type*) [Fintype G] :
    (G × G × G × G) ≃ Fin (Fintype.card G ^ 4) :=
  Fintype.equivFinOfCardEq (by simp only [Fintype.card_prod]; ring)

/-- Four-leg regular averaging site tensor on `Fin 4 → G` with physical space `Fin (|G|⁴)`.
Source: SCP10, §7. -/
def regularAveragingFourLegSite (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (η : Fin 4 → G) (i : Fin (Fintype.card G ^ 4)) : ℂ :=
  averagingSite (leftRegularMatrix G) (η 0) (η 1) (η 2) (η 3)
    ((regularFourTupleFinEquiv G).symm i)

/-- `regularAveragingFourLegSite G` is four-leg regular `G`-isometric (the exact constant `c = 1`
is deduced in `exists_semiRegularTwoByTwoRenormalization_torus` from
`torusBondNetwork_regular_averagingSite_norm`). Source: SCP10, Definition 6.1 and Section 7. -/
theorem isGIsometric_regularAveragingFourLegSite :
    IsGIsometric (regularLegRepresentation (Fin 4))
      (regularSiteMap (regularAveragingFourLegSite G)) := by
  let E : (G × G × G × G) ≃ (Fin 4 → G) := (finFourArrowEquiv G).symm
  refine (isGIsometric_averagingSite (leftRegularMatrix G)).of_coordinateEquiv E.symm
    (regularFourTupleFinEquiv G).symm (fun g x ↦ funext fun c ↦ ?_) (fun x ↦ funext fun s ↦ ?_)
  · simp only [Function.comp_apply, regularLegRepresentation_apply, torusLegRep_apply,
      Matrix.mulVec, dotProduct, torusLegMatrix, MonoidHom.coe_mk, OneHom.coe_mk,
      torusLegKernel_apply, leftRegularMatrix_apply]
    let θ₀ : G × G × G × G := (g⁻¹ * c.1, g⁻¹ * c.2.1, g⁻¹ * c.2.2.1, g⁻¹ * c.2.2.2)
    rw [Finset.sum_eq_single θ₀]
    · simp only [θ₀, mul_inv_cancel_left, ↓reduceIte, mul_one, one_mul, Equiv.symm_symm]
      congr 1; funext i; fin_cases i <;> rfl
    · intro θ _ hθ; refine mul_eq_zero_of_left ?_ _
      by_contra hne; apply hθ; rcases θ with ⟨t, r, b, l⟩
      simp only [mul_eq_zero, not_or, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hne
      have ht : t = g⁻¹ * c.1 := eq_inv_mul_iff_mul_eq.mpr hne.1.1.1.symm
      have hl : l = g⁻¹ * c.2.2.2 := eq_inv_mul_iff_mul_eq.mpr hne.2.symm
      simp only [ht, hne.1.1.2, hne.1.2, hl, θ₀]
    · simp
  · change (∑ η : Fin 4 → G, regularAveragingFourLegSite G η (regularFourTupleFinEquiv G s) *
        x η) = ∑ c : G × G × G × G,
      averagingSite (leftRegularMatrix G) c.1 c.2.1 c.2.2.1 c.2.2.2 s * x (E c)
    rw [← E.sum_comp]
    exact Finset.sum_congr rfl fun c _ ↦ by simp [regularAveragingFourLegSite, E, finFourArrowEquiv]

omit [DecidableEq G] in
/-- The `Θ`-weighted averaging site is `G`-injective for every matrix representation `U`
(without unitarity or semi-regularity). Source: SCP10, §7, lines 2962–2977. -/
theorem isGInjective_thetaWeightedAveragingSite (U : G →* Matrix X X ℂ) :
    IsGInjective (torusLegRep U) (siteMap (thetaWeightedAveragingSite U)) := by
  let alg := Matrix.toLinAlgEquiv' (n := X) (R := ℂ)
  have hunit : IsUnit (thetaMatrix U) :=
    (Representation.isUnit_thetaOperator (alg.toMonoidHom.comp U)).map alg.symm.toRingHom
  have hcomm (k : G) : Commute (thetaMatrix U) (U k) := by
    have hc : Commute (thetaMatrix U) (alg.symm (alg (U k))) :=
      (Representation.thetaOperator_commute (alg.toMonoidHom.comp U) k).map alg.symm
    rwa [alg.symm_apply_apply] at hc
  exact isGInjective_torusDress_averagingSite U (thetaMatrix U) hunit hcomm

/-- **3-layer constant-depth local `2 × 2` RG matrix for arbitrary unitary semi-regular PEPS:**
composes fine bondwise partial isometry `L_f` (with `G⁴ ≃ Fin (|G|⁴)` site relabelling), depth-1
regular block unitary `twoByTwoDepthOneRenormMatrix`, and coarse adjoint `L_cᴴ ⊗ I_anc`. SCP10. -/
def semiRegularTwoByTwoRenormMatrix (w h : ℕ) [NeZero w] [NeZero h]
    (B : Matrix (G × G) (X × X) ℂ)
    (Uloc : Matrix.unitaryGroup (Fin 4 → Fin (Fintype.card G ^ 4)) ℂ) :
    Matrix ((TorusVertex w h → X × X × X × X) ×
        (TorusVertex w h → Fin 3 → Fin (Fintype.card G ^ 4)))
      (TorusVertex (w * 2) (h * 2) → X × X × X × X) ℂ :=
  let eGc := Equiv.piCongrRight fun _ : TorusVertex w h ↦ regularFourTupleFinEquiv G
  let eGf := Equiv.piCongrRight fun _ : TorusVertex (w * 2) (h * 2) ↦ regularFourTupleFinEquiv G
  ((Matrix.reindex (Equiv.refl _) eGc (torusBondLiftMatrix w h B)ᴴ) ⊗ₖ
      (1 : Matrix (TorusVertex w h → Fin 3 → Fin (Fintype.card G ^ 4)) _ ℂ)) *
    twoByTwoDepthOneRenormMatrix (kitaevPeriodicTilingEquiv (width := w) (height := h))
      (fun _ ↦ Uloc) *
    Matrix.reindex eGf (Equiv.refl _) (torusBondLiftMatrix (w * 2) (h * 2) B)

private theorem norm_sq_prod_slices {ι γ : Type*} [Fintype ι] [Fintype γ]
    (z : EuclideanSpace ℂ (ι × γ)) :
    ‖z‖ ^ 2 = ∑ c : γ, ‖WithLp.toLp 2 (fun a : ι ↦ z (a, c))‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right]

private theorem norm_kronecker_one_mulVec_le {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq γ] (A : Matrix α β ℂ)
    (hA : ∀ v : EuclideanSpace ℂ β, ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ≤ ‖v‖)
    (x : EuclideanSpace ℂ (β × γ)) :
    ‖WithLp.toLp 2 ((A ⊗ₖ (1 : Matrix γ γ ℂ)) *ᵥ x.ofLp)‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_prod_slices, norm_sq_prod_slices]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  have hcol : WithLp.toLp 2 (fun a ↦ ((A ⊗ₖ (1 : Matrix γ γ ℂ)) *ᵥ x.ofLp) (a, c)) =
      WithLp.toLp 2 (A *ᵥ (WithLp.toLp 2 (fun b ↦ x (b, c))).ofLp) := by
    apply WithLp.ofLp_injective 2; funext a
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  rw [hcol]; exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hA _)

private theorem mulVec_kronecker_one_physicalStateProduct {α β γ : Type*} [Fintype β] [Fintype γ]
    [DecidableEq γ] (A : Matrix α β ℂ) (ψ : EuclideanSpace ℂ β) (ω : EuclideanSpace ℂ γ) :
    WithLp.toLp 2 ((A ⊗ₖ (1 : Matrix γ γ ℂ)) *ᵥ (physicalStateProduct ψ ω).ofLp) =
      physicalStateProduct (WithLp.toLp 2 (A *ᵥ ψ.ofLp)) ω := by
  apply WithLp.ofLp_injective 2; funext ⟨a, c⟩
  simp only [WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.kronecker_apply, Matrix.one_apply, physicalStateProduct, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_mul, mul_assoc]

/-- Reindexing rows and columns of a contractive matrix along coordinate bijections preserves the
Euclidean contractive bound. Source: SCP10, Section 7. -/
theorem norm_reindex_mulVec {α β α' β' : Type*} [Fintype α] [Fintype β] [Fintype α']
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

private theorem reindex_lift_cl {G X : Type*} [Fintype G] [Fintype X]
    {w' h' : ℕ} [NeZero w'] [NeZero h']
    (L₀ : Matrix (TorusVertex w' h' → G × G × G × G) (TorusVertex w' h' → X × X × X × X) ℂ)
    (ψX : (TorusVertex w' h' → X × X × X × X) → ℂ)
    (ψG : (TorusVertex w' h' → G × G × G × G) → ℂ)
    (ψF : (TorusVertex w' h' → Fin (Fintype.card G ^ 4)) → ℂ)
    (hF : ∀ σ, ψF σ = ψG fun v ↦ (regularFourTupleFinEquiv G).symm (σ v))
    (h1 : L₀ *ᵥ ψX = ψG) (h2 : L₀ᴴ *ᵥ ψG = ψX) :
    let L := Matrix.reindex (Equiv.piCongrRight fun _ : TorusVertex w' h' ↦
      regularFourTupleFinEquiv G) (Equiv.refl _) L₀
    L *ᵥ ψX = ψF ∧ Lᴴ *ᵥ ψF = ψX := by
  let e := Equiv.piCongrRight fun _ : TorusVertex w' h' ↦ regularFourTupleFinEquiv G
  constructor
  · funext σ; simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.refl_symm, Equiv.refl_apply, hF]
    exact congrFun h1 (e.symm σ)
  · rw [Matrix.conjTranspose_reindex]; funext σ
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.refl_symm, hF]
    rw [← e.sum_comp]
    simpa only [e, Equiv.piCongrRight_apply, Pi.map_apply, Equiv.symm_apply_apply,
      Equiv.refl_apply, Matrix.mulVec, dotProduct] using congrFun h2 σ

private theorem regularAveraging_scale_eq_one {w h : ℕ} [NeZero w] [NeZero h]
    {c : ℝ} (hc : 0 < c) {ι : (Fin 4 → G) ↪ (Fin 3 → Fin (Fintype.card G ^ 4))}
    {Uloc : Matrix.unitaryGroup (Fin 4 → Fin (Fintype.card G ^ 4)) ℂ}
    (hω : ‖twoByTwoEmbeddedBellState (width := w) (height := h) ι‖ = 1)
    (hRpow : multRegOpenNetScale G 1 (TorusVertex w h) (TorusLabelledBond w h) c =
      Real.sqrt ((Fintype.card G : ℝ) * c) ^ (3 * (w * h)))
    (hstep : openNetRenormUnitary (kitaevPeriodicTilingEquiv (width := w) (height := h)) Uloc
        (WithLp.toLp 2 (torusGClosure (width := w * 2) (height := h * 2) (leftRegularMatrix G)
          (fun t r b l ↦ regularAveragingFourLegSite G ![t, r, b, l]) 1 1)) =
      (multRegOpenNetScale G 1 (TorusVertex w h) (TorusLabelledBond w h) c : ℂ) •
        physicalStateProduct
          (WithLp.toLp 2 (torusGClosure (width := w) (height := h) (leftRegularMatrix G)
            (fun t r b l ↦ regularAveragingFourLegSite G ![t, r, b, l]) 1 1))
          (twoByTwoEmbeddedBellState (width := w) (height := h) ι)) :
    c = 1 := by
  classical
  let eG := regularFourTupleFinEquiv G
  have hnormEq := congrArg (fun v ↦ ‖v‖ ^ 2) hstep
  rw [(openNetRenormUnitary _ Uloc).norm_map, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (multRegOpenNetScale_pos (G := G) (r := 1)
      (V := TorusVertex w h) (E := TorusLabelledBond w h) hc).le, mul_pow,
    norm_physicalStateProduct, hω, mul_one, hRpow, ← pow_mul, mul_comm (3 * (w * h)) 2, pow_mul,
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ Fintype.card G * c)] at hnormEq
  have hnf {w' h' : ℕ} [NeZero w'] [NeZero h'] :
      ‖WithLp.toLp 2 (torusGClosure (width := w') (height := h') (leftRegularMatrix G)
        (fun t r b l ↦ regularAveragingFourLegSite G ![t, r, b, l]) 1 1)‖ ^ 2 =
      (Fintype.card G : ℝ) ^ (w' * h' + 1) := by
    let eT := Equiv.piCongrRight fun _ : TorusVertex w' h' ↦ eG
    rw [EuclideanSpace.norm_sq_eq]
    have hreg_eq (σ : TorusVertex w' h' → Fin (Fintype.card G ^ 4)) :
        torusGClosure (width := w') (height := h') (leftRegularMatrix G)
            (fun t r b l ↦ regularAveragingFourLegSite G ![t, r, b, l]) 1 1 σ =
          torusGClosure (width := w') (height := h') (leftRegularMatrix G)
            (averagingSite (leftRegularMatrix G)) 1 1 (fun v ↦ eG.symm (σ v)) := rfl
    have hsum : (∑ σ, ‖torusGClosure (width := w') (height := h') (leftRegularMatrix G)
          (fun t r b l ↦ regularAveragingFourLegSite G ![t, r, b, l]) 1 1 σ‖ ^ 2) =
        (star (torusGClosure (width := w') (height := h') (leftRegularMatrix G)
          (averagingSite (leftRegularMatrix G)) 1 1) ⬝ᵥ
          torusGClosure (width := w') (height := h') (leftRegularMatrix G)
          (averagingSite (leftRegularMatrix G)) 1 1).re := by
      rw [← eT.sum_comp]
      simp only [hreg_eq, eT, Equiv.piCongrRight_apply, Pi.map_apply, Equiv.symm_apply_apply,
        dotProduct, Pi.star_apply, Complex.re_sum, RCLike.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hsum]
    have hH : torusHorizontalClosure (leftRegularMatrix G) (1 : G)
        (width := w') (height := h') = 1 := funext fun _ ↦ by simp [torusHorizontalClosure]
    have hV : torusVerticalClosure (leftRegularMatrix G) (1 : G)
        (width := w') (height := h') = 1 := funext fun _ ↦ by simp [torusVerticalClosure]
    have hre := congrArg Complex.re
      (torusBondNetwork_regular_averagingSite_norm (G := G) (width := w') (height := h'))
    have hψeq : torusGClosure (width := w') (height := h') (leftRegularMatrix G)
        (averagingSite (leftRegularMatrix G)) 1 1 =
        fun σ ↦ torusBondNetwork (fun v t ↦ averagingSite (leftRegularMatrix G)
          t.1 t.2.1 t.2.2.1 t.2.2.2 (σ v)) 1 1 :=
      funext fun σ ↦ by simp only [torusGClosure, hH, hV]
    rw [hψeq]
    simpa only [TorusVertex, ← Complex.ofReal_natCast, Fintype.card_prod, ZMod.card,
      ← Complex.ofReal_pow, Complex.ofReal_re] using hre
  rw [hnf, hnf] at hnormEq
  have hGpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hexp : 0 < 3 * (w * h) := by have := NeZero.pos w; have := NeZero.pos h; positivity
  have hpow : c ^ (3 * (w * h)) = 1 := by
    have hGpow : (Fintype.card G : ℝ) ^ (w * 2 * (h * 2) + 1) =
        (Fintype.card G : ℝ) ^ (3 * (w * h)) * (Fintype.card G : ℝ) ^ (w * h + 1) := by
      rw [← pow_add]; congr 1; ring
    rw [hGpow, mul_pow, mul_assoc] at hnormEq
    have hne : (Fintype.card G : ℝ) ^ (3 * (w * h)) * (Fintype.card G : ℝ) ^ (w * h + 1) ≠ 0 :=
      by positivity
    exact mul_right_cancel₀ hne (by linarith only [hnormEq])
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact absurd hpow (ne_of_lt (pow_lt_one₀ hc.le hlt hexp.ne'))
  · exact absurd hpow (ne_of_gt (one_lt_pow₀ hgt hexp.ne'))

omit [Group G] [DecidableEq G] [DecidableEq X] in
private theorem semiRegularTwoByTwoRenorm_contraction {w h : ℕ} [NeZero w] [NeZero h]
    {B : Matrix (G × G) (X × X) ℂ}
    (Uloc : Matrix.unitaryGroup (Fin 4 → Fin (Fintype.card G ^ 4)) ℂ)
    (hLf0_n : ∀ v : EuclideanSpace ℂ (TorusVertex (w * 2) (h * 2) → X × X × X × X),
      ‖WithLp.toLp 2 (torusBondLiftMatrix (w * 2) (h * 2) B *ᵥ v.ofLp)‖ ≤ ‖v‖)
    (hLfh0_n : ∀ v : EuclideanSpace ℂ (TorusVertex (w * 2) (h * 2) → G × G × G × G),
      ‖WithLp.toLp 2 ((torusBondLiftMatrix (w * 2) (h * 2) B)ᴴ *ᵥ v.ofLp)‖ ≤ ‖v‖)
    (hLc0_n : ∀ v : EuclideanSpace ℂ (TorusVertex w h → X × X × X × X),
      ‖WithLp.toLp 2 (torusBondLiftMatrix w h B *ᵥ v.ofLp)‖ ≤ ‖v‖)
    (hLch0_n : ∀ v : EuclideanSpace ℂ (TorusVertex w h → G × G × G × G),
      ‖WithLp.toLp 2 ((torusBondLiftMatrix w h B)ᴴ *ᵥ v.ofLp)‖ ≤ ‖v‖) :
    let M := semiRegularTwoByTwoRenormMatrix w h B Uloc
    (∀ v : EuclideanSpace ℂ (TorusVertex (w * 2) (h * 2) → X × X × X × X),
      ‖WithLp.toLp 2 (M *ᵥ v.ofLp)‖ ≤ ‖v‖) ∧
    (∀ v : EuclideanSpace ℂ ((TorusVertex w h → X × X × X × X) ×
        (TorusVertex w h → Fin 3 → Fin (Fintype.card G ^ 4))),
      ‖WithLp.toLp 2 (Mᴴ *ᵥ v.ofLp)‖ ≤ ‖v‖) := by
  classical
  dsimp only
  let tile := kitaevPeriodicTilingEquiv (width := w) (height := h)
  let eGc := Equiv.piCongrRight fun _ : TorusVertex w h ↦ regularFourTupleFinEquiv G
  let eGf := Equiv.piCongrRight fun _ : TorusVertex (w * 2) (h * 2) ↦ regularFourTupleFinEquiv G
  let Lf := Matrix.reindex eGf (Equiv.refl _) (torusBondLiftMatrix (w * 2) (h * 2) B)
  let Lc := Matrix.reindex eGc (Equiv.refl _) (torusBondLiftMatrix w h B)
  let Mreg := twoByTwoDepthOneRenormMatrix tile (fun _ ↦ Uloc)
  have hMreg_lin : Matrix.toEuclideanLin Mreg = (openNetRenormUnitary tile Uloc).toLinearMap :=
    LinearEquiv.apply_symm_apply _ _
  have hMreg_adj := toEuclideanLin_conjTranspose_of_isometryEquiv
    (openNetRenormUnitary tile Uloc) Mreg hMreg_lin
  have hM_eq : semiRegularTwoByTwoRenormMatrix w h B Uloc =
      (Lcᴴ ⊗ₖ (1 : Matrix _ _ ℂ)) * Mreg * Lf := by
    simp only [semiRegularTwoByTwoRenormMatrix, Lf, Lc, Mreg, tile, eGc, eGf,
      Matrix.conjTranspose_reindex]
  have hMh_eq : (semiRegularTwoByTwoRenormMatrix w h B Uloc)ᴴ =
      Lfᴴ * Mregᴴ * (Lc ⊗ₖ (1 : Matrix _ _ ℂ)) := by
    rw [hM_eq]; simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one, Matrix.mul_assoc]
  have hMreg_n (v : EuclideanSpace ℂ (TorusVertex (w * 2) (h * 2) → Fin (Fintype.card G ^ 4))) :
      ‖WithLp.toLp 2 (Mreg *ᵥ v.ofLp)‖ ≤ ‖v‖ := by
    change ‖Matrix.toEuclideanLin Mreg v‖ ≤ ‖v‖
    rw [hMreg_lin]; exact (openNetRenormUnitary tile Uloc).norm_map v |>.le
  have hMregh_n (v : EuclideanSpace ℂ ((TorusVertex w h → Fin (Fintype.card G ^ 4)) ×
      (TorusVertex w h → Fin 3 → Fin (Fintype.card G ^ 4)))) :
      ‖WithLp.toLp 2 (Mregᴴ *ᵥ v.ofLp)‖ ≤ ‖v‖ := by
    change ‖Matrix.toEuclideanLin Mregᴴ v‖ ≤ ‖v‖
    rw [hMreg_adj]; exact (openNetRenormUnitary tile Uloc).symm.norm_map v |>.le
  refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
  · rw [hM_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact (norm_kronecker_one_mulVec_le Lcᴴ
      (fun u ↦ by rw [Matrix.conjTranspose_reindex]; exact norm_reindex_mulVec _ _ _ hLch0_n u)
      (WithLp.toLp 2 (Mreg *ᵥ (Lf *ᵥ v.ofLp)))).trans
      ((hMreg_n (WithLp.toLp 2 (Lf *ᵥ v.ofLp))).trans (norm_reindex_mulVec _ _ _ hLf0_n v))
  · rw [hMh_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    let v₁ : EuclideanSpace ℂ ((TorusVertex w h → Fin (Fintype.card G ^ 4)) ×
        (TorusVertex w h → Fin 3 → Fin (Fintype.card G ^ 4))) :=
      WithLp.toLp 2 ((Lc ⊗ₖ (1 : Matrix _ _ ℂ)) *ᵥ v.ofLp)
    exact (show ‖WithLp.toLp 2 (Lfᴴ *ᵥ (WithLp.toLp 2 (Mregᴴ *ᵥ v₁.ofLp)).ofLp)‖ ≤
        ‖WithLp.toLp 2 (Mregᴴ *ᵥ v₁.ofLp)‖ by
      rw [Matrix.conjTranspose_reindex]; exact norm_reindex_mulVec _ _ _ hLfh0_n _).trans
      ((hMregh_n v₁).trans (norm_kronecker_one_mulVec_le Lc (norm_reindex_mulVec _ _ _ hLc0_n) v))

private theorem coherent_transport_of_basis {α β γ ι : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype ι]
    (M : Matrix (β × γ) α ℂ) (ψf : ι → EuclideanSpace ℂ α) (ψc : ι → EuclideanSpace ℂ β)
    (Ω : EuclideanSpace ℂ γ) (hω : ‖Ω‖ = 1) {R : ℝ} (hRpos : 0 < R)
    (hfwd : ∀ p, WithLp.toLp 2 (M *ᵥ (ψf p).ofLp) = (R : ℂ) • physicalStateProduct (ψc p) Ω)
    (hinv : ∀ p, WithLp.toLp 2 (Mᴴ *ᵥ (physicalStateProduct (ψc p) Ω).ofLp) = (R : ℂ)⁻¹ • ψf p) :
    (∀ z : ι → ℂ,
      WithLp.toLp 2 (M *ᵥ (∑ p, z p • ψf p).ofLp) =
        (R : ℂ) • physicalStateProduct (∑ p, z p • ψc p) Ω ∧
      WithLp.toLp 2 (Mᴴ *ᵥ (physicalStateProduct (∑ p, z p • ψc p) Ω).ofLp) =
        (R : ℂ)⁻¹ • ∑ p, z p • ψf p) ∧
    (∀ z₁ z₂ : ι → ℂ,
      ⟪WithLp.toLp 2 (M *ᵥ (∑ p, z₁ p • ψf p).ofLp),
        WithLp.toLp 2 (M *ᵥ (∑ p, z₂ p • ψf p).ofLp)⟫_ℂ =
      ⟪∑ p, z₁ p • ψf p, ∑ p, z₂ p • ψf p⟫_ℂ) ∧
    (∀ z : ι → ℂ, ‖∑ p, z p • ψf p‖ = R * ‖∑ p, z p • ψc p‖) := by
  have hsmul (a : ℂ) (v : EuclideanSpace ℂ β) :
      physicalStateProduct (a • v) Ω = a • physicalStateProduct v Ω :=
    WithLp.ofLp_injective 2 <| funext fun _ ↦ by simp [physicalStateProduct, mul_assoc]
  have hsum (f : ι → EuclideanSpace ℂ β) :
      physicalStateProduct (∑ p, f p) Ω = ∑ p, physicalStateProduct (f p) Ω :=
    map_sum (physicalStateProductRight Ω) f Finset.univ
  have hcoh (z : ι → ℂ) :
      WithLp.toLp 2 (M *ᵥ (∑ p, z p • ψf p).ofLp) =
        (R : ℂ) • physicalStateProduct (∑ p, z p • ψc p) Ω ∧
      WithLp.toLp 2 (Mᴴ *ᵥ (physicalStateProduct (∑ p, z p • ψc p) Ω).ofLp) =
        (R : ℂ)⁻¹ • ∑ p, z p • ψf p := by
    constructor
    · rw [WithLp.ofLp_sum, Matrix.mulVec_sum, WithLp.toLp_sum, hsum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [WithLp.ofLp_smul, Matrix.mulVec_smul, WithLp.toLp_smul, hfwd p, hsmul, smul_comm]
    · rw [hsum, WithLp.ofLp_sum, Matrix.mulVec_sum, WithLp.toLp_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [hsmul, WithLp.ofLp_smul, Matrix.mulVec_smul, WithLp.toLp_smul, hinv p, smul_comm]
  have hiso (z₁ z₂ : ι → ℂ) :
      ⟪WithLp.toLp 2 (M *ᵥ (∑ p, z₁ p • ψf p).ofLp),
        WithLp.toLp 2 (M *ᵥ (∑ p, z₂ p • ψf p).ofLp)⟫_ℂ =
      ⟪∑ p, z₁ p • ψf p, ∑ p, z₂ p • ψf p⟫_ℂ := by
    have hadj : ⟪WithLp.toLp 2 (M *ᵥ (∑ p, z₁ p • ψf p).ofLp),
        WithLp.toLp 2 (M *ᵥ (∑ p, z₂ p • ψf p).ofLp)⟫_ℂ =
        ⟪∑ p, z₁ p • ψf p,
          WithLp.toLp 2 (Mᴴ *ᵥ (WithLp.toLp 2 (M *ᵥ (∑ p, z₂ p • ψf p).ofLp)).ofLp)⟫_ℂ := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct]
      rw [dotProduct_comm, dotProduct_comm (Mᴴ *ᵥ _)]
      have h := (Matrix.star_dotProduct_mulVec (A := Mᴴ) (x := (∑ p, z₁ p • ψf p).ofLp)
        (y := M *ᵥ (∑ p, z₂ p • ψf p).ofLp)).symm
      simpa only [Matrix.conjTranspose_conjTranspose] using h
    rw [hadj, (hcoh z₂).1, WithLp.ofLp_smul, Matrix.mulVec_smul, WithLp.toLp_smul, (hcoh z₂).2,
      smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hRpos.ne'), one_smul]
  refine ⟨hcoh, hiso, fun z ↦ (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_⟩
  have h1 := congrArg RCLike.re (hiso z z)
  rw [← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
    ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), (hcoh z).1, norm_smul,
    Complex.norm_real, Real.norm_of_nonneg hRpos.le, norm_physicalStateProduct, hω, mul_one] at h1
  exact h1.symm

omit [DecidableEq G] in
/-- **All-period (`w, h ≥ 1`) exact constant-depth local `2 × 2` RG for arbitrary unitary
semi-regular `Θ`-weighted PEPS:** composes fine bondwise partial isometry `L_f`, depth-1 regular
unitary `M_reg`, and coarse adjoint `L_cᴴ ⊗ I_anc` to obtain a contraction `M` (`‖M v‖ ≤ ‖v‖`,
`‖Mᴴ v‖ ≤ ‖v‖`), unit Bell ancilla `Ω` (`‖Ω‖ = 1`), and exact closed-form scale `R = (√|G|)^{3 w h}`
transporting every closure `(g, h')` and arbitrary coherent superposition bidirectionally and
isometrically. Source: SCP10, Observations 6.5–6.6, Definition 5.6, §7 (`paper_v3.tex`,
lines 1818–1915, 2938–3019). -/
theorem exists_semiRegularTwoByTwoRenormalization_torus {w h : ℕ} [NeZero w] [NeZero h]
    (U : G →* Matrix X X ℂ) (hU : ∀ g, U g ∈ Matrix.unitaryGroup X ℂ)
    (hSemi : Representation.IsSemiRegular (Matrix.toLinAlgEquiv'.toMonoidHom.comp U)) :
    let ψf := fun g h' ↦ WithLp.toLp 2 (torusGClosure (width := w * 2) (height := h * 2) U
      (thetaWeightedAveragingSite U) g h')
    let ψc := fun g h' ↦ WithLp.toLp 2 (torusGClosure (width := w) (height := h) U
      (thetaWeightedAveragingSite U) g h')
    let R := Real.sqrt (Fintype.card G : ℝ) ^ (3 * (w * h))
    ∃ (B : Matrix (G × G) (X × X) ℂ) (ι : (Fin 4 → G) ↪ (Fin 3 → Fin (Fintype.card G ^ 4)))
      (Uloc : Matrix.unitaryGroup (Fin 4 → Fin (Fintype.card G ^ 4)) ℂ),
      let M := semiRegularTwoByTwoRenormMatrix w h B Uloc
      let Ω := twoByTwoEmbeddedBellState (width := w) (height := h) ι
      (∀ v : EuclideanSpace ℂ (TorusVertex (w * 2) (h * 2) → X × X × X × X),
          ‖WithLp.toLp 2 (M *ᵥ v.ofLp)‖ ≤ ‖v‖) ∧
        (∀ v : EuclideanSpace ℂ ((TorusVertex w h → X × X × X × X) ×
            (TorusVertex w h → Fin 3 → Fin (Fintype.card G ^ 4))),
          ‖WithLp.toLp 2 (Mᴴ *ᵥ v.ofLp)‖ ≤ ‖v‖) ∧ ‖Ω‖ = 1 ∧
        (∀ g h', ψf g h' ≠ 0 ∧ ψc g h' ≠ 0 ∧
          WithLp.toLp 2 (M *ᵥ (ψf g h').ofLp) = (R : ℂ) • physicalStateProduct (ψc g h') Ω ∧
          WithLp.toLp 2 (Mᴴ *ᵥ (physicalStateProduct (ψc g h') Ω).ofLp) = (R : ℂ)⁻¹ • ψf g h' ∧
          WithLp.toLp 2 (M *ᵥ ((‖ψf g h'‖ : ℂ)⁻¹ • ψf g h').ofLp) =
            physicalStateProduct ((‖ψc g h'‖ : ℂ)⁻¹ • ψc g h') Ω ∧
          WithLp.toLp 2 (Mᴴ *ᵥ (physicalStateProduct ((‖ψc g h'‖ : ℂ)⁻¹ • ψc g h') Ω).ofLp) =
            (‖ψf g h'‖ : ℂ)⁻¹ • ψf g h') ∧
        (∀ z : G × G → ℂ,
          let x := ∑ p, z p • ψf p.1 p.2; let y := ∑ p, z p • ψc p.1 p.2
          WithLp.toLp 2 (M *ᵥ x.ofLp) = (R : ℂ) • physicalStateProduct y Ω ∧
            WithLp.toLp 2 (Mᴴ *ᵥ (physicalStateProduct y Ω).ofLp) = (R : ℂ)⁻¹ • x ∧
            (x ≠ 0 ↔ y ≠ 0) ∧
            WithLp.toLp 2 (M *ᵥ ((‖x‖ : ℂ)⁻¹ • x).ofLp) =
              physicalStateProduct ((‖y‖ : ℂ)⁻¹ • y) Ω) ∧
        (∀ z₁ z₂ : G × G → ℂ,
          let x₁ := ∑ p, z₁ p • ψf p.1 p.2; let x₂ := ∑ p, z₂ p • ψf p.1 p.2
          ⟪WithLp.toLp 2 (M *ᵥ x₁.ofLp), WithLp.toLp 2 (M *ᵥ x₂.ofLp)⟫_ℂ = ⟪x₁, x₂⟫_ℂ) := by
  classical
  dsimp only
  obtain ⟨K, d, m, J_m, J_d, x, _, _, hJm, hJd, _, _, _, _, hJm_x, hJd_x, _, _⟩ :=
    exists_semiRegularSingleBondPartialIsometry U hU hSemi
  let B : Matrix (G × G) (X × X) ℂ := J_d * J_mᴴ
  have haReg := isGIsometric_regularAveragingFourLegSite (G := G)
  obtain ⟨c, hc, ι₁, Uloc, _, hω₁, hRpow₁, hregCl₁, _⟩ :=
    exists_multRegTwoByTwoAmbientUnitary_torus (w := w) (h := h)
      (multRegOneSite (regularAveragingFourLegSite G)) (isGIsometric_multRegOneSite haReg)
  let ι : (Fin 4 → G) ↪ (Fin 3 → Fin (Fintype.card G ^ 4)) :=
    ((Equiv.refl (Fin 4)).arrowCongr (multRegOneEquiv G)).toEmbedding.trans ι₁
  have hι_eq : multRegOneEmb ι = ι₁ := by
    refine Function.Embedding.ext fun η ↦ ?_
    change ι₁ (fun i ↦ ((η i).1, 0)) = ι₁ η
    congr 1; funext i; exact Prod.ext rfl (Subsingleton.elim _ _)
  have hω : ‖twoByTwoEmbeddedBellState (width := w) (height := h) ι‖ = 1 := by
    simpa only [twoByTwoEmbeddedBellState, hι_eq] using hω₁
  have hRpow : multRegOpenNetScale G 1 (TorusVertex w h) (TorusLabelledBond w h) c =
      Real.sqrt ((Fintype.card G : ℝ) * c) ^ (3 * (w * h)) := by
    simpa only [Nat.cast_one, one_pow, one_mul] using hRpow₁
  let tile := kitaevPeriodicTilingEquiv (width := w) (height := h)
  have hregCl (g k : G) := by
    simpa only [torusGClosure_multRegOneSite, ← hι_eq] using hregCl₁ g k
  let eG := regularFourTupleFinEquiv G
  have hreg_eq {w' h' : ℕ} [NeZero w'] [NeZero h'] (g k : G)
      (σ : TorusVertex w' h' → Fin (Fintype.card G ^ 4)) :
      torusGClosure (width := w') (height := h') (leftRegularMatrix G)
          (fun t r b l ↦ regularAveragingFourLegSite G ![t, r, b, l]) g k σ =
        torusGClosure (width := w') (height := h') (leftRegularMatrix G)
          (averagingSite (leftRegularMatrix G)) g k (fun v ↦ eG.symm (σ v)) := rfl
  have hc1 : c = 1 := regularAveraging_scale_eq_one hc hω hRpow (hregCl 1 1).2.2.1
  subst hc1
  let eGc := Equiv.piCongrRight fun _ : TorusVertex w h ↦ eG
  let eGf := Equiv.piCongrRight fun _ : TorusVertex (w * 2) (h * 2) ↦ eG
  let Lf := Matrix.reindex eGf (Equiv.refl _) (torusBondLiftMatrix (w * 2) (h * 2) B)
  let Lc := Matrix.reindex eGc (Equiv.refl _) (torusBondLiftMatrix w h B)
  let Mreg := twoByTwoDepthOneRenormMatrix tile (fun _ ↦ Uloc)
  let M := semiRegularTwoByTwoRenormMatrix w h B Uloc
  let Ω := twoByTwoEmbeddedBellState (width := w) (height := h) ι
  let R := Real.sqrt (Fintype.card G : ℝ) ^ (3 * (w * h))
  have hRpos : 0 < R := pow_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) _
  have hReq : multRegOpenNetScale G 1 (TorusVertex w h) (TorusLabelledBond w h) 1 = R := by
    rw [hRpow, mul_one]
  obtain ⟨hLf0_n, hLfh0_n, hLf0_cl, _⟩ :=
    torusBondLiftMatrix_closure_transport (w := w * 2) (h := h * 2) hJm hJd hJm_x hJd_x
  obtain ⟨hLc0_n, hLch0_n, hLc0_cl, _⟩ :=
    torusBondLiftMatrix_closure_transport (w := w) (h := h) hJm hJd hJm_x hJd_x
  obtain ⟨hM_n, hMh_n⟩ := semiRegularTwoByTwoRenorm_contraction Uloc hLf0_n hLfh0_n hLc0_n hLch0_n
  have hMreg_lin : Matrix.toEuclideanLin Mreg = (openNetRenormUnitary tile Uloc).toLinearMap :=
    LinearEquiv.apply_symm_apply _ _
  have hMreg_adj := toEuclideanLin_conjTranspose_of_isometryEquiv
    (openNetRenormUnitary tile Uloc) Mreg hMreg_lin
  have hM_eq : M = (Lcᴴ ⊗ₖ (1 : Matrix _ _ ℂ)) * Mreg * Lf := by
    simp only [M, semiRegularTwoByTwoRenormMatrix, Lf, Lc, Mreg, tile, eGc, eGf, eG,
      Matrix.conjTranspose_reindex]
  have hMh_eq : Mᴴ = Lfᴴ * Mregᴴ * (Lc ⊗ₖ (1 : Matrix _ _ ℂ)) := by
    rw [hM_eq]; simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one, Matrix.mul_assoc]
  let ψf := fun g h' ↦ WithLp.toLp 2 (torusGClosure (width := w * 2) (height := h * 2) U
    (thetaWeightedAveragingSite U) g h')
  let ψc := fun g h' ↦ WithLp.toLp 2 (torusGClosure (width := w) (height := h) U
    (thetaWeightedAveragingSite U) g h')
  let ψrf := fun g h' ↦ WithLp.toLp 2 (torusGClosure (width := w * 2) (height := h * 2)
    (leftRegularMatrix G) (fun t r b l ↦ regularAveragingFourLegSite G ![t, r, b, l]) g h')
  let ψrc := fun g h' ↦ WithLp.toLp 2 (torusGClosure (width := w) (height := h)
    (leftRegularMatrix G) (fun t r b l ↦ regularAveragingFourLegSite G ![t, r, b, l]) g h')
  have hLf_cl (g h' : G) : Lf *ᵥ (ψf g h').ofLp = (ψrf g h').ofLp ∧
      Lfᴴ *ᵥ (ψrf g h').ofLp = (ψf g h').ofLp :=
    reindex_lift_cl _ _ _ _ (hreg_eq g h') (hLf0_cl g h').1 (hLf0_cl g h').2.1
  have hLc_cl (g h' : G) : Lc *ᵥ (ψc g h').ofLp = (ψrc g h').ofLp ∧
      Lcᴴ *ᵥ (ψrc g h').ofLp = (ψc g h').ofLp :=
    reindex_lift_cl _ _ _ _ (hreg_eq g h') (hLc0_cl g h').1 (hLc0_cl g h').2.1
  have hMreg_fwd (g h' : G) :
      WithLp.toLp 2 (Mreg *ᵥ (ψrf g h').ofLp) = (R : ℂ) • physicalStateProduct (ψrc g h') Ω := by
    change Matrix.toEuclideanLin Mreg (ψrf g h') = _
    rw [hMreg_lin, ← hReq]; exact (hregCl g h').2.2.1
  have hMreg_inv (g h' : G) :
      WithLp.toLp 2 (Mregᴴ *ᵥ (physicalStateProduct (ψrc g h') Ω).ofLp) =
        (R : ℂ)⁻¹ • ψrf g h' := by
    change Matrix.toEuclideanLin Mregᴴ (physicalStateProduct (ψrc g h') Ω) = _
    rw [hMreg_adj, ← hReq]; exact (hregCl g h').2.2.2.1
  have hfwd (g h' : G) :
      WithLp.toLp 2 (M *ᵥ (ψf g h').ofLp) = (R : ℂ) • physicalStateProduct (ψc g h') Ω := by
    have h1 := congrArg WithLp.ofLp (hMreg_fwd g h'); rw [WithLp.ofLp_toLp] at h1
    have h2 : WithLp.toLp 2 (Lcᴴ *ᵥ (ψrc g h').ofLp) = ψc g h' :=
      WithLp.ofLp_injective 2 (hLc_cl g h').2
    rw [hM_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, (hLf_cl g h').1, h1,
      WithLp.ofLp_smul, Matrix.mulVec_smul, WithLp.toLp_smul,
      mulVec_kronecker_one_physicalStateProduct, h2]
  have hinv (g h' : G) :
      WithLp.toLp 2 (Mᴴ *ᵥ (physicalStateProduct (ψc g h') Ω).ofLp) = (R : ℂ)⁻¹ • ψf g h' := by
    have h1 : (Lc ⊗ₖ (1 : Matrix _ _ ℂ)) *ᵥ (physicalStateProduct (ψc g h') Ω).ofLp =
        (physicalStateProduct (ψrc g h') Ω).ofLp := by
      have h := congrArg WithLp.ofLp (mulVec_kronecker_one_physicalStateProduct Lc (ψc g h') Ω)
      simpa only [WithLp.ofLp_toLp, (hLc_cl g h').1] using h
    have h2 := congrArg WithLp.ofLp (hMreg_inv g h'); rw [WithLp.ofLp_toLp] at h2
    have h3 : WithLp.toLp 2 (Lfᴴ *ᵥ (ψrf g h').ofLp) = ψf g h' :=
      WithLp.ofLp_injective 2 (hLf_cl g h').2
    rw [hMh_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1, h2,
      WithLp.ofLp_smul, Matrix.mulVec_smul, WithLp.toLp_smul, h3]
  have hsmul_prod (a : ℂ) (v : EuclideanSpace ℂ (TorusVertex w h → X × X × X × X)) :
      physicalStateProduct (a • v) Ω = a • physicalStateProduct v Ω :=
    WithLp.ofLp_injective 2 <| funext fun _ ↦ by simp [physicalStateProduct, mul_assoc]
  obtain ⟨hcoh, hiso, hnorm_coh⟩ := coherent_transport_of_basis M
    (fun p : G × G ↦ ψf p.1 p.2) (fun p : G × G ↦ ψc p.1 p.2) Ω hω hRpos
    (fun p ↦ hfwd p.1 p.2) (fun p ↦ hinv p.1 p.2)
  have hne_f (g h' : G) : ψf g h' ≠ 0 := fun h0 ↦
    (hregCl g h').1 (WithLp.ofLp_injective 2 (by
      rw [← (hLf_cl g h').1, congrArg WithLp.ofLp h0, WithLp.ofLp_zero, Matrix.mulVec_zero]; rfl))
  have hne_c (g h' : G) : ψc g h' ≠ 0 := fun h0 ↦
    (hregCl g h').2.1 (WithLp.ofLp_injective 2 (by
      rw [← (hLc_cl g h').1, congrArg WithLp.ofLp h0, WithLp.ofLp_zero, Matrix.mulVec_zero]; rfl))
  refine ⟨B, ι, Uloc, hM_n, hMh_n, hω, fun g h' ↦ ?_, fun z ↦ ?_, hiso⟩
  · have hn : ‖ψf g h'‖ = R * ‖ψc g h'‖ := by
      simpa only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] using hnorm_coh (Pi.single (g, h') 1)
    have hnormF : WithLp.toLp 2 (M *ᵥ ((‖ψf g h'‖ : ℂ)⁻¹ • ψf g h').ofLp) =
        physicalStateProduct ((‖ψc g h'‖ : ℂ)⁻¹ • ψc g h') Ω := by
      rw [WithLp.ofLp_smul, Matrix.mulVec_smul, WithLp.toLp_smul, hfwd g h', smul_smul, hn,
        Complex.ofReal_mul, mul_inv, mul_comm (R : ℂ)⁻¹, mul_assoc,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hRpos.ne'), mul_one, hsmul_prod]
    have hnormI : WithLp.toLp 2 (Mᴴ *ᵥ (physicalStateProduct
        ((‖ψc g h'‖ : ℂ)⁻¹ • ψc g h') Ω).ofLp) = (‖ψf g h'‖ : ℂ)⁻¹ • ψf g h' := by
      rw [hsmul_prod, WithLp.ofLp_smul, Matrix.mulVec_smul, WithLp.toLp_smul, hinv g h', smul_smul,
        hn, Complex.ofReal_mul, mul_inv, mul_comm (R : ℂ)⁻¹]
    exact ⟨hne_f g h', hne_c g h', hfwd g h', hinv g h', hnormF, hnormI⟩
  · refine ⟨(hcoh z).1, (hcoh z).2, ?_, ?_⟩
    · constructor <;> intro h0 h1 <;> apply h0
      · exact norm_eq_zero.mp (by rw [hnorm_coh z, h1, norm_zero, mul_zero])
      · have h2 := hnorm_coh z; rw [h1, norm_zero] at h2
        exact norm_eq_zero.mp ((mul_eq_zero.mp h2.symm).resolve_left hRpos.ne')
    · by_cases hy : ∑ p, z p • ψc p.1 p.2 = 0
      · have hx : ∑ p, z p • ψf p.1 p.2 = 0 := by
          rw [← norm_eq_zero, hnorm_coh z, hy, norm_zero, mul_zero]
        rw [hx, hy]; simp only [smul_zero, WithLp.ofLp_zero, Matrix.mulVec_zero]
        apply WithLp.ofLp_injective 2; funext _; simp [physicalStateProduct]
      · rw [WithLp.ofLp_smul, Matrix.mulVec_smul, WithLp.toLp_smul, (hcoh z).1, smul_smul,
          hnorm_coh z, Complex.ofReal_mul, mul_inv, mul_comm (R : ℂ)⁻¹, mul_assoc,
          inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hRpos.ne'), mul_one, hsmul_prod]

end SemiRegularTwoByTwoRG
end TNLean.PEPS
