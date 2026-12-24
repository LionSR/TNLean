/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Entropy.RegionalReset
public import QICLean.ManyBody.Hamiltonian.PlaneLocalization
public import QICLean.ManyBody.Hamiltonian.RectangleInteraction
import QICLean.Analysis.Parameter.LocalizationParameters
import TNLean.PEPS.Approximation.DoubledHamiltonian.SwappedSquareHamiltonian
import QICLean.Spectral.Perturbation.ResidualComparison
import QICLean.Analysis.Norm.KroneckerOperatorNorm
import QICLean.Analysis.Norm.L2OpNormReindex
import QICLean.Spectral.Filter.Gaussian.Reindex

/-!
# A supported Gaussian buffer operator for the square Hamiltonian

The original square Hamiltonian and its actual partial swap determine the two
generators. The canonical regional split identifies the grouped buffer operator
with its lift from the physical complement. The resulting supported integral
uses the actual projected relative evolution and the original Gaussian measure.

Source: OpenAI, *Polynomial PEPS approximation of gapped square-grid ground states*,
September 24, 2026, `02-information.tex`, lines 498–564,
`eq:info-operator-localization` and `eq:info-local-two-sided`, revision
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
-/

@[expose] public section

open ManyBody (Edge SquareLatticeVertex squareLatticeGraph SquareInteraction)

open Matrix MeasureTheory ProbabilityTheory QuantumCircuit
open scoped BigOperators Kronecker Matrix.Norms.L2Operator NNReal

namespace TNLean.PEPS.Approximation

/-- The localization prefactor `2 C₀(1)` for the doubled square Hamiltonian: twice the
graph-ball prefactor at range one. Its value is `64 e^{3/2} / (1 - e^{-1/2})`
(`squareLocalizationPrefactor_eq`).
Source: the constant `C` of `eq:info-lr` and `eq:info-operator-localization`,
polynomial-PEPS `02-information.tex`, lines 486–508. -/
noncomputable def squareLocalizationPrefactor : ℝ :=
  2 * ManyBody.graphBallLocalizationPrefactor 1

/-- The localization velocity of the doubled square Hamiltonian with interaction bound `J`:
the graph-ball velocity at range one and term-norm bound `2J`. Its value is `320 e² J`
(`squareLocalizationVelocity_eq`). The matching decay rate is `1/2`.
Source: the velocity `v` of `eq:info-lr`, polynomial-PEPS `02-information.tex`,
lines 486–496. -/
noncomputable def squareLocalizationVelocity (J : ℝ) : ℝ :=
  ManyBody.graphBallLocalizationVelocity 1 (2 * J)

theorem squareLocalizationPrefactor_pos : 0 < squareLocalizationPrefactor :=
  mul_pos two_pos (ManyBody.graphBallLocalizationPrefactor_pos 1)

theorem squareLocalizationVelocity_nonneg {J : ℝ} (hJ : 0 ≤ J) :
    0 ≤ squareLocalizationVelocity J :=
  ManyBody.graphBallLocalizationVelocity_nonneg 1 (by linarith)

theorem squareLocalizationPrefactor_eq :
    squareLocalizationPrefactor = 64 * Real.exp (3 / 2) / (1 - Real.exp (-(1 / 2))) := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.exp_add]
  simp only [squareLocalizationPrefactor, ManyBody.graphBallLocalizationPrefactor, Nat.cast_one,
    Nat.factorial]
  ring

theorem squareLocalizationVelocity_eq (J : ℝ) :
    squareLocalizationVelocity J = 320 * Real.exp 2 * J := by
  simp only [squareLocalizationVelocity, ManyBody.graphBallLocalizationVelocity]
  norm_num
  ring

/-- **The supported Gaussian approximation of the physical buffer, with explicit
constants.** The error of the supported integral is at most
`‖W‖ C L² (1 + 8 J L² T) e^{v T - l/2}` with `C = squareLocalizationPrefactor` and
`v = squareLocalizationVelocity J`, the constants of the doubled square Hamiltonian at local
dimension `q²`, range one and term-norm bound `2J`.
Source: polynomial-PEPS, Section 2, `eq:info-local-two-sided`, lines 513–562, with the
constants of `eq:info-lr` (lines 486–496). -/
theorem _root_.ManyBody.SquareInteraction.supported_buffer_gaussian_integral
    (q : ℕ) (hq : 1 ≤ q) (J : ℝ) (hJ : 0 ≤ J) :
    ∀ (L : ℕ) (h : SquareInteraction L q) (_ : h.hamiltonian.IsHermitian) (_ : ∀ i, ‖h.term i‖ ≤ J)
      (R C₀ : Finset (SquareLatticeVertex L L)) (hRC : Disjoint R C₀),
      let Q := (R ∪ C₀)ᶜ
      let P := Fin (Fintype.card (R → Fin q)) × Fin (Fintype.card (C₀ → Fin q))
      let s := ManyBody.splitTwoRegionsEquiv
        (fun _ : SquareLatticeVertex L L ↦ Fin q) R C₀ hRC
      let g := (s.prodCongr s).trans (Equiv.doubledRegroup P ({v // v ∉ R ∪ C₀} → Fin q))
      let pr := Equiv.arrowProdEquivProdArrow (SquareLatticeVertex L L) (fun _ ↦ Fin q)
        fun _ ↦ Fin q
      let p := pr.symm.trans
        (Equiv.arrowCongr (Equiv.refl (SquareLatticeVertex L L)) finProdFinEquiv)
      let Λ := ManyBody.rectangularDomain L L
      let a := ManyBody.rectangleSiteEquiv L L
      let e := ManyBody.rectangleConfigurationEquiv L L (q * q)
      let K := reindex (p.trans e) (p.trans e) (doubledHamiltonian h.hamiltonian)
      let F := reindex (p.trans e) (p.trans e) (reindex pr pr (ManyBody.pairSwapOp R))
      let K' := F * K * Fᴴ
      let boundary : Finset (Edge (squareLatticeGraph L L)) :=
        Finset.univ.filter (ManyBody.IsRegionBoundaryEdge R)
      let Z := boundary.biUnion fun b ↦
        ({b.val.1, b.val.2} : Finset (SquareLatticeVertex L L))
      ∀ W : Matrix (({v // v ∉ R ∪ C₀} → Fin q) × ({v // v ∉ R ∪ C₀} → Fin q))
          (({v // v ∉ R ∪ C₀} → Fin q) × ({v // v ∉ R ∪ C₀} → Fin q)) ℂ,
        let V := reindex (g.symm.trans (p.trans e)) (g.symm.trans (p.trans e))
          ((1 : Matrix (P × P) (P × P) ℂ) ⊗ₖ W)
        ∀ l : ℕ,
          let B := ManyBody.graphNeighborhood (ManyBody.planeDomainGraph Λ)
            (Q.image a ∪ Z.image a) l
          ∃ U : ℝ → Matrix (↥Λ → Fin (q * q))
              (↥Λ → Fin (q * q)) ℂ,
            U 0 = 1 ∧
            (∀ t, HasDerivAt U
              ((Complex.I • ManyBody.regionExpectation B
                (ManyBody.heisenbergEvolution K' t (K' - K))) * U t) t) ∧
            (∀ t, U t ∈ unitaryGroup (↥Λ → Fin (q * q)) ℂ) ∧
            (∀ t, U t ∈ ManyBody.supportedOperators (fun _ ↦ Fin (q * q)) B) ∧
            ∀ (η : ℝ≥0) (T : ℝ), 0 ≤ T →
              let M := ∫ t : ℝ in Set.Icc (-T) T,
                ManyBody.regionExpectation B (ManyBody.heisenbergEvolution K' t V) * U t
                  ∂gaussianReal 0 η
              M ∈ ManyBody.supportedOperators (fun _ ↦ Fin (q * q)) B ∧
              ‖M‖ ≤ ‖W‖ ∧
              ‖M - GaussianFilter.gaussianIntertwinerTruncated η T K' K V‖ ≤
                ‖W‖ * squareLocalizationPrefactor * (L : ℝ) ^ 2 *
                  (1 + 8 * J * (L : ℝ) ^ 2 * T) *
                  Real.exp (squareLocalizationVelocity J * T - 1 / 2 * l) := by
  classical
  intro L h hh hhJ R C₀ hRC Q P s g pr p Λ a e K F K' boundary Z W V l B
  obtain ⟨gH, hgH, hgHJ, _, hgOperator⟩ := h.exists_swapped_doubled_planeInteraction hh hhJ hJ R
  have hconj (A B : Matrix (SquareLatticeVertex L L → Fin (q * q))
      (SquareLatticeVertex L L → Fin (q * q)) ℂ) :
      reindex e e (A * B * Aᴴ) = reindex e e A * reindex e e B * (reindex e e A)ᴴ := by
    simp only [reindex_apply, conjTranspose_submatrix, submatrix_mul_equiv]
  have hK' : gH.hamiltonian = K' := by
    rw [hgOperator, hconj]; rfl
  have hKK : K' - K = reindex e e (reindex p p (reindex pr pr (ManyBody.pairSwapOp R)) *
      reindex p p (doubledHamiltonian h.hamiltonian) *
        (reindex p p (reindex pr pr (ManyBody.pairSwapOp R)))ᴴ -
        reindex p p (doubledHamiltonian h.hamiltonian)) := by
    change F * K * Fᴴ - K = _
    rw [show ∀ A B : Matrix (SquareLatticeVertex L L → Fin (q * q))
        (SquareLatticeVertex L L → Fin (q * q)) ℂ,
        reindex e e (A - B) = reindex e e A - reindex e e B from fun _ _ ↦ rfl, hconj]
    rfl
  have hV₀ : reindex (g.symm.trans p) (g.symm.trans p)
      ((1 : Matrix (P × P) (P × P) ℂ) ⊗ₖ W) ∈
        ManyBody.supportedOperators (fun _ ↦ Fin (q * q)) Q := by
    rw [ManyBody.reindex_physicalBuffer_eq_place q R C₀ hRC W]
    exact ManyBody.place_mem_supportedOperators _
  have hV : V ∈ ManyBody.supportedOperators (fun _ ↦ Fin (q * q)) (Q.image a : Finset ↥Λ) := by
    have hs := ManyBody.reindex_siteConfigurationEquiv_mem_supportedOperators
      (X := fun _ : SquareLatticeVertex L L ↦ Fin (q * q))
      (X' := fun _ : ↥Λ ↦ Fin (q * q)) a (fun _ ↦ Equiv.refl (Fin (q * q)))
      (D := Q) (D' := Q.image a) (fun _ ↦ a.injective.mem_finset_image.symm) hV₀
    rw [ManyBody.siteConfigurationEquiv_rectangleSiteEquiv] at hs
    simpa only [V, Matrix.reindex_apply, Matrix.submatrix_submatrix] using! hs
  have hD : gH.hamiltonian - K ∈
      ManyBody.supportedOperators (fun _ ↦ Fin (q * q)) (Z.image a : Finset ↥Λ) := by
    have hs := ManyBody.reindex_siteConfigurationEquiv_mem_supportedOperators
      (X := fun _ : SquareLatticeVertex L L ↦ Fin (q * q))
      (X' := fun _ : ↥Λ ↦ Fin (q * q)) a (fun _ ↦ Equiv.refl (Fin (q * q)))
      (fun _ ↦ a.injective.mem_finset_image.symm) (h.swapped_doubled_boundary_bound hhJ R).1
    rw [ManyBody.siteConfigurationEquiv_rectangleSiteEquiv] at hs
    rwa [hK', hKK]
  have hDn : ‖K' - K‖ ≤ 8 * J * (L : ℝ) ^ 2 := by
    rw [hKK, Matrix.l2_opNorm_reindex_equiv]
    exact (h.swapped_doubled_boundary_bound hhJ R).2
  have hVn : ‖V‖ ≤ ‖W‖ :=
    (Matrix.l2_opNorm_reindex_equiv (g.symm.trans (p.trans e)) _).trans_le
      (by convert Matrix.l2_opNorm_one_kronecker_le (κ := P × P) W; rfl)
  have hcard : (Λ.card : ℝ) = (L : ℝ) ^ 2 := by
    simpa only [Λ, SquareLatticeVertex, Fintype.card_coe,
      Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, pow_two] using
      congrArg (fun n : ℕ ↦ (n : ℝ)) (Fintype.card_congr a).symm
  obtain ⟨U, hU0, hU, hunit, hsupport, hM⟩ :=
    ManyBody.supported_gaussian_integral (q * q) (Nat.mul_le_mul hq hq) 1
      (by linarith only [hJ] : (0 : ℝ) ≤ 2 * J) Λ gH hgH hgHJ K V
      ((ManyBody.PlaneInteraction.doubledHamiltonian_isHermitian hh).reindex (p.trans e))
      (Q.image a) (Z.image a) hV hD l
  rw [hK'] at hU hM
  refine ⟨U, hU0, hU, hunit, hsupport, fun η T hT ↦ ?_⟩
  obtain ⟨hMs, hMn, hMe⟩ := hM η T hT
  have hC := squareLocalizationPrefactor_pos
  refine ⟨hMs, hMn.trans hVn, hMe.trans ?_⟩
  rw [hcard, ← squareLocalizationPrefactor, ← squareLocalizationVelocity]
  gcongr


/-- The actual square Hamiltonian and grouped buffer matrix construct a
supported Gaussian approximation. Both spatial support hypotheses are derived
from the original interactions and coordinate maps. The constants precede all
finite systems, and the same relative path precedes every variance and cutoff.
Source: polynomial-PEPS, Section 2, `eq:info-local-two-sided`, lines 513–562. -/
theorem _root_.ManyBody.SquareInteraction.exists_supported_buffer_gaussian_integral
    (q : ℕ) (hq : 1 ≤ q) (J : ℝ) (hJ : 0 ≤ J) :
    ∃ C v c : ℝ, 0 < C ∧ 0 < v ∧ 0 < c ∧
      ∀ (L : ℕ) (h : SquareInteraction L q) (_ : h.hamiltonian.IsHermitian)
          (_ : ∀ i, ‖h.term i‖ ≤ J)
        (R C₀ : Finset (SquareLatticeVertex L L)) (hRC : Disjoint R C₀),
        let Q := (R ∪ C₀)ᶜ
        let P := Fin (Fintype.card (R → Fin q)) × Fin (Fintype.card (C₀ → Fin q))
        let s := ManyBody.splitTwoRegionsEquiv
          (fun _ : SquareLatticeVertex L L ↦ Fin q) R C₀ hRC
        let g := (s.prodCongr s).trans (Equiv.doubledRegroup P ({v // v ∉ R ∪ C₀} → Fin q))
        let pr := Equiv.arrowProdEquivProdArrow (SquareLatticeVertex L L) (fun _ ↦ Fin q)
          fun _ ↦ Fin q
        let p := pr.symm.trans
          (Equiv.arrowCongr (Equiv.refl (SquareLatticeVertex L L)) finProdFinEquiv)
        let Λ := ManyBody.rectangularDomain L L
        let a := ManyBody.rectangleSiteEquiv L L
        let e := ManyBody.rectangleConfigurationEquiv L L (q * q)
        let K := reindex (p.trans e) (p.trans e) (doubledHamiltonian h.hamiltonian)
        let F := reindex (p.trans e) (p.trans e) (reindex pr pr (ManyBody.pairSwapOp R))
        let K' := F * K * Fᴴ
        let boundary : Finset (Edge (squareLatticeGraph L L)) :=
          Finset.univ.filter (ManyBody.IsRegionBoundaryEdge R)
        let Z := boundary.biUnion fun b ↦
          ({b.val.1, b.val.2} : Finset (SquareLatticeVertex L L))
        ∀ W : Matrix (({v // v ∉ R ∪ C₀} → Fin q) × ({v // v ∉ R ∪ C₀} → Fin q))
            (({v // v ∉ R ∪ C₀} → Fin q) × ({v // v ∉ R ∪ C₀} → Fin q)) ℂ,
          let V := reindex (g.symm.trans (p.trans e)) (g.symm.trans (p.trans e))
            ((1 : Matrix (P × P) (P × P) ℂ) ⊗ₖ W)
          ∀ l : ℕ,
            let B := ManyBody.graphNeighborhood (ManyBody.planeDomainGraph Λ)
              (Q.image a ∪ Z.image a) l
            ∃ U : ℝ → Matrix (↥Λ → Fin (q * q))
                (↥Λ → Fin (q * q)) ℂ,
              U 0 = 1 ∧
              (∀ t, HasDerivAt U
                ((Complex.I • ManyBody.regionExpectation B
                  (ManyBody.heisenbergEvolution K' t (K' - K))) * U t) t) ∧
              (∀ t, U t ∈ unitaryGroup (↥Λ → Fin (q * q)) ℂ) ∧
              (∀ t, U t ∈ ManyBody.supportedOperators (fun _ ↦ Fin (q * q)) B) ∧
              ∀ (η : ℝ≥0) (T : ℝ), 0 ≤ T →
                let M := ∫ t : ℝ in Set.Icc (-T) T,
                  ManyBody.regionExpectation B (ManyBody.heisenbergEvolution K' t V) * U t
                    ∂gaussianReal 0 η
                M ∈ ManyBody.supportedOperators (fun _ ↦ Fin (q * q)) B ∧
                ‖M‖ ≤ ‖W‖ ∧
                ‖M - GaussianFilter.gaussianIntertwinerTruncated η T K' K V‖ ≤
                  ‖W‖ * C * (L : ℝ) ^ 2 * (1 + 8 * J * (L : ℝ) ^ 2 * T) *
                    Real.exp (v * T - c * l) := by
  refine ⟨squareLocalizationPrefactor, squareLocalizationVelocity J + 1, 1 / 2,
    squareLocalizationPrefactor_pos,
    by linarith [squareLocalizationVelocity_nonneg hJ], one_half_pos, fun L h hh hhJ R C₀ hRC ↦ ?_⟩
  intro Q P s g pr p Λ a e K F K' boundary Z W V l B
  obtain ⟨U, hU0, hU, hunit, hsupport, hM⟩ :=
    ManyBody.SquareInteraction.supported_buffer_gaussian_integral q hq J hJ L h hh hhJ R C₀ hRC W l
  refine ⟨U, hU0, hU, hunit, hsupport, fun η T hT ↦ ?_⟩
  obtain ⟨hMs, hMn, hMe⟩ := hM η T hT
  refine ⟨hMs, hMn, hMe.trans ?_⟩
  have hC := squareLocalizationPrefactor_pos
  gcongr
  linarith only

section TwoSheetBufferFilter

open ManyBody (IsGapped groundSpace)
open GaussianFilter (resetCutoff resetVariance)

/-- **The two-sided Gaussian filter of the information reset on two sheets.** Let `H` be
Hermitian and gapped at `E₀` with gap `Δ > 0`, with ground space the line through the unit
vector `Ω`, let `r ≥ 0`, and let `R, C` be disjoint regions with `I_Ω(R : C) ≤ b`. Read the two
sheets through a bijection `t`, and let `ψ`, `F` and `K` be the doubled vector `Ω ⊗ Ω`, the
exchange of the two sheets on `R` and the doubled Hamiltonian in these coordinates. Then an
operator `W` of norm at most one on the two copies of the buffer `(R ∪ C)ᶜ` and a real
`z ≥ exp (-2 b)` are chosen once, and for every `L ≥ 1`, with `B = 1 + b + log L`, the Gaussian
integral of variance `resetVariance Δ r * B` truncated at `resetCutoff Δ r * B`, between the
generators `F K F*` and `K` applied to `1 ⊗ W`, has both residuals at most
`3 exp (-10 b) L^(-r)`. Polynomial PEPS approximation, `02-information.tex`, lines 355–452. -/
theorem regional_physicalBuffer_filter_twoSheet.{u, v} {Δ r : ℝ} (hΔ : 0 < Δ) (hr : 0 ≤ r) :
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {N : Type v} [Fintype N] [DecidableEq N]
      (q : ℕ) (R C : Finset ι) (hRC : Disjoint R C) (t : (ι → Fin q) × (ι → Fin q) ≃ N)
      (H : Matrix (ι → Fin q) (ι → Fin q) ℂ) (E₀ : ℝ) (Ω : EuclideanSpace ℂ (ι → Fin q))
      (b : ℝ), H.IsHermitian → ‖Ω‖ = 1 → IsGapped H E₀ Δ →
      groundSpace H E₀ = Submodule.span ℂ {Ω} → 0 ≤ b →
      ManyBody.regionMutualInformation Ω R C ≤ b →
      let P := Fin (Fintype.card (R → Fin q)) × Fin (Fintype.card (C → Fin q))
      let s := ManyBody.splitTwoRegionsEquiv (fun _ : ι ↦ Fin q) R C hRC
      let g := (s.prodCongr s).trans (Equiv.doubledRegroup P ({v // v ∉ R ∪ C} → Fin q))
      let pr := Equiv.arrowProdEquivProdArrow ι (fun _ ↦ Fin q) fun _ ↦ Fin q
      let K := reindex t t (doubledHamiltonian H)
      let F := reindex t t (reindex pr pr (ManyBody.pairSwapOp R))
      let ψ : N → ℂ := fun c ↦ Ω (t.symm c).1 * Ω (t.symm c).2
      ‖WithLp.toLp 2 ψ‖ = 1 ∧ ‖WithLp.toLp 2 (F *ᵥ ψ)‖ = 1 ∧
      ∃ (W : Matrix (({v // v ∉ R ∪ C} → Fin q) × ({v // v ∉ R ∪ C} → Fin q))
          (({v // v ∉ R ∪ C} → Fin q) × ({v // v ∉ R ∪ C} → Fin q)) ℂ) (z : ℝ),
        ‖W‖ ≤ 1 ∧ Real.exp (-2 * b) ≤ z ∧
        ∀ L : ℝ, 1 ≤ L →
          let B := 1 + b + Real.log L
          let V := reindex (g.symm.trans t) (g.symm.trans t)
            ((1 : Matrix (P × P) (P × P) ℂ) ⊗ₖ W)
          let M := GaussianFilter.gaussianIntertwinerTruncated
            (Real.toNNReal (resetVariance Δ r * B)) (resetCutoff Δ r * B) (F * K * Fᴴ) K V
          0 ≤ resetCutoff Δ r * B ∧
          ‖WithLp.toLp 2 (M *ᵥ ψ) - (z : ℂ) • WithLp.toLp 2 (F *ᵥ ψ)‖ ≤
            3 * Real.exp (-10 * b) * L ^ (-r) ∧
          ‖WithLp.toLp 2 (Mᴴ *ᵥ (F *ᵥ ψ)) - (z : ℂ) • WithLp.toLp 2 ψ‖ ≤
            3 * Real.exp (-10 * b) * L ^ (-r) := by
  intro ι _ _ N _ _ q R C hRC t H E₀ Ω b hH hΩ hgap hspan hb hI P s g pr K F ψ
  let Q := (R ∪ C)ᶜ
  -- the two replicas `ι ⊕ ι`, read on the two sheets and then through `t`
  let φ := (Equiv.sumArrowEquivProdArrow ι ι (Fin q)).trans t
  let KV := reindex (Equiv.sumArrowEquivProdArrow ι ι (Fin q)).symm
    (Equiv.sumArrowEquivProdArrow ι ι (Fin q)).symm (doubledHamiltonian H)
  let FV := ManyBody.replicaSwapOp (Fin q) R
  let Ψ := ManyBody.sumSitesProduct (X := fun _ : ι ⊕ ι ↦ Fin q) Ω Ω
  have hK : reindex φ φ KV = K := by
    ext x y
    rfl
  have hF : reindex φ φ FV = F := by
    ext x y
    rfl
  have hψ : ψ = WithLp.ofLp Ψ ∘ φ.symm := rfl
  have hconj (A B : Matrix (ManyBody.Config fun _ : ι ⊕ ι ↦ Fin q)
      (ManyBody.Config fun _ : ι ⊕ ι ↦ Fin q) ℂ) :
      reindex φ φ (A * B * Aᴴ) = reindex φ φ A * reindex φ φ B * (reindex φ φ A)ᴴ := by
    simp only [reindex_apply, conjTranspose_submatrix, submatrix_mul_equiv]
  -- transporting a vector equation along `φ` keeps its norm
  have hvec (A : Matrix (ManyBody.Config fun _ : ι ⊕ ι ↦ Fin q)
      (ManyBody.Config fun _ : ι ⊕ ι ↦ Fin q) ℂ)
      (u : EuclideanSpace ℂ (ManyBody.Config fun _ : ι ⊕ ι ↦ Fin q)) :
      reindex φ φ A *ᵥ (WithLp.ofLp u ∘ φ.symm) =
        WithLp.ofLp (toEuclideanLin A u) ∘ φ.symm := by
    rw [reindex_apply, submatrix_mulVec_equiv, Equiv.symm_symm, Function.comp_assoc,
      Equiv.symm_comp_self, Function.comp_id]
    rfl
  have hnorm (u : EuclideanSpace ℂ (ManyBody.Config fun _ : ι ⊕ ι ↦ Fin q)) :
      ‖(WithLp.toLp 2 (WithLp.ofLp u ∘ φ.symm) : EuclideanSpace ℂ N)‖ = ‖u‖ :=
    EuclideanSpace.norm_toLp_comp_equiv φ.symm (WithLp.ofLp u)
  have hnorm' (f : ManyBody.Config (fun _ : ι ⊕ ι ↦ Fin q) → ℂ) :
      ‖(WithLp.toLp 2 (f ∘ φ.symm) : EuclideanSpace ℂ N)‖ =
        ‖(WithLp.toLp 2 f : EuclideanSpace ℂ _)‖ :=
    EuclideanSpace.norm_toLp_comp_equiv φ.symm f
  have hΨ : ‖Ψ‖ = 1 := by
    rw [ManyBody.norm_sumSitesProduct, hΩ, mul_one]
  have hFΨ : ‖toEuclideanLin FV Ψ‖ = 1 := by
    have h := ManyBody.sitePermOp_mulVec_eq_relabelVector (α := Fin q) (ManyBody.replicaSwap R) Ψ
    rw [ManyBody.sitePermOp_replicaSwap] at h
    change ‖WithLp.toLp 2 (FV *ᵥ WithLp.ofLp Ψ)‖ = 1
    rw [h, ManyBody.norm_relabelVector, hΨ]
  obtain ⟨W', z, -, hW', hz, hfilter⟩ :=
    GaussianFilter.regional_physicalBuffer_filter hΔ hr hH hΩ hgap hspan hRC hI
  -- the placement of `W'` on the two replicas of the buffer, in paired coordinates, is a
  -- placement on the buffer; written in the splitting coordinates it is `1 ⊗ W`
  let p := pr.symm.trans (Equiv.arrowCongr (Equiv.refl ι) finProdFinEquiv)
  let φp := (Equiv.sumArrowEquivProdArrow ι ι (Fin q)).trans p
  have hVp : reindex φp φp (ManyBody.place (Q.disjSum Q) W') ∈
      ManyBody.supportedOperators (fun _ ↦ Fin (q * q)) Q := by
    have hs := ManyBody.reindex_siteConfigurationEquiv_mem_supportedOperators (Equiv.refl ι)
      (X' := fun _ ↦ Fin (q * q)) (fun _ ↦ finProdFinEquiv) (fun _ ↦ Iff.rfl)
      ((ManyBody.reindex_replicaPairEquiv_mem_supportedOperators_iff (S := Q)).mpr
        (ManyBody.place_mem_supportedOperators W'))
    convert hs using 1
    ext x y
    rfl
  obtain ⟨K₀, hK₀⟩ := ManyBody.exists_eq_place_of_mem_supportedOperators hVp
  let pQ := ((Equiv.arrowProdEquivProdArrow {v // v ∉ R ∪ C} (fun _ ↦ Fin q)
      (fun _ ↦ Fin q)).symm.trans
      (Equiv.arrowCongr (Equiv.refl {v // v ∉ R ∪ C}) finProdFinEquiv)).trans
    (ManyBody.complementEquiv (fun _ : ι ↦ Fin (q * q)) (R ∪ C))
  let W := reindex pQ.symm pQ.symm K₀
  have hWK : reindex (g.symm.trans p) (g.symm.trans p) ((1 : Matrix (P × P) (P × P) ℂ) ⊗ₖ W) =
      reindex φp φp (ManyBody.place (Q.disjSum Q) W') := by
    rw [ManyBody.reindex_physicalBuffer_eq_place q R C hRC W, hK₀]
    congr 1
    exact (reindex pQ pQ).apply_symm_apply K₀
  -- the configurations are nonempty, since `Ω` is a unit vector
  have hc : Nonempty (ι → Fin q) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    simp [EuclideanSpace.norm_eq, Finset.univ_eq_empty] at hΩ
  have hWn : ‖W‖ ≤ 1 := by
    change ‖reindex pQ.symm pQ.symm K₀‖ ≤ 1
    have hn : ‖ManyBody.place Q K₀‖ = ‖K₀‖ := by
      refine @ManyBody.norm_place _ _ _ (fun _ : ι ↦ Fin (q * q)) _ Q _ (fun v ↦ ?_) K₀
      exact ⟨finProdFinEquiv (hc.some v, hc.some v)⟩
    rw [l2_opNorm_reindex_equiv, ← hn, ← hK₀, l2_opNorm_reindex_equiv]
    exact (ManyBody.norm_place_le W').trans hW'
  have hV (L : ℝ) : reindex (g.symm.trans t) (g.symm.trans t)
      ((1 : Matrix (P × P) (P × P) ℂ) ⊗ₖ W) =
        reindex φ φ (ManyBody.place (Q.disjSum Q) W') := by
    have h := congrArg (reindex (p.symm.trans t) (p.symm.trans t)) hWK
    simp only [← Matrix.reindex_trans, Equiv.trans_apply] at h
    convert h using 2 <;> ext x <;> simp [φ, φp]
  refine ⟨by rw [hψ, hnorm, hΨ], ?_, W, z, hWn, hz, fun L hL ↦ ?_⟩
  · rw [← hF, hψ, hvec, hnorm, hFΨ]
  intro B V M
  obtain ⟨-, hfwd, hrev⟩ := hfilter L hL
  have hM : M = reindex φ φ (GaussianFilter.gaussianIntertwinerTruncated
      (Real.toNNReal (resetVariance Δ r * B)) (resetCutoff Δ r * B) (FV * KV * FVᴴ) KV
      (ManyBody.place (Q.disjSum Q) W')) := by
    rw [GaussianFilter.reindex_gaussianIntertwinerTruncated, hconj, hF, hK, ← hV L]
  refine ⟨mul_nonneg (GaussianFilter.resetCutoff_pos hΔ hr).le
    (by linarith only [Real.log_nonneg hL, hb, hL]), ?_, ?_⟩
  · rw [hM, ← hF, hψ, hvec, hvec, ← WithLp.toLp_smul, ← WithLp.toLp_sub, ← Pi.smul_comp,
      ← Pi.sub_comp, hnorm', WithLp.toLp_sub, WithLp.toLp_smul, WithLp.toLp_ofLp, WithLp.toLp_ofLp]
    exact hfwd
  · rw [hM, ← hF, hψ, conjTranspose_reindex, hvec, hvec, ← WithLp.toLp_smul, ← WithLp.toLp_sub,
      ← Pi.smul_comp, ← Pi.sub_comp, hnorm', WithLp.toLp_sub, WithLp.toLp_smul, WithLp.toLp_ofLp,
      WithLp.toLp_ofLp]
    exact hrev

/-- Combine the two-sided Gaussian buffer filter with any supported localized approximation
whose error is bounded by `‖W‖ Cg n (1 + cJ n T) exp (v T - ℓ / 2)` for `n ≤ L²`. -/
theorem reset_localized_filter_of_supported_gaussian.{u, v}
    {ι : Type u} [Fintype ι] [DecidableEq ι] {N : Type v} [Fintype N] [DecidableEq N]
    {q L : ℕ} {Δ r Cg v cJ n K : ℝ}
    (hΔ : 0 < Δ) (hr : 0 ≤ r) (hCg : 0 ≤ Cg) (hcJ : 0 ≤ cJ)
    (hn0 : 0 ≤ n) (hnL : n ≤ (L : ℝ) ^ 2) (hL : 1 ≤ L)
    (hcoef : v * resetCutoff Δ r + 15 + r ≤ 1 / 2 * K)
    (R C : Finset ι) (hRC : Disjoint R C) (t : (ι → Fin q) × (ι → Fin q) ≃ N)
    (H : Matrix (ι → Fin q) (ι → Fin q) ℂ) (E₀ : ℝ) (Ω : EuclideanSpace ℂ (ι → Fin q))
    (hH : H.IsHermitian) (hΩ : ‖Ω‖ = 1) (hgap : IsGapped H E₀ Δ)
    (hspan : groundSpace H E₀ = Submodule.span ℂ {Ω})
    (b : ℝ) (hb : 0 ≤ b) (hI : ManyBody.regionMutualInformation Ω R C ≤ b)
    (P_M : Matrix N N ℂ → Prop)
    (happrox :
      let P := Fin (Fintype.card (R → Fin q)) × Fin (Fintype.card (C → Fin q))
      let s := ManyBody.splitTwoRegionsEquiv (fun _ : ι ↦ Fin q) R C hRC
      let g := (s.prodCongr s).trans (Equiv.doubledRegroup P ({v // v ∉ R ∪ C} → Fin q))
      let pr := Equiv.arrowProdEquivProdArrow ι (fun _ ↦ Fin q) fun _ ↦ Fin q
      let KH := reindex t t (doubledHamiltonian H)
      let F := reindex t t (reindex pr pr (ManyBody.pairSwapOp R))
      let B := 1 + b + Real.log L
      let η := Real.toNNReal (resetVariance Δ r * B)
      let T := resetCutoff Δ r * B
      ∀ W : Matrix (({v // v ∉ R ∪ C} → Fin q) × ({v // v ∉ R ∪ C} → Fin q))
          (({v // v ∉ R ∪ C} → Fin q) × ({v // v ∉ R ∪ C} → Fin q)) ℂ,
        0 ≤ T →
        let V := reindex (g.symm.trans t) (g.symm.trans t)
          ((1 : Matrix (P × P) (P × P) ℂ) ⊗ₖ W)
        ∃ M : Matrix N N ℂ, P_M M ∧ ‖M‖ ≤ ‖W‖ ∧
          ‖M - GaussianFilter.gaussianIntertwinerTruncated η T (F * KH * Fᴴ) KH V‖ ≤
            ‖W‖ * Cg * n * (1 + cJ * n * T) * Real.exp (v * T - 1 / 2 * ⌈K * B⌉₊)) :
    let pr := Equiv.arrowProdEquivProdArrow ι (fun _ ↦ Fin q) fun _ ↦ Fin q
    let F := reindex t t (reindex pr pr (ManyBody.pairSwapOp R))
    let ψ : N → ℂ := fun c ↦ Ω (t.symm c).1 * Ω (t.symm c).2
    let Cf := Cg * (1 + cJ) * (1 + resetCutoff Δ r) + 3
    ‖WithLp.toLp 2 ψ‖ = 1 ∧ ‖WithLp.toLp 2 (F *ᵥ ψ)‖ = 1 ∧
    ∃ (z : ℝ) (M : Matrix N N ℂ), Real.exp (-2 * b) ≤ z ∧ P_M M ∧ ‖M‖ ≤ 1 ∧
      ‖WithLp.toLp 2 (M *ᵥ ψ) - (z : ℂ) • WithLp.toLp 2 (F *ᵥ ψ)‖ ≤
        Cf * Real.exp (-10 * b) * (L : ℝ) ^ (-r) ∧
      ‖WithLp.toLp 2 (Mᴴ *ᵥ (F *ᵥ ψ)) - (z : ℂ) • WithLp.toLp 2 ψ‖ ≤
        Cf * Real.exp (-10 * b) * (L : ℝ) ^ (-r) := by
  intro pr F ψ Cf
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hT₀ : 0 < resetCutoff Δ r := GaussianFilter.resetCutoff_pos hΔ hr
  obtain ⟨hψn, hφn, W, z, hW, hz, hfil⟩ :=
    regional_physicalBuffer_filter_twoSheet.{u, v} hΔ hr q R C hRC t H E₀ Ω b
      hH hΩ hgap hspan hb hI
  obtain ⟨hT, hfwd, hrev⟩ := hfil L hL1
  obtain ⟨M, hMsupp, hMnorm, hMerr⟩ := happrox W hT
  have hlocb := GaussianFilter.localization_error_bound_of_parameter_constant (L := (L : ℝ))
    (C := Cg * (1 + cJ)) hT₀.le (by norm_num : (0 : ℝ) ≤ 1 / 2) hr hcoef hb hL1
    (by positivity)
  have hδ : ‖W‖ * Cg * n * (1 + cJ * n * (resetCutoff Δ r * (1 + b + Real.log L))) *
      Real.exp (v * (resetCutoff Δ r * (1 + b + Real.log L)) -
        1 / 2 * ⌈K * (1 + b + Real.log L)⌉₊) ≤
      Cg * (1 + cJ) * (1 + resetCutoff Δ r) * Real.exp (-10 * b) * (L : ℝ) ^ (-r) := by
    refine le_trans ?_ hlocb
    set B := 1 + b + Real.log L
    set T' := resetCutoff Δ r * B
    have hL2 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ hL1
    have hL4 : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 4 := by
      nlinarith only [show (L : ℝ) ^ 4 = ((L : ℝ) ^ 2) ^ 2 by ring, hL2]
    have hpoly : n * (1 + cJ * n * T') ≤ (1 + cJ) * (L : ℝ) ^ 4 * (1 + T') := by
      have hsq : n * n ≤ (L : ℝ) ^ 4 := by
        nlinarith only [show (L : ℝ) ^ 4 = ((L : ℝ) ^ 2) ^ 2 by ring, hn0, hnL]
      have h₁ : n ≤ (L : ℝ) ^ 4 * (1 + T') := by nlinarith only [hnL, hT, hL4]
      have h₂ : cJ * (n * n) * T' ≤ cJ * (L : ℝ) ^ 4 * (1 + T') := by
        have := mul_le_mul_of_nonneg_left hsq hcJ
        nlinarith only [hcJ, hT, this]
      linarith only [h₁, h₂]
    rw [show v * T' = v * resetCutoff Δ r * B by ring]
    calc ‖W‖ * Cg * n * (1 + cJ * n * T') * Real.exp (v * resetCutoff Δ r * B - 1 / 2 * ⌈K * B⌉₊)
        = ‖W‖ * Cg * (n * (1 + cJ * n * T')) *
          Real.exp (v * resetCutoff Δ r * B - 1 / 2 * ⌈K * B⌉₊) := by ring
      _ ≤ 1 * Cg * ((1 + cJ) * (L : ℝ) ^ 4 * (1 + T')) *
          Real.exp (v * resetCutoff Δ r * B - 1 / 2 * ⌈K * B⌉₊) := by gcongr
      _ = _ := by ring
  obtain ⟨h₁, h₂⟩ := Matrix.norm_two_sided_le_of_norm_sub_le (ψ := WithLp.toLp 2 ψ)
    (φ := WithLp.toLp 2 (F *ᵥ ψ)) hψn hφn (hMerr.trans hδ) hfwd hrev
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply] at h₁ h₂
  refine ⟨hψn, hφn, z, M, hz, hMsupp, hMnorm.trans hW,
    h₁.trans_eq (by dsimp only [Cf]; ring), h₂.trans_eq (by dsimp only [Cf]; ring)⟩

end TwoSheetBufferFilter

end TNLean.PEPS.Approximation
