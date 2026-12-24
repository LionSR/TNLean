/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Sites.Lattice.NestedPatches
public import QICLean.ManyBody.Entropy.Filter.ChainEnergy
public import QICLean.ManyBody.Entropy.Filter.Regularized.Marginal
public import QICLean.ManyBody.Hamiltonian.RectangleInteraction
import TNLean.PEPS.Approximation.GroundState.SquareInteractionTerms
import QICLean.ManyBody.Entropy.Filter.Regularized.ListCoordinates
import QICLean.ManyBody.Entropy.MutualInformationPerturbation
import QICLean.Analysis.Parameter.PatchFilterParameters
import QICLean.Analysis.FunctionalCalculus.MatrixPowers
import QICLean.Analysis.FunctionalCalculus.ShiftedDensityPowers
import QICLean.ManyBody.Entropy.Filter.Maximizer

/-!
# Energy of minimizing nested patch filters

For the prescribed nested squares and equal weights, the normalized output at
any feasible minimum has excitation energy at most `36 * q ^ 2 * J * κ ^ 2`.
The filters act on the original ground vector. Their spectral relations follow
from minimality, and each nearest-neighbor interaction crosses at most one
selected boundary. The geometric boundary sum gives the numerical constant.

Source: OpenAI, *Polynomial PEPS approximation of gapped square-grid ground
states*, Proposition 4.1, `03-patches.tex`, lines 213–336,
`eq:patch-energy-bound`; revision
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
Independently formalized from the manuscript; no upstream Lean text is reused.

## Uniform marginal closeness at a minimizing nested patch filter

A single positive parameter, depending only on the local dimension, interaction
bound and original spectral gap, controls every marginal of every normalized
minimizing output. The regions and their multiplicities are those of the nested
patch construction. The estimate holds at every parameter `0 < κ ≤ 1 / 2` with
`36 q² J κ² ≤ Δ / 1024`, in particular at the filter exponent
`patchFilterExponent q J Δ`.

Source: OpenAI, *Polynomial PEPS approximation of gapped square-grid ground
states*, Proposition 4.1, `03-patches.tex`, lines 335–365,
`eq:patch-kappa-choice` and `eq:patch-marginal-closeness`; revision
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
Independently formalized from the manuscript; no upstream Lean text is reused.

The choice follows from the energy bound for the same minimizing output and
the marginal trace-norm estimate for the original full-system spectral gap.
-/

@[expose] public section

open ManyBody (dependentGlobalFinIsometry dependentRegionFinEquiv
  exists_clipped_filter_of_isMinOn_regularizedPatchObjective
  map_filter_regularizedPatchFactorList_eq_chainList norm_normalizedRegularizedPatchOutput
  normalizedRegularizedPatchMarginal normalizedRegularizedPatchOutput
  normalizedRegularizedPatchOutput_eq_patchState regularizedPatchDomain regularizedPatchFactorList
  regularizedPatchObjective reindex_reducedPure_eq_regionState)
open Real (mul_patchFilterExponent_sq_le patchFilterExponent patchFilterExponent_le_half
  patchFilterExponent_pos)
open ManyBody (Config Qudits SquareLatticeVertex)

section

open ManyBody (Edge SquareInteraction)

open Matrix

open ManyBody (IsGapped groundSpace)
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace TNLean.PEPS.Approximation

open Classical in
/-- Any feasible minimum of the regularized patch objective on a monotone chain `D 0 ⊆ … ⊆ D (m-1)`
with equal weights `κ / m` (`0 < κ ≤ 1`) has excitation energy bounded by the single-crossing
chain budget for any Hermitian local decomposition whose terms cross at most one `D j`. -/
theorem regularizedPatch_minimizer_energy_le_crossingSum
    {V : Type*} [Fintype V] [LinearOrder V] {q m : ℕ} (hm : 0 < m)
    {ι : Type*} [Fintype ι]
    (T : ι → Matrix (V → Fin q) (V → Fin q) ℂ) (S : ι → Finset V)
    (hsupp : ∀ i, ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (T i) (S i))
    (hherm : ∀ i, (T i).IsHermitian) {J E₀ : ℝ} (hTnorm : ∀ i, ‖T i‖ ≤ J)
    (Ψ : EuclideanSpace ℂ (V → Fin q)) (hΨ : ‖Ψ‖ = 1)
    (heig₀ : Matrix.toEuclideanLin (∑ i, T i) Ψ = (E₀ : ℂ) • Ψ)
    (D : ℕ → Finset V) (hD : ∀ i j : Fin m, i ≤ j → D i ⊆ D j)
    (hsingle : ∀ i, ∀ j ∈ Entropy.splitIndices (S i) D m,
      ∀ k ∈ Entropy.splitIndices (S i) D m, j = k)
    {κ b : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hb : 0 < b)
    (x : ∀ j : Fin m, Matrix ((v : D j) → Fin q) ((v : D j) → Fin q) ℂ)
    (hx : x ∈ regularizedPatchDomain (Out := fun _ : V ↦ Fin q) (fun j : Fin m ↦ D j))
    (hmin : IsMinOn
      (regularizedPatchObjective (Out := fun _ : V ↦ Fin q)
        (fun j : Fin m ↦ D j) (fun _ ↦ κ / (m : ℝ)) b Ψ)
      (regularizedPatchDomain (Out := fun _ : V ↦ Fin q) (fun j : Fin m ↦ D j)) x) :
    let φ : EuclideanSpace ℂ (V → Fin q) :=
      normalizedRegularizedPatchOutput (Out := fun _ : V ↦ Fin q)
        (fun j : Fin m ↦ D j) (fun _ ↦ κ / (m : ℝ)) b Ψ x
    (inner ℂ φ (Matrix.toEuclideanLin (∑ i, T i) φ)).re - E₀ ≤
      ∑ j : Fin m, (κ / (m : ℝ)) ^ 2 *
        ∑ i ∈ ManyBody.crossingTerms S (D j),
          (Fintype.card (ManyBody.InnerConfig (fun _ : V ↦ q) (D j) (S i)) : ℝ) ^ 2 * J := by
  intro φ
  let regions : Fin m → Finset V := fun j ↦ D j
  let a : Fin m → ℝ := fun _ ↦ κ / (m : ℝ)
  have ha : ∀ j, 0 < a j := fun _ ↦ div_pos hκ (Nat.cast_pos.mpr hm)
  have hφ : ‖φ‖ = 1 := norm_normalizedRegularizedPatchOutput
    (Out := fun _ : V ↦ Fin q) regions a (fun j ↦ (ha j).le) hb Ψ hΨ hx
  have hcl := exists_clipped_filter_of_isMinOn_regularizedPatchObjective
    (n := fun _ : V ↦ q) regions hD a ha hb Ψ hΨ x hx hmin
  let K : (j : Fin m) → Matrix (ManyBody.RegionConfig (fun _ ↦ Fin q) (D j))
      (ManyBody.RegionConfig (fun _ ↦ Fin q) (D j)) ℂ :=
    fun j ↦ (x j + b • 1) ^ (-(a j) / 2)
  have hunit : ∀ j, IsUnit (K j).det := fun j ↦
    (Matrix.isUnit_iff_isUnit_det _).mp (((hx j).1.add_smul_one_posDef hb).rpow _).isUnit
  have ha₁ : ∀ j, a j ≤ 1 := fun _ ↦ (div_nat_le_self_of_nonneg hκ.le m).trans hκ₁
  have hφpatch := normalizedRegularizedPatchOutput_eq_patchState
    (n := fun _ : V ↦ q) (fun j : Fin m ↦ D j) a b Ψ x
  change φ = Entropy.patchState b
    (regularizedPatchFactorList (fun j : Fin m ↦ D j) a x) Ψ at hφpatch
  simp only [Entropy.patchState, Entropy.patchOutput,
    map_filter_regularizedPatchFactorList_eq_chainList] at hφpatch
  have hinv : Entropy.liftProdInv (Entropy.chainList D K fun _ ↦ True) *
      Entropy.liftProd (Entropy.chainList D K fun _ ↦ True) = 1 :=
    Entropy.liftProdInv_mul_liftProd_of_isUnit fun p hp ↦
      (List.mem_map.mp hp).elim fun i hi ↦ hi.2 ▸ hunit i
  have heig := Entropy.toEuclideanLin_conj_apply_eq heig₀ hinv
    (((‖Matrix.toEuclideanLin (Entropy.liftProd (Entropy.chainList D K fun _ ↦ True))
      Ψ‖⁻¹ : ℝ) : ℂ))
  rw [← hφpatch] at heig
  have hφne : φ ≠ 0 := norm_ne_zero_iff.mp (hφ.trans_ne one_ne_zero)
  obtain ⟨σ₀, _⟩ := Function.ne_iff.mp (show (φ : _ → ℂ) ≠ 0 from fun hzero ↦
    hφne (by simpa using congrArg (WithLp.toLp 2) hzero))
  exact Entropy.re_inner_sub_le_of_chain_sharp D hD K hunit hφ a ha₁ hcl
    T S hsupp hherm σ₀ hTnorm hsingle heig

open Classical in
/-- The actual normalized regularized output of every feasible patch minimum
has excitation energy at most `36 * q ^ 2 * J * κ ^ 2` for the original square Hamiltonian.
The interaction terms need only have a Hermitian total. Their Hermitian parts
preserve the original sum, supports and norm bound.

The regions are the source-selected nested squares, including repeated clipped
regions. The weights are exactly `κ / m`. Commutation, the first-order trace
inequality, and clipped joint eigenvalues follow from the
minimum. No density is assumed nonsingular.

Source: polynomial-PEPS Proposition 4.1, 03-patches.tex, lines 213–336,
eq:patch-single-crossing, eq:patch-one-term-energy and eq:patch-energy-bound;
00-introduction.tex, eq:model and eq:global-gap. -/
theorem _root_.ManyBody.SquareInteraction.nestedPatch_minimizer_energy_le
    {L q : ℕ} {J E₀ Δ : ℝ} (h : SquareInteraction L q) (hh : h.hamiltonian.IsHermitian)
        (hhJ : ∀ i, ‖h.term i‖ ≤ J)
    (hJ : 0 ≤ J)
    (Ω : EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q))) (hΩ : ‖Ω‖ = 1)
    (hgap : IsGapped h.hamiltonian E₀ Δ)
    (hspan : groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω})
    (center : ℝ × ℝ) (u κ b : ℝ)
    (hu : 4 ≤ u) (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hb : 0 < b) :
    let Λ := ManyBody.rectangularDomain L L
    letI : LinearOrder ↥Λ :=
      (Fintype.equivFin ↥Λ).linearOrder
    let m := ManyBody.nestedPatchCount u
    let regions : Fin m → Finset ↥Λ :=
      fun j ↦ ManyBody.nestedPatch Λ center u j
    let a : Fin m → ℝ := fun _ ↦ κ / (m : ℝ)
    let Ωᵤ := ManyBody.rectangleAreaLawState Ω
    ∀ x : ∀ j, Matrix ((v : regions j) → Fin q) ((v : regions j) → Fin q) ℂ,
      x ∈ regularizedPatchDomain (Out := fun _ : ↥Λ ↦ Fin q) regions →
      IsMinOn
        (regularizedPatchObjective (Out := fun _ : ↥Λ ↦ Fin q)
          regions a b Ωᵤ)
        (regularizedPatchDomain (Out := fun _ : ↥Λ ↦ Fin q) regions) x →
      let φ : EuclideanSpace ℂ (↥Λ → Fin q) :=
        (normalizedRegularizedPatchOutput (Out := fun _ : ↥Λ ↦ Fin q)
          regions a b Ωᵤ x)
      (inner ℂ φ (Matrix.toEuclideanLin
          (ManyBody.RectangleInteraction.toPlaneInteraction h.hermitianPart).hamiltonian
            φ)).re - E₀ ≤
        36 * (q : ℝ) ^ 2 * J * κ ^ 2 := by
  intro Λ m regions a Ωᵤ x hx hmin φ
  let : LinearOrder ↥Λ := (Fintype.equivFin ↥Λ).linearOrder
  obtain ⟨T, hsupp, hherm, hTnorm, hTsum⟩ := h.exists_nearestNeighbor_terms hh hhJ
  let D : ℕ → Finset ↥Λ := ManyBody.nestedPatch Λ center u
  have heig₀ : Matrix.toEuclideanLin (∑ i, T i) Ωᵤ = (E₀ : ℂ) • Ωᵤ := by
    rw [hTsum]
    exact ManyBody.mem_groundSpace_iff.mp
      ((h.isGapped_toPlaneInteraction_hermitianPart hh hΩ hgap hspan).2.2 ▸
        Submodule.mem_span_singleton_self _)
  have henergy := regularizedPatch_minimizer_energy_le_crossingSum
    (ManyBody.nestedPatchCount_pos u) T (ManyBody.nearestNeighborSupport (Λ := Λ)) hsupp hherm
    hTnorm Ωᵤ ((ManyBody.norm_rectangleAreaLawState Ω).trans hΩ) heig₀ D
    (fun _ _ hij ↦ ManyBody.nestedPatch_mono Λ center u hij)
    (splitIndices_nearestNeighborSupport_unique D fun e i j hi hj ↦
      Fin.ext (ManyBody.nestedPatch_crossing_unique (Λ := Λ) (c := center) (u := u) hi hj))
    hκ hκ₁ hb x hx hmin
  rw [hTsum, sum_crossingTerms_nearestNeighborSupport_eq J D a] at henergy
  have hboundary : (∑ j : Fin m, a j ^ 2 *
      (ManyBody.edgeBoundary (ManyBody.planeDomainGraph Λ) (D j)).card) ≤ 36 * κ ^ 2 := by
    simpa only [D, a, m, mul_comm] using
      ManyBody.sum_card_edgeBoundary_nestedPatch_mul_sq_le Λ center (u := u) hu κ
  calc
    _ ≤ ((q : ℝ) ^ 2 * J) * (36 * κ ^ 2) :=
      henergy.trans (mul_le_mul_of_nonneg_left hboundary (mul_nonneg (sq_nonneg _) hJ))
    _ = 36 * (q : ℝ) ^ 2 * J * κ ^ 2 := by ring

end TNLean.PEPS.Approximation

end

section

open Matrix

open ManyBody (IsGapped groundSpace SquareInteraction)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace TNLean.PEPS.Approximation

open Classical in
/-- For any Hermitian gapped Hamiltonian `H` with unique unit ground state `Ψ`, if a feasible
regularized patch output has excitation energy at most `Δ / 1024`, then every regional marginal of
the normalized output is within trace distance `1 / 16` of the ground marginal. -/
theorem normalizedRegularizedPatchMarginal_sub_regionState_le_one_sixteenth
    {V : Type*} [Fintype V] [LinearOrder V] {q m : ℕ}
    {H : Matrix (V → Fin q) (V → Fin q) ℂ} (hH : H.IsHermitian)
    {E₀ Δ : ℝ} (hΔ : 0 < Δ)
    {Ψ : EuclideanSpace ℂ (V → Fin q)} (hΨ : ‖Ψ‖ = 1)
    (hgap : IsGapped H E₀ Δ) (hspan : groundSpace H E₀ = Submodule.span ℂ {Ψ})
    (regions : Fin m → Finset V) (a : Fin m → ℝ) (ha : ∀ j, 0 ≤ a j) {b : ℝ} (hb : 0 < b)
    (x : ∀ j, Matrix ((v : regions j) → Fin q) ((v : regions j) → Fin q) ℂ)
    (hx : x ∈ regularizedPatchDomain (Out := fun _ : V ↦ Fin q) regions)
    (henergy :
      let φ := normalizedRegularizedPatchOutput (Out := fun _ : V ↦ Fin q) regions a b Ψ x
      (inner ℂ φ (Matrix.toEuclideanLin H φ)).re - E₀ ≤ Δ / 1024)
    (R : Finset V) :
    (CFC.abs
      (normalizedRegularizedPatchMarginal (Out := fun _ : V ↦ Fin q) regions a b Ψ x R -
        ManyBody.regionState (X := fun _ ↦ Fin q) Ψ R)).trace.re ≤ (1 / 16 : ℝ) := by
  have hnorm := norm_normalizedRegularizedPatchOutput
    (Out := fun _ : V ↦ Fin q) regions a ha hb Ψ hΨ hx
  have hgap' := ManyBody.re_trace_abs_regionState_sub_le_one_sixteenth_of_energy
    (fun _ : V ↦ Fin q) hH hΨ hgap hspan hΔ hnorm henergy R
  have hρ := reindex_reducedPure_eq_regionState (fun _ : V ↦ Equiv.refl (Fin q)) R Ψ
  simp only [dependentRegionFinEquiv, Equiv.piCongrRight_refl, Matrix.reindex_refl_refl] at hρ
  have hU : dependentGlobalFinIsometry (fun _ : V ↦ Equiv.refl (Fin q)) Ψ = Ψ := rfl
  rw [hU] at hρ
  simpa only [normalizedRegularizedPatchMarginal, hρ] using hgap'

open Classical in
/-- At every parameter `0 < κ ≤ 1 / 2` with `36 q² J κ² ≤ Δ / 1024`, the full
marginal trace norm is at most one sixteenth for every feasible minimum. The
parameter precedes the lattice, Hamiltonian, ground vector, nested squares,
regularization parameter and minimizer. The original full-system gap is the
only spectral hypothesis. The filter exponent `patchFilterExponent q J Δ` is
such a parameter.

Source: polynomial-PEPS Proposition 4.1, `03-patches.tex`, lines 335–365,
`eq:patch-kappa-choice` and `eq:patch-marginal-closeness`. -/
theorem nestedPatch_minimizer_marginal_closeness
    (q : ℕ) {J Δ κ : ℝ} (hJ : 0 ≤ J) (hΔ : 0 < Δ)
    (hκ : 0 < κ) (hκhalf : κ ≤ 1 / 2)
    (hsmall : 36 * (q : ℝ) ^ 2 * J * κ ^ 2 ≤ Δ / 1024) :
    ∀ (L : ℕ) (h : SquareInteraction L q) (_ : h.hamiltonian.IsHermitian) (_ : ∀ i, ‖h.term i‖ ≤ J)
        (E₀ : ℝ) (Ω : EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q))),
      ‖Ω‖ = 1 → IsGapped h.hamiltonian E₀ Δ →
      groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω} →
      ∀ (center : ℝ × ℝ) (u b : ℝ), 4 ≤ u → 0 < b →
        let Λ := ManyBody.rectangularDomain L L
        letI : LinearOrder ↥Λ :=
          (Fintype.equivFin ↥Λ).linearOrder
        let m := ManyBody.nestedPatchCount u
        let regions : Fin m → Finset ↥Λ :=
          fun j ↦ ManyBody.nestedPatch Λ center u j
        let a : Fin m → ℝ := fun _ ↦ κ / (m : ℝ)
        let Ωᵤ := ManyBody.rectangleAreaLawState Ω
        ∀ x : ∀ j, Matrix ((v : regions j) → Fin q) ((v : regions j) → Fin q) ℂ,
          x ∈ regularizedPatchDomain
            (Out := fun _ : ↥Λ ↦ Fin q) regions →
          IsMinOn
            (regularizedPatchObjective (Out := fun _ : ↥Λ ↦ Fin q)
              regions a b Ωᵤ)
            (regularizedPatchDomain (Out := fun _ : ↥Λ ↦ Fin q) regions) x →
          ∀ R : Finset ↥Λ,
            (CFC.abs
              (normalizedRegularizedPatchMarginal
                (Out := fun _ : ↥Λ ↦ Fin q) regions a b Ωᵤ x R -
                ManyBody.regionState (X := fun _ ↦ Fin q) (ManyBody.rectangleAreaLawState Ω)
                  R)).trace.re ≤ (1 / 16 : ℝ) := by
  intro L h hh hhJ E₀ Ω hΩ hgap hspan center u b hu hb Λ m regions a Ωᵤ x hx hmin R
  let : LinearOrder ↥Λ := (Fintype.equivFin ↥Λ).linearOrder
  obtain ⟨hΩ', hgap', hspan'⟩ := h.isGapped_toPlaneInteraction_hermitianPart hh hΩ hgap hspan
  exact normalizedRegularizedPatchMarginal_sub_regionState_le_one_sixteenth
    (ManyBody.Interaction.isHermitian_hamiltonian
      h.isHermitian_toPlaneInteraction_hermitianPart_term)
    hΔ hΩ' hgap' hspan' regions a (fun _ ↦ div_nonneg hκ.le (Nat.cast_nonneg m)) hb x hx
    ((h.nestedPatch_minimizer_energy_le hh hhJ hJ Ω hΩ hgap hspan center u κ b
      hu hκ (hκhalf.trans (by norm_num)) hb x hx hmin).trans hsmall) R

open Classical in
/-- One choice of the patch parameter gives full marginal trace norm at most
one sixteenth for every feasible minimum. The choice precedes the lattice,
Hamiltonian, ground vector, nested squares, regularization parameter and
minimizer. When `36 q² J > 0` the choice is the filter exponent
`patchFilterExponent q J Δ`; otherwise it is `1 / 2`.

Source: polynomial-PEPS Proposition 4.1, `03-patches.tex`, lines 335–365,
`eq:patch-kappa-choice` and `eq:patch-marginal-closeness`. -/
theorem exists_uniform_nestedPatch_minimizer_marginal_closeness
    (q : ℕ) {J Δ : ℝ} (hJ : 0 ≤ J) (hΔ : 0 < Δ) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 2 ∧
      ∀ (L : ℕ) (h : SquareInteraction L q) (_ : h.hamiltonian.IsHermitian)
          (_ : ∀ i, ‖h.term i‖ ≤ J) (E₀ : ℝ)
          (Ω : EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q))),
        ‖Ω‖ = 1 → IsGapped h.hamiltonian E₀ Δ →
        groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω} →
        ∀ (center : ℝ × ℝ) (u b : ℝ), 4 ≤ u → 0 < b →
          let Λ := ManyBody.rectangularDomain L L
          letI : LinearOrder ↥Λ :=
            (Fintype.equivFin ↥Λ).linearOrder
          let m := ManyBody.nestedPatchCount u
          let regions : Fin m → Finset ↥Λ :=
            fun j ↦ ManyBody.nestedPatch Λ center u j
          let a : Fin m → ℝ := fun _ ↦ κ / (m : ℝ)
          let Ωᵤ := ManyBody.rectangleAreaLawState Ω
          ∀ x : ∀ j, Matrix ((v : regions j) → Fin q) ((v : regions j) → Fin q) ℂ,
            x ∈ regularizedPatchDomain
              (Out := fun _ : ↥Λ ↦ Fin q) regions →
            IsMinOn
              (regularizedPatchObjective (Out := fun _ : ↥Λ ↦ Fin q)
                regions a b Ωᵤ)
              (regularizedPatchDomain (Out := fun _ : ↥Λ ↦ Fin q) regions) x →
            ∀ R : Finset ↥Λ,
              (CFC.abs
                (normalizedRegularizedPatchMarginal
                  (Out := fun _ : ↥Λ ↦ Fin q) regions a b Ωᵤ x R -
                  ManyBody.regionState (X := fun _ ↦ Fin q) (ManyBody.rectangleAreaLawState Ω)
                    R)).trace.re ≤ (1 / 16 : ℝ) := by
  rcases (show (0 : ℝ) ≤ 36 * (q : ℝ) ^ 2 * J by positivity).eq_or_lt with hC | hC
  · exact ⟨1 / 2, by norm_num, le_rfl, nestedPatch_minimizer_marginal_closeness q hJ hΔ
      (by norm_num) le_rfl (by rw [← hC, zero_mul]; positivity)⟩
  · exact ⟨patchFilterExponent q J Δ, patchFilterExponent_pos hC hΔ,
      patchFilterExponent_le_half q J Δ, nestedPatch_minimizer_marginal_closeness q hJ hΔ
      (patchFilterExponent_pos hC hΔ) (patchFilterExponent_le_half q J Δ)
      (mul_patchFilterExponent_sq_le hJ hΔ.le)⟩

end TNLean.PEPS.Approximation

end
