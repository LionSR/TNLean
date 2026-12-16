/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.AreaLaw.GroundStateAlgorithm.QueryProgram.SweepProgram
import TNLean.MPS.AreaLaw.GroundStateAlgorithm.SuccessiveConstruction
import QICLean.ManyBody.Hamiltonian.GroundSpace

/-!
# The ground-state program

The algorithm of Landau, Vazirani and Vidick, as a program over the linear-algebra queries:
pad the chain by `2 R²` sites with a penalty on the padding, run the sweep on the padded
chain, read the final family on the original chain, and return a unit vector of least
energy in its span, the leading eigenvector of the final convex program. Run with any valid
oracle (and in particular the honest oracle), the output is a unit matrix product state of
polynomial bond dimension whose overlap with the ground state is at least `1 - 4 L / (R² Δ)`,
for every ground pair with gap `Δ`, and every query issued along the run is bond-bounded.

The padding replaces the paper's final error-reduction step at precision `c_ε / (n p(n))`
(lines 669--671): the sweep on the padded chain at its fixed precision gives a vector of the
final span within distance `1 / R` of the ground state, and the energy-overlap lemma turns the
least energy of the final convex program into the overlap bound.

**Local fix (trimming radius):** bond trimming uses the corrected quadratic radius
`bondTrimmingRadius` recorded at
<https://sirui-lu.com/QICLean/paper-gaps/lvv13_trimming_radius.pdf>.

**Scope restriction (quantitative constants):** the size and bond budgets use the library
constant-cut bond `constantCutBond` and the corrected net exponent, not the printed quantitative
bounds; see `docs/paper-gaps/lvv13_constant_bond.tex`.

Source: LVV13, arXiv:1307.5143v1, `algo53.tex`, proof of Theorem 1, lines 652--678.
-/

open ManyBody (interval IsGapped groundSpace)

open Matrix Cslib
open scoped InnerProductSpace ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw

variable {q : ℕ}

open LinearAlgebraQuery

/-- **The ground-state program** at accuracy parameter `R`: sweep the chain padded by
`2 R²` sites and return the solution of the final convex program over the final family, read
on the original chain. LVV13, `algo53.tex`, lines 652--678. -/
noncomputable def groundStateProgram {L : ℕ} (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ j, 0 ≤ Φ.term j) (h1 : ∀ j, Φ.term j ≤ 1)
    (Delta : ℝ) (R : ℕ) : LVVProgram q (EuclideanSpace ℂ (Fin L → Fin q)) :=
  let N := L + 2 * R ^ 2
  let hi : L ≤ N := Nat.le_add_right _ _
  let z : Fin q := ⟨0, by omega⟩
  open Classical in do
    let S ← sweepProgram hq (Φ.padded hi (fun _ ↦ ManyBody.siteBasisPenalty z))
      (ManyBody.BondInteraction.padded_term_nonneg (hi := hi) h0
        fun _ ↦ (ManyBody.siteBasisPenalty_posSemidef z).nonneg)
      (ManyBody.BondInteraction.padded_term_le_one (hi := hi) h1
        fun _ ↦ ManyBody.siteBasisPenalty_le_one z) (min Delta 1) L
    FreeM.lift (LinearAlgebraQuery.energyMinimizer L (lvvSuccessiveBondBound q (min Delta 1) N)
      Φ.hamiltonian
      (S.image fun w ↦
        (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (leftConfigOfFinEquiv (q := q) hi)).symm w))

/-- With the honest oracle, the program returns the chosen energy minimizer over the final
family of the padded sweep, read on the original chain. -/
theorem eval_groundStateProgram {L : ℕ} (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ j, 0 ≤ Φ.term j) (h1 : ∀ j, Φ.term j ≤ 1)
    (Delta : ℝ) (R : ℕ) :
    let N := L + 2 * R ^ 2
    let hi : L ≤ N := Nat.le_add_right _ _
    let z : Fin q := ⟨0, by omega⟩
    FreeM.eval honestOracle (groundStateProgram hq Φ h0 h1 Delta R) =
      open Classical in
      energyMinimizer Φ.hamiltonian
        ((lvvSweep hq (Φ.padded hi (fun _ ↦ ManyBody.siteBasisPenalty z))
          (ManyBody.BondInteraction.padded_term_nonneg (hi := hi) h0
            fun _ ↦ (ManyBody.siteBasisPenalty_posSemidef z).nonneg)
          (ManyBody.BondInteraction.padded_term_le_one (hi := hi) h1
            fun _ ↦ ManyBody.siteBasisPenalty_le_one z) (min Delta 1) L).image
          fun w ↦
            (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
              (leftConfigOfFinEquiv (q := q) hi)).symm w) := by
  intro N hi z
  simp only [groundStateProgram, FreeM.eval_bind, FreeM.eval_lift, eval_sweepProgram,
    honestOracle_energyMinimizer]
  rfl

/-- A unit vector within squared distance `2 δ` of a unit vector has overlap at least
`1 - δ` with it. -/
theorem one_sub_le_norm_inner_of_norm_sub_sq_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) {δ : ℝ}
    (hxy : ‖x - y‖ ^ 2 ≤ 2 * δ) : 1 - δ ≤ ‖⟪y, x⟫_ℂ‖ := by
  have h := norm_sub_sq (𝕜 := ℂ) x y
  rw [hx, hy] at h
  have hre : 1 - δ ≤ RCLike.re ⟪x, y⟫_ℂ := by nlinarith
  calc
    1 - δ ≤ RCLike.re ⟪x, y⟫_ℂ := hre
    _ ≤ ‖⟪x, y⟫_ℂ‖ := RCLike.re_le_norm _
    _ = ‖⟪y, x⟫_ℂ‖ := by rw [← inner_conj_symm x y, RCLike.norm_conj]

variable {o : {ι : Type} → LinearAlgebraQuery q ι → ι}

/-- Under every valid oracle, given a finite `b`-bounded family `S` of at most `C` vectors on
the first `L` sites of an `N`-site chain whose span, read on the original chain, contains a
unit vector with overlap at least `1 - δ` with the unique gapped ground state `Γ`, the
oracle's energy minimizer returns a unit `C max(1, b)`-MPS with overlap at least
`1 - 8 L δ / Δ` with `Γ`. LVV13, `algo53.tex`, lines 672--678. -/
theorem energyMinimizer_spec_of_valid (hv : IsValidOracle o) {L N : ℕ} (hi : L ≤ N)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ j, 0 ≤ Φ.term j) (h1 : ∀ j, Φ.term j ≤ 1)
    {Delta : ℝ} (hDelta : 0 < Delta) (E : ℝ) (Γ : EuclideanSpace ℂ (Fin L → Fin q))
    (hΩ : ‖Γ‖ = 1) (hgap : IsGapped Φ.hamiltonian E Delta)
    (hspan : groundSpace Φ.hamiltonian E = Submodule.span ℂ {Γ})
    (S : Finset (LeftBlockVector N q L)) {C b : ℕ} (hcard : S.card ≤ C)
    (hmps : ∀ v ∈ S, IsLeftOpenMPS b v)
    {w : LeftBlockVector N q L} (hw : w ∈ Submodule.span ℂ (S : Set (LeftBlockVector N q L)))
    (hwnorm : ‖w‖ = 1) {δ : ℝ}
    (hover : 1 - δ ≤
      ‖⟪Γ, (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (leftConfigOfFinEquiv (q := q) hi)).symm
        w⟫_ℂ‖)
    (b' : ℕ) :
    let e := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (leftConfigOfFinEquiv (q := q) hi)
    let ψ := open Classical in
      o (LinearAlgebraQuery.energyMinimizer L b' Φ.hamiltonian (S.image fun v ↦ e.symm v))
    ‖ψ‖ = 1 ∧ 1 - 8 * L * δ / Delta ≤ ‖⟪Γ, ψ⟫_ℂ‖ ∧
      IsOpenMPS L q (C * max 1 b) (fun x ↦ ψ x) := by
  classical
  intro e ψ
  set U := Submodule.span ℂ ((S.image fun v ↦ e.symm v : Finset _) :
    Set (EuclideanSpace ℂ (Fin L → Fin q))) with hUdef
  have hUmap : U = (Submodule.span ℂ (S : Set (LeftBlockVector N q L))).map
      e.symm.toLinearEquiv.toLinearMap := by
    rw [hUdef, Finset.coe_image, Submodule.map_span]
    rfl
  have hw'U : e.symm w ∈ U := hUmap ▸ Submodule.mem_map_of_mem hw
  have hw'norm : ‖e.symm w‖ = 1 := by rw [e.symm.norm_map, hwnorm]
  have hUne : U ≠ ⊥ := by
    intro hbot
    have : e.symm w = 0 := by simpa only [hbot, Submodule.mem_bot] using hw'U
    rw [this, norm_zero] at hw'norm
    exact zero_ne_one hw'norm
  obtain ⟨hψU, hψnorm, hψmin⟩ :=
    hv.energyMinimizer L b' Φ.hamiltonian (S.image fun v ↦ e.symm v) hUne
  refine ⟨hψnorm, ?_, ?_⟩
  · have hgap' := hgap.posSemidef_sub_smul_one
      (Matrix.nonneg_iff_posSemidef.mp (Finset.sum_nonneg fun j _ ↦ h0 j)).isHermitian hΩ hspan
    let chain := ManyBody.BondInteraction.toChainInteraction Φ
    have hchain : chain.hamiltonian = Φ.hamiltonian := ManyBody.Interaction.hamiltonian_extend
    have henergy := chain.re_inner_sub_le_of_overlap_of_range_one
      (ManyBody.Interaction.isHermitian_extend_term fun j ↦
        (IsSelfAdjoint.of_nonneg (h0 j)).isHermitian)
      (ManyBody.Interaction.norm_extend_term_le zero_le_one fun j ↦
        (CStarAlgebra.norm_le_one_iff_of_nonneg _ (h0 j)).mpr (h1 j)) hΩ
      (by rwa [hchain]) hw'norm hover
    rw [hchain] at henergy
    have hψenergy : (⟪ψ, toEuclideanLin Φ.hamiltonian ψ⟫_ℂ).re - E ≤ 8 * L * δ :=
      (sub_le_sub_right (hψmin _ hw'U hw'norm) E).trans henergy
    exact Entropy.norm_inner_ge_of_gap hDelta hgap' hΩ hψnorm hψenergy
  · have hψU' : ψ ∈ U := hψU
    rw [hUmap] at hψU'
    obtain ⟨v, hv', hvψ⟩ := Submodule.mem_map.mp hψU'
    have hvmps := isOpenMPS_leftChain_of_mem_span S hmps hv'
    have hcoord : (fun x ↦ ψ x) = fun x ↦ v (leftConfigOfFin x) := by
      rw [← hvψ]
      rfl
    rw [hcoord]
    exact hvmps.mono (Nat.mul_le_mul_right _ hcard)

/-- **The ground-state program finds the ground state under every valid oracle.** For every
ground pair with gap `Δ > 0` and every `R ≥ 1`, the output of the program with any valid
oracle is a unit vector with overlap at least `1 - 4 L / (R² Δ)` with the ground state, and
an open-boundary matrix product state whose bond dimension is bounded by the cardinality
budget times the bond budget of the sweep on the padded chain. LVV13, `algo53.tex`, lines
213--216 and 652--678, for every solver returning optimal solutions. -/
theorem groundStateProgram_spec_of_valid (hv : IsValidOracle o) {L : ℕ} (hL : 1 ≤ L)
    (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ j, 0 ≤ Φ.term j) (h1 : ∀ j, Φ.term j ≤ 1)
    {Delta : ℝ} (hDelta : 0 < Delta) {R : ℕ} (hR : 1 ≤ R)
    (E : ℝ) (Γ : EuclideanSpace ℂ (Fin L → Fin q))
    (hΩ : ‖Γ‖ = 1) (hgap : IsGapped Φ.hamiltonian E Delta)
    (hspan : groundSpace Φ.hamiltonian E = Submodule.span ℂ {Γ}) :
    let N := L + 2 * R ^ 2
    let ψ := FreeM.eval o (groundStateProgram hq Φ h0 h1 Delta R)
    ‖ψ‖ = 1 ∧ 1 - 4 * L / (R ^ 2 * Delta) ≤ ‖⟪Γ, ψ⟫_ℂ‖ ∧
      IsOpenMPS L q (lvvSuccessiveCardBound q (min Delta 1) N *
        max 1 (lvvSuccessiveBondBound q (min Delta 1) N)) (fun x ↦ ψ x) := by
  classical
  intro N ψ
  have hi : L ≤ N := Nat.le_add_right _ _
  let z : Fin q := ⟨0, by omega⟩
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (leftConfigOfFinEquiv (q := q) hi)
  let Φ' : ManyBody.BondInteraction N q :=
    Φ.padded hi (fun _ ↦ ManyBody.siteBasisPenalty z)
  let h0' := ManyBody.BondInteraction.padded_term_nonneg (hi := hi) h0
    fun _ ↦ (ManyBody.siteBasisPenalty_posSemidef z).nonneg
  let h1' := ManyBody.BondInteraction.padded_term_le_one (hi := hi) h1
    fun _ ↦ ManyBody.siteBasisPenalty_le_one z
  set S := FreeM.eval o (sweepProgram hq Φ' h0' h1' (min Delta 1) L) with hSdef
  have hψ : ψ = o (LinearAlgebraQuery.energyMinimizer L (lvvSuccessiveBondBound q (min Delta 1) N)
      Φ.hamiltonian (S.image fun w ↦ e.symm w)) := by
    simp only [ψ, groundStateProgram, FreeM.eval_bind, FreeM.eval_lift]
    rfl
  have hg : 0 < min Delta 1 := lt_min hDelta zero_lt_one
  have hN : 1 ≤ N := hL.trans hi
  obtain ⟨hcard, hmps, hviable⟩ := sweepProgram_spec_of_valid hv hq Φ' h0' h1' hg L hi
  simp only [show L ≠ 0 by omega, ↓reduceIte] at hcard hmps
  obtain ⟨hpn, hpg, hps⟩ := isGapped_paddedInteraction hL hi z Φ
    (Matrix.nonneg_iff_posSemidef.mp (Finset.sum_nonneg fun j _ ↦ h0 j)).isHermitian hΩ hgap
    hspan hDelta
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  set δ : ℝ := lvvSuccessiveError (min Delta 1) / N with hδdef
  have hδ1 : δ < 1 := (div_lt_one hNreal).mpr
    ((lvvSuccessiveError_min_lt_one hDelta).trans_le (by exact_mod_cast hN))
  obtain ⟨w, hw, hwnorm, herror, -⟩ :=
    (hviable E _ hpn hpg hps).exists_prefix_mps_of_paddedGroundVector hi z hΩ hδ1 hmps
  have hover : 1 - δ ≤ ‖⟪Γ, e.symm w⟫_ℂ‖ :=
    one_sub_le_norm_inner_of_norm_sub_sq_le (by rw [e.symm.norm_map, hwnorm]) hΩ herror
  obtain ⟨hψnorm, hbound, hψmps⟩ := energyMinimizer_spec_of_valid hv hi Φ h0 h1 hDelta E Γ hΩ hgap
    hspan S hcard hmps hw hwnorm hover (lvvSuccessiveBondBound q (min Delta 1) N)
  rw [← hψ] at hψnorm hbound hψmps
  refine ⟨hψnorm, le_trans ?_ hbound, hψmps⟩
  -- `8 L δ / Δ ≤ 4 L / (R² Δ)` since `δ ≤ 1 / (2 R²)`.
  have hR2 : (0 : ℝ) < (R : ℝ) ^ 2 := by positivity
  have hNR : 2 * (R : ℝ) ^ 2 ≤ N := by exact_mod_cast (show 2 * R ^ 2 ≤ N from Nat.le_add_left _ _)
  have hc1 : lvvSuccessiveError (min Delta 1) ≤ 1 := (lvvSuccessiveError_min_lt_one hDelta).le
  have hδle : δ ≤ 1 / (2 * (R : ℝ) ^ 2) := by
    rw [hδdef, div_le_div_iff₀ hNreal (by positivity)]
    nlinarith [lvvSuccessiveError_pos hg]
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have : 8 * L * δ / Delta ≤ 4 * L / (R ^ 2 * Delta) := by
    rw [div_le_div_iff₀ hDelta (by positivity)]
    calc 8 * L * δ * (R ^ 2 * Delta)
        ≤ 8 * L * (1 / (2 * (R : ℝ) ^ 2)) * (R ^ 2 * Delta) := by gcongr
      _ = 4 * L * Delta := by field_simp; ring
  linarith

/-- **The ground-state program finds the ground state** (LVV13, Theorem 1, the approximation
part). For every ground pair with gap `Δ > 0` and every `R ≥ 1`, the output of the program
with the honest oracle is a unit vector with overlap at least `1 - 4 L / (R² Δ)` with the
ground state, and an open-boundary matrix product state whose bond dimension is bounded by
the cardinality budget times the bond budget of the sweep on the padded chain. LVV13,
`algo53.tex`, lines 213--216 and 652--678. -/
theorem groundStateProgram_spec {L : ℕ} (hL : 1 ≤ L) (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ j, 0 ≤ Φ.term j) (h1 : ∀ j, Φ.term j ≤ 1)
    {Delta : ℝ} (hDelta : 0 < Delta) {R : ℕ} (hR : 1 ≤ R)
    (E : ℝ) (Γ : EuclideanSpace ℂ (Fin L → Fin q))
    (hΩ : ‖Γ‖ = 1) (hgap : IsGapped Φ.hamiltonian E Delta)
    (hspan : groundSpace Φ.hamiltonian E = Submodule.span ℂ {Γ}) :
    let N := L + 2 * R ^ 2
    let ψ := FreeM.eval honestOracle (groundStateProgram hq Φ h0 h1 Delta R)
    ‖ψ‖ = 1 ∧ 1 - 4 * L / (R ^ 2 * Delta) ≤ ‖⟪Γ, ψ⟫_ℂ‖ ∧
      IsOpenMPS L q (lvvSuccessiveCardBound q (min Delta 1) N *
        max 1 (lvvSuccessiveBondBound q (min Delta 1) N)) (fun x ↦ ψ x) :=
  groundStateProgram_spec_of_valid isValidOracle_honestOracle hL hq Φ h0 h1 hDelta hR E Γ hΩ hgap
    hspan

/-- Under every valid oracle, every query issued by the ground-state program is
bond-bounded. -/
theorem forallQueries_isBondBounded_groundStateProgram_of_valid (hv : IsValidOracle o) {L : ℕ}
    (hq : 2 ≤ q) (Φ : ManyBody.BondInteraction L q) (h0 : ∀ j, 0 ≤ Φ.term j)
    (h1 : ∀ j, Φ.term j ≤ 1) {Delta : ℝ} (hDelta : 0 < Delta) (R : ℕ) :
    ForallQueries o IsBondBounded (groundStateProgram hq Φ h0 h1 Delta R) := by
  classical
  have hg : 0 < min Delta 1 := lt_min hDelta zero_lt_one
  have hi : L ≤ L + 2 * R ^ 2 := Nat.le_add_right _ _
  let z : Fin q := ⟨0, by omega⟩
  simp only [groundStateProgram, forallQueries_bind, forallQueries_lift]
  refine ⟨forallQueries_isBondBounded_sweepProgram_of_valid hv hq _ _ _ hg L hi, ?_⟩
  intro w hw
  obtain ⟨v, hv', rfl⟩ := Finset.mem_image.mp hw
  have hmps := (sweepProgram_spec_of_valid hv hq (Φ.padded hi (fun _ ↦ ManyBody.siteBasisPenalty z))
    (ManyBody.BondInteraction.padded_term_nonneg (hi := hi) h0
      fun _ ↦ (ManyBody.siteBasisPenalty_posSemidef z).nonneg)
    (ManyBody.BondInteraction.padded_term_le_one (hi := hi) h1
      fun _ ↦ ManyBody.siteBasisPenalty_le_one z) hg L hi).2.1 v hv'
  split_ifs at hmps
  · exact hmps.mono (by simp)
  · exact hmps

/-- With the honest oracle, every query issued by the ground-state program is bond-bounded. -/
theorem forallQueries_isBondBounded_groundStateProgram {L : ℕ} (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ j, 0 ≤ Φ.term j) (h1 : ∀ j, Φ.term j ≤ 1)
    {Delta : ℝ} (hDelta : 0 < Delta) (R : ℕ) :
    ForallQueries honestOracle IsBondBounded (groundStateProgram hq Φ h0 h1 Delta R) :=
  forallQueries_isBondBounded_groundStateProgram_of_valid isValidOracle_honestOracle hq Φ h0 h1
    hDelta R

end TNLean.MPS.AreaLaw
