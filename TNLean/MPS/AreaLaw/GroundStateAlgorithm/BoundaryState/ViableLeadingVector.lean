/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.GroundStateAlgorithm.BoundaryState.Gluing
public import TNLean.MPS.AreaLaw.GroundStateAlgorithm.BoundaryState.ConstantRankCut
import QICLean.ManyBody.Hamiltonian.Chain.GapUpperBound
import QICLean.ManyBody.Hamiltonian.Chain.RangeOne
import QICLean.Analysis.Projection.PhaseError

/-!
# A trimmed witness for a viable set

A viable set with overlap tolerance `c/L`, where `c = (Δ/169)²`, admits a unit chain vector
of energy at most `E₀ + 8c` whose left support lies in its span. Comparing this vector directly
with a trimmed ground vector gives a low-rank approximation with overlap at least `1 - 4c`.
Trimming preserves the viable left support and gives energy at most `E₀ + 6√c`.
The construction retains an isometry from the actual bond space and the corresponding left
state, whose left factor remains in the span of the viable set.

**Scope restriction (nontrivial chains and bond bound):** Both theorems assume `0 < L` and
`2 ≤ q`, as recorded in `docs/paper-gaps/lvv13_nontrivial_chain.tex`, and use the library
bound `constantCutBond q 1 1 Δ c`. Its dependence on dimension and gap is documented in
`docs/paper-gaps/lvv13_constant_bond.tex`; the source's quantitative AKLV dependence
`exp(O(Δ⁻¹ log³ q log(1/c)))` remains separate.

This is an auxiliary version of Landau, Vazirani and Vidick, arXiv:1307.5143v1,
`References/1307.5143/algo53.tex`, Lemma `l:within`, lines 509–515.
-/

@[expose] public section

open ManyBody (interval_mono)

section TrimmingConstants

namespace TNLean.MPS.AreaLaw

/-- An auxiliary numerical estimate for the trimming energy in LVV13, Lemma `l:within`
(`References/1307.5143/algo53.tex`, lines 509–515). Substituting energy excess `δ = 8c`
and overlap loss `η = 4c` into `(δ + 2√(2η))/(1 - 2η)` gives
`(8c + 4√(2c))/(1 - 8c)`. This quantity is at most `6√c` when `0 ≤ c ≤ 1/1600`. -/
theorem trimming_energy_fraction_le_six_mul_sqrt {c : ℝ} (hc0 : 0 ≤ c)
    (hc : c ≤ 1 / 1600) :
    (8 * c + 4 * √(2 * c)) / (1 - 8 * c) ≤ 6 * √c := by
  have hden : 0 < 1 - 8 * c := by linarith only [hc]
  have hr0 := Real.sqrt_nonneg c
  have hrsq := Real.sq_sqrt hc0
  have hr : √c ≤ 1 / 40 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hc]⟩
  have hs : √(2 * c) ≤ 17 / 12 * √c := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨mul_nonneg (by norm_num) hr0, by linarith only [hrsq, hc0]⟩
  have hcr : 8 * c ≤ 1 / 5 * √c := by
    linarith only [mul_nonneg hr0 (sub_nonneg.mpr hr), hrsq]
  have hdenr : 597 / 100 * √c ≤ 6 * √c * (1 - 8 * c) := by
    linarith only [mul_nonneg hr0 (sub_nonneg.mpr hc)]
  apply (div_le_iff₀ hden).mpr
  calc
    8 * c + 4 * √(2 * c) ≤ 88 / 15 * √c := by linarith only [hs, hcr]
    _ ≤ 597 / 100 * √c := mul_le_mul_of_nonneg_right (by norm_num) hr0
    _ ≤ 6 * √c * (1 - 8 * c) := hdenr

/-- The three inequalities of LVV13, equation `eq:def-ce`
(`References/1307.5143/algo53.tex`, lines 290–293: the constant is defined on line 290 and the
display `eq:def-ce` occupies lines 291–293), together with positivity and the bound
`c ≤ 1/1600`, for `c = (Δ / 169)²` and `0 < Δ ≤ 4`. -/
theorem lvv_trimming_constant_bounds {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ4 : Δ ≤ 4) :
    0 < (Δ / 169) ^ 2 ∧ (Δ / 169) ^ 2 ≤ 1 / 1600 ∧
      (Δ / 169) ^ 2 * (1 + 1 / Δ) ≤ 1 / 2 ∧
      14 * √((Δ / 169) ^ 2) / Δ < 1 / 12 ∧
      84 * (Δ / 169) ^ 2 / Δ < 1 / 2 := by
  have hΔsq : Δ ^ 2 ≤ 16 := by
    linarith only [mul_nonneg hΔ0.le (sub_nonneg.mpr hΔ4), hΔ4]
  have hsmall : (Δ / 169) ^ 2 ≤ 1 / 1600 := by linarith only [hΔsq]
  have hratio : (Δ / 169) ^ 2 / Δ = Δ / 28561 := by
    apply (div_eq_iff hΔ0.ne').mpr
    ring
  have hsqrt : √((Δ / 169) ^ 2) = Δ / 169 :=
    Real.sqrt_sq (div_nonneg hΔ0.le (by norm_num))
  refine ⟨pow_pos (div_pos hΔ0 (by norm_num)) 2, hsmall, ?_, ?_, ?_⟩
  · rw [mul_add, mul_one, mul_one_div, hratio]
    linarith only [hsmall, hΔ4]
  · rw [hsqrt]
    apply (div_lt_iff₀ hΔ0).mpr
    linarith only [hΔ0]
  · rw [mul_div_assoc, hratio]
    linarith only [hΔ4]

/-- Auxiliary energy estimates at LVV13's constant, for Lemma `l:within`
(`References/1307.5143/algo53.tex`, lines 509–515). These are numerical inequalities,
without an assertion about chain states. -/
theorem lvv_trimming_energy_bounds {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ4 : Δ ≤ 4) :
    (8 * (Δ / 169) ^ 2 + 4 * √(2 * (Δ / 169) ^ 2)) / (1 - 8 * (Δ / 169) ^ 2) ≤
        6 * √((Δ / 169) ^ 2) ∧
      6 * √((Δ / 169) ^ 2) ≤ Δ / 12 := by
  obtain ⟨hc0, hc, -⟩ := lvv_trimming_constant_bounds hΔ0 hΔ4
  refine ⟨trimming_energy_fraction_le_six_mul_sqrt hc0.le hc, ?_⟩
  rw [Real.sqrt_sq (div_nonneg hΔ0.le (by norm_num))]
  linarith only [hΔ0]

end TNLean.MPS.AreaLaw

end TrimmingConstants

section ViableTrimmedWitness

open scoped Matrix.Norms.L2Operator

open ManyBody (interval ChainInteraction)

open Matrix
open scoped InnerProductSpace Matrix Kronecker ComplexOrder

open ManyBody (IsGapped groundSpace)

namespace TNLean.MPS.AreaLaw

variable {L q : ℕ}

/-- A viable set admits a normalized trimmed witness with the library's constant bond
bound and energy excess at most `6√c`, where `c = (Δ/169)²`. This is the auxiliary form of
LVV13, `algo53.tex`, Lemma `l:within`, lines 509–515, under the scope of this module.
The bond isometry and the left state retain the support condition used in Lemma `l:leading`,
lines 493–505. -/
theorem _root_.ManyBody.ChainInteraction.exists_trimmed_witness_of_isViable
    (h : ChainInteraction L q 1) (hh : ∀ X, (h.term X).IsHermitian) (hhJ : ∀ X, ‖h.term X‖ ≤ 1)
        (hpos : ∀ X, (h.term X).PosSemidef)
    (hL : 0 < L) (hq : 2 ≤ q) {E₀ Δ : ℝ} (hΔ : 0 < Δ)
    {Γ : EuclideanSpace ℂ (Fin L → Fin q)}
    (hΩ : ‖Γ‖ = 1) (hgap : IsGapped h.hamiltonian E₀ Δ)
    (hspan : groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Γ}) {k : ℕ}
    {S : Set (LeftBlockVector L q k)}
    (hviable : IsViable Γ (((Δ / 169) ^ 2) / L) S) :
    ∃ (w : EuclideanSpace ℂ (Fin L → Fin q)) (m : ℕ)
      (W : Matrix (CutRight L q k) (Fin m) ℂ)
      (x : (CutLeft L q k × CutSite L q k) × Fin m → ℂ),
      ‖w‖ = 1 ∧ w ∈ leftSupportSubmodule S ∧
      (ManyBody.cutMatrix (interval L 0 k) w).rank ≤ constantCutBond q 1 1 Δ ((Δ / 169) ^ 2) ∧
      (⟪w, toEuclideanLin h.hamiltonian w⟫_ℂ).re ≤ E₀ + 6 * √((Δ / 169) ^ 2) ∧
      Wᴴ * W = 1 ∧ m ≤ constantCutBond q 1 1 Δ ((Δ / 169) ^ 2) ∧
      WithLp.ofLp w ∘ (gluingCut L q k).symm =
        ((1 : Matrix (CutLeft L q k × CutSite L q k)
          (CutLeft L q k × CutSite L q k) ℂ) ⊗ₖ W) *ᵥ x ∧
      (cutSpanProjection S ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ x = x := by
  classical
  let c : ℝ := (Δ / 169) ^ 2
  have hΔ4 : Δ ≤ 4 := by
    simpa only [mul_one] using h.gap_le_four_mul_of_range_one hh hhJ hL hq hΩ hgap hspan
  obtain ⟨hc0, hc, -⟩ := lvv_trimming_constant_bounds hΔ hΔ4
  change 0 < c at hc0
  change c ≤ 1 / 1600 at hc
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hcdiv : c / L ≤ c := div_le_self hc0.le hL1
  obtain ⟨ψ, hψ, hψΓ, hψS⟩ := hviable
  have hΓψ : 1 - c / L ≤ ‖⟪Γ, ψ⟫_ℂ‖ := by
    rw [norm_inner_symm]
    exact hψΓ
  have hE := h.re_inner_le_of_overlap_div_of_range_one hh hhJ hΩ hspan hL hψ hΓψ
  let D := constantCutBond q 1 1 Δ c
  obtain ⟨PΓ, hPΓ⟩ := exists_isTrimmingProjection
    (ManyBody.cutVector (X := fun _ ↦ Fin q) (interval L 0 k) Γ) D
  let u := ‖chainTrim Γ k PΓ‖⁻¹ • chainTrim Γ k PΓ
  have hB := h.one_sub_le_re_inner_chainTrim hh hhJ (by omega : 1 ≤ q) (by norm_num)
    hΔ hΩ hgap hspan hc0 k hPΓ
  have hu : ‖u‖ = 1 := norm_normalized_chainTrim_eq_one (by linarith only [hc] : c < 1) hB
  have huD : (ManyBody.cutMatrix (interval L 0 k) u).rank ≤ D :=
    rank_cutMatrix_normalized_chainTrim_le hPΓ
  have huΓ : 1 - c ≤ ‖⟪u, Γ⟫_ℂ‖ := hB.trans (Complex.re_le_norm _)
  have huψ : 1 - 4 * c ≤ ‖⟪u, ψ⟫_ℂ‖ := by
    have hov := one_sub_two_mul_add_le_norm_inner hu hψ hΩ hc0.le
      (by linarith only [hc] : c ≤ 1) (div_nonneg hc0.le (Nat.cast_nonneg L))
      (hcdiv.trans (by linarith only [hc] : c ≤ 1)) huΓ hψΓ
    linarith only [hov, hcdiv]
  obtain ⟨HL, HR, K, hsplit, hHL, hHR, hK0, hK1⟩ :=
    h.exists_cut_decomposition_of_range_one hhJ hpos k
  obtain ⟨w, m, W, x, hw, hwD, hwE, hwPV, hW, hmD, hwx, hxPV⟩ :=
    exists_trimmed_witness_chain hsplit hHL hHR hK0 hK1
      (hgap.posSemidef_sub_ground (ManyBody.Interaction.isHermitian_hamiltonian hh) hΔ.le)
          hψ hE hu huD huψ
      (by linarith only [hc] : 2 * (4 * c) < 1)
      ((spanProjection_mul_cutMatrix_eq_iff (S := S)).mpr hψS)
  refine ⟨w, m, W, x, hw, (spanProjection_mul_cutMatrix_eq_iff (S := S)).mp hwPV,
    hwD, ?_, hW, hmD, hwx, hxPV⟩
  have hsqrt4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt : √(2 * (4 * c)) = 2 * √(2 * c) := by
    rw [show 2 * (4 * c) = 4 * (2 * c) by ring, Real.sqrt_mul (by norm_num), hsqrt4]
  have hf : (8 * c + 2 * √(2 * (4 * c))) / (1 - 2 * (4 * c)) =
      (8 * c + 4 * √(2 * c)) / (1 - 8 * c) := by
    rw [hsqrt]
    ring
  rw [hf] at hwE
  exact hwE.trans (add_le_add le_rfl (trimming_energy_fraction_le_six_mul_sqrt hc0.le hc))

end TNLean.MPS.AreaLaw

end ViableTrimmedWitness
