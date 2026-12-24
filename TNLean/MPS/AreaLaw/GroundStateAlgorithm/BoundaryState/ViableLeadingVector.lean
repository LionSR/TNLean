/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.GroundStateAlgorithm.BoundaryState.Gluing
public import TNLean.MPS.AreaLaw.GroundStateAlgorithm.BoundaryState.ConstantRankCut
import QICLean.Channel.Gluing.BoundaryDensitySelection
import QICLean.ManyBody.Hamiltonian.Chain.GapUpperBound
import QICLean.ManyBody.Hamiltonian.Chain.RangeOne
import QICLean.Analysis.Isometry.IsometricDomainExtension
import QICLean.Analysis.Projection.PhaseError

/-!
# A minimizing boundary state and its leading vector

A viable set supplies a low-energy trimmed witness and an isometry on its actual right
Schmidt space. Every boundary point close to this witness admits a density matrix minimizing
the left energy under the boundary and support constraints. Its eigenvector of eigenvalue
larger than one half extends to a unit chain vector in the viable span, with energy at most
`E₀ + Δ/12` and ground-state overlap at least `11/12`.

Source: Landau, Vazirani and Vidick, arXiv:1307.5143v1, `algo53.tex`, equation `eq:conv`,
lines 472–476, and Lemma `l:leading`, lines 493–505, using Lemma `l:within`, lines 509–515.

**Scope restriction (nontrivial chains and bond bound):** Both theorems assume `0 < L` and
`2 ≤ q`, as recorded in `docs/paper-gaps/lvv13_nontrivial_chain.tex`, and use the library
bound `constantCutBond q 1 1 Δ c`. Its dependence on dimension and gap is documented in
`docs/paper-gaps/lvv13_constant_bond.tex`; the source's quantitative AKLV dependence
`exp(O(Δ⁻¹ log³ q log(1/c)))` remains separate.

The leading-vector theorem concerns any boundary point within the convex program's tolerance
of the actual boundary state, which includes the closest net element of Lemma `l:leading`
(lines 493–495). The net and its cardinality bound (Claim `c:2`) remain an open gap, recorded
in `docs/paper-gaps/lvv13_leading_net_point.tex`.

It also contains the following results.

* `ManyBody.ChainInteraction.exists_trimmed_witness_of_isViable`: a trimmed witness for a viable
  set.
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

/-!
## A trimmed witness for a viable set

A viable set with overlap tolerance `c/L`, where `c = (Δ/169)²`, admits a unit chain vector
of energy at most `E₀ + 8c` whose left support lies in its span. Comparing this vector directly
with a trimmed ground vector gives a low-rank approximation with overlap at least `1 - 4c`.
Trimming preserves the viable left support and gives energy at most `E₀ + 6√c`.
The construction retains an isometry from the actual bond space and the corresponding left
state, whose left factor remains in the span of the viable set.

This is an auxiliary version of Landau, Vazirani and Vidick, arXiv:1307.5143v1,
`References/1307.5143/algo53.tex`, Lemma `l:within`, lines 509–515.
-/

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
      (reindex (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
          (interval_mono (le_refl 0) (Nat.sub_le k 1)))
          (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
              (interval_mono (le_refl 0) (Nat.sub_le k 1)))
          (spanProjection S) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ x = x := by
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

section ViableLeadingVector

open ManyBody (interval ChainInteraction)

open Matrix
open scoped InnerProductSpace ComplexOrder Kronecker Matrix.Norms.L2Operator

open ManyBody (IsGapped groundSpace)

namespace TNLean.MPS.AreaLaw

variable {L q k : ℕ}

/-- A viable set supplies the feasible witness, a minimizing boundary state, and a dominant
low-energy vector. This is the library-bond form of LVV13, `algo53.tex`, equation `eq:conv`,
lines 472–476, and Lemma `l:leading`, lines 493–505. The boundary point is chosen after the
witness's actual bond space; no optimizer or witness energy bound is assumed. -/
theorem _root_.ManyBody.ChainInteraction.exists_boundary_minimizer_leading_vector_of_isViable
    [NeZero q]
    (h : ChainInteraction L q 1) (hh : ∀ X, (h.term X).IsHermitian) (hhJ : ∀ X, ‖h.term X‖ ≤ 1)
        (hpos : ∀ X, (h.term X).PosSemidef)
    (hL : 0 < L) (hq : 2 ≤ q) {E₀ Δ : ℝ} (hΔ : 0 < Δ)
    {Γ : EuclideanSpace ℂ (Fin L → Fin q)}
    (hΩ : ‖Γ‖ = 1) (hgap : IsGapped h.hamiltonian E₀ Δ)
    (hspan : groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Γ})
    {S : Set (LeftBlockVector L q k)}
    (hviable : IsViable Γ (((Δ / 169) ^ 2) / L) S) :
    let c : ℝ := (Δ / 169) ^ 2
    let D := constantCutBond q 1 1 Δ c
    let P := reindex
      (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
          (interval_mono (le_refl 0) (Nat.sub_le k 1)))
      (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q)
          (interval_mono (le_refl 0) (Nat.sub_le k 1)))
      (spanProjection S)
    ∃ (HL B : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
      (w : EuclideanSpace ℂ (Fin L → Fin q)) (m : ℕ)
      (W : Matrix (CutRight L q k) (Fin m) ℂ)
      (x : (CutLeft L q k × CutSite L q k) × Fin m → ℂ),
      h.hamiltonian = HL + B ∧
      ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) HL (interval L 0 k) ∧
      ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) B (interval L 0 (k - 1))ᶜ ∧
      ‖B‖ ≤ 2 * L ∧ ‖w‖ = 1 ∧ w ∈ leftSupportSubmodule S ∧
      (ManyBody.cutMatrix (interval L 0 k) w).rank ≤ D ∧
      (⟪w, toEuclideanLin h.hamiltonian w⟫_ℂ).re ≤ E₀ + 6 * √c ∧
      Wᴴ * W = 1 ∧ m ≤ D ∧
      WithLp.ofLp w ∘ (gluingCut L q k).symm =
        ((1 : Matrix (CutLeft L q k × CutSite L q k)
          (CutLeft L q k × CutSite L q k) ℂ) ⊗ₖ W) *ᵥ x ∧
      ‖WithLp.toLp 2 x‖ = 1 ∧ (P ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ x = x ∧
      ∀ X : Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ,
        traceNorm (partialTraceFirst (vecMulVec x (star x)) - X) ≤ c / (2 * L) →
        ∃ (σ : Matrix ((CutLeft L q k × CutSite L q k) × Fin m)
            ((CutLeft L q k × CutSite L q k) × Fin m) ℂ)
          (u : EuclideanSpace ℂ ((CutLeft L q k × CutSite L q k) × Fin m)) (μ : ℝ),
          let v : EuclideanSpace ℂ (Fin L → Fin q) := WithLp.toLp 2
            ((((1 : Matrix (CutLeft L q k × CutSite L q k)
              (CutLeft L q k × CutSite L q k) ℂ) ⊗ₖ W) *ᵥ WithLp.ofLp u) ∘ gluingCut L q k)
          σ.PosSemidef ∧ σ.trace = 1 ∧
          (P ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * σ = σ ∧
          traceNorm (partialTraceFirst σ - X) ≤ c / (2 * L) ∧
          (∀ ρ : Matrix ((CutLeft L q k × CutSite L q k) × Fin m)
              ((CutLeft L q k × CutSite L q k) × Fin m) ℂ,
            ρ.PosSemidef → ρ.trace = 1 →
            (P ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * ρ = ρ →
            traceNorm (partialTraceFirst ρ - X) ≤ c / (2 * L) →
            (σ * (leftCutOperator k HL ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))).trace.re ≤
              (ρ * (leftCutOperator k HL ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))).trace.re) ∧
          ‖u‖ = 1 ∧ σ *ᵥ WithLp.ofLp u = (μ : ℂ) • WithLp.ofLp u ∧ 1 / 2 < μ ∧
          (P ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ WithLp.ofLp u = WithLp.ofLp u ∧
          ‖v‖ = 1 ∧ v ∈ leftSupportSubmodule S ∧
          (⟪v, toEuclideanLin h.hamiltonian v⟫_ℂ).re ≤ E₀ + Δ / 12 ∧
          1 - 1 / 12 ≤ ‖⟪Γ, v⟫_ℂ‖ := by
  classical
  let c : ℝ := (Δ / 169) ^ 2
  let D := constantCutBond q 1 1 Δ c
  let P := reindex
    (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q) (interval_mono (le_refl 0) (Nat.sub_le k 1)))
    (ManyBody.subsetSplitEquiv (fun _ : Fin L ↦ Fin q) (interval_mono (le_refl 0) (Nat.sub_le k 1)))
    (spanProjection S)
  obtain ⟨w, m, W, x, hw, hwS, hwD, hwE, hW, hmD, hwx, hxP⟩ :=
    h.exists_trimmed_witness_of_isViable hh hhJ hpos hL hq hΔ hΩ hgap hspan hviable
  change (ManyBody.cutMatrix (interval L 0 k) w).rank ≤ D at hwD
  change m ≤ D at hmD
  obtain ⟨HL, B, hsplit, hHL, hBS, hBn⟩ := h.exists_gluing_decomposition_of_range_one hhJ k
  let J := (1 : Matrix (CutLeft L q k × CutSite L q k)
    (CutLeft L q k × CutSite L q k) ℂ) ⊗ₖ W
  have hJ : Jᴴ * J = 1 := by
    simp only [J, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
      Matrix.one_mul, hW, one_kronecker_one]
  have hcoord : ‖WithLp.toLp 2 (WithLp.ofLp w ∘ (gluingCut L q k).symm)‖ = ‖w‖ := by
    have heq : (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (gluingCut L q k)) w =
        WithLp.toLp 2 (WithLp.ofLp w ∘ (gluingCut L q k).symm) := by
      ext i
      rfl
    rw [← heq]
    exact (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (gluingCut L q k)).norm_map w
  have hxnorm : ‖WithLp.toLp 2 x‖ = 1 := by
    have hn := norm_toLp_mulVec_of_isometry J hJ (WithLp.toLp 2 x)
    change ‖WithLp.toLp 2 (J *ᵥ x)‖ = ‖WithLp.toLp 2 x‖ at hn
    rw [← hwx] at hn
    exact hn.symm.trans (hcoord.trans hw)
  refine ⟨HL, B, w, m, W, x, hsplit, hHL, hBS, hBn, hw, hwS, hwD, hwE, hW, hmD,
    hwx, hxnorm, hxP, ?_⟩
  intro X hX
  let η := c / (2 * L)
  obtain ⟨σ, hσ, htr, hσP, hσX, hmin, hopt, hτ⟩ :=
    Matrix.exists_boundary_density_minimizer P (leftCutOperator k HL) X η
      (WithLp.toLp 2 x) hxnorm hxP hX
  have hΔ4 : Δ ≤ 4 := by
    simpa only [mul_one] using h.gap_le_four_mul_of_range_one hh hhJ hL hq hΩ hgap hspan
  obtain ⟨hc0, hc, -, hnum, -⟩ := lvv_trimming_constant_bounds hΔ hΔ4
  change 0 < c at hc0
  change c ≤ 1 / 1600 at hc
  change 14 * √c / Δ < 1 / 12 at hnum
  have hcr : 2 * c ≤ √c := by
    have hr0 := Real.sqrt_nonneg c
    have hr2 := Real.sq_sqrt hc0.le
    have hr : √c ≤ 1 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hc]⟩
    linarith only [hr2, mul_nonneg hr0 (sub_nonneg.mpr hr)]
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hηeq : 2 * η = c / L := by
    dsimp only [η]
    field_simp [hL0]
  have hBτ : ‖B‖ * (2 * η) ≤ 2 * c := by
    rw [hηeq]
    calc
      ‖B‖ * (c / L) ≤ (2 * L) * (c / L) :=
        mul_le_mul_of_nonneg_right hBn (div_nonneg hc0.le (Nat.cast_nonneg _))
      _ = 2 * c := by field_simp [hL0]
  have htwo : 2 * (6 * √c + ‖B‖ * (2 * η)) ≤ 14 * √c := by
    linarith only [hBτ, hcr]
  have hgood : 14 * √c < Δ / 12 := by
    have hh := (div_lt_iff₀ hΔ).mp hnum
    linarith only [hh]
  have h4 : 4 * (6 * √c + ‖B‖ * (2 * η)) < Δ := by
    linarith only [htwo, hgood, hΔ]
  have hHC : (HL + B).IsHermitian := by rw [← hsplit]; exact
      (ManyBody.Interaction.isHermitian_hamiltonian hh)
  have hgapC : IsGapped (HL + B) E₀ Δ := by rw [← hsplit]; exact hgap
  have hspanC : groundSpace (HL + B) E₀ = Submodule.span ℂ {Γ} := by
    rw [← hsplit]; exact hspan
  have hwE' : (⟪w, toEuclideanLin (HL + B) w⟫_ℂ).re ≤ E₀ + 6 * √c := by
    rw [← hsplit]
    exact hwE
  obtain ⟨u, μ, hu, hueig, hμ, huE, huov⟩ :=
    exists_leading_eigenvector_chain (L := L) (q := q) (k := k) (e := 6 * √c) (τ := 2 * η)
      hHL hBS disjoint_compl_left hΔ hHC hΩ hgapC hspanC W hW x hwx hwE' hσ htr hopt hτ h4
  have hμ0 : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith only [hμ])
  have hQu : (P ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ WithLp.ofLp u =
      WithLp.ofLp u := by
    have heig : (μ : ℂ) •
        ((P ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ WithLp.ofLp u) =
        (μ : ℂ) • WithLp.ofLp u := by
      rw [← mulVec_smul, ← hueig, mulVec_mulVec, hσP, hueig]
    have hh := congrArg (fun z ↦ (μ : ℂ)⁻¹ • z) heig
    simpa only [smul_smul, inv_mul_cancel₀ hμ0, one_smul] using hh
  let v := WithLp.toLp 2 ((J *ᵥ WithLp.ofLp u) ∘ gluingCut L q k)
  have hv : ‖v‖ = 1 := by
    have heq : (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (gluingCut L q k).symm)
        (WithLp.toLp 2 (J *ᵥ WithLp.ofLp u)) = v := by
      ext i
      rfl
    rw [← heq, LinearIsometryEquiv.norm_map]
    exact (norm_toLp_mulVec_of_isometry J hJ u).trans hu
  have hinter : (P ⊗ₖ (1 : Matrix (CutRight L q k) (CutRight L q k) ℂ)) * J =
      J * (P ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) := by
    simp only [J, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hvP : (P ⊗ₖ (1 : Matrix (CutRight L q k) (CutRight L q k) ℂ)) *ᵥ
      (J *ᵥ WithLp.ofLp u) = J *ᵥ WithLp.ofLp u := by
    rw [mulVec_mulVec, hinter, ← mulVec_mulVec, hQu]
  have hvS : v ∈ leftSupportSubmodule S :=
    mem_leftSupportSubmodule_of_gluingCut_fixed S (J *ᵥ WithLp.ofLp u) hvP
  refine ⟨σ, u, μ, hσ, htr, hσP, hσX, hmin, hu, hueig, hμ, hQu, hv, hvS, ?_, ?_⟩
  · rw [← hsplit] at huE
    exact huE.trans (add_le_add le_rfl (htwo.trans hgood.le))
  · have herr : 2 * (6 * √c + ‖B‖ * (2 * η)) / Δ ≤ 1 / 12 := by
      apply (div_le_iff₀ hΔ).mpr
      linarith only [htwo, hgood]
    linarith only [huov, herr]

end TNLean.MPS.AreaLaw

end ViableLeadingVector
