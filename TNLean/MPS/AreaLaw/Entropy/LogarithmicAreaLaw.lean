/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Entropy.ChainInterval
public import QICLean.ManyBody.Sites.Lattice.Line
public import QICLean.ManyBody.Hamiltonian.GroundSpace
public import QICLean.ManyBody.Entropy.RegionEntropy
public import TNLean.MPS.AreaLaw.Entropy.AreaLaw
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Logarithmic dimension dependence and polynomial range dependence

For fixed interaction range, the logarithmic interaction-energy estimate gives
an area-law coefficient bounded by a range-dependent multiple of `log q ^ 3`.
The coefficient is evaluated at local dimension two and is chosen before the
chain length, Hamiltonian, ground vector and region.

Source: the TNLean one-dimensional note, `part1_arealaw.tex`, Remark `rem:sharper`,
lines 711–745. The two general dimension-logarithmic bounds use the finite-range interaction model
without a consecutive-window hypothesis. The polynomial-range bound additionally
requires every nonzero interaction to occupy a full contained consecutive window.
Its absolute coefficient is fixed before the local dimension, interaction range,
term norm bound, gap, chain length, Hamiltonian, ground vector and region.
Range zero and local dimension one are handled by their zero-entropy conclusions.

**Scope restriction (full windows):** `chainAreaLaw_of_consecutive_terms_polynomial_range`
and `domainAreaLaw_of_consecutive_terms_polynomial_range` assume that every nonzero
interaction occupies a full window of `R + 1` consecutive sites contained in the chain or
domain; recorded in `docs/paper-gaps/tnlean_one_dimensional_discount_constants.tex`,
section "Full consecutive windows".
-/

@[expose] public section

section

/-!
## The one-dimensional area law on a finite set of integers

Theorem A of the one-dimensional note is stated for every finite set `Λ ⊂ ℤ` with its
induced path graph, whose edges join consecutive integers that both lie in `Λ`. This module
states the model on such a domain and reduces Theorem A to the chain of `|Λ|` sites.

The sites of `Λ` are labelled `0, …, |Λ| - 1` in increasing order (`sitePos`). A support of
range `R` is a nonempty set of sites of diameter at most `R` in the graph distance of the
induced path graph; such a support never contains two sites on opposite sides of a gap of
`Λ`, and its labels span at most `R + 1` consecutive values, so it is also a support of range
`R` of the chain of `|Λ|` sites. An admissible Hamiltonian on `Λ` is therefore a finite-range
Hamiltonian on that chain, with zero terms on the chain supports that straddle a gap.

The chain bound counts the chain edges at the gaps of `Λ`, which are not edges of `Λ`. The
reduction removes them. At a gap no term crosses, so the gapped ground vector has zero
entropy on the prefix of the chain ending at the gap: in cut coordinates the Hamiltonian is
`H₁ ⊗ 1 + 1 ⊗ H₂`, whose gapped ground vector is a product vector. On a region `P` of zero
entropy, the Araki–Lieb inequality and strong subadditivity give `S(A ∆ P) = S(A)` for every
region `A`, and flipping a prefix toggles exactly one boundary edge of the chain. Flipping
the prefixes at the gaps where the region changes leaves a region of the same entropy whose
boundary edges on the chain are the edges of `∂_Λ A`.

This replaces the factorization of the note, under which the ground vector is a product of
component ground vectors and entropy and edge boundary add over components, by the vanishing
entropy of unions of components; only the two-factor product lemma is used.

## Main definitions

An interaction on `Λ`, one term for each support of range `R` in the sense of
`ManyBody.IsDomainSupport`, is an interaction on the chain by its extension
`ManyBody.Interaction.extend` along the injection `ManyBody.DomainSupport.toChainSupport`.

* `ManyBody.domainBoundaryEdges` and `ManyBody.domainRegion` give the boundary `∂_Λ A`
  and the sites in `A`.

## Main results

The zero entropy of a cut that splits no term and the flips of regions of zero entropy are the
site-generic lemmas `ManyBody.Interaction.entropy_eq_zero_of_forall_subset_or_disjoint` and
`ManyBody.regionEntropy_symmDiff_eq_of_eq_zero`.

* `regionEntropy_le_mul_card_domainBoundaryEdges`: Theorem A on `Λ` with the constant
  `C_int(q, R, J, Δ)`.
* `domainAreaLaw`: Theorem A with the constant `C₀(q, R) (1 + J/Δ)`.

## References

* TNLean note, *A one-dimensional area law and matrix product state approximation from a global
  gap* (`gapped-2d-notes/one_dimensional_area_law_and_mps`), `part0_preamble.tex`, the setting and
  Theorem A (`thm:A`), and `part1_arealaw.tex`, Section 2 (`sec:setting`), first reduction.
-/

open ManyBody (ChainSupport DomainSupport DomainSupport.toChainSupport
  DomainSupport.toChainSupport_injective IsChainSupport IsDomainSupport boundaryEdges
  exists_sitePos_eq interval mem_boundaryEdges mem_interval sitePos sitePos_mem
  val_eq_add_one_of_sitePos_eq_add_one DomainInteraction)

open Matrix
open scoped ComplexOrder Kronecker symmDiff Matrix.Norms.L2Operator

open ManyBody (IsGapped groundSpace)

namespace TNLean.MPS.AreaLaw

/-! ### Theorem A on a finite set of integers -/

section TheoremA

variable {Λ : Finset ℤ} {q R : ℕ} {J Δ : ℝ}

/-- **Theorem A on a finite set of integers.** For a gapped ground vector `Ω` of an
admissible Hamiltonian on a finite set `Λ ⊂ ℤ`, the entropy of the sites in every `A ⊆ ℤ` is
at most `C_int(q, R, J, Δ)` times the number of edges of `∂_Λ A`.

The proof is the component reduction of the note. At an edge of the chain of `|Λ|` sites
that joins sites at nonconsecutive integers no support crosses, so the prefix ending there
has zero entropy (`ManyBody.Interaction.entropy_eq_zero_of_forall_subset_or_disjoint`), and
flipping the region on that prefix changes neither its entropy nor any boundary edge but that
one. After the flips at the boundary edges of this kind, the region has exactly `|∂_Λ A|`
boundary edges on the chain, and the chain bound `regionEntropy_le_mul_card_boundaryEdges` applies.
TNLean note, `part0_preamble.tex`, Theorem A (`thm:A`), and `part1_arealaw.tex`, Section 2
(`sec:setting`), first reduction. -/
theorem regionEntropy_le_mul_card_domainBoundaryEdges (hq : 1 ≤ q) (hJ : 0 ≤ J) (hΔ : 0 < Δ)
    (h : DomainInteraction Λ q R) (hh : ∀ X, (h.term X).IsHermitian) (hhJ : ∀ X, ‖h.term X‖ ≤ J)
        {E₀ : ℝ} {Ω : EuclideanSpace ℂ (Fin Λ.card → Fin q)}
    (hΩ : ‖Ω‖ = 1) (hgap : IsGapped h.hamiltonian E₀ Δ)
    (hspan : groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω}) (A : Finset ℤ) :
    ManyBody.regionEntropy (X := fun _ ↦ Fin q) Ω (ManyBody.domainRegion Λ A) ≤
      chainIntervalEntropyBound q R J Δ * (ManyBody.domainBoundaryEdges Λ A).card := by
  obtain ⟨A', hS, hB⟩ := h.exists_regionEntropy_eq_card_boundaryEdges_eq hh hΔ hΩ hgap hspan A
  let hc : ManyBody.ChainInteraction Λ.card q R :=
    h.extend DomainSupport.toChainSupport DomainSupport.toChainSupport_injective (fun Y ↦ Y.val)
      fun _ ↦ subset_rfl
  have hext : hc.hamiltonian = h.hamiltonian := ManyBody.Interaction.hamiltonian_extend
  rw [← hext] at hgap hspan
  have hchain := regionEntropy_le_mul_card_boundaryEdges hq hJ hΔ hc
      (ManyBody.Interaction.isHermitian_extend_term hh)
      (ManyBody.Interaction.norm_extend_term_le hJ hhJ) hΩ hgap hspan A'
  simpa only [hS, hB] using hchain

/-- **The one-dimensional area law** (Theorem A). For every local dimension `q ≥ 1`, range
`R`, term norm `J ≥ 0` and gap `Δ > 0` there is a constant, namely `C₀(q, R) (1 + J/Δ)`, such
that for every finite set `Λ ⊂ ℤ`, every admissible Hamiltonian on `Λ`, every gapped ground
vector `Ω` and every `A ⊆ ℤ`, the sites of `Λ` in `A` satisfy `S_Ω(A) ≤ C |∂_Λ A|`.
TNLean note, `part0_preamble.tex`, Theorem A (`thm:A`). -/
theorem domainAreaLaw (hq : 1 ≤ q) (hJ : 0 ≤ J) (hΔ : 0 < Δ) :
    ∃ C : ℝ, 0 ≤ C ∧ C = chainAreaLawConst q R * (1 + J / Δ) ∧
      ∀ Λ : Finset ℤ, ∀ h : DomainInteraction Λ q R, (∀ X, (h.term X).IsHermitian) →
          (∀ X, ‖h.term X‖ ≤ J) → ∀ E₀ : ℝ,
        ∀ Ω : EuclideanSpace ℂ (Fin Λ.card → Fin q),
          ‖Ω‖ = 1 → IsGapped h.hamiltonian E₀ Δ →
          groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω} → ∀ A : Finset ℤ,
            ManyBody.regionEntropy (X := fun _ ↦ Fin q) Ω (ManyBody.domainRegion Λ A) ≤
              C * (ManyBody.domainBoundaryEdges Λ A).card := by
  have hle := chainIntervalEntropyBound_le (q := q) (R := R) hq hJ hΔ
  have h0 := chainIntervalEntropyBound_nonneg (q := q) (R := R) hq hJ hΔ
  refine ⟨chainAreaLawConst q R * (1 + J / Δ), h0.trans hle, rfl, ?_⟩
  intro Λ h hh hhJ E₀ Ω hΩ hgap hspan A
  refine (regionEntropy_le_mul_card_domainBoundaryEdges hq hJ hΔ h hh hhJ hΩ hgap hspan A).trans ?_
  exact mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)

end TheoremA

end TNLean.MPS.AreaLaw

end

open scoped Matrix.Norms.L2Operator

open ManyBody (ChainSupport DomainSupport DomainSupport.toChainSupport
  DomainSupport.toChainSupport_injective IsDomainSupport boundaryEdges interval sitePos
  ChainInteraction DomainInteraction)

open ManyBody (IsGapped groundSpace)

open ManyBody (regionEntropy_eq_zero_of_localDimension_one)

namespace TNLean.MPS.AreaLaw

variable {L q R : ℕ} {J Δ : ℝ}

/-- The coefficient `K_R` of `log³ q` in the area-law constant at fixed range: `C₀(2, R)`
with the energy entry of `C₁(2, R)` replaced by its logarithmic entry, divided by
`log³ 2`. Source: the note, Remark `rem:sharper`, `part1_arealaw.tex`, lines 711–745. -/
noncomputable def chainLogCubeConst (R : ℕ) : ℝ :=
  ((8 * R * Real.log 2 + Real.log 2) *
      (5 + 64 * Real.exp 1 * ManyBody.chainCrossConst R *
          Real.log (Real.exp 1 * (2 : ℝ) ^ (R + 1)) ^ 2 + 128 * ManyBody.chainBudgetConst 2 R) +
      1024 * Real.exp 1 * ManyBody.chainBudgetConst 2 R) / Real.log 2 ^ 3

/-- The area-law coefficient grows at most cubically in the logarithm of the local
dimension, with the range fixed. The energy entry of `C₁(q, R)` is bounded by its logarithmic
entry `64 e N_R log² (e q^{R + 1})`, so the coefficient of `log³ q` is `C₀(2, R)` with the
energy entry replaced by that logarithmic entry at `q = 2`. Source: the note, Remark
`rem:sharper`, `part1_arealaw.tex`, lines 711–745. -/
theorem chainAreaLawConst_le_mul_log_cube (hq : 2 ≤ q) :
    chainAreaLawConst q R ≤ chainLogCubeConst R * Real.log (q : ℝ) ^ 3 := by
  unfold chainLogCubeConst
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcx : Real.log 2 ≤ Real.log (q : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hq)
  have hx : 0 ≤ Real.log (q : ℝ) := hc.le.trans hcx
  let t : ℝ := Real.log (q : ℝ) / Real.log 2
  have ht : 1 ≤ t := (one_le_div hc).mpr hcx
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have ht2 : 1 ≤ t ^ 2 := one_le_pow₀ ht
  have ht23 : t ^ 2 ≤ t ^ 3 := by
    calc t ^ 2 = t ^ 2 * 1 := by ring
         _ ≤ t ^ 2 * t := mul_le_mul_of_nonneg_left ht (sq_nonneg t)
         _ = t ^ 3 := by ring
  have hlog : Real.log (q : ℝ) = Real.log 2 * t := by
    dsimp only [t]
    field_simp [hc.ne']
  have hℓ (d : ℝ) (hd : 0 < d) :
      Real.log (Real.exp 1 * d ^ (R + 1)) = 1 + ((R : ℝ) + 1) * Real.log d := by
    rw [Real.log_mul (Real.exp_ne_zero 1) (pow_ne_zero _ hd.ne'), Real.log_exp, Real.log_pow,
      Nat.cast_add, Nat.cast_one]
  set ℓ₂ : ℝ := Real.log (Real.exp 1 * (2 : ℝ) ^ (R + 1))
  have hℓ₂ : ℓ₂ = 1 + ((R : ℝ) + 1) * Real.log 2 := hℓ 2 (by norm_num)
  have hℓq : Real.log (Real.exp 1 * (q : ℝ) ^ (R + 1)) ≤ ℓ₂ * t := by
    rw [hℓ (q : ℝ) (by exact_mod_cast (show 0 < q by omega)), hℓ₂, hlog]
    have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    nlinarith only [ht, hR, hc]
  have hℓq0 : 0 ≤ Real.log (Real.exp 1 * (q : ℝ) ^ (R + 1)) := by
    rw [hℓ (q : ℝ) (by exact_mod_cast (show 0 < q by omega))]
    positivity
  have hℓsq : Real.log (Real.exp 1 * (q : ℝ) ^ (R + 1)) ^ 2 ≤ ℓ₂ ^ 2 * t ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hℓq0 hℓq 2
  have hN : (0 : ℝ) ≤ ManyBody.chainCrossConst R := Nat.cast_nonneg _
  have hB : ManyBody.chainBudgetConst q R ≤ ManyBody.chainBudgetConst 2 R * t ^ 2 := by
    calc ManyBody.chainBudgetConst q R
        ≤ (ManyBody.chainBudgetConst 2 R / Real.log 2 ^ 2) * Real.log (q : ℝ) ^ 2 :=
          ManyBody.chainBudgetConst_le_mul_log_sq hq
      _ = ManyBody.chainBudgetConst 2 R * t ^ 2 := by simp only [t, div_pow]; ring
  have hB2 : 1 ≤ ManyBody.chainBudgetConst 2 R := ManyBody.one_le_chainBudgetConst 2 R
  have hE : min (32 * ManyBody.chainCrossConst R * (q : ℝ) ^ (2 * (R + 1)))
      (64 * Real.exp 1 * ManyBody.chainCrossConst R *
        Real.log (Real.exp 1 * (q : ℝ) ^ (R + 1)) ^ 2) ≤
      64 * Real.exp 1 * ManyBody.chainCrossConst R * ℓ₂ ^ 2 * t ^ 2 :=
    (min_le_right _ _).trans (by
      rw [show 64 * Real.exp 1 * ManyBody.chainCrossConst R * ℓ₂ ^ 2 * t ^ 2 =
        64 * Real.exp 1 * ManyBody.chainCrossConst R * (ℓ₂ ^ 2 * t ^ 2) by ring]
      exact mul_le_mul_of_nonneg_left hℓsq (by positivity))
  set C₁' : ℝ := 5 + 64 * Real.exp 1 * ManyBody.chainCrossConst R * ℓ₂ ^ 2 +
    128 * ManyBody.chainBudgetConst 2 R
  have hC : chainShellConst q R ≤ C₁' * t ^ 2 := by
    rw [chainShellConst, cutShellConst, cutBudgetConst_chainCrossConst]
    linarith only [hE, hB, ht2]
  have hC0 : 0 ≤ chainShellConst q R := cutShellConst_nonneg _ q R
  have hpre : 8 * R * Real.log (q : ℝ) + Real.log 2 ≤ (8 * R * Real.log 2 + Real.log 2) * t := by
    rw [hlog]
    have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    nlinarith only [ht, hR, hc]
  have hpre0 : 0 ≤ 8 * R * Real.log (q : ℝ) + Real.log 2 := by positivity
  have hfirst : (8 * R * Real.log (q : ℝ) + Real.log 2) * chainShellConst q R ≤
      ((8 * R * Real.log 2 + Real.log 2) * C₁') * t ^ 3 := by
    calc (8 * R * Real.log (q : ℝ) + Real.log 2) * chainShellConst q R
        ≤ ((8 * R * Real.log 2 + Real.log 2) * t) * (C₁' * t ^ 2) :=
          mul_le_mul hpre hC hC0 (by positivity)
      _ = ((8 * R * Real.log 2 + Real.log 2) * C₁') * t ^ 3 := by ring
  have hlast : 1024 * Real.exp 1 * ManyBody.chainBudgetConst q R ≤
      (1024 * Real.exp 1 * ManyBody.chainBudgetConst 2 R) * t ^ 3 := by
    have hB3 := hB.trans (mul_le_mul_of_nonneg_left ht23 (zero_le_one.trans hB2))
    calc 1024 * Real.exp 1 * ManyBody.chainBudgetConst q R
        ≤ 1024 * Real.exp 1 * (ManyBody.chainBudgetConst 2 R * t ^ 3) :=
          mul_le_mul_of_nonneg_left hB3 (by positivity)
      _ = (1024 * Real.exp 1 * ManyBody.chainBudgetConst 2 R) * t ^ 3 := by ring
  calc chainAreaLawConst q R
      = (8 * R * Real.log (q : ℝ) + Real.log 2) * chainShellConst q R +
          1024 * Real.exp 1 * ManyBody.chainBudgetConst q R := rfl
    _ ≤ ((8 * R * Real.log 2 + Real.log 2) * C₁') * t ^ 3 +
          (1024 * Real.exp 1 * ManyBody.chainBudgetConst 2 R) * t ^ 3 := add_le_add hfirst hlast
    _ = _ := by
      simp only [C₁', ℓ₂, t, div_pow]
      field_simp

/-- For fixed interaction range, the original gapped chain satisfies an area law
with explicit coefficient proportional to `(1 + J/Δ) log³ q`.
Source: the note, Remark `rem:sharper`, `part1_arealaw.tex`, lines 711–745. -/
theorem regionEntropy_le_log_cube_mul_card_boundaryEdges (hq : 1 ≤ q)
    (hJ : 0 ≤ J) (hΔ : 0 < Δ) (h : ChainInteraction L q R) (hh : ∀ X, (h.term X).IsHermitian)
        (hhJ : ∀ X, ‖h.term X‖ ≤ J)
    {E₀ : ℝ} {Ω : EuclideanSpace ℂ (Fin L → Fin q)}
    (hΩ : ‖Ω‖ = 1) (hgap : IsGapped h.hamiltonian E₀ Δ)
    (hspan : groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω}) (A : Finset (Fin L)) :
    ManyBody.regionEntropy (X := fun _ ↦ Fin q) Ω A ≤
      chainLogCubeConst R * (1 + J / Δ) *
        Real.log (q : ℝ) ^ 3 * (boundaryEdges L A).card := by
  by_cases hq2 : 2 ≤ q
  · have hθ : 0 ≤ 1 + J / Δ := by positivity
    have hbound := (chainIntervalEntropyBound_le (q := q) (R := R) hq hJ hΔ).trans
      (mul_le_mul_of_nonneg_right (chainAreaLawConst_le_mul_log_cube (R := R) hq2) hθ)
    refine (regionEntropy_le_mul_card_boundaryEdges hq hJ hΔ h hh hhJ hΩ hgap hspan A).trans
      ((mul_le_mul_of_nonneg_right hbound (Nat.cast_nonneg _)).trans_eq ?_)
    ring
  · have hqeq : q = 1 := by omega
    subst q
    rw [regionEntropy_eq_zero_of_localDimension_one hΩ A]
    norm_num

/-- Scalar window-budget bound after normalizing by a positive logarithmic lower
bound. Source: the one-dimensional note, Remark `rem:sharper`, lines 706–745. -/
private theorem consecutive_window_budget_le_range_log_sq (c y r : ℝ)
    (hc : 0 < c) (hy : c ≤ y) (hr : 1 ≤ r) :
    1 + 2 * r * (1 + (r + 1) * y) ^ 2 ≤
      ((c⁻¹) ^ 2 + 2 * (c⁻¹ + 2) ^ 2) * r * (r * y) ^ 2 := by
  have hy0 : 0 ≤ y := hc.le.trans hy
  have hcx : c ≤ r * y := hy.trans (le_mul_of_one_le_left hy0 hr)
  have hu : 1 ≤ c⁻¹ * (r * y) := by
    simpa only [div_eq_mul_inv, mul_comm] using (one_le_div hc).mpr hcx
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hlin : 1 + (r + 1) * y ≤ (c⁻¹ + 2) * (r * y) := by
    linarith only [hu, mul_nonneg (sub_nonneg.mpr hr) hy0]
  have hsq : (1 + (r + 1) * y) ^ 2 ≤ ((c⁻¹ + 2) * (r * y)) ^ 2 :=
    (sq_le_sq₀ (by positivity) (by positivity)).mpr hlin
  have hu2 : 1 ≤ (c⁻¹) ^ 2 * (r * y) ^ 2 := by
    simpa only [mul_pow] using (one_le_pow₀ hu (n := 2))
  have huR : 1 ≤ (c⁻¹) ^ 2 * r * (r * y) ^ 2 := by
    calc 1 ≤ (c⁻¹) ^ 2 * (r * y) ^ 2 := hu2
         _ ≤ r * ((c⁻¹) ^ 2 * (r * y) ^ 2) :=
           le_mul_of_one_le_left (by positivity) hr
         _ = _ := by ring
  calc
    _ ≤ (c⁻¹) ^ 2 * r * (r * y) ^ 2 +
        2 * r * ((c⁻¹ + 2) * (r * y)) ^ 2 :=
      add_le_add huR (mul_le_mul_of_nonneg_left hsq (by positivity))
    _ = _ := by ring

/-- Absorb the additive entropy coefficient using a positive lower bound on the
range times the dimension logarithm. Source: Remark `rem:sharper`, lines 706–745. -/
private theorem area_law_coefficient_le_budget_mul_log (c x B E : ℝ) (hc : 0 < c)
    (hx : c ≤ x) (hB : 1 ≤ B) (hE0 : 0 ≤ E) (hE : E ≤ 64 * Real.exp 1 * B) :
    (8 * x + c) * (5 + E + 128 * B) + 1024 * Real.exp 1 * B ≤
      (1197 + 576 * Real.exp 1 + 1024 * Real.exp 1 / c) * B * x := by
  have hx0 : 0 ≤ x := hc.le.trans hx
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hfirst : 5 + E + 128 * B ≤ (133 + 64 * Real.exp 1) * B := by
    nlinarith only [hB, hE]
  have hfirst0 : 0 ≤ 5 + E + 128 * B := by positivity
  have hpre : 8 * x + c ≤ 9 * x := by linarith
  have hprod : (8 * x + c) * (5 + E + 128 * B) ≤ 9 * x * ((133 + 64 * Real.exp 1) * B) :=
    mul_le_mul hpre hfirst hfirst0 (by positivity)
  have htail : 1024 * Real.exp 1 * B ≤ (1024 * Real.exp 1 / c) * B * x := by
    calc
      _ = (1024 * Real.exp 1 / c) * B * c := by
        field_simp [hc.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hx (by positivity)
  nlinarith only [hprod, htail]

/-- A scalar estimate for the consecutive-window budget. The constants are
absolute and are fixed before the local dimension and interaction range.
Source: the one-dimensional note, Remark rem:sharper, lines 706–745. -/
private theorem consecutive_window_coefficient_le_range_log_cube :
    let c : ℝ := Real.log 2
    let C : ℝ := 1197 + 576 * Real.exp 1 + 1024 * Real.exp 1 / c
    let K : ℝ := (c⁻¹) ^ 2 + 2 * (c⁻¹ + 2) ^ 2
    0 < C ∧ 0 < K ∧ ∀ (q R : ℕ), 2 ≤ q → 1 ≤ R →
      windowAreaLawConst q R ≤ C * K * (R : ℝ) * Real.log ((q : ℝ) ^ R) ^ 3 := by
  dsimp only
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨by positivity, by positivity, ?_⟩
  intro q R hq hR
  have hB := ManyBody.one_le_windowBudgetConst q R
  rw [← cutBudgetConst_two_mul] at hB
  unfold windowAreaLawConst cutAreaLawConst cutShellConst cutBudgetConst at *
  push_cast at hB ⊢
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hy : Real.log 2 ≤ Real.log (q : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hq)
  have hr : 1 ≤ (R : ℝ) := by exact_mod_cast hR
  have hlog : Real.log (Real.exp 1 * (q : ℝ) ^ (R + 1)) =
      1 + ((R : ℝ) + 1) * Real.log (q : ℝ) := by
    rw [Real.log_mul (Real.exp_ne_zero 1) (pow_ne_zero _ hq0.ne'),
      Real.log_exp, Real.log_pow, Nat.cast_add, Nat.cast_one]
  set ℓ : ℝ := Real.log (Real.exp 1 * (q : ℝ) ^ (R + 1))
  let B : ℝ := 1 + 2 * (R : ℝ) * ℓ ^ 2
  let C : ℝ := 1197 + 576 * Real.exp 1 + 1024 * Real.exp 1 / Real.log 2
  let K : ℝ := ((Real.log 2)⁻¹) ^ 2 + 2 * ((Real.log 2)⁻¹ + 2) ^ 2
  have hbudget : B ≤ K * (R : ℝ) * ((R : ℝ) * Real.log (q : ℝ)) ^ 2 := by
    dsimp only [B, K]
    rw [hlog]
    exact consecutive_window_budget_le_range_log_sq (Real.log 2) (Real.log (q : ℝ)) (R : ℝ) hc hy hr
  replace hB : 1 ≤ B := hB
  have hx : Real.log 2 ≤ (R : ℝ) * Real.log (q : ℝ) :=
    hy.trans (le_mul_of_one_le_left (hc.le.trans hy) hr)
  have hE : min (32 * (2 * (R : ℝ)) * (q : ℝ) ^ (2 * (R + 1)))
      (64 * Real.exp 1 * (2 * (R : ℝ)) * ℓ ^ 2) ≤ 64 * Real.exp 1 * B := by
    refine (min_le_right _ _).trans ?_
    dsimp only [B]
    nlinarith only [Real.exp_pos 1]
  have hE0 : 0 ≤ min (32 * (2 * (R : ℝ)) * (q : ℝ) ^ (2 * (R + 1)))
      (64 * Real.exp 1 * (2 * (R : ℝ)) * ℓ ^ 2) := by positivity
  have hcoef := area_law_coefficient_le_budget_mul_log (Real.log 2)
    ((R : ℝ) * Real.log (q : ℝ)) B _ hc hx hB hE0 hE
  have hcombine : C * B * ((R : ℝ) * Real.log (q : ℝ)) ≤
      C * (K * (R : ℝ) * ((R : ℝ) * Real.log (q : ℝ)) ^ 2) *
        ((R : ℝ) * Real.log (q : ℝ)) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hbudget (by dsimp only [C]; positivity))
      (hc.le.trans hx)
  calc
    _ = (8 * ((R : ℝ) * Real.log (q : ℝ)) + Real.log 2) *
          (5 + min (32 * (2 * (R : ℝ)) * (q : ℝ) ^ (2 * (R + 1)))
            (64 * Real.exp 1 * (2 * (R : ℝ)) * ℓ ^ 2) + 128 * B) +
        1024 * Real.exp 1 * B := by ring
    _ ≤ C * B * ((R : ℝ) * Real.log (q : ℝ)) := by
      simpa only [C, mul_assoc] using hcoef
    _ ≤ C * (K * (R : ℝ) * ((R : ℝ) * Real.log (q : ℝ)) ^ 2) *
        ((R : ℝ) * Real.log (q : ℝ)) := hcombine
    _ = _ := by rw [Real.log_pow]; ring

/-- Absolute polynomial dependence on the interaction range for full contained
consecutive-window interactions. Source: the one-dimensional note, Remark
`rem:sharper`, `part1_arealaw.tex`, lines 706–745. -/
theorem chainAreaLaw_of_consecutive_terms_polynomial_range :
    ∃ Cabs : ℝ, 0 < Cabs ∧
      Cabs = (1197 + 576 * Real.exp 1 + 1024 * Real.exp 1 / Real.log 2) *
        (((Real.log 2)⁻¹) ^ 2 + 2 * ((Real.log 2)⁻¹ + 2) ^ 2) ∧
      ∀ (q R : ℕ) (J Δ : ℝ), 1 ≤ q → 0 ≤ J → 0 < Δ →
        ∀ L : ℕ, ∀ h : ChainInteraction L q R, (∀ X, (h.term X).IsHermitian) →
            (∀ X, ‖h.term X‖ ≤ J) →
          (∀ X : ChainSupport L R, h.term X ≠ 0 →
            ∃ a : ℕ, a + R + 1 ≤ L ∧ X.val = interval L a (a + R + 1)) →
          ∀ E₀ : ℝ, ∀ Ω : EuclideanSpace ℂ (Fin L → Fin q),
            ‖Ω‖ = 1 → IsGapped h.hamiltonian E₀ Δ →
            groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω} →
            ∀ A : Finset (Fin L),
              ManyBody.regionEntropy (X := fun _ ↦ Fin q) Ω A ≤
                Cabs * (1 + J / Δ) * (R : ℝ) * Real.log ((q : ℝ) ^ R) ^ 3 *
                  (boundaryEdges L A).card := by
  obtain ⟨hC, hK, hscalar⟩ := consecutive_window_coefficient_le_range_log_cube
  refine ⟨_, mul_pos hC hK, rfl, ?_⟩
  intro q R J Δ hq hJ hΔ L h hh hhJ hwindow E₀ Ω hΩ hgap hspan A
  by_cases hpos : 2 ≤ q ∧ 1 ≤ R
  · obtain ⟨Cphys, hCphys, hCeq, hbound⟩ :=
      chainAreaLaw_of_consecutive_terms q R J Δ hq hJ hΔ
    have hscalar' := hscalar q R hpos.1 hpos.2
    have hphysical := hbound L h hh hhJ hwindow E₀ Ω hΩ hgap hspan A
    have hθ : 0 ≤ 1 + J / Δ := by positivity
    have hlast := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hscalar' hθ)
      (Nat.cast_nonneg (boundaryEdges L A).card)
    rw [hCeq] at hphysical
    exact hphysical.trans (by convert hlast using 1; ring)
  · by_cases hR0 : R = 0
    · subst R
      rw [h.regionEntropy_eq_zero_of_range_zero hh hΔ hΩ hgap hspan A]
      simp
    · have hq1 : q = 1 := by omega
      subst q
      rw [regionEntropy_eq_zero_of_localDimension_one hΩ A]
      simp

/-- Full physical windows remain full windows after increasing relabelling.
Source: the one-dimensional note, part1_arealaw.tex, lines 64–93 and 706–748. -/
private theorem _root_.ManyBody.DomainInteraction.extend_consecutive_terms
    {Λ : Finset ℤ} {q R : ℕ} (h : DomainInteraction Λ q R)
    (hwindow : ∀ X : DomainSupport Λ R, h.term X ≠ 0 →
      ∃ a : ℤ, X.val.image (sitePos Λ) = Finset.Ico a (a + (R : ℤ) + 1)) :
    ∀ Y : ChainSupport Λ.card R, (h.extend DomainSupport.toChainSupport
        DomainSupport.toChainSupport_injective (fun Z ↦ Z.val) fun _ ↦ subset_rfl).term Y ≠ 0 →
      ∃ a : ℕ, a + R + 1 ≤ Λ.card ∧ Y.val = interval Λ.card a (a + R + 1) := by
  classical
  intro Y hY
  by_cases hk : ∃ X : DomainSupport Λ R, DomainSupport.toChainSupport X = Y
  · obtain ⟨X, rfl⟩ := hk
    change Function.extend DomainSupport.toChainSupport h.term 0 X.toChainSupport ≠ 0 at hY
    rw [DomainSupport.toChainSupport_injective.extend_apply] at hY
    obtain ⟨a, ha⟩ := hwindow X hY
    have hc := congrArg Finset.card ha
    rw [Finset.card_image_of_injective _ (sitePos Λ).injective, Int.card_Ico] at hc
    have hlen : a + (R : ℤ) + 1 - a = ((R + 1 : ℕ) : ℤ) := by omega
    rw [hlen, Int.toNat_natCast] at hc
    exact (DomainSupport.toChainSupport X).property.exists_eq_interval_of_card_eq hc
  · exact (hY (ManyBody.Interaction.extend_term_eq_zero (not_exists.mp hk))).elim

/-- The absolute polynomial-range bound on a finite subset of the integers.
Only nonzero interactions are required to be full contained windows in the original sites.
Source: the one-dimensional note, part1_arealaw.tex, lines 64–93 and 706–748. -/
theorem domainAreaLaw_of_consecutive_terms_polynomial_range :
    ∃ Cabs : ℝ, 0 < Cabs ∧
      Cabs = (1197 + 576 * Real.exp 1 + 1024 * Real.exp 1 / Real.log 2) *
        (((Real.log 2)⁻¹) ^ 2 + 2 * ((Real.log 2)⁻¹ + 2) ^ 2) ∧
      ∀ (q R : ℕ) (J Δ : ℝ), 1 ≤ q → 0 ≤ J → 0 < Δ →
        ∀ Λ : Finset ℤ, ∀ h : DomainInteraction Λ q R, (∀ X, (h.term X).IsHermitian) →
            (∀ X, ‖h.term X‖ ≤ J) →
          (∀ X : DomainSupport Λ R, h.term X ≠ 0 →
            ∃ a : ℤ,
              X.val.image (sitePos Λ) = Finset.Ico a (a + (R : ℤ) + 1)) →
          ∀ E₀ : ℝ, ∀ Ω : EuclideanSpace ℂ (Fin Λ.card → Fin q),
            ‖Ω‖ = 1 → IsGapped h.hamiltonian E₀ Δ →
            groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω} →
            ∀ A : Finset ℤ,
              ManyBody.regionEntropy (X := fun _ ↦ Fin q)
                Ω (ManyBody.domainRegion Λ A) ≤
                Cabs * (1 + J / Δ) * (R : ℝ) * Real.log ((q : ℝ) ^ R) ^ 3 *
                  (ManyBody.domainBoundaryEdges Λ A).card := by
  obtain ⟨Cabs, hCabs, hCeq, hchain⟩ :=
    chainAreaLaw_of_consecutive_terms_polynomial_range
  refine ⟨Cabs, hCabs, hCeq, ?_⟩
  intro q R J Δ hq hJ hΔ Λ h hh hhJ hwindow E₀ Ω hΩ hgap hspan A
  obtain ⟨A', hS, hB⟩ := h.exists_regionEntropy_eq_card_boundaryEdges_eq hh hΔ hΩ hgap hspan A
  let hc : ChainInteraction Λ.card q R :=
    h.extend DomainSupport.toChainSupport DomainSupport.toChainSupport_injective (fun Y ↦ Y.val)
      fun _ ↦ subset_rfl
  have hext : hc.hamiltonian = h.hamiltonian := ManyBody.Interaction.hamiltonian_extend
  rw [← hext] at hgap hspan
  have hbound := hchain q R J Δ hq hJ hΔ Λ.card hc
    (ManyBody.Interaction.isHermitian_extend_term hh)
    (ManyBody.Interaction.norm_extend_term_le hJ hhJ)
    (h.extend_consecutive_terms hwindow) E₀ Ω hΩ hgap hspan A'
  simpa only [hS, hB] using hbound

end TNLean.MPS.AreaLaw
