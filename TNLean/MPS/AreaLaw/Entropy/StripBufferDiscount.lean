/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Entropy.Filter.BufferedRectangleEntropy
import QICLean.Entropy.Surprisal.TailRadiusWeights
import TNLean.MPS.AreaLaw.Entropy.UniformShellDiscount
import QICLean.ManyBody.Entropy.RegionEntropyInequalities

/-!
# Buffered discount and entropy bound for a strip

This is a strip extension of the one-dimensional note. The proof applies the arbitrary-site
logarithmic buffered discount to the actual lattice Hamiltonian, with uniform weights
`2/m`, and derives the energy bound `Δ/2` from its cut budget. The Araki–Lieb closure uses
at most `2mRw` physical sites in the buffer. The constants are fixed before either side
length, the Hamiltonian, and its ground vector.

Source: one-dimensional note, `part1_arealaw.tex`, Lemma `lem:buffer`, Section 5,
and Remark `rem:sharper`, lines 405–409, 648–679, and 702–748. The strip conclusion
extends the note. The gap is the unique-ground-vector projector gap of the note's
preamble, lines 193–206; a degenerate ground-space gap is not sufficient here.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

open ManyBody (IsGapped groundSpace AdmissibleSupport PlaneInteraction rectangularDomain)

namespace TNLean.MPS.AreaLaw

/-- The shell count has a linear energy threshold and a square-root tail threshold. -/
noncomputable def stripShellCount (q R w : ℕ) (J Δ : ℝ) : ℕ :=
  ⌈4 + 64 * Real.exp 1 * (J / Δ) * (ManyBody.stripBudgetConst q R * w) +
    128 * Real.sqrt ((1 + J / Δ) * (ManyBody.stripBudgetConst q R * w))⌉₊

/-- The buffered discount with energy derived from the original interactions. -/
theorem two_mul_condEntropy_stripInterval_le {L w q R : ℕ} {J Δ : ℝ}
    (hq : 1 ≤ q) (hw : 1 ≤ w) (hJ : 0 ≤ J) (hΔ : 0 < Δ)
    (h : PlaneInteraction (rectangularDomain L w) q R) (hh : ∀ X, (h.term X).IsHermitian)
        (hhJ : ∀ X, ‖h.term X‖ ≤ J) {E₀ : ℝ}
    {Ω : EuclideanSpace ℂ (↥(rectangularDomain L w) → Fin q)}
    (hΩ : ‖Ω‖ = 1) (hgap : IsGapped h.hamiltonian E₀ Δ)
    (hspan : groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω}) (a b : ℕ) :
    let m := stripShellCount q R w J Δ
    let T := ManyBody.stripInterval L w (a - m * R) (b + m * R) \ ManyBody.stripInterval L w a b
    2 * (ManyBody.regionEntropy (X := fun _ ↦ Fin q)
          Ω (ManyBody.stripInterval L w a b ∪ T) - ManyBody.regionEntropy Ω T) ≤
      ManyBody.regionEntropy Ω (ManyBody.stripInterval L w a b) +
        4096 * Real.exp 1 * (J / Δ) * (ManyBody.stripBudgetConst q R * w) / m +
        m * Real.log 2 := by
  classical
  intro m Tbuf
  let B : ℝ := ManyBody.stripBudgetConst q R * w
  have hB1 : 1 ≤ B := by
    have h₁ := ManyBody.one_le_stripBudgetConst q R
    have h₂ : (1 : ℝ) ≤ w := by exact_mod_cast hw
    dsimp [B]
    nlinarith
  have hθ : 0 ≤ J / Δ := div_nonneg hJ hΔ.le
  have hm : 4 + 64 * Real.exp 1 * (J / Δ) * B +
      128 * Real.sqrt ((1 + J / Δ) * B) ≤ m := Nat.le_ceil _
  have hm4 : (4 : ℝ) ≤ m := by
    have : 0 ≤ 64 * Real.exp 1 * (J / Δ) * B := by positivity
    linarith [Real.sqrt_nonneg ((1 + J / Δ) * B)]
  have hmpos : (0 : ℝ) < m := by linarith
  have hmE : 64 * Real.exp 1 * (J / Δ) * B ≤ m := by
    linarith [Real.sqrt_nonneg ((1 + J / Δ) * B)]
  have hmT : 128 * Real.sqrt ((1 + J / Δ) * B) ≤ m := by
    have : 0 ≤ 64 * Real.exp 1 * (J / Δ) * B := by positivity
    linarith
  have hD : Monotone fun j ↦ ManyBody.stripInterval L w (a - (j + 1) * R) (b + (j + 1) * R) :=
    fun i j hij ↦ by
      have hd : (i + 1) * R ≤ (j + 1) * R := Nat.mul_le_mul_right R (Nat.succ_le_succ hij)
      exact ManyBody.stripInterval_mono (by omega) (by omega)
  have hbudget (j : ℕ) := ManyBody.cutLogBudget_stripInterval_le_mul hq hw L R
    (a - (j + 1) * R) (b + (j + 1) * R)
  have henergy (j : ℕ) : ∑ Y ∈ ManyBody.crossingTerms (fun Y : AdmissibleSupport _ R ↦ Y.val)
      (ManyBody.stripInterval L w (a - (j + 1) * R) (b + (j + 1) * R)),
      Real.log (Real.exp 1 * Entropy.supportDim (fun _ ↦ q) Y.val) ^ 2 * J ≤ B * J := by
    rw [← Finset.sum_mul]
    have hb := hbudget j
    simp only [ManyBody.cutLogBudget, Entropy.cutLogBudget, Function.comp_apply] at hb
    exact mul_le_mul_of_nonneg_right (by linarith only [hb]) hJ
  have hhalf : 32 * Real.exp 1 * (B * J) / m ≤ Δ / 2 := by
    rw [div_le_iff₀ hmpos]
    have hE' : 64 * Real.exp 1 * J * B ≤ m * Δ :=
      (div_le_iff₀ hΔ).mp (le_of_eq_of_le (by ring) hmE)
    linarith only [hE']
  have key := two_mul_condEntropy_le_of_uniform_shells_half (n := fun _ ↦ q)
    (X := ManyBody.stripInterval L w a b)
    (Z := ManyBody.stripInterval L w (a - m * R) (b + m * R)) hD
    (fun _ ↦ ManyBody.stripInterval_mono (Nat.sub_le _ _) (Nat.le_add_right _ _))
    (fun j hj ↦ by
      have hd : (j + 1) * R ≤ m * R := Nat.mul_le_mul_right R hj
      exact ManyBody.stripInterval_mono (by omega) (by omega))
    (by exact_mod_cast hm4) hΩ h.mem hh hhJ hJ hΔ hgap hspan (fun j _ ↦ hbudget j) hmT hhalf
    (prefixEnergyLE_uniform_logarithmic hD (by exact_mod_cast hmpos) hΩ h.mem hh hhJ hJ hΔ
      (fun Y _ _ ↦ ManyBody.strip_single_splitting Y) hspan (fun j _ ↦ hbudget j) hmT
      fun j _ ↦ henergy j)
  linarith only [key]

/-- A coefficient for the shell count, depending only on local dimension and range. -/
noncomputable def stripShellConst (q R : ℕ) : ℝ :=
  5 + (64 * Real.exp 1 + 128) * ManyBody.stripBudgetConst q R

/-- The shell count is linear in width and in one plus the inverse relative gap. -/
theorem stripShellCount_le {q R w : ℕ} {J Δ : ℝ} (hw : 1 ≤ w)
    (hJ : 0 ≤ J) (hΔ : 0 < Δ) :
    (stripShellCount q R w J Δ : ℝ) ≤ stripShellConst q R * (1 + J / Δ) * w := by
  have hθ : 0 ≤ J / Δ := div_nonneg hJ hΔ.le
  have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hb := ManyBody.one_le_stripBudgetConst q R
  let B : ℝ := ManyBody.stripBudgetConst q R * w
  have hB1 : 1 ≤ B := by dsimp [B]; nlinarith
  have htB : 1 ≤ (1 + J / Δ) * B := by nlinarith
  have hsqrt : Real.sqrt ((1 + J / Δ) * B) ≤ (1 + J / Δ) * B := by
    calc _ ≤ Real.sqrt (((1 + J / Δ) * B) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith only [htB])
      _ = _ := Real.sqrt_sq (by positivity)
  have hc : (stripShellCount q R w J Δ : ℝ) ≤
      5 + 64 * Real.exp 1 * (J / Δ) * B + 128 * Real.sqrt ((1 + J / Δ) * B) := by
    have hnonneg : 0 ≤ 4 + 64 * Real.exp 1 * (J / Δ) * B +
        128 * Real.sqrt ((1 + J / Δ) * B) := by positivity
    exact (Nat.ceil_lt_add_one hnonneg).le.trans_eq (by ring)
  have he : 0 ≤ 64 * Real.exp 1 := by positivity
  have h₁ : 64 * Real.exp 1 * (J / Δ) * B ≤
      64 * Real.exp 1 * ((1 + J / Δ) * B) := by nlinarith
  have h₂ : 5 ≤ 5 * ((1 + J / Δ) * w) := by nlinarith only [hθ, hw']
  dsimp only [B] at *
  unfold stripShellConst
  linarith only [hc, hsqrt, h₁, h₂]

/-- The explicit entropy coefficient in the strip extension. -/
noncomputable def stripAreaLawConst (q R : ℕ) : ℝ :=
  (8 * R * Real.log q + Real.log 2) * stripShellConst q R +
    1024 * Real.exp 1 * ManyBody.stripBudgetConst q R

/-- Scalar relaxation of the actual shell and discount costs. -/
private theorem stripEntropyBound_le {q R w : ℕ} {J Δ : ℝ}
    (hq : 1 ≤ q) (hw : 1 ≤ w) (hJ : 0 ≤ J) (hΔ : 0 < Δ) :
    let m := stripShellCount q R w J Δ
    8 * (m : ℝ) * R * w * Real.log q +
      4096 * Real.exp 1 * (J / Δ) * (ManyBody.stripBudgetConst q R * w) / m + m * Real.log 2 ≤
      stripAreaLawConst q R * (1 + J / Δ) * (w : ℝ) ^ 2 := by
  intro m
  let B : ℝ := ManyBody.stripBudgetConst q R * w
  have hθ : 0 ≤ J / Δ := div_nonneg hJ hΔ.le
  have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hB1 : 1 ≤ B := by
    have := ManyBody.one_le_stripBudgetConst q R
    dsimp [B]
    nlinarith
  have hm4 : (4 : ℝ) ≤ m := by
    have hc : 4 + 64 * Real.exp 1 * (J / Δ) * B +
        128 * Real.sqrt ((1 + J / Δ) * B) ≤ m := Nat.le_ceil _
    have : 0 ≤ 64 * Real.exp 1 * (J / Δ) * B := by positivity
    linarith [Real.sqrt_nonneg ((1 + J / Δ) * B)]
  have hmpos : (0 : ℝ) < m := by linarith only [hm4]
  have hlog : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  have herr : 4096 * Real.exp 1 * (J / Δ) * B / m ≤
      1024 * Real.exp 1 * ManyBody.stripBudgetConst q R * (1 + J / Δ) * (w : ℝ) ^ 2 := by
    rw [div_le_iff₀ hmpos]
    have hcoef : 0 ≤ 1024 * Real.exp 1 * B := by positivity
    have ht : J / Δ ≤ (1 + J / Δ) * w := by
      calc _ ≤ 1 + J / Δ := by linarith only [hθ]
        _ ≤ _ := le_mul_of_one_le_right (by linarith only [hθ]) hw'
    have hh := mul_le_mul_of_nonneg_left ht hcoef
    have hp := mul_le_mul_of_nonneg_left hm4
      (show 0 ≤ 1024 * Real.exp 1 * B * ((1 + J / Δ) * w) by positivity)
    dsimp only [B] at *
    linarith only [hh, hp]
  have hmle := stripShellCount_le (q := q) (R := R) hw hJ hΔ
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hgeom := mul_le_mul_of_nonneg_right hmle
    (show 0 ≤ 8 * (R : ℝ) * w * Real.log q by positivity)
  have hmass := mul_le_mul_of_nonneg_right hmle hlog2
  have hlast : stripShellConst q R * (1 + J / Δ) * w * Real.log 2 ≤
      stripShellConst q R * (1 + J / Δ) * (w : ℝ) ^ 2 * Real.log 2 := by
    have hnonneg : 0 ≤ stripShellConst q R := by
      have := ManyBody.one_le_stripBudgetConst q R
      unfold stripShellConst
      positivity
    have hww : (w : ℝ) ≤ (w : ℝ) ^ 2 := by nlinarith only [hw']
    have hh := mul_le_mul_of_nonneg_left hww
      (mul_nonneg (mul_nonneg hnonneg
        (show 0 ≤ 1 + J / Δ by linarith only [hθ])) hlog2)
    linarith only [hh]
  unfold stripAreaLawConst
  linarith only [herr, hgeom, hmass, hlast]


/-- The entropy of every column interval has the claimed quadratic width bound.
This uses the original lattice Hamiltonian and its unique-vector projector gap. -/
theorem regionEntropy_stripInterval_le {L w q R : ℕ} {J Δ : ℝ}
    (hq : 1 ≤ q) (hw : 1 ≤ w) (hJ : 0 ≤ J) (hΔ : 0 < Δ)
    (h : PlaneInteraction (rectangularDomain L w) q R) (hh : ∀ X, (h.term X).IsHermitian)
        (hhJ : ∀ X, ‖h.term X‖ ≤ J) {E₀ : ℝ}
    {Ω : EuclideanSpace ℂ (↥(rectangularDomain L w) → Fin q)}
    (hΩ : ‖Ω‖ = 1) (hgap : IsGapped h.hamiltonian E₀ Δ)
    (hspan : groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω}) (a b : ℕ) :
    ManyBody.regionEntropy (X := fun _ ↦ Fin q)
      Ω (ManyBody.stripInterval L w a b) ≤ stripAreaLawConst q R * (1 + J / Δ) * (w : ℝ) ^ 2 := by
  let m := stripShellCount q R w J Δ
  let B : ℝ := ManyBody.stripBudgetConst q R * w
  let T := ManyBody.stripInterval L w (a - m * R) (b + m * R) \ ManyBody.stripInterval L w a b
  have hdisc := two_mul_condEntropy_stripInterval_le hq hw hJ hΔ h hh hhJ hΩ hgap hspan a b
  change 2 * (ManyBody.regionEntropy Ω (ManyBody.stripInterval L w a b ∪ T) -
    ManyBody.regionEntropy Ω T) ≤ ManyBody.regionEntropy Ω (ManyBody.stripInterval L w a b) +
      4096 * Real.exp 1 * (J / Δ) * B / m + m * Real.log 2 at hdisc
  have hAL := ManyBody.regionEntropy_le_union_add _ hΩ
    (show Disjoint (ManyBody.stripInterval L w a b) T from Finset.disjoint_sdiff)
  have hT := ManyBody.regionEntropy_le_card_mul_log hΩ T
  have hcard : (T.card : ℝ) ≤ 2 * (m : ℝ) * R * w := by
    have hc := ManyBody.card_stripInterval_enlargement_sdiff_le L w a b (m * R)
    change T.card ≤ _ at hc
    have hc' : (T.card : ℝ) ≤ 2 * ((m : ℝ) * R) * w := by exact_mod_cast hc
    simpa only [mul_assoc] using hc'
  have hlog : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  have hTb := hT.trans (mul_le_mul_of_nonneg_right hcard hlog)
  have hint : ManyBody.regionEntropy Ω (ManyBody.stripInterval L w a b) ≤
      8 * (m : ℝ) * R * w * Real.log q +
        4096 * Real.exp 1 * (J / Δ) * B / m + m * Real.log 2 := by
    linarith only [hdisc, hAL, hTb]
  exact hint.trans (stripEntropyBound_le hq hw hJ hΔ)

/-- Uniform strip area law with the constant quantified before the geometry and state. -/
theorem stripAreaLaw (q R : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L w : ℕ, 1 ≤ L → 1 ≤ w → 1 ≤ q →
      ∀ J Δ : ℝ, 0 ≤ J → 0 < Δ →
      ∀ h : PlaneInteraction (rectangularDomain L w) q R, (∀ X, (h.term X).IsHermitian) →
          (∀ X, ‖h.term X‖ ≤ J) → ∀ E₀ : ℝ,
      ∀ Ω : EuclideanSpace ℂ (↥(rectangularDomain L w) → Fin q),
      ‖Ω‖ = 1 → IsGapped h.hamiltonian E₀ Δ →
      groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω} → ∀ a b : ℕ,
      ManyBody.regionEntropy (X := fun _ ↦ Fin q)
        Ω (ManyBody.stripInterval L w a b) ≤ C * (1 + J / Δ) * (w : ℝ) ^ 2 := by
  refine ⟨stripAreaLawConst q R, ?_, ?_⟩
  · unfold stripAreaLawConst stripShellConst ManyBody.stripBudgetConst
    positivity
  · intro L w _ hw hq J Δ hJ hΔ h hh hhJ E₀ Ω hΩ hgap hspan a b
    exact regionEntropy_stripInterval_le hq hw hJ hΔ h hh hhJ hΩ hgap hspan a b

end TNLean.MPS.AreaLaw
