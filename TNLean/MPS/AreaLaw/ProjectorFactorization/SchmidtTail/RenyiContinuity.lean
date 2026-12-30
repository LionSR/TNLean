/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.ProjectorFactorization.SchmidtTail.QuantileTail
public import TNLean.MPS.AreaLaw.ProjectorFactorization.SchmidtTail.RenyiPower
public import TNLean.MPS.AreaLaw.ProjectorFactorization.AreaLaw
public import QICLean.Entropy.Renyi.SchmidtRankMixture

/-!
# A dimension-independent Rényi neighborhood

An exponential projector approximation controls every Rényi order
`α > x/(x+1)`, where `x = τ log q ≥ 1`. The bound for orders below one is
additive in the true entropy and has only a logarithmic divergence at the
critical order. At order one the comparison becomes exact, with a linear
error estimate on both sides. The slope and the reciprocal neighborhood
radius grow at most linearly in the entropy at fixed `τ,C,q`.

Project estimates for Hastings, arXiv:0705.2024v4, lines 392–410.
-/

@[expose] public section

noncomputable section

open Real Finset
open scoped ComplexOrder

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : Matrix ι ι ℂ}
  {H g α : ℝ}

private theorem renyi_eq_sum_descEigenvalue (hρ : ρ.IsHermitian) (hα : 0 < α) (h₁ : α ≠ 1) :
    renyiEntropy ρ hρ α =
      (1 - α)⁻¹ * log (∑ i ∈ range (Fintype.card ι), hρ.descEigenvalue i ^ α) := by
  rw [renyiEntropy_eq_log_sum_eigenvalues₀_rpow _ hα.ne' h₁,
    Finset.sum_range fun i ↦ hρ.descEigenvalue i ^ α]
  simp [IsHermitian.descEigenvalue]

private theorem sum_descEigenvalue_one (hρ : ρ.IsHermitian) (ht : ρ.trace = 1) :
    ∑ i ∈ range (Fintype.card ι), hρ.descEigenvalue i = 1 := by
  rw [← IsHermitian.kyFanNorm, hρ.kyFanNorm_card_eq_trace_re, ht, Complex.one_re]

/-- A Rényi bound below one through the entire summability interval. -/
theorem PosSemidef.renyiEntropy_le_of_surprisal (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (hb : hρ.isHermitian.HasSurprisalBound H g)
    (hg : 0 ≤ g) (hd : vonNeumannEntropy ρ hρ.isHermitian ≤ H + g)
    (hα : 0 < α) (h₁ : α < 1) (hconv : (1 - α) * g < 1) :
    renyiEntropy ρ hρ.isHermitian α ≤ H - log (1 - (1 - α) * g) / (1 - α) := by
  rw [renyi_eq_sum_descEigenvalue _ hα h₁.ne]
  rw [← hρ.isHermitian.sum_negMulLog_descEigenvalue] at hd
  have he := Entropy.renyi_le_of_quantile hρ.descEigenvalue_nonneg
    (sum_descEigenvalue_one hρ.isHermitian ht) hg (by linarith : 1 - α < 1)
    (sub_pos.mpr h₁) hconv hd hb
  rwa [sub_sub_cancel] at he

/-- A two-sided continuity estimate with a removable singularity at
order one. It does not require full rank. -/
theorem PosSemidef.abs_renyiEntropy_sub_le_of_surprisal (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (hb : hρ.isHermitian.HasSurprisalBound H g)
    (hg : 0 ≤ g) (hH : 0 ≤ H) (hd : vonNeumannEntropy ρ hρ.isHermitian ≤ H + g)
    (hα : 0 < α) (hconv : (1 - α) * g < 1) (hl : -(1 / 2) ≤ (1 - α) * H) :
    let S := vonNeumannEntropy ρ hρ.isHermitian
    |renyiEntropy ρ hρ.isHermitian α - S| ≤
      |1 - α| * (g ^ 2 / (1 - (1 - α) * g) + 2 * (H + g - S) * H) := by
  intro S
  rcases eq_or_ne α 1 with rfl | h₁
  · simp [renyiEntropy, S]
  rw [renyi_eq_sum_descEigenvalue _ hα h₁]
  rw [← hρ.isHermitian.sum_negMulLog_descEigenvalue] at hd
  have he := Entropy.renyi_sub_entropy_le_of_quantile hρ.descEigenvalue_nonneg
    (sum_descEigenvalue_one hρ.isHermitian ht) hg hH (by linarith : 1 - α < 1)
    (sub_ne_zero.mpr h₁.symm) hconv hl hd hb
  dsimp only at he
  rwa [sub_sub_cancel, hρ.isHermitian.sum_negMulLog_descEigenvalue] at he

end Matrix

namespace TNLean.MPS.AreaLaw.Hastings

open ManyBody (interval regionState regionState_isHermitian regionState_posSemidef
  trace_regionState_eq_one regionEntropy regionEntropy_nonneg)

/-- The common radius around one for all cuts with entropy at most `S`. -/
def renyiRadius (τ C : ℝ) (q : ℕ) (S : ℝ) :=
  1 / (2 * (S + surprisalCost τ C q + (τ * log q + 1)))

/-- Coefficient of `|α - 1|` in the two-sided entropy comparison. -/
def renyiSlope (τ C : ℝ) (q : ℕ) (S : ℝ) :=
  let g := τ * log q + 1
  let U := surprisalCost τ C q
  2 * (g ^ 2 + (U + g) * (S + U))

/-- The neighborhood has strictly positive radius for every nonnegative
entropy allowance. -/
theorem renyiRadius_pos {τ C S : ℝ} (ht : 0 < τ) (hc : 1 ≤ C) (q : ℕ) (hs : 0 ≤ S) :
    0 < renyiRadius τ C q S := by
  have := surprisalCost_nonneg ht.le hc q
  have := log_natCast_nonneg q
  unfold renyiRadius
  positivity

/-- A volume-independent bound for all orders above the critical order. -/
def renyiAreaLawBound (τ C : ℝ) (q : ℕ) (α : ℝ) :=
  if α < 1 then
    areaLawBound τ C q + surprisalCost τ C q -
      log (1 - (1 - α) * (τ * log q + 1)) / (1 - α)
  else areaLawBound τ C q

namespace HasProjectorDecay

variable {L q : ℕ} [NeZero q] {Ω : EuclideanSpace ℂ (Fin L → Fin q)} {τ C α : ℝ}
  (hp : HasProjectorDecay Ω τ C) (hx : 1 ≤ τ * log q)

include hp hx

/-- A displacement above the true entropy, uniform in chain length. -/
theorem surprisal (j : ℕ) :
    let X := interval L 0 j
    (regionState_isHermitian (X := fun _ ↦ Fin q) X Ω).HasSurprisalBound
      (regionEntropy Ω X + surprisalCost τ C q) (τ * log q + 1) :=
  hasSurprisalBound_of_factorization hp.unit j hp.pos hp.coeff hx (hp.factor j)

/-- **An additive Rényi area law.** For `x/(x+1) < α < 1`, where
`x = τ log q`, the excess above the von Neumann entropy depends only
on the projector parameters and the local dimension. -/
theorem renyiEntropy_le (j : ℕ) (hα : τ * log q / (τ * log q + 1) < α) (h₁ : α < 1) :
    let X := interval L 0 j
    renyiEntropy (regionState (X := fun _ ↦ Fin q) Ω X) (regionState_isHermitian X Ω) α ≤
      regionEntropy Ω X + surprisalCost τ C q -
        log (1 - (1 - α) * (τ * log q + 1)) / (1 - α) := by
  intro X
  have hx' : 0 < τ * log q := zero_lt_one.trans_le hx
  have ha := (div_lt_iff₀ (by positivity)).mp hα
  refine (regionState_posSemidef (X := fun _ ↦ Fin q) X Ω).renyiEntropy_le_of_surprisal
    (trace_regionState_eq_one hp.unit) (hp.surprisal hx j) (by positivity)
    ?_ (lt_trans (by positivity) hα) h₁ (by linarith only [ha])
  exact le_add_of_le_of_nonneg
    (le_add_of_nonneg_right (surprisalCost_nonneg hp.pos.le hp.coeff q)) (by positivity)

/-- **Uniform comparison on both sides of one.** The same error slope
works at every cut with entropy at most `S`. -/
theorem abs_renyiEntropy_sub_le (j : ℕ) {S : ℝ}
    (hs : regionEntropy (X := fun _ ↦ Fin q) Ω (interval L 0 j) ≤ S)
    (hα : |1 - α| ≤ renyiRadius τ C q S) :
    let X := interval L 0 j
    |renyiEntropy (regionState (X := fun _ ↦ Fin q) Ω X) (regionState_isHermitian X Ω) α -
      regionEntropy Ω X| ≤ |1 - α| * renyiSlope τ C q S := by
  intro X
  let U := surprisalCost τ C q
  let g := τ * log q + 1
  let H := regionEntropy (X := fun _ ↦ Fin q) Ω X + U
  have hU : 0 ≤ U := surprisalCost_nonneg hp.pos.le hp.coeff _
  have hg : 2 ≤ g := by unfold g; linarith only [hx]
  have hg' : 0 < g := by linarith
  have h₀ := regionEntropy_nonneg (X := fun _ ↦ Fin q) hp.unit X
  have hH : 0 ≤ H := add_nonneg h₀ hU
  have hS : 0 ≤ S := h₀.trans hs
  have hHS : H ≤ S + U := add_le_add_left hs _
  have hb : |1 - α| * (S + U + g) ≤ 1 / 2 := by
    have := (le_div_iff₀ (by positivity : 0 < 2 * (S + U + g))).mp hα
    linarith only [this]
  have hsmall {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ S + U + g) :
      |(1 - α) * z| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg hz]
    exact (mul_le_mul_of_nonneg_left hz' (abs_nonneg _)).trans hb
  have hsg := (abs_le.mp (hsmall hg'.le (le_add_of_nonneg_left (by positivity)))).2
  have hsh := (abs_le.mp (hsmall hH (hHS.trans (le_add_of_nonneg_right hg'.le)))).1
  have ha : 0 < α := by
    have hh := hsmall zero_le_one (by linarith)
    rw [mul_one] at hh
    linarith only [(abs_le.mp hh).2]
  have hh := (regionState_posSemidef (X := fun _ ↦ Fin q) X Ω).abs_renyiEntropy_sub_le_of_surprisal
    (trace_regionState_eq_one hp.unit) (hp.surprisal hx j) hg'.le hH
    (le_add_of_le_of_nonneg (le_add_of_nonneg_right hU) hg'.le)
    ha (by linarith only [hsg] : (1 - α) * g < 1) hsh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  have h₁ : g ^ 2 / (1 - (1 - α) * g) ≤ 2 * g ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith only [mul_le_mul_of_nonneg_right hsg (sq_nonneg g)]
  have h₂ := mul_le_mul_of_nonneg_left hHS (show 0 ≤ U + g by positivity)
  change g ^ 2 / (1 - (1 - α) * g) +
    2 * (H + g - regionEntropy (X := fun _ ↦ Fin q) Ω X) * H ≤ 2 * (g ^ 2 + (U + g) * (S + U))
  unfold H at h₂ ⊢
  linarith only [h₁, h₂]

/-- At fixed projector parameters and local dimension, one neighborhood
and one Lipschitz constant work simultaneously at every cut and volume. -/
theorem abs_renyiEntropy_sub_areaLaw (j : ℕ)
    (hα : |1 - α| ≤ renyiRadius τ C q (areaLawBound τ C q)) :
    let X := interval L 0 j
    |renyiEntropy (regionState (X := fun _ ↦ Fin q) Ω X) (regionState_isHermitian X Ω) α -
      regionEntropy Ω X| ≤ |1 - α| * renyiSlope τ C q (areaLawBound τ C q) :=
  hp.abs_renyiEntropy_sub_le hx j (hp.entropy j) hα

/-- **Uniform Rényi area law.** Above the critical order no overlap or
initial rank hypothesis is needed. At and above order one the von Neumann
bound itself suffices. -/
theorem renyiAreaLaw (j : ℕ) (hα : τ * log q / (τ * log q + 1) < α) :
    let X := interval L 0 j
    renyiEntropy (regionState (X := fun _ ↦ Fin q) Ω X) (regionState_isHermitian X Ω) α ≤
      renyiAreaLawBound τ C q α := by
  intro X
  unfold renyiAreaLawBound
  split
  · rename_i h
    exact (hp.renyiEntropy_le hx j hα h).trans
      (sub_le_sub (add_le_add_left (hp.entropy j) _) le_rfl)
  · rename_i h
    rcases (le_of_not_gt h).eq_or_lt with he | he
    · rw [← he, renyiEntropy, ite_eq_right one_ne_zero, ite_eq_left rfl]
      exact hp.entropy j
    have hρ := regionState_posSemidef (X := fun _ ↦ Fin q) X Ω
    exact (hρ.renyiEntropy_le_vonNeumannEntropy_of_one_lt
      (trace_regionState_eq_one hp.unit) he).trans (hp.entropy j)

end HasProjectorDecay
end TNLean.MPS.AreaLaw.Hastings
