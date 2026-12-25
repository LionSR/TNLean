/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.DGAffineFilterRefinement
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.LDTreeProgram
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.FFTreeProgramSpec
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.LDTreeBasisEnvelopes
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTree.MergeRounds
import QICLean.Analysis.Parameter.ViableNodeSamplingParameters

/-!
# Subpolynomial merge-tree bond and cost bounds for `ffMergeTreeProgram`

This module bounds the merge-tree parameters, MPS bond dimensions, and per-node / full-tree
declared query cost of the unique frustration-free ground-state algorithm (`t:unique`) at
`β = 1 / L²`:

- `log_le_rpow_div`: elementary bound `log x ≤ (1 / θ) x^θ` for `1 ≤ x` and `0 < θ`.
- `ff_bop_pow_clog_le_rpow`: for fixed `(q, γ)` and **any** `α > 0`, proves that `s`,
  `count = D^{⌈log_D s⌉} s`, and `Bop^{⌈log_D s⌉}` are all `O((L + 2)^α)`.
- `ffMergeNodeCost_le_mul_pow`: algebraic bound on `ldMergeNodeCost` in terms of `X = L + 2` and
  `Z = X^α`.
- `ffMergeTree_bond_and_cost_le_rpow`: for fixed `(K', q, γ)` and **any** `ε > 0`, proves the
  nearly linear merge-tree MPS bond bound `Bnode ≤ C_bn * (L + 2)^{1 + ε}` and the nearly
  quintic merge-tree declared-cost bound
  `max 1 L * (leafSpaceCost + ldMergeNodeCost) ≤ C_tr * (L + 2)^{5 + ε}`.

**Scope restriction (cost model):** bounds apply to declared textbook polynomial query costs in
exact arithmetic rather than bit-level running time; see `docs/paper-gaps/alvv16_cost_model.tex`
and `docs/paper-gaps/alvv16_unique_ground_state_tree.tex`.

Source: ALVV, arXiv:1602.08828v2, Theorem `t:aisff` (lines 1580–1609) and Theorem `t:unique`
(lines 1829–1855).
-/

@[expose] public section

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw

section FFMergeTreeBounds

/-- Elementary logarithmic-vs-power bound `log x ≤ (1 / θ) x^θ` for `1 ≤ x` and `0 < θ`. -/
theorem log_le_rpow_div {x θ : ℝ} (hx : 1 ≤ x) (hθ : 0 < θ) :
    Real.log x ≤ (1 / θ) * x ^ θ := by
  have hx0 : 0 < x := by linarith only [hx]
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 θ)
  rw [Real.log_rpow hx0] at h1
  have h2 : θ * Real.log x ≤ x ^ θ := by linarith only [h1]
  have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hθ.le)
  rw [inv_mul_cancel_left₀ hθ.ne', ← one_div] at h3
  exact h3

private lemma rpow_add_two_mono {L : ℕ} {a b : ℝ} (hab : a ≤ b) :
    ((L : ℝ) + 2) ^ a ≤ ((L : ℝ) + 2) ^ b :=
  Real.rpow_le_rpow_of_exponent_le (by linarith only [Nat.cast_nonneg (α := ℝ) L]) hab

private lemma rpow_pow_bound {L k : ℕ} {a x C : ℝ} (hx0 : 0 ≤ x)
    (hx : x ≤ C * ((L : ℝ) + 2) ^ a) :
    x ^ k ≤ C ^ k * ((L : ℝ) + 2) ^ ((k : ℝ) * a) := by
  have hnn : (0 : ℝ) ≤ (L : ℝ) + 2 := by positivity
  calc x ^ k ≤ (C * ((L : ℝ) + 2) ^ a) ^ k := pow_le_pow_left₀ hx0 hx k
    _ = C ^ k * (((L : ℝ) + 2) ^ a) ^ k := mul_pow _ _ _
    _ = C ^ k * ((L : ℝ) + 2) ^ ((k : ℝ) * a) := by
        rw [← Real.rpow_natCast (((L : ℝ) + 2) ^ a) k, ← Real.rpow_mul hnn, mul_comm a]

private lemma ff_s_le_rpow {q : ℕ} {γ θ : ℝ} (hq : 2 ≤ q) (hγ : 0 < γ) (hθ : 0 < θ) :
    let D := ffHalfScaleCount q γ
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ L : ℕ, 2 ≤ L →
        let s := Nat.ceil (4096 * (1 + Real.log (D : ℝ) + Real.log (1 / (1 / (L : ℝ) ^ 2))))
        (s : ℝ) ≤ C * ((L : ℝ) + 2) ^ θ := by
  intro D
  have hD2 : 2 ≤ D := (ffHalfScale_parameter_bounds hq hγ).2.1
  have hlogD0 : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ D))
  let C0 : ℝ := 4097 * (3 + Real.log (D : ℝ))
  have hC0 : 0 ≤ C0 := by dsimp only [C0]; linarith only [hlogD0]
  refine ⟨C0 / θ + 1, by have : 0 ≤ C0 / θ := div_nonneg hC0 hθ.le; linarith only [this], ?_⟩
  intro L hL s
  have hLL1 : 1 ≤ Real.log ((L : ℝ) + 2) := one_le_log_add_two hL
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hbeta0 : (0 : ℝ) < 1 / (L : ℝ) ^ 2 := by positivity
  have hbeta1 : (1 : ℝ) / (L : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hL2R : (2 : ℝ) ≤ L := by exact_mod_cast hL
    nlinarith only [hL2R]
  have hs_ub := (Real.viable_node_uniform_sampling_size hD2 (le_refl 1) hbeta0 hbeta1).2.1
  simp only [Nat.cast_one, mul_one, Real.log_one, add_zero] at hs_ub
  change (s : ℝ) ≤ 4097 * (1 + Real.log (D : ℝ) + Real.log (1 / (1 / (L : ℝ) ^ 2))) at hs_ub
  have hlogb : Real.log (1 / (1 / (L : ℝ) ^ 2)) ≤ 2 * Real.log ((L : ℝ) + 2) := by
    rw [one_div_one_div, Real.log_pow]; push_cast
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hLpos (by linarith only)) (by norm_num)
  have hlog_tot : 4097 * (1 + Real.log (D : ℝ) + Real.log (1 / (1 / (L : ℝ) ^ 2))) ≤
      C0 * Real.log ((L : ℝ) + 2) := by
    dsimp only [C0]; nlinarith only [hlogb, hLL1, hlogD0]
  have hLL_rpow := log_le_rpow_div (x := (L : ℝ) + 2) (by linarith only [hLpos]) hθ
  have hstep : C0 * Real.log ((L : ℝ) + 2) ≤ (C0 / θ) * ((L : ℝ) + 2) ^ θ := by
    calc C0 * Real.log ((L : ℝ) + 2) ≤ C0 * ((1 / θ) * ((L : ℝ) + 2) ^ θ) :=
          mul_le_mul_of_nonneg_left hLL_rpow hC0
      _ = (C0 / θ) * ((L : ℝ) + 2) ^ θ := by ring
  exact hs_ub.trans (hlog_tot.trans (hstep.trans (mul_le_mul_of_nonneg_right (by linarith only)
    (Real.rpow_nonneg (by positivity) θ))))

/-- **Arbitrarily small subpolynomial envelope `O((L + 2)^α)` for `s`, `count`, and `Bop^power`.**
Because `D = ffHalfScaleCount q γ` and `Bop = ffHalfScaleMPOBond q γ` are independent of `L`,
`s = O(log L)` implies `count = D^{⌈log_D s⌉} s ≤ D s² = O((log L)²)` and
`Bop^{⌈log_D s⌉} ≤ Bop * s^{log Bop / log D} = O((log L)^{O(1)})`, hence all three are
`O((L + 2)^α)` for **every** `α > 0`. Supporting ALVV, arXiv:1602.08828v2, Theorem `t:unique`. -/
theorem ff_bop_pow_clog_le_rpow {q : ℕ} {γ α : ℝ}
    (hq : 2 ≤ q) (hγ : 0 < γ) (hα : 0 < α) :
    let D := ffHalfScaleCount q γ
    let Bop := ffHalfScaleMPOBond q γ
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ L : ℕ, 2 ≤ L →
        let s := Nat.ceil (4096 * (1 + Real.log (D : ℝ) + Real.log (1 / (1 / (L : ℝ) ^ 2))))
        let power := Nat.clog D s
        let count := D ^ power * s
        (s : ℝ) ≤ C * ((L : ℝ) + 2) ^ α ∧
          (count : ℝ) ≤ C * ((L : ℝ) + 2) ^ α ∧
          ((Bop ^ power : ℕ) : ℝ) ≤ C * ((L : ℝ) + 2) ^ α := by
  intro D Bop
  obtain ⟨_, hD2, _, hBop1⟩ : _ ∧ 2 ≤ D ∧ _ ∧ 1 ≤ Bop := ffHalfScale_parameter_bounds hq hγ
  have hlogD_pos : 0 < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < D))
  have hlogBop_nn : 0 ≤ Real.log (Bop : ℝ) := Real.log_nonneg (by exact_mod_cast hBop1)
  let pB : ℕ := max 2 (Nat.ceil (Real.log (Bop : ℝ) / Real.log (D : ℝ)))
  have hpB2 : 2 ≤ pB := le_max_left _ _
  have hpB_pos : (0 : ℝ) < (pB : ℝ) := by exact_mod_cast (by omega : 0 < pB)
  have hθ_pos : 0 < α / (pB : ℝ) := div_pos hα hpB_pos
  obtain ⟨Cs, hCs1, hs_bound⟩ := ff_s_le_rpow hq hγ hθ_pos
  let C : ℝ := max ((D : ℝ) * Cs ^ 2) ((Bop : ℝ) * Cs ^ pB)
  have hDC : (D : ℝ) * Cs ^ 2 ≤ C := le_max_left _ _
  have hBC : (Bop : ℝ) * Cs ^ pB ≤ C := le_max_right _ _
  have hratio_le : Real.log (Bop : ℝ) / Real.log (D : ℝ) ≤ (pB : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 2 _))
  clear_value C pB
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast (by omega : 1 ≤ D)
  have hC1 : 1 ≤ C := (one_le_mul_of_one_le_of_one_le hD1 (one_le_pow₀ hCs1)).trans hDC
  refine ⟨C, hC1, ?_⟩
  intro L hL s power count
  have hs_le : (s : ℝ) ≤ Cs * ((L : ℝ) + 2) ^ (α / (pB : ℝ)) := hs_bound L hL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hs2 : 2 ≤ s := by
    have hbeta0 : (0 : ℝ) < 1 / (L : ℝ) ^ 2 := by positivity
    have hbeta1 : (1 : ℝ) / (L : ℝ) ^ 2 ≤ 1 :=
      (div_le_one (by positivity)).mpr (one_le_pow₀ hL1)
    simpa only [Nat.cast_one, mul_one, Real.log_one, add_zero] using
      two_le_uniform_sample_size (by omega : 1 ≤ D) le_rfl hbeta0 hbeta1
  obtain ⟨hpow1, -, hnat, -⟩ := merge_single_base_printed_node_bounds hD2 hs2
  change 1 ≤ power at hpow1
  change count ≤ D * s ^ 2 at hnat
  have hlt_s : D ^ (power - 1) < s :=
    (Nat.lt_clog_iff_pow_lt (by omega : 1 < D)).mp (Nat.sub_lt hpow1 one_pos)
  clear_value count power s D Bop
  have hs_alpha : (s : ℝ) ≤ C * ((L : ℝ) + 2) ^ α := by
    have hθ_le : α / (pB : ℝ) ≤ α :=
      div_le_self hα.le (by exact_mod_cast (by omega : 1 ≤ pB))
    have hCs_C : Cs ≤ C :=
      ((le_self_pow₀ hCs1 two_ne_zero).trans
        (le_mul_of_one_le_left (sq_nonneg Cs) hD1)).trans hDC
    exact hs_le.trans (mul_le_mul hCs_C (rpow_add_two_mono hθ_le)
      (Real.rpow_nonneg (by positivity) _) (by linarith only [hC1]))
  have hcnt_alpha : (count : ℝ) ≤ C * ((L : ℝ) + 2) ^ α := by
    have h1 : (count : ℝ) ≤ (D : ℝ) * (s : ℝ) ^ 2 := by exact_mod_cast hnat
    have hs2p := rpow_pow_bound (k := 2) (Nat.cast_nonneg s) hs_le
    have hexp : (2 : ℝ) * (α / (pB : ℝ)) ≤ α := by
      rw [mul_div_assoc', div_le_iff₀ hpB_pos]
      have hpB2R : (2 : ℝ) ≤ pB := by exact_mod_cast hpB2
      nlinarith only [hα, hpB2R]
    calc (count : ℝ) ≤ (D : ℝ) * (Cs ^ 2 * ((L : ℝ) + 2) ^ ((2 : ℝ) * (α / (pB : ℝ)))) :=
          h1.trans (mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_ofNat] using hs2p)
            (Nat.cast_nonneg D))
      _ = ((D : ℝ) * Cs ^ 2) * ((L : ℝ) + 2) ^ ((2 : ℝ) * (α / (pB : ℝ))) := by ring
      _ ≤ C * ((L : ℝ) + 2) ^ α :=
          mul_le_mul hDC (rpow_add_two_mono hexp)
            (Real.rpow_nonneg (by positivity) _) (by linarith only [hC1])
  have hBop_alpha : ((Bop ^ power : ℕ) : ℝ) ≤ C * ((L : ℝ) + 2) ^ α := by
    have hpred_log : ((power - 1 : ℕ) : ℝ) * Real.log (D : ℝ) ≤ Real.log (s : ℝ) := by
      have hcast : ((D : ℝ) ^ (power - 1)) ≤ (s : ℝ) := by exact_mod_cast hlt_s.le
      have hlog := Real.log_le_log (by positivity) hcast
      rwa [Real.log_pow] at hlog
    have hpred_le : ((power - 1 : ℕ) : ℝ) ≤ Real.log (s : ℝ) / Real.log (D : ℝ) :=
      (le_div_iff₀ hlogD_pos).mpr hpred_log
    have hBop_pred : ((Bop : ℝ) ^ (power - 1)) ≤ (s : ℝ) ^ pB := by
      have hspos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
      have hBop_pos : (0 : ℝ) < Bop := by exact_mod_cast hBop1
      have hlogs_nn : 0 ≤ Real.log (s : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ s))
      have hlog_ineq : ((power - 1 : ℕ) : ℝ) * Real.log (Bop : ℝ) ≤
          (pB : ℝ) * Real.log (s : ℝ) := by
        calc ((power - 1 : ℕ) : ℝ) * Real.log (Bop : ℝ)
            ≤ (Real.log (s : ℝ) / Real.log (D : ℝ)) * Real.log (Bop : ℝ) :=
              mul_le_mul_of_nonneg_right hpred_le hlogBop_nn
          _ = (Real.log (Bop : ℝ) / Real.log (D : ℝ)) * Real.log (s : ℝ) := by ring
          _ ≤ (pB : ℝ) * Real.log (s : ℝ) := mul_le_mul_of_nonneg_right hratio_le hlogs_nn
      calc ((Bop : ℝ) ^ (power - 1))
          = Real.exp (((power - 1 : ℕ) : ℝ) * Real.log (Bop : ℝ)) := by
            rw [← Real.log_pow, Real.exp_log (pow_pos hBop_pos _)]
        _ ≤ Real.exp ((pB : ℝ) * Real.log (s : ℝ)) := Real.exp_le_exp.mpr hlog_ineq
        _ = (s : ℝ) ^ pB := by rw [← Real.log_pow, Real.exp_log (pow_pos hspos _)]
    have hpow_eq : power = (power - 1) + 1 := (Nat.sub_add_cancel hpow1).symm
    have hspB := rpow_pow_bound (k := pB) (Nat.cast_nonneg s) hs_le
    have hexp_eq : (pB : ℝ) * (α / (pB : ℝ)) = α := mul_div_cancel₀ α hpB_pos.ne'
    rw [hexp_eq] at hspB
    have hsplit : ((Bop ^ power : ℕ) : ℝ) = (Bop : ℝ) * (Bop : ℝ) ^ (power - 1) := by
      rw [Nat.cast_pow]; nth_rw 1 [hpow_eq]; rw [pow_succ, mul_comm]
    calc ((Bop ^ power : ℕ) : ℝ) = (Bop : ℝ) * (Bop : ℝ) ^ (power - 1) := hsplit
      _ ≤ (Bop : ℝ) * (s : ℝ) ^ pB := mul_le_mul_of_nonneg_left hBop_pred (Nat.cast_nonneg Bop)
      _ ≤ (Bop : ℝ) * (Cs ^ pB * ((L : ℝ) + 2) ^ α) :=
          mul_le_mul_of_nonneg_left hspB (Nat.cast_nonneg Bop)
      _ = ((Bop : ℝ) * Cs ^ pB) * ((L : ℝ) + 2) ^ α := by ring
      _ ≤ C * ((L : ℝ) + 2) ^ α :=
          mul_le_mul_of_nonneg_right hBC (Real.rpow_nonneg (by positivity) α)
  exact ⟨hs_alpha, hcnt_alpha, hBop_alpha⟩

/-- **Per-node declared merge-tree cost envelope in `(X, Z)` coordinates.**
Given `s, count, Bop^power ≤ C1 * Z` and node/merge/word-image bond bounds
`Bnode ≤ Cbn * X * Z^4`, `Bmerge ≤ Cbm * X * Z^6`, `Bword ≤ Cbw * X * Z^8`, the single-node
declared cost `ldMergeNodeCost` is bounded by `O(X^4 * Z^{27})`. Supporting ALVV,
arXiv:1602.08828v2, Theorem `t:unique`. -/
theorem ffMergeNodeCost_le_mul_pow {L q width D Bop power s count : ℕ}
    {xi X Z C1 Cbn Cbm Cbw : ℝ}
    (hX1 : 1 ≤ X) (hZ1 : 1 ≤ Z) (hC1 : 0 ≤ C1)
    (hBn1 : 1 ≤ ldTreeNodeBond q width count xi) (hcnt_eq : D ^ power * s = count)
    (hL : (L : ℝ) ≤ X) (hs : (s : ℝ) ≤ C1 * Z) (hcnt : (count : ℝ) ≤ C1 * Z)
    (hBopP : ((Bop ^ power : ℕ) : ℝ) ≤ C1 * Z)
    (hBn : (ldTreeNodeBond q width count xi : ℝ) ≤ Cbn * X * Z ^ 4)
    (hBm : (ldTreeMergeBond q width count xi : ℝ) ≤ Cbm * X * Z ^ 6)
    (hBw : (ldTreeWordImageBond q width D Bop power s count xi : ℝ) ≤ Cbw * X * Z ^ 8) :
    (ldMergeNodeCost L q width D Bop power s count xi : ℝ) ≤
      ((1 + C1 ^ 2 * (q : ℝ) * Cbn ^ 2) +
        (1 + (q : ℝ) * Cbm ^ 2 * C1 ^ 6 + C1 ^ 3 * (q : ℝ) * Cbm ^ 2) +
        (1 + (D : ℝ) * (q : ℝ) ^ 2 * (Bop : ℝ) ^ 2) +
        (1 + C1 ^ 3 * (q : ℝ) ^ 2 * Cbm ^ 2) +
        (1 + (q : ℝ) * (C1 * Cbw) ^ 3)) * (X ^ 4 * Z ^ 27) := by
  have hXZ1 : (1 : ℝ) ≤ X ^ 4 * Z ^ 27 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hX1) (one_le_pow₀ hZ1)
  have hpow {a b : ℕ} (ha : a ≤ 4) (hb : b ≤ 27) : X ^ a * Z ^ b ≤ X ^ 4 * Z ^ 27 :=
    mul_le_mul (pow_le_pow_right₀ hX1 ha) (pow_le_pow_right₀ hZ1 hb) (by positivity) (by positivity)
  have bL := natCast_nonneg_le hL
  have bq := natCast_nonneg_le (le_refl (q : ℝ))
  have bD := natCast_nonneg_le (le_refl (D : ℝ))
  have bB := natCast_nonneg_le (le_refl (Bop : ℝ))
  have bs := natCast_nonneg_le hs
  have bc := natCast_nonneg_le hcnt
  have bN := natCast_nonneg_le hBn
  have bM := natCast_nonneg_le hBm
  have bW := natCast_nonneg_le hBw
  have hMerge : (mergeSubspacesCost L q count count (ldTreeNodeBond q width count xi)
      (ldTreeNodeBond q width count xi) : ℝ) ≤
      (1 + C1 ^ 2 * (q : ℝ) * Cbn ^ 2) * (X ^ 4 * Z ^ 27) := by
    dsimp only [mergeSubspacesCost]; rw [max_self, max_eq_right hBn1]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one]
    have h1 : (count : ℝ) * (count : ℝ) * (L : ℝ) * (q : ℝ) *
        (ldTreeNodeBond q width count xi : ℝ) ^ 2 ≤
        (C1 ^ 2 * (q : ℝ) * Cbn ^ 2) * (X ^ 3 * Z ^ 10) := by
      calc (count : ℝ) * (count : ℝ) * (L : ℝ) * (q : ℝ) *
              (ldTreeNodeBond q width count xi : ℝ) ^ 2
          ≤ (C1 * Z) * (C1 * Z) * X * (q : ℝ) * (Cbn * X * Z ^ 4) ^ 2 :=
              (mul_nonneg_le (mul_nonneg_le (mul_nonneg_le (mul_nonneg_le bc bc) bL) bq)
                (pow_nonneg_le bN 2)).2
        _ = (C1 ^ 2 * (q : ℝ) * Cbn ^ 2) * (X ^ 3 * Z ^ 10) := by ring
    have h2 := h1.trans (mul_le_mul_of_nonneg_left (hpow (by decide) (by decide)) (by positivity))
    linarith only [hXZ1, h2]
  have hSamp : (sampleSubspaceCost L q (count * count) (ldTreeMergeBond q width count xi) s : ℝ) ≤
      (1 + (q : ℝ) * Cbm ^ 2 * C1 ^ 6 + C1 ^ 3 * (q : ℝ) * Cbm ^ 2) * (X ^ 4 * Z ^ 27) := by
    dsimp only [sampleSubspaceCost]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one]
    have h1 : (L : ℝ) * (q : ℝ) * (ldTreeMergeBond q width count xi : ℝ) ^ 2 *
        ((count : ℝ) * (count : ℝ)) ^ 3 ≤
        ((q : ℝ) * Cbm ^ 2 * C1 ^ 6) * (X ^ 3 * Z ^ 18) := by
      calc (L : ℝ) * (q : ℝ) * (ldTreeMergeBond q width count xi : ℝ) ^ 2 *
              ((count : ℝ) * (count : ℝ)) ^ 3
          ≤ X * (q : ℝ) * (Cbm * X * Z ^ 6) ^ 2 * ((C1 * Z) * (C1 * Z)) ^ 3 :=
              (mul_nonneg_le (mul_nonneg_le (mul_nonneg_le bL bq) (pow_nonneg_le bM 2))
                (pow_nonneg_le (mul_nonneg_le bc bc) 3)).2
        _ = ((q : ℝ) * Cbm ^ 2 * C1 ^ 6) * (X ^ 3 * Z ^ 18) := by ring
    have h2 : (s : ℝ) * (L : ℝ) * (q : ℝ) * (ldTreeMergeBond q width count xi : ℝ) ^ 2 *
        ((count : ℝ) * (count : ℝ)) ≤
        (C1 ^ 3 * (q : ℝ) * Cbm ^ 2) * (X ^ 3 * Z ^ 15) := by
      calc (s : ℝ) * (L : ℝ) * (q : ℝ) * (ldTreeMergeBond q width count xi : ℝ) ^ 2 *
              ((count : ℝ) * (count : ℝ))
          ≤ (C1 * Z) * X * (q : ℝ) * (Cbm * X * Z ^ 6) ^ 2 * ((C1 * Z) * (C1 * Z)) :=
              (mul_nonneg_le (mul_nonneg_le (mul_nonneg_le (mul_nonneg_le bs bL) bq) (pow_nonneg_le
                bM 2)) (mul_nonneg_le bc bc)).2
        _ = (C1 ^ 3 * (q : ℝ) * Cbm ^ 2) * (X ^ 3 * Z ^ 15) := by ring
    have h1' := h1.trans (mul_le_mul_of_nonneg_left (hpow (by decide) (by decide)) (by positivity))
    have h2' := h2.trans (mul_le_mul_of_nonneg_left (hpow (by decide) (by decide)) (by positivity))
    linarith only [hXZ1, h1', h2']
  have hGen : (generateMPOCost L q D Bop : ℝ) ≤
      (1 + (D : ℝ) * (q : ℝ) ^ 2 * (Bop : ℝ) ^ 2) * (X ^ 4 * Z ^ 27) := by
    dsimp only [generateMPOCost]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one]
    have h1 : (D : ℝ) * (L : ℝ) * (q : ℝ) ^ 2 * (Bop : ℝ) ^ 2 ≤
        ((D : ℝ) * (q : ℝ) ^ 2 * (Bop : ℝ) ^ 2) * (X ^ 1 * Z ^ 0) := by
      calc (D : ℝ) * (L : ℝ) * (q : ℝ) ^ 2 * (Bop : ℝ) ^ 2
          ≤ (D : ℝ) * X * (q : ℝ) ^ 2 * (Bop : ℝ) ^ 2 :=
              (mul_nonneg_le (mul_nonneg_le (mul_nonneg_le bD bL) (pow_nonneg_le bq 2))
                (pow_nonneg_le bB 2)).2
        _ = ((D : ℝ) * (q : ℝ) ^ 2 * (Bop : ℝ) ^ 2) * (X ^ 1 * Z ^ 0) := by ring
    have h2 := h1.trans (mul_le_mul_of_nonneg_left (hpow (by decide) (by decide)) (by positivity))
    linarith only [hXZ1, h2]
  have hWord : (applyWordFamilyCost L q D Bop power s (ldTreeMergeBond q width count xi) : ℝ) ≤
      (1 + C1 ^ 3 * (q : ℝ) ^ 2 * Cbm ^ 2) * (X ^ 4 * Z ^ 27) := by
    dsimp only [applyWordFamilyCost]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one]
    have hcntR : (D : ℝ) ^ power * (s : ℝ) = (count : ℝ) := by exact_mod_cast hcnt_eq
    have hBopP' : (Bop : ℝ) ^ power ≤ C1 * Z := by simpa only [Nat.cast_pow] using hBopP
    have bP := And.intro (pow_nonneg (Nat.cast_nonneg (α := ℝ) Bop) power) hBopP'
    rw [hcntR]
    have h1 : (count : ℝ) * (L : ℝ) * (q : ℝ) ^ 2 * ((Bop : ℝ) ^ power) ^ 2 *
        (ldTreeMergeBond q width count xi : ℝ) ^ 2 ≤
        (C1 ^ 3 * (q : ℝ) ^ 2 * Cbm ^ 2) * (X ^ 3 * Z ^ 15) := by
      calc (count : ℝ) * (L : ℝ) * (q : ℝ) ^ 2 * ((Bop : ℝ) ^ power) ^ 2 *
              (ldTreeMergeBond q width count xi : ℝ) ^ 2
          ≤ (C1 * Z) * X * (q : ℝ) ^ 2 * (C1 * Z) ^ 2 * (Cbm * X * Z ^ 6) ^ 2 :=
              (mul_nonneg_le (mul_nonneg_le (mul_nonneg_le (mul_nonneg_le bc bL) (pow_nonneg_le bq
                2)) (pow_nonneg_le bP 2)) (pow_nonneg_le bM 2)).2
        _ = (C1 ^ 3 * (q : ℝ) ^ 2 * Cbm ^ 2) * (X ^ 3 * Z ^ 15) := by ring
    have h2 := h1.trans (mul_le_mul_of_nonneg_left (hpow (by decide) (by decide)) (by positivity))
    linarith only [hXZ1, h2]
  have hTrim : (collectiveTrimCost L q count
      (ldTreeWordImageBond q width D Bop power s count xi) : ℝ) ≤
      (1 + (q : ℝ) * (C1 * Cbw) ^ 3) * (X ^ 4 * Z ^ 27) := by
    dsimp only [collectiveTrimCost]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one]
    have h1 : (L : ℝ) * (q : ℝ) *
        ((count : ℝ) * (ldTreeWordImageBond q width D Bop power s count xi : ℝ)) ^ 3 ≤
        ((q : ℝ) * (C1 * Cbw) ^ 3) * (X ^ 4 * Z ^ 27) := by
      calc (L : ℝ) * (q : ℝ) *
              ((count : ℝ) * (ldTreeWordImageBond q width D Bop power s count xi : ℝ)) ^ 3
          ≤ X * (q : ℝ) * ((C1 * Z) * (Cbw * X * Z ^ 8)) ^ 3 :=
              (mul_nonneg_le (mul_nonneg_le bL bq) (pow_nonneg_le (mul_nonneg_le bc bW) 3)).2
        _ = ((q : ℝ) * (C1 * Cbw) ^ 3) * (X ^ 4 * Z ^ 27) := by ring
    linarith only [hXZ1, h1]
  dsimp only [ldMergeNodeCost]
  simp only [Nat.cast_add]
  linarith only [hMerge, hSamp, hGen, hWord, hTrim]

/-- **Nearly linear MPS bond `O((L + 2)^{1 + ε})` and nearly quintic merge-tree declared cost
`O((L + 2)^{5 + ε})` for `ffMergeTreeProgram` for every `ε > 0`.** Supporting ALVV,
arXiv:1602.08828v2, Theorem `t:unique`, lines 1829–1855. -/
theorem ffMergeTree_bond_and_cost_le_rpow {K' γ ε : ℝ} {q : ℕ}
    (hK' : 0 < K') (hq : 2 ≤ q) (hγ : 0 < γ) (hε : 0 < ε) :
    let ell := ffHalfScaleEll q γ
    let width := 4 * ell
    let D := ffHalfScaleCount q γ
    let Bop := ffHalfScaleMPOBond q γ
    ∃ C_bn C_tr : ℝ, 1 ≤ C_bn ∧ 1 ≤ C_tr ∧
      ∀ L : ℕ, 2 ≤ L →
        let Dref := dgReferenceBond K' L q 1 γ (1 / 10000)
        let xi := 1 / (1000 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1))
        let s := Nat.ceil (4096 * (1 + Real.log (D : ℝ) + Real.log (1 / (1 / (L : ℝ) ^ 2))))
        let power := Nat.clog D s
        let count := D ^ power * s
        (ldTreeNodeBond q width count xi : ℝ) ≤ C_bn * ((L : ℝ) + 2) ^ (1 + ε) ∧
          ((max 1 L * (leafSpaceCost q width +
              ldMergeNodeCost L q width D Bop power s count xi) : ℕ) : ℝ) ≤
            C_tr * ((L : ℝ) + 2) ^ (5 + ε) := by
  intro ell width D Bop
  let α : ℝ := ε / 27
  have hα : 0 < α := div_pos hε (by norm_num)
  obtain ⟨C1, hC1, hsub⟩ := ff_bop_pow_clog_le_rpow hq hγ hα
  obtain ⟨Cref, _, href_poly⟩ := dg_reference_bond_le_rpow (K := K') (γ := γ)
    (C_r := 1) (C_ε := 10000) (α := α) (q := q) (p_r := 0) (p_ε := 0)
    hK' (by omega) hγ le_rfl (by norm_num) hα
  let Cxi : ℝ := 1000 * Cref
  obtain ⟨Cbn, hCbn1, hCbn_qw, hCbn_tr⟩ : ∃ Cbn : ℝ,
      1 ≤ Cbn ∧ ((q ^ width : ℕ) : ℝ) ≤ Cbn ∧ C1 * (C1 * Cxi ^ 2 + 1) ≤ Cbn :=
    ⟨max 1 (max _ _), le_max_left _ _,
      le_max_of_le_right (le_max_left _ _), le_max_of_le_right (le_max_right _ _)⟩
  let Cbm : ℝ := C1 ^ 2 * Cbn
  let Cbw : ℝ := C1 ^ 2 * Cbm
  let Ctr : ℝ := (leafSpaceCost q width : ℝ) +
    ((1 + C1 ^ 2 * (q : ℝ) * Cbn ^ 2) +
      (1 + (q : ℝ) * Cbm ^ 2 * C1 ^ 6 + C1 ^ 3 * (q : ℝ) * Cbm ^ 2) +
      (1 + (D : ℝ) * (q : ℝ) ^ 2 * (Bop : ℝ) ^ 2) +
      (1 + C1 ^ 3 * (q : ℝ) ^ 2 * Cbm ^ 2) +
      (1 + (q : ℝ) * (C1 * Cbw) ^ 3))
  have hC10 : 0 ≤ C1 := by linarith only [hC1]
  have hCbn0 : 0 ≤ Cbn := by linarith only [hCbn1]
  have hCtr1 : 1 ≤ Ctr := by
    have h1 : 0 ≤ (leafSpaceCost q width : ℝ) := Nat.cast_nonneg _
    have h2 : 0 ≤ C1 ^ 2 * (q : ℝ) * Cbn ^ 2 := by positivity
    have h3 : 0 ≤ (q : ℝ) * Cbm ^ 2 * C1 ^ 6 + C1 ^ 3 * (q : ℝ) * Cbm ^ 2 := by positivity
    have h4 : 0 ≤ (D : ℝ) * (q : ℝ) ^ 2 * (Bop : ℝ) ^ 2 := by positivity
    have h5 : 0 ≤ C1 ^ 3 * (q : ℝ) ^ 2 * Cbm ^ 2 := by positivity
    have h6 : 0 ≤ (q : ℝ) * (C1 * Cbw) ^ 3 := by positivity
    dsimp only [Ctr]; linarith only [h1, h2, h3, h4, h5, h6]
  refine ⟨Cbn, Ctr, hCbn1, hCtr1, ?_⟩
  intro L hL Dref xi s power count
  obtain ⟨hs_le, hcnt_le, hBopP_le⟩ : (s : ℝ) ≤ C1 * ((L : ℝ) + 2) ^ α ∧
      (count : ℝ) ≤ C1 * ((L : ℝ) + 2) ^ α ∧
      ((Bop ^ power : ℕ) : ℝ) ≤ C1 * ((L : ℝ) + 2) ^ α := hsub L hL
  set X : ℝ := (L : ℝ) + 2
  set Z : ℝ := X ^ α
  have hX1 : 1 ≤ X := by dsimp only [X]; linarith only [Nat.cast_nonneg (α := ℝ) L]
  have hXpos : 0 < X := by linarith only [hX1]
  have hZ1 : 1 ≤ Z := Real.one_le_rpow hX1 hα.le
  have hZpow (k : ℕ) : Z ^ k = X ^ ((k : ℝ) * α) := by
    dsimp only [Z]; rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le, mul_comm α]
  have hDref_le : (Dref : ℝ) ≤ Cref * Z := by
    have hraw := (href_poly L 1 (1 / 10000) hL le_rfl (by simp) (by norm_num) (by norm_num)
      (by norm_num)).2
    simpa only [one_pow, one_mul, Nat.cast_zero, mul_zero, zero_add] using hraw
  have hcnt_eq : D ^ power * s = count := rfl
  have hCtr : Ctr = (leafSpaceCost q width : ℝ) +
      ((1 + C1 ^ 2 * (q : ℝ) * Cbn ^ 2) +
        (1 + (q : ℝ) * Cbm ^ 2 * C1 ^ 6 + C1 ^ 3 * (q : ℝ) * Cbm ^ 2) +
        (1 + (D : ℝ) * (q : ℝ) ^ 2 * (Bop : ℝ) ^ 2) +
        (1 + C1 ^ 3 * (q : ℝ) ^ 2 * Cbm ^ 2) +
        (1 + (q : ℝ) * (C1 * Cbw) ^ 3)) := rfl
  have hL_X : (L : ℝ) ≤ X := by dsimp only [X]; linarith only
  have hinv_xi2 : (1 / xi) ^ 2 ≤ Cxi ^ 2 * (X * Z ^ 2) := by
    have heq : (1 / xi) ^ 2 = (1000 * (Dref : ℝ)) ^ 2 * ((L : ℝ) + 1) := by
      dsimp only [xi]; rw [one_div_one_div, mul_pow, Real.sq_sqrt (by positivity)]
    rw [heq]
    calc (1000 * (Dref : ℝ)) ^ 2 * ((L : ℝ) + 1)
        ≤ (1000 * (Cref * Z)) ^ 2 * X :=
          mul_le_mul (pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_left hDref_le (by norm_num)) 2)
            (by dsimp only [X]; linarith only) (by positivity) (sq_nonneg _)
      _ = Cxi ^ 2 * (X * Z ^ 2) := by dsimp only [Cxi]; ring
  clear_value Ctr count power s xi Dref D Bop width Cxi Z X
  have bc := natCast_nonneg_le hcnt_le
  have bX := And.intro (sq_nonneg (1 / xi)) hinv_xi2
  have hBn_XZ : (ldTreeNodeBond q width count xi : ℝ) ≤ Cbn * X * Z ^ 4 := by
    have hdiv : (count : ℝ) / xi ^ 2 ≤ (C1 * Cxi ^ 2) * (X * Z ^ 3) := by
      rw [div_eq_mul_one_div, ← one_div_pow]
      calc (count : ℝ) * (1 / xi) ^ 2 ≤ (C1 * Z) * (Cxi ^ 2 * (X * Z ^ 2)) :=
          (mul_nonneg_le bc bX).2
        _ = (C1 * Cxi ^ 2) * (X * Z ^ 3) := by ring
    have hceil : ((⌈(count : ℝ) / xi ^ 2⌉₊ : ℕ) : ℝ) ≤ (C1 * Cxi ^ 2 + 1) * (X * Z ^ 3) := by
      have h1 : ((⌈(count : ℝ) / xi ^ 2⌉₊ : ℕ) : ℝ) ≤ (count : ℝ) / xi ^ 2 + 1 :=
        (Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg _) (sq_nonneg xi))).le
      have hXZ : (1 : ℝ) ≤ X * Z ^ 3 := one_le_mul_of_one_le_of_one_le hX1 (one_le_pow₀ hZ1)
      linarith only [h1, hdiv, hXZ]
    have bC := natCast_nonneg_le hceil
    have htrim : ((count * ⌈(count : ℝ) / xi ^ 2⌉₊ : ℕ) : ℝ) ≤
        (C1 * (C1 * Cxi ^ 2 + 1)) * (X * Z ^ 4) := by
      rw [Nat.cast_mul]
      calc (count : ℝ) * ((⌈(count : ℝ) / xi ^ 2⌉₊ : ℕ) : ℝ)
          ≤ (C1 * Z) * ((C1 * Cxi ^ 2 + 1) * (X * Z ^ 3)) := (mul_nonneg_le bc bC).2
        _ = (C1 * (C1 * Cxi ^ 2 + 1)) * (X * Z ^ 4) := by ring
    dsimp only [ldTreeNodeBond]; rw [Nat.cast_max]
    have hXZ4 : (1 : ℝ) ≤ X * Z ^ 4 := one_le_mul_of_one_le_of_one_le hX1 (one_le_pow₀ hZ1)
    exact max_le
      (hCbn_qw.trans ((le_mul_of_one_le_right hCbn0 hXZ4).trans_eq (by ring)))
      ((htrim.trans (mul_le_mul_of_nonneg_right hCbn_tr (by positivity))).trans_eq (by ring))
  have hBn_eps : (ldTreeNodeBond q width count xi : ℝ) ≤ Cbn * X ^ (1 + ε) := by
    have h1 : Cbn * X * Z ^ 4 = Cbn * X ^ (1 + 4 * α) := by
      rw [hZpow 4, mul_assoc, Real.rpow_add hXpos, Real.rpow_one]; push_cast; rfl
    rw [h1] at hBn_XZ
    exact hBn_XZ.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hX1 (by dsimp only [α]; linarith only [hε])) hCbn0)
  refine ⟨hBn_eps, ?_⟩
  have hBn1 : 1 ≤ ldTreeNodeBond q width count xi :=
    (Nat.one_le_pow width q (by omega)).trans (le_max_left _ _)
  have bN := natCast_nonneg_le hBn_XZ
  have hBm : (ldTreeMergeBond q width count xi : ℝ) ≤ Cbm * X * Z ^ 6 := by
    dsimp only [ldTreeMergeBond]; rw [max_eq_right hBn1, Nat.cast_mul, Nat.cast_mul]
    calc (count : ℝ) * (count : ℝ) * (ldTreeNodeBond q width count xi : ℝ)
        ≤ (C1 * Z) * (C1 * Z) * (Cbn * X * Z ^ 4) := (mul_nonneg_le (mul_nonneg_le bc bc) bN).2
      _ = Cbm * X * Z ^ 6 := by dsimp only [Cbm]; ring
  have bM := natCast_nonneg_le hBm
  have bP := natCast_nonneg_le hBopP_le
  have hBw : (ldTreeWordImageBond q width D Bop power s count xi : ℝ) ≤ Cbw * X * Z ^ 8 := by
    dsimp only [ldTreeWordImageBond]; simp only [Nat.cast_mul]
    rw [← Nat.cast_mul, hcnt_eq]
    calc (count : ℝ) * (((Bop ^ power : ℕ) : ℝ) * (ldTreeMergeBond q width count xi : ℝ))
        ≤ (C1 * Z) * ((C1 * Z) * (Cbm * X * Z ^ 6)) := (mul_nonneg_le bc (mul_nonneg_le bP bM)).2
      _ = Cbw * X * Z ^ 8 := by dsimp only [Cbw]; ring
  have hnode := ffMergeNodeCost_le_mul_pow hX1 hZ1 hC10 hBn1 hcnt_eq hL_X hs_le hcnt_le
    hBopP_le hBn_XZ hBm hBw
  have hXZ427 : (1 : ℝ) ≤ X ^ 4 * Z ^ 27 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hX1) (one_le_pow₀ hZ1)
  have hleaf_le : (leafSpaceCost q width : ℝ) ≤ (leafSpaceCost q width : ℝ) * (X ^ 4 * Z ^ 27) :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) hXZ427
  rw [max_eq_right (by omega : 1 ≤ L), Nat.cast_mul, Nat.cast_add]
  have htot : (L : ℝ) * ((leafSpaceCost q width : ℝ) +
      (ldMergeNodeCost L q width D Bop power s count xi : ℝ)) ≤ Ctr * (X ^ 5 * Z ^ 27) := by
    calc (L : ℝ) * ((leafSpaceCost q width : ℝ) +
            (ldMergeNodeCost L q width D Bop power s count xi : ℝ))
        ≤ X * (Ctr * (X ^ 4 * Z ^ 27)) := by
          refine mul_le_mul hL_X ?_ (by positivity) (by linarith only [hX1])
          rw [hCtr]; linarith only [hleaf_le, hnode]
      _ = Ctr * (X ^ 5 * Z ^ 27) := by ring
  have hexp : X ^ 5 * Z ^ 27 = X ^ (5 + ε) := by
    rw [hZpow 27, ← Real.rpow_natCast X 5, ← Real.rpow_add hXpos]
    congr 1; dsimp only [α]; push_cast; ring
  rwa [hexp] at htot

end FFMergeTreeBounds

end TNLean.MPS.AreaLaw.ALVV
