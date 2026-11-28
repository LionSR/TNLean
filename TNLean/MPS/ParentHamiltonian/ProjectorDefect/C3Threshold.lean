/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.ParentHamiltonian.ProjectorDefect.FNWGeometricDefect
import TNLean.MPS.ParentHamiltonian.BoundaryMap.OpenChain
import TNLean.MPS.Transfer.Primitivity.Definitions

/-!
# The open-chain C3 threshold

This file chooses an overlap length, measured in sites of the input tensor, at which the
projector-defect estimate imported by Nachtergaele from Fannes--Nachtergaele--Werner
satisfies Nachtergaele's condition C3. The coefficient is the rational function
\(c\lambda^l(1+c\lambda^l)/(1-c\lambda^l)\) of arXiv:cond-mat/9410110, lines
1180--1194 and display (6.1) at lines 2401--2412; it tends to zero as the overlap length
grows, so some overlap length puts it below the C3 threshold \(1/\sqrt{l+1}\). If the
input tensor is already a blocked representative, one such site is one blocked-chain
filtration step.

The prefix length is unrestricted, as it was before the coefficient was replaced.
The projector estimate holds at the zero prefix, so the source's positivity there
is not needed. Only the literal martingale-difference statement keeps a positive
prefix, because Nachtergaele's difference \(E_n=G_{\Lambda_n}-G_{\Lambda_{n+1}}\)
is itself indexed by volumes strictly larger than the interaction range.

## Main results

* `Kraus.HasComplementaryFixedPointGap.exists_uniform_wholeIncrement_defect_le_seven_sixteenths`
  chooses one original-site scale uniformly for every prefix length.
* `Kraus.HasComplementaryFixedPointGap.exists_threeBlock_wholeIncrement_defect_le_seven_sixteenths`
  specializes the uniform estimate to three equal original-site blocks.
* `Kraus.HasComplementaryFixedPointGap.eventually_openChain_groundProjection_defect_mul_sqrt_lt`
  retains every prescribed positive scaled-defect threshold at all sufficiently large lengths.
* `Kraus.HasComplementaryFixedPointGap.exists_openChain_groundProjection_defect_lt_c3_threshold`
  chooses a block-injective overlap length and one uniform C3 defect coefficient.
* `Kraus.HasComplementaryFixedPointGap.exists_openChain_martingaleDifference_norm_lt_c3_threshold`
  states the same bound as Nachtergaele's literal C3 operator norm.
* `Kraus.HasComplementaryFixedPointGap.exists_re_inner_openChain_anticommutator_ge_c3_threshold`
  gives the corresponding open-chain excitation-projection anticommutator estimate.

## References

* B. Nachtergaele, arXiv:cond-mat/9410110, eqs. (2.4)--(2.5), Theorem 3,
  and Section 6.
* M. Fannes, B. Nachtergaele and R. F. Werner, *Communications in Mathematical
  Physics* 144 (1992), Lemma 5.2, eq. (5.9), and Lemma 6.2.
-/

open Filter
open scoped ComplexOrder InnerProductSpace Topology

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}


private theorem tendsto_sqrt_succ_mul_pow_of_lt_one {r : ℝ}
    (hr : 0 ≤ r) (hr_lt_one : r < 1) :
    Tendsto (fun n : ℕ => Real.sqrt ((n + 1 : ℕ) : ℝ) * r ^ n) atTop (𝓝 0) := by
  apply squeeze_zero
  · intro n
    positivity
  · intro n
    have hsqrt : Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      rw [Real.sqrt_le_self_iff]
      exact Or.inr (by norm_num [Nat.cast_add])
    exact mul_le_mul_of_nonneg_right hsqrt (pow_nonneg hr n)
  · simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, zero_add] using
      (tendsto_self_mul_const_pow_of_lt_one hr hr_lt_one).add
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr_lt_one)

private theorem tendsto_fnw_quotient
    {c lam : ℝ} (hlam : 0 ≤ lam) (hlam_lt_one : lam < 1) :
    Tendsto (fun n : ℕ => c * (1 + c * lam ^ n) / (1 - c * lam ^ n)) atTop (𝓝 c) := by
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hlam hlam_lt_one
  have h := ((tendsto_const_nhds (x := c)).mul ((tendsto_const_nhds (x := (1 : ℝ))).add
    ((tendsto_const_nhds (x := c)).mul hpow))).div
    ((tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := c)).mul hpow))
    (by simp : (1 : ℝ) - c * 0 ≠ 0)
  simp only [mul_zero, add_zero, sub_zero, mul_one, div_one] at h
  exact h

private theorem tendsto_fnw_coefficient_mul_sqrt
    {c lam : ℝ} (hlam : 0 ≤ lam) (hlam_lt_one : lam < 1) :
    Tendsto
      (fun n : ℕ =>
        c * lam ^ n * (1 + c * lam ^ n) / (1 - c * lam ^ n) *
          Real.sqrt ((n + 1 : ℕ) : ℝ))
      atTop (𝓝 0) := by
  have h := (tendsto_sqrt_succ_mul_pow_of_lt_one hlam hlam_lt_one).mul
    (tendsto_fnw_quotient (c := c) hlam hlam_lt_one)
  rw [zero_mul] at h
  exact h.congr fun n ↦ by ring

private theorem tendsto_fnw_coefficient
    {c lam : ℝ} (hlam : 0 ≤ lam) (hlam_lt_one : lam < 1) :
    Tendsto (fun n : ℕ => c * lam ^ n * (1 + c * lam ^ n) / (1 - c * lam ^ n))
      atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hlam hlam_lt_one).mul
    (tendsto_fnw_quotient (c := c) hlam hlam_lt_one)
  rw [zero_mul] at h
  exact h.congr fun n ↦ by ring

end MPSTensor

namespace Kraus.HasComplementaryFixedPointGap

open MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}


omit [DecidableEq α] in
/-- The individual-block error in Nachtergaele,
arXiv:cond-mat/9410110, display `boundAm` (lines 2401--2412), tends to zero
uniformly in the prefix length and in every positive suffix length. -/
theorem eventually_wholeIncrement_groundProjection_defect_le
    [NeZero D] {A : MPTensor α (Fin D)} {ρ : Matrix (Fin D) (Fin D) ℂ}
    (hP : Kraus.HasComplementaryFixedPointGap A ρ) (hρ : ρ.PosDef) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ K Q : ℕ, 0 < Q →
      ‖(reassocTailBoundaryMapES A K L Q).range.starProjection ∘L
            (leftBoundaryMapES A (K + L) Q).range.starProjection -
          ((groundSpace A (K + L + Q)).map (WithLp.linearEquiv 2 ℂ
              _).symm.toLinearMap).starProjection‖ ≤ ε := by
  classical
  obtain ⟨c, lam, L₀, hc, hlam, hlam_one, hL₀, hInj, hDefect⟩ :=
    hP.exists_wholeIncrement_groundProjection_defect_le_fnw_geometric hρ
  have hsmall : Tendsto (fun n : ℕ ↦ c * lam ^ n) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one hlam.le hlam_one)
  filter_upwards [eventually_ge_atTop L₀,
    (tendsto_order.1 hsmall).2 1 zero_lt_one,
    (tendsto_order.1 (tendsto_fnw_coefficient (c := c) hlam.le hlam_one)).2 ε hε]
    with L hL hsmallL hcoef K Q hQ
  exact (hDefect L hL hsmallL K Q hQ).trans hcoef.le

omit [DecidableEq α] in
/-- There is a positive block-injective length \(p\), measured in sites of the
input tensor, such that the whole-increment projector defect with overlap and
suffix lengths \(L=Q=p\) is at most \(7/16\) for every prefix length \(K\),
including \(K=0\).

The coefficient decays because it is the rational function
\(c\lambda^p(1+c\lambda^p)/(1-c\lambda^p)\) of Nachtergaele,
arXiv:cond-mat/9410110, display (6.1) at lines 2401--2412. -/
theorem exists_uniform_wholeIncrement_defect_le_seven_sixteenths
    [NeZero D] {A : MPTensor α (Fin D)} {ρ : Matrix (Fin D) (Fin D) ℂ}
    (hP : Kraus.HasComplementaryFixedPointGap A ρ) (hρ : ρ.PosDef) :
    ∃ p : ℕ,
      0 < p ∧ Kraus.IsNBlkInjective A p ∧
        ∀ K : ℕ,
          ‖(reassocTailBoundaryMapES A K p p).range.starProjection ∘L
                (leftBoundaryMapES A (K + p) p).range.starProjection -
              ((groundSpace A (K + p + p)).map (WithLp.linearEquiv 2 ℂ
                  _).symm.toLinearMap).starProjection‖ ≤ 7 / 16 := by
  classical
  obtain ⟨L, hLpos, hLinj⟩ := isNormal_of_hasComplementaryFixedPointGap_with_posDef hP hρ
  obtain ⟨p, hp, hDefect⟩ :=
    ((eventually_ge_atTop (max 1 L)).and
      (hP.eventually_wholeIncrement_groundProjection_defect_le hρ
        (ε := 7 / 16) (by norm_num))).exists
  exact ⟨p, by omega, Kraus.isNBlkInjective_of_le hLpos hLinj (by omega),
    fun K ↦ hDefect K p (by omega)⟩

omit [DecidableEq α] in
/-- At the length \(p\) chosen uniformly above, taking the prefix length
\(K=p\) gives three consecutive blocks of \(p\) original sites and projector
defect at most \(7/16\). -/
theorem exists_threeBlock_wholeIncrement_defect_le_seven_sixteenths
    [NeZero D] {A : MPTensor α (Fin D)} {ρ : Matrix (Fin D) (Fin D) ℂ}
    (hP : Kraus.HasComplementaryFixedPointGap A ρ) (hρ : ρ.PosDef) :
    ∃ p : ℕ,
      0 < p ∧ Kraus.IsNBlkInjective A p ∧
        ‖(reassocTailBoundaryMapES A p p p).range.starProjection ∘L
              (leftBoundaryMapES A (p + p) p).range.starProjection -
            ((groundSpace A (p + p + p)).map (WithLp.linearEquiv 2 ℂ
                _).symm.toLinearMap).starProjection‖ ≤ 7 / 16 := by
  classical
  obtain ⟨p, hp, hInj, hDefect⟩ :=
    hP.exists_uniform_wholeIncrement_defect_le_seven_sixteenths hρ
  exact ⟨p, hp, hInj, hDefect p⟩

omit [DecidableEq α] in
/-- At every sufficiently large overlap length, the uniform open-chain
projector defect times \(\sqrt{l+1}\) is below any prescribed positive
number. This retains the decay used in Nachtergaele,
arXiv:cond-mat/9410110, display (6.1), rather than choosing only the C3
threshold one. -/
theorem eventually_openChain_groundProjection_defect_mul_sqrt_lt
    [NeZero D] {A : MPTensor α (Fin D)} {ρ : Matrix (Fin D) (Fin D) ℂ}
    (hP : Kraus.HasComplementaryFixedPointGap A ρ) (hρ : ρ.PosDef) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ l : ℕ in atTop, 1 < l ∧ Kraus.IsNBlkInjective A l ∧ ∃ ε : ℝ,
      0 ≤ ε ∧ ε * Real.sqrt ((l + 1 : ℕ) : ℝ) < η ∧
      ∀ K : ℕ,
        ‖openChainTailGroundProjectionES A K (l + 1) ∘L
              openChainLeftGroundProjectionES A (K + l) -
            ((groundSpace A (K + l + 1)).map (WithLp.linearEquiv 2 ℂ
                _).symm.toLinearMap).starProjection‖ ≤ ε := by
  classical
  obtain ⟨c, lam, L, hc, hlam, hlam_lt_one, hLpos, hLinj, hDefect⟩ :=
    hP.exists_openChain_groundProjection_defect_le_fnw_geometric hρ
  have hlam_pow : Tendsto (fun n : ℕ => lam ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hlam.le hlam_lt_one
  have hsmall_lim : Tendsto (fun n : ℕ => c * lam ^ n) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hlam_pow
  have hcoefficient_lim :=
    tendsto_fnw_coefficient_mul_sqrt (c := c) hlam.le hlam_lt_one
  have hsmall : ∀ᶠ n : ℕ in atTop, c * lam ^ n < 1 :=
    (tendsto_order.1 hsmall_lim).2 1 zero_lt_one
  have hcoefficient : ∀ᶠ n : ℕ in atTop,
      c * lam ^ n * (1 + c * lam ^ n) / (1 - c * lam ^ n) *
          Real.sqrt ((n + 1 : ℕ) : ℝ) < η :=
    (tendsto_order.1 hcoefficient_lim).2 η hη
  have hlarge : ∀ᶠ n : ℕ in atTop, max 2 L ≤ n := eventually_ge_atTop _
  filter_upwards [hlarge, hsmall, hcoefficient] with l hl_large hl_small hl_coefficient
  let ε := c * lam ^ l * (1 + c * lam ^ l) / (1 - c * lam ^ l)
  have hl : 1 < l := lt_of_lt_of_le (by omega) hl_large
  have hLle : L ≤ l := le_trans (le_max_right 2 L) hl_large
  have hInj : Kraus.IsNBlkInjective A l := Kraus.isNBlkInjective_of_le hLpos hLinj hLle
  have hden : 0 < 1 - c * lam ^ l := sub_pos.mpr hl_small
  have hε : 0 ≤ ε := by
    have hnum : 0 ≤ c * lam ^ l * (1 + c * lam ^ l) := by positivity
    exact div_nonneg hnum hden.le
  refine ⟨hl, hInj, ε, hε, hl_coefficient, ?_⟩
  intro K
  exact hDefect l hLle hl_small K

omit [DecidableEq α] in
/-- A primitive MPS with faithful fixed point has a block-injective overlap length
at which the uniform open-chain ground-projector defect satisfies Nachtergaele's
condition C3, arXiv:cond-mat/9410110, eq. (2.4).

The coefficient is the imported Fannes--Nachtergaele--Werner coefficient
\(c\lambda^l(1+c\lambda^l)/(1-c\lambda^l)\) of arXiv:cond-mat/9410110, lines
1180--1194 and display (6.1) at lines 2401--2412, evaluated at the chosen overlap
length. -/
theorem exists_openChain_groundProjection_defect_lt_c3_threshold
    [NeZero D] {A : MPTensor α (Fin D)} {ρ : Matrix (Fin D) (Fin D) ℂ}
    (hP : Kraus.HasComplementaryFixedPointGap A ρ) (hρ : ρ.PosDef) :
    ∃ l : ℕ, ∃ ε : ℝ,
      1 < l ∧ Kraus.IsNBlkInjective A l ∧ 0 ≤ ε ∧
      ε < 1 / Real.sqrt ((l + 1 : ℕ) : ℝ) ∧
      ∀ K : ℕ,
        ‖openChainTailGroundProjectionES A K (l + 1) ∘L
              openChainLeftGroundProjectionES A (K + l) -
            ((groundSpace A (K + l + 1)).map (WithLp.linearEquiv 2 ℂ
                _).symm.toLinearMap).starProjection‖ ≤ ε := by
  classical
  obtain ⟨l, hl, hInj, ε, hε, hsmall, hDefect⟩ :=
    (hP.eventually_openChain_groundProjection_defect_mul_sqrt_lt hρ zero_lt_one).exists
  exact ⟨l, ε, hl, hInj, hε,
    (lt_div_iff₀ (Real.sqrt_pos.2 (by positivity))).2 hsmall, hDefect⟩

omit [DecidableEq α] in
/-- A primitive MPS with faithful fixed point satisfies Nachtergaele's condition C3
in its literal martingale-difference form
\[
  \lVert G_{\Lambda_{n+1}\setminus\Lambda_{n-l}}E_n\rVert
    \leq \varepsilon_l < \frac{1}{\sqrt{l+1}}.
\]
The indices are \(n=K+l\) and \(n_l=l+1\), so \(0<K\), and the same \(l\)
and \(\varepsilon_l\) are supplied by
`exists_openChain_groundProjection_defect_lt_c3_threshold`. This is only the
exact projector identification following condition C3 in Nachtergaele,
arXiv:cond-mat/9410110, equation (2.4); no new decay estimate enters. -/
theorem exists_openChain_martingaleDifference_norm_lt_c3_threshold
    [NeZero D] {A : MPTensor α (Fin D)} {ρ : Matrix (Fin D) (Fin D) ℂ}
    (hP : Kraus.HasComplementaryFixedPointGap A ρ) (hρ : ρ.PosDef) :
    ∃ l : ℕ, ∃ ε : ℝ, ∃ hl : 1 < l, ∃ hInj : Kraus.IsNBlkInjective A l,
      0 ≤ ε ∧ ε < 1 / Real.sqrt ((l + 1 : ℕ) : ℝ) ∧
      ∀ (K : ℕ) (hK : 0 < K),
        ‖openChainTailGroundProjectionES A K (l + 1) ∘L
            openChainMartingaleDifferenceES A K l hInj hl.le hK‖ ≤ ε := by
  classical
  obtain ⟨l, ε, hl, hInj, hε, hε_lt, hDefect⟩ :=
    hP.exists_openChain_groundProjection_defect_lt_c3_threshold hρ
  refine ⟨l, ε, hl, hInj, hε, hε_lt, fun K hK ↦ ?_⟩
  rw [openChainTailGroundProjection_comp_martingaleDifference hInj hl.le hK]
  exact hDefect K

omit [DecidableEq α] in
/-- The C3 threshold yields the uniform open-chain anticommutator estimate for
the complementary excitation projections. Nachtergaele's identity following condition
C3 identifies the projector defect, arXiv:cond-mat/9410110, eq. (2.4); the
anticommutator estimate is the two-projection consequence proved in this development. -/
theorem exists_re_inner_openChain_anticommutator_ge_c3_threshold
    [NeZero D] {A : MPTensor α (Fin D)} {ρ : Matrix (Fin D) (Fin D) ℂ}
    (hP : Kraus.HasComplementaryFixedPointGap A ρ) (hρ : ρ.PosDef) :
    ∃ l : ℕ, ∃ ε : ℝ,
      1 < l ∧ 0 ≤ ε ∧ ε < 1 / Real.sqrt ((l + 1 : ℕ) : ℝ) ∧
      ∀ (K : ℕ) (v : EuclideanSpace ℂ (Fin (K + l + 1) → α)),
        -ε *
            (RCLike.re
                (⟪(openChainTailGroundSpaceES A K (l + 1))ᗮ.starProjection v, v⟫_ℂ) +
              RCLike.re
                (⟪(openChainLeftGroundSpaceES A (K + l))ᗮ.starProjection v, v⟫_ℂ)) ≤
          RCLike.re
              (⟪(openChainTailGroundSpaceES A K (l + 1))ᗮ.starProjection v,
                (openChainLeftGroundSpaceES A (K + l))ᗮ.starProjection v⟫_ℂ) +
            RCLike.re
              (⟪(openChainLeftGroundSpaceES A (K + l))ᗮ.starProjection v,
                (openChainTailGroundSpaceES A K (l + 1))ᗮ.starProjection v⟫_ℂ) := by
  classical
  obtain ⟨l, ε, hl, hInj, hε, hε_lt, hDefect⟩ :=
    hP.exists_openChain_groundProjection_defect_lt_c3_threshold hρ
  refine ⟨l, ε, hl, hε, hε_lt, ?_⟩
  intro K v
  exact re_inner_openChain_anticommutator_ge_neg_of_groundProjection_defect
    hInj hl.le (hDefect K) v

end Kraus.HasComplementaryFixedPointGap

