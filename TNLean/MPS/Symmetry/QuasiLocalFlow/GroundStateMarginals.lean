/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.GroundSpace
public import QICLean.ManyBody.Hamiltonian.Models
public import QICLean.ManyBody.Sites.EndFactorization
public import TNLean.MPS.Operator.Simple.CommutingForm
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Analysis.Isometry.FramePerturbation
import QICLean.ManyBody.Entropy.SupportedMarginalTails
import QICLean.ManyBody.Hamiltonian.ExponentialClustering
import TNLean.MPS.AreaLaw.RingEntropy
import TNLean.MPS.ParentHamiltonian.LocalIndistinguishability.TranslationInvariantTerm

/-!
# Marginals and correlations of a gapped ground state on a ring

Three bounds for the unique ground state of a gapped nearest-neighbour Hamiltonian on a ring, with
constants that depend only on the local dimension, on a bound for the norm of the two-site term, and
on the gap. The state on an arc is carried by a subspace of dimension `e^{S + w}` up to a weight
`C e^{-c w}`; its norm is bounded below; and the correlations between two regions decay
exponentially in their distance.

The first two bounds combine the area law for arcs of a ring with the concentration of the surprisal
of a marginal of a gapped ground state.

## Main definitions

* `MPSTensor.IsGappedRingState`: the unique ground state of a gapped Hamiltonian on a ring.

## Main results

* `MPSTensor.exists_projection_regionState_le`: a small subspace carries the state of an arc.
* `MPSTensor.exists_le_norm_regionState`: the norm of the state of an arc is bounded below.
* `MPSTensor.exists_hasCorrelationsLE`: exponential decay of correlations.

## References

* M. B. Hastings, *An area law for one-dimensional quantum systems*, arXiv:0705.2024.
* Hastings and Koma, arXiv:math-ph/0507008.
-/

@[expose] public section

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator
open Matrix ManyBody

namespace MPSTensor

variable {d : ℕ}

/-- The unit vector `ψ` spans the ground space of the Hamiltonian on the ring of `N` sites with the
Hermitian two-site term `h` of norm at most `J`, and the Hamiltonian has a gap at least `δ`. -/
structure IsGappedRingState (J δ : ℝ) {N : ℕ} [NeZero N] (h : MPOTensor.ChainOperator d 2)
    (ψ : EuclideanSpace ℂ (Fin N → Fin d)) : Prop where
  isHermitian : h.IsHermitian
  norm_le : ‖h‖ ≤ J
  norm_eq_one : ‖ψ‖ = 1
  gapped : ∃ E : ℝ, IsGapped (Interaction.translationInvariant N h).hamiltonian E δ ∧
    ManyBody.groundSpace (Interaction.translationInvariant N h).hamiltonian E =
      Submodule.span ℂ {ψ}

/-- An arc of the ring is crossed by at most four bonds. -/
private theorem card_crossingTerms_interval_le {N : ℕ} [NeZero N] (s t : ℕ) :
    (crossingTerms (fun i : Fin N ↦ (Finset.range 2).image fun k : ℕ ↦ i + Fin.ofNat N k)
      (interval N s t)).card ≤ 4 := by
  have hsub : crossingTerms (fun i : Fin N ↦ (Finset.range 2).image fun k : ℕ ↦ i + Fin.ofNat N k)
      (interval N s t) ⊆
        {Fin.ofNat N (s + N - 1), Fin.ofNat N (t + N - 1), Fin.ofNat N (N - 1)} := by
    intro i hi
    obtain ⟨⟨x, hx, hxB⟩, y, hy, hyB⟩ := mem_crossingTerms.mp hi
    rw [Finset.mem_image] at hx hy
    obtain ⟨k, hk, rfl⟩ := hx
    obtain ⟨k', hk', rfl⟩ := hy
    have hi := i.isLt
    have h0 : ((i + Fin.ofNat N 0 : Fin N)).val = i.val := by
      simp
    have h1 : ((i + Fin.ofNat N 1 : Fin N)).val = if i.val + 1 < N then i.val + 1 else 0 := by
      rw [Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod]
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · rw [show i.val + 1 = N by omega, Nat.mod_self]
    have key : i.val + 1 = s ∨ i.val + 1 = t ∨ i.val + 1 = N := by
      rw [mem_interval] at hxB hyB
      rw [Finset.mem_range] at hk hk'
      interval_cases k <;> interval_cases k' <;> simp only [h0, h1] at hxB hyB <;>
        first | omega | (split_ifs at hxB hyB <;> omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_ofNat]
    rcases key with h | h | h
    · left; rw [show s + N - 1 = i.val + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · right; left; rw [show t + N - 1 = i.val + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · right; right; rw [show N - 1 = i.val by omega, Nat.mod_eq_of_lt hi]
  exact (Finset.card_le_card hsub).trans (Finset.card_le_three.trans (by norm_num))

/-- **A small subspace carries the state of an arc.** In the ground state of a gapped Hamiltonian on
a ring of even length, for every arc and every `w` there is a projection of rank at most `e^{S + w}`
on the arc outside which the state of the arc has weight at most `C e^{-c w}`. The constants
depend only on `d`, `J` and `δ`. -/
theorem exists_projection_regionState_le (d : ℕ) [NeZero d] {J δ : ℝ} (hJ : 0 ≤ J) (hδ : 0 < δ) :
    ∃ S C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {N : ℕ} [NeZero N], Even N →
      ∀ {h : MPOTensor.ChainOperator d 2} {ψ : EuclideanSpace ℂ (Fin N → Fin d)},
      IsGappedRingState J δ h ψ → ∀ (s t : ℕ) {w : ℝ}, 0 ≤ w →
      ∃ P : Matrix (RegionConfig (fun _ : Fin N ↦ Fin d) (interval N s t))
          (RegionConfig (fun _ : Fin N ↦ Fin d) (interval N s t)) ℂ, IsStarProjection P ∧
        (P.rank : ℝ) ≤ Real.exp (S + w) ∧
        ((1 - P) * regionState (X := fun _ ↦ Fin d) ψ (interval N s t)).trace.re ≤
          C * Real.exp (-(c * w)) := by
  obtain ⟨S, hS⟩ := TNLean.MPS.AreaLaw.exists_regionEntropy_ring_le d hJ hδ
  set b : ℝ := 1 + 4 * Real.log (Real.exp 1 * (d : ℝ) ^ 2) ^ 2 with hb
  have hb0 : 0 < b := by positivity
  have hJδ : 0 ≤ J / δ := by positivity
  refine ⟨S, 2 * Real.exp (Real.exp 1 / 2), 1 / (32 * √((1 + J / δ) * b)), by positivity,
    by positivity, fun {N _} hN {h ψ} hψ s t {w} hw ↦ ?_⟩
  obtain ⟨E, hgap, hline⟩ := hψ.gapped
  set Φ := Interaction.translationInvariant N h
  set I := interval N s t
  have hherm : ∀ i, (Φ.term i).IsHermitian :=
    Interaction.isHermitian_translationInvariant_term hψ.isHermitian
  have hρ : (regionState (X := fun _ ↦ Fin d) ψ I).PosSemidef := regionState_posSemidef _ _
  have htail := Entropy.surprisalTail_cut_le (n := fun _ : Fin N ↦ d) (B := I) Φ.mem hherm hJ
    (fun i ↦ (Interaction.norm_translationInvariant_term_le h i).trans hψ.norm_le) hψ.norm_eq_one hδ
    (mem_groundSpace_iff.mp (hline ▸ Submodule.mem_span_singleton_self ψ))
    (hgap.posSemidef_sub_smul_one (Interaction.isHermitian_hamiltonian hherm) hψ.norm_eq_one hline)
    (regionState_eq_partialTraceRight_cutVector I ψ).symm hρ.isHermitian w
  have hbud : cutLogBudget (fun i : Fin N ↦ (Finset.range 2).image fun k : ℕ ↦ i + Fin.ofNat N k)
      (fun _ ↦ d) I ≤ b := by
    refine (cutLogBudget_const_le (k := 2) (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))
      fun i _ ↦ Finset.card_image_le.trans (Finset.card_range 2).le).trans ?_
    rw [hb]
    gcongr
    exact_mod_cast card_crossingTerms_interval_le s t
  have hbud1 : 1 ≤ cutLogBudget
      (fun i : Fin N ↦ (Finset.range 2).image fun k : ℕ ↦ i + Fin.ofNat N k) (fun _ ↦ d) I :=
    Entropy.one_le_cutLogBudget _ _
  have hent := hS hN hψ.isHermitian hψ.norm_le hψ.norm_eq_one hgap hline s t
  refine ⟨spectralProjectionGE _ (Real.exp (-(regionEntropy (X := fun _ ↦ Fin d) ψ I + w))),
    hρ.isHermitian.isStarProjection_spectralProjectionGE _,
    (hρ.rank_spectralProjectionGE_exp_le (trace_regionState_eq_one hψ.norm_eq_one) _ _).trans
      (Real.exp_le_exp.mpr (by linarith)),
    (hρ.trace_complement_spectralProjectionGE_le_surprisalTail _ w).trans
      (htail.trans ((min_le_right _ _).trans ?_))⟩
  rw [one_div_mul_eq_div]
  gcongr
  · exact mul_pos (by norm_num) (Real.sqrt_pos.mpr
      (mul_pos (by positivity) (zero_lt_one.trans_le hbud1)))
  · exact hbud

/-- **The norm of the state of an arc is bounded below** by a positive constant that depends only on
`d`, `J` and `δ`, in the ground state of a gapped Hamiltonian on a ring of even length. -/
theorem exists_le_norm_regionState (d : ℕ) [NeZero d] {J δ : ℝ} (hJ : 0 ≤ J) (hδ : 0 < δ) :
    ∃ p : ℝ, 0 < p ∧ ∀ {N : ℕ} [NeZero N], Even N →
      ∀ {h : MPOTensor.ChainOperator d 2} {ψ : EuclideanSpace ℂ (Fin N → Fin d)},
      IsGappedRingState J δ h ψ → ∀ s t : ℕ,
        p ≤ ‖regionState (X := fun _ ↦ Fin d) ψ (interval N s t)‖ := by
  obtain ⟨S, C, c, hC, hc, hP⟩ := exists_projection_regionState_le d hJ hδ
  -- a width at which the subspace carries half of the weight
  obtain ⟨w, hw0, hw⟩ : ∃ w : ℝ, 0 ≤ w ∧ C * Real.exp (-(c * w)) ≤ 1 / 2 := by
    refine ⟨max 0 (Real.log (2 * C) / c), le_max_left _ _, ?_⟩
    have h1 : Real.log (2 * C) ≤ c * max 0 (Real.log (2 * C) / c) := by
      rw [← div_le_iff₀' hc]; exact le_max_right _ _
    calc _ ≤ C * Real.exp (-Real.log (2 * C)) := by gcongr
      _ = 1 / 2 := by
        rw [Real.exp_neg, Real.exp_log (by positivity)]
        field_simp
  refine ⟨1 / 2 / Real.exp (S + w), by positivity, fun {N _} hN {h ψ} hψ s t ↦ ?_⟩
  obtain ⟨P, hP1, hrank, htail⟩ := hP hN hψ s t hw0
  set ρ := regionState (X := fun _ ↦ Fin d) ψ (interval N s t)
  have hρ1 : ρ.trace = 1 := trace_regionState_eq_one hψ.norm_eq_one
  have h1 : (P * ρ).trace.re ≤ P.rank * ‖ρ‖ := by
    obtain ⟨n, W, hW, rfl⟩ := hP1.exists_matrix_range_isometry
    have hn : (W * Wᴴ).rank = n := by
      rw [rank_self_mul_conjTranspose, ← rank_conjTranspose_mul_self, hW, rank_one,
        Fintype.card_fin]
    have hWn : ‖W‖ ≤ 1 := l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one hW
    have hWn' : ‖Wᴴ‖ ≤ 1 := by rwa [l2_opNorm_conjTranspose]
    have h2 : ‖Wᴴ * ρ * W‖ ≤ ‖ρ‖ :=
      (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hWn).trans
        ((l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hWn')))
    rw [hn, Matrix.mul_assoc, trace_mul_comm]
    calc (Wᴴ * ρ * W).trace.re ≤ ‖(Wᴴ * ρ * W).trace‖ := Complex.re_le_norm _
      _ ≤ n * ‖Wᴴ * ρ * W‖ := by
          simpa using Matrix.norm_trace_le_card_mul_norm (Wᴴ * ρ * W)
      _ ≤ n * ‖ρ‖ := by gcongr
  have h2 : ((1 - P) * ρ).trace.re = 1 - (P * ρ).trace.re := by
    rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, hρ1, Complex.sub_re, Complex.one_re]
  rw [div_le_iff₀ (Real.exp_pos _)]
  calc (1 / 2 : ℝ) ≤ (P * ρ).trace.re := by linarith
    _ ≤ P.rank * ‖ρ‖ := h1
    _ ≤ Real.exp (S + w) * ‖ρ‖ := by gcongr
    _ = _ := mul_comm _ _

/-- **Decay of correlations.** The correlations of the ground state of a gapped Hamiltonian on a
ring between two regions at distance at least `r` are at most `C (N + 1) e^{-c r}`. -/
theorem exists_hasCorrelationsLE (d : ℕ) {J δ : ℝ} (hδ : 0 < δ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {N : ℕ} [NeZero N]
      {h : MPOTensor.ChainOperator d 2} {ψ : EuclideanSpace ℂ (Fin N → Fin d)},
      IsGappedRingState J δ h ψ → ∀ {S S' : Finset (Fin N)} {r : ℕ},
      (∀ x ∈ S, ∀ y ∈ S', (r : ℕ∞) ≤ (SimpleGraph.cycleGraph N).edist x y) →
      HasCorrelationsLE (X := fun _ ↦ Fin d) ψ S S' (C * (N + 1) * Real.exp (-(c * r))) := by
  obtain ⟨C, c, hC, hc, hcl⟩ := exists_norm_ground_correlation_le.{0, 0, 0} hδ 2 2 (2 * J)
  refine ⟨C, c, hC, hc, fun {N _ h ψ} hψ {S S' r} hr A hA B hB ↦ ?_⟩
  obtain ⟨E, hgap, hline⟩ := hψ.gapped
  have hb : ((2 : ℕ) : ℝ) * ‖h‖ ≤ 2 * J := by
    have := hψ.norm_le
    push_cast
    linarith
  refine (hcl (isUniformlyLocal_translationInvariant one_le_two h hb)
    (Interaction.isHermitian_translationInvariant_term hψ.isHermitian) hψ.norm_eq_one hgap hline hr
    hA hB).trans ?_
  have hS : (S.card : ℝ) ≤ N := by exact_mod_cast (Finset.card_le_univ S).trans (by simp)
  rw [mul_assoc _ ‖A‖]
  gcongr

end MPSTensor
