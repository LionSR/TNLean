/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.FilteredWires.FullGap
public import TNLean.MPS.AreaLaw.FilteredWires.SweepSplit
import QICLean.Analysis.Norm.ApproximateProjector

/-!
# The full interaction supplies the clean transfer

Use exactly the same bond interaction for the low-order Schmidt moment and
for the physical sweep. Its noncommutation degree is at most two, and the
cut is moved by one site per sweep.
-/

@[expose] public section

noncomputable section

open Finset Matrix ContinuousLinearMap ManyBody
open scoped MatrixOrder ComplexOrder InnerProductSpace

namespace TNLean.MPS.AreaLaw.FilteredWires

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {g : ℝ} {m : ℕ} {k : ℕ → E →L[ℂ] E} {Ω : E}

/-- Bond data in the operator representation used by the detectability lemma. -/
structure Chain (g : ℝ) (Ω : E) (m : ℕ) (k : ℕ → E →L[ℂ] E) : Prop where
  nonneg : ∀ i < m, 0 ≤ k i
  le : ∀ i < m, k i ≤ 1
  kill : ∀ i < m, k i Ω = 0
  local_commute : ∀ i < m, ∀ j < m, i + 1 < j → Commute (k i) (k j)
  gap : ∀ x : E, ⟪Ω, x⟫_ℂ = 0 →
    g * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, (∑ i ∈ range m, k i) x⟫_ℂ

omit [CompleteSpace E] in
open scoped Classical in
theorem degree_two (hc : ∀ i < m, ∀ j < m, i + 1 < j → Commute (k i) (k j))
    (i : ℕ) (hi : i < m) :
    ((range m).filter (fun j ↦ j ≠ i ∧ ¬Commute (k i) (k j))).card ≤ 2 := by
  refine (card_le_card ?_).trans (card_le_two (a := i - 1) (b := i + 1))
  intro j hj
  obtain ⟨hj, hne, hn⟩ := mem_filter.mp hj
  have hj' := mem_range.mp hj
  have h₁ : ¬ i + 1 < j := fun h ↦ hn (hc i hi j hj' h)
  have h₂ : ¬ j + 1 < i := fun h ↦ hn (hc j hj' i hi h).symm
  simp only [mem_insert, mem_singleton]
  omega

theorem Chain.clean (h : Chain g Ω m k) (hΩ : ‖Ω‖ = 1) (hg : 0 ≤ g) (t : ℕ) :
    ‖sqrtComplementProd k m ^ t - vacuum Ω‖ ≤ (√(1 + g / ((2 : ℝ) + 1) ^ 2))⁻¹ ^ t := by
  simpa only [Nat.cast_ofNat] using norm_sweep_sub_vacuum_le hΩ h.nonneg h.le h.kill
    (degree_two h.local_commute) hg h.gap t

variable {L q : ℕ}

/-- Enumerate the physical bonds in increasing order. -/
def bondOps (Φ : BondInteraction L q) (i : ℕ) :
    EuclideanSpace ℂ (Fin L → Fin q) →L[ℂ] EuclideanSpace ℂ (Fin L → Fin q) :=
  if hi : i < L - 1 then
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)) (Φ.term ⟨i, hi⟩) else 0

/-- Conversion from the matrix gap used by the one-dimensional approximation
theorem. The matrix acts on the entire wire, including its endpoint terms. -/
theorem chain_of_bonds {Ω : EuclideanSpace ℂ (Fin L → Fin q)} (Φ : BondInteraction L q)
    (h0 : ∀ j, 0 ≤ Φ.term j) (h1 : ∀ j, Φ.term j ≤ 1) (hz : Ω ∈ Φ.zeroSpace)
    (hgap : (Φ.hamiltonian - (g : ℂ) •
      (1 - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)))).PosSemidef) :
    Chain g Ω (L - 1) (bondOps Φ) := by
  have hmono := OrderHomClass.mono (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q))
  constructor
  · intro i hi
    rw [bondOps, dite_eq_left hi]
    simpa only [map_zero] using hmono (h0 ⟨i, hi⟩)
  · intro i hi
    rw [bondOps, dite_eq_left hi]
    simpa only [map_one] using hmono (h1 ⟨i, hi⟩)
  · intro i hi
    rw [bondOps, dite_eq_left hi, ← WithLp.ofLp_eq_zero 2, Matrix.ofLp_toEuclideanCLM]
    exact Interaction.mem_zeroSpace_iff.mp hz _
  · intro i hi j hj hij
    rw [bondOps, bondOps, dite_eq_left hi, dite_eq_left hj]
    apply Commute.map
    refine commute_of_mem_supportedOperators_of_disjoint (Φ.mem _) (Φ.mem _) ?_
    exact disjoint_left.mpr fun x hx hy ↦ by
      have h := mem_interval.mp hx
      have h' := mem_interval.mp hy
      dsimp at h h'
      omega
  · intro x hx
    have hs : ∑ i ∈ range (L - 1), bondOps Φ i =
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)) Φ.hamiltonian := by
      rw [← Fin.sum_univ_eq_sum_range, LocalInteraction.hamiltonian, map_sum]
      exact sum_congr rfl fun i _ ↦ dite_eq_left i.isLt
    have he : (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q))
        (vecMulVec Ω.ofLp (star Ω.ofLp)) x = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hx
      rw [← WithLp.ofLp_eq_zero 2, Matrix.ofLp_toEuclideanCLM, vecMulVec_mulVec, hx]
      simp
    have h := hgap.re_inner_toEuclideanCLM_nonneg x
    rw [map_sub, map_smul, map_sub, map_one, sub_apply, smul_apply, sub_apply, he, sub_zero,
      one_apply_eq_self, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
      Complex.sub_re, sub_nonneg] at h
    rw [hs]
    simpa [← Complex.ofReal_pow] using h

/-- A full-wire gap supplies an actual sweep satisfying the clean estimate. -/
theorem Gapped.exists_chain {Ω : EuclideanSpace ℂ (Fin L → Fin q)} (h : Gapped g Ω) :
    ∃ Φ : BondInteraction L q, Chain g Ω (L - 1) (bondOps Φ) := by
  obtain ⟨Φ, h0, h1, hz, hg⟩ := h
  exact ⟨Φ, chain_of_bonds Φ h0 h1 hz hg⟩

end TNLean.MPS.AreaLaw.FilteredWires

end
