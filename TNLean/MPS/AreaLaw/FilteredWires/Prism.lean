/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.FilteredWires.Intervals
public import TNLean.MPS.AreaLaw.FilteredWires.SlabLaw
import QICLean.Analysis.TraceNorm.TraceNormAbs

/-!
# Wire theorem for an arbitrary prism

The physical assumptions suffice at every size. Use the dimension bound
on a short prism. On a longer one construct the partition and all the
event data from the interval and gate list.
-/

@[expose] public section

noncomputable section

open Finset Matrix Real ManyBody
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace TNLean.MPS.AreaLaw.FilteredWires

open Gate

variable {W : Type*} [Fintype W] [DecidableEq W] {L q : ℕ} {l : List (Gate W L q)}
  (D : Finset (W × Fin L))

theorem isUnit_circuit (h : ∀ a ∈ l, ‖a.matrix - 1‖ < 1) : IsUnit (circuit D l) := by
  apply List.prod_isUnit
  intro X hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  have hh : ‖1 - a.matrix‖ < 1 := by rw [norm_sub_rev]; exact h a ha
  have hu : IsUnit a.matrix := by
    simpa only [Units.val_oneSub, sub_sub_cancel] using (Units.oneSub _ hh).isUnit
  let f := (Matrix.reindexStarAlgEquiv ℂ ℂ (cutEquiv (fun _ ↦ Fin q) D)).toStarAlgHom.comp
    (placeHom (X := fun _ ↦ Fin q) a.S)
  exact hu.map f

theorem physical_nonzero (h : ∀ a ∈ l, ‖a.matrix - 1‖ < 1)
    {Ω : W → WireSpace L q} (hΩ : ∀ j, ‖Ω j‖ = 1) :
    filtered (circuit D l) (regroup (wires q D) Ω) ≠ 0 := by
  have hp := regroup_expectation (wires q D) Ω (fun _ ↦ 1)
  have he : regroup (wires q D) Ω ≠ 0 := by
    intro hz
    simp [hz, hΩ] at hp
  intro hz
  apply he
  apply mulVec_injective_of_isUnit (isUnit_circuit D h)
  rw [mulVec_zero]
  funext p
  exact congrArg (fun A ↦ A p.1 p.2) hz

omit [Fintype W] [DecidableEq W] in
private theorem site_count (hq : 1 ≤ q) {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] (X : Matrix m n ℂ) (hx : X ≠ 0)
    (hc : Fintype.card m = q ^ D.card) :
    let A := normalized X
    renyiEntropy (A * Aᴴ) (posSemidef_self_mul_conjTranspose A).isHermitian (1 / 2) ≤
      D.card * log q := by
  classical
  intro A
  have hp : (0 : ℝ) < q := by exact_mod_cast hq
  have hn : 0 < ‖X.toEuclid‖ := norm_pos_iff.mpr fun h ↦ hx (by
    ext a b
    exact congrArg (fun y : EuclideanSpace ℂ (m × n) ↦ y (a, b)) h)
  have hA : A.traceNorm = ‖X.toEuclid‖⁻¹ * X.traceNorm := by
    rw [show A = normalized X from rfl, normalized, traceNorm_smul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg hn.le]
  rw [renyiEntropy_half, hA]
  have hb : ‖X.toEuclid‖⁻¹ * X.traceNorm ≤ √((q : ℝ) ^ D.card) := by
    rw [inv_mul_le_iff₀ hn, mul_comm]
    refine (traceNorm_le_sqrt_rank X).trans (mul_le_mul_of_nonneg_right
      (sqrt_le_sqrt ?_) hn.le)
    exact_mod_cast X.rank_le_card_height.trans_eq hc
  refine (mul_le_mul_of_nonneg_left (log_le_log
    (mul_pos (inv_pos.mpr hn) ((traceNorm_pos_iff X).mpr hx)) hb)
      (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
  rw [log_sqrt (by positivity), log_pow]
  ring

/-- Full-gap prism law. The constants are independent of all sizes and
physical choices. The two cuts can be at arbitrary heights. -/
theorem exists_prism_law {q s : ℕ} (hq : 2 ≤ q) {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1)
    (hs : 1 ≤ s) (d k : ℕ) :
    ∃ (ε K : ℝ), 0 < ε ∧
    ∀ {W : Type*} [Fintype W] [DecidableEq W] {L R b z : ℕ}
      (Ω : W → WireSpace L q) (F : Finset W) (l : List (Gate W L q)),
      (∀ j, ‖Ω j‖ = 1) → (∀ j, Gapped g (Ω j)) →
      F.card ≤ R ^ 2 → z ≤ L → Sparse l s d →
      (l.map (charge (F ×ˢ interval L b z))).sum ≤ k * R ^ 2 →
      (∀ h ∈ l, ‖h.matrix - 1‖ ≤ ε) →
      let D := F ×ˢ interval L b z
      let X := filtered (circuit D l) (regroup (wires q D) Ω)
      let A := normalized X
      X ≠ 0 ∧ renyiEntropy (A * Aᴴ) (posSemidef_self_mul_conjTranspose A).isHermitian (1 / 2) ≤
        K * R ^ 2 := by
  obtain ⟨t, ε, K, hε, hb⟩ := exists_slab_law hq hg hg1 hs d k
  refine ⟨min ε (1 / 2), max K (t * log q), by positivity, ?_⟩
  intro W _ _ L R b z Ω F l hu hgap hm hz hl hc hw D X A
  have hne : X ≠ 0 := physical_nonzero D
    (fun h hh ↦ lt_of_le_of_lt (hw h hh) ((min_le_right _ _).trans_lt (by norm_num))) hu
  refine ⟨hne, ?_⟩
  by_cases h : b + t + 1 ≤ z
  · obtain ⟨n, o, h₁, h₂⟩ := Slabs.exists_partition h hz
    unfold Gapped at hgap
    choose Φ hp hn hf hg' using hgap
    let a : SlabArray W (Fin n) L q t s d g :=
      ⟨o, F, l, hl, Ω, hu, Φ, hp, hn, hf, hg'⟩
    refine le_trans (hb (R := R) a D ?_ hm hc fun i hi ↦
      (hw i hi).trans (min_le_left _ _))
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    intro j i
    simp [a, D, mem_interval, h₁, h₂]
  · have hsize : D.card ≤ R ^ 2 * t := by
      rw [show D = F ×ˢ interval L b z from rfl, card_product]
      exact Nat.mul_le_mul hm ((card_interval_le _ _).trans (by omega))
    have hlog : 0 ≤ log q := log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))
    refine (site_count D (by omega : 1 ≤ q) X hne ?_).trans ?_
    · simp [Local]
    have hsize' : (D.card : ℝ) ≤ (R : ℝ) ^ 2 * t := by exact_mod_cast hsize
    refine (mul_le_mul_of_nonneg_right hsize' hlog).trans ?_
    rw [mul_assoc, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

end TNLean.MPS.AreaLaw.FilteredWires

end
