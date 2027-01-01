/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Local.TorusEnergySlopes
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-!
# Simultaneous control in several field directions

The bad sets for energy slopes are Borel even when the choice of a ground state need not
be measurable. Indeed, at fixed volumes their slope witnesses range over compact intervals.
Fubini and translation invariance of Lebesgue measure then turn the one-dimensional
estimate into a statement at almost every interaction parameter.
-/

@[expose] public section

open MeasureTheory Set

namespace TNLean.PEPS.TorusEnergy

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {e : ℕ → X → ℝ} {n₀ : ℕ} {B : ℝ}

/-- Restrict each finite-volume energy density to the field line through `x`. -/
def fieldLine (e : ℕ → X → ℝ) (x v : X) (n : ℕ) (t : ℝ) : ℝ :=
  e n (x + t • v)

private theorem supports_shift (x v : X) (n : ℕ) (t a : ℝ) :
    Supports (fieldLine e (x + t • v) v n) 0 a ↔ Supports (fieldLine e x v n) t a := by
  unfold Supports fieldLine
  constructor
  · intro h s
    simpa only [add_assoc, ← add_smul, add_sub_cancel, zero_smul, add_zero, sub_zero,
      show t + (s - t) = s by abel] using h (s - t)
  · intro h s
    simpa only [add_assoc, ← add_smul, add_sub_cancel_left, zero_smul, add_zero, sub_zero]
      using h (t + s)

private theorem discrepancy_shift (x v : X) (t K : ℝ) :
    0 ∈ largeDiscrepancy (fieldLine e (x + t • v) v) n₀ B K ↔
      t ∈ largeDiscrepancy (fieldLine e x v) n₀ B K := by
  simp only [largeDiscrepancy, mem_ofPred_eq, supports_shift]


private theorem isClosed_support {Y : Type*} [TopologicalSpace Y] (he : ∀ n, Continuous (e n))
    (v : X) (n : ℕ) {x : Y → X} (hx : Continuous x) {a : Y → ℝ} (ha : Continuous a) :
    IsClosed {z | Supports (fieldLine e (x z) v n) 0 (a z)} := by
  unfold Supports fieldLine
  rw [ofPred_forall]
  refine isClosed_iInter fun t ↦ isClosed_le ?_ ?_
  · exact (he n).comp (hx.add continuous_const)
  · exact ((he n).comp (hx.add continuous_const)).add (continuous_const.mul ha)

variable [MeasurableSpace X] [BorelSpace X]

private theorem measurableSet_discrepancy (he : ∀ n, Continuous (e n)) (v : X) (K : ℝ) :
    MeasurableSet {x | 0 ∈ largeDiscrepancy (fieldLine e x v) n₀ B K} := by
  let I := Icc (-B) B
  let S (n m : ℕ) := {z : X × (I × I) |
    Supports (fieldLine e z.1 v n) 0 z.2.1 ∧ Supports (fieldLine e z.1 v m) 0 z.2.2 ∧
    K ≤ n * |(z.2.1 : ℝ) - z.2.2| ^ 2}
  have hS (n m : ℕ) : IsClosed (S n m) := by
    unfold S
    rw [ofPred_and, ofPred_and]
    exact (isClosed_support he v n continuous_fst (by fun_prop)).inter
      ((isClosed_support he v m continuous_fst (by fun_prop)).inter
        (isClosed_le continuous_const (by fun_prop)))
  have hset : {x | 0 ∈ largeDiscrepancy (fieldLine e x v) n₀ B K} =
      ⋃ n : ℕ, ⋃ m : ℕ, ⋃ (_ : n₀ ≤ n ∧ n ≤ m), Prod.fst '' (S n m) := by
    ext x
    simp only [mem_iUnion, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨n, m, a, b, hn, hm, ha, hb, haB, hbB, h⟩
      exact ⟨n, m, ⟨hn, hm⟩, ⟨x, ⟨a, abs_le.mp haB⟩, ⟨b, abs_le.mp hbB⟩⟩,
        ⟨ha, hb, h⟩, rfl⟩
    · rintro ⟨n, m, ⟨hn, hm⟩, ⟨x, a, b⟩, ⟨ha, hb, h⟩, rfl⟩
      exact ⟨n, m, a, b, hn, hm, ha, hb, abs_le.mpr a.property, abs_le.mpr b.property, h⟩
  rw [hset]
  exact MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun m ↦
    MeasurableSet.iUnion fun _ ↦ (isClosedMap_fst_of_compactSpace _ (hS n m)).measurableSet

variable [SecondCountableTopology X] (μ : Measure X) [SFinite μ] [μ.IsAddRightInvariant]

private theorem ae_of_ae_on_lines {p : X → Prop} (hp : MeasurableSet {x | p x}) (v : X)
    (h : ∀ x, ∀ᵐ t : ℝ, p (x + t • v)) : ∀ᵐ x ∂μ, p x := by
  have hm : MeasurableSet {z : X × ℝ | p (z.1 + z.2 • v)} :=
    hp.preimage (show Measurable fun z : X × ℝ ↦ z.1 + z.2 • v by fun_prop)
  obtain ⟨t, ht⟩ := ((Measure.ae_ae_comm (p := fun x t ↦ p (x + t • v))
    (ν := volume) hm).mp (ae_of_all μ h)).exists
  simpa only [neg_add_cancel_right] using
    (measurePreserving_add_right μ (-(t • v))).quasiMeasurePreserving.ae ht

/-- For almost every field parameter the squared discrepancy times the smaller side
is bounded, simultaneously over both volumes and all bounded slopes in the direction `v`. -/
theorem ae_field_discrepancy (v : X) (he : ∀ n, Continuous (e n)) (hn₀ : 0 < n₀)
    (hs : ∀ (x : X) (T : ℕ), ∃ C > 0,
      SurfaceBound (fieldLine e x v) n₀ (T + 1) C)
    (hp : ∀ x, ∀ n ≥ n₀, ∃ a, Supports (fieldLine e x v n) 0 a ∧ |a| ≤ B) :
    ∀ᵐ x ∂μ, ∃ K : ℕ, 0 ∉ largeDiscrepancy (fieldLine e x v) n₀ B K := by
  apply ae_of_ae_on_lines μ _ v
  · intro x
    have h : ∀ᵐ t : ℝ, ∀ T : ℕ, |t| ≤ T →
        ∃ K : ℕ, t ∉ largeDiscrepancy (fieldLine e x v) n₀ B K := by
      refine ae_all_iff.mpr fun T ↦ ?_
      obtain ⟨C, hC, hs'⟩ := hs x T
      apply ae_bounded_discrepancy hs' _ hn₀ hC
      intro N hN t
      obtain ⟨a, ha, hab⟩ := hp (x + t • v) N hN
      exact ⟨a, (supports_shift _ _ _ _ _).mp ha, hab⟩
    filter_upwards [h] with t ht
    obtain ⟨T, hT⟩ := exists_nat_gt |t|
    simpa only [discrepancy_shift] using ht T hT.le
  · rw [ofPred_exists]
    exact MeasurableSet.iUnion fun K ↦ (measurableSet_discrepancy he v K).compl

end TNLean.PEPS.TorusEnergy
