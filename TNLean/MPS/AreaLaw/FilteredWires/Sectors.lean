/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.FilteredWires.Gram

/-!
# From prescribed labels to all sectors

The near projections resolve the two exterior Schmidt supports separately.
Their joint range fixes the exterior wave function on a crossing wire.
A wire outside the region has only one choice. Neither the number of Schmidt
labels nor their smallest nonzero probability enters the estimates.
-/

@[expose] public section

noncomputable section

open Finset Matrix QuantumCircuit Real
open scoped Matrix InnerProductSpace

namespace TNLean.MPS.AreaLaw.FilteredWires

variable {V W H m n : Type*} [Fintype W] [Fintype H] {I J : W → Type*}
  [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
  {w : W → Wire V (EuclideanSpace ℂ H)} {e : m × n ≃ (W → H)}

/-- Schmidt labels and the coordinate split along a cut. For each crossing
wire the product of the two exterior projections fixes a single exterior
vector `b`, independently of the vector projected. Wires missing the region
are independent of the interior coordinate. -/
structure Cut (w : W → Wire V (EuclideanSpace ℂ H)) (e : m × n ≃ (W → H))
    (I J : W → Type*) [∀ j, Fintype (I j)] [∀ j, Fintype (J j)] where
  lower : ∀ j, I j → Pin (w j).Ω
  upper : ∀ j, J j → Pin (w j).Ω
  left_sum : ∀ j, ∑ i, (lower j i).near (w j).Ω = (w j).Ω
  right_sum : ∀ j, ∑ i, (upper j i).near (w j).Ω = (w j).Ω
  outside : ∀ j, (w j).marked = false →
    (∀ x y z, e (x, z) j = e (y, z) j) ∧
    Fintype.card (I j) = 1 ∧ Fintype.card (J j) = 1 ∧
    (∀ i, lower j i = Pin.trivial _) ∧ (∀ i, upper j i = Pin.trivial _)
  exterior : ∀ j, (w j).marked = true → ∀ i k, ∃ b : n → ℂ,
    ∀ v, ∃ c : m → ℂ, ∀ x y, (lower j i).near ((upper j k).near v) (e (x, y) j) = c x * b y

namespace Cut

variable (d : Cut w e I J)

/-- One lower and one upper label on each wire. -/
def labels (s : ∀ j, I j × J j) (j : W) : (w j).Labels :=
  ⟨d.lower j (s j).1, d.upper j (s j).2, fun h ↦
    ⟨(d.outside j h).2.2.2.1 _, (d.outside j h).2.2.2.2 _⟩⟩

/-- The selected vectors sum to the original product input, including
assignments for which the selected vector vanishes. -/
theorem sum_input [DecidableEq W] :
    ∑ s, input e (d.labels s) = regroup e (fun j ↦ (w j).Ω) := by
  funext z
  rw [Finset.sum_apply]
  let f (j : W) (r : I j × J j) :=
    (d.lower j r.1).near ((d.upper j r.2).near (w j).Ω) (e z j)
  change (∑ s : ∀ j, I j × J j, ∏ j, f j (s j)) = ∏ j, (w j).Ω (e z j)
  rw [← Fintype.prod_sum f]
  refine prod_congr rfl fun j _ ↦ ?_
  have h : ∑ r : I j × J j, (d.lower j r.1).near ((d.upper j r.2).near (w j).Ω) =
      (w j).Ω := by
    rw [Fintype.sum_prod_type]
    simp only [← map_sum, d.right_sum, d.left_sum]
  simpa only [WithLp.ofLp_sum, Finset.sum_apply, f] using
    congrArg (fun v : EuclideanSpace ℂ H ↦ v (e z j)) h

theorem rank_input [Finite n] (s : ∀ j, I j × J j) : schmidtRank (input e (d.labels s)) ≤ 1 := by
  let _ := Fintype.ofFinite n
  have split (j : W) : ∃ c : m → ℂ, ∃ b : n → ℂ, ∀ x y,
      Wire.sector (d.labels s j) (e (x, y) j) = c x * b y := by
    cases hm : (w j).marked with
    | false =>
      rcases isEmpty_or_nonempty m with h | hm'
      · exact ⟨0, 0, fun x ↦ isEmptyElim x⟩
      · let x₀ := Classical.choice hm'
        refine ⟨fun _ ↦ 1, fun y ↦ Wire.sector (d.labels s j) (e (x₀, y) j), fun x y ↦ ?_⟩
        rw [one_mul, (d.outside j hm).1 x x₀ y]
    | true =>
      obtain ⟨b, hb⟩ := d.exterior j hm (s j).1 (s j).2
      obtain ⟨c, hc⟩ := hb (w j).Ω
      exact ⟨c, b, hc⟩
  choose c b he using split
  have hv : input e (d.labels s) =
      fun p ↦ (∏ j, c j p.1) * (∏ j, b j p.2) := by
    funext ⟨x, y⟩
    simp [input, regroup, productVector, he, prod_mul_distrib]
  rw [hv]
  exact schmidtRank_product_le_one (fun x ↦ ∏ j, c j x) (fun y ↦ ∏ j, b j y)

/-- The two eighth moments multiply independently at the two cuts. -/
def moment (d : Cut w e I J) (j : W) : ℝ :=
  (∑ i, (d.lower j i).prob ^ (1 / 8 : ℝ)) * ∑ i, (d.upper j i).prob ^ (1 / 8 : ℝ)

omit [Fintype W] in
theorem moment_nonneg (j : W) : 0 ≤ d.moment j :=
  mul_nonneg (sum_nonneg fun i _ ↦ rpow_nonneg (d.lower j i).prob_nonneg _)
    (sum_nonneg fun i _ ↦ rpow_nonneg (d.upper j i).prob_nonneg _)

omit [Fintype W] in
theorem moment_outside {j : W} (h : (w j).marked = false) : d.moment j = 1 := by
  obtain ⟨_, hi, hk, hl, hr⟩ := d.outside j h
  simp [moment, hl, hr, Pin.prob_trivial (w j).unit, hi, hk]

theorem sum_prices [DecidableEq W] :
    ∑ s, ∏ j, √(Wire.price (d.labels s j)) = ∏ j, d.moment j := by
  let f (j : W) (p : I j × J j) :=
    (d.lower j p.1).prob ^ (1 / 8 : ℝ) * (d.upper j p.2).prob ^ (1 / 8 : ℝ)
  have he (j : W) : d.moment j = ∑ p, f j p := by
    rw [moment, Fintype.sum_prod_type, sum_mul]
    simp only [f, mul_sum]
  simp_rw [he]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun s _ ↦ prod_congr rfl fun j _ ↦ ?_
  rw [Wire.price, Real.sqrt_mul (Real.rpow_nonneg (Pin.prob_nonneg _) _),
    Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (Pin.prob_nonneg _),
    ← Real.rpow_mul (Pin.prob_nonneg _)]
  norm_num [labels, f]

end Cut

end TNLean.MPS.AreaLaw.FilteredWires

end
