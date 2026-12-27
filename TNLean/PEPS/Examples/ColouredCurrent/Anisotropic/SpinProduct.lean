/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.ColouredCurrent.Anisotropic.Gap
public import TNLean.PEPS.Examples.ColouredCurrent.Anisotropic.SecondOrder

/-!
# Spin side of the anisotropic product

Clearing the vertical denominator leaves one factor for each occupied
or unoccupied bond. Their first log derivatives differ by exactly c.
-/

@[expose] public section

noncomputable section

namespace TNLean.PEPS.ColouredCurrent.Anisotropic

namespace Weights

variable (p : Weights) {L : ℕ} [NeZero L]

local notation "T" => TorusVertex L L

open Real

/-- The periodic spin partition sum multiplied by (1+z) raised to the area. -/
def tilted (L : ℕ) [NeZero L] (t : ℝ) :=
  ∑ s : TorusVertex L L → ZMod 2, (p.a * exp t) ^ occupation false (wall s) *
    (1 + -p.a * exp (-t)) ^ occupation true (wall s) *
    (1 + p.a * exp (-t)) ^ (L ^ 2 - occupation true (wall s))

private theorem vertical_jet (a : ℝ) (ha : 0 < 1 + a) (m : ℕ) :
    let w := (1+a)^m
    let d := m * (-a / (1+a))
    Jet (fun t ↦ (1 + a * exp (-t)) ^ m) w (w*d) (w*(d^2 + m*(a / (1+a)^2))) := by
  apply Jet.pow
  have ht : Jet (fun t ↦ 1 + a * exp (-t)) (1+a) (-a) a := by
    simpa using (Jet.const 1).add ((Jet.exp_linear (-1)).scale a)
  convert ht using 1 <;> field_simp
  ring

private theorem horizontal_jet (a : ℝ) (m : ℕ) :
    Jet (fun t ↦ (a * exp t) ^ m) (a^m) (a^m*m) (a^m*((m : ℝ)^2+0)) := by
  have ht : Jet (fun t ↦ a * exp t) a (a * 1) (a * (1^2+0)) := by
    simpa using (Jet.exp_linear 1).scale a
  simpa using ht.pow m

private theorem combine {f g : ℝ → ℝ} {a b c u v w : ℝ}
    (hf : Jet f a (a * b) (a * (b ^ 2 + c))) (hg : Jet g u (u * v) (u * (v ^ 2 + w))) :
    Jet (fun t ↦ f t * g t) (a*u) (a*u*(b+v)) (a*u*((b+v)^2+(c+w))) := by
  convert hf.mul hg using 1 <;> ring

private def shift (L : ℕ) := (L : ℝ)^2 * (-p.a / (1+p.a))

private def logCorrection (L v : ℕ) :=
  v * (-p.a / (1 + -p.a)^2) + (↑(L^2-v) : ℝ) * (p.a / (1+p.a)^2)

private theorem logCorrection_le (L v : ℕ) : p.logCorrection L v ≤ L^2 := by
  have ha := p.critical.1
  have h : p.a / (1+p.a)^2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
  have ht : (↑(L^2-v) : ℝ) ≤ L^2 := by exact_mod_cast Nat.sub_le (L^2) v
  unfold logCorrection
  exact (add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)))).trans
    ((mul_le_of_le_one_right (by positivity) h).trans ht)

private theorem slope : p.a / (1 + -p.a) - -p.a / (1+p.a) = p.c := by
  have ha := p.critical.1
  have hb := p.critical.2.1
  unfold c
  rw [show 1-p.a^2 = (1 + -p.a)*(1+p.a) by ring]
  have : 0 < 1 + -p.a := by linarith
  field_simp
  ring

private theorem term_jet (s : T → ZMod 2) :
    let h := occupation false (wall s)
    let v := occupation true (wall s)
    let w := p.ising s * (1+p.a)^(L^2)
    let d := p.observable (wall s) + p.shift L
    Jet (fun t ↦ (p.a * exp t) ^ h * (1 + -p.a * exp (-t)) ^ v *
      (1 + p.a * exp (-t)) ^ (L^2-v)) w (w*d) (w*(d^2 + p.logCorrection L v)) := by
  intro h v w d
  have ha := p.critical.1
  have hb := p.critical.2.1
  have hv : v ≤ L^2 := by
    refine (Finset.sum_le_sum (g := fun _ ↦ 1) (fun i _ ↦ ?_)).trans ?_
    · split <;> decide
    · simp [TorusVertex, ZMod.card, sq]
  have hw : w = p.a^h * (1 + -p.a)^v * (1+p.a)^(L^2-v) := by
    change p.a^h * p.b^v * (1+p.a)^(L^2) = _
    rw [p.critical.2.2.2, div_pow, ← Nat.add_sub_of_le hv, pow_add, Nat.add_sub_cancel_left,
      sub_eq_add_neg]
    field_simp
  have hd : d = (h + v * (- -p.a / (1 + -p.a))) + (↑(L^2-v) : ℝ) * (-p.a / (1+p.a)) := by
    change (h + p.c * v : ℝ) + p.shift L = _
    rw [Nat.cast_sub hv, Nat.cast_pow, ← p.slope, neg_neg, shift]
    ring
  rw [hw,hd]
  simpa only [logCorrection, zero_add] using
    combine (combine (horizontal_jet p.a h) (vertical_jet (-p.a) (by linarith) v))
      (vertical_jet p.a (by positivity) (L^2-v))

/-- On the spin side the log curvature is at most the occupation variance
plus the area. Both bounds keep the same unnormalized partition sum. -/
theorem tilted_jet (L : ℕ) [NeZero L] :
    ∃ a d e, Jet (p.tilted L) a (a*d) e ∧ 0 < a ∧
      e ≤ a * (p.variance L + L^2 + d^2) := by
  let X := TorusVertex L L → ZMod 2
  let C := (1+p.a)^(L^2)
  let W (s : X) := p.ising s * C
  let D (s : X) := p.observable (wall s) + p.shift L
  let R (s : X) := p.logCorrection L (occupation true (wall s))
  have hz := p.Z_pos (L := L)
  have ha := p.critical.1
  have hC : 0 < C := by unfold C; positivity
  have ht : Jet (p.tilted L) (∑ s, W s) (∑ s, W s * D s)
      (∑ s, W s * (D s ^ 2 + R s)) := by
    unfold tilted
    exact Jet.sum Finset.univ fun s _ ↦ p.term_jet s
  have hw : (∑ s, W s) = p.Z L * C := by
    simp only [W, ← Finset.sum_mul, Z]
    rfl
  let d := p.mean L + p.shift L
  have hc : (∑ s, W s * (D s - d)) = 0 := by
    simp only [D, d, add_sub_add_right_eq_sub, W, mul_right_comm (p.ising _) C,
      ← Finset.sum_mul, mul_sub, Finset.sum_sub_distrib]
    change ((∑ s : X, p.ising s * p.observable (wall s)) - p.Z L * p.mean L) * C = 0
    rw [mean, mul_div_cancel₀ _ hz.ne', sub_self, zero_mul]
  have hv : (∑ s, W s * (D s - d)^2) = (∑ s, W s) * p.variance L := by
    rw [hw, variance, mul_right_comm, mul_div_cancel₀ _ hz.ne']
    simp only [D, d, add_sub_add_right_eq_sub, W, mul_right_comm (p.ising _) C, Finset.sum_mul]
    rfl
  have hb : (∑ s, W s * D s) = (∑ s, W s) * d := by
    simpa only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sub_eq_zero] using hc
  rw [hb] at ht
  refine ⟨_, d, _, ht, hw.symm ▸ mul_pos hz hC, ?_⟩
  calc
    _ ≤ ∑ s, W s * ((D s - d)^2 + L^2 + d^2 + 2*d*(D s-d)) := by
      refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_
        (mul_pos (p.ising_pos s) hC).le
      unfold R
      linarith only [p.logCorrection_le L (occupation true (wall s))]
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hv,
        mul_left_comm (W _) (2*d), ← Finset.mul_sum, hc, mul_zero, add_zero]

end Weights
end TNLean.PEPS.ColouredCurrent.Anisotropic
