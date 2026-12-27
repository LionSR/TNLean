/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Ring

/-!
# Local second derivatives for the finite Ising products

Keep the first derivative as a witness on a neighbourhood of zero.
This lets the zero mode pass through a simple zero and avoids taking
the logarithm of any signed factor.
-/

@[expose] public section

noncomputable section

open Filter Topology Real

namespace TNLean.PEPS.ColouredCurrent.Anisotropic

/-- Value, first derivative and second derivative at zero. -/
def Jet (f : ℝ → ℝ) (a b c : ℝ) : Prop :=
  f 0 = a ∧ ∃ d : ℝ → ℝ, (∀ᶠ x in 𝓝 0, HasDerivAt f (d x) x) ∧ d 0 = b ∧ HasDerivAt d c 0

namespace Jet

variable {f g : ℝ → ℝ} {a b c u v w : ℝ}

theorem unique (hf : Jet f a b c) (hg : Jet g u v w) (h : f =ᶠ[𝓝 0] g) :
    a = u ∧ b = v ∧ c = w := by
  obtain ⟨ha,d,hd,hb,hc⟩ := hf
  obtain ⟨hu,e,he,hv,hw⟩ := hg
  have hde : d =ᶠ[𝓝 0] e := by
    filter_upwards [hd,he,h.eventuallyEq_nhds] with x hx hy heq
    exact hx.unique (hy.congr_of_eventuallyEq heq)
  exact ⟨ha.symm.trans (h.eq_of_nhds.trans hu), hb.symm.trans (hde.eq_of_nhds.trans hv),
    hc.unique (hw.congr_of_eventuallyEq hde)⟩

theorem const (a : ℝ) : Jet (fun _ ↦ a) a 0 0 :=
  ⟨rfl, fun _ ↦ 0, Eventually.of_forall fun _ ↦ hasDerivAt_const _ _,
    rfl, hasDerivAt_const _ _⟩

theorem id : Jet (fun t ↦ t) 0 1 0 :=
  ⟨rfl, fun _ ↦ 1, Eventually.of_forall fun x ↦ hasDerivAt_id' x,
    rfl, hasDerivAt_const _ _⟩

theorem add (hf : Jet f a b c) (hg : Jet g u v w) :
    Jet (fun t ↦ f t + g t) (a+u) (b+v) (c+w) := by
  obtain ⟨rfl,d,hd,rfl,hc⟩ := hf
  obtain ⟨rfl,e,he,rfl,hw⟩ := hg
  refine ⟨rfl, fun t ↦ d t + e t, ?_, rfl, hc.add hw⟩
  filter_upwards [hd,he] with x hx hy using hx.add hy

theorem mul (hf : Jet f a b c) (hg : Jet g u v w) :
    Jet (fun t ↦ f t * g t) (a*u) (b*u+a*v) (c*u+2*b*v+a*w) := by
  obtain ⟨rfl,d,hd,rfl,hc⟩ := hf
  obtain ⟨rfl,e,he,rfl,hw⟩ := hg
  refine ⟨rfl, fun t ↦ d t * g t + f t * e t, ?_, rfl, ?_⟩
  · filter_upwards [hd,he] with x hx hy using hx.mul hy
  · convert (hc.mul he.self_of_nhds).add (hd.self_of_nhds.mul hw) using 1
    ring

theorem scale (hf : Jet f a b c) (r : ℝ) :
    Jet (fun t ↦ r * f t) (r*a) (r*b) (r*c) := by
  simpa only [mul_zero, zero_mul, zero_add] using (const r).mul hf

theorem exp_linear (r : ℝ) :
    Jet (fun t ↦ exp (r*t)) 1 r (r^2) := by
  have hd (x : ℝ) : HasDerivAt (fun t ↦ exp (r*t)) (exp (r*x) * r) x := by
    simpa using ((hasDerivAt_id' x).const_mul r).exp
  refine ⟨by simp, fun t ↦ exp (r*t) * r, Eventually.of_forall hd, by simp, ?_⟩
  simpa [sq] using (hd 0).mul_const r

theorem sinh (hf : Jet f a b c) :
    Jet (fun t ↦ Real.sinh (f t)) (Real.sinh a) (Real.cosh a*b)
      (Real.sinh a*b^2 + Real.cosh a*c) := by
  obtain ⟨rfl,d,hd,rfl,hc⟩ := hf
  refine ⟨rfl, fun t ↦ Real.cosh (f t) * d t, ?_, rfl, ?_⟩
  · filter_upwards [hd] with x hx using hx.sinh
  · convert hd.self_of_nhds.cosh.mul hc using 1
    ring

theorem cosh (hf : Jet f a b c) :
    Jet (fun t ↦ Real.cosh (f t)) (Real.cosh a) (Real.sinh a*b)
      (Real.cosh a*b^2 + Real.sinh a*c) := by
  obtain ⟨rfl,d,hd,rfl,hc⟩ := hf
  refine ⟨rfl, fun t ↦ Real.sinh (f t) * d t, ?_, rfl, ?_⟩
  · filter_upwards [hd] with x hx using hx.cosh
  · convert hd.self_of_nhds.sinh.mul hc using 1
    ring

/-- Only the outer first derivative contributes at a stationary inner point. -/
theorem stationary (hf : Jet f a 0 c) {d : ℝ → ℝ}
    (hg : ∀ᶠ x in 𝓝 a, HasDerivAt g (d x) x) (hd : DifferentiableAt ℝ d a) :
    Jet (fun t ↦ g (f t)) (g a) 0 (d a*c) := by
  obtain ⟨rfl,e,he,h0,hc⟩ := hf
  have ht := he.self_of_nhds.continuousAt
  refine ⟨rfl, fun t ↦ d (f t) * e t, ?_, by simp [h0], ?_⟩
  · filter_upwards [he,ht.eventually hg] with x hx hy using hy.comp x hx
  · simpa [h0] using! ((hd.hasDerivAt.comp 0 he.self_of_nhds).mul hc)

theorem sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ} {A B C : ι → ℝ}
    (h : ∀ i ∈ s, Jet (F i) (A i) (B i) (C i)) :
    Jet (fun t ↦ ∑ i ∈ s, F i t) (∑ i ∈ s, A i) (∑ i ∈ s, B i) (∑ i ∈ s, C i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj ↦ h j (by simp [hj]))

/-- Logarithmic derivatives add under products, recorded without division. -/
theorem prod {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ} {A B C : ι → ℝ}
    (h : ∀ i ∈ s, Jet (F i) (A i) (A i * B i) (A i * (B i ^ 2 + C i))) :
    Jet (fun t ↦ ∏ i ∈ s, F i t) (∏ i ∈ s, A i)
      ((∏ i ∈ s, A i) * ∑ i ∈ s, B i)
      ((∏ i ∈ s, A i) * ((∑ i ∈ s, B i) ^ 2 + ∑ i ∈ s, C i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 1
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    convert (h i (by simp)).mul (ih fun j hj ↦ h j (by simp [hj])) using 1 <;> ring

theorem pow (hf : Jet f a (a * b) (a * (b ^ 2 + c))) (n : ℕ) :
    Jet (fun t ↦ f t ^ n) (a ^ n) (a ^ n * (n*b)) (a ^ n * ((n*b)^2+n*c)) := by
  simpa using prod (Finset.range n) (F := fun _ ↦ f) (A := fun _ ↦ a)
    (B := fun _ ↦ b) (C := fun _ ↦ c) (fun _ _ ↦ hf)

end Jet

end TNLean.PEPS.ColouredCurrent.Anisotropic
