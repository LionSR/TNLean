/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.OperatorGroup.ReflectionJunction
public import TNLean.MPS.FundamentalTheorem.OperatorGroup.AssociatorComap
public import TNLean.MPS.FundamentalTheorem.OperatorGroup.AssociatorCohomology
public import QICLean.Algebra.Cohomology.ScalarThreeCocycleCyclicInvariant
import QICLean.Algebra.Cohomology.ScalarThreeCocycle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Abel

/-!
# Detecting the full anomaly of shifts and reflections

For a group with a shift subgroup and a single coset of reflections,
an MPO anomaly class is determined by the shift anomaly and the order
two cyclic invariant at each reflection. The proof gauges the difference
of the two associators to zero when its first entry is a shift. The
remaining first entry gives the junction multiplier treated by
`ReflectionJunction`. This is the reflection test of TNLean #11725.
-/

@[expose] public section

namespace MPOTensor.GroupFamily.IsReflectionCoset

open scoped ScalarCohomology

variable {G U : Type} [Group G] [AddCommGroup U] {A : Subgroup G}

/- In the proof use additive coordinates on the scalar group. -/
private def gauge (b : G → G → U) (x y z : G) : U :=
  b y z - b (x * y) z + b x (y * z) - b x y

private def Pentagon (w : G → G → G → U) : Prop :=
  ∀ x y z t, w (x * y) z t + w x y (z * t) = w x y z + w x (y * z) t + w y z t

private theorem regauge {w : G → G → G → U} (pent : Pentagon w) (b : G → G → U) :
    Pentagon (w - gauge b) := by
  intro x y z t
  simp only [Pi.sub_apply, gauge, mul_assoc]
  rw [eq_sub_of_add_eq (pent x y z t)]
  abel

private def Trivial (w : G → G → G → U) := ∃ b : G → G → U, w = gauge b

private theorem Trivial.undo {w : G → G → G → U} (b : G → G → U)
    (h : Trivial (w - gauge b)) : Trivial w := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a + b, ?_⟩
  rw [sub_eq_iff_eq_add.mp ha]
  funext x y z
  simp only [Pi.add_apply, gauge]
  abel

variable {w : G → G → G → U} (d : IsReflectionCoset A) {r : G} (hr : r ∉ A)

private theorem invariant {x : G} (hx : x * x = 1) (b : G → G → U) :
    (w - gauge b) x 1 x + (w - gauge b) x x x = w x 1 x + w x x x := by
  simp only [Pi.sub_apply, gauge, mul_one, one_mul, hx]
  abel

include d hr

private theorem of_shift_first [IsDivisibleBy U ℕ] (pent : Pentagon w)
    (shift : ∀ x ∈ A, ∀ y z, w x y z = 0)
    (test : ∀ x ∉ A, w x 1 x + w x x x = 0) : Trivial w := by
  classical
  let f (x y : G) := w r x y
  have parity (x y z : G) : w x y z = if x ∈ A then 0 else f y z := by
    by_cases hx : x ∈ A
    · rw [ite_eq_left hx, shift x hx]
    rw [ite_eq_right hx]
    have h := pent (x * r) r y z
    simpa only [mul_assoc, d.square hr, mul_one, shift _ (d.product hx hr), add_zero,
      zero_add] using h
  have twist (x y z : G) : f x y + f (x * y) z =
      (if x ∈ A then f y z else -f y z) + f x (y * z) := by
    have h := pent r x y z
    rw [parity (r * x), parity x] at h
    change _ + f x (y * z) = f x y + f (x * y) z + _ at h
    by_cases hx : x ∈ A
    · rw [ite_eq_right ((A.mul_mem_cancel_right hx).not.mpr hr), ite_eq_left hx, add_zero] at h
      rw [ite_eq_left hx, h]
    rw [ite_eq_left (d.product hr hx), ite_eq_right hx, zero_add] at h
    rw [ite_eq_right hx, h]
    abel
  let c := f 1 1
  let m (x y : G) := f x y - if x ∈ A then c else -c
  have junction : Junction A m := by
    refine ⟨d, ?_, ?_, ?_, ?_⟩
    · intro y
      have h := twist 1 1 y
      rw [one_mul, one_mul, ite_eq_left A.one_mem, add_left_inj] at h
      simp only [m, ite_eq_left A.one_mem, c, h, sub_self]
    · intro x
      have h := twist x 1 1
      rw [mul_one, one_mul, add_left_inj] at h
      exact sub_eq_zero.mpr h
    · intro x y z
      unfold m
      rw [eq_sub_of_add_eq (twist x y z)]
      by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
      · simp only [hx, hy, A.mul_mem hx hy, ite_true]
        abel
      · simp only [hx, hy, A.mul_mem_cancel_left hx, ite_true, ite_false]
        abel
      · simp only [hx, hy, A.mul_mem_cancel_right hy, ite_true, ite_false]
        abel
      · simp only [hx, hy, d.product hx hy, ite_true, ite_false]
        abel
    · intro x hx
      have h := test x hx
      rw [parity x, parity x, ite_eq_right hx, ite_eq_right hx] at h
      have u := twist 1 1 x
      rw [one_mul, one_mul, ite_eq_left A.one_mem, add_left_inj] at u
      simpa only [m, ite_eq_right hx, c, u, sub_neg_eq_add, add_comm] using h
  obtain ⟨k, hk⟩ := junction.exists_rephasing hr
  let b (x y : G) := if x ∈ A then 0 else -(k y + c)
  refine ⟨b, ?_⟩
  funext x y z
  have h : f y z = k y + (if y ∈ A then k z else -k z) - k (y * z) +
      (if y ∈ A then c else -c) := sub_eq_iff_eq_add.mp (hk y z)
  rw [parity x, h]
  by_cases hx : x ∈ A
  · simp only [gauge, b, hx, A.mul_mem_cancel_left hx, ite_true, sub_self, add_zero]
  by_cases hy : y ∈ A
  · simp only [gauge, b, hx, hy, A.mul_mem_cancel_right hy, ite_true, ite_false]
    abel
  simp only [gauge, b, hx, hy, d.product hx hy, ite_true, ite_false]
  abel

private theorem of_two_shifts [IsDivisibleBy U ℕ] (pent : Pentagon w)
    (shift : ∀ x ∈ A, ∀ y ∈ A, ∀ z, w x y z = 0)
    (test : ∀ x ∉ A, w x 1 x + w x x x = 0) : Trivial w := by
  classical
  let b (x y : G) := if x ∈ A then 0 else -w (x * r) r y
  have one (y z : G) : w 1 y z = 0 := by
    have h := pent 1 1 y z
    simpa only [one_mul, shift _ A.one_mem _ A.one_mem, add_zero, zero_add, left_eq_add]
      using h
  have two (x : G) (hx : x ∈ A) (y : G) (hy : y ∈ A) (z : G) :
      (w - gauge b) x y z = 0 := by
    simp only [Pi.sub_apply, gauge, b, hx, hy, A.mul_mem hx hy, ite_true, shift _ hx _ hy,
      sub_zero, add_zero]
  have first (x : G) (hx : x ∈ A) (z : G) : (w - gauge b) x r z = 0 := by
    simp [gauge, b, hx, A.mul_mem_cancel_left hx, hr, mul_assoc, d.square hr, one]
  refine Trivial.undo b (of_shift_first d hr (regauge pent b) ?_ ?_)
  · intro x hx y z
    by_cases hy : y ∈ A
    · exact two x hx y hy z
    have hm := d.product hy hr
    have h := regauge pent b x (y * r) r z
    rw [first _ (A.mul_mem hx hm), two _ hx _ hm, two _ hx _ hm, first _ hm,
      mul_assoc y, d.square hr, mul_one, zero_add, zero_add, add_zero] at h
    exact h.symm
  · exact fun x hx ↦ (invariant (d.square hx) b).trans (test x hx)

private theorem of_shifts [IsDivisibleBy U ℕ] (pent : Pentagon w)
    (shift : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, w x y z = 0)
    (test : ∀ x ∉ A, w x 1 x + w x x x = 0) : Trivial w := by
  classical
  let b (x y : G) := if y ∈ A then 0 else w x (y * r) r
  refine Trivial.undo b (of_two_shifts d hr (regauge pent b) ?_ ?_)
  · intro x hx y hy z
    by_cases hz : z ∈ A
    · simp [gauge, b, hy, hz, A.mul_mem hy hz, shift _ hx _ hy _ hz]
    have hm := d.product hz hr
    have h := pent x y (z * r) r
    rw [shift _ hx _ hy _ hm, mul_assoc z, d.square hr, mul_one, zero_add] at h
    simp only [Pi.sub_apply, gauge, b, A.mul_mem_cancel_left hy, hy, hz, ite_false, ite_true,
      sub_zero, mul_assoc y z r]
    rw [eq_sub_of_add_eq' h]
    abel
  · exact fun x hx ↦ (invariant (d.square hx) b).trans (test x hx)

omit d hr

private theorem scalarDivisible : IsDivisibleBy (Additive ℂˣ) ℕ where
  exists_div a n hn := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (a.toMul : ℂ) (Nat.pos_of_ne_zero hn)
    have nz : z ≠ 0 := fun h ↦ a.toMul.ne_zero (by rw [← hz, h, zero_pow hn])
    refine ⟨.ofMul (Units.mk0 z nz), Additive.toMul.injective ?_⟩
    exact Units.ext hz

include d in
private theorem trivial_of_tests {ω : G × G × G → ℂˣ}
    (pent : groupCohomology.IsMulCocycle₃ ω)
    (shift : groupCohomology.IsMulCoboundary₃
      (ω ∘ Prod.map A.subtype (Prod.map A.subtype A.subtype)))
    (test : ∀ x ∉ A, ScalarCohomology.cyclicInvariant ω x 2 = 1) :
    groupCohomology.IsMulCoboundary₃ ω := by
  classical
  let _ := scalarDivisible
  let w (x y z : G) := Additive.ofMul (ω (x, y, z))
  have pent' : Pentagon w := fun x y z t ↦ congrArg Additive.ofMul
    ((ScalarCohomology.isMulCocycle₃_iff _).mp pent x y z t)
  obtain ⟨l, hl⟩ := shift
  let e (x : G) : A := if h : x ∈ A then ⟨x, h⟩ else 1
  let b (x y : G) := Additive.ofMul (l (e x, e y))
  have shift' (x : G) (hx : x ∈ A) (y : G) (hy : y ∈ A) (z : G) (hz : z ∈ A) :
      (w - gauge b) x y z = 0 := by
    simp only [Pi.sub_apply, gauge, b, e, dite_eq_left hx, dite_eq_left hy, dite_eq_left hz,
      dite_eq_left (A.mul_mem hx hy), dite_eq_left (A.mul_mem hy hz), sub_eq_zero]
    exact congrArg Additive.ofMul (hl ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩).symm
  have total : Trivial w := by
    by_cases all : ∀ x, x ∈ A
    · exact ⟨b, funext fun x ↦ funext fun y ↦ funext fun z ↦
        sub_eq_zero.mp (shift' x (all x) y (all y) z (all z))⟩
    push Not at all
    obtain ⟨r, hr⟩ := all
    refine Trivial.undo b (of_shifts d hr (regauge pent' b) shift' ?_)
    intro x hx
    rw [invariant (d.square hx) b]
    exact congrArg Additive.ofMul
      ((ScalarCohomology.cyclicInvariant_two ω x).symm.trans (test x hx))
  obtain ⟨t, ht⟩ := total
  refine ⟨fun p ↦ (t p.1 p.2).toMul, fun x y z ↦ ?_⟩
  exact congrArg Additive.toMul (congrFun (congrFun (congrFun ht.symm x) y) z)

include d in
/-- Detection of the anomaly class by restriction to the shifts and
the order-two cyclic invariant at every reflection. Comparison is up to
one global change of the pairwise fusion gauges. -/
theorem isMulCoboundary₃_div_iff {ω η : G × G × G → ℂˣ}
    (hw : groupCohomology.IsMulCocycle₃ ω) (he : groupCohomology.IsMulCocycle₃ η) :
    groupCohomology.IsMulCoboundary₃ (ω / η) ↔
    groupCohomology.IsMulCoboundary₃
      ((ω / η) ∘ Prod.map A.subtype (Prod.map A.subtype A.subtype)) ∧
    ∀ x ∉ A, ScalarCohomology.cyclicInvariant ω x 2 =
      ScalarCohomology.cyclicInvariant η x 2 := by
  constructor
  · exact fun h ↦ ⟨ScalarCohomology.isMulCoboundary₃_comap h A.subtype,
      fun x hx ↦ ScalarCohomology.cyclicInvariant_eq_of_isMulCoboundary₃_div h
        (by rw [sq, d.square hx])⟩
  rintro ⟨shift, test⟩
  have hd : groupCohomology.IsMulCocycle₃ (ω / η) := by
    rw [div_eq_mul_inv]
    exact ScalarCohomology.isMulCocycle₃_mul hw (ScalarCohomology.isMulCocycle₃_inv he)
  refine trivial_of_tests d hd shift fun x hx ↦ ?_
  simpa only [ScalarCohomology.cyclicInvariant, Pi.div_apply, Finset.prod_div_distrib,
    div_eq_one] using test x hx

include d in
/-- For two normal representations by MPOs, their anomalies agree exactly
when their restrictions to the shifts agree and all reflection phases
agree. The alphabets and bond dimensions can be different. -/
theorem anomalyClass_eq_iff {α β : Type*} [Fintype α] [Fintype β]
    {F : GroupFamily G α} {K : GroupFamily G β} (hF : F.IsNormalRepresentation)
    (hK : K.IsNormalRepresentation) (f : F.FusionData) (k : K.FusionData) :
    hF.anomalyClass = hK.anomalyClass ↔
    (hF.comap A.subtype).anomalyClass = (hK.comap A.subtype).anomalyClass ∧
    ∀ x ∉ A, ScalarCohomology.cyclicInvariant f.omega x 2 =
      ScalarCohomology.cyclicInvariant k.omega x 2 := by
  rw [← FusionData.H3π_omega hF f, ← FusionData.H3π_omega hK k,
    ScalarCohomology.H3π_eq_iff_isMulCoboundary₃_div,
    d.isMulCoboundary₃_div_iff (f.isMulCocycle₃_omega hF) (k.isMulCocycle₃_omega hK),
    ← FusionData.H3π_omega (hF.comap A.subtype) (f.comap A.subtype),
    ← FusionData.H3π_omega (hK.comap A.subtype) (k.comap A.subtype),
    ScalarCohomology.H3π_eq_iff_isMulCoboundary₃_div,
    f.omega_comap A.subtype hF, k.omega_comap A.subtype hK]
  rfl

end MPOTensor.GroupFamily.IsReflectionCoset
