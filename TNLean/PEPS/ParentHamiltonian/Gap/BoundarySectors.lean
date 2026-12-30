/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Gap.BoundaryAveraging
public import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
public import Mathlib.RingTheory.Artinian.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.Jacobson.Ideal

/-!
# A semisimple algebra for robust PEPS separators

For finite complex matrices, linear averaging with factors in `C` and
image in `B` is equivalent to finding a completely reducible algebra in
`C` whose whole commutant is in `B`. We can require that this algebra
surjects onto `C` modulo the trace radical.

The issue is simultaneous compatibility. A splitting of `C` by itself
would give no control on the commutant. The proof compresses along a
single invariant subspace at a time, then lifts through a square-zero
ideal by a change of basis belonging to `B`.
-/

@[expose] public section

noncomputable section

open Finset Module

namespace TNLean.PEPS.Overlap.Robust

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
    {C B S : Subalgebra ℂ (End ℂ V)}

/-- Operators commuting with a given algebra. -/
abbrev commutant (C : Subalgebra ℂ (End ℂ V)) :=
  Subalgebra.centralizer ℂ (C : Set (End ℂ V))

/-- The elementary average fixes the commutant pointwise. -/
theorem HasAverage.commutant_le (h : HasAverage C B) : commutant C ≤ B := by
  obtain ⟨_, a, b, ha, _, he, hx⟩ := h
  intro x hx'
  have hw (i) : a i * x = x * a i := hx' _ (ha i)
  simpa only [hw, mul_assoc, ← Finset.mul_sum, he, mul_one] using hx x

/-- Averaging a projection onto an invariant space gives one in the
target algebra, with no assumption on the adjoints. -/
theorem HasAverage.project (h : HasAverage C B) (X : Submodule ℂ V)
    (hX : ∀ a ∈ C, ∀ v ∈ X, a v ∈ X) :
    ∃ p ∈ B, (∀ v, p v ∈ X) ∧ ∀ v ∈ X, p v = v := by
  obtain ⟨_, a, b, ha, hb, he, hx⟩ := h
  obtain ⟨Y, hy⟩ := X.exists_isCompl
  refine ⟨_, hx (X.projection Y hy), fun v ↦ ?_, fun v hv ↦ ?_⟩
  · rw [LinearMap.sum_apply]
    exact X.sum_mem fun i _ ↦ hX _ (ha i) _ (Submodule.projection_apply_mem hy _)
  · have h' := LinearMap.congr_fun he v
    rw [LinearMap.sum_apply, one_apply_eq_self] at h'
    rw [LinearMap.sum_apply]
    refine (sum_congr rfl fun i _ ↦ ?_).trans h'
    simp only [mul_apply_eq_comp, Submodule.projection_apply_of_mem_left hy (hX _ (hb i) _ hv)]

/-- A sector algebra with a separability element. It covers the source
modulo the trace radical, and its commutant lies in the target. -/
structure Sectors (C B S : Subalgebra ℂ (End ℂ V)) : Prop where
  /-- Every sector operator belongs to the source. -/
  le : S ≤ C
  /-- Every intertwiner belongs to the target. -/
  dual : commutant S ≤ B
  /-- An elementary projection onto the commutant. -/
  split : HasAverage S (commutant S)
  /-- The diagonal represents every source operator modulo the trace radical. -/
  covers : ∀ x ∈ C, ∃ y ∈ S, x - y ∈ polar C.toSubmodule

theorem Sectors.hasAverage (h : Sectors C B S) : HasAverage C B := by
  obtain ⟨n, a, b, ha, hb, he, hx⟩ := h.split
  exact ⟨n, a, b, fun i ↦ h.le (ha i), fun i ↦ h.le (hb i), he, fun x ↦ h.dual (hx x)⟩

variable [FiniteDimensional ℂ V]

private lemma sectors_of_disjoint (h : HasAverage C B)
    (hd : Disjoint C.toSubmodule (polar C.toSubmodule)) : Sectors C B C := by
  let A := C.toSubmodule
  let N := polar A
  have hc : IsCompl A N := by
    refine ⟨hd, codisjoint_iff.mpr ?_⟩
    refine eq_top_iff.mpr fun x _ ↦ ?_
    by_contra hn
    obtain ⟨f, hf, hk⟩ := Submodule.exists_le_ker_of_notMem hn
    obtain ⟨y, rfl⟩ := tracePair_surjective f
    have hy : y ∈ N := fun z hz ↦ hk (Submodule.mem_sup_left hz)
    have hy' : y ∈ A := by
      rw [← polar_polar A]
      exact fun z hz ↦ hk (Submodule.mem_sup_right hz)
    have he := Submodule.disjoint_def.mp hd y hy' hy
    exact hf (by change LinearMap.trace ℂ _ (y * x) = 0; rw [he, zero_mul, map_zero])
  let T := A.projection N hc
  have ht (x) : T x ∈ A := Submodule.projection_apply_mem hc x
  have hmul (a) (ha : a ∈ C) (x) : T (a * x) = a * T x := by
    have h1 : T (a * x) - a * T x ∈ A :=
      A.sub_mem (ht _) (C.mul_mem ha (ht _))
    have h2 := N.sub_mem (polar.mul_left C (Submodule.sub_projection_mem hc x) ha)
      (Submodule.sub_projection_mem hc (a * x))
    rw [mul_sub, sub_sub_sub_cancel_left] at h2
    exact sub_eq_zero.mp (Submodule.disjoint_def.mp hd _ h1 h2)
  have hl : TraceLift C (commutant C) T := by
    refine ⟨ht, fun _ hx ↦ Submodule.projection_apply_of_mem_right hc hx,
      fun x hx ↦ ?_, fun f w a ha ↦ ?_⟩
    · rw [show T x = x from Submodule.projection_apply_of_mem_left hc hx, sub_self]
      exact N.zero_mem
    · ext1 v
      have he : a * f.smulRight v = f.smulRight (a v) := by
        ext1 y
        simp only [mul_apply_eq_comp, LinearMap.smulRight_apply, map_smul]
      change (a * T (f.smulRight v)) w = T (f.smulRight (a v)) w
      rw [← hmul a ha, he]
  exact ⟨le_rfl, h.commutant_le, hl.hasAverage, fun x hx ↦
    ⟨x, hx, by rw [sub_self]; exact N.zero_mem⟩⟩

private lemma one_sub_inverse {x : End ℂ V} (hx : x ∈ C)
    (hr : x ∈ polar C.toSubmodule) : ∃ z ∈ C, z * (1 - x) = 1 := by
  have ht (e) (he : e ∈ C) (hi : IsIdempotentElem e)
      (hz : LinearMap.trace ℂ V (e * (1 - x)) = 0) : e = 0 := by
    rw [mul_sub, mul_one, map_sub, LinearMap.trace_mul_comm ℂ e x, hr _ he, sub_zero] at hz
    exact LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero hi hz
  obtain ⟨z, hz', hz⟩ := inverse_of_trace C _ (C.sub_mem C.one_mem hx) ht
  exact ⟨z, hz', mul_eq_one_comm.mp hz⟩

/-- For a finite complex matrix algebra the Jacobson radical is the kernel
of the trace pairing in the given faithful representation. -/
theorem mem_jacobson_iff_trace {x : C} :
    x ∈ Ring.jacobson C ↔ x.val ∈ polar C.toSubmodule := by
  let := IsArtinianRing.of_finite ℂ C
  constructor
  · intro hx y hy
    let b : C := ⟨y, hy⟩
    obtain ⟨n, hn⟩ := IsSemiprimaryRing.isNilpotent (R := C)
    have hn' : IsNilpotent (x * b) := by
      refine ⟨n, ?_⟩
      have h := Ideal.pow_mem_pow ((Ring.jacobson C).mul_mem_right b hx) n
      rw [hn] at h
      exact Ideal.mem_bot.mp h
    exact (LinearMap.isNilpotent_trace_of_isNilpotent (hn'.map C.val)).eq_zero
  · intro hx
    rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
    intro y
    obtain ⟨z, hz, he⟩ := one_sub_inverse (C.neg_mem (C.mul_mem y.property x.property))
      ((polar C.toSubmodule).neg_mem (polar.mul_left C hx y.property))
    refine ⟨⟨z, hz⟩, Ideal.mem_bot.mpr (sub_eq_zero.mpr (Subtype.ext ?_))⟩
    change z * y.val * x.val + z = 1
    rwa [sub_neg_eq_add, mul_add, mul_one, add_comm, ← mul_assoc] at he

/-- In particular, semisimplicity is a nondegeneracy test. -/
theorem semisimple_iff_trace :
    IsSemisimpleRing C ↔ Disjoint C.toSubmodule (polar C.toSubmodule) := by
  let := IsArtinianRing.of_finite ℂ C
  rw [IsArtinianRing.isSemisimpleRing_iff_jacobson, Submodule.disjoint_def]
  constructor
  · intro h x hx hr
    have hh := (mem_jacobson_iff_trace (x := (⟨x, hx⟩ : C))).mpr hr
    rw [h, Ideal.mem_bot] at hh
    exact congrArg Subtype.val hh
  · intro h
    refine eq_bot_iff.mpr fun x hx ↦ Ideal.mem_bot.mpr (Subtype.ext ?_)
    exact h x.val x.property (mem_jacobson_iff_trace.mp hx)

private lemma radical_no_fixed {x : End ℂ V} (hx : x ∈ C)
    (hr : x ∈ polar C.toSubmodule) (v : V) (hv : x v = v) : v = 0 := by
  obtain ⟨z, _, hz⟩ := one_sub_inverse hx hr
  have h := LinearMap.congr_fun hz v
  simpa only [mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self, hv, sub_self,
    map_zero] using h.symm

/-- The sector algebra has nondegenerate trace pairing. In particular its
map to the source modulo the trace radical is also injective. -/
theorem Sectors.disjoint (h : Sectors C B S) :
    Disjoint S.toSubmodule (polar S.toSubmodule) := by
  apply Submodule.disjoint_def.mpr
  intro x hx hr
  ext1 v
  let X := S.toSubmodule.map (LinearMap.applyₗ (R := ℂ) (x v))
  have hi (a) (ha : a ∈ S) (w) (hw : w ∈ X) : a w ∈ X := by
    obtain ⟨b, hb, rfl⟩ := hw
    exact ⟨a * b, S.mul_mem ha hb, rfl⟩
  obtain ⟨p, hp, hp', he⟩ := h.split.project X hi
  obtain ⟨a, ha, hax⟩ := hp' v
  change a (x v) = p v at hax
  have hxa : x * a ∈ polar S.toSubmodule := fun b hb ↦ by
    rw [mul_assoc]
    exact hr _ (S.mul_mem ha hb)
  refine radical_no_fixed (S.mul_mem hx ha) hxa _ ?_
  rw [mul_apply_eq_comp, hax, ← mul_apply_eq_comp, hp _ hx, mul_apply_eq_comp]
  exact he _ ⟨1, S.one_mem, rfl⟩

private lemma square_zero (hd : ¬Disjoint C.toSubmodule (polar C.toSubmodule)) :
    ∃ x ∈ C, x ≠ 0 ∧ ∀ a ∈ C, x * a * x = 0 := by
  classical
  let I := fun x ↦ C.toSubmodule.map (LinearMap.mulRight ℂ x)
  have hex : ∃ n : ℕ, ∃ x ∈ C, x ∈ polar C.toSubmodule ∧ x ≠ 0 ∧ finrank ℂ (I x) = n := by
    rw [Submodule.disjoint_def] at hd
    push Not at hd
    obtain ⟨x, hx, hr, hn⟩ := hd
    exact ⟨_, x, hx, hr, hn, rfl⟩
  obtain ⟨x, hx, hr, hn, he⟩ := Nat.find_spec hex
  refine ⟨x, hx, hn, fun a ha ↦ ?_⟩
  by_contra hz
  have hxa := C.mul_mem hx ha
  have hle : I (x * a * x) ≤ I x := by
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨b * (x * a), C.mul_mem hb hxa, mul_assoc _ _ _⟩
  have heq := Submodule.eq_of_le_of_finrank_le hle (by
    rw [he]
    exact Nat.find_min' hex ⟨_, C.mul_mem hxa hx, polar.mul_left C hr hxa, hz, rfl⟩)
  have hx' : x ∈ I (x * a * x) := heq.symm ▸ (show x ∈ I x from ⟨1, C.one_mem, one_mul _⟩)
  obtain ⟨b, hb, hb'⟩ := hx'
  change b * (x * a * x) = x at hb'
  rw [← mul_assoc] at hb'
  have hr' : x * a ∈ polar C.toSubmodule := fun z h ↦ by
    rw [mul_assoc]
    exact hr _ (C.mul_mem ha h)
  apply hn
  ext1 v
  exact radical_no_fixed (C.mul_mem hb hxa) (polar.mul_left C hr' hb) _
    (LinearMap.congr_fun hb' v)

private lemma entries_expand (T : End ℂ (End ℂ V)) (X : End ℂ V) :
    let u := finBasis ℂ V
    T X = ∑ i, ∑ j, entry T (u.coord i) (u j) * X * (u.coord j).smulRight (u i) := by
  let u := finBasis ℂ V
  have h : X = ∑ i, (u.coord i).smulRight (X (u i)) := by
    ext1 w
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, Basis.coord_apply, ← map_smul,
      ← map_sum, Basis.sum_repr]
  dsimp only
  conv_lhs => rw [h, map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  ext1 v
  rw [LinearMap.sum_apply]
  simp only [mul_apply_eq_comp, LinearMap.smulRight_apply, map_smul]
  change _ = ∑ j, u.repr v j • T ((u.coord i).smulRight (X (u i))) (u j)
  simp only [← map_smul, ← map_sum, Basis.sum_repr]

private lemma transfer {n : ℕ} (e f : Fin n → End ℂ V)
    (T : End ℂ (End ℂ V)) (d : End ℂ V) :
    let u := finBasis ℂ V
    ∑ k, T (d * e k) * f k = ∑ i, ∑ j, entry T (u.coord i) (u j) * d *
      (∑ k, e k * (u.coord j).smulRight (u i) * f k) := by
  dsimp only
  simp only [entries_expand T, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ sum_comm

private lemma interpolate {n : ℕ} (e f : Fin n → End ℂ V)
    (h : ∀ x : End ℂ V, ∑ i, e i * x * f i ∈ commutant S)
    (hs : commutant S ≤ B) {T : End ℂ (End ℂ V)} (ht : HasEntries B T) :
    (∑ i, T (e i) * f i) ∈ B ∧
    ∀ d ∈ S, ∑ i, T (d * e i) * f i = (∑ i, T (e i) * f i) * d := by
  have he := transfer e f T 1
  simp only [one_mul, mul_one] at he
  rw [he]
  refine ⟨B.sum_mem fun i _ ↦ B.sum_mem fun j _ ↦ B.mul_mem (ht _ _) (hs (h _)),
    fun d hd ↦ ?_⟩
  rw [transfer e f T d, Finset.sum_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  exact sum_congr rfl fun j _ ↦ by rw [mul_assoc, mul_assoc, h _ d hd]

section

omit [FiniteDimensional ℂ V]

private structure Cut (C : Subalgebra ℂ (End ℂ V)) where
  p : End ℂ V
  idem : p * p = p
  upper : ∀ a ∈ C, p * a * p = a * p

namespace Cut

variable {x y : End ℂ V}

private def diag (K : Cut C) : End ℂ (End ℂ V) :=
  LinearMap.id - (LinearMap.mulRight ℂ (1 - K.p)).comp (LinearMap.mulLeft ℂ K.p)

private theorem diag_apply (K : Cut C) (x) : K.diag x = x - K.p * x * (1 - K.p) := rfl

private lemma off (K : Cut C) {x} (hx : K.diag x = 0) : K.p * x = x ∧ x * K.p = 0 := by
  have h : x = K.p * x * (1 - K.p) := sub_eq_zero.mp hx
  constructor
  · conv_lhs => rw [h]
    rw [← mul_assoc, ← mul_assoc, K.idem, ← h]
  · conv_lhs => rw [h]
    rw [mul_assoc, sub_mul, one_mul, K.idem, sub_self, mul_zero]

private lemma off_mul (K : Cut C) (hx : K.diag x = 0) (hy : K.diag y = 0) : x * y = 0 := by
  conv_rhs => rw [← zero_mul y, ← (K.off hx).2]
  rw [mul_assoc, (K.off hy).1]

private lemma diag_one (K : Cut C) : K.diag 1 = 1 := by
  rw [diag_apply, mul_one, mul_sub, mul_one, K.idem, sub_self, sub_zero]

private lemma freeze (K : Cut C) (h : K.p * x = x * K.p) : K.diag x = x := by
  rw [diag_apply, h, mul_assoc, mul_sub, mul_one, K.idem, sub_self, mul_zero, sub_zero]

private lemma commute_diag (K : Cut C) (hx : K.p * x * K.p = x * K.p) :
    K.p * K.diag x = K.diag x * K.p := by
  rw [diag_apply, mul_sub, ← mul_assoc, ← mul_assoc, K.idem, sub_mul, mul_assoc (K.p * x),
    sub_mul, one_mul, K.idem, sub_self, mul_zero, sub_zero, mul_sub, mul_one, hx, sub_sub_cancel]

private lemma diag_mul (K : Cut C) (hx : K.p * x * K.p = x * K.p) (hy : K.p * y * K.p = y * K.p) :
    K.diag (x * y) = K.diag x * K.diag y := by
  have h : x * y - K.diag x * K.diag y ∈ K.diag.ker := by
    have ha : x - K.diag x ∈ K.diag.ker := by
      rw [LinearMap.mem_ker, map_sub, K.freeze (K.commute_diag hx), sub_self]
    have hb : y - K.diag y ∈ K.diag.ker := by
      rw [LinearMap.mem_ker, map_sub, K.freeze (K.commute_diag hy), sub_self]
    have ha' := K.off (LinearMap.mem_ker.mp ha)
    have hb' := K.off (LinearMap.mem_ker.mp hb)
    have h₁ : (x - K.diag x) * y ∈ K.diag.ker := by
      have h : (x - K.diag x) * (y * K.p) = 0 := by
        rw [← hy, ← mul_assoc, ← mul_assoc, ha'.2, zero_mul, zero_mul]
      rw [LinearMap.mem_ker, diag_apply, ← mul_assoc, ha'.1, mul_sub, mul_one, mul_assoc, h,
        sub_zero, sub_self]
    have h₂ : K.diag x * (y - K.diag y) ∈ K.diag.ker := by
      rw [LinearMap.mem_ker, diag_apply, ← mul_assoc, K.commute_diag hx,
        mul_assoc (K.diag x) K.p, hb'.1,
        mul_sub _ 1 K.p, mul_one, mul_assoc, hb'.2, mul_zero, sub_zero, sub_self]
    simpa only [sub_mul, mul_sub, sub_add_sub_cancel] using K.diag.ker.add_mem h₁ h₂
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at h
  exact h.trans (K.freeze (by
    rw [← mul_assoc, K.commute_diag hx, mul_assoc, K.commute_diag hy, ← mul_assoc]))

private def shrink (K : Cut C) : C →ₐ[ℂ] End ℂ V :=
  AlgHom.ofLinearMap (K.diag.comp C.val.toLinearMap) K.diag_one
    fun a b ↦ K.diag_mul (K.upper _ a.property) (K.upper _ b.property)

private lemma on_image (K : Cut C) {d} (hd : d ∈ K.shrink.range) : K.p * d = d * K.p := by
  obtain ⟨x, rfl⟩ := hd
  exact K.commute_diag (K.upper _ x.property)

private lemma upper_image (K : Cut C) {d} (hd : d ∈ K.shrink.range) :
    K.p * d * K.p = d * K.p := by
  rw [K.on_image hd, mul_assoc, K.idem]

private lemma trace_diag (K : Cut C) (x) :
    LinearMap.trace ℂ V (K.diag x) = LinearMap.trace ℂ V x := by
  rw [diag_apply, map_sub, LinearMap.trace_mul_comm ℂ _ (1 - K.p), ← mul_assoc, sub_mul,
    one_mul, K.idem, sub_self, zero_mul, map_zero, sub_zero]

private lemma average (K : Cut C) (hp : K.p ∈ B) (h : HasAverage C B) :
    HasAverage K.shrink.range B := by
  obtain ⟨n, a, b, ha, hb, he, hx⟩ := h
  let q := (1 : End ℂ V) - K.p
  have hq : q ∈ B := B.sub_mem B.one_mem hp
  refine ⟨n, K.diag ∘ a, K.diag ∘ b, fun i ↦ ⟨⟨_, ha i⟩, rfl⟩,
    fun i ↦ ⟨⟨_, hb i⟩, rfl⟩, ?_, fun x ↦ ?_⟩
  · rw [← K.diag_one, ← he, map_sum]
    exact sum_congr rfl fun i _ ↦ (K.diag_mul (K.upper _ (ha i)) (K.upper _ (hb i))).symm
  · let Q := fun x ↦ ∑ i, a i * x * b i
    have hf : ∑ i, K.diag (a i) * x * K.diag (b i) =
        (Q x - K.p * Q (q * x)) - (Q (x * K.p) - K.p * Q (q * x * K.p)) * q := by
      simp only [Q, diag_apply, q, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact sum_congr rfl fun i _ ↦ by noncomm_ring
    change ∑ i, K.diag (a i) * x * K.diag (b i) ∈ B
    rw [hf]
    exact B.sub_mem (B.sub_mem (hx _) (B.mul_mem hp (hx _)))
      (B.mul_mem (B.sub_mem (hx _) (B.mul_mem hp (hx _))) hq)

private lemma section_exists (K : Cut C) :
    ∃ Z : End ℂ (End ℂ V), (∀ x, Z x ∈ C) ∧ ∀ d ∈ K.shrink.range, K.diag (Z d) = d := by
  let g := K.shrink.toLinearMap
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective g.rangeRestrict
    g.range_rangeRestrict
  obtain ⟨t, ht⟩ := LinearMap.exists_extend s
  refine ⟨C.val.toLinearMap.comp t, fun x ↦ (t x).property, fun d hd ↦ ?_⟩
  let v : g.range := ⟨d, hd⟩
  have hv : t d = s v := LinearMap.congr_fun ht v
  change g (t d) = d
  rw [hv]
  exact congrArg Subtype.val (LinearMap.congr_fun hs v)

private lemma section_entries (K : Cut C) (h : HasAverage C B) :
    ∃ T : End ℂ (End ℂ V), (∀ x, T x ∈ C) ∧ (∀ d ∈ K.shrink.range, K.diag (T d) = d) ∧
      HasEntries B T := by
  obtain ⟨Z, hz, hs⟩ := K.section_exists
  obtain ⟨n, a, b, ha, hb, he, hx⟩ := h
  let F := Z.comp K.diag
  have hF (y) : F y ∈ C := hz _
  let T := ∑ i, (LinearMap.mulLeft ℂ (a i)).comp (F.comp (LinearMap.mulLeft ℂ (b i)))
  have hT (x) : T x = ∑ i, a i * F (b i * x) := LinearMap.sum_apply _ _ _
  refine ⟨T, fun x ↦ ?_, fun d hd ↦ ?_, fun f w ↦ ?_⟩
  · rw [hT]
    exact C.sum_mem fun i _ ↦ C.mul_mem (ha i) (hz _)
  · have h1 (i) : K.diag (F (b i * d)) = K.diag (b i) * d := by
      have hi : K.diag (b i) ∈ K.shrink.range := ⟨⟨_, hb i⟩, rfl⟩
      rw [show F (b i * d) = Z (K.diag (b i * d)) from rfl,
        K.diag_mul (K.upper _ (hb i)) (K.upper_image hd), K.freeze (K.on_image hd)]
      exact hs _ (K.shrink.range.mul_mem hi hd)
    rw [hT, map_sum]
    calc
      _ = ∑ i, K.diag (a i * b i) * d := sum_congr rfl fun i _ ↦ by
        rw [K.diag_mul (K.upper _ (ha i)) (K.upper _ (hF _)), h1,
          K.diag_mul (K.upper _ (ha i)) (K.upper _ (hb i)), mul_assoc]
      _ = d := by rw [← Finset.sum_mul, ← map_sum, he, K.diag_one, one_mul]
  · have he' : entry T f w = ∑ i, a i * entry F f w * b i := by
      ext1 v
      change T (f.smulRight v) w = _
      rw [hT, LinearMap.sum_apply, LinearMap.sum_apply]
      refine sum_congr rfl fun i _ ↦ ?_
      have hv : b i * f.smulRight v = f.smulRight (b i v) := by
        ext1 x
        simp only [mul_apply_eq_comp, LinearMap.smulRight_apply, map_smul]
      rw [hv]
      rfl
    rw [he']
    exact hx _

end Cut

end

namespace Cut

private lemma simultaneous (K : Cut C) (h : HasAverage C B) (hs : Sectors K.shrink.range B S) :
    ∃ u ∈ B, ∃ w ∈ B, u * w = 1 ∧ w * u = 1 ∧
      ∀ d ∈ S, u * d * w ∈ C ∧ K.diag (u * d * w) = d := by
  obtain ⟨T, ht, hT, hb⟩ := K.section_entries h
  obtain ⟨n, e, f, he, hf, h1, hS⟩ := hs.split
  let u := ∑ i, T (e i) * f i
  obtain ⟨hu, hd⟩ := interpolate e f hS hs.dual hb
  have hdu : K.diag u = 1 := by
    unfold u
    rw [map_sum]
    exact (sum_congr rfl fun i _ ↦ by
      rw [K.diag_mul (K.upper _ (ht _)) (K.upper_image (hs.le (hf i))), hT _ (hs.le (he i)),
        K.freeze (K.on_image (hs.le (hf i)))]).trans h1
  let z := u - 1
  let w := 1 - z
  have hz : K.diag z = 0 := by rw [show z = u - 1 from rfl, map_sub, hdu, K.diag_one, sub_self]
  have hzz := K.off_mul hz hz
  have hu' : u = 1 + z := (add_sub_cancel _ _).symm
  have hw : u * w = 1 := by
    rw [hu', show w = 1 - z from rfl, add_mul, one_mul, mul_sub, mul_one, hzz, sub_zero,
      sub_add_cancel]
  refine ⟨u, hu, w, B.sub_mem B.one_mem (B.sub_mem hu B.one_mem), hw, mul_eq_one_comm.mp hw,
    fun d hd' ↦ ?_⟩
  let R := fun i ↦ T (d * e i) - T d * T (e i)
  have hr (i) : R i ∈ C := C.sub_mem (ht _) (C.mul_mem (ht _) (ht _))
  have hr0 (i) : K.diag (R i) = 0 := by
    dsimp only [R]
    rw [map_sub, K.diag_mul (K.upper _ (ht _)) (K.upper _ (ht _)), hT _ (hs.le hd'),
      hT _ (hs.le (he i)), hT _ (hs.le (S.mul_mem hd' (he i))), sub_self]
  let r := ∑ i, R i * T (f i)
  have hr' : r ∈ C := C.sum_mem fun i _ ↦ C.mul_mem (hr i) (ht _)
  have hr0' : K.diag r = 0 := by
    unfold r
    rw [map_sum]
    exact sum_eq_zero fun i _ ↦ by
      rw [K.diag_mul (K.upper _ (hr i)) (K.upper _ (ht _)), hr0, zero_mul]
  have hrt : r = u * d - T d * u := by
    calc
      r = ∑ i, R i * f i := by
        refine sum_congr rfl fun i _ ↦ sub_eq_zero.mp ?_
        rw [← mul_sub]
        apply K.off_mul (hr0 i)
        rw [map_sub, hT _ (hs.le (hf i)), K.freeze (K.on_image (hs.le (hf i))), sub_self]
      _ = _ := by
        simp only [R, sub_mul, Finset.sum_sub_distrib, hd d hd', mul_assoc, ← Finset.mul_sum]
        rfl
  have heq : u * d * w = T d + r := by
    have hrw : r * w = r := by
      rw [show w = 1 - z from rfl, mul_sub, mul_one, K.off_mul hr0' hz, sub_zero]
    have hj : u * d = T d * u + r := by rw [hrt, add_sub_cancel]
    rw [hj, add_mul, hrw, mul_assoc, hw, mul_one]
  rw [heq]
  exact ⟨C.add_mem (ht _) hr', by rw [map_add, hT _ (hs.le hd'), hr0', add_zero]⟩

omit [FiniteDimensional ℂ V] in
private lemma commutant_map (F : End ℂ V ≃ₐ[ℂ] End ℂ V) (x) :
    F x ∈ commutant (S.map F.toAlgHom) ↔ x ∈ commutant S := by
  constructor
  · intro h a ha
    apply F.injective
    rw [map_mul, map_mul]
    exact h _ ⟨a, ha, rfl⟩
  · rintro hx _ ⟨a, ha, rfl⟩
    change F a * F x = F x * F a
    rw [← map_mul, ← map_mul, hx _ ha]

omit [FiniteDimensional ℂ V] in
private lemma split_map (F : End ℂ V ≃ₐ[ℂ] End ℂ V) (h : HasAverage S (commutant S)) :
    HasAverage (S.map F.toAlgHom) (commutant (S.map F.toAlgHom)) := by
  obtain ⟨n, a, b, ha, hb, he, hx⟩ := h
  refine ⟨n, F ∘ a, F ∘ b, fun i ↦ ⟨_, ha i, rfl⟩, fun i ↦ ⟨_, hb i, rfl⟩, ?_, fun x ↦ ?_⟩
  · simpa only [Function.comp_apply, map_sum, map_mul, map_one] using congrArg F he
  · obtain ⟨z, rfl⟩ := F.surjective x
    simpa only [Function.comp_apply, map_sum, map_mul] using (commutant_map F _).mpr (hx z)

private lemma lift (K : Cut C) (h : HasAverage C B) (hs : Sectors K.shrink.range B S) :
    ∃ A, Sectors C B A := by
  obtain ⟨u, hu, w, hw, huw, hwu, hl⟩ := K.simultaneous h hs
  let F := (LinearEquiv.ofLinearMap u w huw hwu).conjAlgEquiv ℂ
  refine ⟨S.map F.toAlgHom, ?_, ?_, split_map F hs.split, ?_⟩
  · rintro _ ⟨d, hd, rfl⟩
    exact (hl d hd).1
  · intro y hy
    obtain ⟨x, rfl⟩ := F.surjective y
    exact B.mul_mem (B.mul_mem hu (hs.dual ((commutant_map F x).mp hy))) hw
  · intro x hx
    have hx' : K.diag x ∈ K.shrink.range := ⟨⟨x, hx⟩, rfl⟩
    obtain ⟨d, hd, ht⟩ := hs.covers _ hx'
    refine ⟨u * d * w, ⟨d, hd, rfl⟩, fun y hy ↦ ?_⟩
    have hy' : K.diag y ∈ K.shrink.range := ⟨⟨y, hy⟩, rfl⟩
    have hx'' := C.sub_mem hx (hl d hd).1
    rw [← K.trace_diag, K.diag_mul (K.upper _ hx'') (K.upper _ hy), map_sub, (hl d hd).2]
    exact ht _ hy'

private lemma smaller (h : HasAverage C B)
    (hd : ¬Disjoint C.toSubmodule (polar C.toSubmodule)) :
    ∃ K : Cut C, K.p ∈ B ∧ finrank ℂ K.shrink.range < finrank ℂ C := by
  obtain ⟨x, hx, hn, hx'⟩ := square_zero hd
  let X : Submodule ℂ V :=
    { carrier := {v | ∀ a ∈ C, x (a v) = 0}
      zero_mem' := fun a _ ↦ by rw [map_zero, map_zero]
      add_mem' := fun {v w} hv hw a ha ↦ by
        rw [map_add, map_add, hv _ ha, hw _ ha, add_zero]
      smul_mem' := fun z v hv a ha ↦ by rw [map_smul, map_smul, hv _ ha, smul_zero] }
  have hi (a) (ha : a ∈ C) (v) (hv : v ∈ X) : a v ∈ X :=
    fun b hb ↦ hv (b * a) (C.mul_mem hb ha)
  obtain ⟨p, hp, hr, hf⟩ := h.project X hi
  let K : Cut C := { p, idem := LinearMap.ext fun v ↦ hf _ (hr v)
                     upper := fun a ha ↦ LinearMap.ext fun v ↦ hf _ (hi a ha _ (hr v)) }
  have hp1 : K.p * x = x := LinearMap.ext fun v ↦ hf _
    (show x v ∈ X from fun a ha ↦ LinearMap.congr_fun (hx' _ ha) v)
  have hp2 : x * K.p = 0 := LinearMap.ext fun v ↦ hr v 1 C.one_mem
  have h0 : (⟨x, hx⟩ : C) ∈ K.shrink.toLinearMap.ker := by
    change K.diag x = 0
    rw [diag_apply, hp1, mul_sub, mul_one, hp2, sub_zero, sub_self]
  have hpos : 0 < finrank ℂ K.shrink.toLinearMap.ker :=
    finrank_pos_iff.mpr ⟨⟨⟨_, h0⟩, 0, fun he ↦ hn (congrArg (fun v ↦ v.val.val) he)⟩⟩
  refine ⟨K, hp, ?_⟩
  change finrank ℂ K.shrink.toLinearMap.range < finrank ℂ C
  exact lt_of_lt_of_eq (Nat.lt_add_of_pos_right hpos)
    K.shrink.toLinearMap.finrank_range_add_finrank_ker

end Cut

/-- **Simultaneous sector theorem.** Linear feasibility already yields a
completely reducible subalgebra covering the source modulo its radical
and with all intertwiners in the target. -/
theorem HasAverage.sectors {C : Subalgebra ℂ (End ℂ V)} (h : HasAverage C B) :
    ∃ S, Sectors C B S := by
  by_cases hd : Disjoint C.toSubmodule (polar C.toSubmodule)
  · exact ⟨C, sectors_of_disjoint h hd⟩
  obtain ⟨K, hp, hlt⟩ := Cut.smaller h hd
  obtain ⟨S, hs⟩ := (K.average hp h).sectors
  exact K.lift h hs
termination_by finrank ℂ C
decreasing_by exact hlt

/-- A compatible pair of sector algebras is equivalent to a linear system. -/
theorem hasAverage_iff_sectors : HasAverage C B ↔ ∃ S, Sectors C B S :=
  ⟨HasAverage.sectors, fun ⟨_, hs⟩ ↦ hs.hasAverage⟩

/-- A semisimple matrix algebra admits an averaging projection onto
its commutant, without any choice of compatible inner product in advance. -/
theorem average_of_semisimple (h : IsSemisimpleRing C) : HasAverage C (commutant C) := by
  have ha : HasAverage C ⊤ := by
    refine ⟨1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ C.one_mem, fun _ ↦ C.one_mem, ?_, ?_⟩ <;> simp
  exact (sectors_of_disjoint ha (semisimple_iff_trace.mp h)).split

/-- **Relative semisimple splitting** by an ordinary linear feasibility
test. No adjoint stability of either matrix algebra is required. -/
theorem hasAverage_iff_semisimple :
    HasAverage C B ↔ ∃ S : Subalgebra ℂ (End ℂ V),
      S ≤ C ∧ IsSemisimpleRing S ∧ commutant S ≤ B := by
  constructor
  · intro h
    obtain ⟨S, hs⟩ := h.sectors
    exact ⟨S, hs.le, semisimple_iff_trace.mpr hs.disjoint, hs.dual⟩
  · rintro ⟨S, hs, h, hd⟩
    obtain ⟨n, a, b, ha, hb, he, hx⟩ := average_of_semisimple h
    exact ⟨n, a, b, fun i ↦ hs (ha i), fun i ↦ hs (hb i), he, fun x ↦ hd (hx x)⟩

/-- The simultaneously constructed subalgebra is a complement of the radical. -/
theorem Sectors.unique_rep (h : Sectors C B S) (x : C) :
    ∃! y : S, x.val - y.val ∈ polar C.toSubmodule := by
  obtain ⟨y, hy, he⟩ := h.covers _ x.property
  refine ⟨⟨y, hy⟩, he, fun z hz ↦ Subtype.ext (sub_eq_zero.mp ?_)⟩
  have hr := (polar C.toSubmodule).sub_mem he hz
  rw [sub_sub_sub_cancel_left] at hr
  exact Submodule.disjoint_def.mp h.disjoint _ (S.sub_mem z.property hy)
    (fun a ha ↦ hr a (h.le ha))

end TNLean.PEPS.Overlap.Robust
