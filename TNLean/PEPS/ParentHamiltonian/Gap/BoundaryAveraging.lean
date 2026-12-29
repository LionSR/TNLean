/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Artinian.Module
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# A linear averaging test for uniform gluing

The middle tensor defines two algebras on its effective right space.
The first, `C`, preserves every possible right attachment. Entries of
corrections belong to the second, `B`. The finite problem is to find
a unital elementary operator with left and right factors in `C`, taking
all its values in `B`.

Here we obtain that operator from a projection problem on the space of
endomorphisms. The orthogonal complement uses the bilinear trace pairing,
without taking adjoints.
-/

@[expose] public section

noncomputable section

open Finset Module

namespace TNLean.PEPS.Overlap.Robust

private lemma artinian_inverse {A : Type*} [CommRing A] [IsArtinianRing A]
    (x : A) (h : ∀ e : A, IsIdempotentElem e → IsNilpotent (e * x) → e = 0) :
    ∃ y, x * y = 1 := by
  obtain ⟨n, y, hy⟩ := IsArtinian.exists_pow_succ_smul_dvd x (1 : A)
  simp only [smul_eq_mul, mul_one, pow_succ] at hy
  let p := (x * y) ^ n
  have hs : x ^ n * p = x ^ n := by
    suffices ∀ m : ℕ, x ^ n * (x * y) ^ m = x ^ n from this n
    intro m
    induction m with
    | zero => rw [pow_zero, mul_one]
    | succ m ih => rw [pow_succ, ← mul_assoc, ih, ← mul_assoc, hy]
  have hp : IsIdempotentElem p := by
    change p * p = p
    calc
      _ = x ^ n * p * y ^ n := by rw [mul_right_comm]; simp only [p, mul_pow]
      _ = _ := by rw [hs, ← mul_pow]
  have hz : IsNilpotent ((1 - p) * x) := by
    refine ⟨n + 1, ?_⟩
    rw [mul_pow, hp.one_sub.pow_succ_eq, pow_succ, ← mul_assoc, sub_mul, one_mul, mul_comm p,
      hs, sub_self, zero_mul]
  have he := (sub_eq_zero.mp (h _ hp.one_sub hz)).symm
  refine ⟨y * p, ?_⟩
  calc
    _ = x ^ n * x * y * y ^ n := by simp only [p, mul_pow]; ring
    _ = 1 := by rw [hy, ← mul_pow]; exact he

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- On a finite-dimensional complex matrix algebra, to prove invertibility
inside the algebra it suffices to separate its nonzero idempotents by trace. -/
theorem inverse_of_trace (A : Subalgebra ℂ (End ℂ V)) (x : End ℂ V) (hx : x ∈ A)
    (h : ∀ e ∈ A, IsIdempotentElem e → LinearMap.trace ℂ V (e * x) = 0 → e = 0) :
    ∃ z ∈ A, x * z = 1 := by
  let S := Algebra.adjoin ℂ {x}
  let := IsArtinianRing.of_finite ℂ S
  have hs : S ≤ A := Algebra.adjoin_singleton_le hx
  let a : S := ⟨x, Algebra.subset_adjoin (Set.mem_singleton x)⟩
  have ht (e : S) (he : IsIdempotentElem e) (hn : IsNilpotent (e * a)) : e = 0 := by
    have hn' : IsNilpotent (e.val * x) := hn.map S.val
    exact Subtype.ext (h e.val (hs e.property) (he.map S.val)
      (LinearMap.isNilpotent_trace_of_isNilpotent hn').eq_zero)
  obtain ⟨z, hz⟩ := artinian_inverse a ht
  exact ⟨z.val, hs z.property, congrArg Subtype.val hz⟩

/-- The trace functional of left multiplication against a fixed matrix. -/
def tracePair (a : End ℂ V) : Dual ℂ (End ℂ V) :=
  (LinearMap.trace ℂ V).comp (LinearMap.mulLeft ℂ a)

theorem tracePair_rankOne (a : End ℂ V) (f : Dual ℂ V) (v : V) :
    tracePair a (f.smulRight v) = f (a v) := by
  have he : a * f.smulRight v = f.smulRight (a v) := by
    ext x
    simp only [mul_apply_eq_comp, LinearMap.smulRight_apply, map_smul]
  change LinearMap.trace ℂ V (a * f.smulRight v) = _
  rw [he, LinearMap.trace_smulRight]

private def tracePairLinear : End ℂ V →ₗ[ℂ] Dual ℂ (End ℂ V) :=
  { toFun := tracePair
    map_add' x y := by
      ext z
      change LinearMap.trace ℂ V ((x + y) * z) = _ + _
      rw [add_mul, map_add]
      rfl
    map_smul' z x := by
      ext y
      change LinearMap.trace ℂ V ((z • x) * y) = z • _
      rw [smul_mul_assoc, map_smul]
      rfl }

/-- Nondegeneracy of the bilinear trace pairing. -/
theorem tracePair_surjective : Function.Surjective (tracePair (V := V)) := by
  let T := tracePairLinear (V := V)
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := T) Subspace.dual_finrank_eq.symm).mp ?_
  intro x y he
  ext v
  apply sub_eq_zero.mp
  refine (forall_dual_apply_eq_zero_iff ℂ _).mp fun f ↦ ?_
  rw [map_sub, sub_eq_zero, ← tracePair_rankOne, ← tracePair_rankOne y]
  exact LinearMap.congr_fun he _

/-- Annihilator in the bilinear trace pairing. -/
def polar (S : Submodule ℂ (End ℂ V)) : Submodule ℂ (End ℂ V) where
  carrier := {x | ∀ y ∈ S, LinearMap.trace ℂ V (x * y) = 0}
  zero_mem' y _ := by rw [zero_mul, map_zero]
  add_mem' {x z} hx hz y hy := by rw [add_mul, map_add, hx y hy, hz y hy, add_zero]
  smul_mem' c x hx y hy := by rw [smul_mul_assoc, map_smul, hx y hy, smul_zero]

/-- The quotient by the trace annihilator has the original dimension. -/
theorem finrank_quotient_polar (S : Submodule ℂ (End ℂ V)) :
    finrank ℂ ((End ℂ V) ⧸ polar S) = finrank ℂ S := by
  let f := S.dualRestrict.comp tracePairLinear
  have hf : Function.Surjective f := by
    intro g
    obtain ⟨h, hh⟩ := LinearMap.exists_extend g
    obtain ⟨x, rfl⟩ := tracePair_surjective h
    exact ⟨x, hh⟩
  have hk : f.ker = polar S := by
    ext x
    rw [LinearMap.mem_ker]
    exact ⟨fun h y hy ↦ LinearMap.congr_fun h ⟨y, hy⟩,
      fun h ↦ LinearMap.ext fun y ↦ h y.val y.property⟩
  have he := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hf, finrank_top, Subspace.dual_finrank_eq, hk] at he
  exact Nat.add_right_cancel ((polar S).finrank_quotient_add_finrank.trans he.symm)

/-- The second quotient measures just the trace radical. -/
theorem finrank_quotient_sup_polar (S : Submodule ℂ (End ℂ V)) :
    finrank ℂ ((End ℂ V) ⧸ (S ⊔ polar S)) = finrank ℂ ↥(S ⊓ polar S) := by
  have h := (polar S).finrank_quotient_add_finrank
  rw [finrank_quotient_polar] at h
  have ht := S.finrank_sup_add_finrank_inf_eq (polar S)
  rw [h, add_comm] at ht
  exact Nat.add_right_cancel ((S ⊔ polar S).finrank_quotient_add_finrank.trans ht.symm)

/-- Taking the trace annihilator twice recovers a matrix space. -/
theorem polar_polar (S : Submodule ℂ (End ℂ V)) : polar (polar S) = S := by
  refine le_antisymm (fun x hx ↦ ?_) fun x hx y hy ↦ ?_
  · by_contra hn
    obtain ⟨f, hf, hk⟩ := Submodule.exists_le_ker_of_notMem hn
    obtain ⟨y, rfl⟩ := tracePair_surjective f
    exact hf ((LinearMap.trace_mul_comm ℂ y x).trans (hx y (fun z hz ↦ hk hz)))
  · exact (LinearMap.trace_mul_comm ℂ x y).trans (hy x hx)

variable (C B : Subalgebra ℂ (End ℂ V))

/-- An elementary map with factors in `C`, fixing the identity and
mapping the whole matrix space into `B`. This is linear feasibility
in the coefficients of a tensor in `C ⊗ C`. -/
def HasAverage : Prop :=
  ∃ (n : ℕ) (a b : Fin n → End ℂ V), (∀ i, a i ∈ C) ∧ (∀ i, b i ∈ C) ∧
    (∑ i, a i * b i = 1) ∧ (∀ X : End ℂ V, ∑ i, a i * X * b i ∈ B)

/-- A block of a map on matrices, treating the input and output as columns. -/
def entry (T : End ℂ (End ℂ V)) (f : Dual ℂ V) (w : V) : End ℂ V where
  toFun v := T (f.smulRight v) w
  map_add' v v' := by
    have h : f.smulRight (v + v') = f.smulRight v + f.smulRight v' := by
      ext
      simp [smul_add]
    rw [h, map_add]
    rfl
  map_smul' z v := by
    have h : f.smulRight (z • v) = z • f.smulRight v := by
      ext x
      exact smul_comm (f x) z v
    rw [h, map_smul]
    rfl

/-- All column blocks of `T` lie in the algebra `B`. -/
def HasEntries (T : End ℂ (End ℂ V)) : Prop := ∀ f w, entry T f w ∈ B

private lemma expand_columns (X : End ℂ V) :
    ∑ i, ((finBasis ℂ V).coord i).smulRight (X (finBasis ℂ V i)) = X := by
  ext v
  simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, Basis.coord_apply, ← map_smul,
    ← map_sum, Basis.sum_repr]

/-- Composition is block matrix multiplication. -/
theorem HasEntries.mul {T U : End ℂ (End ℂ V)} (ht : HasEntries B T) (hu : HasEntries B U) :
    HasEntries B (T * U) := by
  intro f w
  let b := finBasis ℂ V
  have he : entry (T * U) f w = ∑ i, entry T (b.coord i) w * entry U f (b i) := by
    ext v
    change T (U (f.smulRight v)) w = _
    conv_lhs => rw [← expand_columns (U (f.smulRight v))]
    rw [map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
    rfl
  rw [he]
  exact B.sum_mem fun _ _ ↦ B.mul_mem (ht _ _) (hu _ _)

/-- A lift of the identity modulo the trace annihilator. All four
conditions are affine-linear in `T`. -/
structure TraceLift (T : End ℂ (End ℂ V)) : Prop where
  /-- Range contained in the first algebra. -/
  maps : ∀ X, T X ∈ C
  /-- Vanishes on the trace annihilator. -/
  kills : ∀ X ∈ polar C.toSubmodule, T X = 0
  /-- Fixes the first algebra modulo its trace radical. -/
  fixes : ∀ X ∈ C, T X - X ∈ polar C.toSubmodule
  /-- All blocks in the second algebra. -/
  blocks : HasEntries B T

omit [FiniteDimensional ℂ V] in
theorem polar.mul_left {X : End ℂ V} (hx : X ∈ polar C.toSubmodule)
    {a : End ℂ V} (ha : a ∈ C) : a * X ∈ polar C.toSubmodule := by
  intro b hb
  rw [mul_assoc, LinearMap.trace_mul_comm, mul_assoc]
  exact hx _ (C.mul_mem hb ha)

variable {C B} {T : End ℂ (End ℂ V)}

omit [FiniteDimensional ℂ V] in
private lemma TraceLift.fix_image (h : TraceLift C B T) {x : End ℂ V} (hx : x ∈ C) :
    T (T x) = T x := by
  have ht := h.kills _ (h.fixes _ hx)
  rwa [map_sub, sub_eq_zero] at ht

/-- Squaring a trace lift gives an idempotent trace lift. -/
theorem TraceLift.square (h : TraceLift C B T) :
    TraceLift C B (T * T) ∧ IsIdempotentElem (T * T) := by
  refine ⟨⟨fun x ↦ h.maps _, fun x hx ↦ ?_, fun x hx ↦ ?_, h.blocks.mul B h.blocks⟩, ?_⟩
  · rw [mul_apply_eq_comp, h.kills _ hx, map_zero]
  · rw [mul_apply_eq_comp, h.fix_image hx]
    exact h.fixes _ hx
  · change T * T * (T * T) = T * T
    ext x v
    simp only [mul_apply_eq_comp, h.fix_image (h.maps _)]

/-- A trace lift admits an expansion using the first algebra on both sides. -/
theorem TraceLift.expansion (h : TraceLift C B T) :
    ∃ (a b : Fin (finrank ℂ C) → End ℂ V),
      (∀ i, a i ∈ C) ∧ (∀ i, b i ∈ C) ∧ ∀ x, T x = ∑ i, tracePair (b i) x • a i := by
  let u := finBasis ℂ C
  let G := T.codRestrict C.toSubmodule h.maps
  choose b hb using fun i ↦ tracePair_surjective ((u.coord i).comp G)
  refine ⟨fun i ↦ (u i).val, b, fun i ↦ (u i).property, fun i ↦ ?_, fun x ↦ ?_⟩
  · change b i ∈ C.toSubmodule
    rw [← polar_polar C.toSubmodule]
    intro x hx
    have hG : G x = 0 := Subtype.ext (h.kills x hx)
    change tracePair (b i) x = 0
    rw [hb, LinearMap.comp_apply, hG, map_zero]
  · simpa only [hb, LinearMap.comp_apply, Basis.coord_apply, map_sum, map_smul] using!
      congrArg C.toSubmodule.subtype (u.sum_repr (G x)).symm

private lemma image_average {n : ℕ} (a b : Fin n → End ℂ V)
    (he : ∀ x, T x = ∑ i, tracePair (b i) x • a i) (hb : HasEntries B T)
    (X : End ℂ V) : ∑ i, a i * X * b i ∈ B := by
  have hr (f : Dual ℂ V) (v : V) : ∑ i, a i * f.smulRight v * b i = entry T f v := by
    ext w
    change _ = T (f.smulRight w) v
    rw [he, LinearMap.sum_apply, LinearMap.sum_apply]
    simp only [mul_apply_eq_comp, LinearMap.smulRight_apply, map_smul, tracePair_rankOne,
      LinearMap.smul_apply]
  rw [← expand_columns X]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [hr]
  exact B.sum_mem fun _ _ ↦ hb _ _

private lemma trace_average {n : ℕ} (a b : Fin n → End ℂ V)
    (he : ∀ x, T x = ∑ i, tracePair (b i) x • a i) (e : End ℂ V) :
    LinearMap.trace ℂ _ (LinearMap.mulLeft ℂ e * T) =
      LinearMap.trace ℂ V (e * ∑ i, a i * b i) := by
  have ht : LinearMap.mulLeft ℂ e * T =
      ∑ i, (tracePair (b i)).smulRight (e * a i) := by
    ext1 x
    rw [mul_apply_eq_comp, he, map_sum, LinearMap.sum_apply]
    simp only [LinearMap.smulRight_apply, map_smul, LinearMap.mulLeft_apply]
  rw [ht, map_sum, Finset.mul_sum, map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.trace_smulRight, ← mul_assoc]
  exact LinearMap.trace_mul_comm ℂ _ _

private lemma TraceLift.detect (h : TraceLift C B T) (ht : IsIdempotentElem T)
    {e : End ℂ V} (he : e ∈ C) (hi : IsIdempotentElem e)
    (hz : LinearMap.trace ℂ _ (LinearMap.mulLeft ℂ e * T) = 0) : e = 0 := by
  let S := LinearMap.mulLeft ℂ e
  let F := T * (S * T)
  have heq : T * T = T := ht
  have hip : e * e = e := hi
  have htr : LinearMap.trace ℂ _ F = 0 := by
    unfold F
    rw [LinearMap.trace_mul_comm, mul_assoc, heq]
    exact hz
  have hf (x) (hx : x ∈ C) : T (e * T x) = T (e * x) := by
    have hk := h.kills _ (polar.mul_left C (h.fixes x hx) he)
    rwa [mul_sub, map_sub, sub_eq_zero] at hk
  have hid : IsIdempotentElem F := by
    change T * (S * T) * (T * (S * T)) = T * (S * T)
    rw [← mul_assoc, mul_assoc T (S * T), mul_assoc S T, heq]
    ext1 x
    change T (e * T (e * T x)) = T (e * T x)
    rw [hf _ (C.mul_mem he (h.maps _)), ← mul_assoc, hip]
  have hzero : F = 0 := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero hid htr
  have he0 : T (e * T e) = 0 := LinearMap.congr_fun hzero e
  rw [hf _ he, hip] at he0
  have hp := h.fixes _ he
  rw [he0, zero_sub] at hp
  have he' := (polar C.toSubmodule).neg_mem hp
  rw [neg_neg] at he'
  exact LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero hi
    (by simpa only [mul_one] using he' 1 C.one_mem)

/-- **Linear averaging criterion from a trace lift.** The normalization
takes place in the intersection of the two algebras. -/
theorem TraceLift.hasAverage (h : TraceLift C B T) : HasAverage C B := by
  obtain ⟨hp, hi⟩ := h.square
  obtain ⟨a, b, ha, hb, he⟩ := hp.expansion
  let Z := ∑ i, a i * b i
  have hc : Z ∈ C := C.sum_mem fun i _ ↦ C.mul_mem (ha i) (hb i)
  have hB : Z ∈ B := by
    simpa only [mul_one] using image_average a b he hp.blocks 1
  obtain ⟨z, hz, hzinv⟩ := inverse_of_trace (C ⊓ B) Z ⟨hc, hB⟩
    (fun e he' hi' hz' ↦ hp.detect hi he'.1 hi' ((trace_average a b he e).trans hz'))
  refine ⟨_, a, fun i ↦ b i * z, ha, fun i ↦ C.mul_mem (hb i) hz.1, ?_, fun X ↦ ?_⟩
  · simp only [← mul_assoc, ← Finset.sum_mul]
    exact hzinv
  · simp only [← mul_assoc, ← Finset.sum_mul]
    exact B.mul_mem (image_average a b he hp.blocks X) hz.2

section Limit

open Filter Topology

private def entries (B : Subalgebra ℂ (End ℂ V)) : Submodule ℂ (End ℂ (End ℂ V)) where
  carrier := {T | HasEntries B T}
  zero_mem' := fun _ _ ↦ B.zero_mem
  add_mem' ht hu f w := B.add_mem (ht f w) (hu f w)
  smul_mem' z _ ht f w := B.smul_mem (ht f w) z

private def vanishes (C : Subalgebra ℂ (End ℂ V)) : Submodule ℂ (End ℂ (End ℂ V)) where
  carrier := {T | ∀ d ∈ polar C.toSubmodule, T d = 0}
  zero_mem' := fun _ _ ↦ rfl
  add_mem' {T U} ht hu d hd := by rw [LinearMap.add_apply, ht _ hd, hu _ hd, add_zero]
  smul_mem' z T ht d hd := by rw [LinearMap.smul_apply, ht _ hd, smul_zero]

private def moments (C B : Subalgebra ℂ (End ℂ V)) :
    vanishes C →ₗ[ℂ] (End ℂ V → polar C.toSubmodule → ℂ) × (C → C → ℂ) ×
      ((entries B).dualAnnihilator → ℂ) where
  toFun T := (fun x d ↦ tracePair d.val (T.val x),
    fun a b ↦ tracePair b.val (T.val a.val), fun f ↦ f.val T.val)
  map_add' T U := by ext <;> simp
  map_smul' z T := by ext <;> simp

/-- The lift itself need not converge. Only its prescribed moments
must converge, by closedness of a finite-dimensional linear image. -/
private lemma lift_of_moments (R : ℕ → End ℂ (End ℂ V))
    (hb : ∀ f : Dual ℂ (End ℂ (End ℂ V)), (∀ T, HasEntries B T → f T = 0) →
      Tendsto (fun n ↦ f (R n)) atTop (𝓝 0))
    (hk : ∀ n, ∀ d ∈ polar C.toSubmodule, R n d = 0)
    (hm : ∀ x, ∀ d ∈ polar C.toSubmodule, Tendsto
      (fun n ↦ tracePair d (R n x)) atTop (𝓝 0))
    (hf : ∀ a ∈ C, ∀ b ∈ C, Tendsto (fun n ↦ tracePair b (R n a)) atTop
      (𝓝 (tracePair b a))) :
    ∃ T, TraceLift C B T := by
  let z : (End ℂ V → polar C.toSubmodule → ℂ) × (C → C → ℂ) ×
      ((entries B).dualAnnihilator → ℂ) :=
    (0, fun a b ↦ tracePair b.val a.val, 0)
  let r (n) : vanishes C := ⟨R n, hk n⟩
  have ht : Tendsto (fun n ↦ moments C B (r n)) atTop (𝓝 z) :=
    Tendsto.prodMk_nhds (tendsto_pi_nhds.mpr fun x ↦
      tendsto_pi_nhds.mpr fun d ↦ hm x d.val d.property)
      (Tendsto.prodMk_nhds (tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦
        hf a.val a.property b.val b.property) (tendsto_pi_nhds.mpr fun f ↦
        hb f.val ((Submodule.mem_dualAnnihilator _).mp f.property)))
  obtain ⟨u, hu⟩ := (moments C B).range.isClosed_of_finiteDimensional.mem_of_tendsto
    ht (Eventually.of_forall fun n ↦ LinearMap.mem_range_self _ (r n))
  refine ⟨u.val, fun x ↦ ?_, u.property, fun a ha b hb' ↦ ?_, ?_⟩
  · change u.val x ∈ C.toSubmodule
    rw [← polar_polar C.toSubmodule]
    intro d hd
    rw [LinearMap.trace_mul_comm]
    exact congrFun (congrFun (congrArg Prod.fst hu) x) ⟨d, hd⟩
  · rw [LinearMap.trace_mul_comm]
    change tracePair b (u.val a - a) = 0
    rw [map_sub, sub_eq_zero]
    exact congrFun (congrFun (congrArg Prod.fst (congrArg Prod.snd hu)) ⟨a, ha⟩) ⟨b, hb'⟩
  · change u.val ∈ entries B
    by_contra hn
    obtain ⟨f, hf, hk⟩ := Submodule.exists_le_ker_of_notMem hn
    apply hf
    exact congrFun (congrArg Prod.snd (congrArg Prod.snd hu))
      ⟨f, (Submodule.mem_dualAnnihilator _).mpr fun _ h ↦ hk h⟩

/-- A linear functional killing a kernel is a functional of the image. -/
lemma factor_dual {U K : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup K] [Module ℂ K] (g : U →ₗ[ℂ] K) (f : Dual ℂ U)
    (h : ∀ x, g x = 0 → f x = 0) :
    ∃ p : Dual ℂ K, ∀ x, p (g x) = f x := by
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective g.rangeRestrict
    g.range_rangeRestrict
  obtain ⟨p, hp⟩ := LinearMap.exists_extend (f.comp s)
  refine ⟨p, fun x ↦ (LinearMap.congr_fun hp (g.rangeRestrict x)).trans ?_⟩
  have he : g (s (g.rangeRestrict x)) = g x :=
    congrArg Subtype.val (LinearMap.congr_fun hs (g.rangeRestrict x))
  exact sub_eq_zero.mp ((f.map_sub _ _).symm.trans
    (h (s (g.rangeRestrict x) - x) (by rw [map_sub, he, sub_self])))

variable {U K : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup K] [Module ℂ K]

/-- The two matrix blocks and the auxiliary constraints. -/
abbrev ProbeSpace (V K : Type*) [AddCommGroup V] [Module ℂ V] :=
  End ℂ V × End ℂ V × K

/-- A graph of the identity modulo the trace radical with auxiliary
linear constraints. The auxiliary equations will encode a PEPS attachment. -/
def InGraph (C : Subalgebra ℂ (End ℂ V)) (r : U →ₗ[ℂ] End ℂ V) (g : U →ₗ[ℂ] K)
    (s : ℂ) (z : ProbeSpace V K) : Prop :=
  ∃ u, z.1 = s • r u ∧ z.2.1 - r u ∈ polar C.toSubmodule ∧ g u = s • z.2.2

/-- The block from the second matrix to the first. -/
def cross (T : End ℂ (ProbeSpace V K)) : End ℂ (End ℂ V) where
  toFun x := (T (0, x, 0)).1
  map_add' x y := by
    rw [show ((0, x + y, 0) : ProbeSpace V K) = (0, x, 0) + (0, y, 0) by simp, map_add]
    rfl
  map_smul' c x := by
    rw [show ((0, c • x, 0) : ProbeSpace V K) = c • (0, x, 0) by simp, map_smul]
    rfl

/-- **A degenerating graph gives the linear averaging criterion.**
The rescaled corrections tend weakly to zero. The off-diagonal
blocks, divided by the graph scale, can satisfy the `B` constraints
asymptotically in the dual pairing. -/
theorem hasAverage_of_graph_limit (r : U →ₗ[ℂ] End ℂ V) (g : U →ₗ[ℂ] K)
    (hc : ∀ a, a ∈ C ↔ ∃ u, g u = 0 ∧ r u = a)
    (s : ℕ → ℂ) (hs : ∀ n, s n ≠ 0) (P : ℕ → End ℂ (ProbeSpace V K))
    (hb : ∀ f : Dual ℂ (End ℂ (End ℂ V)), (∀ T, HasEntries B T → f T = 0) →
      Tendsto (fun n ↦ f ((s n)⁻¹ • cross (P n))) atTop (𝓝 0))
    (hp : ∀ n x, InGraph C r g (s n) (P n x))
    (hq : ∀ n x, InGraph C r g (s n) x → P n x = x)
    (ht : ∀ x (f : Dual ℂ (ProbeSpace V K)),
      Tendsto (fun n ↦ s n * f (P n x)) atTop (𝓝 0)) :
    HasAverage C B := by
  let R (n : ℕ) := (s n)⁻¹ • cross (P n)
  have hk (n) (d) (hd : d ∈ polar C.toSubmodule) : R n d = 0 := by
    have hz : InGraph C r g (s n) (0, d, 0) :=
      ⟨0, by simp, by simpa only [map_zero, sub_zero] using hd, by simp⟩
    change (s n)⁻¹ • (P n (0, d, 0)).1 = 0
    rw [hq _ _ hz]
    exact smul_zero _
  have hm (x) (d) (hd : d ∈ polar C.toSubmodule) :
      Tendsto (fun n ↦ tracePair d (R n x)) atTop (𝓝 0) := by
    obtain ⟨f, hf⟩ := factor_dual g ((tracePair d).comp r)
      (fun u hu ↦ hd (r u) ((hc _).mpr ⟨u, hu, rfl⟩))
    let F : Dual ℂ (ProbeSpace V K) := f.comp
      ((LinearMap.snd ℂ (End ℂ V) K).comp (LinearMap.snd ℂ _ _))
    refine (ht (0, x, 0) F).congr' (Eventually.of_forall fun n ↦ ?_)
    obtain ⟨u, hu, _, he⟩ := hp n (0, x, 0)
    change s n * f (P n (0, x, 0)).2.2 =
      tracePair d ((s n)⁻¹ • (P n (0, x, 0)).1)
    rw [hu, inv_smul_smul₀ (hs n), ← smul_eq_mul, ← map_smul, ← he, hf]
    rfl
  have hf (a) (ha : a ∈ C) (b) (hb' : b ∈ C) :
      Tendsto (fun n ↦ tracePair b (R n a)) atTop (𝓝 (tracePair b a)) := by
    let F : Dual ℂ (ProbeSpace V K) := (tracePair b).comp
      ((LinearMap.fst ℂ (End ℂ V) K).comp (LinearMap.snd ℂ _ _))
    have h := tendsto_const_nhds (x := tracePair b a) |>.sub (ht (a, 0, 0) F)
    rw [sub_zero] at h
    refine h.congr' (Eventually.of_forall fun n ↦ ?_)
    obtain ⟨u, hu, hu'⟩ := (hc a).mp ha
    have hg : InGraph C r g (s n) (s n • a, a, 0) :=
      ⟨u, by rw [hu'], by rw [hu', sub_self]; exact Submodule.zero_mem _, by simp [hu]⟩
    have he := hq n _ hg
    rw [show ((s n • a, a, 0) : ProbeSpace V K) =
      s n • (a, 0, 0) + (0, a, 0) by simp, map_add, map_smul] at he
    have he' : s n • (P n (a, 0, 0)).1 + (P n (0, a, 0)).1 = s n • a :=
      (congrArg Prod.fst he).trans (add_zero _)
    have hR : R n a = a - (P n (a, 0, 0)).1 := by
      change (s n)⁻¹ • (P n (0, a, 0)).1 = _
      rw [eq_sub_of_add_eq' he', ← smul_sub, inv_smul_smul₀ (hs n)]
    obtain ⟨v, hv, hv', _⟩ := hp n (a, 0, 0)
    have hv'' : tracePair b (P n (a, 0, 0)).2.1 = tracePair b (r v) := by
      rw [← sub_eq_zero, ← map_sub]
      exact (LinearMap.trace_mul_comm ℂ _ _).trans (hv' b hb')
    change tracePair b a - s n * tracePair b (P n (a, 0, 0)).2.1 = tracePair b (R n a)
    rw [hR, hv, hv'', map_sub, map_smul, smul_eq_mul]
  obtain ⟨T, ht⟩ := lift_of_moments R hb hk hm hf
  exact ht.hasAverage

/-- For exact blocks only weak smallness of the rescaled corrections is needed. -/
theorem hasAverage_of_graph (r : U →ₗ[ℂ] End ℂ V) (g : U →ₗ[ℂ] K)
    (hc : ∀ a, a ∈ C ↔ ∃ u, g u = 0 ∧ r u = a)
    (s : ℕ → ℂ) (hs : ∀ n, s n ≠ 0) (P : ℕ → End ℂ (ProbeSpace V K))
    (hb : ∀ n, HasEntries B (cross (P n)))
    (hp : ∀ n x, InGraph C r g (s n) (P n x))
    (hq : ∀ n x, InGraph C r g (s n) x → P n x = x)
    (ht : ∀ x (f : Dual ℂ (ProbeSpace V K)),
      Tendsto (fun n ↦ s n * f (P n x)) atTop (𝓝 0)) :
    HasAverage C B := by
  refine hasAverage_of_graph_limit r g hc s hs P (fun f hf ↦ ?_) hp hq ht
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦
    (hf _ fun a b ↦ B.smul_mem (hb n a b) _).symm)

end Limit

end TNLean.PEPS.Overlap.Robust
