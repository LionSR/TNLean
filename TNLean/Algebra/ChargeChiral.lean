/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.ChargeBulk
public import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Detecting a chiral discriminant group from finite shifts

Inside the observed subset of twists with purely left-moving states,
polarize the iterated twist phase and take its radical. This recovers the
torsion of the chiral discriminant group killed by the twist order. On
exactly these twists the ordinary spin phase of a chiral state is independent
of its lift, and gives the discriminant quadratic form.

Here `L` is the chiral lattice, which can have nontrivial discriminant.
The ambient shift labels `A` need not all have chiral states.
See the finite shift notes for TNLean #11725.
-/

@[expose] public section

namespace ChargeSpectrum

variable {L A : Type*} [AddCommGroup L] [AddCommGroup A]
  {s : QuadraticForm ℤ L} {p : L →+ A} {n : ℕ}

/-- Cokernel of the integral pairing of the chiral lattice. -/
abbrev Discriminant (s : QuadraticForm ℤ L) :=
  Module.Dual ℤ L ⧸ LinearMap.range s.polarBilin

/-- The subgroup of the discriminant group killed by the twist order. -/
abbrev DiscriminantTorsion (n : ℕ) (s : QuadraticForm ℤ L) :=
  Submodule.torsionBy ℤ (Discriminant s) (n : ℤ)

/-- A pure charge `x / n` represents this discriminant class. -/
def Represents (s : QuadraticForm ℤ L) (n : ℕ) (d : Discriminant s) (x : L) : Prop :=
  ∃ v : Module.Dual ℤ L, (LinearMap.range s.polarBilin).mkQ v = d ∧ s.polarBilin x = n • v

private theorem exists_representative (d : DiscriminantTorsion n s) :
    ∃ x, Represents s n d.val x := by
  let K := LinearMap.range s.polarBilin
  obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective K d.val
  have hz : K.mkQ (n • v) = 0 := by
    rw [map_nsmul, Submodule.mkQ_apply, hv, ← Nat.cast_smul_eq_nsmul ℤ]
    exact d.property
  obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero K).mp hz
  exact ⟨x, v, hv, hx⟩

private theorem same_representative (hinj : Function.Injective s.polarBilin)
    (hp : ∀ x, p x = 0 ↔ ∃ u, x = n • u)
    {d : Discriminant s} {x y : L} (hx : Represents s n d x) (hy : Represents s n d y) :
    p x = p y := by
  obtain ⟨v, hv, hx⟩ := hx
  obtain ⟨w, hw, hy⟩ := hy
  obtain ⟨z, hz⟩ := (Submodule.Quotient.eq (LinearMap.range s.polarBilin)).mp
    (hv.trans hw.symm)
  rw [← sub_eq_zero, ← map_sub, hp]
  refine ⟨z, hinj ?_⟩
  rw [map_sub, map_nsmul, hx, hy, hz, smul_sub]

/-- Within a chiral twist the ordinary twist is constant exactly on the
radical of the polarization of the iterated twist. -/
theorem spin_constant_iff (hn : n ≠ 0) (s : QuadraticForm ℤ L)
    (hp : ∀ x, p x = 0 ↔ ∃ u, x = n • u) (x : L) :
    (∀ y, p y = p x → (s y : ZMod (n * n)) = s x) ↔
      ∀ y, (s.polarBilin x y : ZMod n) = 0 := by
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn
  constructor
  · intro h y
    have hz : p (x + n • y) = p x := by rw [map_add, (hp _).mpr ⟨y, rfl⟩, add_zero]
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (n * n)).mp (h _ hz).symm
    rw [spin_add_nsmul, Nat.cast_mul, QuadraticMap.polar_comm s y x] at hk
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mpr
    refine ⟨k - s y, mul_left_cancel₀ hn' ?_⟩
    rw [QuadraticMap.polarBilin_apply_apply]
    linear_combination hk
  · intro h y hy
    obtain ⟨z, hz⟩ := (hp (y - x)).mp (by rw [map_sub, hy, sub_self])
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp (h z)
    rw [QuadraticMap.polarBilin_apply_apply] at hk
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (n * n)).mpr
    refine ⟨-k - s z, ?_⟩
    rw [sub_eq_iff_eq_add.mp hz, add_comm _ x, spin_add_nsmul, Nat.cast_mul,
      QuadraticMap.polar_comm s z x, hk]
    ring

private theorem represents_of_eq (hp : ∀ x, p x = 0 ↔ ∃ u, x = n • u)
    {d : Discriminant s} {x y : L} (hx : Represents s n d x) (h : p y = p x) :
    Represents s n d y := by
  obtain ⟨v, hv, hx⟩ := hx
  obtain ⟨z, hz⟩ := (hp (y - x)).mp (by rw [map_sub, h, sub_self])
  refine ⟨s.polarBilin z + v, ?_, ?_⟩
  · have hzero : (LinearMap.range s.polarBilin).mkQ (s.polarBilin z) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨z, rfl⟩
    rw [map_add, hzero, zero_add, hv]
  · rw [sub_eq_iff_eq_add.mp hz, map_add, map_nsmul, hx, smul_add]

private theorem exists_class_iff (hn : n ≠ 0) (s : QuadraticForm ℤ L) (x : L) :
    (∃ d : DiscriminantTorsion n s, Represents s n d.val x) ↔
      ∀ y, (s.polarBilin x y : ZMod n) = 0 := by
  rw [← dual_nsmul_iff (by exact_mod_cast hn : (n : ℤ) ≠ 0)]
  constructor
  · rintro ⟨d, v, _, hv⟩
    exact ⟨v, hv⟩
  rintro ⟨v, hv⟩
  have h : (LinearMap.range s.polarBilin).mkQ v ∈ DiscriminantTorsion n s := by
    rw [Submodule.mem_torsionBy_iff, Nat.cast_smul_eq_nsmul, ← map_nsmul, ← hv]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩
  exact ⟨⟨_, h⟩, v, rfl, hv⟩

/-- Recover the chiral discriminant group killed by `n`, and its quadratic form.

Only the flagged labels `p.range` and the iterated twist `τ` enter the range
test. Any pure lift at a recovered label gives the same ordinary spin phase
modulo `n²`. The embedding sends the class of `x / n` to `p x`. -/
theorem chiral_recovery (hn : n ≠ 0) (hinj : Function.Injective s.polarBilin)
    (hp : ∀ x, p x = 0 ↔ ∃ u, x = n • u)
    (τ : A → ZMod n) (hτ : ∀ x, (s x : ZMod n) = τ (p x)) :
    ∃! e : DiscriminantTorsion n s →+ A,
      Function.Injective e ∧
      (∀ a, a ∈ e.range ↔ a ∈ p.range ∧ ∀ b ∈ p.range, τ (a + b) = τ a + τ b) ∧
      (∀ d x, Represents s n d.val x ↔ p x = e d) ∧
      ∀ d x y, p x = e d → p y = e d → (s x : ZMod (n * n)) = s y := by
  choose x hx using (fun d : DiscriminantTorsion n s ↦ exists_representative d)
  have hadd (a b : DiscriminantTorsion n s) : p (x (a + b)) = p (x a) + p (x b) := by
    rw [← map_add]
    refine same_representative hinj hp (hx _) ?_
    obtain ⟨u, hu, ha⟩ := hx a
    obtain ⟨v, hv, hb⟩ := hx b
    exact ⟨u + v, by rw [map_add, hu, hv]; rfl, by rw [map_add, ha, hb, smul_add]⟩
  let e := AddMonoidHom.mk' (fun a ↦ p (x a)) hadd
  have rep (d : DiscriminantTorsion n s) (y : L) : Represents s n d.val y ↔ p y = e d :=
    ⟨fun hy ↦ same_representative hinj hp hy (hx d), represents_of_eq hp (hx d)⟩
  refine ⟨e, ⟨?_, ?_, rep, ?_⟩, ?_⟩
  · intro a b h
    have hb := (rep b (x a)).mpr h
    obtain ⟨u, hu, ha⟩ := hx a
    obtain ⟨v, hv, hb⟩ := hb
    let _ : HasUniqueDiv (Module.Dual ℤ L) := .of_isTorsionFree ℤ _
    apply Subtype.ext
    rw [← hu, ← hv, (nsmul_right_inj hn).mp (ha.symm.trans hb)]
  · intro a
    have sub : e.range ≤ p.range := by
      rintro _ ⟨d, rfl⟩
      exact ⟨x d, rfl⟩
    refine ⟨fun ha ↦ ⟨sub ha, ?_⟩, ?_⟩
    · obtain ⟨d, rfl⟩ := ha
      rintro _ ⟨y, rfl⟩
      have hy := (exists_class_iff hn s (x d)).mp ⟨d, hx d⟩ y
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, Int.cast_sub,
        Int.cast_sub, hτ, hτ, hτ, map_add] at hy
      change τ (p (x d) + p y) = _
      exact sub_eq_iff_eq_add.mp (sub_eq_zero.mp hy) |>.trans (add_comm _ _)
    · rintro ⟨⟨z, rfl⟩, hz⟩
      have hy (y : L) : (s.polarBilin z y : ZMod n) = 0 := by
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, Int.cast_sub,
          Int.cast_sub, hτ, hτ, hτ, map_add, hz (p y) ⟨y, rfl⟩, add_sub_cancel_left, sub_self]
      obtain ⟨d, hd⟩ := (exists_class_iff hn s z).mpr hy
      exact ⟨d, ((rep d z).mp hd).symm⟩
  · intro d u v hu hv
    exact (spin_constant_iff hn s hp v).mpr
      ((exists_class_iff hn s v).mp ⟨d, (rep d v).mpr hv⟩) u (hu.trans hv.symm)
  · rintro f ⟨_, _, hf, _⟩
    ext d
    exact ((hf d (x d)).mp (hx d)).symm

end ChargeSpectrum
