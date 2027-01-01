/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.ChargeSpectrum
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# Recovering the integral spin from iterated twists

The polarized spin identifies a self-dual charge lattice with its integral dual.
Two candidate identifications preserving the same energy differ by an isometry.
If their pairings agree modulo `n` this isometry is trivial on the sector labels.
The uniqueness in `ChargeSpectrum.IsLevelSpectrum.existsUnique_isometry` then fixes it.

This is the algebraic inverse problem for shift defects in TNLean #11725.
The phase of `n` Dehn twists in the sector labelled by `x` is represented by
the residue of its integral spin modulo `n`.
-/

@[expose] public section

namespace ChargeSpectrum

variable {L M A : Type*} [AddCommGroup L] [AddCommGroup M] [AddCommGroup A]

/-- The integral pairing from the spin identifies the energy with its dual.
For a positive matrix `H` of twice the scaling dimension and a spin pairing
`B`, the least bound is the quadratic form with matrix `Bᵀ H⁻¹ B`. -/
def IsSelfDual (Q : QuadraticMap ℤ L ℝ) (s : QuadraticMap ℤ L ℤ) : Prop :=
  ∀ x, IsLeast {c : ℝ | ∀ y, (s.polarBilin x y : ℝ) ^ 2 ≤ c * Q y} (Q x)

variable {n : ℕ} {Q : QuadraticMap ℤ L ℝ} {R : QuadraticMap ℤ M ℝ}
  {p : L →+ A} {r : M →+ A} {f : A → ℝ}
  {s : QuadraticMap ℤ L ℤ} {t : QuadraticMap ℤ M ℤ}

/-- An integral covector is divisible exactly when all its evaluations are. -/
theorem dual_nsmul_iff (hn : (n : ℤ) ≠ 0) (v : Module.Dual ℤ L) :
    (∃ u, v = n • u) ↔ ∀ y, (v y : ZMod n) = 0 := by
  constructor
  · rintro ⟨u, rfl⟩ y
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mpr
    exact ⟨u y, by change n • u y = _; rw [nsmul_eq_mul]⟩
  intro h
  have hd (y : L) : ∃ u : ℤ, v y = n * u :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp (h y)
  choose g hg using hd
  let b : L →+ ℤ :=
    { toFun := g
      map_zero' := by
        apply mul_left_cancel₀ hn
        rw [← hg, map_zero, mul_zero]
      map_add' := by
        intro u w
        apply mul_left_cancel₀ hn
        rw [← hg, map_add, hg u, hg w, mul_add] }
  refine ⟨b.toIntLinearMap, ?_⟩
  ext y
  change v y = n • g y
  rw [hg, nsmul_eq_mul]

/-- A perfect pairing tests divisibility of a vector by testing all its integral pairings. -/
theorem sub_eq_nsmul_of_polar_eq (hn : (n : ℤ) ≠ 0) [s.polarBilin.IsPerfPair] {x z : L}
    (he : ∀ y, (s.polarBilin x y : ZMod n) = s.polarBilin z y) : ∃ w, x - z = n • w := by
  obtain ⟨v, hv⟩ := (dual_nsmul_iff hn (s.polarBilin (x - z))).mpr fun y ↦ by
    rw [map_sub, LinearMap.sub_apply, Int.cast_sub, he, sub_self]
  obtain ⟨w, hw⟩ := s.polarBilin.toPerfPair.surjective v
  refine ⟨w, s.polarBilin.toPerfPair.injective ?_⟩
  rw [map_nsmul, hw]
  exact hv

/-- Transporting an integral covector along an energy isometry preserves its dual energy. -/
theorem IsSelfDual.energy_eq (hs : IsSelfDual Q s) (ht : IsSelfDual R t)
    (e : L ≃+ M) (hQ : ∀ y, Q y = R (e y)) {x : L} {z : M}
    (hadj : ∀ y, t.polarBilin z (e y) = s.polarBilin x y) : Q x = R z := by
  apply le_antisymm
  · apply (hs x).2
    intro y
    rw [← hadj, hQ]
    exact (ht z).1 (e y)
  · apply (ht z).2
    intro w
    obtain ⟨y, rfl⟩ := e.surjective w
    rw [hadj, ← hQ]
    exact (hs x).1 y

/-- The identification induced by two perfect spin pairings and the contragredient
of a given additive equivalence. -/
noncomputable def dualTransport (s : QuadraticMap ℤ L ℤ) (t : QuadraticMap ℤ M ℤ)
    [s.polarBilin.IsPerfPair] [t.polarBilin.IsPerfPair] (e : L ≃+ M) : L ≃ₗ[ℤ] M :=
  s.polarBilin.toPerfPair.trans
    (e.symm.toIntLinearEquiv.dualMap.trans t.polarBilin.toPerfPair.symm)

/-- The transported charge pairs with the forward image as the original charge did. -/
theorem polar_dualTransport (s : QuadraticMap ℤ L ℤ) (t : QuadraticMap ℤ M ℤ)
    [s.polarBilin.IsPerfPair] [t.polarBilin.IsPerfPair] (e : L ≃+ M) (x y : L) :
    t.polarBilin (dualTransport s t e x) (e y) = s.polarBilin x y := by
  simp only [dualTransport, LinearEquiv.trans_apply,
    LinearMap.apply_symm_toPerfPair_self, LinearEquiv.dualMap_apply, AddEquiv.coe_toIntLinearEquiv,
    e.symm_apply_apply, LinearMap.toPerfPair_apply]

/-- Pairings modulo `n` and the labelled energy minima determine both forms.
The isometry transporting them is unique over the given labels. -/
theorem IsLevelSpectrum.existsUnique_isometry_of_pairing (h : IsLevelSpectrum n Q p f)
    (k : IsLevelSpectrum n R r f) [s.polarBilin.IsPerfPair] [t.polarBilin.IsPerfPair]
    (hs : IsSelfDual Q s) (ht : IsSelfDual R t) (b : A → A → ZMod n)
    (hb : ∀ x y, (s.polarBilin x y : ZMod n) = b (p x) (p y))
    (hc : ∀ x y, (t.polarBilin x y : ZMod n) = b (r x) (r y)) :
    ∃! e : L ≃+ M, ∀ x, p x = r (e x) ∧ Q x = R (e x) ∧ s x = t (e x) := by
  obtain ⟨e, he, hu⟩ := h.existsUnique_isometry k
  let d := dualTransport s t e
  have hadj := polar_dualTransport s t e
  have hd : d.toAddEquiv = e := by
    apply hu
    intro x
    refine ⟨(he x).1.trans ?_, hs.energy_eq ht e (fun y ↦ (he y).2) (hadj x)⟩
    apply sub_eq_zero.mp
    rw [← map_sub, k.kernel]
    apply sub_eq_nsmul_of_polar_eq (s := t) (by have := k.level; omega)
    intro w
    obtain ⟨y, rfl⟩ := e.surjective w
    change (t.polarBilin (e x) (e y) : ZMod n) = t.polarBilin (d x) (e y)
    rw [hadj, hc, hb, (he x).1, (he y).1]
  refine ⟨e, ?_, fun g hg ↦ hu g (fun x ↦ ⟨(hg x).1, (hg x).2.1⟩)⟩
  intro x
  refine ⟨(he x).1, (he x).2, ?_⟩
  have hx : t.polarBilin (d.toAddEquiv x) (e x) = s.polarBilin x x := hadj x x
  rw [hd, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polarBilin_apply_apply,
    t.polar_self, s.polar_self] at hx
  exact (nsmul_right_inj (by decide : 2 ≠ 0)).mp hx.symm

/-- Iterated Dehn-twist phases can be used in place of the polarized residues. -/
theorem IsLevelSpectrum.existsUnique_isometry_of_spin (h : IsLevelSpectrum n Q p f)
    (k : IsLevelSpectrum n R r f) [s.polarBilin.IsPerfPair] [t.polarBilin.IsPerfPair]
    (hs : IsSelfDual Q s) (ht : IsSelfDual R t) (τ : A → ZMod n)
    (hτ : ∀ x, (s x : ZMod n) = τ (p x)) (hτ' : ∀ x, (t x : ZMod n) = τ (r x)) :
    ∃! e : L ≃+ M, ∀ x, p x = r (e x) ∧ Q x = R (e x) ∧ s x = t (e x) := by
  apply h.existsUnique_isometry_of_pairing k hs ht (QuadraticMap.polar τ)
  · intro x y
    simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, Int.cast_sub, hτ, map_add]
  · intro x y
    simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, Int.cast_sub, hτ', map_add]

end ChargeSpectrum
