/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.ChargeOrbit
public import TNLean.Algebra.ChargeSpin
public import Mathlib.GroupTheory.GroupAction.FixedPoints
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Index

/-!
# The largest elementary abelian groups of shifts at odd primes

Suppose a nontrivial elementary abelian group `P` acts faithfully on the
charge lattice preserving energy and spin. On the residue space `A` at
the same odd prime, the number of fixed residues times the order of `P`
is strictly less than the number of residues. The strict inequality
rules out a rotation of the charges in a full-rank commuting group.

A minimal family of separating short orbits gives independent vectors
modulo the fixed space. Subtracting the forward and backward translates
of one vector gives a nonzero vector perpendicular to all of them.

This is the finite part of the recognition argument for TNLean #11725.
-/

@[expose] public section

namespace ChargeSpectrum

variable {p : ℕ} [Fact p.Prime]
  {P A : Type*} [AddCommGroup P] [Module (ZMod p) P]
  [AddCommGroup A] [Module (ZMod p) A] [AddDistribAddAction P A]

private def Separates (P : Type*) [AddCommGroup P] [AddDistribAddAction P A] (S : Set A) : Prop :=
  ∀ a : P, (∀ u ∈ S, a +ᵥ u = u) → a = 0

omit [Module (ZMod p) A] in
private theorem separating [Finite A]
    (short : ∀ a : P, a ≠ 0 → ∃ u : A, a +ᵥ u ≠ u ∧
      ∀ b : P, ∃ t : ZMod p, b +ᵥ u = (t • a) +ᵥ u) :
    ∃ S : Set A, Separates P S ∧
      (∀ u : S, ∃ a : P, a +ᵥ (u : A) ≠ (u : A) ∧
        ∀ v : S, v ≠ u → a +ᵥ (v : A) = (v : A)) ∧
      ∃ c : S → P → ZMod p, Function.Injective (fun a ↦ fun u ↦ c u a) := by
  classical
  let E := {u : A | ∃ a : P, ∀ b : P, ∃ t : ZMod p, b +ᵥ u = (t • a) +ᵥ u}
  have h : Separates P E := by
    intro a ha
    by_contra ne
    obtain ⟨u, hu, small⟩ := short a ne
    exact hu (ha u ⟨a, small⟩)
  obtain ⟨S, ⟨sub, sep⟩, minimal⟩ :=
    (Set.toFinite {S : Set A | S ⊆ E ∧ Separates P S}).exists_minimal ⟨E, Set.Subset.rfl, h⟩
  refine ⟨S, sep, ?_, ?_⟩
  · intro u
    have loss : ¬ Separates P (S \ {(u : A)}) := by
      intro small
      exact (minimal ⟨Set.sdiff_subset.trans sub, small⟩ Set.sdiff_subset u.property).2 rfl
    unfold Separates at loss
    push Not at loss
    obtain ⟨a, fixed, ne⟩ := loss
    refine ⟨a, ?_, fun v hv ↦ fixed v ⟨v.property, fun e ↦ hv (Subtype.ext e)⟩⟩
    intro he
    apply ne
    apply sep
    intro v hv
    by_cases e : v = (u : A)
    · exact e.symm ▸ he
    · exact fixed v ⟨hv, e⟩
  · choose g hg using fun u : S ↦ sub u.property
    choose c hc using hg
    refine ⟨c, fun a b he ↦ sub_eq_zero.mp (sep (a - b) ?_)⟩
    intro v hv
    let u : S := ⟨v, hv⟩
    have h : a +ᵥ v = b +ᵥ v := (hc u a).trans
      ((congrArg (fun t : ZMod p ↦ (t • g u) +ᵥ v) (congrFun he u)).trans (hc u b).symm)
    rw [sub_eq_add_neg, add_comm, add_vadd, h, neg_vadd_vadd]

private theorem card_of_small_orbits [Finite P] [Nontrivial P] [Finite A]
    (short : ∀ a : P, a ≠ 0 → ∃ u : A, a +ᵥ u ≠ u ∧
      ∀ b : P, ∃ t : ZMod p, b +ᵥ u = (t • a) +ᵥ u)
    (miss : ∀ (a : P) (u : A), a +ᵥ u ≠ u → ∃ f : A →+ ZMod p,
      f ≠ 0 ∧ f u = 0 ∧ ∀ v : A, a +ᵥ v = v → f v = 0) :
    Nat.card P * Nat.card (AddAction.fixedPoints P A) < Nat.card A := by
  classical
  let := Fintype.ofFinite P
  let := Fintype.ofFinite A
  let := Fintype.ofFinite (AddAction.fixedPoints P A)
  obtain ⟨S, sep, privateMove, c, hc⟩ := separating short
  let := Fintype.ofFinite S
  let code (z : P × AddAction.fixedPoints P A) : A :=
    z.2.val + ∑ u : S, c u z.1 • (u : A)
  have inj : Function.Injective code := by
    intro z w eq
    have first : z.1 = w.1 := by
      apply hc
      funext u
      obtain ⟨a, ha, rest⟩ := privateMove u
      let D : A →+ A := chargeAction A a - AddMonoidHom.id A
      have nz : D u ≠ 0 := sub_ne_zero.mpr ha
      have at_u (v : P × AddAction.fixedPoints P A) : D (code v) = c u v.1 • D u := by
        have fixed : D v.2.val = 0 := sub_eq_zero.mpr (v.2.property a)
        unfold code
        rw [map_add, fixed, zero_add, map_sum]
        rw [Finset.sum_eq_single u, ZMod.map_smul]
        · intro j _ hj
          have hj' : D j = 0 := sub_eq_zero.mpr (rest j hj)
          rw [ZMod.map_smul, hj', smul_zero]
        · simp
      exact smul_left_injective (ZMod p) nz
        ((at_u z).symm.trans ((congrArg D eq).trans (at_u w)))
    refine Prod.ext first (Subtype.ext ?_)
    unfold code at eq
    rw [first, add_left_inj] at eq
    exact eq
  have ns : S.Nonempty := by
    obtain ⟨a, ne⟩ := exists_ne (0 : P)
    exact Classical.byContradiction fun h ↦ ne (sep a fun u hu ↦ (h ⟨u, hu⟩).elim)
  obtain ⟨u, hu⟩ := ns
  obtain ⟨a, ha, rest⟩ := privateMove ⟨u, hu⟩
  obtain ⟨f, nf, fu, fixed⟩ := miss a u ha
  have notOnto : ¬Function.Surjective code := by
    intro onto
    apply nf
    ext v
    obtain ⟨z, rfl⟩ := onto v
    change f (code z) = 0
    unfold code
    rw [map_add, fixed _ (z.2.property a), zero_add, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj : f j = 0 := by
      by_cases eq : j = ⟨u, hu⟩
      · rw [eq]; exact fu
      exact fixed j (rest j eq)
    rw [ZMod.map_smul, hj, smul_zero]
  rw [← Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_injective_not_surjective code inj notOnto

variable {L : Type*} [AddCommGroup L] [AddDistribAddAction P L]
  {s : QuadraticMap ℤ L ℤ} [s.polarBilin.IsPerfPair]

omit [Module (ZMod p) A] in
private theorem missing_direction (hp : 3 ≤ p)
    (iso : ∀ (a : P) (x y : L), s.polarBilin (a +ᵥ x) (a +ᵥ y) = s.polarBilin x y)
    (q : L →+ A) (onto : Function.Surjective q)
    (ker : ∀ x, q x = 0 ↔ ∃ z, x = p • z)
    (eqv : ∀ a : P, ∀ x, q (a +ᵥ x) = a +ᵥ q x)
    (a : P) (u : A) (move : a +ᵥ u ≠ u) :
    ∃ f : A →+ ZMod p, f ≠ 0 ∧ f u = 0 ∧ ∀ v : A, a +ᵥ v = v → f v = 0 := by
  classical
  obtain ⟨x, rfl⟩ := onto u
  let g := (Int.castRingHom (ZMod p)).toAddMonoidHom.comp (s.polarBilin x).toAddMonoidHom
  have hg : q.ker ≤ g.ker := by
    intro y hy
    obtain ⟨z, rfl⟩ := (ker y).mp hy
    change g (p • z) = 0
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]
  let b := q.liftOfSurjective onto ⟨g, hg⟩
  have val (y : L) : b (q y) = (s.polarBilin x y : ZMod p) :=
    q.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv onto) ⟨g, hg⟩ y
  have adj (a : P) (y : L) : s.polarBilin (a +ᵥ x) y = s.polarBilin x ((-a) +ᵥ y) := by
    simpa only [vadd_neg_vadd] using iso a x ((-a) +ᵥ y)
  let f := b.comp (chargeAction A a) - b.comp (chargeAction A (-a))
  have formula (y : L) : f (q y) =
      (s.polarBilin ((-a) +ᵥ x) y : ZMod p) - s.polarBilin (a +ᵥ x) y := by
    change b (a +ᵥ q y) - b ((-a) +ᵥ q y) = _
    rw [← eqv, ← eqv, val, val, adj, adj, neg_neg]
  refine ⟨f, ?_, ?_, ?_⟩
  · intro zero
    have he (y : L) :
        (s.polarBilin (a +ᵥ x) y : ZMod p) = s.polarBilin ((-a) +ᵥ x) y :=
      (sub_eq_zero.mp ((formula y).symm.trans (by rw [zero]; rfl))).symm
    have h := (ker _).mpr (sub_eq_nsmul_of_polar_eq (by omega) he)
    rw [map_sub, eqv, eqv, sub_eq_zero] at h
    have hs : (2 : ZMod p) • a ∈ AddAction.stabilizer P (q x) := by
      rw [AddAction.mem_stabilizer_iff, two_smul, add_vadd, h, vadd_neg_vadd]
    have nz : (2 : ZMod p) ≠ 0 := by
      norm_cast
      exact mt (ZMod.natCast_eq_zero_iff 2 p).mp (Nat.not_dvd_of_pos_of_lt (by decide) hp)
    have ha := ZMod.smul_mem hs (2 : ZMod p)⁻¹
    rw [inv_smul_smul₀ nz, AddAction.mem_stabilizer_iff] at ha
    exact move ha
  · rw [formula, sub_eq_zero, adj a]
    exact congrArg (fun k : ℤ ↦ (k : ZMod p)) (QuadraticMap.polar_comm s _ _)
  · intro v hv
    change b (a +ᵥ v) - b ((-a) +ᵥ v) = 0
    rw [hv, show (-a) +ᵥ v = v from (congrArg ((-a) +ᵥ ·) hv).symm.trans
      (neg_vadd_vadd a v), sub_self]

variable [Finite P] [Finite A] [HasUniqueDiv L] {Q : QuadraticMap ℤ L ℝ}

/-- Strict rank deficit for a nontrivial faithful elementary abelian
action preserving a positive energy and a perfect spin pairing. -/
theorem card_mul_card_fixedPoints_lt [Nontrivial P] (hp : 3 ≤ p) (pos : Q.PosDef)
    (wf : WellFounded fun x y ↦ Q x < Q y)
    (energy : ∀ (a : P) (x : L), Q (a +ᵥ x) = Q x)
    (spin : ∀ (a : P) (x y : L), s.polarBilin (a +ᵥ x) (a +ᵥ y) = s.polarBilin x y)
    (faith : ∀ a : P, a ≠ 0 → ∃ x : L, a +ᵥ x ≠ x)
    (q : L →+ A) (onto : Function.Surjective q)
    (ker : ∀ x, q x = 0 ↔ ∃ z, x = p • z)
    (eqv : ∀ a : P, ∀ x, q (a +ᵥ x) = a +ᵥ q x) :
    Nat.card P * Nat.card (AddAction.fixedPoints P A) < Nat.card A :=
  card_of_small_orbits
    (fun a ha ↦ exists_prime_orbit_mod hp pos wf energy q ker eqv a (faith a ha))
    (missing_direction hp spin q onto ker eqv)

/-- Suppose the charge rotations of an internal symmetry group are all
of P, and the elements acting trivially on the lattice inject into the
fixed shifts. At full order the rotations are trivial and every shift
occurs. No choice of a complement of the kernel is needed. -/
theorem shifts_of_full_card {E : Type*} [AddGroup E] [Finite E]
    (hp : 3 ≤ p) (pos : Q.PosDef)
    (wf : WellFounded fun x y ↦ Q x < Q y)
    (energy : ∀ (a : P) (x : L), Q (a +ᵥ x) = Q x)
    (spin : ∀ (a : P) (x y : L), s.polarBilin (a +ᵥ x) (a +ᵥ y) = s.polarBilin x y)
    (faith : ∀ a : P, a ≠ 0 → ∃ x : L, a +ᵥ x ≠ x)
    (q : L →+ A) (onto : Function.Surjective q)
    (ker : ∀ x, q x = 0 ↔ ∃ z, x = p • z)
    (eqv : ∀ a : P, ∀ x, q (a +ᵥ x) = a +ᵥ q x)
    (φ : E →+ P) (surj : Function.Surjective φ)
    (shift : φ.ker → A) (inj : Function.Injective shift)
    (comm : ∀ k, shift k ∈ AddAction.fixedPoints P A)
    (full : Nat.card A ≤ Nat.card E) :
    (∀ a : P, a = 0) ∧ Function.Bijective shift := by
  have size := AddSubgroup.card_ker_mul_card_of_surjective surj
  have trivial (a : P) : a = 0 := by
    by_contra h
    have : Nontrivial P := ⟨a, 0, h⟩
    have small := card_mul_card_fixedPoints_lt hp pos wf energy spin faith q onto ker eqv
    have less : Nat.card φ.ker ≤ Nat.card (AddAction.fixedPoints P A) :=
      Nat.card_le_card_of_injective (fun k ↦ ⟨shift k, comm k⟩)
        fun _ _ e ↦ inj (congrArg Subtype.val e)
    exact small.not_ge (full.trans (size.ge.trans (by rw [mul_comm]; gcongr)))
  let : Unique P := ⟨⟨0⟩, trivial⟩
  rw [show Nat.card P = 1 from Nat.card_unique, mul_one] at size
  exact ⟨trivial, (Nat.bijective_iff_injective_and_card shift).mpr
    ⟨inj, le_antisymm (Nat.card_le_card_of_injective shift inj) (full.trans size.ge)⟩⟩

end ChargeSpectrum
