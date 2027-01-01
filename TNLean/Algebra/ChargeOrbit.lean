/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.ChargeSpectrum
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Short orbits of an elementary abelian group on a lattice

Every element moving some vector moves one with orbit of prime size.
One can take such a witness that is still moved on reduction modulo
the prime, provided the prime is odd. The proof averages on the lines
of an affine plane and uses the rigidity of the energy table.

This is the separation step in identifying the finite shifts of TNLean #11725.
-/

@[expose] public section

namespace ChargeSpectrum

variable {p : ℕ} {P L : Type*} [AddCommGroup P] [AddCommGroup L]
  [AddDistribAddAction P L]

/-- The additive homomorphism of a single symmetry acting on charges. -/
def chargeAction (L : Type*) [AddCommGroup L] [AddDistribAddAction P L] (a : P) : L →+ L where
  toFun := (a +ᵥ ·)
  map_zero' := vadd_zero a
  map_add' := vadd_add' a

theorem chargeAction_apply (a : P) (x : L) : chargeAction L a x = a +ᵥ x := rfl

private theorem commute (a b : P) (x : L) : a +ᵥ (b +ᵥ x) = b +ᵥ (a +ᵥ x) := by
  rw [vadd_vadd, add_comm, add_vadd]

private def lineSum (p : ℕ) [Fact p.Prime] [Module (ZMod p) P] (a : P) (x : L) : L :=
  ∑ t : ZMod p, ((t • a) +ᵥ x)

private theorem fixed_line (p : ℕ) [Fact p.Prime] [Module (ZMod p) P] (a : P) (x : L) :
    a +ᵥ lineSum p a x = lineSum p a x := by
  change chargeAction L a _ = _
  unfold lineSum
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.addLeft (1 : ZMod p)) _ _ fun t ↦ ?_
  rw [chargeAction_apply, vadd_vadd, show Equiv.addLeft (1 : ZMod p) t = 1 + t from rfl,
    add_smul, one_smul]

private theorem commute_line (p : ℕ) [Fact p.Prime] [Module (ZMod p) P] (a b : P) (x : L) :
    a +ᵥ lineSum p b x = lineSum p b (a +ᵥ x) := by
  change chargeAction L a _ = _
  unfold lineSum
  rw [map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ commute _ _ _

private theorem plane [Fact p.Prime] [Module (ZMod p) P] (a b : P) (y : L)
    (hy : lineSum p a y = 0) :
    ∑ t : ZMod p, lineSum p (b + t • a) y = p • y := by
  classical
  unfold lineSum
  rw [Finset.sum_comm]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p))]
  have hz (k : ZMod p) (hk : k ∈ Finset.univ.erase 0) :
      ∑ t : ZMod p, ((k • (b + t • a)) +ᵥ y) = 0 := by
    have ne := (Finset.mem_erase.mp hk).1
    calc
      _ = chargeAction L (k • b) (lineSum p a y) := by
        unfold lineSum
        rw [map_sum]
        refine Fintype.sum_equiv (Equiv.mulLeft₀ k ne) _ _ fun t ↦ ?_
        rw [chargeAction_apply, vadd_vadd, smul_add,
          show Equiv.mulLeft₀ k ne t = k * t from rfl, mul_smul]
      _ = 0 := by rw [hy, map_zero]
  rw [Finset.sum_eq_zero hz, zero_add]
  simp [ZMod.card]

variable [Finite P] [HasUniqueDiv L]

/-- If `a` acts nontrivially there is a charge moved by `a` whose entire
orbit is obtained by acting with the multiples of `a`. -/
theorem exists_prime_orbit (p : ℕ) [Fact p.Prime] [Module (ZMod p) P] (a : P)
    (h : ∃ x : L, a +ᵥ x ≠ x) :
    ∃ x : L, a +ᵥ x ≠ x ∧ ∀ b : P, ∃ t : ZMod p, b +ᵥ x = (t • a) +ᵥ x := by
  classical
  obtain ⟨x, hx, maximal⟩ := Set.Finite.exists_maximalFor' (AddAction.stabilizer P)
    {x : L | a +ᵥ x ≠ x} (Set.toFinite _) h
  change a +ᵥ x ≠ x at hx
  let y := (a +ᵥ x) - x
  have vanish (b : P) (hb : b +ᵥ x ≠ x) : lineSum p b y = 0 := by
    have fx : a +ᵥ lineSum p b x = lineSum p b x := by
      by_contra ne
      have sub : AddAction.stabilizer P x ≤ AddAction.stabilizer P (lineSum p b x) := by
        intro g hg
        rw [AddAction.mem_stabilizer_iff] at hg ⊢
        rw [commute_line, hg]
      exact hb ((maximal ne sub) (fixed_line p b x))
    rw [commute_line] at fx
    unfold lineSum at fx ⊢
    change ∑ t : ZMod p, chargeAction L (t • b) ((a +ᵥ x) - x) = 0
    simp only [map_sub, chargeAction_apply, Finset.sum_sub_distrib, fx, sub_self]
  refine ⟨x, hx, fun b ↦ ?_⟩
  by_contra! none
  have z : p • y = 0 := by
    rw [← plane a b y (vanish a hx)]
    refine Finset.sum_eq_zero fun t _ ↦ vanish _ fun he ↦ none (-t) ?_
    calc
      _ = (-(t • a) + (b + t • a)) +ᵥ x := by
        rw [add_comm b, neg_add_cancel_left]
      _ = _ := by rw [add_vadd, he, neg_smul]
  have hp := (Fact.out : p.Prime).ne_zero
  exact hx (sub_eq_zero.mp ((nsmul_right_inj hp).mp (z.trans (smul_zero p).symm)))

private def stationary (H : AddSubgroup P) (L : Type*) [AddCommGroup L]
    [AddDistribAddAction P L] : AddSubgroup L where
  carrier := {x | ∀ a ∈ H, a +ᵥ x = x}
  zero_mem' a _ := vadd_zero a
  add_mem' {u v} hu hv a ha := by rw [vadd_add', hu a ha, hv a ha]
  neg_mem' {u} hu a ha := by
    change chargeAction L a (-u) = _
    rw [map_neg, chargeAction_apply, hu a ha]

omit [Finite P] in
private theorem stationary_moved {Q : QuadraticMap ℤ L ℝ}
    (hp : 3 ≤ p) (pos : Q.PosDef) (wf : WellFounded fun x y ↦ Q x < Q y)
    (iso : ∀ a : P, ∀ x, Q (a +ᵥ x) = Q x)
    (a : P) (H : AddSubgroup P) {x : L} (hx : x ∈ stationary H L) (move : a +ᵥ x ≠ x) :
    ∃ y ∈ stationary H L, ¬ ∃ z : L, (a +ᵥ y) - y = p • z := by
  by_contra! hh
  let M := stationary H L
  let e : M →+ M := {
    toFun := fun u ↦ ⟨a +ᵥ (u : L), fun b hb ↦ by rw [commute, u.property b hb]⟩
    map_zero' := Subtype.ext (vadd_zero _)
    map_add' := fun _ _ ↦ Subtype.ext (vadd_add' _ _ _) }
  let R := Q.comp M.subtype.toIntLinearMap
  have pr : R.PosDef := fun u hu ↦ pos (u : L) (fun eq ↦ hu (Subtype.ext eq))
  have desc : WellFounded fun u v ↦ R u < R v := wf.onFun (f := fun u : M ↦ (u : L))
  have cong (u : M) : ∃ v : M, e u - u = p • v := by
    obtain ⟨v, hv⟩ := hh u u.property
    have hs : v ∈ M := by
      intro b hb
      apply (nsmul_right_inj (show p ≠ 0 by omega)).mp
      change p • chargeAction L b v = _
      rw [← map_nsmul, ← hv, map_sub, chargeAction_apply, chargeAction_apply, commute,
        u.property b hb]
    exact ⟨⟨v, hs⟩, Subtype.ext hv⟩
  have fix := IsLevelSpectrum.fixed_of_congruent hp pr desc e
    (fun u ↦ (iso a u).symm) cong ⟨x, hx⟩
  exact move (congrArg Subtype.val fix)

variable {A : Type*} [AddCommGroup A] [AddDistribAddAction P A]

/-- A nonidentity isometry can be detected on a residue whose orbit
is covered by the `p` multiples of that element. -/
theorem exists_prime_orbit_mod [Fact p.Prime] [Module (ZMod p) P]
    {Q : QuadraticMap ℤ L ℝ} (hp : 3 ≤ p) (pos : Q.PosDef)
    (wf : WellFounded fun x y ↦ Q x < Q y) (iso : ∀ a : P, ∀ x, Q (a +ᵥ x) = Q x)
    (q : L →+ A) (ker : ∀ x, q x = 0 ↔ ∃ z, x = p • z)
    (eqv : ∀ a : P, ∀ x, q (a +ᵥ x) = a +ᵥ q x)
    (a : P) (move : ∃ x : L, a +ᵥ x ≠ x) :
    ∃ u : A, a +ᵥ u ≠ u ∧ ∀ b : P, ∃ t : ZMod p, b +ᵥ u = (t • a) +ᵥ u := by
  obtain ⟨x, hx, orbit⟩ := exists_prime_orbit p a move
  obtain ⟨y, hy, move'⟩ := stationary_moved hp pos wf iso a (AddAction.stabilizer P x)
    (fun _ ha ↦ ha) hx
  refine ⟨q y, fun he ↦ move' ((ker _).mp ?_), fun b ↦ ?_⟩
  · rw [map_sub, eqv, he, sub_self]
  · obtain ⟨t, ht⟩ := orbit b
    have hm : -(t • a) + b ∈ AddAction.stabilizer P x := by
      rw [AddAction.mem_stabilizer_iff, add_vadd, ht, neg_vadd_vadd]
    refine ⟨t, ?_⟩
    rw [← eqv, ← eqv]
    apply congrArg q
    have e := hy _ hm
    rw [add_vadd] at e
    exact (vadd_neg_vadd (t • a) _).symm.trans (congrArg ((t • a) +ᵥ ·) e)

end ChargeSpectrum
