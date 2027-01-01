/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Commuting.TorusConstraints

/-!
# Checking commutation on one square

Two disjoint translates commute automatically. If two translates meet, centre a
box of side `2r` on a shared site. Both matrices live in the box. Place it first
in one reference square and then in the new rectangle. Injectivity of the first
placement and multiplicativity of the second transport commutation.
-/

@[expose] public section

open Matrix ManyBody Finset

namespace TNLean.PEPS.CommutingTorus

variable {m n r N : ℕ} [NeZero m] [NeZero n] [NeZero N]
    {α : Type*} [Fintype α] [DecidableEq α]

private def withinBox (a : Fin r) : Fin r ↪ Fin (2 * r) where
  toFun i := ⟨r - a.val + i.val, by omega⟩
  inj' i j h := Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

private def around (a : Fin r × Fin r) : Fin r × Fin r ↪ Fin (2 * r) × Fin (2 * r) :=
  (withinBox a.1).prodMap (withinBox a.2)

omit [NeZero m] [NeZero n] in
private theorem window_around (hm : r ≤ m) (hn : r ≤ n) (hm' : 2 * r ≤ m) (hn' : 2 * r ≤ n)
    (x p : TorusVertex m n) (a : Fin r × Fin r) (ha : window hm hn x a = p) :
    (around a).trans (window hm' hn' (p - ((r : ZMod m), (r : ZMod n)))) = window hm hn x := by
  subst p
  ext1 i
  rw [Function.Embedding.trans_apply, window_apply, window_apply, window_apply]
  change x + ((a.1.val : ZMod m), (a.2.val : ZMod n)) - ((r : ZMod m), (r : ZMod n)) +
    (((r - a.1.val + i.1.val : ℕ) : ZMod m), ((r - a.2.val + i.2.val : ℕ) : ZMod n)) =
      x + ((i.1.val : ZMod m), (i.2.val : ZMod n))
  apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    Nat.cast_add, Nat.cast_sub a.1.isLt.le, Nat.cast_sub a.2.isLt.le] <;> abel

omit [NeZero N] in
private theorem around_origin (h : r ≤ N) (h' : 2 * r ≤ N) (a : Fin r × Fin r) :
    (around a).trans (window h' h' 0) =
      window h h (((r - a.1.val : ℕ) : ZMod N), ((r - a.2.val : ℕ) : ZMod N)) := by
  ext1 i
  rw [Function.Embedding.trans_apply, window_apply, window_apply, zero_add]
  exact Prod.ext (Nat.cast_add (r - a.1.val) i.1.val) (Nat.cast_add (r - a.2.val) i.2.val)

variable {P : Matrix (Fin r × Fin r → α) (Fin r × Fin r → α) ℂ}
  {hN : r ≤ N} {hm : r ≤ m} {hn : r ≤ n}

/-- Pairwise commutation on a single square of side at least `2r` implies
commutation on every rectangle with both periods at least `2r`. -/
theorem commute_translates [Nonempty α] (hN' : 2 * r ≤ N)
    (hc : ∀ x y, Commute (translates hN hN P x) (translates hN hN P y))
    (hm' : 2 * r ≤ m) (hn' : 2 * r ≤ n) (x y : TorusVertex m n) :
    Commute (translates hm hn P x) (translates hm hn P y) := by
  by_cases hd : Disjoint (univ.map (window hm hn x)) (univ.map (window hm hn y))
  · exact commute_placeAlong_of_disjoint _ hd _ _
  obtain ⟨p, hx, hy⟩ := not_disjoint_iff.mp hd
  obtain ⟨a, _, ha⟩ := mem_map.mp hx
  obtain ⟨b, _, hb⟩ := mem_map.mp hy
  let R (a : Fin r × Fin r) := placeAlong (X := fun _ ↦ α) (around a) P
  have hR : Commute (R a) (R b) := by
    apply placeAlong_injective (X := fun _ ↦ α) (window hN' hN' 0)
    dsimp only [R]
    rw [placeAlong_mul, placeAlong_mul, placeAlong_placeAlong, placeAlong_placeAlong,
      around_origin hN hN', around_origin hN hN']
    exact (hc _ _).eq
  let e := window hm' hn' (p - ((r : ZMod m), (r : ZMod n)))
  have h := hR.map (placeAlongHom (X := fun _ ↦ α) e)
  dsimp only [R, e] at h
  rwa [placeAlongHom_apply, placeAlongHom_apply, placeAlong_placeAlong, placeAlong_placeAlong,
    window_around hm hn hm' hn' x p a ha, window_around hm hn hm' hn' y p b hb] at h

/-- Local orthogonal projections whose translates commute on a reference square
give compatible tests on all sufficiently large rectangles. -/
theorem compatible_translates [Nonempty α] (hp : IsStarProjection P) (hN' : 2 * r ≤ N)
    (hc : ∀ x y, Commute (translates hN hN P x) (translates hN hN P y))
    (hm' : 2 * r ≤ m) (hn' : 2 * r ≤ n) : Compatible (translates hm hn P) where
  proj x := hp.map (placeAlongHom (X := fun _ ↦ α) (window hm hn x))
  comm := commute_translates hN' hc hm' hn'

end TNLean.PEPS.CommutingTorus
