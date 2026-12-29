/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Network.Bridge.Diagonals
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Exchanging two index dimensions integrally

At most `⌈p / q⌉ + 1` products of zero-one matrices suffice to
implement an invertible linear change from indices `p,q` to `q,p`
over every commutative ring, when `p ≥ q > 0`.
The proof uses the same matrices in every characteristic.
-/

@[expose] public section

open Matrix Finset
open scoped Kronecker
namespace TNLean.Network.Bridge.Exchange

variable {a q b s : ℕ}

private theorem third {i j k : Input a q s} {o : Output b q s} (h : IsAdjacent i o)
    (h' : IsAdjacent j o) (hne : i ≠ j) (h'' : IsAdjacent k o) : k = i ∨ k = j := by
  rcases h with hi | hi <;> rcases h' with hj | hj
  · exact (hne (hi.unique hj)).elim
  · exact h''.imp (fun e ↦ e.unique hi) (fun e ↦ e.unique hj)
  · exact h''.symm.imp (fun e ↦ e.unique hi) (fun e ↦ e.unique hj)
  · exact (hne (hi.unique hj)).elim

variable (R : Type*) [CommRing R]

open scoped Classical in
/-- The matrix of the two rules, with unit entries. -/
noncomputable def change (a q b s : ℕ) : Matrix (Output b q s) (Input a q s) R :=
  of fun o i ↦ if IsAdjacent i o then 1 else 0

open scoped Classical in
private theorem change_row (o : Output b q s) (i : Input a q s) :
    (change R a q b s).row o i = if IsAdjacent i o then 1 else 0 := by
  classical
  rfl

private theorem alone {i : Input a q s} {o : Output b q s}
    (hi : IsAdjacent i o) (he : ∀ j, IsAdjacent j o → i = j) :
    (change R a q b s).row o = (1 : Matrix (Input a q s) (Input a q s) R).row i := by
  classical
  funext j
  change (change R a q b s).row o j = (1 : Matrix (Input a q s) (Input a q s) R) i j
  simp only [change_row, Matrix.one_apply]
  have h : IsAdjacent j o ↔ i = j := ⟨he _, fun e ↦ e ▸ hi⟩
  simp only [h]

private theorem pair {i j : Input a q s} {o : Output b q s}
    (hi : IsAdjacent i o) (hj : IsAdjacent j o) (hne : i ≠ j) :
    (change R a q b s).row o - (1 : Matrix (Input a q s) (Input a q s) R).row j =
      (1 : Matrix (Input a q s) (Input a q s) R).row i := by
  classical
  funext k
  change (change R a q b s).row o k - (1 : Matrix (Input a q s) (Input a q s) R) j k =
    (1 : Matrix (Input a q s) (Input a q s) R) i k
  simp only [change_row, Matrix.one_apply]
  by_cases hk : k = i
  · subst k
    simp [hi, hne.symm]
  by_cases hl : k = j
  · subst k
    simp [hj, hne]
  have hao : ¬IsAdjacent k o := fun h ↦ (third hi hj hne h).elim hk hl
  simp [hao, Ne.symm hk, Ne.symm hl]

private def Solved (b : ℕ) (S : Finset (Input a q s)) : Prop :=
  ∀ i ∈ S, ∃ v : Output b q s → R,
    v ᵥ* change R a q b s = (1 : Matrix (Input a q s) (Input a q s) R).row i ∧
    (∀ o, v o = 0 ∨ v o = 1 ∨ v o = -1) ∧
    ∀ o j, IsAdjacent j o → j ∉ S → v o = 0

private theorem enlarge {S : Finset (Input a q s)} (hs : Solved R b S)
    {i : Input a q s} {o : Output b q s} (hi : i ∉ S) (ho : IsAdjacent i o)
    (hu : ∀ j, j ∉ S → IsAdjacent j o → i = j) :
    Solved R b (insert i S) := by
  intro k hk
  rcases mem_insert.mp hk with rfl | hk
  · have hrest (u : Output b q s) (j : Input a q s) (hj : IsAdjacent j u)
        (hj' : j ∉ insert k S) : (Pi.single o 1 : Output b q s → R) u = 0 := by
      have hno : u ≠ o := by
        rintro rfl
        simp only [mem_insert, not_or] at hj'
        exact hj'.1 (hu _ hj'.2 hj).symm
      exact Pi.single_eq_of_ne hno _
    by_cases h : ∀ j, IsAdjacent j o → k = j
    · refine ⟨Pi.single o 1, ?_, ?_, hrest⟩
      · rw [single_one_vecMul, alone R ho h]
      · intro u
        by_cases hu' : u = o <;> simp [hu']
    push Not at h
    obtain ⟨j, hj, hne⟩ := h
    have hjS : j ∈ S := Classical.byContradiction fun hn ↦ hne (hu j hn hj)
    obtain ⟨v, hv, hva, hvb⟩ := hs j hjS
    refine ⟨Pi.single o 1 - v, ?_, ?_, ?_⟩
    · rw [sub_vecMul, single_one_vecMul, hv]
      exact pair R ho hj hne
    · intro u
      rw [Pi.sub_apply]
      by_cases h : u = o
      · subst u
        simp [hvb o k ho hi]
      · rw [Pi.single_eq_of_ne h, zero_sub]
        rcases hva u with e | e | e <;> simp [e]
    · intro u k' hj' hk'
      rw [Pi.sub_apply, hrest u k' hj' hk', hvb u k' hj'
        (fun h ↦ hk' (mem_insert_of_mem h)), sub_zero]
  · obtain ⟨v, hv, hva, hvb⟩ := hs k hk
    exact ⟨v, hv, hva, fun u j hj hj' ↦ hvb _ _ hj fun h ↦ hj' (mem_insert_of_mem h)⟩

private theorem solved_all (hq : 0 < q) (hc : a * s ≤ b * q) :
    Solved R b (univ : Finset (Input a q s)) := by
  classical
  let T := univ.filter (Solved R b (a := a) (q := q) (s := s))
  have hn : T.Nonempty := ⟨∅, by simp [T, Solved]⟩
  obtain ⟨S, hS, hm⟩ := T.exists_max_image Finset.card hn
  have hs := (mem_filter.mp hS).2
  suffices he : S = univ by rwa [← he]
  apply eq_univ_of_forall
  intro i
  by_contra hi
  obtain ⟨j, o, hj, ho, hu⟩ := expose hq hc (fun j ↦ j ∉ S) ⟨i, hi⟩
  have h' := hm (insert j S) (mem_filter.mpr ⟨mem_univ _, enlarge R hs hj ho hu⟩)
  rw [card_insert_of_notMem hj] at h'
  omega

/-- A left inverse exists over the integers and has entries in `{0,1,-1}`.
The same applies to a rectangular inclusion, using a left inverse. -/
theorem leftInverse (hq : 0 < q) (hc : a * s ≤ b * q) :
    ∃ B : Matrix (Input a q s) (Output b q s) R,
      B * change R a q b s = 1 ∧
        ∀ i o, B i o = 0 ∨ B i o = 1 ∨ B i o = -1 := by
  choose v hv using fun i ↦ solved_all R hq hc i (mem_univ i)
  let B : Matrix (Input a q s) (Output b q s) R := of v
  have hl : B * change R a q b s = 1 := by
    ext i j
    exact congrFun (hv i).1 j
  exact ⟨B, hl, fun i o ↦ (hv i).2.1 o⟩

/-- The inverse exists over the integers and has entries in `{0,1,-1}`.
Both identities hold over any commutative ring. -/
theorem inverse (a : ℕ) (hq : 0 < q) :
    ∃ B : Matrix (Input a q q) (Output a q q) R,
      B * change R a q a q = 1 ∧ change R a q a q * B = 1 ∧
        ∀ i o, B i o = 0 ∨ B i o = 1 ∨ B i o = -1 := by
  obtain ⟨B, hl, hv⟩ := leftInverse R hq (le_refl (a * q))
  exact ⟨B, hl, (Matrix.mul_eq_one_comm_of_equiv (Equiv.prodComm _ _)).mp hl, hv⟩

/-- The extra symbol implements `IsOffset`. Other symbols are the possible
quotients of an input index by the shorter dimension. -/
abbrev Letter (a q : ℕ) := Option (Fin ((q + a - 1) / q + 1))

/-- The first local tensor at the indicated letter. -/
def left (a q : ℕ) : Letter a q → Matrix (Fin q) (Fin (q + a)) R
  | none => of fun x i ↦ if x.val + a = i.val ∧ a.gcd q ≤ x.val then 1 else 0
  | some l => of fun x i ↦ if i.val / q = l.val ∧ x.val = i.val % q then 1 else 0

/-- The second local tensor at the indicated letter. -/
def right (a q b s : ℕ) : Letter a q → Matrix (Fin (s + b)) (Fin s) R
  | none => of fun y j ↦ if y.val = j.val + b then 1 else 0
  | some l => of fun y j ↦ if y.val = j.val + s * l.val then 1 else 0

open scoped Classical in
private theorem ordinary (i : Input a q s) (o : Output b q s) :
    (∑ l, left R a q (some l) o.1 i.1 * right R a q b s (some l) o.2 i.2) =
      if IsWrap i o then 1 else 0 := by
  let k : Fin ((q+a-1) / q + 1) := ⟨i.1.val / q, Nat.lt_succ_of_le
    (Nat.div_le_div_right (show i.1.val ≤ q+a-1 by omega))⟩
  rw [sum_eq_single k]
  · have he : IsWrap i o ↔ o.1.val = i.1.val % q ∧ o.2.val = i.2.val + s * k.val := by
      rfl
    simp only [left, right, of_apply, he, k]
    split_ifs <;> simp_all
  · intro l _ hl
    have hne : i.1.val / q ≠ l.val := fun h ↦ hl (Fin.ext h.symm)
    simp [left, hne]
  · simp

open scoped Classical in
private theorem extra (i : Input a q s) (o : Output b q s) :
    left R a q none o.1 i.1 * right R a q b s none o.2 i.2 =
      if IsOffset i o then 1 else 0 := by
  have he : IsOffset i o ↔ (o.1.val + a = i.1.val ∧ a.gcd q ≤ o.1.val) ∧
                        o.2.val = i.2.val + b := by
    unfold IsOffset
    omega
  simp only [left, right, of_apply, he]
  split_ifs <;> simp_all

/-- Both local matrices have only zero and unit entries. -/
theorem binary (l : Letter a q) (i : Fin (q + a)) (x : Fin q)
    (j : Fin s) (y : Fin (s + b)) :
    (left R a q l x i = 0 ∨ left R a q l x i = 1) ∧
    (right R a q b s l y j = 0 ∨ right R a q b s l y j = 1) := by
  cases l <;> simp only [left, right, of_apply] <;> split_ifs <;> simp

/-- A decomposition of the integral change of dimensions as a sum of
`⌈(q + a) / q⌉ + 1` Kronecker products. -/
theorem product_sum (a q b s : ℕ) :
    (∑ l, left R a q l ⊗ₖ right R a q b s l) = change R a q b s := by
  classical
  ext ⟨x, y⟩ ⟨i, j⟩
  simp only [Matrix.sum_apply, kronecker_apply, Fintype.sum_option]
  rw [ordinary R (i,j) (x,y), extra R (i,j) (x,y)]
  have he : IsOffset (i,j) (x,y) → ¬IsWrap (i,j) (x,y) := IsOffset.not_wrap
  simp only [change, of_apply, IsAdjacent]
  split_ifs <;> simp_all

/-- For any `p ≥ q > 0` the exchange can be realized over a commutative
ring by binary local tensors with one common index, of size
`(p - 1) / q + 2 = ⌈p / q⌉ + 1`. Even the inverse has entries of
absolute value at most one over the integers. -/
theorem exists_integral_exchange (p q : ℕ) (hq : 0 < q) (hp : q ≤ p) :
    ∃ (A : Option (Fin ((p - 1) / q + 1)) → Matrix (Fin q) (Fin p) R)
      (B : Option (Fin ((p - 1) / q + 1)) → Matrix (Fin p) (Fin q) R)
      (D : Matrix (Fin p × Fin q) (Fin q × Fin p) R),
      (∀ l i x, (A l x i = 0 ∨ A l x i = 1) ∧ (B l i x = 0 ∨ B l i x = 1)) ∧
      (∀ i o, D i o = 0 ∨ D i o = 1 ∨ D i o = -1) ∧
       D * (∑ l, A l ⊗ₖ B l) = 1 ∧ (∑ l, A l ⊗ₖ B l) * D = 1 := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨D, hl, hr, hd⟩ := inverse R a hq
  exact ⟨left R a q, right R a q a q, D, fun l i x ↦ binary R l i x x i, hd,
    by rw [product_sum, hl], by rw [product_sum, hr]⟩

end TNLean.Network.Bridge.Exchange
