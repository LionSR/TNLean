/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.Ring

/-!
# An integral change of dimensions along diagonals

A rectangle of dimensions `p = q + a` and `s` is to be sent to a rectangle
of dimensions `q` and `t = s + b`, where `p s ≤ q t`. The two rules
either preserve or increase the weighted sum of the indices. At least
one of them is possible at each input. We prove the elimination property
that produces a left inverse for the contraction.
-/

@[expose] public section

namespace TNLean.Network.Bridge.Exchange

variable {a q : ℕ}

private def Period (P : ℕ → Prop) (n : ℕ) : Prop :=
  ∀ i, P (i + n) ↔ P i

private theorem Period.mul {P : ℕ → Prop} {n : ℕ} (h : Period P n) (k : ℕ) :
    Period P (n * k) := by
  induction k with
  | zero => simp [Period]
  | succ k ih =>
    intro i
    rw [Nat.mul_succ, ← Nat.add_assoc, h, ih]

private theorem Period.gcd {P : ℕ → Prop} {m n : ℕ} (hm : Period P m) (hn : Period P n) :
    Period P (m.gcd n) := by
  induction m, n using Nat.gcd.induction with
  | H0 => simpa
  | H1 m n _ ih =>
    rw [Nat.gcd_rec]
    apply ih _ hm
    intro i
    rw [← hm.mul (n / m), Nat.add_assoc, Nat.mod_add_div, hn]

private theorem Period.mod {P : ℕ → Prop} {n : ℕ} (h : Period P n) (i : ℕ) :
    P (i % n) ↔ P i := by
  rw [← h.mul (i / n), Nat.mod_add_div]

private theorem Period.step {P : ℕ → Prop} (hq : 0 < q) (h : Period P q)
    (hs : (∀ i, P i → P (i + a)) ∨ (∀ i, P (i + a) → P i)) :
    Period P a := by
  intro i
  have he : P (i + a * q) ↔ P i := by rw [Nat.mul_comm, h.mul]
  have hk : i + a * q = i + a + a * (q - 1) := by
    conv_lhs => rw [← Nat.succ_pred_eq_of_pos hq, Nat.mul_succ]
    rw [Nat.pred_eq_sub_one]
    omega
  rw [hk] at he
  rcases hs with hf | hb
  · have aux (n) : P (i+a) → P (i+a+a*n) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.mul_succ, ← Nat.add_assoc]
        exact fun hi ↦ hf _ (ih hi)
    exact ⟨fun hi ↦ he.mp (aux _ hi), hf i⟩
  · have aux (n) : P (i+a+a*n) → P (i+a) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.mul_succ, ← Nat.add_assoc]
        exact fun hi ↦ ih (hb _ hi)
    exact ⟨hb i, fun hi ↦ aux _ (he.mpr hi)⟩

variable {b s : ℕ}

/-- Input array labels. -/
abbrev Input (a q s : ℕ) := Fin (q + a) × Fin s

/-- Output array labels. -/
abbrev Output (b q s : ℕ) := Fin q × Fin (s + b)

/-- Reduce the first index modulo `q`, transferring its quotient to
the second register. -/
def IsWrap (i : Input a q s) (o : Output b q s) : Prop :=
  o.1.val = i.1.val % q ∧ o.2.val = i.2.val + s * (i.1.val / q)

/-- Take offsets `a,b`, excluding the first possible output in
each residue class modulo `gcd(a,q)`. -/
def IsOffset (i : Input a q s) (o : Output b q s) : Prop :=
  o.1.val + a = i.1.val ∧ a.gcd q ≤ o.1.val ∧ o.2.val = i.2.val + b

variable {i j : Input a q s} {o : Output b q s}

theorem IsWrap.right (h : IsWrap i o) : o.2.val % s = i.2.val := by
  rw [h.2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.2.isLt]

theorem IsWrap.unique (h : IsWrap i o) (h' : IsWrap j o) : i = j := by
  have hr := h.right.symm.trans h'.right
  have he := h.2.symm.trans h'.2
  rw [hr] at he
  have hd := Nat.mul_left_cancel (show 0 < s by omega) (Nat.add_left_cancel he)
  have hm := h.1.symm.trans h'.1
  apply Prod.ext _ (Fin.ext hr)
  apply Fin.ext
  calc
    _ = _ := (Nat.mod_add_div i.1.val q).symm
    _ = _ := by rw [hd, hm, Nat.mod_add_div]

theorem IsOffset.unique (h : IsOffset i o) (h' : IsOffset j o) : i = j := by
  have hl := h.1.symm.trans h'.1
  have he := h.2.2.symm.trans h'.2.2
  exact Prod.ext (Fin.ext hl) (Fin.ext (by omega))

theorem IsOffset.not_wrap (h : IsOffset i o) : ¬IsWrap i o := by
  intro hw
  have H := hw.1
  rw [← h.1] at H
  have he : o.1.val + a ≡ o.1.val + 0 [MOD q] := by
    change (o.1.val + a) % q = _
    rw [← H, Nat.add_zero, Nat.mod_eq_of_lt o.1.isLt]
  have hd : q ∣ a := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel .rfl he)
  have := h.2.1
  rw [Nat.gcd_eq_right hd] at this
  exact Nat.not_le.mpr o.1.isLt this

private def Early (b : ℕ) (i : Input a q s) : Prop :=
  i.1.val * s + i.2.val * q < (s + b) * q + i.1.val % a.gcd q * s

private theorem IsWrap.diagonal (h : IsWrap i o) :
    o.1.val * s + o.2.val * q = i.1.val * s + i.2.val * q := by
  rw [h.1, h.2]
  calc
    _ = (i.1.val % q + q * (i.1.val / q)) * s + i.2.val * q := by ring
    _ = _ := by rw [Nat.mod_add_div]

private theorem IsWrap.incidence (h : IsWrap i o) (h' : IsOffset j o) (hc : a * s ≤ b * q) :
    (Early b i → Early b j) ∧ j.1.val ≡ i.1.val + a [MOD q] ∧ a.gcd q ≤ i.1.val % q := by
  have h₁ : o.1.val ≡ i.1.val [MOD q] := by
    change o.1.val % q = _
    rw [Nat.mod_eq_of_lt o.1.isLt, h.1]
  have hm : j.1.val ≡ i.1.val + a [MOD q] := h'.1 ▸ h₁.add_right a
  refine ⟨?_, hm, h.1 ▸ h'.2.1⟩
  have he : j.1.val % a.gcd q = i.1.val % a.gcd q :=
    (hm.of_dvd (Nat.gcd_dvd_right a q)).trans
      ((Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_left a q)).add_left _)
  unfold Early
  rw [he, ← h.diagonal, ← h'.1, h'.2.2, Nat.add_mul _ b q, Nat.add_mul _ a s]
  intro hi
  omega

private theorem before (hq : 0 < q) (h : Early b i) :
    ∃ o : Output b q s, IsWrap i o := by
  have h₁ : i.1.val % a.gcd q ≤ i.1.val % q := by
    rw [← Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right a q)]
    exact Nat.mod_le _ _
  let y := i.2.val + s * (i.1.val / q)
  have he : i.1.val % q * s + y * q = i.1.val * s + i.2.val * q := by
    calc
      _ = (i.1.val % q + q * (i.1.val / q)) * s + i.2.val * q := by dsimp [y]; ring
      _ = _ := by rw [Nat.mod_add_div]
  have hy : y < s + b := by
    apply (Nat.mul_lt_mul_right hq).mp
    unfold Early at h
    have := Nat.mul_le_mul_right s h₁
    omega
  exact ⟨(⟨_, Nat.mod_lt i.1.val hq⟩, ⟨y, hy⟩), rfl, rfl⟩

private theorem after (hq : 0 < q) (hc : a * s ≤ b * q) (h : ¬ Early b i) :
    ∃ o : Output b q s, IsOffset i o := by
  have hi := i.1.isLt
  have hj := i.2.isLt
  have hx : a + i.1.val % a.gcd q < i.1.val := by
    have he := Nat.mul_lt_mul_of_pos_right hj hq
    unfold Early at h
    by_contra! hle
    have ht := Nat.mul_le_mul_right s hle
    rw [Nat.add_mul] at ht
    rw [Nat.add_mul] at h
    omega
  have h₁ : a.gcd q ≤ i.1.val - a := by
    by_contra! h₂
    have e : i.1.val ≡ (i.1.val - a) [MOD a.gcd q] := by
      conv_lhs => rw [show i.1.val = i.1.val - a + a by omega]
      exact (Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_left a q)).add_left _
    have e' : i.1.val % a.gcd q = (i.1.val - a) % a.gcd q := e
    rw [Nat.mod_eq_of_lt h₂] at e'
    omega
  exact ⟨(⟨i.1.val - a, by omega⟩, ⟨i.2.val + b, by omega⟩), by dsimp; omega, h₁, rfl⟩

/-- Nonzero entries of the map between rectangles. -/
def IsAdjacent (i : Input a q s) (o : Output b q s) : Prop := IsWrap i o ∨ IsOffset i o

/-- Among any nonempty collection of input indices there is an output
index receiving exactly one of them. In particular successive elimination
works without division. See Section 2 of the bridge calculation. -/
theorem expose (hq : 0 < q) (hc : a * s ≤ b * q) (S : Input a q s → Prop) (hS : ∃ i, S i) :
    ∃ i, ∃ o : Output b q s, S i ∧ IsAdjacent i o ∧ ∀ j, S j → IsAdjacent j o → i = j := by
  obtain ⟨e, he⟩ := hS
  by_contra! h
  let r := e.1.val % a.gcd q
  let P (t : ℕ) := ∃ i, S i ∧ (Early b i ↔ Early b e) ∧ i.1.val ≡ t [MOD q]
  have hi : P e.1.val := ⟨e, he, .rfl, .rfl⟩
  have hp : Period P q := by
    intro t
    simp only [P, Nat.ModEq, Nat.add_mod_right]
  have hg := Nat.gcd_pos_of_pos_right a hq
  have hr : r < a.gcd q := Nat.mod_lt _ hg
  have hrq : r % q = r := Nat.mod_eq_of_lt
    (hr.trans_le (Nat.le_of_dvd hq (Nat.gcd_dvd_right a q)))
  by_cases hk : Early b e
  · have step (t : ℕ) (ht : P t) : P (t + a) ∧ a.gcd q ≤ t % q := by
      obtain ⟨i, si, h₁, h₃⟩ := ht
      obtain ⟨o, ho⟩ := before hq (h₁.mpr hk)
      obtain ⟨j, sj, hj, hne⟩ := h i o si (.inl ho)
      have hd : IsOffset j o := hj.resolve_left (fun hw ↦ hne (ho.unique hw))
      obtain ⟨hij, hmod, hle⟩ := ho.incidence hd hc
      exact ⟨⟨j, sj, ⟨fun _ ↦ hk, hij ∘ h₁.mpr⟩,
        hmod.trans (h₃.add_right a)⟩, le_trans hle (le_of_eq h₃)⟩
    have ha := hp.step (a := a) hq (.inl fun t ht ↦ (step t ht).1)
    have hpr : P r := ((ha.gcd hp).mod _).mpr hi
    have := (step _ hpr).2
    rw [hrq] at this
    exact hr.not_ge this
  · have step (t : ℕ) (ht : P (t + a)) : P t ∧ a.gcd q ≤ t % q := by
      obtain ⟨i, si, h₁, h₃⟩ := ht
      obtain ⟨o, ho⟩ := after hq hc (mt h₁.mp hk)
      obtain ⟨j, sj, hj, hne⟩ := h i o si (.inr ho)
      have hw : IsWrap j o := hj.resolve_right (fun hd ↦ hne (ho.unique hd))
      obtain ⟨hji, hmod, hle⟩ := hw.incidence ho hc
      have ht' : j.1.val ≡ t [MOD q] :=
        Nat.ModEq.add_right_cancel (Nat.ModEq.refl a) (hmod.symm.trans h₃)
      exact ⟨⟨j, sj, ⟨h₁.mp ∘ hji, fun hh ↦ (hk hh).elim⟩, ht'⟩,
        le_trans hle (le_of_eq ht')⟩
    have ha := hp.step (a := a) hq (.inr fun t ht ↦ (step t ht).1)
    have hpr : P r := ((ha.gcd hp).mod _).mpr hi
    have := (step r ((ha r).mpr hpr)).2
    rw [hrq] at this
    exact hr.not_ge this

end TNLean.Network.Bridge.Exchange
