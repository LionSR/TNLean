/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.ColouredCurrent.Anisotropic.Winding

/-!
# The exact periodic Ising law in the zero winding state
-/

@[expose] public section

noncomputable section

namespace TNLean.PEPS.ColouredCurrent.Anisotropic

namespace Weights

variable (p : Weights) {L : ℕ} [NeZero L]

local notation "T" => TorusVertex L L
local notation "B" => TorusLabelledBond L L

/-- Periodic dual spins, with the two wall directions crossing the dual bonds. -/
def wall (s : T → ZMod 2) (e : B) : ZMod 2 :=
  if e.2 then vertical s e.1 else horizontal s e.1

def occupation (d : Bool) (j : B → ZMod 2) : ℕ :=
  ∑ u : T, if j (u,d) = 0 then 0 else 1

/-- The horizontal and vertical weights of a domain wall. -/
def a : ℝ := p.n / (p.m : ℝ)

def b : ℝ := ((p.m : ℝ) - p.n) / (p.m + (p.n : ℝ))

theorem critical :
    0 < p.a ∧ p.a < 1 ∧ 0 < p.b ∧ p.b = (1 - p.a) / (1 + p.a) := by
  have hn : (0 : ℝ) < p.n := by exact_mod_cast p.pos
  have h : (p.n : ℝ) < p.m := by exact_mod_cast p.lt
  have hm := hn.trans h
  unfold a b
  refine ⟨by positivity, (div_lt_one hm).mpr h, div_pos (sub_pos.mpr h) (by positivity), ?_⟩
  rw [show 1 - (p.n : ℝ) / p.m = (p.m - (p.n : ℝ)) / p.m by field_simp,
    show 1 + (p.n : ℝ) / p.m = (p.m + (p.n : ℝ)) / p.m by field_simp]
  field_simp

/-- Unnormalized periodic Ising weight with the equal-spin factors removed. -/
def ising (s : T → ZMod 2) : ℝ :=
  p.a ^ occupation false (wall s) * p.b ^ occupation true (wall s)

/-- The directions at a site that anchor their bonds. -/
def read (σ : ManyBody.Config (p.Phys (L := L))) (e : B) : ZMod 2 :=
  if e.2 then p.parity true (p.tuple e.1 (σ e.1)).1
  else p.parity false (p.tuple e.1 (σ e.1)).2.1

omit [NeZero L] in
theorem read_record (z : p.Colouring L) : p.read (p.record z) = p.current z := by
  funext ⟨u,d⟩
  cases d <;> rfl

private theorem wall_count (s : T → ZMod 2) :
    (∑ z : p.Colouring L, if wall s = p.current z then (1 : ℝ) else 0) =
      ((p.m : ℝ) * (p.m + (p.n : ℝ))) ^ (L ^ 2) * p.ising s := by
  let f (e : B) (x : p.D e) : ℝ := if wall s e = p.parity e.2 x then 1 else 0
  have he (e : B) : (∑ x, f e x) =
      (p.even e.2 : ℝ) * (if e.2 then p.b else p.a) ^ (if wall s e = 0 then 0 else 1 : ℕ) := by
    have hm : (0 : ℝ) < p.m := by exact_mod_cast p.pos.trans p.lt
    have ht : (0 : ℝ) < p.m + (p.n : ℝ) := by positivity
    rw [Fintype.sum_sum_type]
    generalize hx : wall s e = x
    simp only [f, hx, parity, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hx2 : x = 0 ∨ x = 1 := by
      fin_cases x
      · exact Or.inl rfl
      · exact Or.inr rfl
    obtain ⟨u,d⟩ := e
    rcases hx2 with rfl|rfl <;> cases d <;>
      simp [even, odd, a, b, Nat.cast_sub p.lt.le, mul_div_cancel₀ _ hm.ne',
        mul_div_cancel₀ _ ht.ne']
  calc
    _ = ∏ e : B, ∑ x, f e x := by
      rw [Fintype.prod_sum]
      simp only [f, Finset.prod_ite_zero, Finset.prod_const_one, Finset.mem_univ,
        forall_const, funext_iff, current]
    _ = _ := by
      simp_rw [he]
      rw [Fintype.prod_prod_type]
      simp only [Fintype.prod_bool, ite_true, Bool.false_eq_true, ite_false, even,
        Nat.cast_add, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        TorusVertex, Fintype.card_prod, ZMod.card, ising, occupation, Finset.prod_pow_eq_pow_sum]
      rw [sq, mul_pow]
      ring

variable [Fact (1 < L)]

omit [NeZero L] [Fact (1 < L)] in
private theorem wall_iff (s : T → ZMod 2) (j : B → ZMod 2) :
    wall s = j ↔ horizontal s = (fun u ↦ j (u,false)) ∧
      vertical s = (fun u ↦ j (u,true)) := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl⟩
  · rintro ⟨h,v⟩
    funext ⟨u,d⟩
    cases d
    · exact congrFun h u
    · exact congrFun v u

private theorem spin_count (z : p.Colouring L) :
    (∑ s, if wall s = p.current z then (1 : ℝ) else 0) =
      2 * ‖p.state 0 (p.record z)‖ ^ 2 := by
  classical
  by_cases hz : p.allowed 0 z
  · obtain ⟨t,ht,vt⟩ := exists_potential hz.1 hz.2
    let shift (c : ZMod 2) (u : T) := t u + c
    have hi : Function.Injective shift := fun _ _ h ↦ add_left_cancel (congrFun h (0,0))
    rw [p.state_record _ _ hz, norm_one, one_pow, mul_one]
    have hs : (∑ _ : ZMod 2, (1 : ℝ)) = 2 := by simp [ZMod.card]
    rw [← hs]
    symm
    refine Fintype.sum_of_injective shift hi _ _ ?_ ?_
    · intro s hn
      refine ite_eq_right fun he ↦ ?_
      obtain ⟨hh,hv⟩ := (wall_iff _ _).mp he
      obtain ⟨c,hc⟩ := shift_of_same_current (hh.trans ht.symm) (hv.trans vt.symm)
      exact hn ⟨c,funext fun u ↦ (sub_eq_iff_eq_add'.mp (hc u)).symm⟩
    · intro c
      rw [ite_eq_left]
      refine (wall_iff _ _).mpr ⟨Eq.trans ?_ ht,Eq.trans ?_ vt⟩ <;>
        ext u <;> simp [horizontal, vertical, shift]
  · have h0 : p.state 0 (p.record z) = 0 :=
      ite_eq_right fun ⟨y,hy,h⟩ ↦ hz ((p.record_injective h) ▸ hy)
    rw [h0, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
    refine Finset.sum_eq_zero fun s _ ↦ ite_eq_right fun he ↦ hz ?_
    unfold allowed
    rw [← he]
    exact ⟨conserved_difference s, periods_difference s⟩

/-- All parity moments in the uniform zero-winding state, including its squared norm
with the constant test. The factor two counts the periodic spin lifts. -/
theorem moment_identity (f : (B → ZMod 2) → ℝ) :
    2 * (∑ σ, ‖p.state 0 σ‖ ^ 2 * f (p.read σ)) =
      ((p.m : ℝ) * (p.m + (p.n : ℝ))) ^ (L ^ 2) *
        ∑ s, p.ising s * f (wall s) := by
  classical
  have hs : (∑ z : p.Colouring L, ‖p.state 0 (p.record z)‖ ^ 2 * f (p.current z)) =
      ∑ σ, ‖p.state 0 σ‖ ^ 2 * f (p.read σ) := by
    refine Fintype.sum_of_injective _ p.record_injective _ _ ?_ ?_
    · intro σ hσ
      have h : p.state 0 σ = 0 := ite_eq_right fun ⟨z,_,he⟩ ↦ hσ ⟨z,he⟩
      simp [h]
    · intro z
      rw [read_record]
  rw [← hs, Finset.mul_sum, Finset.mul_sum]
  simp_rw [← mul_assoc, ← spin_count, ← wall_count, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
  split_ifs with he
  · rw [he]
  · simp

end Weights
end TNLean.PEPS.ColouredCurrent.Anisotropic
