/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Periodic.ClockCount

/-!
# Periodic words on all sufficiently long cycles

Write the length as a multiple of b plus a remainder. Distribute
the remainder by lengthening the first intervals by one. The word
has the smallest possible number of extra lines.
-/

@[expose] public section

namespace TNLean.PEPS.Approximation.Periodic

namespace Clock

variable {b n d : ℕ}

private def run (hb : 0 < b) (d i : ℕ) : Fin (b + 1) :=
  if i < d * (b + 1) then ⟨i % (b + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  else ⟨(i - d * (b + 1)) % b, (Nat.mod_lt _ hb).trans (Nat.lt_succ_self _)⟩

private theorem mod_step {c i : ℕ} (hc : 0 < c) (h : b ≤ c)
    {x y : Fin (b + 1)} (hx : x.val = i % c) (hy : y.val = (i + 1) % c) :
    Next x y := by
  rw [← Nat.mod_add_mod, ← hx] at hy
  have hi : x.val < c := hx.trans_lt (Nat.mod_lt i hc)
  by_cases hs : x.val + 1 = c
  · rw [hs, Nat.mod_self] at hy
    exact Or.inr ⟨hs.symm ▸ h, Fin.ext hy⟩
  · rw [Nat.mod_eq_of_lt (by omega : x.val + 1 < c)] at hy
    exact Or.inl hy.symm

private theorem run_step (hb : 0 < b) (d i : ℕ) : Next (run hb d i) (run hb d (i + 1)) := by
  by_cases h : i < d * (b + 1)
  · refine mod_step (i := i) (Nat.succ_pos b) (Nat.le_succ b) (by simp [run, h]) ?_
    by_cases h' : i + 1 < d * (b + 1)
    · simp [run, h']
    have he : i + 1 = d * (b + 1) := by omega
    simp [run, he]
  · refine mod_step (i := i - d * (b + 1)) hb le_rfl (by simp [run, h]) ?_
    have h' : ¬ i + 1 < d * (b + 1) := by omega
    simp [run, h', show i + 1 - d * (b + 1) = i - d * (b + 1) + 1 by omega]

private theorem run_wrap (hb : 0 < b) (h : d * (b + 1) ≤ n) (hm : n % b = d % b) :
    run hb d n = run hb d 0 := by
  have he : (n - d * (b + 1)) % b = 0 := by
    have hd : d * (b + 1) % b = d % b := by simp [mul_add]
    exact (Nat.modEq_iff_dvd' h).mp (hd.trans hm.symm) |>.elim fun z hz ↦
      by rw [hz, Nat.mul_mod_right]
  apply Fin.ext
  simp only [run, ite_eq_right h.not_gt, he]
  split <;> simp

variable [NeZero n]

private theorem step_wrap (hb : 0 < b) (h : d * (b + 1) ≤ n) (hm : n % b = d % b)
    (x : ZMod n) : Next (run hb d x.val) (run hb d (x + 1).val) := by
  have hx := x.val_lt
  rw [show x + 1 = ((x.val + 1 : ℕ) : ZMod n) by simp, ZMod.val_natCast]
  by_cases hi : x.val + 1 = n
  · rw [hi, Nat.mod_self, ← run_wrap hb h hm]
    simpa only [hi] using run_step hb d x.val
  · rw [Nat.mod_eq_of_lt (by omega : x.val + 1 < n)]
    exact run_step hb d x.val

private theorem long_part (hb : 0 < b) (d i : ℕ) (he : run hb d i = Fin.last b) :
    i < d * (b + 1) ∧ i % (b + 1) = b := by
  have hv := congrArg Fin.val he
  by_cases h : i < d * (b + 1)
  · exact ⟨h, by simpa only [run, ite_eq_left h, Fin.val_last] using hv⟩
  · simp only [run, ite_eq_right h, Fin.val_last] at hv
    exact ((Nat.mod_lt _ hb).ne hv).elim

/-- A legal cyclic word with the minimum possible number of extra lines.
The side bound only needs to give one ordinary interval per extra line. -/
theorem exists_minimal (hb : 0 < b) (hn : b * b ≤ n) :
    ∃ c : Clock b n, c.extra = n % b := by
  let d := n % b
  have hd : d < b := Nat.mod_lt _ hb
  have hq : d ≤ n / b := hd.le.trans ((Nat.le_div_iff_mul_le hb).mpr hn)
  have hc : d * (b + 1) ≤ n := by
    rw [mul_add, mul_one, mul_comm d b]
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left b hq) d).trans_eq (Nat.div_add_mod n b)
  have hm : n % b = d % b := (Nat.mod_eq_of_lt hd).symm
  let c : Clock b n := ⟨fun x ↦ run hb d x.val, step_wrap hb hc hm⟩
  refine ⟨c, le_antisymm ?_ c.min_extra⟩
  let f : {x // c.phase x = Fin.last b} → Fin d := fun x ↦
    ⟨x.val.val / (b + 1), (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr
      (long_part hb d _ x.property).1⟩
  have hf : Function.Injective f := by
    intro x y h
    have he : x.val.val / (b + 1) = y.val.val / (b + 1) := congrArg Fin.val h
    apply Subtype.ext
    apply ZMod.val_injective n
    have h₁ := Nat.div_add_mod x.val.val (b + 1)
    have h₂ := Nat.div_add_mod y.val.val (b + 1)
    rw [he, (long_part hb d _ x.property).2] at h₁
    rw [(long_part hb d _ y.property).2] at h₂
    exact h₁.symm.trans h₂
  exact (Fintype.card_le_of_injective f hf).trans_eq (Fintype.card_fin d)

end Clock

end TNLean.PEPS.Approximation.Periodic
