/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.CappedSums
public import TNLean.MPS.Examples.PVBS.DickeWindowCounts

/-!
# How many translated windows lose a particle?

Count a loss only when it changes the occupation capped at `m`. This
gives a bound proportional to `m` even on densely occupied states.
-/

@[expose] public section

open Finset ManyBody Fin.CommRing

namespace MPSTensor.Dicke

variable {N K L : ℕ} [NeZero N]

private theorem sum_capped_weight (hL : L ≤ N) (σ : Fin N → Fin 2) (m : ℕ) :
    (∑ a, min (weight (σ ∘ ringWindow hL a)) m) =
      (Equiv.addRight (1 : Fin N)).cappedSum (fun i ↦ (σ i).val) m L := by
  have he (a : Fin N) (j : ℕ) : ((Equiv.addRight (1 : Fin N))^[j] a) = a + j := by
    induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply', ih]; simp [add_assoc]
  have hj (j : Fin L) : Fin.castLE hL j = (j.val : Fin N) :=
    Fin.ext (by simp [Fin.val_natCast, Nat.mod_eq_of_lt (j.isLt.trans_le hL)])
  refine sum_congr rfl fun a _ ↦ ?_
  simp only [weight_eq_sum_val, Function.comp_apply, ringWindow_apply, hj, he]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (σ (a + j)).val)]

/-- **Uniform count of exceptional windows.** The charge cap may be
chosen independently of the total charge, the range and the ring size. -/
theorem card_capped_weight_loss (hK : K ≤ L) (hL : L ≤ N) (σ : Fin N → Fin 2) (m : ℕ) :
    L * #{a | min (weight (σ ∘ ringWindow (hK.trans hL) a)) m <
      min (weight (σ ∘ ringWindow hL a)) m} ≤ (L - K) * (N * m) := by
  have ht (a : Fin N) : min (weight (σ ∘ ringWindow (hK.trans hL) a)) m ≤
      min (weight (σ ∘ ringWindow hL a)) m :=
    min_le_min (weight_comp_embedding_le (σ ∘ ringWindow hL a) (Fin.castLEEmb hK)) le_rfl
  have h := (Equiv.addRight (1 : Fin N)).cappedSum_loss (fun i ↦ (σ i).val) m hK
  rw [← sum_capped_weight hL, ← sum_capped_weight (hK.trans hL), Fintype.card_fin,
    ← sum_tsub_distrib univ (fun a _ ↦ ht a)] at h
  refine le_trans (Nat.mul_le_mul_left L ?_) h
  rw [← Nat.cast_id (Finset.card _), ← sum_boole]
  exact sum_le_sum fun a _ ↦ by split <;> omega

end MPSTensor.Dicke
