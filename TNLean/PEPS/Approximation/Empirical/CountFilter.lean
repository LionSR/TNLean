/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Empirical.Count
public import TNLean.PEPS.Approximation.Empirical.Attenuation

/-!
# Filtering centered sums

The product expansion for the filter of a centered empirical mean
has no degree factor. Its projectors need commute only within this mean.
-/

@[expose] public section

namespace TNLean.PEPS.Approximation.Empirical

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L : List (Matrix ι ι ℂ)}

private theorem count_mul (hc : ∀ P ∈ L, ∀ Q ∈ L, Commute P Q)
    (hp : ∀ P ∈ L, P * P = P) (f : ℕ → ℂ) :
    L.sum * count L f = count L (fun k ↦ (k : ℂ) * f k) := by
  induction L generalizing f with
  | nil => simp [count_nil]
  | cons P L ih =>
    have pc : Commute L.sum P :=
      (Commute.list_sum_right P L fun Q hQ ↦ hc P List.mem_cons_self Q
        (List.mem_cons_of_mem P hQ)).symm
    have pp := hp P List.mem_cons_self
    specialize ih (fun X hX Y hY ↦ hc X (List.mem_cons_of_mem P hX) Y
      (List.mem_cons_of_mem P hY)) (fun X hX ↦ hp X (List.mem_cons_of_mem P hX))
    have ef : (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ) * f (k + 1)) =
        (fun k : ℕ ↦ f (k + 1)) + (fun k : ℕ ↦ (k : ℂ) * f (k + 1)) := by
      ext k
      simp [add_mul, add_comm]
    rw [List.sum_cons, count_cons, count_cons, mul_add, ← mul_assoc, ← mul_assoc,
      add_mul P L.sum, add_mul P L.sum, show P * (1 - P) = 0 by rw [mul_sub, pp, mul_one, sub_self],
      zero_add, pp, (Commute.sub_right (Commute.one_right _) pc).eq, pc.eq, add_mul,
      mul_assoc, mul_assoc, ih, ih, ef, map_add, mul_add]

private theorem count_centered (hc : ∀ P ∈ L, ∀ Q ∈ L, Commute P Q)
    (hp : ∀ P ∈ L, P * P = P) (s a : ℂ) (f : ℕ → ℂ) :
    (s • L.sum - a • (1 : Matrix ι ι ℂ)) * count L f =
      count L (fun k ↦ (s * (k : ℂ) - a) * f k) := by
  rw [sub_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul, count_mul hc hp,
    ← map_smul, ← map_smul, ← map_sub]
  congr 1
  ext k
  simp [mul_assoc, sub_mul]

private theorem count_one (L : List (Matrix ι ι ℂ)) :
    count L (fun _ ↦ 1) = 1 := by
  induction L with
  | nil => simp [count_nil]
  | cons P L ih => rw [count_cons, ih, mul_one, mul_one, sub_add_cancel]

private theorem count_attenuate (hc : ∀ P ∈ L, ∀ Q ∈ L, Commute P Q)
    (hp : ∀ P ∈ L, P * P = P) (s a : ℂ) (d : ℕ) :
    attenuate (s • L.sum - a • (1 : Matrix ι ι ℂ)) d =
      count L (fun k ↦ (1 - (s * (k : ℂ) - a) ^ 2) ^ d) := by
  unfold attenuate
  induction d with
  | zero => simp only [pow_zero, count_one]
  | succ d ih =>
    rw [pow_succ', ih, sub_mul, one_mul, sq, mul_assoc, count_centered hc hp,
      count_centered hc hp, ← map_sub]
    congr 1
    ext k
    rw [Pi.sub_apply, pow_succ' _ d, sub_mul 1, one_mul, sq, mul_assoc]

/-- At most one product term per possible count, for every degree `d`. -/
theorem attenuate_products (hc : ∀ P ∈ L, ∀ Q ∈ L, Commute P Q)
    (hp : ∀ P ∈ L, P * P = P) (s a : ℂ) (d : ℕ) :
    ∃ c : Fin (L.length + 1) → ℂ,
      attenuate (s • L.sum - a • (1 : Matrix ι ι ℂ)) d =
        ∑ j, c j • (L.map (gate (j.val : ℂ))).prod := by
  rw [count_attenuate hc hp]
  exact count_products _ _

end TNLean.PEPS.Approximation.Empirical
