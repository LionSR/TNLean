/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Columns
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Length bounds from the stable image of one letter

If `X ∈ S` is not nilpotent and `X^m` has stabilized at rank `r`,
then `m + Dr - 1 + (D-r)` letters suffice. In particular the bound is
`D + (D-1) rank X`, at most `D(D-1)+1` when `X` is singular.

Project sharpening of arXiv:0909.5347, `main.tex`, lines 593–682.
Start counting at the empty word and propagate all `r` column directions
together. No Jordan decomposition or splitting field is needed.
-/

@[expose] public section

noncomputable section

open Module LinearMap Wielandt

namespace MPSTensor.WordGrowth

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

variable {P X : End F V} {S : Submodule F (End F V)} {k m n N : ℕ}

/-- A self-transition saturates in at most `D rank P - 1` steps. -/
theorem Follows.self_full (ht : Follows P X P) (hX : X ∈ S) (hp : P ≠ 0)
    (hd : 2 ≤ finrank F V) (hN : 0 < N) (he : S ^ N = ⊤)
    (hn : finrank F V * finrank F (range P) ≤ n + 1) :
    (S ^ n).map (postcomp V P) = range (postcomp V P) := by
  exact full_of_transitions (fun _ : Unit ↦ P) (fun _ ↦ hp) _root_.id (fun _ ↦ X) (fun _ ↦ hX)
    (fun _ ↦ ht) hd hN he {()} (fun _ hi ↦ hi) n (by simpa [add_comm] using hn) () (by simp)

/-- Rank loss before stabilization bounds its cost in letters. -/
theorem exists_stable_power (X : End F V) :
    ∃ m : ℕ, 0 < m ∧ m + finrank F (range (X ^ m)) ≤ finrank F (range X) + 1 ∧
      range (X ^ (m + 1)) = range (X ^ m) := by
  by_contra! h
  have hl (m : ℕ) (hm : 0 < m) :
      m + finrank F (range (X ^ m)) ≤ finrank F (range X) + 1 := by
    induction m, hm using Nat.le_induction with
    | base => rw [pow_one, add_comm]
    | succ m hm ih =>
      have ht : range (X ^ (m + 1)) < range (X ^ m) :=
        lt_of_le_of_ne (by rw [pow_succ]; exact range_comp_le_range X (X ^ m)) (h m hm ih)
      have := Submodule.finrank_lt_finrank_of_lt ht
      omega
  have := hl (finrank F (range X) + 2) (by omega)
  omega

omit [Module.Finite F V] in
/-- A stabilized power is a self-transition along the original letter. -/
theorem follows_power (h : range (X ^ (m + 1)) = range (X ^ m)) :
    Follows (X ^ m) X (X ^ m) := by
  rw [pow_succ] at h
  refine ⟨h, ?_⟩
  change ker (X ^ m) ≤ ker (X ^ m * X)
  rw [← pow_succ, pow_succ']
  exact ker_le_ker_comp (X ^ m) X

/-- A stable image reached at length `m` costs `m + Dr - 1 + D - r`
letters in total. The observation need only have a self-transition. -/
theorem full_of_self_transition (hd : 2 ≤ finrank F V) (hN : 0 < N) (he : S ^ N = ⊤)
    (hp : P ≠ 0) (hm : P ∈ S ^ m) (hX : X ∈ S) (ht : Follows P X P)
    (hk : m + finrank F V * finrank F (range P) + (finrank F V - finrank F (range P)) ≤
      k + 1) : S ^ k = ⊤ := by
  have hr : 0 < finrank F (range P) :=
    Nat.pos_of_ne_zero (fun h ↦ hp (range_eq_bot.mp (Submodule.finrank_eq_zero.mp h)))
  let n := finrank F V * finrank F (range P) - 1
  have hn := ht.self_full hX hp hd hN he (n := n) (by unfold n; omega)
  have hs := full_of_observation hN he hp hm hn (k := finrank F V - finrank F (range P))
    (by omega)
  have hpos := hd.trans (Nat.le_mul_of_pos_right (finrank F V) hr)
  exact submodule_pow_eq_top_of_le (by unfold n; omega) hs (by unfold n; omega)

/-- A non-nilpotent letter of rank `R` gives a threshold `D + (D-1)R`.
For bounded rank this grows only linearly in the bond dimension. -/
theorem full_of_rank (hd : 2 ≤ finrank F V) (hN : 0 < N) (he : S ^ N = ⊤)
    (hX : X ∈ S) (hn : ¬IsNilpotent X)
    (hk : finrank F V + (finrank F V - 1) * finrank F (range X) ≤ k) : S ^ k = ⊤ := by
  obtain ⟨m, hm, hr, hs⟩ := exists_stable_power X
  refine full_of_self_transition hd hN he (fun h ↦ hn ⟨m, h⟩) (S.pow_mem_pow hX m) hX
    (follows_power hs) ?_
  have hle := Submodule.finrank_le (range (X ^ m))
  generalize finrank F V = d at *
  generalize finrank F (range X) = R at *
  generalize finrank F (range (X ^ m)) = r at *
  have : d - 1 + 1 = d := by omega
  have : d - r + r = d := by omega
  nlinarith [show r ≤ R by omega]

/-- The companion threshold holds whenever a singular non-nilpotent letter
is available. This includes arbitrary linear combinations of the generators. -/
theorem full_of_singular (hd : 2 ≤ finrank F V) (hN : 0 < N) (he : S ^ N = ⊤)
    (hX : X ∈ S) (hn : ¬IsNilpotent X) (hu : ¬IsUnit X)
    (hk : finrank F V * (finrank F V - 1) + 1 ≤ k) : S ^ k = ⊤ := by
  have hlt := Submodule.finrank_lt (mt (isUnit_iff_range_eq_top X).mpr hu)
  apply full_of_rank hd hN he hX hn
  have hh := Nat.mul_le_mul_left (finrank F V - 1)
    (show finrank F (range X) ≤ finrank F V - 1 by omega)
  nlinarith [show finrank F V - 1 + 1 = finrank F V by omega]

end MPSTensor.WordGrowth
