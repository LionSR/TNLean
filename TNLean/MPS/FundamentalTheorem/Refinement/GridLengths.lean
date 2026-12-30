/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.GridFactors
import QICLean.Channel.KrausMap.CompletelyPositiveClosure
import Mathlib.Data.Nat.Factorization.Defs

/-!
# Length of arbitrary completely positive decompositions

For a product grid, the Choi ranks multiply exactly in every ordered
factorization. In particular, no factorization on the given virtual
space can have more nonunitary channel steps than there are qubits.
The root obstruction obtained here applies even to singular and
nonunital maps and does not need a spectrum calculation.

## References

* M. M. Wolf, J. I. Cirac, *Dividing quantum channels*,
  arXiv:math-ph/0611057, Section IV.
-/

@[expose] public section

open Matrix Finset Channel

namespace MPSTensor.LayerCut

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ
local notation "End" => Module.End ℂ Mat

private theorem cp_prod (l : List End) (hl : ∀ F ∈ l, IsCPMap F) : IsCPMap l.prod := by
  induction l with
  | nil => exact isCPMap_id
  | cons F l ih =>
    rw [List.prod_cons]
    exact (hl F List.mem_cons_self).comp (ih fun G hG ↦ hl G (List.mem_cons_of_mem _ hG))

theorem HasProductGrid.choiRank_mul {F G : End} (h : HasProductGrid ι (F * G))
    (hF : IsCPMap F) (hG : IsCPMap G) :
    Channel.choiRank F * Channel.choiRank G = 2 ^ Fintype.card ι := by
  obtain ⟨A, hl, hr⟩ := h.factors hF hG
  rw [hl.choiRank, hr.choiRank, ← pow_add, Fintype.card_coe, Fintype.card_coe,
    card_add_card_compl]

/-- **Exact product law.** The Choi ranks of the factors in any ordered
factorization multiply to the rank of the target. -/
theorem HasProductGrid.choiRank_product (l : List End) (h : HasProductGrid ι l.prod)
    (hl : ∀ F ∈ l, IsCPMap F) :
    (l.map Channel.choiRank).prod = 2 ^ Fintype.card ι := by
  induction l generalizing ι with
  | nil =>
    have he : Channel.choiRank (1 : End) ≤ 1 :=
      choiRank_le_of_hasKrausCard ⟨fun _ : Fin 1 ↦ (1 : Mat), fun X ↦ by simp⟩
    rw [List.prod_nil] at h
    rw [h.choiRank] at he
    exact (Nat.one_le_pow _ _ (by decide)).antisymm he
  | cons F l ih =>
    rw [List.prod_cons] at h
    have hc := hl F List.mem_cons_self
    have ht : ∀ G ∈ l, IsCPMap G := fun G hG ↦ hl G (List.mem_cons_of_mem _ hG)
    obtain ⟨A, hf, hg⟩ := h.factors hc (cp_prod _ ht)
    rw [List.map_cons, List.prod_cons, hf.choiRank, ih hg ht,
      ← pow_add, Fintype.card_coe, Fintype.card_coe, card_add_card_compl]

/-- A composition of nontrivial steps has length at most the number of
input qubits. A channel of Choi rank one on a square space is unitary. -/
theorem HasProductGrid.length_le (l : List End) (h : HasProductGrid ι l.prod)
    (hl : ∀ F ∈ l, IsCPMap F) (hn : ∀ F ∈ l, 1 < Channel.choiRank F) :
    l.length ≤ Fintype.card ι := by
  have he := h.choiRank_product l hl
  apply (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp
  rw [← he]
  clear he h hl
  induction l with
  | nil => simp
  | cons F l ih =>
    rw [List.length_cons, pow_succ', List.map_cons, List.prod_cons]
    exact Nat.mul_le_mul (hn F List.mem_cons_self)
      (ih fun G hG ↦ hn G (List.mem_cons_of_mem _ hG))

/-- The power attains the largest possible Choi rank. -/
theorem HasProductGrid.choiRank_pow {p : ℕ} {F : End}
    (h : HasProductGrid ι (F ^ p)) (hF : IsCPMap F) :
    Channel.choiRank F ^ p = 2 ^ Fintype.card ι := by
  rw [← List.prod_replicate] at h
  simpa only [List.map_replicate, List.prod_replicate] using
    h.choiRank_product _ (fun G hG ↦ (List.mem_replicate.mp hG).2.symm ▸ hF)

/-- Every prefix of a CP power attaining a product grid has maximal Choi rank. -/
theorem HasProductGrid.choiRank_pow_initial {p n : ℕ} {F : End}
    (h : HasProductGrid ι (F ^ p)) (hF : IsCPMap F) (hn : n ≤ p) :
    Channel.choiRank (F ^ n) = Channel.choiRank F ^ n := by
  rw [← Nat.add_sub_of_le hn, pow_add] at h
  obtain ⟨A, ha, _⟩ := h.factors (hF.pow n) (hF.pow _)
  rw [ha.choiRank, ha.choiRank_pow hF]

/-- Even a single CP root imposes an integer divisibility condition on
the number of qubits. When it exists its rank is fixed. -/
theorem HasProductGrid.root_rank {p : ℕ} {F : End}
    (h : HasProductGrid ι (F ^ p)) (hp : 0 < p) (hF : IsCPMap F) :
    p ∣ Fintype.card ι ∧ Channel.choiRank F = 2 ^ (Fintype.card ι / p) := by
  have he := h.choiRank_pow hF
  have hd : p ∣ Fintype.card ι := by
    have hf := congrArg (fun n : ℕ ↦ n.factorization 2) he
    simp only [Nat.prime_two.factorization_pow, Nat.factorization_pow, _root_.smul_apply,
      smul_eq_mul, Finsupp.single_eq_same] at hf
    exact ⟨_, hf.symm⟩
  refine ⟨hd, (pow_left_inj₀ (Nat.zero_le _) (Nat.zero_le _) hp.ne').mp ?_⟩
  rw [he, ← pow_mul, Nat.div_mul_cancel hd]

/-- Any CP root of a nonempty product grid is proper, even without a
normalization condition on the CP map. -/
theorem HasProductGrid.root_proper [Nonempty ι] {p n : ℕ} {F : End}
    (h : HasProductGrid ι (F ^ p)) (hF : IsCPMap F) (hn : n < p) :
    F ^ n ≠ F ^ p := by
  have hl : 1 < Channel.choiRank F := by
    by_contra! he
    have hb := Nat.pow_le_pow_left he p
    rw [h.choiRank_pow hF, one_pow] at hb
    exact (one_lt_pow₀ (by decide : 1 < (2 : ℕ)) Fintype.card_pos.ne').not_ge hb
  intro he
  have hr := congrArg Channel.choiRank he
  rw [h.choiRank_pow_initial hF hn.le, h.choiRank_pow_initial hF le_rfl] at hr
  exact (Nat.pow_lt_pow_right hl hn).ne hr

end MPSTensor.LayerCut
