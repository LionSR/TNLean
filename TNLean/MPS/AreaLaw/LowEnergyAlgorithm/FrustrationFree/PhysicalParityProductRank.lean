/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.FrustrationFree.PhysicalFrustrationFreeTruncation
import QICLean.Algebra.OperatorSchmidt.Bounds
import QICLean.ManyBody.Entropy.Filter.ChainEnergy
import QICLean.ManyBody.Sites.OperatorSchmidtRank

/-!
# Cut ranks of the actual physical parity products

Only one nearest-neighbour factor can cross a site cut, and only one
parity contains that factor. The two actual parity products therefore
have total operator Schmidt rank at most `q²+1`. All ranks are derived
from the actual local supports. No projection or positivity is required.

Source: ALVV, arXiv:1602.08828v2, `thm:FF-tH`, lines 1543--1568.

It also contains the following results.

* `TNLean.MPS.AreaLaw.operatorSchmidtRank_physicalFrustrationFreeTruncation_le`: corrected cut rank
  of the actual regional truncation.
-/

@[expose] public section

open ManyBody (card_interval_le interval mem_interval)
open Matrix

section PhysicalParityProductRank

namespace TNLean.MPS.AreaLaw

variable {L q : ℕ}

local notation "T" => Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
local notation "C" => fun k ↦ ManyBody.cutOperator (X := fun _ ↦ Fin q) (interval L 0 k)

private noncomputable abbrev parityPrefix
    (Φ : ManyBody.BondInteraction L q) (p n : ℕ) :=
  ContinuousLinearMap.complementProd
    (fun j ↦ if hj : j < L - 1 then if j % 2 = p then T (Φ.term ⟨j, hj⟩) else 0 else 0) n

private noncomputable def parityFactor
    (Φ : ManyBody.BondInteraction L q) (p n : ℕ) :=
  if hn : n < L - 1 then if n % 2 = p then 1 - Φ.term ⟨n, hn⟩ else 1 else 1

private theorem toEuclideanCLM_symm_one :
    (T).symm 1 = (1 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) := map_one (T).symm

private theorem parityPrefix_zero (Φ : ManyBody.BondInteraction L q) (p : ℕ) :
    (T).symm (parityPrefix Φ p 0) = 1 :=
  (congrArg (T).symm (ContinuousLinearMap.complementProd_zero _)).trans toEuclideanCLM_symm_one

private theorem parityPrefix_succ
    (Φ : ManyBody.BondInteraction L q) (p n : ℕ) :
    (T).symm (parityPrefix Φ p (n + 1)) =
      parityFactor Φ p n * (T).symm (parityPrefix Φ p n) := by
  rw [parityPrefix, ContinuousLinearMap.complementProd_succ, map_mul]
  congr 1
  unfold parityFactor
  split_ifs
  · rw [map_sub, toEuclideanCLM_symm_one, StarAlgEquiv.symm_apply_apply]
  · rw [sub_zero, toEuclideanCLM_symm_one]
  · rw [sub_zero, toEuclideanCLM_symm_one]

private theorem operatorSchmidtRank_cut_one_le (k : ℕ) :
    operatorSchmidtRank (C k (1 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)) ≤ 1 := by
  classical
  change operatorSchmidtRank
    (Matrix.reindexAlgEquiv ℂ ℂ (ManyBody.cutEquiv (fun _ ↦ Fin q) (interval L 0 k)) 1) ≤ 1
  rw [map_one]
  exact
    (operatorSchmidtRank_one_le (a := (ManyBody.RegionConfig (fun _ ↦ Fin q) (interval L 0 k)))
      (b := ((v : {v : Fin L // v ∉ interval L 0 k}) → Fin q)))

private theorem interval_one_sided_of_not_crossing (i : Fin (L - 1)) (k : ℕ)
    (hcross : i.val + 1 ≠ k) :
    interval L i.val (i.val + 2) ⊆ interval L 0 k ∨
      Disjoint (interval L i.val (i.val + 2)) (interval L 0 k) := by
  by_cases hleft : i.val + 1 < k
  · left
    intro v hv
    simp only [mem_interval, Nat.zero_le, true_and] at *
    omega
  · right
    apply Finset.disjoint_left.mpr
    intro v hv hk
    simp only [mem_interval, Nat.zero_le, true_and] at *
    omega

private theorem isSupportedOn_bond_complement
    (Φ : ManyBody.BondInteraction L q) (i : Fin (L - 1)) :
    ManyBody.IsSupportedOn (X := fun _ ↦ Fin q)
      (1 - Φ.term i) (interval L i.val (i.val + 2)) := by
  change _ ∈ ManyBody.supportedOperators _ _
  classical
  exact sub_mem
    (one_mem (ManyBody.supportedOperators _ _))
    (Φ.mem i)

private theorem parityFactor_rank_le_one
    (Φ : ManyBody.BondInteraction L q) (p n k : ℕ)
    (hno : n + 1 ≠ k ∨ n % 2 ≠ p) :
    operatorSchmidtRank (C k (parityFactor Φ p n)) ≤ 1 := by
  classical
  unfold parityFactor
  split_ifs with hn hp
  · exact (isSupportedOn_bond_complement Φ ⟨n, hn⟩).operatorSchmidtRank_cutOperator_le_one
      (interval_one_sided_of_not_crossing ⟨n, hn⟩ k
        (hno.elim id (fun hne ↦ False.elim (hne hp))))
  · exact operatorSchmidtRank_cut_one_le k
  · exact operatorSchmidtRank_cut_one_le k

private theorem parityFactor_rank_le_sq (hq : 1 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (p n k : ℕ) :
    operatorSchmidtRank (C k (parityFactor Φ p n)) ≤ q ^ 2 := by
  classical
  unfold parityFactor
  split_ifs with hn hp
  · exact (isSupportedOn_bond_complement Φ ⟨n, hn⟩).operatorSchmidtRank_cutOperator_le_pow_card
      hq |>.trans (Nat.pow_le_pow_right hq ((card_interval_le _ _).trans (by omega)))
  · exact (operatorSchmidtRank_cut_one_le k).trans (one_le_pow₀ hq)
  · exact (operatorSchmidtRank_cut_one_le k).trans (one_le_pow₀ hq)

private theorem parityPrefix_rank_le_one
    (Φ : ManyBody.BondInteraction L q) (p n k : ℕ)
    (hno : ∀ j < n, j + 1 ≠ k ∨ j % 2 ≠ p) :
    operatorSchmidtRank (C k ((T).symm (parityPrefix Φ p n))) ≤ 1 := by
  classical
  induction n with
  | zero =>
    rw [parityPrefix_zero]
    exact operatorSchmidtRank_cut_one_le k
  | succ n ih =>
    rw [parityPrefix_succ]
    dsimp only
    rw [Entropy.cutOperator_mul]
    exact (operatorSchmidtRank_mul_le _ _).trans
      ((Nat.mul_le_mul (parityFactor_rank_le_one Φ p n k
        (hno n (Nat.lt_succ_self n)))
        (ih fun j hj ↦ hno j (Nat.lt_succ_of_lt hj))).trans_eq (by norm_num))

private theorem parityPrefix_rank_le_sq (hq : 1 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (p n k : ℕ) :
    operatorSchmidtRank (C k ((T).symm (parityPrefix Φ p n))) ≤ q ^ 2 := by
  classical
  induction n with
  | zero =>
    rw [parityPrefix_zero]
    exact (operatorSchmidtRank_cut_one_le k).trans (one_le_pow₀ hq)
  | succ n ih =>
    rw [parityPrefix_succ]
    dsimp only
    rw [Entropy.cutOperator_mul]
    by_cases hcross : n + 1 = k
    · have hbefore := parityPrefix_rank_le_one Φ p n k
        (fun j hj ↦ Or.inl (by omega))
      exact (operatorSchmidtRank_mul_le _ _).trans
        ((Nat.mul_le_mul (parityFactor_rank_le_sq hq Φ p n k) hbefore).trans_eq
          (Nat.mul_one _))
    · exact (operatorSchmidtRank_mul_le _ _).trans
        ((Nat.mul_le_mul (parityFactor_rank_le_one Φ p n k (Or.inl hcross)) ih).trans_eq
          (Nat.one_mul _))

/-- The actual parity product has cut rank at most the local dimension
squared. The unique possible crossing factor is derived from its support. -/
theorem operatorSchmidtRank_physicalParityProduct_le_sq (hq : 1 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (p k : ℕ) :
    operatorSchmidtRank (C k ((T).symm (physicalParityProduct Φ p))) ≤ q ^ 2 := by
  exact parityPrefix_rank_le_sq hq Φ p (L - 1) k

/-- The parity not containing the possible crossing bond has rank at most
one. This also includes cuts beyond the chain and empty configuration spaces. -/
theorem operatorSchmidtRank_physicalParityProduct_le_one
    (Φ : ManyBody.BondInteraction L q) (p k : ℕ) (hp : (k - 1) % 2 ≠ p) :
    operatorSchmidtRank (C k ((T).symm (physicalParityProduct Φ p))) ≤ 1 := by
  apply parityPrefix_rank_le_one Φ p (L - 1) k
  intro j _
  by_cases hj : j + 1 = k
  · have heq : j = k - 1 := by omega
    exact Or.inr (by simpa only [heq] using hp)
  · exact Or.inl hj

/-- The sum of the two actual parity-product ranks is at most `q²+1`.
No decomposition, rank, commutation or projection hypothesis is supplied. -/
theorem sum_operatorSchmidtRank_physicalParityProduct_le (hq : 1 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (k : ℕ) :
    operatorSchmidtRank (C k ((T).symm (physicalParityProduct Φ 0))) +
      operatorSchmidtRank (C k ((T).symm (physicalParityProduct Φ 1))) ≤ q ^ 2 + 1 := by
  by_cases hp : (k - 1) % 2 = 0
  · exact Nat.add_le_add (operatorSchmidtRank_physicalParityProduct_le_sq hq Φ 0 k)
      (operatorSchmidtRank_physicalParityProduct_le_one Φ 1 k (by omega))
  · have h0 := operatorSchmidtRank_physicalParityProduct_le_one Φ 0 k hp
    have h1 := operatorSchmidtRank_physicalParityProduct_le_sq hq Φ 1 k
    omega

end TNLean.MPS.AreaLaw

end PhysicalParityProductRank

section PhysicalFrustrationFreeRank

/-!
## Corrected cut rank of the actual regional truncation

The actual exterior sum and the two actual parity products give a uniform
operator Schmidt rank bound `q²+3`. No decomposition, rank, positivity or
projection hypothesis is supplied.

**Local fix (false additive constant):** The printed `q²+2` in ALVV,
arXiv:1602.08828v2, `thm:FF-tH`, lines 1543--1568, is false on
nondegenerate frustration-free data. The corrected bound here retains
both exterior sums and the noncrossing parity product. The counterexample
and correction are recorded in `docs/paper-gaps/alvv16_frustration_free_truncation_rank.tex`.
-/

open scoped BigOperators Kronecker

namespace TNLean.MPS.AreaLaw

variable {L q : ℕ}

local notation "T" => Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q)
local notation "C" => fun k ↦ ManyBody.cutOperator (X := fun _ ↦ Fin q) (interval L 0 k)

private noncomputable def outsidePiece
    (Φ : ManyBody.BondInteraction L q) (a b : ℕ)
    (P : Fin (L - 1) → Prop) : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := by
  classical
  exact ∑ i, if ¬ (a ≤ i.val ∧ i.val + 1 < b) ∧ P i then Φ.term i else 0

private theorem isSupportedOn_outsidePiece
    (Φ : ManyBody.BondInteraction L q) (a b : ℕ)
    (P : Fin (L - 1) → Prop) (S : Finset (Fin L))
    (hside : ∀ i, P i → interval L i.val (i.val + 2) ⊆ S) :
    ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) (outsidePiece Φ a b P) S := by
  change _ ∈ ManyBody.supportedOperators _ _
  classical
  unfold outsidePiece
  apply sum_mem
  intro i _
  split_ifs with hi
  · exact ((Φ.mem i).mono (hside i hi.2))
  · exact zero_mem _

private theorem outside_sum_split
    (Φ : ManyBody.BondInteraction L q) (a b k : ℕ) :
    (∑ i, if a ≤ i.val ∧ i.val + 1 < b then 0 else Φ.term i) =
      outsidePiece Φ a b (fun i ↦ i.val + 1 < k) +
      outsidePiece Φ a b (fun i ↦ k ≤ i.val) +
      outsidePiece Φ a b (fun i ↦ i.val + 1 = k) := by
  classical
  unfold outsidePiece
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> first | (simp only [add_zero, zero_add]; done) | (exfalso; omega)

private theorem outside_crossing_eq_zero
    (Φ : ManyBody.BondInteraction L q) (a b k : ℕ)
    (hno : ¬ ∃ i : Fin (L - 1), ¬ (a ≤ i.val ∧ i.val + 1 < b) ∧ i.val + 1 = k) :
    outsidePiece Φ a b (fun i ↦ i.val + 1 = k) = 0 := by
  classical
  unfold outsidePiece
  apply Finset.sum_eq_zero
  intro i _
  exact ite_eq_right (fun hi ↦ hno ⟨i, hi⟩)

private theorem outside_crossing_eq_term
    (Φ : ManyBody.BondInteraction L q) (a b k : ℕ)
    (i : Fin (L - 1)) (hout : ¬ (a ≤ i.val ∧ i.val + 1 < b)) (hcross : i.val + 1 = k) :
    outsidePiece Φ a b (fun j ↦ j.val + 1 = k) = Φ.term i := by
  classical
  unfold outsidePiece
  rw [Finset.sum_eq_single i]
  · exact ite_eq_left ⟨hout, hcross⟩
  · intro j _ hji
    apply ite_eq_right
    intro hj
    exact hji (Fin.ext (by omega))
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

private theorem outside_left_supported
    (Φ : ManyBody.BondInteraction L q) (a b k : ℕ) :
    ManyBody.IsSupportedOn (X := fun _ ↦ Fin q)
      (outsidePiece Φ a b (fun i ↦ i.val + 1 < k)) (interval L 0 k) := by
  apply isSupportedOn_outsidePiece Φ a b _ _
  intro i hi v hv
  simp only [mem_interval, Nat.zero_le, true_and] at *
  omega

private theorem outside_right_supported
    (Φ : ManyBody.BondInteraction L q) (a b k : ℕ) :
    ManyBody.IsSupportedOn (X := fun _ ↦ Fin q)
      (outsidePiece Φ a b (fun i ↦ k ≤ i.val)) (interval L 0 k)ᶜ := by
  apply isSupportedOn_outsidePiece Φ a b _ _
  intro i hi v hv
  simp only [Finset.mem_compl, mem_interval, Nat.zero_le, true_and] at *
  omega

/-- The actual regional truncation has operator Schmidt rank at most
`q²+3` at every site cut in positive local dimension. This corrects the
false additive constant in ALVV `thm:FF-tH`; see the module note. -/
private theorem physicalFrustrationFreeTruncation_rank_le_of_pos (hq : 1 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (a b k : ℕ) :
    operatorSchmidtRank (C k (physicalFrustrationFreeTruncation Φ a b)) ≤ q ^ 2 + 3 := by
  classical
  let cut := reindexAlgEquiv ℂ ℂ (ManyBody.cutEquiv (fun _ ↦ Fin q) (interval L 0 k))
  let HL := outsidePiece Φ a b (fun i ↦ i.val + 1 < k)
  let HR := outsidePiece Φ a b (fun i ↦ k ≤ i.val)
  let HC := outsidePiece Φ a b (fun i ↦ i.val + 1 = k)
  let Q := fun p ↦ (T).symm (physicalParityProduct
    (Φ.restrict fun i ↦ a ≤ i.val ∧ i.val + 1 < b) p)
  let U := ManyBody.supportedOperators (fun _ ↦ Fin q) (interval L 0 k : Finset (Fin L))
  let V := ManyBody.supportedOperators (fun _ ↦ Fin q) ((interval L 0 k)ᶜ : Finset (Fin L))
  have hHL : HL ∈ U :=
    (outside_left_supported Φ a b k)
  have hHR : HR ∈ V :=
    (outside_right_supported Φ a b k)
  have hU1 : (1 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) ∈ U :=
    (one_mem (ManyBody.supportedOperators (fun _ ↦ Fin q) (interval L 0 k)))
  have hV1 : (1 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) ∈ V :=
    (one_mem (ManyBody.supportedOperators (fun _ ↦ Fin q) (interval L 0 k)ᶜ))
  have hdisjoint : Disjoint (interval L 0 k)ᶜ (interval L 0 k) :=
    Finset.disjoint_left.mpr (fun _ hv hw ↦ (Finset.mem_compl.mp hv) hw)
  have heq : physicalFrustrationFreeTruncation Φ a b =
      HL + HR + HC + 1 + 1 - Q 0 - Q 1 := by
    rw [physicalFrustrationFreeTruncation, outside_sum_split Φ a b k, map_sub, map_sub,
      toEuclideanCLM_symm_one]
    change HL + HR + HC + (1 - Q 0) + (1 - Q 1) = _
    abel
  change operatorSchmidtRank (cut (physicalFrustrationFreeTruncation Φ a b)) ≤ q ^ 2 + 3
  by_cases hcross : ∃ i : Fin (L - 1), ¬ (a ≤ i.val ∧ i.val + 1 < b) ∧ i.val + 1 = k
  · obtain ⟨i, hout, hik⟩ := hcross
    have hside : b ≤ k ∨ k ≤ a := by omega
    have hQleft (hb : b ≤ k) (p : ℕ) : Q p ∈ U := by
      apply (isSupportedOn_regionalParityProduct Φ a b p).mono
      intro v hv
      simp only [mem_interval, Nat.zero_le, true_and] at *
      omega
    have hQright (ha : k ≤ a) (p : ℕ) : Q p ∈ V := by
      apply (isSupportedOn_regionalParityProduct Φ a b p).mono
      intro v hv
      simp only [Finset.mem_compl, mem_interval, Nat.zero_le, true_and] at *
      omega
    let X := if b ≤ k then HL + 1 + 1 - Q 0 - Q 1 else HL
    let Y := if b ≤ k then HR else HR + 1 + 1 - Q 0 - Q 1
    have hX : X ∈ U := by
      dsimp only [X]
      split_ifs with hb
      · exact sub_mem (sub_mem (add_mem (add_mem hHL hU1) hU1)
          (hQleft hb 0)) (hQleft hb 1)
      · exact hHL
    have hY : Y ∈ V := by
      dsimp only [Y]
      split_ifs with hb
      · exact hHR
      · have ha : k ≤ a := by omega
        exact sub_mem (sub_mem (add_mem (add_mem hHR hV1) hV1)
          (hQright ha 0)) (hQright ha 1)
    have hXrank : operatorSchmidtRank (cut X) ≤ 1 :=
      ManyBody.IsSupportedOn.operatorSchmidtRank_cutOperator_le_one (A := interval L 0 k)
        hX
        (Or.inl (Finset.Subset.refl _))
    have hYrank : operatorSchmidtRank (cut Y) ≤ 1 :=
      ManyBody.IsSupportedOn.operatorSchmidtRank_cutOperator_le_one (A := interval L 0 k)
        hY
        (Or.inr hdisjoint)
    have hterm : operatorSchmidtRank (cut (Φ.term i)) ≤ q ^ 2 :=
      (Φ.mem i).operatorSchmidtRank_cutOperator_le_pow_card (A := interval L 0 k) hq |>.trans
        (Nat.pow_le_pow_right hq ((card_interval_le _ _).trans (by omega)))
    have hdecomp : physicalFrustrationFreeTruncation Φ a b = X + Y + Φ.term i := by
      rw [heq, show HC = Φ.term i from outside_crossing_eq_term Φ a b k i hout hik]
      dsimp only [X, Y]
      split_ifs <;> abel
    rw [hdecomp, map_add, map_add]
    have h := (operatorSchmidtRank_add_le (cut X + cut Y) (cut (Φ.term i))).trans
      (Nat.add_le_add_right (operatorSchmidtRank_add_le (cut X) (cut Y)) _)
    omega
  · have hQ := sum_operatorSchmidtRank_physicalParityProduct_le hq
      (Φ.restrict fun i ↦ a ≤ i.val ∧ i.val + 1 < b) k
    change operatorSchmidtRank (cut (Q 0)) + operatorSchmidtRank (cut (Q 1)) ≤ q ^ 2 + 1 at hQ
    let X := HL + 1 + 1
    have hX : X ∈ U := add_mem (add_mem hHL hU1) hU1
    have hXrank : operatorSchmidtRank (cut X) ≤ 1 :=
      ManyBody.IsSupportedOn.operatorSchmidtRank_cutOperator_le_one (A := interval L 0 k)
        hX
        (Or.inl (Finset.Subset.refl _))
    have hHRrank : operatorSchmidtRank (cut HR) ≤ 1 :=
      ManyBody.IsSupportedOn.operatorSchmidtRank_cutOperator_le_one (A := interval L 0 k)
        hHR
        (Or.inr hdisjoint)
    have hdecomp : cut (physicalFrustrationFreeTruncation Φ a b) =
        cut X + cut HR + (-1 : ℂ) • cut (Q 0) + (-1 : ℂ) • cut (Q 1) := by
      rw [heq, show HC = 0 from outside_crossing_eq_zero Φ a b k hcross]
      simp only [X, map_add, map_sub, map_zero, neg_one_smul]
      abel
    rw [hdecomp]
    have hneg0 := operatorSchmidtRank_smul_le (-1 : ℂ) (cut (Q 0))
    have hneg1 := operatorSchmidtRank_smul_le (-1 : ℂ) (cut (Q 1))
    have hbase := operatorSchmidtRank_add_le (cut X) (cut HR)
    have hadd0 := operatorSchmidtRank_add_le (cut X + cut HR) ((-1 : ℂ) • cut (Q 0))
    have hadd1 := operatorSchmidtRank_add_le
      (cut X + cut HR + (-1 : ℂ) • cut (Q 0)) ((-1 : ℂ) • cut (Q 1))
    omega

/-- The actual regional frustration-free truncation has cut rank at most
`q²+3`, including empty intervals, endpoint cuts, zero local dimension
and the empty chain. All bounds are derived from the actual supported
terms and parity products; no decomposition or rank premise is supplied.
This is the corrected rank assertion of ALVV `thm:FF-tH`, as recorded
in `docs/paper-gaps/alvv16_frustration_free_truncation_rank.tex`. -/
theorem operatorSchmidtRank_physicalFrustrationFreeTruncation_le
    (Φ : ManyBody.BondInteraction L q) (a b k : ℕ) :
    operatorSchmidtRank (C k (physicalFrustrationFreeTruncation Φ a b)) ≤ q ^ 2 + 3 := by
  classical
  by_cases hq : 1 ≤ q
  · exact physicalFrustrationFreeTruncation_rank_le_of_pos hq Φ a b k
  have hq0 : q = 0 := by omega
  subst q
  have hzero : physicalFrustrationFreeTruncation Φ a b = 0 := by
    by_cases hL : L = 0
    · subst L
      have hP (Ψ : ManyBody.BondInteraction 0 0) (p : ℕ) : physicalParityProduct Ψ p = 1 :=
        ContinuousLinearMap.complementProd_zero _
      rw [physicalFrustrationFreeTruncation, hP, hP, sub_self, map_zero, add_zero, add_zero]
      exact Fin.sum_univ_zero _
    · have hLpos : 0 < L := by omega
      let : IsEmpty (Fin L → Fin 0) := ⟨fun σ ↦ Fin.elim0 (σ ⟨0, hLpos⟩)⟩
      exact Subsingleton.elim _ _
  rw [hzero]
  have hz : ManyBody.IsSupportedOn (X := fun _ ↦ Fin 0)
      (0 : Matrix (Fin L → Fin 0) (Fin L → Fin 0) ℂ) ∅ := by
    change _ ∈ ManyBody.supportedOperators _ _
    exact (zero_mem _)
  exact (hz.operatorSchmidtRank_cutOperator_le_one (A := interval L 0 k)
    (Or.inl (Finset.empty_subset _))).trans (by decide : 1 ≤ 0 ^ 2 + 3)

end TNLean.MPS.AreaLaw

end PhysicalFrustrationFreeRank
