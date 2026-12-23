/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.PingPongWordAlgebra
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.OperatorMPOFromCutRank
import QICLean.Algebra.OperatorSchmidt.Basic
import QICLean.Algebra.OperatorSchmidt.Bounds
import QICLean.ManyBody.Sites.OperatorSchmidtRank

/-!
# Core Ping-Pong MPO, gap splitting, and word expansion

This module builds the core Hermitian positive semidefinite Ping-Pong matrix product operator
`pingPongCoreMPO` of open-boundary bond dimension `B` (for every `B ≥ 2` and `q ≥ 2`), proves
both its positive semidefiniteness and its open-boundary MPO bond bound `B`, and establishes the
gap-splitting interleaving count `2 ^ |A ∩ B|` together with the exact single-site product
expansion of every word in the core Hamiltonian `pingPongCoreHam = H_M + h_L + h_R`.

## References

Supporting the `B ≥ 2` refutation of the printed `B ^ k` middle-bond bound of ALVV,
arXiv:1602.08828v2, Proposition 5.7 (`prop:Cheby-AGSP-eff`, lines 1311–1333); documented in
`docs/paper-gaps/alvv16_chebyshev_middle_bond.tex`.
-/

open ManyBody (interval mem_interval)
open Matrix
open scoped BigOperators ComplexOrder Kronecker Matrix

noncomputable section

namespace TNLean.MPS.AreaLaw

/-! ## Word splitting into inter-core gaps and `2 ^ |A ∩ B|` interleaving count -/

private def splitGaps : List (Fin 3) → List (List Bool)
  | [] => [[]]
  | 0 :: tl => [] :: splitGaps tl
  | 1 :: tl =>
    match splitGaps tl with
    | [] => [[false]]
    | g :: gs => (false :: g) :: gs
  | 2 :: tl =>
    match splitGaps tl with
    | [] => [[true]]
    | g :: gs => (true :: g) :: gs

private theorem fin3_cases (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  fin_cases a <;> simp

private theorem splitGaps_ne_nil (l : List (Fin 3)) : splitGaps l ≠ [] := by
  induction l with
  | nil => simp [splitGaps]
  | cons a tl ih =>
    rcases fin3_cases a with rfl | rfl | rfl
    · simp [splitGaps]
    · cases h : splitGaps tl with
      | nil => exact absurd h ih
      | cons g gs => simp [splitGaps, h]
    · cases h : splitGaps tl with
      | nil => exact absurd h ih
      | cons g gs => simp [splitGaps, h]

private theorem splitGaps_length (l : List (Fin 3)) :
    (splitGaps l).length = l.count 0 + 1 := by
  induction l with
  | nil => simp [splitGaps]
  | cons a tl ih =>
    rcases fin3_cases a with rfl | rfl | rfl
    · simp [splitGaps, ih]
    · cases h : splitGaps tl with
      | nil => exact absurd h (splitGaps_ne_nil tl)
      | cons g gs =>
        simp only [splitGaps, h, List.length_cons, List.count_cons, beq_iff_eq] at ih ⊢
        simpa using ih
    · cases h : splitGaps tl with
      | nil => exact absurd h (splitGaps_ne_nil tl)
      | cons g gs =>
        simp only [splitGaps, h, List.length_cons, List.count_cons, beq_iff_eq] at ih ⊢
        simpa using ih

private theorem splitGaps_sum_length (l : List (Fin 3)) :
    l.count 0 + ((splitGaps l).map List.length).sum = l.length := by
  induction l with
  | nil => simp [splitGaps]
  | cons a tl ih =>
    rcases fin3_cases a with rfl | rfl | rfl
    · simp [splitGaps]; omega
    · cases h : splitGaps tl with
      | nil => exact absurd h (splitGaps_ne_nil tl)
      | cons g gs =>
        simp only [splitGaps, h, List.map_cons, List.sum_cons, List.length_cons,
          List.count_cons, beq_iff_eq] at ih ⊢
        have h10 : (1 : Fin 3) ≠ 0 := by decide
        simp only [h10, ↓reduceIte, add_zero] at ih ⊢
        omega
    · cases h : splitGaps tl with
      | nil => exact absurd h (splitGaps_ne_nil tl)
      | cons g gs =>
        simp only [splitGaps, h, List.map_cons, List.sum_cons, List.length_cons,
          List.count_cons, beq_iff_eq] at ih ⊢
        have h20 : (2 : Fin 3) ≠ 0 := by decide
        simp only [h20, ↓reduceIte, add_zero] at ih ⊢
        omega

private def joinGaps : List (List Bool) → List (Fin 3)
  | [] => []
  | [g] => g.map fun b ↦ if b then (2 : Fin 3) else 1
  | g :: gs => (g.map fun b ↦ if b then (2 : Fin 3) else 1) ++ (0 : Fin 3) :: joinGaps gs

private theorem joinGaps_cons_cons (g₁ g₂ : List Bool) (gs : List (List Bool)) :
    joinGaps (g₁ :: g₂ :: gs) =
      (g₁.map fun b ↦ if b then (2 : Fin 3) else 1) ++
        (0 : Fin 3) :: joinGaps (g₂ :: gs) := rfl

private theorem joinGaps_splitGaps (l : List (Fin 3)) : joinGaps (splitGaps l) = l := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    rcases fin3_cases a with rfl | rfl | rfl
    · cases h : splitGaps tl with
      | nil => exact absurd h (splitGaps_ne_nil tl)
      | cons g gs =>
        rw [splitGaps, h, joinGaps_cons_cons]
        simp only [List.map_nil, List.nil_append]
        rw [← h, ih]
    · cases h : splitGaps tl with
      | nil => exact absurd h (splitGaps_ne_nil tl)
      | cons g gs =>
        rw [splitGaps, h]
        cases gs with
        | nil =>
          simp only [joinGaps, List.map_cons, Bool.false_eq_true, ↓reduceIte]
          rw [h] at ih
          simpa [joinGaps] using ih
        | cons g₂ gs₂ =>
          rw [joinGaps_cons_cons]
          simp only [List.map_cons, Bool.false_eq_true, ↓reduceIte, List.cons_append]
          rw [h] at ih
          simpa [joinGaps_cons_cons] using ih
    · cases h : splitGaps tl with
      | nil => exact absurd h (splitGaps_ne_nil tl)
      | cons g gs =>
        rw [splitGaps, h]
        cases gs with
        | nil =>
          simp only [joinGaps, List.map_cons, ↓reduceIte]
          rw [h] at ih
          simpa [joinGaps] using ih
        | cons g₂ gs₂ =>
          rw [joinGaps_cons_cons]
          simp only [List.map_cons, ↓reduceIte, List.cons_append]
          rw [h] at ih
          simpa [joinGaps_cons_cons] using ih

private theorem splitGaps_joinGaps {gs : List (List Bool)} (hne : gs ≠ []) :
    splitGaps (joinGaps gs) = gs := by
  induction gs with
  | nil => exact absurd rfl hne
  | cons g gs ih =>
    cases gs with
    | nil =>
      simp only [joinGaps]
      induction g with
      | nil => rfl
      | cons b tl ihtl =>
        cases b <;> simp [splitGaps, ihtl]
    | cons g₂ gs₂ =>
      rw [joinGaps_cons_cons]
      have ih' : splitGaps (joinGaps (g₂ :: gs₂)) = g₂ :: gs₂ := ih (List.cons_ne_nil _ _)
      induction g with
      | nil => simp [splitGaps, ih']
      | cons b tl ihtl => cases b <;> simp [splitGaps, ihtl]

/-- Number of left-pin letters (`1`) in gap `u` of a ternary word `l : List (Fin 3)`. -/
def gapLeftCount (l : List (Fin 3)) (u : Fin (l.count 0 + 1)) : ℕ :=
  ((splitGaps l)[u.val]'(by rw [splitGaps_length]; exact u.isLt)).count false

/-- Number of right-pin letters (`2`) in gap `u` of a ternary word `l : List (Fin 3)`. -/
def gapRightCount (l : List (Fin 3)) (u : Fin (l.count 0 + 1)) : ℕ :=
  ((splitGaps l)[u.val]'(by rw [splitGaps_length]; exact u.isLt)).count true

private theorem list_bool_count_false_add_true (g : List Bool) :
    g.count false + g.count true = g.length := by
  induction g with
  | nil => simp
  | cons b tl ih => cases b <;> simp <;> omega

/-- The length of a ternary word equals its core count plus all left and right gap counts. -/
theorem sum_gap_counts_eq_length (l : List (Fin 3)) :
    l.count 0 + (∑ u : Fin (l.count 0 + 1), gapLeftCount l u) +
      (∑ u : Fin (l.count 0 + 1), gapRightCount l u) = l.length := by
  have hsum :
      (∑ u : Fin (l.count 0 + 1), gapLeftCount l u) +
        (∑ u : Fin (l.count 0 + 1), gapRightCount l u) =
      ((splitGaps l).map List.length).sum := by
    rw [← Finset.sum_add_distrib]
    have h1 : ∑ u : Fin (l.count 0 + 1), (gapLeftCount l u + gapRightCount l u) =
        ∑ u : Fin (splitGaps l).length, ((splitGaps l)[u.val]).length := by
      refine Fintype.sum_equiv (finCongr (splitGaps_length l).symm) _ _ fun u ↦ ?_
      simp only [gapLeftCount, gapRightCount, finCongr_apply, Fin.val_cast]
      exact list_bool_count_false_add_true _
    rw [h1]
    have h2 : ((splitGaps l).map List.length).sum =
        ∑ u : Fin (splitGaps l).length, ((splitGaps l)[u.val]).length := by
      rw [← List.sum_ofFn]
      congr 1
      apply List.ext_getElem <;> simp
    rw [h2]
  have htot := splitGaps_sum_length l
  omega

/-- The number of ternary words of length `j + 4 * s` with `j` core letters, single left-pin
letters at `A`, and single right-pin letters at `B` equals `2 ^ |A ∩ B|`. -/
theorem card_interleaving_words {j s : ℕ}
    (A B : Finset (Fin (j + 1))) (hA : A.card = 2 * s) (hB : B.card = 2 * s) :
    (Finset.univ.filter fun z : Fin (j + 4 * s) → Fin 3 ↦
      ∃ hc : (List.ofFn z).count 0 = j,
        (∀ u : Fin (j + 1), gapLeftCount (List.ofFn z) (Fin.cast (by omega) u) =
          if u ∈ A then 1 else 0) ∧
        (∀ u : Fin (j + 1), gapRightCount (List.ofFn z) (Fin.cast (by omega) u) =
          if u ∈ B then 1 else 0)).card = 2 ^ (A ∩ B).card := by
  classical
  let GapOpt (u : Fin (j + 1)) : Finset (List Bool) :=
    if u ∈ A then
      if u ∈ B then {[false, true], [true, false]} else {[false]}
    else
      if u ∈ B then {[true]} else {[]}
  have hGapCard (u : Fin (j + 1)) : (GapOpt u).card = if u ∈ A ∩ B then 2 else 1 := by
    by_cases huA : u ∈ A <;> by_cases huB : u ∈ B <;>
      simp [GapOpt, huA, huB, Finset.mem_inter]
  have hGapMem (u : Fin (j + 1)) (g : List Bool) :
      g ∈ GapOpt u ↔
        g.count false = (if u ∈ A then 1 else 0) ∧
          g.count true = (if u ∈ B then 1 else 0) := by
    have hlen := list_bool_count_false_add_true g
    by_cases huA : u ∈ A <;> by_cases huB : u ∈ B
    · simp only [GapOpt, huA, huB, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl) <;> decide
      · rintro ⟨hf, ht⟩
        match g with
        | [] => simp at hf
        | [a] => cases a <;> simp at hf ht
        | [a, b] => cases a <;> cases b <;> simp_all
        | a :: b :: c :: tl =>
          have hge : 3 ≤ (a :: b :: c :: tl).length := by simp
          omega
    · simp only [GapOpt, huA, huB, ↓reduceIte, Finset.mem_singleton]
      constructor
      · rintro rfl; decide
      · rintro ⟨hf, ht⟩
        match g with
        | [] => simp at hf
        | [a] => cases a <;> simp_all
        | a :: b :: tl =>
          have hge : 2 ≤ (a :: b :: tl).length := by simp
          omega
    · simp only [GapOpt, huA, huB, ↓reduceIte, Finset.mem_singleton]
      constructor
      · rintro rfl; decide
      · rintro ⟨hf, ht⟩
        match g with
        | [] => simp at ht
        | [a] => cases a <;> simp_all
        | a :: b :: tl =>
          have hge : 2 ≤ (a :: b :: tl).length := by simp
          omega
    · simp only [GapOpt, huA, huB, ↓reduceIte, Finset.mem_singleton]
      constructor
      · rintro rfl; decide
      · rintro ⟨hf, ht⟩
        match g with
        | [] => rfl
        | a :: tl => cases a <;> simp at hf ht
  let Sprod : Finset ((u : Fin (j + 1)) → List Bool) := Fintype.piFinset GapOpt
  have hSprod_card : Sprod.card = 2 ^ (A ∩ B).card := by
    rw [Fintype.card_piFinset]
    simp_rw [hGapCard, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [← hSprod_card]
  refine Finset.card_bij
    (fun z hz ↦ fun u : Fin (j + 1) ↦
      (splitGaps (List.ofFn z))[u.val]'(by
        have hc := (Finset.mem_filter.mp hz).2.choose
        rw [splitGaps_length, hc]; exact u.isLt)) ?_ ?_ ?_
  · intro z hz
    rw [Fintype.mem_piFinset]
    intro u
    rw [hGapMem]
    obtain ⟨hc, hL, hR⟩ := (Finset.mem_filter.mp hz).2
    exact ⟨by simpa [gapLeftCount] using hL u, by simpa [gapRightCount] using hR u⟩
  · intro z₁ hz₁ z₂ hz₂ hEq
    have hsplit : splitGaps (List.ofFn z₁) = splitGaps (List.ofFn z₂) := by
      have hc₁ := (Finset.mem_filter.mp hz₁).2.choose
      have hc₂ := (Finset.mem_filter.mp hz₂).2.choose
      apply List.ext_getElem
      · rw [splitGaps_length, splitGaps_length, hc₁, hc₂]
      · intro i hi₁ _
        have hi : i < j + 1 := by rw [splitGaps_length, hc₁] at hi₁; exact hi₁
        exact congrFun hEq ⟨i, hi⟩
    have hl : List.ofFn z₁ = List.ofFn z₂ := by
      rw [← joinGaps_splitGaps (List.ofFn z₁), ← joinGaps_splitGaps (List.ofFn z₂), hsplit]
    funext i
    have hi := congrArg (fun l : List (Fin 3) ↦ l[i.val]?) hl
    simpa [List.getElem?_ofFn, i.isLt] using hi
  · intro f hf
    rw [Fintype.mem_piFinset] at hf
    let gs : List (List Bool) := List.ofFn f
    let l : List (Fin 3) := joinGaps gs
    have hgs_ne : gs ≠ [] := by simp [gs]
    have hsg : splitGaps l = gs := splitGaps_joinGaps hgs_ne
    have hcount0 : l.count 0 = j := by
      have hl := splitGaps_length l
      rw [hsg] at hl
      simp only [gs, List.length_ofFn] at hl
      omega
    have hL (u : Fin (j + 1)) : gapLeftCount l (Fin.cast (by omega) u) =
        if u ∈ A then 1 else 0 := by
      have hmem := (hGapMem u (f u)).mp (hf u)
      have hget : (splitGaps l)[u.val]'(by rw [splitGaps_length]; omega) = f u := by
        simp only [hsg, gs, List.getElem_ofFn]
      simpa only [gapLeftCount, Fin.val_cast, hget] using hmem.1
    have hR (u : Fin (j + 1)) : gapRightCount l (Fin.cast (by omega) u) =
        if u ∈ B then 1 else 0 := by
      have hmem := (hGapMem u (f u)).mp (hf u)
      have hget : (splitGaps l)[u.val]'(by rw [splitGaps_length]; omega) = f u := by
        simp only [hsg, gs, List.getElem_ofFn]
      simpa only [gapRightCount, Fin.val_cast, hget] using hmem.2
    have hlen : l.length = j + 4 * s := by
      have htot := sum_gap_counts_eq_length l
      have hsumL : ∑ u : Fin (l.count 0 + 1), gapLeftCount l u = 2 * s := by
        rw [← (finCongr (show j + 1 = l.count 0 + 1 by omega)).sum_comp]
        simp_rw [finCongr_apply, hL, Finset.sum_boole, Finset.filter_mem_eq_inter,
          Finset.univ_inter, Nat.cast_id, hA]
      have hsumR : ∑ u : Fin (l.count 0 + 1), gapRightCount l u = 2 * s := by
        rw [← (finCongr (show j + 1 = l.count 0 + 1 by omega)).sum_comp]
        simp_rw [finCongr_apply, hR, Finset.sum_boole, Finset.filter_mem_eq_inter,
          Finset.univ_inter, Nat.cast_id, hB]
      omega
    let z : Fin (j + 4 * s) → Fin 3 := fun i ↦ l[i.val]'(by omega)
    have hz_eq : List.ofFn z = l := by
      apply List.ext_getElem
      · simp [hlen]
      · intro i hi _; simp [z]
    refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · refine ⟨by rw [hz_eq]; exact hcount0, fun u ↦ ?_, fun u ↦ ?_⟩
      · have hLu := hL u
        simpa only [gapLeftCount, Fin.val_cast, hz_eq] using hLu
      · have hRu := hR u
        simpa only [gapRightCount, Fin.val_cast, hz_eq] using hRu
    · funext u
      simp only [hz_eq, hsg, gs, List.getElem_ofFn]

/-! ## Core Ping-Pong MPO, Hamiltonian, and word expansion -/

/-- Total number of sites in the core Ping-Pong MPO for bond dimension `B` and degree `k`. -/
def pingPongCoreLen (B k : ℕ) : ℕ :=
  2 * wordSiteCount 2 k + 2 * wordSiteCount B k + 2

/-- Midpoint cut index splitting the core Ping-Pong chain into two equal halves. -/
def pingPongMidCut (B k : ℕ) : ℕ :=
  1 + wordSiteCount 2 k + wordSiteCount B k

private def pingPongCoreFactor {q : ℕ} (hq : 2 ≤ q) (B k : ℕ)
    (α : Fin 2) (b : Fin B) (β : Fin 2) (v : Fin (pingPongCoreLen B k)) :
    Matrix (Fin q) (Fin q) ℂ :=
  let NL := wordSiteCount 2 k
  let NM := wordSiteCount B k
  if v.val = 0 then pinProj hq α
  else if v.val < 1 + NL then coneMat hq α.val
  else if v.val < 1 + NL + 2 * NM then coneMat hq b.val
  else if v.val < 1 + 2 * NL + 2 * NM then coneMat hq β.val
  else pinProj hq β

/-- The core Hermitian positive semidefinite Ping-Pong MPO `H_M` on `pingPongCoreLen B k` sites. -/
def pingPongCoreMPO {q : ℕ} (hq : 2 ≤ q) (B k : ℕ) :
    Matrix (Fin (pingPongCoreLen B k) → Fin q) (Fin (pingPongCoreLen B k) → Fin q) ℂ :=
  ∑ α : Fin 2, ∑ b : Fin B, ∑ β : Fin 2,
    singleSiteProductOp (pingPongCoreFactor hq B k α b β)

private theorem posSemidef_finset_sum {ι α : Type*}
    (s : Finset ι) (f : ι → Matrix α α ℂ) (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- The core Ping-Pong MPO is Hermitian positive semidefinite. -/
theorem pingPongCoreMPO_posSemidef {q : ℕ} (hq : 2 ≤ q) (B k : ℕ) :
    (pingPongCoreMPO hq B k).PosSemidef := by
  refine posSemidef_finset_sum _ _ fun α _ ↦ posSemidef_finset_sum _ _ fun b _ ↦
    posSemidef_finset_sum _ _ fun β _ ↦ ?_
  let NL := wordSiteCount 2 k
  let NM := wordSiteCount B k
  let F : Fin (pingPongCoreLen B k) → Matrix (Fin q) (Fin q) ℂ := fun v ↦
    if v.val = 0 then pinProj hq α
    else if v.val < 1 + NL then coneFactorC hq α.val
    else if v.val < 1 + NL + 2 * NM then coneFactorC hq b.val
    else if v.val < 1 + 2 * NL + 2 * NM then coneFactorC hq β.val
    else pinProj hq β
  have hfac : singleSiteProductOp (pingPongCoreFactor hq B k α b β) =
      singleSiteProductOp F * (singleSiteProductOp F)ᴴ := by
    have hconj : (singleSiteProductOp F)ᴴ = singleSiteProductOp (fun v ↦ (F v)ᴴ) := by
      ext σ τ
      simp only [Matrix.conjTranspose_apply, singleSiteProductOp, star_prod]
    rw [hconj, singleSiteProductOp_mul]
    congr 1
    funext v
    simp only [pingPongCoreFactor, F]
    split_ifs
    · exact pinProj_eq_mul_conjTranspose hq α
    · exact coneMat_eq_factor_mul_conjTranspose hq α.val
    · exact coneMat_eq_factor_mul_conjTranspose hq b.val
    · exact coneMat_eq_factor_mul_conjTranspose hq β.val
    · exact pinProj_eq_mul_conjTranspose hq β
  rw [hfac]
  exact Matrix.posSemidef_self_mul_conjTranspose _

private theorem kronecker_sum_right {α β ι : Type*} [Fintype ι]
    (A : Matrix α α ℂ) (B : ι → Matrix β β ℂ) :
    A ⊗ₖ (∑ i : ι, B i) = ∑ i : ι, A ⊗ₖ B i := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

private theorem kronecker_sum_left {α β ι : Type*} [Fintype ι]
    (A : ι → Matrix α α ℂ) (B : Matrix β β ℂ) :
    (∑ i : ι, A i) ⊗ₖ B = ∑ i : ι, A i ⊗ₖ B := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

/-- For every `B ≥ 2`, the core Ping-Pong MPO has open-boundary matrix product bond dimension
at most `B`. -/
theorem pingPongCoreMPO_isOpenMPS {q B : ℕ} (hq : 2 ≤ q) (hB : 2 ≤ B) (k : ℕ) :
    IsOpenMPS (pingPongCoreLen B k) (q * q) B (fun w ↦ pingPongCoreMPO hq B k
      (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).1)
      (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).2)) := by
  classical
  rw [MPOTensor.isOpenMPS_paired_iff_internal_operatorSchmidtRank_le]
  intro cut _hcut0 _hcutN
  let N := pingPongCoreLen B k
  let S := interval N 0 cut
  let NL := wordSiteCount 2 k
  let NM := wordSiteCount B k
  have hcutProd (O : Fin N → Matrix (Fin q) (Fin q) ℂ) :
      ManyBody.cutOperator (X := fun _ ↦ Fin q) S (singleSiteProductOp O) =
        singleSiteProductOp (fun v : S ↦ O v.val) ⊗ₖ
          singleSiteProductOp (fun v : {v : Fin N // v ∉ S} ↦ O v.val) := by
    ext ⟨σL, σR⟩ ⟨τL, τR⟩
    simp only [ManyBody.cutOperator, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, singleSiteProductOp]
    rw [← Finset.prod_mul_prod_compl S, ← Finset.prod_coe_sort S, ← Finset.prod_coe_sort Sᶜ]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine Finset.prod_congr rfl fun v _ ↦ ?_
      simp [ManyBody.cutEquiv, v.property]
    · refine Fintype.prod_equiv (Equiv.subtypeEquivRight fun v ↦ Finset.mem_compl)
        _ _ fun v ↦ ?_
      have hv : v.val ∉ S := Finset.mem_compl.mp v.property
      simp [ManyBody.cutEquiv, hv]
      rfl
  let φ := Matrix.reindexAlgEquiv ℂ ℂ (ManyBody.cutEquiv (fun _ : Fin N ↦ Fin q) S)
  change Matrix.operatorSchmidtRank (φ (pingPongCoreMPO hq B k)) ≤ B
  have hsum : φ (pingPongCoreMPO hq B k) =
      ∑ α : Fin 2, ∑ b : Fin B, ∑ β : Fin 2,
        singleSiteProductOp (fun v : S ↦ pingPongCoreFactor hq B k α b β v.val) ⊗ₖ
          singleSiteProductOp
            (fun v : {v : Fin N // v ∉ S} ↦ pingPongCoreFactor hq B k α b β v.val) := by
    simp only [pingPongCoreMPO, map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun β _ ↦ hcutProd _
  rw [hsum]
  by_cases hc1 : cut ≤ 1 + NL
  · let Lfac : Fin 2 → Matrix (S → Fin q) (S → Fin q) ℂ := fun α ↦
      singleSiteProductOp fun v : S ↦
        if v.val.val = 0 then pinProj hq α else coneMat hq α.val
    let Rfac : Fin 2 → Matrix ({v : Fin N // v ∉ S} → Fin q)
        ({v : Fin N // v ∉ S} → Fin q) ℂ := fun α ↦
      ∑ b : Fin B, ∑ β : Fin 2,
        singleSiteProductOp fun v : {v : Fin N // v ∉ S} ↦
          pingPongCoreFactor hq B k α b β v.val
    have hfac :
        (∑ α : Fin 2, ∑ b : Fin B, ∑ β : Fin 2,
          singleSiteProductOp (fun v : S ↦ pingPongCoreFactor hq B k α b β v.val) ⊗ₖ
            singleSiteProductOp
              (fun v : {v : Fin N // v ∉ S} ↦ pingPongCoreFactor hq B k α b β v.val)) =
          ∑ α : Fin 2, Lfac α ⊗ₖ Rfac α := by
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      have hL (b : Fin B) (β : Fin 2) :
          singleSiteProductOp (fun v : S ↦ pingPongCoreFactor hq B k α b β v.val) =
            Lfac α := by
        congr 1; funext v
        have hv : v.val.val < 1 + NL := lt_of_lt_of_le (mem_interval.mp v.property).2 hc1
        simp [pingPongCoreFactor, NL, hv]
      simp_rw [hL, Rfac, kronecker_sum_right]
    rw [hfac]
    exact (Matrix.operatorSchmidtRank_le_of_hasOperatorSchmidtDecomposition
      ⟨Lfac, Rfac, rfl⟩).trans hB
  · by_cases hc2 : cut ≤ 1 + NL + 2 * NM
    · let Lfac : Fin B → Matrix (S → Fin q) (S → Fin q) ℂ := fun b ↦
        ∑ α : Fin 2, singleSiteProductOp fun v : S ↦
          if v.val.val = 0 then pinProj hq α
          else if v.val.val < 1 + NL then coneMat hq α.val
          else coneMat hq b.val
      let Rfac : Fin B → Matrix ({v : Fin N // v ∉ S} → Fin q)
          ({v : Fin N // v ∉ S} → Fin q) ℂ := fun b ↦
        ∑ β : Fin 2, singleSiteProductOp fun v : {v : Fin N // v ∉ S} ↦
          if v.val.val < 1 + NL + 2 * NM then coneMat hq b.val
          else if v.val.val < 1 + 2 * NL + 2 * NM then coneMat hq β.val
          else pinProj hq β
      have hfac :
          (∑ α : Fin 2, ∑ b : Fin B, ∑ β : Fin 2,
            singleSiteProductOp (fun v : S ↦ pingPongCoreFactor hq B k α b β v.val) ⊗ₖ
              singleSiteProductOp
                (fun v : {v : Fin N // v ∉ S} ↦ pingPongCoreFactor hq B k α b β v.val)) =
            ∑ b : Fin B, Lfac b ⊗ₖ Rfac b := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hL (α : Fin 2) (β : Fin 2) :
            singleSiteProductOp (fun v : S ↦ pingPongCoreFactor hq B k α b β v.val) =
              singleSiteProductOp fun v : S ↦
                if v.val.val = 0 then pinProj hq α
                else if v.val.val < 1 + NL then coneMat hq α.val
                else coneMat hq b.val := by
          congr 1; funext v
          have hv : v.val.val < 1 + NL + 2 * NM :=
            lt_of_lt_of_le (mem_interval.mp v.property).2 hc2
          simp [pingPongCoreFactor, NL, NM, hv]
        have hR (α : Fin 2) (β : Fin 2) :
            singleSiteProductOp
                (fun v : {v : Fin N // v ∉ S} ↦ pingPongCoreFactor hq B k α b β v.val) =
              singleSiteProductOp fun v : {v : Fin N // v ∉ S} ↦
                if v.val.val < 1 + NL + 2 * NM then coneMat hq b.val
                else if v.val.val < 1 + 2 * NL + 2 * NM then coneMat hq β.val
                else pinProj hq β := by
          congr 1; funext v
          have hvge : cut ≤ v.val.val := by
            have hnot : ¬(0 ≤ v.val.val ∧ v.val.val < cut) := mt mem_interval.mpr v.property
            omega
          have h1 : v.val.val ≠ 0 := by omega
          have h2 : ¬v.val.val < 1 + NL := by omega
          simp [pingPongCoreFactor, NL, NM, h1, h2]
        simp_rw [hL, hR, Lfac, Rfac, kronecker_sum_left, kronecker_sum_right]
      rw [hfac]
      exact Matrix.operatorSchmidtRank_le_of_hasOperatorSchmidtDecomposition ⟨Lfac, Rfac, rfl⟩
    · let Lfac : Fin 2 → Matrix (S → Fin q) (S → Fin q) ℂ := fun β ↦
        ∑ α : Fin 2, ∑ b : Fin B,
          singleSiteProductOp fun v : S ↦ pingPongCoreFactor hq B k α b β v.val
      let Rfac : Fin 2 → Matrix ({v : Fin N // v ∉ S} → Fin q)
          ({v : Fin N // v ∉ S} → Fin q) ℂ := fun β ↦
        singleSiteProductOp fun v : {v : Fin N // v ∉ S} ↦
          if v.val.val < 1 + 2 * NL + 2 * NM then coneMat hq β.val else pinProj hq β
      have hfac :
          (∑ α : Fin 2, ∑ b : Fin B, ∑ β : Fin 2,
            singleSiteProductOp (fun v : S ↦ pingPongCoreFactor hq B k α b β v.val) ⊗ₖ
              singleSiteProductOp
                (fun v : {v : Fin N // v ∉ S} ↦ pingPongCoreFactor hq B k α b β v.val)) =
            ∑ β : Fin 2, Lfac β ⊗ₖ Rfac β := by
        have hR (α : Fin 2) (b : Fin B) (β : Fin 2) :
            singleSiteProductOp
                (fun v : {v : Fin N // v ∉ S} ↦ pingPongCoreFactor hq B k α b β v.val) =
              Rfac β := by
          congr 1; funext v
          have hvge : cut ≤ v.val.val := by
            have hnot : ¬(0 ≤ v.val.val ∧ v.val.val < cut) := mt mem_interval.mpr v.property
            omega
          have h1 : v.val.val ≠ 0 := by omega
          have h2 : ¬v.val.val < 1 + NL := by omega
          have h3 : ¬v.val.val < 1 + NL + 2 * NM := by omega
          simp [pingPongCoreFactor, NL, NM, h1, h2, h3]
        simp_rw [hR]
        calc
          ∑ α : Fin 2, ∑ b : Fin B, ∑ β : Fin 2,
              singleSiteProductOp
                (fun v : S ↦ pingPongCoreFactor hq B k α b β v.val) ⊗ₖ Rfac β
              = ∑ α : Fin 2, ∑ β : Fin 2, ∑ b : Fin B,
                  singleSiteProductOp
                    (fun v : S ↦ pingPongCoreFactor hq B k α b β v.val) ⊗ₖ Rfac β :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ β : Fin 2, ∑ α : Fin 2, ∑ b : Fin B,
                  singleSiteProductOp
                    (fun v : S ↦ pingPongCoreFactor hq B k α b β v.val) ⊗ₖ Rfac β :=
                Finset.sum_comm
          _ = ∑ β : Fin 2, Lfac β ⊗ₖ Rfac β := by
                refine Finset.sum_congr rfl fun β _ ↦ ?_
                simp only [Lfac, kronecker_sum_left]
      rw [hfac]
      exact (Matrix.operatorSchmidtRank_le_of_hasOperatorSchmidtDecomposition
        ⟨Lfac, Rfac, rfl⟩).trans hB

/-- Left endpoint single-site projection on the core Ping-Pong chain. -/
def pingPongLeftPin {q : ℕ} (hq : 2 ≤ q) (B k : ℕ) :
    Matrix (Fin (pingPongCoreLen B k) → Fin q) (Fin (pingPongCoreLen B k) → Fin q) ℂ :=
  singleSiteProductOp fun v : Fin (pingPongCoreLen B k) ↦
    if v.val = 0 then pinWindowOp hq else 1

/-- Right endpoint single-site projection on the core Ping-Pong chain. -/
def pingPongRightPin {q : ℕ} (hq : 2 ≤ q) (B k : ℕ) :
    Matrix (Fin (pingPongCoreLen B k) → Fin q) (Fin (pingPongCoreLen B k) → Fin q) ℂ :=
  singleSiteProductOp fun v : Fin (pingPongCoreLen B k) ↦
    if v.val = pingPongCoreLen B k - 1 then pinWindowOp hq else 1

/-- The core Ping-Pong Hamiltonian `H_core = H_M + h_L + h_R`. -/
def pingPongCoreHam {q : ℕ} (hq : 2 ≤ q) (B k : ℕ) :
    Matrix (Fin (pingPongCoreLen B k) → Fin q) (Fin (pingPongCoreLen B k) → Fin q) ℂ :=
  pingPongCoreMPO hq B k + pingPongLeftPin hq B k + pingPongRightPin hq B k

/-- The three summands `![H_M, h_L, h_R]` of the core Ping-Pong Hamiltonian. -/
def pingPongCoreTerm {q : ℕ} (hq : 2 ≤ q) (B k : ℕ) :
    Fin 3 → Matrix (Fin (pingPongCoreLen B k) → Fin q)
      (Fin (pingPongCoreLen B k) → Fin q) ℂ :=
  ![pingPongCoreMPO hq B k, pingPongLeftPin hq B k, pingPongRightPin hq B k]

/-- Single-site operator matrix at site `v` produced by a ternary word `l` and branch words
`(α, w, β)`. -/
def pingPongWordSiteMat {q : ℕ} (hq : 2 ≤ q) (B k : ℕ) (l : List (Fin 3))
    (α : Fin (l.count 0) → Fin 2) (w : Fin (l.count 0) → Fin B)
    (β : Fin (l.count 0) → Fin 2) (v : Fin (pingPongCoreLen B k)) :
    Matrix (Fin q) (Fin q) ℂ :=
  let NL := wordSiteCount 2 k
  let NM := wordSiteCount B k
  if v.val = 0 then pinGapProduct hq α (gapLeftCount l)
  else if v.val < 1 + NL then wordProdMat hq (List.ofFn fun i ↦ (α i).val)
  else if v.val < 1 + NL + 2 * NM then wordProdMat hq (List.ofFn fun i ↦ (w i).val)
  else if v.val < 1 + 2 * NL + 2 * NM then wordProdMat hq (List.ofFn fun i ↦ (β i).val)
  else pinGapProduct hq β (gapRightCount l)

private theorem pinGapProduct_cons_zero {q m m' : ℕ} (hq : 2 ≤ q) (hm : m' = m + 1)
    (a₀ : Fin 2) (α : Fin m → Fin 2) (μ : Fin (m + 1) → ℕ) (μ' : Fin (m' + 1) → ℕ)
    (h0 : μ' 0 = 0)
    (hsucc : ∀ t : Fin (m + 1), μ' ⟨t.val + 1, by omega⟩ = μ t) :
    pinProj hq a₀ * pinGapProduct hq α μ =
      pinGapProduct hq
        (fun i : Fin m' ↦ Fin.cons (α := fun _ ↦ Fin 2) a₀ α (Fin.cast hm i)) μ' := by
  subst hm
  simp only [pinGapProduct, h0, pow_zero, Matrix.one_mul, List.ofFn_succ, List.prod_cons,
    Fin.cast_refl]
  rw [← Matrix.mul_assoc]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine congrArg₂ (· * ·) ?_ ?_
    · simp
    · congr 1
      exact (hsucc 0).symm
  · congr 1
    congr 1
    funext t
    simp only [id_eq, Fin.cons_succ]
    congr 2
    exact (hsucc t.succ).symm

/-- Exact single-site product expansion of any ordered product of core Hamiltonian summands. -/
theorem prod_pingPongCoreTerm_eq_sum {q : ℕ} (hq : 2 ≤ q) (B k : ℕ) (l : List (Fin 3)) :
    (l.map (pingPongCoreTerm hq B k)).prod =
      ∑ α : Fin (l.count 0) → Fin 2, ∑ w : Fin (l.count 0) → Fin B,
        ∑ β : Fin (l.count 0) → Fin 2,
          singleSiteProductOp (pingPongWordSiteMat hq B k l α w β) := by
  induction l with
  | nil =>
    change 1 = ∑ α : Fin 0 → Fin 2, ∑ w : Fin 0 → Fin B, ∑ β : Fin 0 → Fin 2,
      singleSiteProductOp (pingPongWordSiteMat hq B k [] α w β)
    have huniq2 : ∀ f : Fin 0 → Fin 2, f = Fin.elim0 := fun f ↦ funext fun i ↦ Fin.elim0 i
    have huniqB : ∀ f : Fin 0 → Fin B, f = Fin.elim0 := fun f ↦ funext fun i ↦ Fin.elim0 i
    rw [Finset.sum_eq_single Fin.elim0 (fun _ _ h ↦ absurd (huniq2 _) h)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single Fin.elim0 (fun _ _ h ↦ absurd (huniqB _) h)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single Fin.elim0 (fun _ _ h ↦ absurd (huniq2 _) h)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [← singleSiteProductOp_one]
    congr 1; funext v
    simp only [pingPongWordSiteMat, pinGapProduct, wordProdMat, gapLeftCount, gapRightCount,
      splitGaps]
    split_ifs <;> simp
  | cons a tl ih =>
    rw [List.map_cons, List.prod_cons, ih]
    rcases fin3_cases a with rfl | rfl | rfl
    · have hcnt : ((0 : Fin 3) :: tl).count 0 = tl.count 0 + 1 := by simp
      change pingPongCoreMPO hq B k * _ = _
      rw [pingPongCoreMPO]
      simp_rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum, singleSiteProductOp_mul]
      let e2 : Fin 2 × (Fin (tl.count 0) → Fin 2) ≃
          (Fin (((0 : Fin 3) :: tl).count 0) → Fin 2) :=
        (Fin.consEquiv (fun _ ↦ Fin 2)).trans
          (Equiv.arrowCongr (finCongr hcnt.symm) (Equiv.refl _))
      let eB : Fin B × (Fin (tl.count 0) → Fin B) ≃
          (Fin (((0 : Fin 3) :: tl).count 0) → Fin B) :=
        (Fin.consEquiv (fun _ ↦ Fin B)).trans
          (Equiv.arrowCongr (finCongr hcnt.symm) (Equiv.refl _))
      conv_rhs => rw [← e2.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun α₀ _ ↦ ?_
      have hreord :
          (∑ b₀ : Fin B, ∑ β₀ : Fin 2, ∑ α : Fin (tl.count 0) → Fin 2,
              ∑ w : Fin (tl.count 0) → Fin B, ∑ β : Fin (tl.count 0) → Fin 2,
                singleSiteProductOp (fun v ↦
                  pingPongCoreFactor hq B k α₀ b₀ β₀ v *
                    pingPongWordSiteMat hq B k tl α w β v)) =
            ∑ α : Fin (tl.count 0) → Fin 2, ∑ b₀ : Fin B,
              ∑ w : Fin (tl.count 0) → Fin B,
                ∑ β₀ : Fin 2, ∑ β : Fin (tl.count 0) → Fin 2,
                  singleSiteProductOp (fun v ↦
                    pingPongCoreFactor hq B k α₀ b₀ β₀ v *
                      pingPongWordSiteMat hq B k tl α w β v) := by
        conv_lhs =>
          arg 2; ext b₀; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [hreord]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      conv_rhs => rw [← eB.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b₀ _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
      conv_rhs => rw [← e2.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun β₀ _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
      congr 1; funext v
      simp only [pingPongCoreFactor, pingPongWordSiteMat]
      split_ifs
      · exact pinGapProduct_cons_zero hq hcnt α₀ α (gapLeftCount tl)
          (gapLeftCount ((0 : Fin 3) :: tl))
          (by simp [gapLeftCount, splitGaps])
          (fun t ↦ by simp [gapLeftCount, splitGaps])
      · have hlist : (List.ofFn fun i ↦ (e2 (α₀, α) i).val) =
            α₀.val :: (List.ofFn fun i ↦ (α i).val) := by
          apply List.ext_getElem
          · simp [hcnt]
          · intro i hi _; cases i with
            | zero => simp [e2]
            | succ r => simp [e2]
        simp only [wordProdMat, hlist, List.map_cons, List.prod_cons]
      · have hlist : (List.ofFn fun i ↦ (eB (b₀, w) i).val) =
            b₀.val :: (List.ofFn fun i ↦ (w i).val) := by
          apply List.ext_getElem
          · simp [hcnt]
          · intro i hi _; cases i with
            | zero => simp [eB]
            | succ r => simp [eB]
        simp only [wordProdMat, hlist, List.map_cons, List.prod_cons]
      · have hlist : (List.ofFn fun i ↦ (e2 (β₀, β) i).val) =
            β₀.val :: (List.ofFn fun i ↦ (β i).val) := by
          apply List.ext_getElem
          · simp [hcnt]
          · intro i hi _; cases i with
            | zero => simp [e2]
            | succ r => simp [e2]
        simp only [wordProdMat, hlist, List.map_cons, List.prod_cons]
      · exact pinGapProduct_cons_zero hq hcnt β₀ β (gapRightCount tl)
          (gapRightCount ((0 : Fin 3) :: tl))
          (by simp [gapRightCount, splitGaps])
          (fun t ↦ by simp [gapRightCount, splitGaps])
    · have hcnt : ((1 : Fin 3) :: tl).count 0 = tl.count 0 := by simp
      change pingPongLeftPin hq B k * _ = _
      simp only [pingPongLeftPin, Finset.mul_sum, singleSiteProductOp_mul]
      refine Fintype.sum_equiv (Equiv.arrowCongr (finCongr hcnt.symm) (Equiv.refl _))
        _ _ fun α ↦ ?_
      refine Fintype.sum_equiv (Equiv.arrowCongr (finCongr hcnt.symm) (Equiv.refl _))
        _ _ fun w ↦ ?_
      refine Fintype.sum_equiv (Equiv.arrowCongr (finCongr hcnt.symm) (Equiv.refl _))
        _ _ fun β ↦ ?_
      congr 1; funext v
      have hL0 : gapLeftCount ((1 : Fin 3) :: tl) 0 = gapLeftCount tl 0 + 1 := by
        cases hs : splitGaps tl with
        | nil => exact absurd hs (splitGaps_ne_nil tl)
        | cons g gs => simp [gapLeftCount, splitGaps, hs]
      have hLs (t : Fin (tl.count 0)) :
          gapLeftCount ((1 : Fin 3) :: tl) (Fin.cast (by omega) t.succ) =
            gapLeftCount tl t.succ := by
        cases hs : splitGaps tl with
        | nil => exact absurd hs (splitGaps_ne_nil tl)
        | cons g gs => simp [gapLeftCount, splitGaps, hs]
      have hRall (u : Fin (tl.count 0 + 1)) :
          gapRightCount ((1 : Fin 3) :: tl) (Fin.cast (by omega) u) = gapRightCount tl u := by
        cases hs : splitGaps tl with
        | nil => exact absurd hs (splitGaps_ne_nil tl)
        | cons g gs =>
          cases u using Fin.cases with
          | zero => simp [gapRightCount, splitGaps, hs]
          | succ t => simp [gapRightCount, splitGaps, hs]
      by_cases hv0 : v.val = 0
      · simp only [pingPongWordSiteMat, ite_eq_left hv0, pinGapProduct, hL0, pow_succ',
          Matrix.mul_assoc]
        congr 3
        apply List.ext_getElem
        · simp [hcnt]
        · intro i hi _
          simp only [List.getElem_ofFn]
          have hi' : i < tl.count 0 := by simpa using hi
          have h1 := hLs ⟨i, hi'⟩
          simpa using congrArg
            (fun n ↦ pinProj hq (α ⟨i, hi'⟩) * pinWindowOp hq ^ n) h1.symm
      · simp only [pingPongWordSiteMat, ite_eq_right hv0, Matrix.one_mul]
        split_ifs
        · congr 1
        · congr 1
        · congr 1
        · simp only [pinGapProduct]
          have h0 : gapRightCount ((1 : Fin 3) :: tl) 0 = gapRightCount tl 0 := by
            simpa using hRall 0
          rw [h0]
          congr 2
          apply List.ext_getElem
          · simp [hcnt]
          · intro i hi _
            have hi' : i < tl.count 0 := by simpa using hi
            have h1 := hRall ⟨i + 1, by omega⟩
            simpa using congrArg
              (fun n ↦ pinProj hq (β ⟨i, hi'⟩) * pinWindowOp hq ^ n) h1.symm
    · have hcnt : ((2 : Fin 3) :: tl).count 0 = tl.count 0 := by simp
      change pingPongRightPin hq B k * _ = _
      simp only [pingPongRightPin, Finset.mul_sum, singleSiteProductOp_mul]
      refine Fintype.sum_equiv (Equiv.arrowCongr (finCongr hcnt.symm) (Equiv.refl _))
        _ _ fun α ↦ ?_
      refine Fintype.sum_equiv (Equiv.arrowCongr (finCongr hcnt.symm) (Equiv.refl _))
        _ _ fun w ↦ ?_
      refine Fintype.sum_equiv (Equiv.arrowCongr (finCongr hcnt.symm) (Equiv.refl _))
        _ _ fun β ↦ ?_
      congr 1; funext v
      have hR0 : gapRightCount ((2 : Fin 3) :: tl) 0 = gapRightCount tl 0 + 1 := by
        cases hs : splitGaps tl with
        | nil => exact absurd hs (splitGaps_ne_nil tl)
        | cons g gs => simp [gapRightCount, splitGaps, hs]
      have hRs (t : Fin (tl.count 0)) :
          gapRightCount ((2 : Fin 3) :: tl) (Fin.cast (by omega) t.succ) =
            gapRightCount tl t.succ := by
        cases hs : splitGaps tl with
        | nil => exact absurd hs (splitGaps_ne_nil tl)
        | cons g gs => simp [gapRightCount, splitGaps, hs]
      have hLall (u : Fin (tl.count 0 + 1)) :
          gapLeftCount ((2 : Fin 3) :: tl) (Fin.cast (by omega) u) = gapLeftCount tl u := by
        cases hs : splitGaps tl with
        | nil => exact absurd hs (splitGaps_ne_nil tl)
        | cons g gs =>
          cases u using Fin.cases with
          | zero => simp [gapLeftCount, splitGaps, hs]
          | succ t => simp [gapLeftCount, splitGaps, hs]
      have hvlast : v.val = pingPongCoreLen B k - 1 ↔
          ¬v.val < 1 + 2 * wordSiteCount 2 k + 2 * wordSiteCount B k := by
        have hvlt := v.isLt
        dsimp only [pingPongCoreLen] at hvlt ⊢
        omega
      by_cases hlast : v.val = pingPongCoreLen B k - 1
      · have hne0 : v.val ≠ 0 := by
          have := wordSiteCount_pos 2 k; dsimp only [pingPongCoreLen] at hlast; omega
        have hge1 : ¬v.val < 1 + wordSiteCount 2 k := by
          dsimp only [pingPongCoreLen] at hlast; omega
        have hge2 : ¬v.val < 1 + wordSiteCount 2 k + 2 * wordSiteCount B k := by
          dsimp only [pingPongCoreLen] at hlast; omega
        have hge3 : ¬v.val < 1 + 2 * wordSiteCount 2 k + 2 * wordSiteCount B k :=
          hvlast.mp hlast
        simp only [pingPongWordSiteMat, ite_eq_left hlast, ite_eq_right hne0,
          ite_eq_right hge1, ite_eq_right hge2, ite_eq_right hge3,
          pinGapProduct, hR0, pow_succ', Matrix.mul_assoc]
        congr 3
        apply List.ext_getElem
        · simp [hcnt]
        · intro i hi _
          have hi' : i < tl.count 0 := by simpa using hi
          have h1' := hRs ⟨i, hi'⟩
          simpa using congrArg
            (fun n ↦ pinProj hq (β ⟨i, hi'⟩) * pinWindowOp hq ^ n) h1'.symm
      · have hlt3 : v.val < 1 + 2 * wordSiteCount 2 k + 2 * wordSiteCount B k :=
          not_not.mp (mt hvlast.mpr hlast)
        simp only [pingPongWordSiteMat, ite_eq_right hlast, Matrix.one_mul]
        split_ifs
        · simp only [pinGapProduct]
          have h0 : gapLeftCount ((2 : Fin 3) :: tl) 0 = gapLeftCount tl 0 := by
            simpa using hLall 0
          rw [h0]
          congr 2
          apply List.ext_getElem
          · simp [hcnt]
          · intro i hi _
            have hi' : i < tl.count 0 := by simpa using hi
            have h1' := hLall ⟨i + 1, by omega⟩
            simpa using congrArg
              (fun n ↦ pinProj hq (α ⟨i, hi'⟩) * pinWindowOp hq ^ n) h1'.symm
        · congr 1
        · congr 1
        · congr 1

end TNLean.MPS.AreaLaw

end
