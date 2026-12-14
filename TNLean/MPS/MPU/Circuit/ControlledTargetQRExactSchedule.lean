/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.MPU.Circuit.ControlledTargetQRStages
import TNLean.MPS.MPU.Circuit.ControlledTargetQRData

/-!
# Exact product on the fixed QR schedule

The chronological list of stages includes all possible exchanges.
The exact schedule assigns the identity to each unselected exchange.
Multiplying the exact stages therefore recovers the QR factors
and the final diagonal phase.

Source: Proposition `prop:controlled-approx` of
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`.
-/


open Matrix QuantumCircuit

namespace MPUCircuit

open ArctanCircuit

/-- The selected exact swap, rotation or last-row phase in the fixed
list of stages. An exchange test other than the selected one acts by
identity. -/
noncomputable def qrExactStage {q w : ℕ} (f : ℕ) (A : Matrix (Fin q) (Fin q) ℂ)
    (B : Matrix (Fin q) (Fin q) (ComplexWord w)) (a : Fin q) :
    QRTargetStage q → Matrix (Fin q) (Fin q) ℂ
  | .exchange k j =>
    if j = qrPivotIndex k (roundedQRPrefix f B k.val) then Matrix.swap ℂ k (qrActiveRow k j) else 1
  | .rotation i =>
    let k := i.1
    let r := (qrEliminatedRows k)[i.2.val]
    let X := qrExactBeforeRotation f A B i
    twoLevel k r (givensPair (X k k) (X r k))
  | .phase => qrPivotPhase a (exactQRPrefix f A B q a a)

/-- Enumerate exact column factors by the length of the prefix before
the corresponding elimination row. -/
theorem givensColumnFactors_eq_finRange {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (p k : ρ) (rows : List ρ) (A : Matrix ρ ρ ℂ) :
    givensColumnFactors p k rows A = (List.finRange rows.length).map fun i ↦
      let X := givensColumn p k (rows.take i.val) A
      let r := rows[i.val]
      twoLevel p r (givensPair (X p k) (X r k)) := by
  induction rows generalizing A with
  | nil => simp [givensColumnFactors]
  | cons r rows ih =>
    simp only [givensColumnFactors, List.length_cons, List.finRange_succ, List.map_cons,
      List.map_map, Function.comp_def, ih]
    rfl

private theorem prod_map_single_ite {ι M : Type*} [DecidableEq ι] [Monoid M]
    (l : List ι) (j : ι) (hn : l.Nodup) (hj : j ∈ l) (x : M) :
    (l.map fun i ↦ if i = j then x else 1).prod = x := by
  induction l with
  | nil => simp at hj
  | cons i l ih =>
    rcases List.mem_cons.mp hj with rfl | hj'
    · have hskip : ¬ j ∈ l := (List.nodup_cons.mp hn).1
      have hm : (l.map fun i ↦ if i = j then x else 1) = l.map fun _ ↦ 1 := by
        apply List.map_congr_left
        intro i hi
        have hne : i ≠ j := fun h ↦ hskip (h ▸ hi)
        simp [hne]
      simp [hm, List.prod_replicate]
    · have hne : i ≠ j := fun h ↦ (List.nodup_cons.mp hn).1 (h ▸ hj')
      rw [List.map_cons, List.prod_cons, ite_eq_right hne, one_mul]
      exact ih (List.nodup_cons.mp hn).2 hj'

private theorem qrColumnStages_exact_prod {q w : ℕ} (f : ℕ)
    (A : Matrix (Fin q) (Fin q) ℂ)
    (B : Matrix (Fin q) (Fin q) (ComplexWord w))
    (a k : Fin q) :
    ((qrColumnStages k).reverse.map (qrExactStage f A B a)).prod =
      (givensColumnFactors k k (qrEliminatedRows k)
        (rowExchange k
          (qrActiveRow k (qrPivotIndex k (roundedQRPrefix f B k.val)))
          (exactQRPrefix f A B k.val))).reverse.prod *
      Matrix.swap ℂ k (qrActiveRow k (qrPivotIndex k (roundedQRPrefix f B k.val))) := by
  let j := qrPivotIndex k (roundedQRPrefix f B k.val)
  have he : ((List.finRange (qrBelowCount k + 1)).reverse.map fun i ↦
        if i = j then Matrix.swap ℂ k (qrActiveRow k i) else 1).prod =
      Matrix.swap ℂ k (qrActiveRow k j) := by
    have hm : ((List.finRange (qrBelowCount k + 1)).reverse.map fun i ↦
          if i = j then Matrix.swap ℂ k (qrActiveRow k i) else 1) =
        ((List.finRange (qrBelowCount k + 1)).reverse.map fun i ↦
          if i = j then Matrix.swap ℂ k (qrActiveRow k j) else 1) := by
      apply List.map_congr_left
      intro i _
      by_cases h : i = j <;> simp [h]
    rw [hm]
    exact prod_map_single_ite _ _ (List.nodup_reverse.mpr (List.nodup_finRange _)) (by simp) _
  have hr : ((List.finRange (qrEliminatedRows k).length).map fun i ↦
      qrExactStage f A B a (.rotation ⟨k, i⟩)) =
      givensColumnFactors k k (qrEliminatedRows k)
        (rowExchange k (qrActiveRow k j) (exactQRPrefix f A B k.val)) := by
    rw [givensColumnFactors_eq_finRange]
    rfl
  simp only [qrColumnStages, List.reverse_append, List.map_append, List.prod_append,
    List.map_reverse, List.map_map, Function.comp_def]
  rw [hr]
  congr 1
  rw [← List.map_reverse]
  exact he

private theorem qrPrefixStages_exact_prod {q w : ℕ} (f : ℕ) (A : Matrix (Fin q) (Fin q) ℂ)
    (B : Matrix (Fin q) (Fin q) (ComplexWord w)) (a : Fin q) (n : ℕ) (hn : n ≤ q) :
    (((List.finRange n).flatMap (qrColumnStages ∘ Fin.castLE hn)).reverse.map
      (qrExactStage f A B a)).prod = (exactQRFactors f A B n).reverse.prod := by
  induction n with
  | zero => simp [exactQRFactors]
  | succ n ih =>
    have hlt : n < q := Nat.lt_of_succ_le hn
    let k : Fin q := ⟨n, hlt⟩
    have hprefix : (List.finRange (n + 1)).flatMap (qrColumnStages ∘ Fin.castLE hn) =
        (List.finRange n).flatMap (qrColumnStages ∘ Fin.castLE hlt.le) ++ qrColumnStages k := by
      rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_map]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rfl
    rw [hprefix, List.reverse_append, List.map_append, List.prod_append, ih hlt.le,
      qrColumnStages_exact_prod, exactQRFactors, dite_eq_left hlt,
      List.reverse_append, List.reverse_cons]
    simp only [List.prod_append, List.prod_singleton, k]

/-- The physical schedule with exact rotations gives the ordered QR
elimination product, with the last-row phase on the left. -/
theorem qrTargetStages_exact_prod {q w : ℕ} (f : ℕ) (A : Matrix (Fin q) (Fin q) ℂ)
    (B : Matrix (Fin q) (Fin q) (ComplexWord w)) (a : Fin q) :
    (((qrTargetStages q).reverse.map (qrExactStage f A B a)).prod) =
      qrPivotPhase a (exactQRPrefix f A B q a a) * (exactQRFactors f A B q).reverse.prod := by
  rw [qrTargetStages, List.reverse_append, List.reverse_singleton, List.map_append,
    List.map_singleton, List.prod_append, List.prod_singleton]
  change qrPivotPhase a (exactQRPrefix f A B q a a) *
      (((List.finRange q).flatMap (qrColumnStages ∘ Fin.castLE le_rfl)).reverse.map
        (qrExactStage f A B a)).prod = _
  rw [qrPrefixStages_exact_prod]

end MPUCircuit
