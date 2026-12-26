/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Entropy.Recovery.HayashiMarkovStructure
public import TNLean.MPS.Operator.Simple.CommutingForm
import QICLean.Entropy.StrongSubadditivity.PositiveOverlappingProduct
import TNLean.MPS.MPDO.CommutingForm.GSNNCHFourSiteBond
import QICLean.Algebra.Kronecker.OverlappingLiftAlgebra
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Analysis.Order.PosSemidefCommute
import QICLean.Entropy.StrongSubadditivity.EntropyMarkovReverse

/-!
# Four-cycle quantum Markov structure of a commuting Gibbs state

This file proves that a four-site Gibbs state of a nearest-neighbor commuting
Hamiltonian is a quantum Markov state after grouping the sites as
\(A=\{0\}\), \(B=\{1,3\}\), and \(C=\{2\}\). By `GSNNCHData.exists_singleBond`, the state
is a product of the four translates of one positive bond. The translates at sites `3` and `0` act
on \(AB\), those at `1` and `2` act on \(BC\), and the general criterion for commuting positive
overlapping factors applies.

## References

* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:1606.00608, Definition 4.8,
  lines 829--850.
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder Kronecker
open ManyBody

namespace MPOTensor

variable {d : ℕ}

/-- Decode the noncontiguous middle subsystem (B=\{1,3\}) from one basis
label. -/
def fourCycleMiddlePair (d : ℕ) (b : Fin (d * d)) : Fin d × Fin d :=
  (finProdFinEquiv (m := d) (n := d)).symm b

/-- The four-site regrouping (A=\{0\}), (B=\{1,3\}), (C=\{2\}).

This is the coordinate boundary used to apply the Markov criterion to the
four-site instance derived from arXiv:1606.00608, Definition 4.8,
lines 829--850. -/
def fourCycleTripartiteEquiv (d : ℕ) :
    (Fin d × (Fin (d * d) × Fin d)) ≃ (Fin 4 → Fin d) where
  toFun x := ![x.1, (fourCycleMiddlePair d x.2.1).1,
    x.2.2, (fourCycleMiddlePair d x.2.1).2]
  invFun σ := (σ 0,
    finProdFinEquiv (m := d) (n := d) (σ 1, σ 3), σ 2)
  left_inv x := by
    obtain ⟨a, b, c⟩ := x
    apply Prod.ext
    · rfl
    apply Prod.ext
    · exact (finProdFinEquiv (m := d) (n := d)).apply_symm_apply b
    · rfl
  right_inv σ := by
    funext i
    fin_cases i <;> simp [fourCycleMiddlePair]

/-- The same four-site regrouping in the left-associated coordinates used by
overlapping lifts. -/
private def fourCycleOverlappingEquiv (d : ℕ) :
    ((Fin d × Fin (d * d)) × Fin d) ≃ (Fin 4 → Fin d) :=
  (Equiv.prodAssoc (Fin d) (Fin (d * d)) (Fin d)).trans
    (fourCycleTripartiteEquiv d)

/-- An operator placed on sites other than `n` is trivial at `n`. -/
private theorem placeAlong_apply_update {v : Fin 2 ↪ Fin 4} {n : Fin 4} (hv : ∀ k, v k ≠ n)
    (B : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ) (z : Fin d) (σ τ : Fin 4 → Fin d) :
    placeAlong (X := fun _ ↦ Fin d) v B σ τ =
      if σ n = τ n then placeAlong (X := fun _ ↦ Fin d) v B (Function.update σ n z)
        (Function.update τ n z) else 0 := by
  have h : (∀ m, (∀ k, v k ≠ m) → σ m = τ m) ↔ σ n = τ n ∧ ∀ m, (∀ k, v k ≠ m) →
      Function.update σ n z m = Function.update τ n z m := by
    refine ⟨fun h ↦ ⟨h n hv, fun m hm ↦ ?_⟩, fun h m hm ↦ ?_⟩
    · rcases eq_or_ne m n with rfl | hmn
      · simp
      · simpa [hmn] using h m hm
    · rcases eq_or_ne m n with rfl | hmn
      · exact h.1
      · simpa [hmn] using h.2 m hm
  simp only [placeAlong_apply, Function.update_of_ne (hv _), h, ite_and]

/-- An operator on sites other than `2` acts on the factor `AB` of the tripartition. -/
private theorem exists_eq_leftOverlappingLift (z : Fin d) {v : Fin 2 ↪ Fin 4}
    (hv : ∀ k, v k ≠ 2) (B : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ) :
    ∃ X : Matrix (Fin d × Fin (d * d)) (Fin d × Fin (d * d)) ℂ,
      (placeAlong (X := fun _ ↦ Fin d) v B).submatrix (fourCycleOverlappingEquiv d)
        (fourCycleOverlappingEquiv d) = Matrix.leftOverlappingLift X := by
  have hupd (p : Fin d × Fin (d * d)) (c : Fin d) :
      Function.update (fourCycleOverlappingEquiv d (p, c)) 2 z =
        fourCycleOverlappingEquiv d (p, z) := by
    funext n
    fin_cases n <;> rfl
  refine ⟨fun p q ↦ placeAlong (X := fun _ ↦ Fin d) v B (fourCycleOverlappingEquiv d (p, z))
    (fourCycleOverlappingEquiv d (q, z)), ?_⟩
  ext ⟨p, c⟩ ⟨q, c'⟩
  rw [Matrix.submatrix_apply, placeAlong_apply_update hv B z, hupd, hupd]
  simp only [Matrix.leftOverlappingLift, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  rfl

/-- An operator on sites other than `0` acts on the factor `BC` of the tripartition. -/
private theorem exists_eq_rightOverlappingLift (z : Fin d) {v : Fin 2 ↪ Fin 4}
    (hv : ∀ k, v k ≠ 0) (B : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ) :
    ∃ Y : Matrix (Fin (d * d) × Fin d) (Fin (d * d) × Fin d) ℂ,
      (placeAlong (X := fun _ ↦ Fin d) v B).submatrix (fourCycleOverlappingEquiv d)
        (fourCycleOverlappingEquiv d) = Matrix.rightOverlappingLift Y := by
  have hupd (a : Fin d) (b : Fin (d * d)) (c : Fin d) :
      Function.update (fourCycleOverlappingEquiv d ((a, b), c)) 0 z =
        fourCycleOverlappingEquiv d ((z, b), c) := by
    funext n
    fin_cases n <;> rfl
  refine ⟨fun p q ↦ placeAlong (X := fun _ ↦ Fin d) v B
    (fourCycleOverlappingEquiv d ((z, p.1), p.2))
    (fourCycleOverlappingEquiv d ((z, q.1), q.2)), ?_⟩
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
  rw [Matrix.submatrix_apply, placeAlong_apply_update hv B z, hupd, hupd]
  simp only [Matrix.rightOverlappingLift, Matrix.one_apply, ite_mul, one_mul, zero_mul]
  rfl

/-- A four-site chain operator regarded as a tripartite state with
(A={0}), (B={1,3}), and (C={2}).

This is the coordinate boundary used to apply the Markov criterion to the
four-site instance derived from arXiv:1606.00608, Definition 4.8,
lines 829--850. -/
noncomputable def fourCycleTripartiteState (rho : ChainOperator d 4) :
    Matrix (Fin d × (Fin (d * d) × Fin d))
      (Fin d × (Fin (d * d) × Fin d)) ℂ :=
  Matrix.reindex (fourCycleTripartiteEquiv d).symm
    (fourCycleTripartiteEquiv d).symm rho

/-- Regrouping a positive four-site operator as (A={0}), (B={1,3}),
(C={2}) preserves positivity. -/
theorem fourCycleTripartiteState_posSemidef {rho : ChainOperator d 4}
    (hrho : rho.PosSemidef) : (fourCycleTripartiteState rho).PosSemidef := by
  simpa only [fourCycleTripartiteState, Matrix.reindex_apply,
    Equiv.symm_symm] using
    hrho.submatrix (fourCycleTripartiteEquiv d)

/-- Regrouping a four-site operator as (A={0}), (B={1,3}), (C={2})
preserves its trace. -/
private theorem fourCycleTripartiteState_trace {rho : ChainOperator d 4} :
    (fourCycleTripartiteState rho).trace = rho.trace := by
  rw [fourCycleTripartiteState, Matrix.trace_reindex]

/-- A four-site GSNNCH state has a quantum Markov decomposition for the
tripartition (A={0}), (B={1,3}), (C={2}).

Derived from arXiv:1606.00608, Definition 4.8, lines 829--850, by applying
Beigi's spatial decomposition and the Hayden--Jozsa--Petz--Winter Markov
structure theorem. CPSV16 does not state this four-cycle consequence as a
separate lemma. -/
theorem nonempty_quantumMarkovDecomposition_fourCycle_of_isGSNNCHAt
    {rho : ChainOperator d 4} (hrho : IsGSNNCHAt rho) :
    Nonempty (HayashiMarkovDecomposition
      (fourCycleTripartiteState rho)) := by
  obtain ⟨-, htrace, data, hdata⟩ := hrho
  obtain ⟨B, hB, -, hcomm, hρ⟩ := data.exists_singleBond hdata
  have : Nonempty (Fin 4 → Fin d) := Matrix.nonempty_of_trace_eq_one rho htrace
  let z : Fin d := (Classical.arbitrary (Fin 4 → Fin d)) 0
  set e := fourCycleOverlappingEquiv d with he
  set G : Fin 4 → ChainOperator d 4 := fun i ↦
    placeAlong (X := fun _ ↦ Fin d) (ringWindow (by decide : 2 ≤ 4) i) B with hG
  have hpos (i : Fin 4) : (G i).PosSemidef := posSemidef_placeAlong _ hB
  obtain ⟨X₃, hX₃⟩ := exists_eq_leftOverlappingLift z
    (v := ringWindow (by decide : 2 ≤ 4) 3) (by decide) B
  obtain ⟨X₀, hX₀⟩ := exists_eq_leftOverlappingLift z
    (v := ringWindow (by decide : 2 ≤ 4) 0) (by decide) B
  obtain ⟨Y₁, hY₁⟩ := exists_eq_rightOverlappingLift z
    (v := ringWindow (by decide : 2 ≤ 4) 1) (by decide) B
  obtain ⟨Y₂, hY₂⟩ := exists_eq_rightOverlappingLift z
    (v := ringWindow (by decide : 2 ≤ 4) 2) (by decide) B
  have hL : (G 3 * G 0).submatrix e e = Matrix.leftOverlappingLift (X₃ * X₀) := by
    rw [Matrix.leftOverlappingLift_mul, ← hX₃, ← hX₀, Matrix.submatrix_mul_equiv]
  have hR : (G 1 * G 2).submatrix e e = Matrix.rightOverlappingLift (Y₁ * Y₂) := by
    rw [Matrix.rightOverlappingLift_mul, ← hY₁, ← hY₂, Matrix.submatrix_mul_equiv]
  have hLR : Commute (G 3 * G 0) (G 1 * G 2) :=
    ((hcomm 3 1).mul_right (hcomm 3 2)).mul_left ((hcomm 0 1).mul_right (hcomm 0 2))
  have hprod : rho = (G 3 * G 0) * (G 1 * G 2) := by
    have h3 : Commute (G 3) (G 0 * (G 1 * G 2)) :=
      (hcomm 3 0).mul_right ((hcomm 3 1).mul_right (hcomm 3 2))
    rw [hρ, mul_assoc, h3.eq]
    simp [List.ofFn_succ, hG, mul_assoc]
  refine Matrix.exists_quantumMarkovDecomposition_of_positive_overlapping_product
    (fourCycleTripartiteState rho) (by rw [fourCycleTripartiteState_trace, htrace])
    (X₃ * X₀) (Y₁ * Y₂) ?_ ?_ ?_ ?_
  · refine Matrix.posSemidef_of_leftOverlappingLift_posSemidef _ z ?_
    rw [← hL]
    exact ((hpos 3).mul_of_commute (hpos 0) (hcomm 3 0)).submatrix e
  · refine Matrix.posSemidef_of_rightOverlappingLift_posSemidef _ z ?_
    rw [← hR]
    exact ((hpos 1).mul_of_commute (hpos 2) (hcomm 1 2)).submatrix e
  · rw [← hL, ← hR, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hLR.eq]
  · rw [← hL, ← hR, Matrix.submatrix_mul_equiv, ← hprod]
    rfl

/-- A four-site GSNNCH state saturates strong subadditivity after grouping
(A={0}), (B={1,3}), and (C={2}).

Derived from arXiv:1606.00608, Definition 4.8, lines 829--850, through the
four-cycle Beigi/Hayden--Jozsa--Petz--Winter decomposition above. CPSV16
does not state this implication as a separate lemma. -/
theorem isSSAEquality_fourCycle_of_isGSNNCHAt
    {rho : ChainOperator d 4} (hrho : IsGSNNCHAt rho) :
    IsSSAEquality (fourCycleTripartiteState rho)
      (fourCycleTripartiteState_posSemidef hrho.1).isHermitian := by
  apply hayashi_ssa_equality_characterization_reverse
    (fourCycleTripartiteState rho)
    ⟨fourCycleTripartiteState_posSemidef hrho.1, ?_⟩
  · exact nonempty_quantumMarkovDecomposition_fourCycle_of_isGSNNCHAt hrho
  · rw [fourCycleTripartiteState_trace, hrho.2.1]

end MPOTensor
