/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Cycle
public import Mathlib.LinearAlgebra.Matrix.Rank
import TNLean.MPS.Transfer.Primitivity.Growth.MaxRank
import TNLean.MPS.Transfer.Primitivity.Growth.Quadratic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Small powers for singular spaces

Write `R` for the maximum rank in an operator space over an infinite
field. A positive full power implies fullness from `(D−2)R + 2D − 1`.
In particular the threshold is at most `D(D−1)+1` if every letter is
singular, even if every letter is nilpotent.

The proof orders the alphabet with a maximum-rank element first.
Flanders' kernel-to-image lemma then supplies the redundant subspace.
There is a related saving for a defective eigenvalue relative to a unit.
These are project results.
-/

@[expose] public section

noncomputable section

open Module LinearMap Wielandt

namespace MPSTensor.WordGrowth

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

variable {X Y : End F V} {S : Submodule F (End F V)} {N k : ℕ}

omit [Module.Finite F V] in
private lemma span_cons (S : Submodule F (End F V)) {n : ℕ}
    (hX : X ∈ S) {A : Fin n → End F V} (ha : Submodule.span F (Set.range A) = S) :
    Submodule.span F (Set.range (Fin.cons X A : Fin (n + 1) → End F V)) = S := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨i, rfl⟩
    refine Fin.cases (by simpa using hX) (fun j ↦ ?_) i
    simpa using (show A j ∈ S from ha ▸ Submodule.subset_span (Set.mem_range_self j))
  · refine ha.ge.trans (Submodule.span_mono ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨i.succ, Fin.cons_succ _ _ _⟩

private lemma exists_alphabet (S : Submodule F (End F V)) :
    ∃ A : Fin (finrank F S) → End F V, Submodule.span F (Set.range A) = S := by
  let b := Module.finBasis F S
  exact ⟨S.subtype ∘ b, by rw [Set.range_comp, ← Submodule.map_span,
    b.span_eq, Submodule.map_top, Submodule.range_subtype]⟩

/-- A kernel carried into the range of the first operator by the entire
space saves `D−2` steps per dimension, over an arbitrary field. -/
theorem full_of_kernel (hd : 2 ≤ finrank F V) (hN : 0 < N) (he : S ^ N = ⊤)
    (hx : X ∈ S) (h : ∀ Y ∈ S, (ker X).map Y ≤ range X)
    (hk : (finrank F V - 2) * finrank F (range X) + 2 * finrank F V ≤ k + 1) :
    S ^ k = ⊤ := by
  obtain ⟨A, ha⟩ := exists_alphabet S
  let B : Fin (finrank F S + 1) → End F V := Fin.cons X A
  have hb : Submodule.span F (Set.range B) = S := span_cons S hx ha
  have hr : Redundant B (ker X) := by
    intro i
    by_cases hi : i = 0
    · subst i
      rintro _ ⟨z, hz, rfl⟩
      simp [B, mem_ker.mp hz]
    · have hi' : B i ∈ S := by rw [← hb]; exact Submodule.subset_span (Set.mem_range_self i)
      refine (h _ hi').trans ?_
      have h0 : 0 < i := Fin.pos_of_ne_zero hi
      exact (show range X ≤ range (B 0) by simp [B]).trans
        (le_iSup (fun b : {b // b < i} ↦ range (B b.val)) ⟨0, h0⟩)
  rw [← hb]
  apply hr.pow_eq_top hd hN (by rwa [hb])
  rwa [show finrank F V - finrank F (ker X) = finrank F (range X) from
    Nat.sub_eq_of_eq_add X.finrank_range_add_finrank_ker.symm]

/-- A defective relative eigenvalue gives a bound without any condition
on the other letters. The generalized eigenvectors are encoded by
`K ≤ ker X` and `Y K ≤ range X`, where `Y` is invertible. -/
theorem full_of_defect (hd : 2 ≤ finrank F V) (hN : 0 < N) (he : S ^ N = ⊤)
    (hx : X ∈ S) (hy : Y ∈ S) (hu : IsUnit Y)
    {K : Submodule F V} (hK : K ≤ ker X) (hY : K.map Y ≤ range X)
    (hk : (finrank F V - 2) * (finrank F V - finrank F K) + 2 * finrank F V ≤ k + 1) :
    S ^ k = ⊤ := by
  obtain ⟨A, ha⟩ := exists_alphabet S
  let B : Fin (finrank F S + 2) → End F V := Fin.cons X (Fin.cons Y A)
  have hb : Submodule.span F (Set.range B) = S := span_cons S hx (span_cons S hy ha)
  have hr : Redundant B K := by
    intro i
    by_cases hi : i = 0
    · subst i
      rintro _ ⟨z, hz, rfl⟩
      change X z ∈ _
      rw [mem_ker.mp (hK hz)]
      exact Submodule.zero_mem _
    by_cases h1 : i = Fin.succ 0
    · subst i
      change K.map Y ≤ _
      exact hY.trans (le_iSup (fun b : {b // b < Fin.succ (0 : Fin (finrank F S + 1))} ↦
        range (B b.val)) ⟨0, Fin.succ_pos _⟩)
    have hl : Fin.succ 0 < i := by
      have hpos : 0 < i.val := Fin.pos_of_ne_zero hi
      have hne : i.val ≠ 1 := fun h ↦ h1 (Fin.ext h)
      change 1 < i.val
      omega
    refine le_trans (b := range Y) ?_ (le_iSup (fun b : {b // b < i} ↦ range (B b.val))
      ⟨Fin.succ 0, hl⟩)
    rw [(isUnit_iff_range_eq_top _).mp hu]
    exact le_top
  rw [← hb]
  exact hr.pow_eq_top hd hN (by rwa [hb]) hk

/-- Over an infinite field, a rank cap `R` on the whole space gives a
threshold `(D−2)R + 2D − 1`. This includes nilpotent spaces. -/
theorem full_of_rank_cap [Infinite F] (hd : 2 ≤ finrank F V)
    (hN : 0 < N) (he : S ^ N = ⊤) {R : ℕ}
    (hR : ∀ Y ∈ S, finrank F (range Y) ≤ R)
    (hk : (finrank F V - 2) * R + 2 * finrank F V ≤ k + 1) :
    S ^ k = ⊤ := by
  obtain ⟨X, hx, hm⟩ := exists_max_rank S
  exact full_of_kernel hd hN he hx (fun _ ↦ map_ker_le_range_of_max_rank hx hm)
    ((Nat.add_le_add_right (Nat.mul_le_mul_left _ (hR X hx)) _).trans hk)

/-- All-singular spaces satisfy the companion threshold. There is no
hypothesis about nonzero eigenvalues or traces. -/
theorem full_of_no_units [Infinite F] (hd : 2 ≤ finrank F V)
    (hN : 0 < N) (he : S ^ N = ⊤) (hs : ∀ X ∈ S, ¬IsUnit X)
    (hk : finrank F V * (finrank F V - 1) + 1 ≤ k) : S ^ k = ⊤ := by
  refine full_of_rank_cap hd hN he (R := finrank F V - 1) (fun X hx ↦ ?_) ?_
  · have := Submodule.finrank_lt (mt (isUnit_iff_range_eq_top X).mpr (hs X hx))
    omega
  · rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right (finrank F V - 1) hd
    omega

variable {I : Type*} [Fintype I] [DecidableEq I] {M : Submodule F (Matrix I I F)}

/-- Matrix form of the rank cap bound, with arbitrary index type. -/
theorem matrix_full_of_rank_cap [Infinite F] (hd : 2 ≤ Fintype.card I)
    (hN : 0 < N) (he : M ^ N = ⊤) {R : ℕ} (hR : ∀ Y ∈ M, Y.rank ≤ R)
    (hk : (Fintype.card I - 2) * R + 2 * Fintype.card I ≤ k + 1) :
    M ^ k = ⊤ := by
  rw [matrix_pow_eq_top_iff] at he ⊢
  refine full_of_rank_cap (by simpa using hd) hN he (R := R) ?_ (by simpa using hk)
  rintro _ ⟨X, hx, rfl⟩
  change finrank F (range X.mulVecLin) ≤ R
  simpa only [Matrix.finrank_range_mulVecLin] using hR X hx

/-- All-singular matrix spaces achieve full span by `D(D−1)+1`. -/
theorem matrix_full_of_no_units [Infinite F] (hd : 2 ≤ Fintype.card I)
    (hN : 0 < N) (he : M ^ N = ⊤) (hs : ∀ X ∈ M, ¬IsUnit X)
    (hk : Fintype.card I * (Fintype.card I - 1) + 1 ≤ k) : M ^ k = ⊤ := by
  rw [matrix_pow_eq_top_iff] at he ⊢
  refine full_of_no_units (by simpa using hd) hN he ?_ (by simpa using hk)
  rintro _ ⟨X, hx, rfl⟩ hu
  exact hs X hx (IsUnit.of_map Matrix.toLinAlgEquiv' X hu)

end MPSTensor.WordGrowth
