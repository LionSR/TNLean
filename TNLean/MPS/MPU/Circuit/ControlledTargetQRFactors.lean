/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Circuit.ControlledTargetQRSequence
import TNLean.MPS.MPU.Circuit.ControlledTargetPivots
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Ordered factors in adaptive QR

The row swaps and Givens rotations occurring in the exact comparison
form a list in the order in which they act. Its product gives the exact
sweep, with the most recent factor on the left. A phase on the last row
makes its diagonal entry positive. The norm of the resulting triangular
factor's deviation from identity controls the error of the unitary
factor.

Source: Proposition `prop:controlled-approx` of
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`.
-/

@[expose] public section

open Matrix QuantumCircuit
open scoped Matrix.Norms.L2Operator

namespace MPUCircuit


section TriangularFactor

open scoped Matrix.Norms.L2Operator

/-- An upper triangular matrix with diagonal bounded below by one half is
close to the identity if its Gram matrix is close to the identity, with a
bound depending only on the size and an upper bound on its norm.
Source: Proposition `prop:controlled-approx` of
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`. -/
theorem norm_upperTriangular_sub_one_le {q : ℕ} (R : Matrix (Fin q) (Fin q) ℂ)
    (diag : Fin q → ℝ) (hdiag : ∀ i, R i i = (diag i : ℂ))
    (hpos : ∀ i, (1 : ℝ) / 2 ≤ diag i) (hupper : ∀ i j, j < i → R i j = 0)
    (hR : ‖R‖ ≤ 2) {γ : ℝ} (hγ : 0 ≤ γ) (hGram : ‖Rᴴ * R - 1‖ ≤ γ) :
    ‖R - 1‖ ≤ (q : ℝ) * (2 + 4 * (q : ℝ)) ^ q * γ := by
  let C := (2 : ℝ) + 4 * (q : ℝ)
  have hC : 1 ≤ C := by
    have := Nat.cast_nonneg (α := ℝ) q
    dsimp [C]
    linarith
  have hentries (m : ℕ) (i j : Fin q) (hi : i.val = m) : ‖(R - 1) i j‖ ≤ C ^ (m + 1) * γ := by
    induction m using Nat.strongRecOn generalizing i j with
    | ind m ih =>
      let S := (Finset.univ : Finset (Fin q)).filter (· < i)
      let E := (Rᴴ * R - 1) i j
      have hE : ‖E‖ ≤ γ := (norm_apply_le_l2_opNorm (Rᴴ * R - 1) i j).trans hGram
      have hG : E =
          (∑ l ∈ S, star (R l i) * R l j) +
            ((diag i : ℂ) * R i j - (1 : Matrix (Fin q) (Fin q) ℂ) i j) := by
        dsimp [E]
        rw [Matrix.mul_apply, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
        have hrest : (∑ l ∈ (Finset.univ : Finset (Fin q)).erase i, Rᴴ i l * R l j) =
            ∑ l ∈ S, Rᴴ i l * R l j := by
          symm
          apply Finset.sum_subset
          · intro l hl
            have hli : l < i := (Finset.mem_filter.mp hl).2
            exact Finset.mem_erase.mpr ⟨ne_of_lt hli, Finset.mem_univ _⟩
          · intro l hl hnot
            have hli : ¬ l < i := fun h ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            have hil : i < l := lt_of_le_of_ne (le_of_not_gt hli)
              (Ne.symm (Finset.mem_erase.mp hl).1)
            simp [Matrix.conjTranspose_apply, hupper l i hil]
        rw [hrest, Matrix.conjTranspose_apply, hdiag]
        simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_ofReal, add_sub_assoc]
      have hsum : ‖∑ l ∈ S, star (R l i) * R l j‖ ≤ (2 * q : ℝ) * (C ^ m * γ) := by
        have hx : ∀ l ∈ S, ‖star (R l i) * R l j‖ ≤ 2 * (C ^ m * γ) := by
          intro l hl
          have hli : l < i := (Finset.mem_filter.mp hl).2
          have hlt : l.val < m := hi ▸ hli
          have hprev : ‖R l i‖ ≤ C ^ (l.val + 1) * γ := by
            simpa [Matrix.sub_apply, Matrix.one_apply, ne_of_lt hli] using
              ih l.val hlt l i rfl
          have hbound := mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ hC (Nat.succ_le_of_lt hlt)) hγ
          have hother := (norm_apply_le_l2_opNorm R l j).trans hR
          rw [norm_mul, norm_star]
          calc
            _ ≤ (C ^ m * γ) * 2 :=
              mul_le_mul (hprev.trans hbound) hother (norm_nonneg _) (by positivity)
            _ = _ := by ring
        calc
          _ ≤ ∑ l ∈ S, ‖star (R l i) * R l j‖ := norm_sum_le _ _
          _ ≤ ∑ _ ∈ S, 2 * (C ^ m * γ) := Finset.sum_le_sum hx
          _ = (S.card : ℝ) * (2 * (C ^ m * γ)) := by simp [nsmul_eq_mul]
          _ ≤ (q : ℝ) * (2 * (C ^ m * γ)) := by
            have hcard : S.card ≤ q := by simpa using Finset.card_le_univ S
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
          _ = _ := by ring
      have hscaled :
          ‖(diag i : ℂ) * R i j - (1 : Matrix (Fin q) (Fin q) ℂ) i j‖ ≤
            γ + (2 * q : ℝ) * (C ^ m * γ) := by
        have he : (diag i : ℂ) * R i j - (1 : Matrix (Fin q) (Fin q) ℂ) i j =
            E - ∑ l ∈ S, star (R l i) * R l j := by rw [hG]; abel
        rw [he]
        exact (norm_sub_le _ _).trans (add_le_add hE hsum)
      have hd : (1 : ℝ) / 2 ≤ diag i + if i = j then 1 else 0 := by
        have hi0 := hpos i
        split_ifs <;> linarith
      have hfac : ((diag i + if i = j then 1 else 0 : ℝ) : ℂ) * (R - 1) i j =
          (diag i : ℂ) * R i j - (1 : Matrix (Fin q) (Fin q) ℂ) i j := by
        by_cases hij : i = j
        · subst j
          simp [Matrix.sub_apply, hdiag]
          ring
        · simp [Matrix.sub_apply, hij]
      have hlow :
          (1 / 2 : ℝ) * ‖(R - 1) i j‖ ≤
            ‖((diag i + if i = j then 1 else 0 : ℝ) : ℂ) * (R - 1) i j‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        exact mul_le_mul_of_nonneg_right hd (norm_nonneg _)
      have hprevγ : γ ≤ C ^ m * γ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ hC : 1 ≤ C ^ m) hγ
      rw [hfac] at hlow
      have hfinal := hlow.trans hscaled
      rw [pow_succ]
      have hbounded : (1 / 2 : ℝ) * ‖(R - 1) i j‖ ≤ (1 / 2 : ℝ) * (C ^ m * C * γ) := by
        calc
          _ ≤ γ + (2 * q : ℝ) * (C ^ m * γ) := hfinal
          _ ≤ C ^ m * γ + (2 * q : ℝ) * (C ^ m * γ) := add_le_add hprevγ le_rfl
          _ = _ := by dsimp [C]; ring
      nlinarith only [hbounded]
  let entryNorm := @norm (Matrix (Fin q) (Fin q) ℂ) Matrix.normedAddCommGroup.toNorm
  have hbound : entryNorm (R - 1) ≤ C ^ q * γ := by
    apply (Matrix.norm_le_iff (mul_nonneg (pow_nonneg (zero_le_one.trans hC) _) hγ)).2
    intro i j
    exact (hentries i.val i j rfl).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC (Nat.succ_le_of_lt i.isLt)) hγ)
  have hcard : Real.sqrt (Fintype.card (Fin q) * Fintype.card (Fin q)) = q := by
    simp [Fintype.card_fin, ← pow_two, Real.sqrt_sq (Nat.cast_nonneg q)]
  calc
    ‖R - 1‖ ≤ Real.sqrt (Fintype.card (Fin q) * Fintype.card (Fin q)) *
        entryNorm (R - 1) := l2_opNorm_le_sqrt_card_mul_norm _
    _ ≤ (q : ℝ) * (C ^ q * γ) := by
      rw [hcard]
      exact mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by dsimp [C]; ring

end TriangularFactor

/-- The exact Givens factors in the order in which they act. -/
noncomputable def givensColumnFactors {ρ : Type*} [Fintype ρ] [DecidableEq ρ] (p k : ρ) :
    List ρ → Matrix ρ ρ ℂ → List (Matrix ρ ρ ℂ)
  | [], _ => []
  | r :: rows, A =>
    twoLevel p r (givensPair (A p k) (A r k)) ::
      givensColumnFactors p k rows (givensRowStep p r k A)

/-- Applying the Givens factors in order gives the eliminated matrix. -/
theorem givensColumn_eq_reverse_prod_mul {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (p k : ρ) (rows : List ρ) (A : Matrix ρ ρ ℂ) :
    givensColumn p k rows A = (givensColumnFactors p k rows A).reverse.prod * A := by
  induction rows generalizing A with
  | nil => simp [givensColumn, givensColumnFactors]
  | cons r rows ih =>
    rw [givensColumn, List.foldl_cons]
    change givensColumn p k rows (givensRowStep p r k A) = _
    rw [ih, givensColumnFactors, List.reverse_cons, List.prod_append, List.prod_singleton,
      Matrix.mul_assoc]
    rfl

/-- The exact factors from the computed row swaps and the subsequent
Givens rotations, in chronological order. -/
noncomputable def exactQRFactors {q w : ℕ} (f : ℕ) (A : Matrix (Fin q) (Fin q) ℂ)
    (B : Matrix (Fin q) (Fin q) (ComplexWord w)) : ℕ → List (Matrix (Fin q) (Fin q) ℂ)
  | 0 => []
  | n + 1 =>
    let previous := exactQRFactors f A B n
    if h : n < q then
      let k : Fin q := ⟨n, h⟩
      let p := qrActiveRow k (qrPivotIndex k (roundedQRPrefix f B n))
      previous ++ Matrix.swap ℂ k p ::
        givensColumnFactors k k (qrEliminatedRows k) (rowExchange k p (exactQRPrefix f A B n))
    else previous

/-- The exact adaptive sweep is the ordered product of its explicitly
recorded row exchanges and Givens factors. -/
theorem exactQRPrefix_eq_reverse_prod_mul {q w : ℕ} (f : ℕ) (A : Matrix (Fin q) (Fin q) ℂ)
    (B : Matrix (Fin q) (Fin q) (ComplexWord w)) (n : ℕ) :
    exactQRPrefix f A B n = (exactQRFactors f A B n).reverse.prod * A := by
  induction n with
  | zero => simp [exactQRPrefix, exactQRFactors]
  | succ n ih =>
    by_cases hn : n < q
    · simp only [exactQRPrefix, exactQRFactors, dite_eq_left hn, List.reverse_append,
        List.reverse_cons, List.prod_append, List.prod_singleton]
      rw [givensColumn_eq_reverse_prod_mul, rowExchange_eq_swap_mul, ← Matrix.mul_assoc,
        Matrix.mul_assoc _ _ A, ← ih]
    · simpa only [exactQRPrefix, exactQRFactors, dite_eq_right hn] using ih

/-- Each exact column factor is unitary when its starting pivot is nonzero
and the listed rows differ from the pivot row. -/
theorem givensColumnFactors_mem_unitary {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (p k : ρ) (rows : List ρ) (A : Matrix ρ ρ ℂ) (hrows : p ∉ rows)
    (hA : 0 < ‖A p k‖) :
    ∀ G ∈ givensColumnFactors p k rows A, G ∈ unitaryGroup ρ ℂ := by
  induction rows generalizing A with
  | nil => simp [givensColumnFactors]
  | cons r rows ih =>
    have hpr : p ≠ r := fun h ↦ hrows (h ▸ List.mem_cons_self)
    have hnext : 0 < ‖givensRowStep p r k A p k‖ :=
      hA.trans_le (givensColumn_correct p k [r] (by simp [hpr]) A hA).2.1
    intro G hG
    rcases List.mem_cons.mp hG with h | h
    · rw [h]
      exact twoLevel_mem_unitary hpr (givensPair_mem_unitaryGroup _ _ (by positivity))
    · exact ih _ (fun h ↦ hrows (List.mem_cons_of_mem _ h)) hnext G h

/-- The selected pivots make every member of the exact elimination list
unitary. This hypothesis is supplied at each column by the sweep estimate. -/
theorem exactQRFactors_mem_unitary {q w : ℕ} (f : ℕ) (A : Matrix (Fin q) (Fin q) ℂ)
    (B : Matrix (Fin q) (Fin q) (ComplexWord w)) (n : ℕ)
    (hpivots : ∀ k : Fin q, k.val < n →
      let X := exactQRPrefix f A B k.val
      let p := qrActiveRow k (qrPivotIndex k (roundedQRPrefix f B k.val))
      0 < ‖X p k‖) :
    ∀ G ∈ exactQRFactors f A B n, G ∈ unitaryGroup (Fin q) ℂ := by
  induction n with
  | zero => simp [exactQRFactors]
  | succ n ih =>
    intro G hG
    by_cases hn : n < q
    · let k : Fin q := ⟨n, hn⟩
      let p := qrActiveRow k (qrPivotIndex k (roundedQRPrefix f B n))
      let X := exactQRPrefix f A B n
      simp only [exactQRFactors, dite_eq_left hn, List.mem_append, List.mem_cons] at hG
      rcases hG with h | h | h
      · exact ih (fun j hj ↦ hpivots j (hj.trans (Nat.lt_succ_self _))) G h
      · rw [h]
        exact (Equiv.swap k p).permMatrix_mem_unitaryGroup
      · have hk : k ∉ qrEliminatedRows k :=
          fun h ↦ (lt_irrefl k) ((mem_qrEliminatedRows_iff k k).mp h)
        have hnorm : 0 < ‖rowExchange k p X k k‖ := by
          simpa [rowExchange, Equiv.swap_apply_left] using hpivots k (Nat.lt_succ_self n)
        exact givensColumnFactors_mem_unitary _ _ _ _ hk hnorm G h
    · rw [exactQRFactors, dite_eq_right hn] at hG
      exact ih (fun j hj ↦ hpivots j (hj.trans (Nat.lt_succ_self _))) G hG

/-- The diagonal moduli of a triangular matrix are at least its lower gain. -/
theorem le_norm_diagonal_of_upperTriangular {q : ℕ} (A : Matrix (Fin q) (Fin q) ℂ)
    (htri : A.IsUpperTriangular) (hdiag : ∀ k, A k k ≠ 0) {c : ℝ} (hc : 0 ≤ c)
    (hgain : ∀ x : EuclideanSpace ℂ (Fin q), c * ‖x‖ ≤ ‖toEuclideanLin A x‖) (k : Fin q) :
    c ≤ ‖A k k‖ := by
  obtain ⟨z, hz, hz₀, hzA⟩ := exists_column_residual_of_leading_triangular k.isLt.le A k
    (fun j i h ↦ htri (show j.castLE k.isLt.le < i from h)) (fun j ↦ hdiag _)
  have he : toEuclideanLin A (EuclideanSpace.single k 1) - z = EuclideanSpace.single k (A k k) := by
    ext i
    change (toEuclideanLin A (EuclideanSpace.single k 1)) i - z i = _
    rw [toEuclideanLin_single_one_apply]
    rcases lt_trichotomy i k with hi | rfl | hi
    · simp [hzA i hi, ne_of_lt hi]
    · simp [hz₀ i le_rfl]
    · simp [htri hi, hz₀ i (Fin.le_def.mp hi.le), ne_of_gt hi]
  have hk : k ∉ {i : Fin q | i.val < k.val} := Nat.lt_irrefl _
  simpa [he] using norm_column_sub_mem_span_ge A hc hgain hk hz

/-- Multiplication by this diagonal unitary makes the selected pivot
positive while preserving all other rows. -/
noncomputable def qrPivotPhase {q : ℕ} (k : Fin q) (z : ℂ) : Matrix (Fin q) (Fin q) ℂ :=
  diagonal fun i ↦ if i = k then phaseOfAngle (-z.arg) else 1

/-- The final phase is unitary for every input. -/
theorem qrPivotPhase_mem_unitary {q : ℕ} (k : Fin q) (z : ℂ) :
    qrPivotPhase k z ∈ unitaryGroup (Fin q) ℂ := by
  rw [qrPivotPhase, mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose,
    diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  by_cases hi : i = k
  · simp [hi, Complex.mul_conj', norm_phaseOfAngle]
  · simp [hi]

/-- The phase multiplies the indicated row, turning the pivot into its modulus. -/
theorem qrPivotPhase_mul_pivot {q : ℕ} (k : Fin q) (A : Matrix (Fin q) (Fin q) ℂ) :
    (qrPivotPhase k (A k k) * A) k k = (‖A k k‖ : ℂ) := by
  rw [qrPivotPhase, diagonal_mul, ite_eq_left rfl]
  let z := A k k
  change phaseOfAngle (-z.arg) * z = (‖z‖ : ℂ)
  have hz : (‖z‖ : ℂ) * phaseOfAngle z.arg = z := Complex.norm_mul_exp_arg_mul_I z
  calc
    _ = phaseOfAngle (-z.arg) * ((‖z‖ : ℂ) * phaseOfAngle z.arg) := by rw [hz]
    _ = (‖z‖ : ℂ) * (phaseOfAngle (-z.arg) * phaseOfAngle z.arg) := by ring
    _ = _ := by rw [← phaseOfAngle_add, neg_add_cancel, phaseOfAngle_zero, mul_one]

/-- The ordered exact factors, followed by one diagonal phase, give a
triangular matrix with every diagonal entry at least the input's lower
gain. The last phase preserves the earlier positive pivots. -/
theorem exactQR_positive_factorization {q w f : ℕ} (a : Fin q) (ha : a.val + 1 = q)
    (A : Matrix (Fin q) (Fin q) ℂ) (B : Matrix (Fin q) (Fin q) (ComplexWord w))
    {c : ℝ} (hc : 0 ≤ c)
    (hgain : ∀ x : EuclideanSpace ℂ (Fin q), c * ‖x‖ ≤ ‖toEuclideanLin A x‖) :
    let T := exactQRPrefix f A B q
    (∀ i j : Fin q, j < i → T i j = 0) →
    (∀ j : Fin q, T j j ≠ 0) →
    (∀ j : Fin q, j.val + 1 < q → ∃ d : ℝ, 0 < d ∧ T j j = d) →
    (∀ k : Fin q,
      let X := exactQRPrefix f A B k.val
      let p := qrActiveRow k (qrPivotIndex k (roundedQRPrefix f B k.val))
      0 < ‖X p k‖) →
    let P := qrPivotPhase a (T a a)
    let L := P * (exactQRFactors f A B q).reverse.prod
    let R := P * T
    L ∈ unitaryGroup (Fin q) ℂ ∧ R = L * A ∧ R.IsUpperTriangular ∧
      ∀ j, ∃ d : ℝ, c ≤ d ∧ R j j = d := by
  intro T htri hdiag hpos hp P L R
  let U := (exactQRFactors f A B q).reverse.prod
  have hU : U ∈ unitaryGroup (Fin q) ℂ := by
    refine (unitaryGroup (Fin q) ℂ).list_prod_mem fun G hG ↦ ?_
    exact exactQRFactors_mem_unitary f A B q (fun k _ ↦ hp k) G (List.mem_reverse.mp hG)
  have hT : T = U * A := exactQRPrefix_eq_reverse_prod_mul f A B q
  have hGram : Uᴴ * U = (1 : Matrix (Fin q) (Fin q) ℂ)ᴴ * 1 := by
    rw [conjTranspose_one, one_mul]
    exact mem_unitaryGroup_iff'.mp hU
  have hTgain (x : EuclideanSpace ℂ (Fin q)) : c * ‖x‖ ≤ ‖toEuclideanLin T x‖ := by
    rw [hT, toEuclideanLin_mul_apply]
    have he := norm_toEuclideanLin_apply_eq_of_conjTranspose_mul_eq hGram (toEuclideanLin A x)
    rw [he, toEuclideanLin_one_apply]
    exact hgain x
  have hTdiag (i : Fin q) : c ≤ ‖T i i‖ :=
    le_norm_diagonal_of_upperTriangular T htri hdiag hc hTgain i
  refine ⟨mul_mem (qrPivotPhase_mem_unitary a (T a a)) hU, ?_, ?_, ?_⟩
  · change P * T = (P * U) * A
    rw [hT, Matrix.mul_assoc]
  · intro i j hij
    change (qrPivotPhase a (T a a) * T) i j = 0
    rw [qrPivotPhase, diagonal_mul, htri i j hij, mul_zero]
  · intro j
    by_cases hj : j = a
    · subst j
      exact ⟨‖T a a‖, hTdiag a, qrPivotPhase_mul_pivot a T⟩
    · have hlt : j.val + 1 < q := by
        have hne : j.val ≠ a.val := fun h ↦ hj (Fin.ext h)
        have := j.isLt
        omega
      obtain ⟨d, hd, he⟩ := hpos j hlt
      refine ⟨d, ?_, ?_⟩
      · simpa [he, Real.norm_of_nonneg hd.le] using hTdiag j
      · change (qrPivotPhase a (T a a) * T) j j = _
        rw [qrPivotPhase, diagonal_mul, ite_eq_right hj, one_mul, he]

/-- If the input to positive-diagonal QR is close to a unitary, the adjoint
of the left elimination factor approximates that unitary. The Gram defect
is bounded in terms of the input error. -/
theorem norm_qrUnitary_sub_le {q : ℕ} [NeZero q] {A V L R : Matrix (Fin q) (Fin q) ℂ}
    (hV : V ∈ unitaryGroup (Fin q) ℂ) (hL : L ∈ unitaryGroup (Fin q) ℂ)
    (hR : R = L * A) (htri : R.IsUpperTriangular) (d : Fin q → ℝ)
    (hd : ∀ i, R i i = (d i : ℂ)) (hd₀ : ∀ i, 1 / 2 ≤ d i)
    {δ : ℝ} (hδ : ‖A - V‖ ≤ δ) (hδ₁ : δ ≤ 1 / 2) :
    ‖Lᴴ - V‖ ≤ δ + (q : ℝ) * (2 + 4 * (q : ℝ)) ^ q * (3 * δ) := by
  have hδ₀ := (norm_nonneg _).trans hδ
  have hVnorm : ‖V‖ = 1 := CStarRing.norm_of_mem_unitary hV
  have hAnorm : ‖A‖ ≤ 3 / 2 := by
    calc
      ‖A‖ = ‖(A - V) + V‖ := by rw [sub_add_cancel]
      _ ≤ ‖A - V‖ + ‖V‖ := norm_add_le _ _
      _ ≤ 3 / 2 := by linarith
  have hVGram : Vᴴ * V = 1 := mem_unitaryGroup_iff'.mp hV
  have hLGram : Lᴴ * L = 1 := mem_unitaryGroup_iff'.mp hL
  have hLGram' : L * Lᴴ = 1 := mem_unitaryGroup_iff.mp hL
  have hRnorm : ‖R‖ ≤ 2 := by
    rw [hR, CStarRing.norm_mem_unitary_mul _ hL]
    linarith
  have hRGram : Rᴴ * R = Aᴴ * A := by
    rw [hR, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Lᴴ L A, hLGram, one_mul]
  have hGram : ‖Rᴴ * R - 1‖ ≤ 3 * δ := by
    have he : Aᴴ * A - 1 = Aᴴ * (A - V) + (A - V)ᴴ * V := by
      simp only [mul_sub, sub_mul, conjTranspose_sub, hVGram]
      abel
    rw [hRGram, he]
    calc
      _ ≤ ‖Aᴴ‖ * ‖A - V‖ + ‖(A - V)ᴴ‖ * ‖V‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ (3 / 2) * δ + δ * 1 := by
        rw [l2_opNorm_conjTranspose, l2_opNorm_conjTranspose, hVnorm]
        gcongr
      _ ≤ _ := by linarith
  have hErr : ‖R - 1‖ ≤ (q : ℝ) * (2 + 4 * (q : ℝ)) ^ q * (3 * δ) :=
    norm_upperTriangular_sub_one_le R d hd hd₀ htri hRnorm (by positivity) hGram
  have hleft : R - 1 = L * (A - Lᴴ) := by rw [mul_sub, hR, hLGram']
  have hnorm : ‖Lᴴ - A‖ = ‖R - 1‖ := by
    rw [hleft, CStarRing.norm_mem_unitary_mul _ hL, norm_sub_rev]
  calc
    ‖Lᴴ - V‖ = ‖(Lᴴ - A) + (A - V)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖Lᴴ - A‖ + ‖A - V‖ := norm_add_le _ _
    _ ≤ _ := by rw [hnorm]; linarith

end MPUCircuit
