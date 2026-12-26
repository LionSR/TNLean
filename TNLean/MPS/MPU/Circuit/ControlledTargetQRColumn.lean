/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Circuit.ControlledTargetQRExchange
import QICLean.Circuit.Gate.Givens

/-!
# Pivoted column sweeps for rounded QR

An exact sweep extends the leading triangular block by one column.
The earlier columns give the residual used to compare the numerical
and exact pivots. A rounded sweep follows the same exchange and row
operations under an explicit precision condition. Its Boolean graph
retains the pairs used to compute the rotations.

This realizes the column step of Proposition `prop:controlled-approx`
in `docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`.
-/

@[expose] public section

open Matrix QuantumCircuit
open scoped Matrix.Norms.L2Operator

namespace MPUCircuit

variable {ρ : Type*} [Fintype ρ] [DecidableEq ρ]

private theorem pair_norm_ge_left (a b : ℂ) : ‖a‖ ≤ Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) :=
  (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (le_add_of_nonneg_right (sq_nonneg _))

/-- An exact Givens step increases the pivot modulus and zeros the entry
of the eliminated row in the chosen column. -/
theorem givensRowStep_pivot_eliminated (A : Matrix ρ ρ ℂ) {p q k : ρ} (hpq : p ≠ q)
    (hp : 0 < ‖A p k‖) :
    givensRowStep p q k A p k = (Real.sqrt (‖A p k‖ ^ 2 + ‖A q k‖ ^ 2) : ℝ) ∧
      givensRowStep p q k A q k = 0 := by
  have hn : 0 < ‖A p k‖ ^ 2 + ‖A q k‖ ^ 2 := by positivity
  have h := givensPair_mulVec (A p k) (A q k) hn
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  constructor
  · rw [givensRowStep, twoLevel_mul_apply hpq, ite_eq_left rfl]
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
  · rw [givensRowStep, twoLevel_mul_apply hpq, ite_eq_right hpq.symm, ite_eq_left rfl]
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1

/-- The exact row operation is an isometry when the pivot pair is nonzero. -/
theorem givensRowStep_eq_unitary_mul (A : Matrix ρ ρ ℂ) {p q k : ρ} (hpq : p ≠ q)
    (hp : 0 < ‖A p k‖) : ∃ U ∈ unitaryGroup ρ ℂ, givensRowStep p q k A = U * A := by
  refine ⟨twoLevel p q (givensPair (A p k) (A q k)), ?_, rfl⟩
  exact twoLevel_mem_unitary hpq (givensPair_mem_unitaryGroup _ _ (by positivity))

/-- Apply the exact Givens operations in the order of the listed rows. -/
noncomputable def givensColumn (p k : ρ) (l : List ρ) (A : Matrix ρ ρ ℂ) : Matrix ρ ρ ℂ :=
  l.foldl (fun X q ↦ givensRowStep p q k X) A

/-- An exact column sweep preserves the pivot's lower bound, vanishes on the
eliminated rows of its column, and multiplies the matrix by a unitary. If a
column has zeros in all participating rows, those zeros remain. -/
theorem givensColumn_correct (p k : ρ) (l : List ρ) (hl : p ∉ l) (A : Matrix ρ ρ ℂ)
    (hp : 0 < ‖A p k‖) :
    let L := givensColumn p k l A
    (∃ U ∈ unitaryGroup ρ ℂ, L = U * A) ∧
      ‖A p k‖ ≤ ‖L p k‖ ∧ (∀ q ∈ l, L q k = 0) ∧
      (∀ i ∉ p :: l, ∀ j, L i j = A i j) ∧
      ∀ j, (∀ i ∈ p :: l, A i j = 0) → ∀ i ∈ p :: l, L i j = 0 := by
  induction l generalizing A with
  | nil =>
    have he : ∃ U ∈ unitaryGroup ρ ℂ, A = U * A := ⟨1, one_mem _, by simp⟩
    simp [givensColumn, he]
  | cons q l ih =>
    intro L
    have hpq : p ≠ q := fun h ↦ hl (h ▸ List.mem_cons_self)
    have hl' : p ∉ l := fun h ↦ hl (List.mem_cons_of_mem q h)
    let B := givensRowStep p q k A
    have hpB : ‖A p k‖ ≤ ‖B p k‖ := by
      change ‖A p k‖ ≤ ‖givensRowStep p q k A p k‖
      rw [(givensRowStep_pivot_eliminated A hpq hp).1, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      exact pair_norm_ge_left _ _
    have hqB : B q k = 0 := (givensRowStep_pivot_eliminated A hpq hp).2
    obtain ⟨U, hU, hBU⟩ := givensRowStep_eq_unitary_mul A hpq hp
    change B = U * A at hBU
    obtain ⟨⟨V, hV, hLV⟩, hLp, hLzero, hLother, hLcols⟩ := ih hl' B (hp.trans_le hpB)
    have hLB : L = givensColumn p k l B := rfl
    rw [hLB]
    refine ⟨⟨V * U, mul_mem hV hU, by rw [hLV, hBU, Matrix.mul_assoc]⟩,
      hpB.trans hLp, ?_, ?_, ?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj'
      · by_cases hq : j ∈ l
        · exact hLzero j hq
        · exact (hLother j (by simp [hpq.symm, hq]) k).trans hqB
      · exact hLzero j hj'
    · intro i hi j
      have hip : i ≠ p := fun h ↦ hi (h ▸ List.mem_cons_self)
      have hiq : i ≠ q := fun h ↦ hi (h ▸ List.mem_cons_of_mem p List.mem_cons_self)
      have ht : i ∉ p :: l := by simpa [hip, hiq] using hi
      rw [hLother i ht j]
      change givensRowStep p q k A i j = _
      rw [givensRowStep, twoLevel_mul_apply hpq, ite_eq_right hip, ite_eq_right hiq]
    · intro j hz i hi
      have hB (a : ρ) (ha : a ∈ p :: q :: l) : B a j = 0 := by
        change givensRowStep p q k A a j = 0
        rw [givensRowStep, twoLevel_mul_apply hpq, hz p (by simp), hz q (by simp), hz a ha]
        simp
      by_cases hi' : i ∈ p :: l
      · exact hLcols j (fun a ha ↦ hB a (by simp only [List.mem_cons] at ha ⊢; tauto)) i hi'
      · exact (hLother i hi' j).trans (hB i hi)

/-- A nonempty Givens sweep leaves the pivot real, positive and at
least as large as the starting pivot modulus. -/
theorem givensColumn_pivot_posReal (p k : ρ)
    (rows : List ρ) (hne : rows ≠ []) (hsupp : p ∉ rows) (A : Matrix ρ ρ ℂ)
    (hA : 0 < ‖A p k‖) :
    ∃ r : ℝ, ‖A p k‖ ≤ r ∧ givensColumn p k rows A p k = r := by
  induction rows generalizing A with
  | nil => exact False.elim (hne rfl)
  | cons j rows ih =>
    have hpj : p ≠ j := fun h ↦ hsupp (h ▸ List.mem_cons_self)
    let X := givensRowStep p j k A
    let r := Real.sqrt (‖A p k‖ ^ 2 + ‖A j k‖ ^ 2)
    have hr : X p k = (r : ℂ) := (givensRowStep_pivot_eliminated A hpj hA).1
    have hrge : ‖A p k‖ ≤ r := pair_norm_ge_left _ _
    have hX : ‖A p k‖ ≤ ‖X p k‖ := by
      rw [hr, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact hrge
    change ∃ r' : ℝ, ‖A p k‖ ≤ r' ∧ givensColumn p k rows X p k = r'
    by_cases h : rows = []
    · subst rows
      exact ⟨r, hrge, hr⟩
    · obtain ⟨z, hz, he⟩ :=
        ih h (fun hn ↦ hsupp (List.mem_cons_of_mem _ hn)) X (hA.trans_le hX)
      exact ⟨z, hX.trans hz, he⟩

/-- The nonzero leading triangular block provides the residual of the
next column supported on the trailing rows. Subtracting a combination
of the earlier columns removes its leading coordinates. -/
theorem exists_column_residual_of_leading_triangular {q k : ℕ} (hk : k ≤ q)
    (A : Matrix (Fin q) (Fin q) ℂ) (j : Fin q)
    (htri : ∀ b : Fin k, ∀ i : Fin q, b.val < i.val → A i (b.castLE hk) = 0)
    (hdiag : ∀ b : Fin k, A (b.castLE hk) (b.castLE hk) ≠ 0) :
    ∃ u : EuclideanSpace ℂ (Fin q),
      u ∈ Submodule.span ℂ ((fun i ↦ toEuclideanLin A (EuclideanSpace.single i 1)) ''
        {i : Fin q | i.val < k}) ∧
      (∀ i : Fin q, k ≤ i.val → u i = 0) ∧ (∀ i : Fin q, i.val < k → A i j = u i) := by
  let E : Matrix (Fin k) (Fin k) ℂ := A.submatrix (Fin.castLE hk) (Fin.castLE hk)
  have hE : E.IsUpperTriangular := fun a b hab ↦ htri b (a.castLE hk) hab
  have hdet : IsUnit E.det := by
    rw [Matrix.det_of_isUpperTriangular hE, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr (fun b _ ↦ hdiag b)
  let c (i : Fin k) := A (i.castLE hk) j
  let θ := E⁻¹ *ᵥ c
  have hsolve : E *ᵥ θ = c := by
    dsimp only [θ]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv E hdet, Matrix.one_mulVec]
  let u : EuclideanSpace ℂ (Fin q) := ∑ b : Fin k, θ b •
    toEuclideanLin A (EuclideanSpace.single (b.castLE hk) 1)
  have he (i : Fin q) : u i = ∑ b : Fin k, A i (b.castLE hk) * θ b := by
    simp [u, smul_eq_mul, mul_comm]
  refine ⟨u, Submodule.sum_mem _ (fun b _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨b.castLE hk, b.isLt, rfl⟩)), ?_, ?_⟩
  · intro i hi
    rw [he]
    exact Finset.sum_eq_zero (fun b _ ↦ by rw [htri b i (b.isLt.trans_le hi), zero_mul])
  · intro i hi
    have hb := congrFun hsolve ⟨i.val, hi⟩
    rw [he]
    exact hb.symm

/-- The pivoted exact sweep extends a leading upper triangular block by
one column. Its row exchange and rotations act unitarily on the left. -/
theorem givensPivotedColumn_triangular {q : ℕ} (A : Matrix (Fin q) (Fin q) ℂ)
    (k p : Fin q) (hkp : k ≤ p) (l : List (Fin q)) (hl : ∀ i ∈ l, k < i)
    (hcover : ∀ i, k < i → i ∈ l) (hpos : 0 < ‖A p k‖)
    (htri : ∀ i j : Fin q, j < k → j < i → A i j = 0)
    (hdiag : ∀ j : Fin q, j < k → A j j ≠ 0) :
    let L := givensColumn k k l (rowExchange k p A)
    (∃ U ∈ unitaryGroup (Fin q) ℂ, L = U * A) ∧
      (∀ i j : Fin q, j ≤ k → j < i → L i j = 0) ∧
      (∀ j : Fin q, j ≤ k → L j j ≠ 0) ∧
      ∀ i j : Fin q, j < k → L i j = A i j := by
  intro L
  let B := rowExchange k p A
  have hB (i j : Fin q) (hj : j < k) : B i j = A i j := by
    change A (Equiv.swap k p i) j = A i j
    by_cases hi : i = k
    · subst i
      rw [Equiv.swap_apply_left, htri p j hj (lt_of_lt_of_le hj hkp), htri k j hj hj]
    by_cases hi' : i = p
    · subst i
      rw [Equiv.swap_apply_right, htri k j hj hj, htri p j hj (lt_of_lt_of_le hj hkp)]
    rw [Equiv.swap_apply_of_ne_of_ne hi hi']
  have hBp : B k k = A p k := by
    change A (Equiv.swap k p k) k = _
    rw [Equiv.swap_apply_left]
  obtain ⟨⟨U, hU, hLU⟩, hLk, hLzero, hOther, hCols⟩ :=
    givensColumn_correct k k l (fun h ↦ (lt_irrefl k) (hl k h)) B (by rwa [hBp])
  have heq : L = givensColumn k k l B := rfl
  rw [← heq] at hLU hLk hLzero hOther hCols
  have hOld (i j : Fin q) (hj : j < k) : L i j = A i j := by
    by_cases hi : i ∈ k :: l
    · have hZeros (a : Fin q) (ha : a ∈ k :: l) : B a j = 0 := by
        rw [hB a j hj]
        rcases List.mem_cons.mp ha with rfl | ha
        · exact htri _ _ hj hj
        · exact htri a j hj (hj.trans (hl a ha))
      exact (hCols j hZeros i hi).trans ((hB i j hj).symm.trans (hZeros i hi)).symm
    · exact (hOther i hi j).trans (hB i j hj)
  refine ⟨⟨U * Matrix.swap ℂ k p, mul_mem hU (Equiv.swap k p).permMatrix_mem_unitaryGroup, ?_⟩,
    ?_, ?_, hOld⟩
  · rw [hLU, show B = Matrix.swap ℂ k p * A from rowExchange_eq_swap_mul k p A, Matrix.mul_assoc]
  · intro i j hj hji
    rcases lt_or_eq_of_le hj with hj' | rfl
    · rw [hOld i j hj']
      exact htri i j hj' hji
    · exact hLzero i (hcover i hji)
  · intro j hj
    rcases lt_or_eq_of_le hj with hj' | he
    · rw [hOld j j hj']
      exact hdiag j hj'
    · rw [he]
      exact norm_pos_iff.mp ((show 0 < ‖B k k‖ by rwa [hBp]).trans_le hLk)

namespace ComplexWord

/-- Apply successive rounded Givens row updates in the listed order. -/
def roundedGivensColumn {w : ℕ} (f : ℕ) (p k : ρ) (l : List ρ)
    (B : Matrix ρ ρ (ComplexWord w)) : Matrix ρ ρ (ComplexWord w) :=
  l.foldl (fun X q ↦ roundedGivensRowStep f p q k X) B

/-- The rounded column sweep follows the exact sweep starting from a
pivot of modulus at least `s`. The precision condition maintains the
required pivot length and word range at every update. -/
theorem norm_roundedGivensColumn_sub_le {w f : ℕ} (p k : ρ) (l : List ρ) (hl : p ∉ l)
    (A : Matrix ρ ρ ℂ) (hA : ‖A‖ ≤ 3 / 2) (B : Matrix ρ ρ (ComplexWord w))
    {s u : ℝ} (hs : 0 < s) (hp : s ≤ ‖A p k‖) (hu : 0 ≤ u) (hw : 2 * f + 5 < w)
    (hf : (2 ^ f : ℝ)⁻¹ ≤ s / 4)
    (hround : (Fintype.card ρ : ℝ) * ((2 + 16 / s) * (2 ^ f : ℝ)⁻¹) ≤ u) :
    let C := 2 + 4 * ‖A‖ / s
    ‖(Matrix.of fun i j ↦ (B i j).decode f) - A‖ ≤ u →
    C ^ l.length * u ≤ min (s / 4) (1 / 2) →
    ‖(Matrix.of fun i j ↦ (roundedGivensColumn f p k l B i j).decode f) - givensColumn p k l A‖ ≤
      C ^ l.length * u := by
  induction l generalizing A B u with
  | nil =>
    intro C hstart hsmall
    simpa [givensColumn, roundedGivensColumn] using hstart
  | cons q l ih =>
    intro C hstart hsmall
    have hpq : p ≠ q := fun h ↦ hl (h ▸ List.mem_cons_self)
    have hl' : p ∉ l := fun h ↦ hl (List.mem_cons_of_mem q h)
    have hC : 1 ≤ C := by
      dsimp [C]
      linarith [div_nonneg (show 0 ≤ 4 * ‖A‖ by positivity) hs.le]
    have hstart' : u ≤ min (s / 4) (1 / 2) :=
      (le_mul_of_one_le_left hu (one_le_pow₀ hC : 1 ≤ C ^ (q :: l).length)).trans hsmall
    let M : Matrix ρ ρ ℂ := Matrix.of fun i j ↦ (B i j).decode f
    have hM : ‖M‖ ≤ 2 := by
      calc
        ‖M‖ = ‖(M - A) + A‖ := by rw [sub_add_cancel]
        _ ≤ ‖M - A‖ + ‖A‖ := norm_add_le _ _
        _ ≤ 2 := by linarith [(hstart.trans hstart').trans (min_le_right _ _)]
    let A' := givensRowStep p q k A
    let B' := roundedGivensRowStep f p q k B
    obtain ⟨U, hU, hUA⟩ := givensRowStep_eq_unitary_mul A hpq (hs.trans_le hp)
    have hn' : ‖A'‖ = ‖A‖ := by
      change ‖givensRowStep p q k A‖ = ‖A‖
      rw [hUA, CStarRing.norm_mem_unitary_mul _ hU]
    have hp' : s ≤ ‖A' p k‖ := by
      change s ≤ ‖givensRowStep p q k A p k‖
      rw [(givensRowStep_pivot_eliminated A hpq (hs.trans_le hp)).1, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact hp.trans (pair_norm_ge_left _ _)
    have hentry (i j : ρ) : ‖(B i j).decode f‖ ≤ 2 := (norm_apply_le_l2_opNorm M i j).trans hM
    have hpLen : s ≤ Real.sqrt (‖A p k‖ ^ 2 + ‖A q k‖ ^ 2) := hp.trans (pair_norm_ge_left _ _)
    have hstep := norm_decode_roundedGivensRowStep_sub_exact_le B A hpq hentry hw hs hpLen hf
      ((hstart.trans hstart').trans (min_le_left _ _))
    change ‖(Matrix.of fun i j ↦ (B' i j).decode f) - A'‖ ≤
      (1 + 4 * ‖A‖ / s) * ‖M - A‖ + (Fintype.card ρ : ℝ) * ((2 + 16 / s) * (2 ^ f : ℝ)⁻¹) at hstep
    have he : ‖(Matrix.of fun i j ↦ (B' i j).decode f) - A'‖ ≤ C * u := by
      refine hstep.trans ?_
      calc
        _ ≤ (1 + 4 * ‖A‖ / s) * u + u := by
          exact add_le_add (mul_le_mul_of_nonneg_left hstart (by positivity)) hround
        _ = _ := by dsimp [C]; ring
    have hU : 0 ≤ C * u := mul_nonneg (zero_le_one.trans hC) hu
    have hpost : (2 + 4 * ‖A'‖ / s) ^ l.length * (C * u) = C ^ (q :: l).length * u := by
      rw [hn', List.length_cons, pow_succ]
      change C ^ l.length * (C * u) = C ^ l.length * C * u
      rw [mul_assoc]
    have hout := ih hl' A' (hn'.trans_le hA) B' hp' hU
      (hround.trans (le_mul_of_one_le_left hu hC)) he (hpost.trans_le hsmall)
    rw [hpost] at hout
    exact hout

/-- Error for a whole pivoted column sweep. The pivot comes from the
largest represented candidate. The earlier-column residual gives its
exact lower bound after the exchange, without any error from the swap. -/
theorem norm_roundedPivotedColumn_sub_le {w f m : ℕ} (p k : ρ) (l : List ρ) (hl : p ∉ l)
    (A : Matrix ρ ρ ℂ) (hA : ‖A‖ ≤ 3 / 2) (B : Matrix ρ ρ (ComplexWord w))
    (e : Fin m → ρ) (i : Fin m) {c s u : ℝ} (hc : 0 < c) (hs : 0 < s) (hu : 0 ≤ u)
    (hgain : ∀ x : EuclideanSpace ℂ ρ, c * ‖x‖ ≤ ‖toEuclideanLin A x‖)
    {I : Set ρ} (hk : k ∉ I) {z : EuclideanSpace ℂ ρ}
    (hz : z ∈ Submodule.span ℂ ((fun j ↦ toEuclideanLin A (EuclideanSpace.single j 1)) '' I))
    (hz₀ : ∀ j, z (e j) = 0) (hzero : ∀ j ∉ Set.range e, A j k = z j)
    (hmax : ∀ j, ‖(B (e j) k).decode f‖ ≤ ‖(B (e i) k).decode f‖)
    (hgap : s + 2 * u ≤ c / Real.sqrt (Fintype.card ρ)) (hw : 2 * f + 5 < w)
    (hf : (2 ^ f : ℝ)⁻¹ ≤ s / 4)
    (hround : (Fintype.card ρ : ℝ) * ((2 + 16 / s) * (2 ^ f : ℝ)⁻¹) ≤ u) :
    let C := 2 + 4 * ‖A‖ / s
    ‖(Matrix.of fun i j ↦ (B i j).decode f) - A‖ ≤ u →
    C ^ l.length * u ≤ min (s / 4) (1 / 2) →
    ‖(Matrix.of fun i' j ↦ (roundedGivensColumn f p k l (rowExchange p (e i) B) i' j).decode f) -
      givensColumn p k l (rowExchange p (e i) A)‖ ≤ C ^ l.length * u := by
  intro C hstart hsmall
  let M : Matrix ρ ρ ℂ := Matrix.of fun i j ↦ (B i j).decode f
  have hp := norm_pivot_after_rowExchange_ge A M e i p k hc hgain hk hz hz₀ hzero hmax
  have hnorm : ‖rowExchange p (e i) A‖ = ‖A‖ := by
    rw [rowExchange_eq_swap_mul]
    exact CStarRing.norm_mem_unitary_mul _ (Equiv.swap p (e i)).permMatrix_mem_unitaryGroup
  have hstart' : ‖(Matrix.of fun i' j ↦ (rowExchange p (e i) B i' j).decode f) -
      rowExchange p (e i) A‖ ≤ u := by
    change ‖rowExchange p (e i) M - rowExchange p (e i) A‖ ≤ u
    rwa [norm_rowExchange_sub]
  have he := norm_roundedGivensColumn_sub_le p k l hl (rowExchange p (e i) A) (hnorm.trans_le hA)
    (rowExchange p (e i) B) hs (show s ≤ ‖rowExchange p (e i) A p k‖ by linarith)
    hu hw hf hround hstart'
  rw [hnorm] at he
  exact he hsmall

/-- The two represented entries used by each Givens step, immediately
before that step updates the matrix. -/
def roundedGivensColumnPair {w : ℕ} (f : ℕ) (p k : ρ) :
    (l : List ρ) → Matrix ρ ρ (ComplexWord w) → Fin l.length → ComplexWord w × ComplexWord w
  | [], _, i => Fin.elim0 i
  | q :: l, B, i => Fin.cases (B p k, B q k)
      (roundedGivensColumnPair f p k l (roundedGivensRowStep f p q k B)) i

omit [Fintype ρ] in
/-- A pair read immediately before a rounded update is obtained by
applying the prefix of preceding updates. -/
theorem roundedGivensColumnPair_eq_take {w : ℕ} (f : ℕ) (p k : ρ) (l : List ρ)
    (B : Matrix ρ ρ (ComplexWord w)) (i : Fin l.length) :
    let Y := roundedGivensColumn f p k (l.take i.val) B
    roundedGivensColumnPair f p k l B i = (Y p k, Y l[i.val] k) := by
  induction l generalizing B with
  | nil => exact i.elim0
  | cons r l ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rfl
    · change roundedGivensColumnPair f p k l (roundedGivensRowStep f p r k B) j = _
      rw [ih]
      rfl

/-- The word pair produced for an individual rotation has the same
operator-error bound as the prefix ending just before that rotation.
Its exact pivot remains at least `s`. -/
theorem roundedGivensColumnPair_correct {w f : ℕ} (p k : ρ) (l : List ρ) (hl : p ∉ l)
    (A : Matrix ρ ρ ℂ) (hA : ‖A‖ ≤ 3 / 2) (B : Matrix ρ ρ (ComplexWord w))
    {s u : ℝ} (hs : 0 < s) (hp : s ≤ ‖A p k‖) (hu : 0 ≤ u) (hw : 2 * f + 5 < w)
    (hf : (2 ^ f : ℝ)⁻¹ ≤ s / 4)
    (hround : (Fintype.card ρ : ℝ) * ((2 + 16 / s) * (2 ^ f : ℝ)⁻¹) ≤ u)
    (hstart : ‖(Matrix.of fun i j ↦ (B i j).decode f) - A‖ ≤ u) :
    let C := 2 + 4 * ‖A‖ / s
    C ^ l.length * u ≤ min (s / 4) (1 / 2) →
    ∀ i : Fin l.length,
      let r := l[i.val]
      let X := givensColumn p k (l.take i.val) A
      let z := roundedGivensColumnPair f p k l B i
      s ≤ ‖X p k‖ ∧
        ‖z.1.decode f - X p k‖ ≤ C ^ i.val * u ∧
        ‖z.2.decode f - X r k‖ ≤ C ^ i.val * u ∧
        s / 2 ≤ ‖z.1.decode f‖ ∧ ‖z.1.decode f‖ ≤ 2 ∧ ‖z.2.decode f‖ ≤ 2 := by
  intro C hsmall i r X z
  let l' := l.take i.val
  let Y : Matrix ρ ρ ℂ := Matrix.of fun i j ↦ (roundedGivensColumn f p k l' B i j).decode f
  have hl' : p ∉ l' := fun h ↦ hl (List.mem_of_mem_take h)
  have hlen : l'.length = i.val := by simp [l']
  have hC : 1 ≤ C := by dsimp [C]; linarith [div_nonneg (by positivity : 0 ≤ 4 * ‖A‖) hs.le]
  have hsmall' : C ^ l'.length * u ≤ min (s / 4) (1 / 2) :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC (hlen.le.trans i.isLt.le)) hu).trans hsmall
  have herr :=
    norm_roundedGivensColumn_sub_le p k l' hl' A hA B hs hp hu hw hf hround hstart hsmall'
  change ‖Y - X‖ ≤ C ^ l'.length * u at herr
  obtain ⟨⟨U, hU, hX⟩, hnorm, _, _, _⟩ := givensColumn_correct p k l' hl' A (hs.trans_le hp)
  have hXnorm : ‖X‖ ≤ 3 / 2 := by
    change X = U * A at hX
    rw [hX, CStarRing.norm_mem_unitary_mul _ hU]
    exact hA
  have hYnorm : ‖Y‖ ≤ 2 := by
    calc
      _ = ‖(Y - X) + X‖ := by rw [sub_add_cancel]
      _ ≤ ‖Y - X‖ + ‖X‖ := norm_add_le _ _
      _ ≤ _ := by linarith [(herr.trans hsmall').trans (min_le_right _ _)]
  rw [hlen] at herr
  have hz : z = (roundedGivensColumn f p k l' B p k, roundedGivensColumn f p k l' B r k) :=
    roundedGivensColumnPair_eq_take f p k l B i
  have herr₁ : ‖Y p k - X p k‖ ≤ C ^ i.val * u :=
    (norm_apply_le_l2_opNorm (Y - X) p k).trans herr
  have hpY : s / 2 ≤ ‖Y p k‖ := by
    have hdiff := (abs_norm_sub_norm_le (Y p k) (X p k)).trans herr₁
    rw [hlen] at hsmall'
    linarith [neg_le_of_abs_le hdiff, hp.trans hnorm, hsmall'.trans (min_le_left _ _)]
  rw [hz]
  exact ⟨hp.trans hnorm, herr₁, (norm_apply_le_l2_opNorm (Y - X) r k).trans herr, hpY,
    (norm_apply_le_l2_opNorm Y p k).trans hYnorm, (norm_apply_le_l2_opNorm Y r k).trans hYnorm⟩

end ComplexWord
end MPUCircuit

namespace MPUCircuit.ArctanCircuit

open Std.Internal.Sat
open scoped Std.Internal.Sat.AIG

variable {α : Type} [Hashable α] [DecidableEq α] {w : ℕ}
variable {ρ : Type} [Fintype ρ] [DecidableEq ρ]

/-- Compile all rounded updates in a column in one graph. The original
references for each step's pivot pair are kept for angle computation. -/
noncomputable def roundedGivensColumnCircuit {aig : AIG α} (f : ℕ) (p k : ρ) (hw : 0 < w)
    {v : ρ → ρ → (α → Bool) → ComplexWord w} (r : ∀ i j, ComplexWordRef aig (v i j)) :
    (l : List ρ) → Built aig (l.length * ((60 * w ^ 2 + 144 * w + (f + 2) * (51 * w ^ 2 + 58 * w)) +
      Fintype.card ρ * (384 * w ^ 2 + 532 * w))) (fun g ↦
      (∀ i j, ComplexWordRef g (fun a ↦ ComplexWord.roundedGivensColumn f p k l
        (Matrix.of fun i j ↦ v i j a) i j)) ×
      (∀ t : Fin l.length,
        ComplexWordRef g (fun a ↦ (ComplexWord.roundedGivensColumnPair f p k l
          (Matrix.of fun i j ↦ v i j a) t).1) ×
        ComplexWordRef g (fun a ↦ (ComplexWord.roundedGivensColumnPair f p k l
          (Matrix.of fun i j ↦ v i j a) t).2)))
  | [] => ⟨aig, ⟨le_rfl, fun _ _ ↦ rfl⟩, by simp, r, fun i ↦ Fin.elim0 i⟩
  | q :: l => by
    let out := (roundedGivensRowStepCircuit f r p q k hw).bind fun h running ↦
      (roundedGivensColumnCircuit f p k hw running l).map fun {g} h' (finish, tail) ↦
        let hp := prefix_trans h h'
        (finish, (Fin.cases ⟨(r p k).cast hp, (r q k).cast hp⟩ tail :
          ∀ t : Fin (q :: l).length,
            ComplexWordRef g (fun a ↦ (ComplexWord.roundedGivensColumnPair f p k (q :: l)
              (Matrix.of fun i j ↦ v i j a) t).1) ×
            ComplexWordRef g (fun a ↦ (ComplexWord.roundedGivensColumnPair f p k (q :: l)
              (Matrix.of fun i j ↦ v i j a) t).2)))
    exact out.enlarge (by simp only [List.length_cons, Nat.add_mul, one_mul]; omega)

/-- The column circuit returns the final rounded entries and the actual
pairs used to determine each rotation, with a linear bound in the number
of eliminated rows. -/
theorem roundedGivensColumnCircuit_correct {aig : AIG α} (f : ℕ) (p k : ρ) (hw : 0 < w)
    {v : ρ → ρ → (α → Bool) → ComplexWord w} (r : ∀ i j, ComplexWordRef aig (v i j)) (l : List ρ) :
    let out := roundedGivensColumnCircuit f p k hw r l
    out.graph.decls.size ≤ aig.decls.size +
      l.length * ((60 * w ^ 2 + 144 * w + (f + 2) * (51 * w ^ 2 + 58 * w)) +
        Fintype.card ρ * (384 * w ^ 2 + 532 * w)) ∧
    (∀ a i j, (evalRefs (out.output.1 i j).real.refs a, evalRefs (out.output.1 i j).imag.refs a) =
      ComplexWord.roundedGivensColumn f p k l (Matrix.of fun i j ↦ v i j a) i j) ∧
    ∀ a t, (evalRefs (out.output.2 t).1.real.refs a, evalRefs (out.output.2 t).1.imag.refs a) =
      (ComplexWord.roundedGivensColumnPair f p k l (Matrix.of fun i j ↦ v i j a) t).1 ∧
      (evalRefs (out.output.2 t).2.real.refs a, evalRefs (out.output.2 t).2.imag.refs a) =
      (ComplexWord.roundedGivensColumnPair f p k l (Matrix.of fun i j ↦ v i j a) t).2 := by
  intro out
  exact ⟨out.size_le, fun a i j ↦ (out.output.1 i j).evalRefs_eq a,
    fun a t ↦ ⟨(out.output.2 t).1.evalRefs_eq a, (out.output.2 t).2.evalRefs_eq a⟩⟩

/-- Compile a pivoted column sweep in one graph. The selected swap flags,
final matrix, and pre-update Givens pairs are returned together. -/
noncomputable def pivotedGivensColumnCircuit {aig : AIG α} {n : ℕ} (f : ℕ) (p k : ρ) (hw : 0 < w)
    {v : ρ → ρ → (α → Bool) → ComplexWord w} (r : ∀ i j, ComplexWordRef aig (v i j))
    (e : Fin (n + 1) → ρ) (l : List ρ) :
    let idx (a : α → Bool) := (largestScoreWord n (fun j ↦ (v (e j) k a).modulusSqWord)).1
    let X (a : α → Bool) := conditionalRowExchanges p e (fun j ↦ idx a == BitVec.ofNat w j.val)
      (List.finRange (n + 1)) (Matrix.of fun i j ↦ v i j a)
    Built aig (((n + 1) * (30 * w ^ 2 + 22 * w + Fintype.card ρ * (12 * w)) + n * (12 * w)) +
      l.length * ((60 * w ^ 2 + 144 * w + (f + 2) * (51 * w ^ 2 + 58 * w)) +
        Fintype.card ρ * (384 * w ^ 2 + 532 * w))) (fun g ↦
      (∀ j : Fin (n + 1), Bit g (fun a ↦ idx a == BitVec.ofNat w j.val)) ×
      (∀ i j, ComplexWordRef g (fun a ↦ ComplexWord.roundedGivensColumn f p k l (X a) i j)) ×
      (∀ t : Fin l.length,
        ComplexWordRef g (fun a ↦ (ComplexWord.roundedGivensColumnPair f p k l (X a) t).1) ×
        ComplexWordRef g (fun a ↦ (ComplexWord.roundedGivensColumnPair f p k l (X a) t).2))) := by
  intro idx X
  exact (pivotedRowExchangeCircuit r p k e).bind fun _ (flags, matrix) ↦
    (roundedGivensColumnCircuit f p k hw matrix l).map fun h (finish, pairs) ↦
      (fun j ↦ (flags j).cast h, finish, pairs)

/-- The selected flags, final entries, and all recorded pairs of a
pivoted column circuit refer to the same maximizing candidate. -/
theorem pivotedGivensColumnCircuit_correct {aig : AIG α} {n : ℕ} (f : ℕ) (p k : ρ) (hw : 0 < w)
    {v : ρ → ρ → (α → Bool) → ComplexWord w} (r : ∀ i j, ComplexWordRef aig (v i j))
    (e : Fin (n + 1) → ρ) (l : List ρ)
    (hV : ∀ a i, ‖(v (e i) k a).decode f‖ ≤ 2) (hw' : 2 * f + 2 < w) (hm : n + 1 ≤ 2 ^ w) :
    let out := pivotedGivensColumnCircuit f p k hw r e l
    out.graph.decls.size ≤ aig.decls.size +
      (((n + 1) * (30 * w ^ 2 + 22 * w + Fintype.card ρ * (12 * w)) + n * (12 * w)) +
        l.length * ((60 * w ^ 2 + 144 * w + (f + 2) * (51 * w ^ 2 + 58 * w)) +
          Fintype.card ρ * (384 * w ^ 2 + 532 * w))) ∧
    ∀ a, ∃ i : Fin (n + 1),
      let X := rowExchange p (e i) (Matrix.of fun j b ↦ v j b a)
      (∀ j, ‖(v (e j) k a).decode f‖ ≤ ‖(v (e i) k a).decode f‖) ∧
      (∀ j, ⟦out.graph, (out.output.1 j).ref, a⟧ = decide (j = i)) ∧
      (∀ j b, (evalRefs (out.output.2.1 j b).real.refs a,
        evalRefs (out.output.2.1 j b).imag.refs a) =
          ComplexWord.roundedGivensColumn f p k l X j b) ∧
      ∀ t, (evalRefs (out.output.2.2 t).1.real.refs a, evalRefs (out.output.2.2 t).1.imag.refs a) =
        (ComplexWord.roundedGivensColumnPair f p k l X t).1 ∧
        (evalRefs (out.output.2.2 t).2.real.refs a, evalRefs (out.output.2.2 t).2.imag.refs a) =
        (ComplexWord.roundedGivensColumnPair f p k l X t).2 := by
  intro out
  refine ⟨out.size_le, fun a ↦ ?_⟩
  let idx := (largestScoreWord n (fun j ↦ (v (e j) k a).modulusSqWord)).1
  obtain ⟨i, hi, hmax⟩ := largestModulusWord_correct n (fun j ↦ v (e j) k a) (hV a) hw' hm
  have hflag (j : Fin (n + 1)) : (idx == BitVec.ofNat w j.val) = decide (j = i) :=
    indexEqualityFlag_eq_decide idx i j hi hm
  have hX := conditionalRowExchanges_eq p e (fun j ↦ idx == BitVec.ofNat w j.val) i hflag
    (Matrix.of fun j l ↦ v j l a)
  refine ⟨i, hmax, fun j ↦ ((out.output.1 j).correct a).trans (hflag j), ?_, ?_⟩
  · intro j b
    rw [(out.output.2.1 j b).evalRefs_eq]
    change ComplexWord.roundedGivensColumn f p k l
      (conditionalRowExchanges p e (fun j ↦ idx == BitVec.ofNat w j.val) (List.finRange (n + 1))
        (Matrix.of fun j l ↦ v j l a)) j b = _
    rw [hX]
  · intro t
    rw [(out.output.2.2 t).1.evalRefs_eq, (out.output.2.2 t).2.evalRefs_eq]
    constructor
    · exact congrArg (fun X ↦ (ComplexWord.roundedGivensColumnPair f p k l X t).1) hX
    · exact congrArg (fun X ↦ (ComplexWord.roundedGivensColumnPair f p k l X t).2) hX

end MPUCircuit.ArctanCircuit
