/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.PeriodicBlockSeparation
public import TNLean.MPS.Tensor.Gauge.WordTupleGauge
import QICLean.Algebra.Matrix.TraceFormDuality
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Simultaneous cyclic word spans at quadratic total length

To separate a designated block we only need a linear combination of words which
kills a competing block and acts nontrivially on the designated one. Its length
depends on the competitor alone. Insert a short connecting word before each such
combination to keep the desired boundary matrix nonzero. This gives a bound by
the sum of the individual span lengths plus at most the designated dimension
per competitor. In particular the single-block threshold \(D(D-1)+1\) works also
for a direct sum of total dimension \(D\), with arbitrary periods.
-/

@[expose] public section

noncomputable section

open MPTensor

namespace MPSTensor

variable {α : Type*} {D m L₀ b : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

/-- A shortest word joining two matrices has length strictly below the bond dimension.
The prefix-suffix pairing of its cuts is triangular with nonzero diagonal. -/
theorem exists_short_connecting_word {A : MPTensor α (Fin D)} {X Y : Mat}
    (h : ∃ w : List α, X * Kraus.evalWord A w * Y ≠ 0) :
    ∃ w : List α, w.length < D ∧ X * Kraus.evalWord A w * Y ≠ 0 := by
  classical
  have hex : ∃ n, ∃ w : List α, w.length = n ∧ X * Kraus.evalWord A w * Y ≠ 0 :=
    h.elim fun w hw ↦ ⟨_, w, rfl, hw⟩
  obtain ⟨w, hw, hne⟩ := Nat.find_spec hex
  obtain ⟨p, q, hpq⟩ : ∃ p q, (X * Kraus.evalWord A w * Y) p q ≠ 0 := by
    by_contra! hn
    exact hne (Matrix.ext hn)
  let L : Matrix (Fin (w.length + 1)) (Fin D) ℂ :=
    Matrix.of fun i j ↦ (X * Kraus.evalWord A (w.take i)) p j
  let R : Matrix (Fin D) (Fin (w.length + 1)) ℂ :=
    Matrix.of fun i j ↦ (Kraus.evalWord A (w.drop j) * Y) i q
  have hLR (i j : Fin (w.length + 1)) : (L * R) i j =
      (X * Kraus.evalWord A (w.take i ++ w.drop j) * Y) p q := by
    rw [Kraus.evalWord_append, ← mul_assoc, mul_assoc _ (Kraus.evalWord A (w.drop j)),
      Matrix.mul_apply, Matrix.mul_apply]
    rfl
  have ht : (L * R).IsLowerTriangular := by
    intro i j hij
    change i.val < j.val at hij
    have hzero : X * Kraus.evalWord A (w.take i ++ w.drop j) * Y = 0 := by
      by_contra hn
      exact Nat.find_min hex (m := (w.take i ++ w.drop j).length)
        (by rw [List.length_append, List.length_take, List.length_drop]; omega)
        ⟨_, rfl, hn⟩
    rw [hLR, hzero, Matrix.zero_apply]
  have hu : IsUnit (L * R) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ht.det_ne_zero_iff]
    intro i
    rwa [Matrix.diag_apply, hLR, List.take_append_drop]
  have := (Matrix.rank_mul_le_left L R).trans L.rank_le_card_width
  rw [Matrix.rank_of_isUnit _ hu, Fintype.card_fin, Fintype.card_fin] at this
  exact ⟨w, this, hne⟩

variable [Fintype α]

/-- Every pair of nonzero matrices on a periodic block admits a short connector.
All congruence classes of word lengths together span the entire matrix algebra. -/
theorem PeriodicCyclicSpanData.exists_short_connecting_word [NeZero m]
    {A : MPTensor α (Fin D)} (C : PeriodicCyclicSpanData A m L₀)
    {X Y : Mat} (hX : X ≠ 0) (hY : Y ≠ 0) :
    ∃ w : List α, w.length < D ∧ X * Kraus.evalWord A w * Y ≠ 0 := by
  apply MPSTensor.exists_short_connecting_word
  by_contra! h
  have hz (Z : Mat) : X * Z * Y = 0 := by
    have hsum : (∑ u, ∑ v, C.Q u * Z * C.Q v) = Z := by
      simp only [← Matrix.mul_sum, ← Matrix.sum_mul, C.sum_eq_one, mul_one, one_mul]
    rw [← hsum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    let n := L₀ + (v - u - (L₀ : ZMod m)).val
    have hv : u + (n : ZMod m) = v := by
      simp only [n, Nat.cast_add, ZMod.natCast_zmod_val]
      abel
    have hmem := C.proj_mul_mul_proj_mem u n Z
    rw [hv, ← C.wordSpan_eq n (Nat.le_add_right _ _)] at hmem
    refine (Submodule.span_le (p := LinearMap.ker
      (LinearMap.mulRight ℂ Y ∘ₗ LinearMap.mulLeft ℂ X))).mpr ?_ hmem
    rintro _ ⟨σ, rfl⟩
    exact h _
  obtain ⟨i, p, hip⟩ : ∃ i p, X i p ≠ 0 := by
    by_contra! hn
    exact hX (Matrix.ext hn)
  obtain ⟨q, j, hqj⟩ : ∃ q j, Y q j ≠ 0 := by
    by_contra! hn
    exact hY (Matrix.ext hn)
  have he := congrArg (fun Z ↦ Z i j) (hz (Matrix.single p q 1))
  rw [Matrix.mul_apply, Finset.sum_eq_single q, Matrix.mul_single_apply_same, mul_one,
    Matrix.zero_apply] at he
  · exact mul_ne_zero hip hqj he
  · exact fun k _ hk ↦ by rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hk, zero_mul]
  · simp

variable {dim period length : Fin b → ℕ}
    {A : (j : Fin b) → MPTensor α (Fin (dim j))}

omit [Fintype α] in
/-- A local test outside the second ground space gives a word combination killing
the second block while preserving a nonzero matrix on the first one. -/
theorem exists_wordTuple_of_not_groundSpace_le [Finite α] {j k : Fin b} {n : ℕ}
    (h : ¬ groundSpace (A j) n ≤ groundSpace (A k) n) :
    ∃ T ∈ Submodule.span ℂ (Set.range (wordTuple A n)), T j ≠ 0 ∧ T k = 0 := by
  classical
  let := Fintype.ofFinite α
  obtain ⟨f, ⟨X, rfl⟩, hf⟩ := Set.not_subset.mp h
  obtain ⟨φ, hφ, hker⟩ := Submodule.exists_le_ker_of_notMem hf
  let x := fun σ : Fin n → α ↦ φ (Pi.single σ 1)
  let T := ∑ σ, x σ • wordTuple A n σ
  have he (i : Fin b) (Y : Matrix (Fin (dim i)) (Fin (dim i)) ℂ) :
      (T i * Y).trace = φ (groundSpaceMap (A i) n Y) := by
    let g := groundSpaceMap (A i) n Y
    have hg : (∑ σ, g σ • (Pi.single σ 1 : NSiteSpace α n)) = g := by
      simp only [← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]
    change _ = φ g
    conv_rhs => rw [← hg, map_sum]
    simp only [T, Finset.sum_apply, Pi.smul_apply, Finset.sum_mul, Matrix.smul_mul,
      Matrix.trace_sum, Matrix.trace_smul, map_smul, smul_eq_mul, x, g, groundSpaceMap_apply,
      wordTuple, mul_comm]
  refine ⟨T, Submodule.sum_mem _ fun σ _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨σ, rfl⟩), fun hz ↦ hφ ?_, (Matrix.trace_mul_right_eq_zero_iff _).mp ?_⟩
  · rw [← he, hz, zero_mul, Matrix.trace_zero]
  · intro Y
    rw [he]
    exact hker (show groundSpaceMap (A k) n Y ∈ groundSpace (A k) n from ⟨Y, rfl⟩)

variable [∀ j, NeZero (period j)]

private lemma mem_cyclic_of_mem_wordTuple {n : ℕ}
    (C : ∀ j, PeriodicCyclicSpanData (A j) (period j) (length j))
    {T : ∀ j, Matrix (Fin (dim j)) (Fin (dim j)) ℂ}
    (hT : T ∈ Submodule.span ℂ (Set.range (wordTuple A n))) (j : Fin b) :
    T j ∈ cyclicMatrixSubspace (C j).Q n := by
  refine (Submodule.span_le (p := (cyclicMatrixSubspace (C j).Q n).comap
    (LinearMap.proj j))).mpr ?_ hT
  rintro _ ⟨σ, rfl⟩
  change Kraus.evalWord (A j) (List.ofFn σ) ∈ cyclicMatrixSubspace (C j).Q n
  simpa using evalWord_mem_cyclicMatrixSubspace (A j) (C j).Q (C j).shift (List.ofFn σ)

private lemma mul_mem_cyclicBoundarySpace [NeZero m] {Q : ZMod m → Mat} {n l : ℕ}
    {Z P : Mat} (hZ : Z ∈ cyclicBoundarySpace Q (l + n))
    (hP : P ∈ cyclicMatrixSubspace Q l) : Z * P ∈ cyclicBoundarySpace Q n := by
  intro u
  have hi : u - l + ((l + n : ℕ) : ZMod m) = u + n := by push_cast; abel
  rw [← hi, ← mul_assoc, hZ, mul_assoc, hP, sub_add_cancel, ← mul_assoc]

/-- Keep a chosen nonzero boundary alive while eliminating a set of rival blocks. -/
private theorem trace_vanish_of_length
    (hPer : ∀ j, IsPeriodic (period j) (A j))
    (C : ∀ j, PeriodicCyclicSpanData (A j) (period j) (length j))
    (hDistinct : BlocksNotGaugePhaseEquiv A)
    (j : Fin b) (s : Finset (Fin b)) (hj : j ∉ s)
    {n : ℕ} (hn : length j + ∑ k ∈ s, (length k + dim j) ≤ n)
    (Z : ∀ i, Matrix (Fin (dim i)) (Fin (dim i)) ℂ)
    (hZ : Z j ∈ cyclicBoundarySpace (C j).Q n)
    (hs : ∀ k, k ≠ j → k ∉ s → Z k = 0)
    (hz : ∀ Y ∈ Submodule.span ℂ (Set.range (wordTuple A n)),
      ∑ i, (Z i * Y i).trace = 0) : Z j = 0 := by
  induction s using Finset.induction_on generalizing Z n with
  | empty =>
    simp only [Finset.sum_empty, add_zero] at hn
    refine eq_zero_of_trace_mul_evalWord_eq_zero (C j) hn hZ fun σ ↦ ?_
    have hσ := hz _ (Submodule.subset_span ⟨σ, rfl⟩)
    rwa [Finset.sum_eq_single j (fun i _ hi ↦ by rw [hs i hi (by simp), zero_mul,
      Matrix.trace_zero]) (by simp)] at hσ
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk] at hn
    rw [Finset.mem_insert, not_or] at hj
    obtain ⟨hjk, hj⟩ := hj
    by_contra hne
    have hsep : ¬ groundSpace (A j) (length k + 1) ≤ groundSpace (A k) (length k + 1) :=
      not_groundSpace_le_of_not_gaugePhaseEquiv (hPer j) (hPer k) (C k)
        (fun hdim hGP ↦ hDistinct j k hjk hdim (by simpa [eqRec_eq_cast] using hGP))
    obtain ⟨T, hT, hTj, hTk⟩ := exists_wordTuple_of_not_groundSpace_le hsep
    obtain ⟨w, hw, hconn⟩ := (C j).exists_short_connecting_word hne hTj
    let l := w.length + (length k + 1)
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le (show l ≤ n by dsimp [l]; omega)
    let P := fun i ↦ Kraus.evalWord (A i) w * T i
    have hP : P ∈ Submodule.span ℂ (Set.range (wordTuple A l)) := by
      have hW : wordTuple A w.length w.get ∈ Submodule.span ℂ
          (Set.range (wordTuple A w.length)) := Submodule.subset_span ⟨_, rfl⟩
      simpa only [P, wordTuple, List.ofFn_get] using pointwise_mul_mem_span_wordTuple_add A hW hT
    refine hconn ((mul_assoc _ _ _).trans
      (ih hj (n := n') (by dsimp [l] at *; omega) (fun i ↦ Z i * P i)
        (mul_mem_cyclicBoundarySpace hZ (mem_cyclic_of_mem_wordTuple C hP j)) ?_ ?_))
    · intro i hij his
      by_cases hik : i = k
      · subst i
        simp [P, hTk]
      · rw [hs i hij (by simp [hik, his]), zero_mul]
    · intro Y hY
      simpa only [mul_assoc] using hz _ (pointwise_mul_mem_span_wordTuple_add A hP hY)

/-- Simultaneous cyclic spanning from individual thresholds. For each designated block
one pays the sum of all thresholds and its dimension once for each other block. -/
theorem periodic_multiblock_simultaneous_span_of_lengths
    (hPer : ∀ j, IsPeriodic (period j) (A j))
    (C : ∀ j, PeriodicCyclicSpanData (A j) (period j) (length j))
    (hDistinct : BlocksNotGaugePhaseEquiv A)
    {n : ℕ} (hn : ∀ j, length j + ∑ k ∈ Finset.univ.erase j, (length k + dim j) ≤ n)
    (X : ∀ j, Matrix (Fin (dim j)) (Fin (dim j)) ℂ)
    (hX : ∀ j, X j ∈ cyclicMatrixSubspace (C j).Q n) :
    X ∈ Submodule.span ℂ (Set.range (wordTuple A n)) := by
  by_contra h
  obtain ⟨φ, hφ, hker⟩ := Submodule.exists_le_ker_of_notMem h
  obtain ⟨W, rfl⟩ := ((Matrix.piTraceForm fun i ↦ Fin (dim i)).toDual
    Matrix.piTraceForm_nondegenerate).surjective φ
  let Z := fun i ↦ cyclicBoundaryProj (C i).Q n (W i)
  have he (Y : ∀ i, Matrix (Fin (dim i)) (Fin (dim i)) ℂ)
      (hY : ∀ i, Y i ∈ cyclicMatrixSubspace (C i).Q n) :
      ∑ i, (Z i * Y i).trace = ∑ i, (W i * Y i).trace :=
    Finset.sum_congr rfl fun i _ ↦ trace_cyclicBoundaryProj_mul
      (C i).mul_eq_ite (C i).sum_eq_one (W i) (hY i)
  have hz (Y) (hY : Y ∈ Submodule.span ℂ (Set.range (wordTuple A n))) :
      ∑ i, (Z i * Y i).trace = 0 :=
    (he Y (mem_cyclic_of_mem_wordTuple C hY)).trans (hker hY)
  refine hφ ((he X hX).symm.trans (Finset.sum_eq_zero fun j _ ↦ ?_))
  have hj := trace_vanish_of_length hPer C hDistinct j (Finset.univ.erase j) (by simp)
    (hn j) Z (cyclicBoundaryProj_mem (C j).mul_eq_ite n (W j))
    (fun i hi hi' ↦ False.elim (hi' (by simp [hi]))) hz
  rw [hj, zero_mul, Matrix.trace_zero]

/-- Joint threshold retaining each block's period. Connectors cost the
dimension of one designated block for each rival, so the largest
dimension suffices. No least common multiple enters. -/
def periodicTupleSpanBound (dim period : Fin b → ℕ) : ℕ :=
  (∑ i, cyclicWordSpanBound (dim i) (period i)) + (b - 1) * Finset.univ.sup dim

private lemma tuple_cost (j : Fin b) :
    length j + ∑ k ∈ Finset.univ.erase j, (length k + dim j) =
      (∑ k, length k) + (b - 1) * dim j := by
  rw [Finset.sum_add_distrib, ← add_assoc, Finset.add_sum_erase _ _ (Finset.mem_univ j),
    Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ j),
    Finset.card_univ, Fintype.card_fin]

private lemma tuple_bound (a : ℕ) (ha : 0 < a) (s : Finset (Fin b))
    (hd : ∀ j, 0 < dim j) :
    blockInjectivityBound a + ∑ k ∈ s, (blockInjectivityBound (dim k) + a) ≤
      blockInjectivityBound (a + ∑ k ∈ s, dim k) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, add_left_comm (blockInjectivityBound a)]
    refine (Nat.add_le_add_left ih _).trans ?_
    have h := hd j
    generalize ∑ k ∈ s, dim k = u
    have h₁ := blockInjectivityBound_add (dim j)
    have h₂ := blockInjectivityBound_add (a + u)
    have h₃ := blockInjectivityBound_add (a + (dim j + u))
    nlinarith [Nat.le_mul_of_pos_right a h]

/-- The joint bound is always at most the sharp uniform threshold at the
sum of the dimensions. -/
theorem periodicTupleSpanBound_le (hd : ∀ j, 0 < dim j) (hs : ∑ j, dim j ≤ D) :
    periodicTupleSpanBound dim period ≤ periodicWordSpanBound D := by
  have h : (∑ i, cyclicWordSpanBound (dim i) (period i)) ≤ ∑ i, blockInjectivityBound (dim i) :=
    Finset.sum_le_sum fun i _ ↦ cyclicWordSpanBound_le _ _
  unfold periodicTupleSpanBound
  refine (Nat.add_le_add_right h _).trans ?_
  by_cases hb : b = 0
  · subst b
    simp
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin b))
    ⟨⟨0, Nat.pos_of_ne_zero hb⟩, Finset.mem_univ _⟩ dim
  rw [hi, ← tuple_cost (length := fun k ↦ blockInjectivityBound (dim k))]
  refine (tuple_bound (dim i) (hd i) _ hd).trans (blockInjectivityBound_mono ?_)
  rwa [Finset.add_sum_erase _ _ (Finset.mem_univ i)]

omit [∀ j, NeZero (period j)] in
/-- Every constituent has filled its cyclic component by the joint threshold. -/
theorem cyclicWordSpanBound_le_tuple (j : Fin b) :
    cyclicWordSpanBound (dim j) (period j) ≤ periodicTupleSpanBound dim period :=
  (Finset.single_le_sum (f := fun i ↦ cyclicWordSpanBound (dim i) (period i))
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans (Nat.le_add_right _ _)

omit [∀ j, NeZero (period j)] in
/-- Use a bound on total dimension when the individual periods are unknown. -/
theorem periodicTupleSpanBound_le_of_isPeriodic
    (hper : ∀ j, IsPeriodic (period j) (A j)) (hsum : ∑ j, dim j ≤ D) :
    periodicTupleSpanBound dim period ≤ periodicWordSpanBound D := by
  have : ∀ j, NeZero (period j) := fun j ↦ ⟨(hper j).period_pos.ne'⟩
  exact periodicTupleSpanBound_le (fun j ↦ Nat.pos_of_ne_zero (hper j).bondDim_ne_zero) hsum

/-- **Period-sensitive simultaneous separation.** The given cyclic witnesses
can start arbitrarily late. Sharpen each one before summing lengths. -/
theorem periodic_multiblock_simultaneous_span_of_budget
    (hPer : ∀ j, IsPeriodic (period j) (A j))
    (C : ∀ j, PeriodicCyclicSpanData (A j) (period j) (length j))
    (hDistinct : BlocksNotGaugePhaseEquiv A) {n : ℕ} (hn : periodicTupleSpanBound dim period ≤ n)
    (X : ∀ j, Matrix (Fin (dim j)) (Fin (dim j)) ℂ)
    (hX : ∀ j, X j ∈ cyclicMatrixSubspace (C j).Q n) :
    X ∈ Submodule.span ℂ (Set.range (wordTuple A n)) := by
  let C' := fun j ↦ (C j).sharpen (Nat.pos_of_ne_zero (hPer j).bondDim_ne_zero)
  refine periodic_multiblock_simultaneous_span_of_lengths hPer C' hDistinct (fun j ↦ ?_) X hX
  rw [tuple_cost (dim := dim) (length := fun i ↦ cyclicWordSpanBound (dim i) (period i)) j]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Finset.le_sup (f := dim)
    (Finset.mem_univ j))) _).trans hn

/-- **Quadratic simultaneous separation.** The same length \(D(D-1)+1\) as for one block
works for any number of inequivalent periodic blocks with total dimension at most \(D\).
No divisibility or common-period condition on the length is needed. -/
theorem periodic_multiblock_simultaneous_span_quadratic
    (hPer : ∀ j, IsPeriodic (period j) (A j))
    (C : ∀ j, PeriodicCyclicSpanData (A j) (period j) (periodicWordSpanBound (dim j)))
    (hDistinct : BlocksNotGaugePhaseEquiv A) (hD : ∑ j, dim j ≤ D)
    {n : ℕ} (hn : periodicWordSpanBound D ≤ n)
    (X : ∀ j, Matrix (Fin (dim j)) (Fin (dim j)) ℂ)
    (hX : ∀ j, X j ∈ cyclicMatrixSubspace (C j).Q n) :
    X ∈ Submodule.span ℂ (Set.range (wordTuple A n)) := by
  exact periodic_multiblock_simultaneous_span_of_budget hPer C hDistinct
    ((periodicTupleSpanBound_le_of_isPeriodic hPer hD).trans hn)
    X hX

omit [∀ j, NeZero (period j)] in
/-- At the joint threshold every tuple of individual word combinations
is obtained by a single joint combination of the same length. -/
theorem mem_span_wordTuple_of_isPeriodic
    (A : (j : Fin b) → MPTensor α (Fin (dim j)))
    (hPer : ∀ j, IsPeriodic (period j) (A j)) (hDistinct : BlocksNotGaugePhaseEquiv A)
    {L : ℕ} (hL : periodicTupleSpanBound dim period ≤ L)
    (X : ∀ j : Fin b, Matrix (Fin (dim j)) (Fin (dim j)) ℂ)
    (hX : ∀ j, X j ∈ Kraus.wordSpan (A j) L) :
    X ∈ Submodule.span ℂ (Set.range (wordTuple A L)) := by
  have : ∀ j, NeZero (period j) := fun j ↦ ⟨(hPer j).period_pos.ne'⟩
  let C := fun j ↦ Classical.choice (hPer j).exists_cyclicSpanData.2
  exact periodic_multiblock_simultaneous_span_of_budget hPer C hDistinct hL X
    (fun j ↦ wordSpan_le_cyclicMatrixSubspace _ _ (C j).shift _ (hX j))

end MPSTensor
