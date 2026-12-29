/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.GroundSpace.GroundSpace
public import TNLean.MPS.Transfer.Primitivity.Growth.Blocking
public import TNLean.MPS.Tensor.Gauge.WordTupleGauge
public import TNLean.MPS.CanonicalForm.BNT.Separation
import QICLean.Algebra.Matrix.TraceFormDuality
import TNLean.MPS.Tensor.Gauge.WordTupleSeparation
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorDichotomy
import TNLean.MPS.Tensor.GroundSpace.UniqueGroundState
import TNLean.MPS.Tensor.Words.TracePairing
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorGauge

/-!
# Directness of the sum of local ground spaces

Suppose each tensor is injective at a positive length, and no two tensors are related
by a gauge and a scalar. The tuples of words at every sufficiently large length span
the product of the matrix algebras. Equivalently the local ground spaces form a direct
sum, with injective boundary maps. For normal tensors of total dimension at most `K`,
the single-block bound `max 1 (K² - 1)` suffices for the whole family.

We refine the proof of quant-ph/0608197, Lemma `lem:direct-sum`. Sandwich a middle
word of length `M + 1` between two words of length `L`, where the first tensor is
injective at `L` and the second at `M`. A trace relation with nonzero first coefficient
would give inclusion of the first local space in the second. Uniqueness on long rings
then gives gauge equivalence up to a scalar. In a relation involving more blocks, it
suffices to separate a smallest active block from the others, at individual pair lengths.

## Main statements

* `pairTraceSeparatingAt_of_injective_lengths` for unequal injectivity lengths.
* `wordTupleSpanTop_of_injective_lengths` for a family with arbitrary ordering.
* `wordTupleSpanTop_of_common_injective_length` with threshold `max L₀ ((r-1)(3L₀+1))`.
* `WordTupleSpanTop.blocksNotGaugePhaseEquiv` for the converse.
* `wordTupleSpanTop_of_isNormal_of_sum_le` for the quadratic bound.

No normalization of the tensors is assumed.

## References

* Pérez-García, Verstraete, Wolf, Cirac, quant-ph/0608197, Lemma `lem:direct-sum`.
* Cirac, Pérez-García, Schuch, Verstraete, arXiv:1606.00608, lines 317--345.
-/

@[expose] public section

open MPTensor

open scoped Matrix
open Filter

namespace MPSTensor

variable {α : Type*} {D₁ D₂ : ℕ}

/-! ### Two tensors -/

/-- No nonzero pair of matrices annihilates, in the sum of the trace pairings, all pairs of words of
length `S` in the two tensors: `tr(X A^w) + tr(Y B^w) = 0` for all `w` implies `X = 0` and
`Y = 0`. -/
def PairTraceSeparatingAt (A : MPTensor α (Fin D₁)) (B : MPTensor α (Fin D₂)) (S : ℕ) : Prop :=
  ∀ (X : Matrix (Fin D₁) (Fin D₁) ℂ) (Y : Matrix (Fin D₂) (Fin D₂) ℂ),
    (∀ w : Fin S → α, (X * Kraus.evalWord A (List.ofFn w)).trace +
      (Y * Kraus.evalWord B (List.ofFn w)).trace = 0) → X = 0 ∧ Y = 0

/-- If `tr(X A^w) + tr(Y B^w) = 0` for all words of length `L + k + L`, with `X ≠ 0` and `A` block
injective at length `L`, then the local ground space of `A` on `k` sites is contained in that of
`B`.

Source: quant-ph/0608197, proof of Lemma `lem:direct-sum`. -/
private theorem groundSpace_le_of_trace_relation {A : MPTensor α (Fin D₁)}
    {B : MPTensor α (Fin D₂)} {L k : ℕ} (hA : Kraus.IsNBlkInjective A L)
    {X : Matrix (Fin D₁) (Fin D₁) ℂ} {Y : Matrix (Fin D₂) (Fin D₂) ℂ} (hX : X ≠ 0)
    (h : ∀ w : Fin (L + (k + L)) → α, (X * Kraus.evalWord A (List.ofFn w)).trace +
      (Y * Kraus.evalWord B (List.ofFn w)).trace = 0) :
    groundSpace A k ≤ groundSpace B k := by
  rw [groundSpace, LinearMap.range_eq_map,
    ← span_range_evalWord_mul_nonzero_mul_evalWord_eq_top hA hX, Submodule.map_span,
    Submodule.span_le]
  rintro _ ⟨_, ⟨⟨u, v⟩, rfl⟩, rfl⟩
  refine ⟨-(Kraus.evalWord B (List.ofFn u) * Y * Kraus.evalWord B (List.ofFn v)),
    funext fun t ↦ ?_⟩
  have key : ∀ {D : ℕ} (C : MPTensor α (Fin D)) (Z : Matrix (Fin D) (Fin D) ℂ),
      (Z * Kraus.evalWord C (List.ofFn (Fin.append v (Fin.append t u)))).trace =
        (Kraus.evalWord C (List.ofFn t) * (Kraus.evalWord C (List.ofFn u) * Z *
          Kraus.evalWord C (List.ofFn v))).trace := fun C Z ↦ by
    rw [List.ofFn_fin_append, List.ofFn_fin_append, Kraus.evalWord_append, Kraus.evalWord_append,
      ← Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hw := h (Fin.append v (Fin.append t u))
  rw [key, key] at hw
  rw [groundSpaceMap_apply, groundSpaceMap_apply, Matrix.mul_neg, Matrix.trace_neg]
  exact (eq_neg_of_add_eq_zero_left hw).symm

/-- A single inclusion of local ground spaces suffices for gauge equivalence. Only
the larger local space needs an injectivity length strictly below the window size. -/
theorem exists_gaugePhaseEquiv_of_groundSpace_le [Finite α] [NeZero D₁] [NeZero D₂]
    {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)} {L k : ℕ} (hL : 0 < L)
    (hA : Kraus.IsNBlkInjective A L) (hB : Kraus.IsNormal B) (hLk : L < k)
    (h : groundSpace B k ≤ groundSpace A k) :
    ∃ hdim : D₁ = D₂,
      GaugePhaseEquiv (cast (congr_arg (fun n ↦ MPTensor α (Fin n)) hdim) A) B := by
  refine exists_gaugePhaseEquiv_of_frequently_mpv_eq_mul ⟨L, hL, hA⟩ hB
    ((eventually_ge_atTop k).mono fun N hN ↦ ?_).frequently
  have hle : chainGroundSpace B k N ≤ chainGroundSpace A k N := by
    rw [chainGroundSpace, chainGroundSpace, ite_eq_left hN, ite_eq_left hN]
    exact iInf_mono fun _ ↦ iInf_mono fun _ ↦ Submodule.comap_mono h
  rw [chainGroundSpace_eq_mpvSubmodule_normal hA hL hLk hN] at hle
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hle (mpv_mem_chainGroundSpace B k N hN))
  exact ⟨c, fun σ ↦ (congrFun hc σ).symm⟩

/-- Equal local ground spaces on more than `L` sites determine the tensor up to
gauge and a scalar when the first tensor is injective at `L` and the second normal. -/
theorem exists_gaugePhaseEquiv_of_groundSpace_eq [Finite α] [NeZero D₁] [NeZero D₂]
    {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)} {L k : ℕ} (hL : 0 < L)
    (hA : Kraus.IsNBlkInjective A L) (hB : Kraus.IsNormal B) (hLk : L < k)
    (h : groundSpace A k = groundSpace B k) :
    ∃ hdim : D₁ = D₂,
      GaugePhaseEquiv (cast (congr_arg (fun n ↦ MPTensor α (Fin n)) hdim) A) B :=
  exists_gaugePhaseEquiv_of_groundSpace_le hL hA hB hLk h.ge

private theorem pairTraceSeparatingAt_of_normal_left [Finite α] [NeZero D₁] [NeZero D₂]
    {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)} {L M : ℕ}
    (hn : Kraus.IsNormal A) (hM : 0 < M)
    (hA : Kraus.IsNBlkInjective A L) (hB : Kraus.IsNBlkInjective B M)
    (hNot : ∀ hdim : D₁ = D₂,
      ¬ GaugePhaseEquiv (cast (congr_arg (fun n ↦ MPTensor α (Fin n)) hdim) A) B) :
    PairTraceSeparatingAt A B (L + (M + 1 + L)) := by
  intro X Y h
  have hX : X = 0 := by
    by_contra hne
    obtain ⟨hdim, hg⟩ := exists_gaugePhaseEquiv_of_groundSpace_le hM hB hn
      (Nat.lt_succ_self M) (groundSpace_le_of_trace_relation hA hne h)
    subst D₂
    exact hNot rfl hg.symm
  refine ⟨hX, (injective_iff_map_eq_zero _).mp (groundSpaceMap_injective_of_isNBlkInjective
    (Kraus.isNBlkInjective_of_le hM hB (show M ≤ L + (M + 1 + L) by omega))) Y ?_⟩
  funext w
  rw [groundSpaceMap_apply, Matrix.trace_mul_comm, Pi.zero_apply]
  simpa only [hX, zero_mul, Matrix.trace_zero, zero_add] using h w

/-- **Separation at unequal lengths.** A trace relation at length `L + (M + 1 + L)`
with nonzero first coefficient would put the first local space inside the second at
length `M + 1`. This sharpens the two-block argument of quant-ph/0608197,
Lemma `lem:direct-sum`. -/
theorem pairTraceSeparatingAt_of_injective_lengths [Finite α] [NeZero D₁] [NeZero D₂]
    {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)} {L M : ℕ}
    (hL : 0 < L) (hM : 0 < M)
    (hA : Kraus.IsNBlkInjective A L) (hB : Kraus.IsNBlkInjective B M)
    (hNot : ∀ hdim : D₁ = D₂,
      ¬ GaugePhaseEquiv (cast (congr_arg (fun n ↦ MPTensor α (Fin n)) hdim) A) B) :
    PairTraceSeparatingAt A B (L + (M + 1 + L)) :=
  pairTraceSeparatingAt_of_normal_left ⟨_, hL, hA⟩ hM hA hB hNot

/-- Separation at the common length of quant-ph/0608197, Lemma `lem:direct-sum`. -/
theorem pairTraceSeparatingAt_of_isNBlkInjective [Finite α] [NeZero D₁] [NeZero D₂]
    {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)} {L₀ : ℕ} (hL₀ : 0 < L₀)
    (hA : Kraus.IsNBlkInjective A L₀) (hB : Kraus.IsNBlkInjective B L₀)
    (hNot : ∀ hdim : D₁ = D₂,
      ¬ GaugePhaseEquiv (cast (congr_arg (fun n ↦ MPTensor α (Fin n)) hdim) A) B) :
    PairTraceSeparatingAt A B (3 * (L₀ + 1)) := by
  rw [show 3 * (L₀ + 1) = (L₀ + 1) + (L₀ + 1 + (L₀ + 1)) by omega]
  exact pairTraceSeparatingAt_of_injective_lengths (Nat.succ_pos _) hL₀
    (Kraus.isNBlkInjective_of_le hL₀ hA (Nat.le_succ _)) hB hNot

/-! ### From pairs to families -/

variable {r : ℕ} {dim : Fin r → ℕ}

private theorem PairTraceSeparatingAt.span_eq_top
    {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)} {S : ℕ}
    (h : PairTraceSeparatingAt A B S) :
    Submodule.span ℂ (Set.range fun σ : Fin S → α ↦
      (Kraus.evalWord A (List.ofFn σ), Kraus.evalWord B (List.ofFn σ))) = ⊤ := by
  let f (σ : Fin S → α) := (Kraus.evalWord A (List.ofFn σ), Kraus.evalWord B (List.ofFn σ))
  change Submodule.span ℂ (Set.range f) = ⊤
  refine Matrix.eq_top_of_prod_trace_separating fun Δ hΔ ↦ ?_
  have hzero := h Δ.1 Δ.2 fun σ ↦ hΔ (f σ) (Submodule.subset_span (Set.mem_range_self σ))
  exact Prod.ext hzero.1 hzero.2

private theorem card_le_pred_of_notMem (s : Finset (Fin r)) {i : Fin r} (hi : i ∉ s) :
    s.card ≤ r - 1 := by
  have h := Finset.card_le_univ (insert i s)
  rw [Finset.card_insert_of_notMem hi, Fintype.card_fin] at h
  omega

/-- If the words of length `S` separate each pair of `r ≥ 2` blocks, length `(r-1)S`
suffices for the whole family. Source: quant-ph/0608197, Lemma `lem:direct-sum`. -/
theorem wordTupleSpanTop_mul_pred_of_forall_pairTraceSeparatingAt (hr : 2 ≤ r)
    (A : (k : Fin r) → MPTensor α (Fin (dim k))) {S : ℕ}
    (hSep : ∀ k j : Fin r, j ≠ k → PairTraceSeparatingAt (A k) (A j) S) :
    WordTupleSpanTop A ((r - 1) * S) := by
  apply eq_top_iff.mpr
  intro X _
  refine mem_span_wordTuple_of_pairwise A dim (fun _ _ ↦ S) ?_ ?_ X ?_
  · intro i j hij _ Z _
    exact (hSep i j hij.symm).span_eq_top.ge Submodule.mem_top
  · intro i s hi _
    rw [Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right S (card_le_pred_of_notMem s hi)
  · intro i
    have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr hr
    obtain ⟨j, hji⟩ := exists_ne i
    have hinj : Kraus.IsNBlkInjective (A i) S := by
      apply Matrix.eq_top_of_trace_separating
      intro Z hZ
      exact (hSep i j hji Z 0 fun σ ↦ by
        rw [zero_mul, Matrix.trace_zero, add_zero]
        exact hZ _ (Submodule.subset_span (Set.mem_range_self σ))).1
    have hinj' : Kraus.IsNBlkInjective (A i) ((r - 1) * S) := by
      rcases Nat.eq_zero_or_pos S with rfl | hS
      · simpa using hinj
      exact Kraus.isNBlkInjective_of_le hS hinj (Nat.le_mul_of_pos_left _ (by omega))
    exact hinj'.ge Submodule.mem_top

/-- **Simultaneous injectivity with individual lengths.** For each block `i`, sum
`2 Lᵢ + Lⱼ + 1` only over the other blocks `j` of at least its weight. Any ordering
of the blocks may be used. -/
theorem wordTupleSpanTop_of_injective_lengths [Finite α] [∀ k, NeZero (dim k)]
    (A : (k : Fin r) → MPTensor α (Fin (dim k))) (w L : Fin r → ℕ)
    (hpos : ∀ k, 0 < L k) (hInj : ∀ k, Kraus.IsNBlkInjective (A k) (L k))
    (hDistinct : BlocksNotGaugePhaseEquiv A) {n : ℕ} (hL : ∀ i, L i ≤ n)
    (hsum : ∀ i (s : Finset (Fin r)), i ∉ s → (∀ j ∈ s, w i ≤ w j) →
      ∑ j ∈ s, (L i + (L j + 1 + L i)) ≤ n) : WordTupleSpanTop A n := by
  apply eq_top_iff.mpr
  intro X _
  refine mem_span_wordTuple_of_pairwise A w (fun i j ↦ L i + (L j + 1 + L i)) ?_ hsum X ?_
  · intro i j hij _ Z _
    exact (pairTraceSeparatingAt_of_injective_lengths (hpos i) (hpos j) (hInj i) (hInj j)
      (hDistinct i j hij)).span_eq_top.ge Submodule.mem_top
  · intro i
    exact (Kraus.isNBlkInjective_of_le (hpos i) (hInj i) (hL i)).ge Submodule.mem_top

/-- **Directness of the sum of local ground spaces.** A common length `L₀ > 0`
gives the threshold `max L₀ ((r-1)(3L₀+1))`, improving the bound
`max L₀ (3(r-1)(L₀+1))` of quant-ph/0608197, Lemma `lem:direct-sum`. -/
theorem wordTupleSpanTop_of_common_injective_length [Finite α] [∀ k, NeZero (dim k)]
    (A : (k : Fin r) → MPTensor α (Fin (dim k))) {L₀ : ℕ} (hL₀ : 0 < L₀)
    (hInj : ∀ k, Kraus.IsNBlkInjective (A k) L₀) (hDistinct : BlocksNotGaugePhaseEquiv A)
    {n : ℕ} (hn : max L₀ ((r - 1) * (3 * L₀ + 1)) ≤ n) : WordTupleSpanTop A n := by
  obtain ⟨hn₀, hn⟩ := max_le_iff.mp hn
  apply wordTupleSpanTop_of_injective_lengths A dim (fun _ ↦ L₀) (fun _ ↦ hL₀)
    hInj hDistinct (fun _ ↦ hn₀)
  intro i s hi _
  rw [Finset.sum_const, smul_eq_mul, show L₀ + (L₀ + 1 + L₀) = 3 * L₀ + 1 by omega]
  exact (Nat.mul_le_mul_right _ (card_le_pred_of_notMem s hi)).trans hn

/-- The direct-sum lemma with the length of quant-ph/0608197, Lemma `lem:direct-sum`. -/
theorem wordTupleSpanTop_of_ge_of_isNBlkInjective [Finite α] [∀ k, NeZero (dim k)]
    (A : (k : Fin r) → MPTensor α (Fin (dim k))) {L₀ : ℕ} (hL₀ : 0 < L₀)
    (hInj : ∀ k, Kraus.IsNBlkInjective (A k) L₀) (hDistinct : BlocksNotGaugePhaseEquiv A)
    {n : ℕ} (hn : max L₀ (3 * (r - 1) * (L₀ + 1)) ≤ n) : WordTupleSpanTop A n := by
  refine wordTupleSpanTop_of_common_injective_length A hL₀ hInj hDistinct
    (le_trans (max_le_max_left _ ?_) hn)
  rw [mul_comm 3 (r - 1), mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

/-- **Converse.** If the tuples of words of some length span the product of the matrix algebras, no
two of the tensors are related by a gauge and a scalar: a combination of words that vanishes on one
of two related tensors vanishes on the other, whereas the span contains the tuple that is zero at
one label and the identity at the other. -/
theorem WordTupleSpanTop.blocksNotGaugePhaseEquiv
    {A : (k : Fin r) → MPTensor α (Fin (dim k))} {S : ℕ} (hSpan : WordTupleSpanTop A S)
    (hD : ∀ k, 0 < dim k) : BlocksNotGaugePhaseEquiv A := by
  rintro j k hjk hdim ⟨X, ζ, -, hX⟩
  have : NeZero (dim k) := ⟨(hD k).ne'⟩
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp
    (hSpan.ge (Submodule.mem_top (x := Pi.single (M := fun k ↦
      Matrix (Fin (dim k)) (Fin (dim k)) ℂ) k 1)))
  have hzero : ∀ {D₁ D₂ : ℕ} (h : D₁ = D₂) (B : MPTensor α (Fin D₁)),
      (c.sum fun w z ↦ z • Kraus.evalWord B (List.ofFn w)) = 0 →
        (c.sum fun w z ↦ z • Kraus.evalWord
          (cast (congrArg (fun D ↦ MPTensor α (Fin D)) h) B) (List.ofFn w)) = 0 := by
    rintro D₁ _ rfl B hB
    exact hB
  have hk : (c.sum fun w z ↦ z • Kraus.evalWord (A k) (List.ofFn w)) = 1 := by
    simpa [Finsupp.sum, wordTuple] using congrFun hc k
  have hj : (c.sum fun w z ↦ z • Kraus.evalWord (A j) (List.ofFn w)) = 0 := by
    simpa [Finsupp.sum, wordTuple, hjk] using congrFun hc j
  refine one_ne_zero (α := Matrix (Fin (dim k)) (Fin (dim k)) ℂ) (hk.symm.trans ?_)
  have h := congrArg (fun M ↦ ζ ^ S • ((X : Matrix _ _ ℂ) * M *
    ((X⁻¹ : GL (Fin (dim k)) ℂ) : Matrix _ _ ℂ))) (hzero hdim (A j) hj)
  simp only [Finsupp.sum, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, Matrix.mul_zero,
    Matrix.zero_mul, smul_zero] at h
  rw [← h]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  beta_reduce
  rw [evalWord_gaugePhase X ζ hX, List.length_ofFn, Matrix.mul_smul, Matrix.smul_mul,
    smul_comm]

/-! ### Normal tensors -/

private lemma blockInjectivityBound_le {a : ℕ} (ha : 0 < a) :
    blockInjectivityBound a ≤ a ^ 2 := by
  unfold blockInjectivityBound
  have : 0 < a ^ 2 := by positivity
  omega

/-- The sum of the asymmetric lengths is at most the single-block threshold
in the total dimension. After the first pair, the cross term already contains
twice the dimension of the distinguished block. -/
private lemma sum_pair_length_le {a : ℕ} (ha : 0 < a)
    (s : Finset (Fin r)) (hs : ∀ j ∈ s, a ≤ dim j) :
    ∑ j ∈ s, ((a ^ 2 - 1) + (blockInjectivityBound (dim j) + 1 +
      (a ^ 2 - 1))) ≤ blockInjectivityBound (a + ∑ j ∈ s, dim j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hai := hs i (Finset.mem_insert_self i s)
    have hs' : ∀ j ∈ s, a ≤ dim j := fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)
    have h₁ : a ^ 2 - 1 + 1 = a ^ 2 := Nat.sub_add_cancel (show 0 < a ^ 2 by positivity)
    have h₂ := blockInjectivityBound_le (ha.trans_le hai)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    rcases s.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · rw [Finset.sum_empty, Finset.sum_empty, add_zero, add_zero]
      apply le_trans _ (le_max_right _ _)
      apply Nat.le_sub_of_add_le
      nlinarith
    · have hsum : a ≤ ∑ j ∈ s, dim j :=
        (hs' j hj).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj)
      have hstep : (a ^ 2 - 1) + (blockInjectivityBound (dim i) + 1 +
          (a ^ 2 - 1)) + blockInjectivityBound (a + ∑ j ∈ s, dim j) ≤
          blockInjectivityBound (a + (dim i + ∑ j ∈ s, dim j)) := by
        generalize (∑ j ∈ s, dim j) = b at hsum ⊢
        have hprev := blockInjectivityBound_le (show 0 < a + b by omega)
        apply le_trans _ (le_max_right _ _)
        apply Nat.le_sub_of_add_le
        nlinarith
      exact (Nat.add_le_add_left (ih hs') _).trans hstep

/-- **Quadratic simultaneous injectivity.** Inequivalent normal tensors of total bond
dimension at most `K` span the product algebra at every length at least
`max 1 (K² - 1)`. This strengthens the quintic estimate of arXiv:1606.00608,
Proposition `propblockinj`, lines 317–345, using the projected dimension count. -/
theorem wordTupleSpanTop_of_isNormal_of_sum_le [Finite α]
    (A : (k : Fin r) → MPTensor α (Fin (dim k))) (hNormal : ∀ k, Kraus.IsNormal (A k))
    (hdim : ∀ k, 0 < dim k) (hDistinct : BlocksNotGaugePhaseEquiv A) {K n : ℕ}
    (hsum : ∑ k, dim k ≤ K) (hn : blockInjectivityBound K ≤ n) :
    WordTupleSpanTop A n := by
  have : ∀ k, NeZero (dim k) := fun k ↦ ⟨(hdim k).ne'⟩
  apply eq_top_iff.mpr
  intro X _
  refine mem_span_wordTuple_of_pairwise A dim
    (fun i j ↦ (dim i ^ 2 - 1) + (blockInjectivityBound (dim j) + 1 + (dim i ^ 2 - 1)))
    ?_ ?_ X ?_
  · intro i j hij _ Z _
    exact (pairTraceSeparatingAt_of_normal_left (hNormal i) (blockInjectivityBound_pos _)
      ((hNormal i).isNBlkInjective_of_sq_sub_one_le le_rfl)
      (isNBlkInjective_blockInjectivityBound _ (hNormal j))
      (hDistinct i j hij)).span_eq_top.ge Submodule.mem_top
  · intro i s hi hs
    refine (sum_pair_length_le (hdim i) s hs).trans ((blockInjectivityBound_mono ?_).trans hn)
    rw [← Finset.sum_insert hi]
    exact (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans hsum
  · intro i
    have hd : dim i ≤ K := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)).trans hsum
    exact (isNBlkInjective_of_blockInjectivityBound_le _ (hNormal i) hd hn).ge Submodule.mem_top

/-- Comparison with the bound of arXiv:1606.00608, Proposition `propblockinj`. -/
theorem blockInjectivityBound_succ_le_three_mul_pow_five {K : ℕ} (hK : 0 < K) :
    blockInjectivityBound K + 1 ≤ 3 * K ^ 5 := by
  have hsq := Nat.pow_le_pow_right hK (show 2 ≤ 5 by decide)
  have hlin : K ≤ K ^ 5 := Nat.le_self_pow (by decide) _
  have := blockInjectivityBound_le hK
  omega

/-- The original quintic estimate in arXiv:1606.00608, Proposition `propblockinj`,
lines 317–345, including the additional site for a parent interaction. -/
theorem exists_wordTupleSpanTop_succ_le_three_mul_pow_five [Finite α]
    (A : (k : Fin r) → MPTensor α (Fin (dim k))) (hNormal : ∀ k, Kraus.IsNormal (A k))
    (hdim : ∀ k, 0 < dim k) (hDistinct : BlocksNotGaugePhaseEquiv A) {K : ℕ} (hK : 0 < K)
    (hsum : ∑ k, dim k ≤ K) : ∃ L : ℕ, 0 < L ∧ L + 1 ≤ 3 * K ^ 5 ∧ WordTupleSpanTop A L := by
  exact ⟨_, blockInjectivityBound_pos K, blockInjectivityBound_succ_le_three_mul_pow_five hK,
    wordTupleSpanTop_of_isNormal_of_sum_le A hNormal hdim hDistinct hsum le_rfl⟩

/-- **Common length for normal tensors.** Normal tensors of positive bond dimension, no two of them
related by a gauge and a scalar, have a common length `L ≥ 1` at which the tuples of words span the
product of the matrix algebras.

The scalar cannot be dropped: the words of `A` and `-A` agree up to a sign, so their pairs do not
span the product, although `A` and `-A` need not be related by a gauge.

Source: arXiv:1606.00608, lines 317--345. -/
theorem exists_positive_wordTupleSpanTop_of_isNormal [Finite α]
    {A : (k : Fin r) → MPTensor α (Fin (dim k))} (hNormal : ∀ k, Kraus.IsNormal (A k))
    (hdim : ∀ k, 0 < dim k) (hDistinct : BlocksNotGaugePhaseEquiv A) :
    ∃ L : ℕ, 0 < L ∧ WordTupleSpanTop A L := by
  exact ⟨_, blockInjectivityBound_pos (∑ i, dim i),
    wordTupleSpanTop_of_isNormal_of_sum_le A hNormal hdim hDistinct le_rfl le_rfl⟩

/-- For normal tensors of positive bond dimension, no two of them related by a gauge and a scalar,
the tuples of words of every sufficiently large length span the product of the matrix algebras.

Source: quant-ph/0608197, Lemma `lem:direct-sum`; arXiv:1606.00608, lines 317--345. -/
theorem exists_forall_ge_wordTupleSpanTop_of_isNormal [Finite α]
    {A : (k : Fin r) → MPTensor α (Fin (dim k))} (hNormal : ∀ k, Kraus.IsNormal (A k))
    (hdim : ∀ k, 0 < dim k) (hDistinct : BlocksNotGaugePhaseEquiv A) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, WordTupleSpanTop A L :=
  have ⟨L₀, hL₀, hSpan⟩ := exists_positive_wordTupleSpanTop_of_isNormal hNormal hdim hDistinct
  ⟨L₀, fun _ hL ↦ wordTupleSpanTop_of_ge A hL₀ hSpan hL⟩

end MPSTensor
