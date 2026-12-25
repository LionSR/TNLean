/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.GroundSpace.GroundSpace
public import TNLean.MPS.Tensor.Gauge.WordTupleGauge
public import TNLean.MPS.CanonicalForm.BNT.Separation
import QICLean.Algebra.Matrix.TraceFormDuality
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorDichotomy
import TNLean.MPS.Tensor.GroundSpace.UniqueGroundState
import TNLean.MPS.Tensor.Words.TracePairing
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorGauge

/-!
# Directness of the sum of local ground spaces

Let `A_1, …, A_r` be tensors whose words of length `L₀` span the full matrix algebra, no two of
them related by a gauge and a scalar. Then the tuples `(A_1^w, …, A_r^w)` of words of any length
`n ≥ max(L₀, 3(r-1)(L₀+1))` span the full product algebra `⨁_k M_{D_k}(ℂ)`; equivalently, the sum
of the spaces `𝒢_n^{A_k} = {tr(X A_k^w)}` is direct and each map `X ↦ tr(X A_k^w)` is injective.

This is Lemma `lem:direct-sum` of quant-ph/0608197. For two tensors, put `L = L₀ + 1` and suppose
`tr(X A^w) + tr(Y B^w) = 0` for all words of length `3L`. If `X ≠ 0`, the products `A^u X A^v`
span the matrix algebra, hence `𝒢_L^A ⊆ 𝒢_L^B`, and if also `Y ≠ 0` the two spaces are equal.
Then the bond dimensions agree, and the parent Hamiltonians on every ring agree; their ground
vectors are unique, so the matrix product vectors of `A` and `B` are proportional at all large
lengths, and `A` and `B` are related by a gauge and a scalar. For more tensors, words separating
the pairs are concatenated.

## Main statements

* `pairTraceSeparatingAt_of_isNBlkInjective`: the case of two tensors.
* `wordTupleSpanTop_mul_pred_of_forall_pairTraceSeparatingAt`: from pairs to families.
* `wordTupleSpanTop_of_ge_of_isNBlkInjective`: the span of the tuples of words, for tensors that
  are block injective at length `L₀`.
* `WordTupleSpanTop.blocksNotGaugePhaseEquiv`: the converse, the span separates the tensors.
* `exists_wordTupleSpanTop_succ_le_three_mul_pow_five`: for normal tensors of total bond dimension
  at most `K` there is such a length below `3K⁵`.
* `exists_positive_wordTupleSpanTop_of_isNormal`, `exists_forall_ge_wordTupleSpanTop_of_isNormal`:
  the same without the bound, at one positive length and at all large lengths.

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

/-- If `tr(X A^w) + tr(Y B^w) = 0` for all words of length `3L`, with `X ≠ 0` and `A` block
injective at length `L`, then the local ground space of `A` on `L` sites is contained in that of
`B`.

Source: quant-ph/0608197, proof of Lemma `lem:direct-sum`. -/
private theorem groundSpace_le_of_trace_relation {A : MPTensor α (Fin D₁)}
    {B : MPTensor α (Fin D₂)} {L : ℕ} (hA : Kraus.IsNBlkInjective A L)
    {X : Matrix (Fin D₁) (Fin D₁) ℂ} {Y : Matrix (Fin D₂) (Fin D₂) ℂ} (hX : X ≠ 0)
    (h : ∀ w : Fin (L + (L + L)) → α, (X * Kraus.evalWord A (List.ofFn w)).trace +
      (Y * Kraus.evalWord B (List.ofFn w)).trace = 0) :
    groundSpace A L ≤ groundSpace B L := by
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

/-- Let `A` be injective on `L` sites and `B` normal. If they have the same ground space on one
interval of more than `L` sites, then they have the same bond dimension and are related by a gauge
and a scalar: the ground state on every longer ring is unique, so the two matrix product vectors are
proportional. -/
theorem exists_gaugePhaseEquiv_of_groundSpace_eq [Finite α] [NeZero D₁] [NeZero D₂]
    {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)} {L k : ℕ} (hL : 0 < L)
    (hA : Kraus.IsNBlkInjective A L) (hB : Kraus.IsNormal B) (hLk : L < k)
    (h : groundSpace A k = groundSpace B k) :
    ∃ hdim : D₁ = D₂,
      GaugePhaseEquiv (cast (congr_arg (fun n ↦ MPTensor α (Fin n)) hdim) A) B := by
  refine exists_gaugePhaseEquiv_of_frequently_mpv_eq_mul ⟨L, hL, hA⟩ hB
    ((eventually_ge_atTop k).mono fun N hN ↦ ?_).frequently
  have h1 : (mpv B : NSiteSpace α N) ∈ chainGroundSpace B k N := mpv_mem_chainGroundSpace _ _ _ hN
  rw [← chainGroundSpace_eq_of_groundSpace_eq h,
    chainGroundSpace_eq_mpvSubmodule_normal hA hL hLk hN] at h1
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h1
  exact ⟨c, fun σ ↦ (congrFun hc σ).symm⟩

/-- **Two tensors.** Tensors that are block injective at length `L₀ > 0` and not related by a gauge
and a scalar are separated by the pairs of words of length `3(L₀+1)`.

Source: quant-ph/0608197, Lemma `lem:direct-sum`, the case of two blocks. -/
theorem pairTraceSeparatingAt_of_isNBlkInjective [Finite α] [NeZero D₁] [NeZero D₂]
    {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)} {L₀ : ℕ} (hL₀ : 0 < L₀)
    (hA : Kraus.IsNBlkInjective A L₀) (hB : Kraus.IsNBlkInjective B L₀)
    (hNot : ∀ hdim : D₁ = D₂,
      ¬ GaugePhaseEquiv (cast (congr_arg (fun n ↦ MPTensor α (Fin n)) hdim) A) B) :
    PairTraceSeparatingAt A B (3 * (L₀ + 1)) := by
  rw [show 3 * (L₀ + 1) = (L₀ + 1) + ((L₀ + 1) + (L₀ + 1)) by omega]
  intro X Y h
  have hZero : ∀ {D : ℕ} {C : MPTensor α (Fin D)} {Z : Matrix (Fin D) (Fin D) ℂ},
      Kraus.IsNBlkInjective C L₀ → (∀ w : Fin (L₀ + 1 + (L₀ + 1 + (L₀ + 1))) → α,
        (Z * Kraus.evalWord C (List.ofFn w)).trace = 0) → Z = 0 := fun hC hw ↦
    (injective_iff_map_eq_zero _).1 (groundSpaceMap_injective_of_isNBlkInjective
      (Kraus.isNBlkInjective_of_le hL₀ hC (by omega))) _
      (funext fun w ↦ (Matrix.trace_mul_comm _ _).trans (hw w))
  by_cases hX : X = 0
  · subst hX
    exact ⟨rfl, hZero hB fun w ↦ by
      have hw := h w; rwa [Matrix.zero_mul, Matrix.trace_zero, zero_add] at hw⟩
  by_cases hY : Y = 0
  · subst hY
    exact ⟨hZero hA fun w ↦ by
      have hw := h w; rwa [Matrix.zero_mul, Matrix.trace_zero, add_zero] at hw, rfl⟩
  exfalso
  have hA' := Kraus.isNBlkInjective_of_le hL₀ hA (Nat.le_succ L₀)
  have hB' := Kraus.isNBlkInjective_of_le hL₀ hB (Nat.le_succ L₀)
  have hG : groundSpace A (L₀ + 1) = groundSpace B (L₀ + 1) :=
    le_antisymm (groundSpace_le_of_trace_relation hA' hX h)
      (groundSpace_le_of_trace_relation hB' hY fun w ↦ by rw [add_comm]; exact h w)
  obtain ⟨hdim, hGPE⟩ := exists_gaugePhaseEquiv_of_groundSpace_eq hL₀ hA ⟨L₀, hL₀, hB⟩
    (Nat.lt_succ_self L₀) hG
  exact hNot hdim hGPE

/-! ### From pairs to families -/

variable {r : ℕ} {dim : Fin r → ℕ}

/-- A family has the full span of word tuples as soon as every matrix in one block, extended by zero
to the other blocks, is a combination of word tuples. -/
private theorem wordTupleSpanTop_of_forall_exists_mem (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    {n : ℕ} (h : ∀ (k : Fin r) (X : Matrix (Fin (dim k)) (Fin (dim k)) ℂ),
      ∃ M ∈ Submodule.span ℂ (Set.range (wordTuple A n)), M k = X ∧ ∀ j ≠ k, M j = 0) :
    WordTupleSpanTop A n := by
  refine eq_top_iff.2 fun M _ ↦ ?_
  choose N hN hNk hNj using h
  have hM : M = ∑ k, N k (M k) := funext fun j ↦ by
    rw [Finset.sum_apply, Fintype.sum_eq_single j (fun k hk ↦ hNj k (M k) j hk.symm),
      hNk]
  exact hM ▸ Submodule.sum_mem _ fun k _ ↦ hN k (M k)

/-- **From pairs to families.** If every two of the `r ≥ 2` tensors are separated by the pairs of
words of length `S`, then the tuples of words of length `(r-1)S` span the product algebra.

Source: quant-ph/0608197, Lemma `lem:direct-sum`, the induction on the number of blocks. -/
theorem wordTupleSpanTop_mul_pred_of_forall_pairTraceSeparatingAt (hr : 2 ≤ r)
    (A : (k : Fin r) → MPTensor α (Fin (dim k))) {S : ℕ}
    (hSep : ∀ k j : Fin r, j ≠ k → PairTraceSeparatingAt (A k) (A j) S) :
    WordTupleSpanTop A ((r - 1) * S) := by
  classical
  have hPair : ∀ (k j : Fin r), j ≠ k → ∀ X : Matrix (Fin (dim k)) (Fin (dim k)) ℂ,
      ∃ M ∈ Submodule.span ℂ (Set.range (wordTuple A S)), M k = X ∧ M j = 0 := fun k j hjk X ↦ by
    let φ : ((i : Fin r) → Matrix (Fin (dim i)) (Fin (dim i)) ℂ) →ₗ[ℂ]
        Matrix (Fin (dim k)) (Fin (dim k)) ℂ × Matrix (Fin (dim j)) (Fin (dim j)) ℂ :=
      (LinearMap.proj k).prod (LinearMap.proj j)
    have hTop : (Submodule.span ℂ (Set.range (wordTuple A S))).map φ = ⊤ := by
      apply Matrix.eq_top_of_prod_trace_separating
      rintro ⟨Y, Z⟩ hYZ
      obtain ⟨rfl, rfl⟩ := hSep k j hjk Y Z fun w ↦
        hYZ (φ (wordTuple A S w))
          (Submodule.mem_map_of_mem (Submodule.subset_span (Set.mem_range_self w)))
      rfl
    have hX : (X, (0 : Matrix (Fin (dim j)) (Fin (dim j)) ℂ)) ∈
        (Submodule.span ℂ (Set.range (wordTuple A S))).map φ := hTop ▸ Submodule.mem_top
    obtain ⟨M, hM, hMX⟩ := hX
    exact ⟨M, hM, congrArg Prod.fst hMX, congrArg Prod.snd hMX⟩
  have hSelect : ∀ (k : Fin r) (T : Finset (Fin r)), k ∉ T → ∀ n, n = T.card * S →
      ∃ M ∈ Submodule.span ℂ (Set.range (wordTuple A n)), M k = 1 ∧ ∀ j ∈ T, M j = 0 :=
    fun k T ↦ by
    induction T using Finset.induction_on with
    | empty =>
      rintro - n hn
      obtain rfl : n = 0 := by simpa using hn
      exact ⟨fun _ ↦ 1, Submodule.subset_span ⟨Fin.elim0, rfl⟩, rfl, by simp⟩
    | insert j T hj ih =>
      intro hk n hn
      obtain rfl : n = T.card * S + S := by
        rw [hn, Finset.card_insert_of_notMem hj, Nat.add_mul, Nat.one_mul]
      obtain ⟨M, hM, hMk, hMT⟩ := ih (fun h ↦ hk (Finset.mem_insert_of_mem h)) _ rfl
      obtain ⟨N, hN, hNk, hNj⟩ := hPair k j (fun h ↦ hk (h ▸ Finset.mem_insert_self j T)) 1
      refine ⟨fun i ↦ M i * N i, pointwise_mul_mem_span_wordTuple_add A hM hN,
        by simp [hMk, hNk], fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · simp [hNj]
      · simp [hMT i hi]
  refine wordTupleSpanTop_of_forall_exists_mem A fun k X ↦ ?_
  obtain ⟨j, hjk⟩ : ∃ j : Fin r, j ≠ k :=
    have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.2 hr
    exists_ne k
  let T := (Finset.univ.erase k).erase j
  have hT : T.card + 1 = r - 1 := by
    rw [Finset.card_erase_add_one (Finset.mem_erase.2 ⟨hjk, Finset.mem_univ j⟩),
      Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
  obtain ⟨M, hM, hMk, hMT⟩ := hSelect k T (fun h ↦
    Finset.notMem_erase k _ (Finset.mem_of_mem_erase h)) _ rfl
  obtain ⟨N, hN, hNk, hNj⟩ := hPair k j hjk X
  refine ⟨fun i ↦ M i * N i, ?_, by simp [hMk, hNk], fun i hi ↦ ?_⟩
  · rw [← hT, Nat.add_mul, Nat.one_mul]
    exact pointwise_mul_mem_span_wordTuple_add A hM hN
  · by_cases hij : i = j
    · subst hij; simp [hNj]
    · simp [hMT i (Finset.mem_erase.2 ⟨hij, Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩⟩)]

/-- **Directness of the sum of local ground spaces.** Let `r` tensors be block injective at length
`L₀ > 0`, with no two of them related by a gauge and a scalar. Then the tuples of words of every
length `n ≥ max(L₀, 3(r-1)(L₀+1))` span the product of the matrix algebras.

Source: quant-ph/0608197, Lemma `lem:direct-sum`. -/
theorem wordTupleSpanTop_of_ge_of_isNBlkInjective [Finite α] [∀ k, NeZero (dim k)]
    (A : (k : Fin r) → MPTensor α (Fin (dim k))) {L₀ : ℕ} (hL₀ : 0 < L₀)
    (hInj : ∀ k, Kraus.IsNBlkInjective (A k) L₀) (hDistinct : BlocksNotGaugePhaseEquiv A)
    {n : ℕ} (hn : max L₀ (3 * (r - 1) * (L₀ + 1)) ≤ n) : WordTupleSpanTop A n := by
  obtain ⟨hn₀, hn⟩ := max_le_iff.1 hn
  rcases Nat.lt_or_ge r 2 with hr | hr
  · refine wordTupleSpanTop_of_forall_exists_mem A fun k X ↦ ?_
    have hk := Kraus.isNBlkInjective_of_le hL₀ (hInj k) hn₀
    have hTop : (Submodule.span ℂ (Set.range (wordTuple A n))).map
        (LinearMap.proj (R := ℂ) (φ := fun k ↦ Matrix (Fin (dim k)) (Fin (dim k)) ℂ) k) = ⊤ := by
      rw [Submodule.map_span, ← Set.range_comp]
      exact hk
    obtain ⟨M, hM, hMX⟩ := hTop.ge (Submodule.mem_top (x := X))
    exact ⟨M, hM, hMX, fun j hj ↦ absurd (Fin.ext (by omega)) hj⟩
  · refine wordTupleSpanTop_of_ge A (L := (r - 1) * (3 * (L₀ + 1)))
      (Nat.mul_pos (by omega) (by omega))
      (wordTupleSpanTop_mul_pred_of_forall_pairTraceSeparatingAt hr A fun k j hjk ↦
        pairTraceSeparatingAt_of_isNBlkInjective hL₀ (hInj k) (hInj j) (hDistinct k j hjk.symm))
      (le_trans (le_of_eq (by ring)) hn)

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

/-- **Bounded common length.** Normal tensors `A_1, …, A_r`, no two of them related by a gauge and
a scalar, with `∑_k D_k ≤ K`, have a length `L ≥ 1` with `L + 1 ≤ 3K⁵` at which the tuples of words
span the product of the matrix algebras. The length is `max(K⁴, 3(r-1)(K⁴+1))`: words of length `K⁴`
of each tensor span its matrix algebra by the quantum Wielandt inequality.

Source: arXiv:1606.00608, Proposition `propblockinj`, lines 317--345; the additional site is needed
for the range of the parent interaction. -/
theorem exists_wordTupleSpanTop_succ_le_three_mul_pow_five [Finite α]
    (A : (k : Fin r) → MPTensor α (Fin (dim k))) (hNormal : ∀ k, Kraus.IsNormal (A k))
    (hdim : ∀ k, 0 < dim k) (hDistinct : BlocksNotGaugePhaseEquiv A) {K : ℕ} (hK : 0 < K)
    (hsum : ∑ k, dim k ≤ K) : ∃ L : ℕ, 0 < L ∧ L + 1 ≤ 3 * K ^ 5 ∧ WordTupleSpanTop A L := by
  have : ∀ k, NeZero (dim k) := fun k ↦ ⟨(hdim k).ne'⟩
  have hK4 : 0 < K ^ 4 := pow_pos hK 4
  have hInj : ∀ k, Kraus.IsNBlkInjective (A k) (K ^ 4) := fun k ↦
    Kraus.isNBlkInjective_of_le (pow_pos (hdim k) 4)
      (isNBlkInjective_pow_four_of_isNormal (A k) (hNormal k))
      (Nat.pow_le_pow_left ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ k)).trans hsum) 4)
  refine ⟨max (K ^ 4) (3 * (r - 1) * (K ^ 4 + 1)), lt_max_of_lt_left hK4, ?_,
    wordTupleSpanTop_of_ge_of_isNBlkInjective A hK4 hInj hDistinct le_rfl⟩
  have hr : r ≤ K := by
    have h := Finset.card_nsmul_le_sum Finset.univ dim 1 fun k _ ↦ hdim k
    simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
    exact h.trans hsum
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
  have hm : m < (m + 1) ^ 4 := (Nat.lt_succ_self m).trans_le (Nat.le_self_pow (by omega) _)
  have h5 : (m + 1) ^ 5 = m * (m + 1) ^ 4 + (m + 1) ^ 4 := by ring
  have hle : (r - 1) * ((m + 1) ^ 4 + 1) ≤ m * ((m + 1) ^ 4 + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.mul_assoc, h5]
  rw [Nat.mul_add m] at hle
  omega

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
  obtain ⟨L, hL, -, hSpan⟩ := exists_wordTupleSpanTop_succ_le_three_mul_pow_five A hNormal hdim
    hDistinct (Nat.succ_pos _) (Nat.le_succ _)
  exact ⟨L, hL, hSpan⟩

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
