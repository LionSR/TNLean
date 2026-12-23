/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.CanonicalForm.BNTPresentation.PreparedBlocksNormalized
import TNLean.MPS.CanonicalForm.BNTPresentation.SectorBlocking
import TNLean.MPS.CanonicalForm.BlockSeparation.SimultaneousBlocking
import TNLean.MPS.FundamentalTheorem.Sectors.Fundamental

/-!
# The Fundamental Theorem for arbitrary tensors, after blocking

The Fundamental Theorem of matrix product vectors for arbitrary tensors `A` and `B`: no canonical
form is assumed, and a common blocking brings both tensors into block-injective canonical form
(arXiv:1606.00608, lines 214--361 and 1135--1199; arXiv:2011.12127, Section IV, Theorem IV.4 and
Corollary IV.5, lines 1793--1906 and 2114--2124). The periodic Fundamental Theorem is not used.

Every tensor has, at all positive multiples of one blocking length, a presentation by a
left-canonical basis of normal tensors whose one-site matrices span the full product algebra
(`exists_blockInjective_bnt_presentation`). Two tensors therefore have such presentations at a
common length, and the comparison theorems of `Fundamental` apply. A tensor whose vectors all vanish
is presented by the empty basis.

## Main results

* `MPSTensor.wordTupleSpanTop_mul_of_wordTupleSpanTop`
* `MPSTensor.pairTraceSeparatingAt_of_wordTupleSpanTop`
* `MPSTensor.exists_blockInjective_bnt_presentation`
* `MPSTensor.fundamentalTheorem_proportional_afterBlocking`
* `MPSTensor.fundamentalTheorem_equal_afterBlocking`
-/

open MPTensor
open scoped Matrix BigOperators
open Filter

namespace MPSTensor

section WordTupleSpan

variable {α : Type*}

/-- A full simultaneous fixed-length word-tuple span persists at every positive multiple of that
length by concatenating words of the base length.

Source: `arXiv:1606.00608`, lines 317--345; `arXiv:2011.12127`, lines 2114--2124. -/
theorem wordTupleSpanTop_mul_of_wordTupleSpanTop
    {r : ℕ} {dim : Fin r → ℕ}
    (B : (k : Fin r) → MPTensor α (Fin (dim k))) {L m : ℕ} (hm : 0 < m)
    (hSpan : WordTupleSpanTop B L) :
    WordTupleSpanTop B (m * L) := by
  have hEq : L + (m - 1) * L = m * L := by
    cases m with
    | zero => omega
    | succ k => simp [Nat.succ_mul, Nat.add_comm]
  rw [← hEq]
  exact wordTupleSpanTop_add_mul_of_wordTupleSpanTop B hSpan hSpan (m - 1)

/-- Full simultaneous fixed-length direct-sum word span implies homogeneous trace separation for
every distinct ordered pair of blocks at that same length.

Source: `arXiv:1606.00608`, Definition `defnbi` and Proposition `propblockinj`, lines 317--345;
`quant-ph/0608197`, lines 1321--1408. -/
theorem pairTraceSeparatingAt_of_wordTupleSpanTop
    {r : ℕ} {dim : Fin r → ℕ}
    (B : (k : Fin r) → MPTensor α (Fin (dim k))) {L : ℕ}
    (hSpan : WordTupleSpanTop B L) {j k : Fin r} (hjk : j ≠ k) :
    PairTraceSeparatingAt (B j) (B k) L := by
  classical
  intro Δj Δk hΔ
  let Δ : (m : Fin r) → Matrix (Fin (dim m)) (Fin (dim m)) ℂ := fun m =>
    if hmj : m = j then
      cast (congr_arg (fun n => Matrix (Fin n) (Fin n) ℂ) (congr_arg dim hmj.symm)) Δj
    else if hmk : m = k then
      cast (congr_arg (fun n => Matrix (Fin n) (Fin n) ℂ) (congr_arg dim hmk.symm)) Δk
    else 0
  have hZero : ∀ w : Fin L → α,
      (∑ m : Fin r, Matrix.trace (Δ m * Kraus.evalWord (B m) (List.ofFn w))) = 0 := by
    intro w
    have hSupport :
        (∑ m : Fin r, Matrix.trace (Δ m * Kraus.evalWord (B m) (List.ofFn w))) =
          Matrix.trace (Δ j * Kraus.evalWord (B j) (List.ofFn w)) +
            Matrix.trace (Δ k * Kraus.evalWord (B k) (List.ofFn w)) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({j, k} : Finset (Fin r)))]
      · exact Finset.sum_pair hjk
      · intro m _ hm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        simp [Δ, hm.1, hm.2]
    rw [hSupport, show Δ j = Δj by simp [Δ], show Δ k = Δk by simp [Δ, hjk.symm]]
    exact hΔ w
  have hAll := block_matrices_eq_zero_of_wordTupleSpanTop_trace B hSpan Δ hZero
  exact ⟨by simpa [Δ] using hAll j, by simpa [Δ, hjk.symm] using hAll k⟩

end WordTupleSpan

variable {α : Type*} [Fintype α]

omit [Fintype α] in
/-- A sector decomposition with no basis tensor has bond dimension zero. -/
private lemma totalDim_eq_zero_of_basisCount_eq_zero {P : SectorDecomposition α}
    (h : P.basisCount = 0) : P.totalDim = 0 := by
  have : IsEmpty (Fin P.basisCount) := by rw [h]; infer_instance
  have : IsEmpty (Fin P.totalCopies) := P.flatIndexEquiv.symm.isEmpty
  exact Fintype.sum_empty _

/-- **Block-injective presentation of an arbitrary tensor.**

For every tensor `A` there is a length `p₀ > 0` such that, for every positive multiple `p` of
`p₀`, the blocked tensor `A^[p]` generates the vectors of a sector decomposition `P` whose one-site
matrices span the full product algebra. The basis of `P` is nonempty exactly when `A` generates a
nonzero vector at some positive length, and `P` is then a presentation by a left-canonical basis of
normal tensors.

Source: `arXiv:1606.00608`, lines 214--345 and 1135--1148; `arXiv:2011.12127`,
lines 1793--1885 and 2114--2124. -/
theorem exists_blockInjective_bnt_presentation {D : ℕ} (A : MPTensor α (Fin D)) :
    ∃ p₀ : ℕ, 0 < p₀ ∧ ∀ p : ℕ, 0 < p → p₀ ∣ p →
      ∃ P : SectorDecomposition (Fin p → α),
        SameMPV₂Pos (Kraus.block A p) P.toTensor ∧ WordTupleSpanTop P.basis 1 ∧
        (0 < P.basisCount ↔ ∃ N : ℕ, 0 < N ∧ ∃ σ : Fin N → α, mpv A σ ≠ 0) ∧
        (0 < P.basisCount → IsLeftCanonicalBNTPresentation P) := by
  classical
  by_cases hA : ∃ N : ℕ, 0 < N ∧ ∃ σ : Fin N → α, mpv A σ ≠ 0
  · obtain ⟨m, hm, r, dim, μ, blocks, hDim, hTP, hPrim, hIrr, -, hμ, hSame⟩ :=
      exists_prepared_BNT_blocks_afterBlocking_pos A
    have hr : 0 < r := by
      refine Nat.pos_of_ne_zero fun hr => ?_
      obtain ⟨N, hN, σ, hσ⟩ := exists_mpv_block_ne_zero A hA m
      subst hr
      exact hσ (by rw [hSame N hN σ, mpv_toTensorFromBlocks_eq_sum, Fintype.sum_empty])
    obtain ⟨P, hPblocks, hP, -⟩ :=
      exists_isLeftCanonicalBNTPresentation_of_tp_primitive_irr_blocks μ blocks hDim hTP hPrim
        hIrr hμ hr
    obtain ⟨L, hL, hSpan⟩ := exists_positive_wordTupleSpanTop_of_isNormal hP.basis_normal
      hP.basis_dim_pos hP.toIsBNTSectorPresentation.blocks_not_gaugePhaseEquiv
    refine ⟨m * L, Nat.mul_pos hm hL, ?_⟩
    rintro p hp ⟨c, rfl⟩
    have hc : 0 < c := Nat.pos_of_mul_pos_left hp
    have hLc : 0 < c * L := Nat.mul_pos hc hL
    let e := nestedBlockEquiv α (show m * L * c = m * (c * L) by ring)
    have hPe := SectorDecomposition.IsLeftCanonicalBNTPresentation.reindexPhysical
      (SectorDecomposition.IsLeftCanonicalBNTPresentation.block hP hLc) e
    refine ⟨(P.block (c * L)).reindexPhysical e, fun N hN σ => ?_,
      (wordTupleSpanTop_reindexPhysical_equiv e (P.block (c * L)).basis 1).2
        (wordTupleSpanTop_block_one P.basis (wordTupleSpanTop_mul_of_wordTupleSpanTop _ hc hSpan)),
      ⟨fun _ => hA, fun _ => hPe.basisCount_pos⟩, fun _ => hPe⟩
    rw [SectorDecomposition.reindexPhysical_toTensor, ← SectorDecomposition.block_toTensor,
      ← reindexPhysical_nestedBlockEquiv_block_block A (show m * L * c = m * (c * L) by ring),
      mpv_reindexPhysical]
    exact (sameMPV₂Pos_block _ _ (hSame.trans hPblocks.symm) _ hLc N hN _).trans
      (mpv_reindexPhysical e (Kraus.block P.toTensor (c * L)) σ).symm
  · push Not at hA
    refine ⟨1, one_pos, fun p hp _ => ?_⟩
    let P : SectorDecomposition (Fin p → α) :=
      { basisCount := 0
        basisDim := fun _ => 0
        basis := fun j => j.elim0
        sectors :=
          { copies := fun _ => 0
            copies_pos := fun j => j.elim0
            weight := fun j => j.elim0
            weight_ne_zero := fun j => j.elim0 } }
    refine ⟨P, fun N hN σ => ?_, Subsingleton.elim _ _,
      ⟨fun h => absurd h (lt_irrefl 0), fun ⟨N, hN, σ, hσ⟩ => absurd (hA N hN σ) hσ⟩,
      fun h => absurd h (lt_irrefl 0)⟩
    rw [mpv_block_eq_mpv_blockConfig, hA _ (Nat.mul_pos hN hp), P.mpv_toTensor_eq_sum_coeff σ]
    exact Fintype.sum_empty _ |>.symm

omit [Fintype α] in
/-- If a tensor has a nonzero vector at some positive length, it has a nonzero vector at infinitely
many lengths.

Source: `arXiv:1606.00608`, lines 214--302 and 1182--1188. -/
private lemma frequently_mpv_ne_zero [Finite α] {D : ℕ} (A : MPTensor α (Fin D))
    (hA : ∃ N : ℕ, 0 < N ∧ ∃ σ : Fin N → α, mpv A σ ≠ 0) :
    ∃ᶠ N in atTop, ∃ σ : Fin N → α, mpv A σ ≠ 0 := by
  refine frequently_atTop.2 fun M => ?_
  obtain ⟨N, hN, σ, hσ⟩ := exists_mpv_block_ne_zero A hA M
  rw [mpv_block_eq_mpv_blockConfig] at hσ
  exact ⟨N * M, Nat.le_mul_of_pos_left M hN, _, hσ⟩

/-- **Fundamental Theorem of matrix product vectors for arbitrary tensors, proportional case.**

Let `A` and `B` be arbitrary tensors whose vectors are proportional, with nonzero factors, at all
large lengths. At one common blocking length `p` they have block-injective presentations `P` and `Q`
by left-canonical bases of normal tensors, which match up to a bijection, unit phases and unitary
similarities, and the sector coefficients are proportional at all large lengths.

Source: `arXiv:1606.00608`, Theorem `thm1` and Corollary `thm:Fundamental-CFII`,
lines 214--352 and 1135--1199; `arXiv:2011.12127`, Section IV, Theorem IV.4. -/
theorem fundamentalTheorem_proportional_afterBlocking
    {D₁ D₂ : ℕ} (A : MPTensor α (Fin D₁)) (B : MPTensor α (Fin D₂))
    (hProp : EventuallyNonzeroProportionalMPV₂ A B) :
    ∃ (p : ℕ), 0 < p ∧
    ∃ (P Q : SectorDecomposition (Fin p → α)),
      SameMPV₂Pos (Kraus.block A p) P.toTensor ∧ SameMPV₂Pos (Kraus.block B p) Q.toTensor ∧
      WordTupleSpanTop P.basis 1 ∧ WordTupleSpanTop Q.basis 1 ∧
      (0 < P.basisCount ↔ ∃ N : ℕ, 0 < N ∧ ∃ σ : Fin N → α, mpv A σ ≠ 0) ∧
      (0 < P.basisCount → IsLeftCanonicalBNTPresentation P) ∧
      (0 < Q.basisCount → IsLeftCanonicalBNTPresentation Q) ∧
      ∃ (β : Fin Q.basisCount ≃ Fin P.basisCount)
        (hDim : ∀ k : Fin Q.basisCount, P.basisDim (β k) = Q.basisDim k)
        (ζ : Fin Q.basisCount → ℂ)
        (U : (k : Fin Q.basisCount) → Matrix.unitaryGroup (Fin (Q.basisDim k)) ℂ),
        (∀ k : Fin Q.basisCount, ‖ζ k‖ = 1) ∧
        (∀ (k : Fin Q.basisCount) (i : Fin p → α),
          Q.basis k i =
            ζ k • ((U k : Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ) *
              (cast (congr_arg (fun n => MPTensor (Fin p → α) (Fin n)) (hDim k))
                (P.basis (β k))) i *
              (U k : Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ)ᴴ)) ∧
        (∀ᶠ N in atTop, ∃ c : ℂ, c ≠ 0 ∧
          ∀ k : Fin Q.basisCount, P.coeff N (β k) = c * (ζ k) ^ N * Q.coeff N k) := by
  obtain ⟨pA, hpA, hPA⟩ := exists_blockInjective_bnt_presentation A
  obtain ⟨pB, hpB, hPB⟩ := exists_blockInjective_bnt_presentation B
  have hp : 0 < pA * pB := Nat.mul_pos hpA hpB
  obtain ⟨P, hAP, hSpanP, hPosP, hLP⟩ := hPA _ hp (Dvd.intro _ rfl)
  obtain ⟨Q, hBQ, hSpanQ, hPosQ, hLQ⟩ := hPB _ hp (Dvd.intro_left _ rfl)
  refine ⟨pA * pB, hp, P, Q, hAP, hBQ, hSpanP, hSpanQ, hPosP, hLP, hLQ, ?_⟩
  have hPQ : EventuallyNonzeroProportionalMPV₂ P.toTensor Q.toTensor := by
    filter_upwards [hProp.block _ hp, eventually_gt_atTop 0] with N ⟨c, hc, hEq⟩ hN
    exact ⟨c, hc, fun σ => by rw [← hAP N hN σ, ← hBQ N hN σ]; exact hEq σ⟩
  have hDir {D₁ D₂ : ℕ} {X : MPTensor α (Fin D₁)} {Y : MPTensor α (Fin D₂)}
      (hXY : EventuallyNonzeroProportionalMPV₂ X Y)
      (hX : ∃ N : ℕ, 0 < N ∧ ∃ σ : Fin N → α, mpv X σ ≠ 0) :
      ∃ N : ℕ, 0 < N ∧ ∃ σ : Fin N → α, mpv Y σ ≠ 0 := by
    obtain ⟨N, ⟨σ, hσ⟩, hN, c, -, hEq⟩ :=
      ((frequently_mpv_ne_zero X hX).and_eventually ((eventually_gt_atTop 0).and hXY)).exists
    exact ⟨N, hN, σ, fun h => hσ (by rw [hEq σ, h, mul_zero])⟩
  by_cases hP : 0 < P.basisCount
  · obtain ⟨β, hDim, ζ, U, hζ, hConj, -, c, hc, N₀, hCoeff⟩ :=
      fundamentalTheorem_proportional_canonicalForm_unitary (hLP hP)
        (hLQ (hPosQ.2 (hDir hProp (hPosP.1 hP)))) hPQ
    refine ⟨β, hDim, ζ, U, hζ, hConj, ?_⟩
    filter_upwards [hc, eventually_gt_atTop N₀] with N hcN hN
    exact ⟨c N, hcN, hCoeff N hN⟩
  · have hQ : ¬ 0 < Q.basisCount := fun h => hP (hPosP.2 (hDir hProp.symm (hPosQ.1 h)))
    have : IsEmpty (Fin P.basisCount) := Fin.isEmpty_iff.2 (Nat.eq_zero_of_not_pos hP)
    have : IsEmpty (Fin Q.basisCount) := Fin.isEmpty_iff.2 (Nat.eq_zero_of_not_pos hQ)
    exact ⟨Equiv.equivOfIsEmpty _ _, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim,
      isEmptyElim, Eventually.of_forall fun _ => ⟨1, one_ne_zero, isEmptyElim⟩⟩

/-- **Fundamental Theorem of matrix product vectors for arbitrary tensors, equal case.**

Let `A` and `B` be arbitrary tensors with the same vectors at every positive length. At one common
blocking length `p` they have block-injective presentations `P` and `Q` by left-canonical bases of
normal tensors, which match up to a bijection, unit phases and unitary similarities; the copies
match with the inverse phases in their weights, and one unitary similarity relates the assembled
tensors.

Source: `arXiv:1606.00608`, Corollary `II_cor2` and Corollary `thm:Fundamental-CFII`,
lines 214--361 and 1135--1199; `arXiv:2011.12127`, Section IV, Corollary IV.5. -/
theorem fundamentalTheorem_equal_afterBlocking
    {D₁ D₂ : ℕ} (A : MPTensor α (Fin D₁)) (B : MPTensor α (Fin D₂))
    (hSame : SameMPV₂Pos A B) :
    ∃ (p : ℕ), 0 < p ∧
    ∃ (P Q : SectorDecomposition (Fin p → α)),
      SameMPV₂Pos (Kraus.block A p) P.toTensor ∧ SameMPV₂Pos (Kraus.block B p) Q.toTensor ∧
      WordTupleSpanTop P.basis 1 ∧ WordTupleSpanTop Q.basis 1 ∧
      (0 < P.basisCount ↔ ∃ N : ℕ, 0 < N ∧ ∃ σ : Fin N → α, mpv A σ ≠ 0) ∧
      (0 < P.basisCount → IsLeftCanonicalBNTPresentation P) ∧
      (0 < Q.basisCount → IsLeftCanonicalBNTPresentation Q) ∧
      ∃ (β : Fin Q.basisCount ≃ Fin P.basisCount)
        (hDim : ∀ k : Fin Q.basisCount, P.basisDim (β k) = Q.basisDim k)
        (τ : (k : Fin Q.basisCount) → Fin (Q.copies k) ≃ Fin (P.copies (β k)))
        (ζ : Fin Q.basisCount → ℂ)
        (Ublock : (k : Fin Q.basisCount) → Matrix.unitaryGroup (Fin (Q.basisDim k)) ℂ)
        (hTotal : P.totalDim = Q.totalDim)
        (U : Matrix.unitaryGroup (Fin Q.totalDim) ℂ),
        (∀ k : Fin Q.basisCount, ‖ζ k‖ = 1) ∧
        (∀ (k : Fin Q.basisCount) (i : Fin p → α),
          Q.basis k i =
            ζ k • ((Ublock k : Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ) *
              (cast (congr_arg (fun n => MPTensor (Fin p → α) (Fin n)) (hDim k))
                (P.basis (β k))) i *
              (Ublock k : Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ)ᴴ)) ∧
        (∀ (k : Fin Q.basisCount) (q : Fin (Q.copies k)),
          Q.weight k q = (ζ k)⁻¹ * P.weight (β k) (τ k q)) ∧
        (∀ i : Fin p → α,
          Q.toTensor i =
            (U : Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ) *
              cast (by rw [hTotal] :
                Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ =
                Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ) (P.toTensor i) *
              (U : Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ)ᴴ) := by
  obtain ⟨pA, hpA, hPA⟩ := exists_blockInjective_bnt_presentation A
  obtain ⟨pB, hpB, hPB⟩ := exists_blockInjective_bnt_presentation B
  have hp : 0 < pA * pB := Nat.mul_pos hpA hpB
  obtain ⟨P, hAP, hSpanP, hPosP, hLP⟩ := hPA _ hp (Dvd.intro _ rfl)
  obtain ⟨Q, hBQ, hSpanQ, hPosQ, hLQ⟩ := hPB _ hp (Dvd.intro_left _ rfl)
  refine ⟨pA * pB, hp, P, Q, hAP, hBQ, hSpanP, hSpanQ, hPosP, hLP, hLQ, ?_⟩
  have hPQ : 0 < P.basisCount ↔ 0 < Q.basisCount := by
    rw [hPosP, hPosQ]
    exact exists_congr fun N => and_congr_right fun hN =>
      exists_congr fun σ => by rw [hSame N hN σ]
  by_cases hP : 0 < P.basisCount
  · exact fundamentalTheorem_equal_canonicalForm_unitary (hLP hP) (hLQ (hPQ.1 hP))
      (hAP.symm.trans ((sameMPV₂Pos_block A B hSame _ hp).trans hBQ))
  · have hP0 := Nat.eq_zero_of_not_pos hP
    have hQ0 := Nat.eq_zero_of_not_pos (mt hPQ.2 hP)
    have hPt := totalDim_eq_zero_of_basisCount_eq_zero hP0
    have hQt := totalDim_eq_zero_of_basisCount_eq_zero hQ0
    have : IsEmpty (Fin P.basisCount) := Fin.isEmpty_iff.2 hP0
    have : IsEmpty (Fin Q.basisCount) := Fin.isEmpty_iff.2 hQ0
    have : IsEmpty (Fin Q.totalDim) := Fin.isEmpty_iff.2 hQt
    exact ⟨Equiv.equivOfIsEmpty _ _, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim,
      hPt.trans hQt.symm, 1, isEmptyElim, isEmptyElim, isEmptyElim, fun _ => Subsingleton.elim _ _⟩

end MPSTensor
