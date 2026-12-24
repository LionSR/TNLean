/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPDO.CyclicActiveSector.CyclicActiveThreeBoundaryTrace
public import TNLean.MPS.Operator.PhysicalSector.PhysicalSectorProductRealization
public import TNLean.MPS.CanonicalForm.SimpleMPO.PhysicalSupportSALTransport
public import TNLean.MPS.MPDO.Entropy.SourceZCLMarginal

/-!
# Retained coordinates for cyclic-active fourth-region marginals

This file develops the dependent open-edge coordinates for a retained
physical-sector chain, the boundary identities, and the diagonal visibility
witnesses used to contract three discarded sites.

**Scope restriction (cyclic-active visibility):** The visibility theorems
`exists_retainedBulkProduct_diag_ne_zero_of_isCyclicActiveSector` and
`exists_cyclicNeighboringProduct_diag_ne_zero_of_isCyclicActiveSector`
construct diagonal witnesses specifically for sectors in
`F.IsCyclicActiveSector` (removing the terminal copy of the initial sector in
the cyclic form) using positivity of the neighboring operators. The retained
open-edge coordinate equivalences (`RetainedOpenEdgeIndex`,
`retainedOpenEdgeEquiv`, `retainedOpenEdgeChainEquiv`, and their projection
lemmas), `retainedBulkProduct`, `appendSectorFiber`, and the nonzero-edge
visibility lemmas
`exists_retainedBulkProduct_diag_ne_zero_of_neighboringOperator_ne_zero`,
`exists_cyclicNeighboringProduct_diag_ne_zero_of_neighboringOperator_ne_zero`,
`trace_cyclicNeighboringProduct_eq_prod_trace`, and
`trace_cyclicNeighboringProduct_sq_eq_prod_trace_sq`
hold for arbitrary sector words over `Fin F.sectorCount`. See
`docs/paper-gaps/cpsv16_commuting_form_to_sal.tex`.

## Reference

* arXiv:1606.00608, Appendix C.2, Proposition 4to2, lines 1606--1617.
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder Kronecker

namespace MPOTensor.PhysicalSectorFactorization

variable {d D : ℕ} {K : MPOTensor d D}

/-- The open-edge coordinates of a retained chain with `n + 1` sites.  The
first component contains the first `n` neighboring edges; the second is the
edge from the last retained site back to the first.

Source: arXiv:1606.00608, Appendix C.2, Proposition `4to2`, lines
1614--1617. -/
abbrev RetainedOpenEdgeIndex (F : PhysicalSectorFactorization K) {n : ℕ}
    (k : Fin (n + 1) → Fin F.sectorCount) :=
  ((j : Fin n) →
      F.NeighborIndex
        (k ((Fin.last n).succAbove j))
        (k ((Fin.last n).succAbove j + 1))) ×
    F.NeighborIndex (k (Fin.last n)) (k (Fin.last n + 1))

/-- Regroup retained site factors into the first `n` neighboring edges and
the remaining boundary edge.

Source: arXiv:1606.00608, Appendix C.2, Proposition `4to2`, lines
1614--1617. -/
def retainedOpenEdgeEquiv (F : PhysicalSectorFactorization K) {n : ℕ}
    (k : Fin (n + 1) → Fin F.sectorCount) :
    F.SectorChainFiber k ≃ F.RetainedOpenEdgeIndex k :=
  (F.cyclicEdgeEquiv k).trans <|
    ((Fin.insertNthEquiv
      (fun i : Fin (n + 1) ↦ F.NeighborIndex (k i) (k (i + 1)))
      (Fin.last n)).symm.trans (Equiv.prodComm _ _))

/-- The cyclic-edge coordinate at an internal retained edge is the
corresponding open-edge coordinate.

Source: arXiv:1606.00608, Appendix C.2, Proposition `4to2`, lines
1614--1617. -/
@[simp] theorem cyclicEdgeEquiv_retainedOpenEdgeEquiv_symm_internal
    (F : PhysicalSectorFactorization K) {n : ℕ}
    (k : Fin (n + 1) → Fin F.sectorCount)
    (x : F.RetainedOpenEdgeIndex k) (i : Fin n) :
    F.cyclicEdgeEquiv k ((F.retainedOpenEdgeEquiv k).symm x)
        ((Fin.last n).succAbove i) = x.1 i := by
  simp [retainedOpenEdgeEquiv]

/-- The two site coordinates adjacent to an internal retained edge recover
that open-edge coordinate.

Source: arXiv:1606.00608, Appendix C.2, Proposition `4to2`, lines
1614--1617. -/
@[simp] theorem retainedOpenEdgeEquiv_symm_internal_edge
    (F : PhysicalSectorFactorization K) {n : ℕ}
    (k : Fin (n + 1) → Fin F.sectorCount)
    (x : F.RetainedOpenEdgeIndex k) (i : Fin n) :
    (((F.retainedOpenEdgeEquiv k).symm x
        ((Fin.last n).succAbove i)).2,
      ((F.retainedOpenEdgeEquiv k).symm x
        ((Fin.last n).succAbove i + 1)).1) = x.1 i := by
  simpa only [cyclicEdgeEquiv_apply] using
    F.cyclicEdgeEquiv_retainedOpenEdgeEquiv_symm_internal k x i

/-- The final cyclic edge of a retained chain is its remaining open-edge
boundary coordinate.

Source: arXiv:1606.00608, Appendix C.2, Proposition `4to2`, lines
1614--1617. -/
@[simp] theorem cyclicEdgeEquiv_retainedOpenEdgeEquiv_symm_last
    (F : PhysicalSectorFactorization K) {n : ℕ}
    (k : Fin (n + 1) → Fin F.sectorCount)
    (x : F.RetainedOpenEdgeIndex k) :
    F.cyclicEdgeEquiv k ((F.retainedOpenEdgeEquiv k).symm x) (Fin.last n) =
      x.2 := by
  simp [retainedOpenEdgeEquiv]

/-- The right coordinate of the last retained site is the left component of
the remaining boundary edge.

Source: arXiv:1606.00608, Appendix C.2, Proposition `4to2`, lines
1614--1617. -/
@[simp] theorem retainedOpenEdgeEquiv_symm_last_right
    (F : PhysicalSectorFactorization K) {n : ℕ}
    (k : Fin (n + 1) → Fin F.sectorCount)
    (x : F.RetainedOpenEdgeIndex k) :
    ((F.retainedOpenEdgeEquiv k).symm x (Fin.last n)).2 = x.2.1 := by
  have h := F.cyclicEdgeEquiv_retainedOpenEdgeEquiv_symm_last k x
  simpa only [cyclicEdgeEquiv_apply] using congrArg Prod.fst h

/-- The left coordinate of the first retained site is the right component of
the remaining boundary edge.

Source: arXiv:1606.00608, Appendix C.2, Proposition `4to2`, lines
1614--1617. -/
@[simp] theorem retainedOpenEdgeEquiv_symm_first_left
    (F : PhysicalSectorFactorization K) {n : ℕ}
    (k : Fin (n + 1) → Fin F.sectorCount)
    (x : F.RetainedOpenEdgeIndex k) :
    ((F.retainedOpenEdgeEquiv k).symm x (Fin.last n + 1)).1 = x.2.2 := by
  have h := F.cyclicEdgeEquiv_retainedOpenEdgeEquiv_symm_last k x
  simpa only [cyclicEdgeEquiv_apply] using congrArg Prod.snd h

/-- The complete retained physical coordinate change: first decompose every
site into a physical sector, then regroup each fixed-sector fiber into open
neighboring edges.

Source: arXiv:1606.00608, Appendix C.2, Proposition `4to2`, lines
1606--1617. -/
noncomputable def retainedOpenEdgeChainEquiv
    (F : PhysicalSectorFactorization K) (n : ℕ) :
    (Fin (n + 1) → Fin (Fintype.card (SectorSiteIndex F))) ≃
      Σ k : Fin (n + 1) → Fin F.sectorCount, F.RetainedOpenEdgeIndex k :=
  (F.sectorCoordinateChainEquiv (n + 1)).trans <|
    Equiv.sigmaCongrRight fun k ↦ F.retainedOpenEdgeEquiv k

/-- The product on the first `n` retained neighboring edges in open-edge
coordinates.

Source: arXiv:1606.00608, Appendix C.2, Proposition `4to2`, lines
1614--1617. -/
noncomputable def retainedBulkProduct
    (F : PhysicalSectorFactorization K) {n : ℕ}
    (k : Fin (n + 1) → Fin F.sectorCount) :
    Matrix
      ((j : Fin n) → F.NeighborIndex
        (k ((Fin.last n).succAbove j))
        (k ((Fin.last n).succAbove j + 1)))
      ((j : Fin n) → F.NeighborIndex
        (k ((Fin.last n).succAbove j))
        (k ((Fin.last n).succAbove j + 1))) ℂ :=
  fun x y ↦ ∏ j : Fin n,
    F.neighboringOperator
      (k ((Fin.last n).succAbove j))
      (k ((Fin.last n).succAbove j + 1)) (x j) (y j)

/-- A finite retained path of nonzero positive neighboring operators has a
nonzero diagonal bulk coefficient.

Source: arXiv:1606.00608, Appendix C.2, Proposition `4to2`, lines
1606--1617. -/
theorem exists_retainedBulkProduct_diag_ne_zero_of_neighboringOperator_ne_zero
    (F : PhysicalSectorFactorization K)
    (hpos : ∀ k h, (F.neighboringOperator k h).PosSemidef)
    {n : ℕ} (k : Fin (n + 1) → Fin F.sectorCount)
    (hedge : ∀ j : Fin n,
      F.neighboringOperator
        (k ((Fin.last n).succAbove j))
        (k ((Fin.last n).succAbove j + 1)) ≠ 0) :
    ∃ x, F.retainedBulkProduct k x x ≠ 0 := by
  classical
  have hdiag : ∀ j : Fin n, ∃ x : F.NeighborIndex
      (k ((Fin.last n).succAbove j))
      (k ((Fin.last n).succAbove j + 1)),
      F.neighboringOperator
        (k ((Fin.last n).succAbove j))
        (k ((Fin.last n).succAbove j + 1)) x x ≠ 0 := by
    intro j
    have htrace : Matrix.trace (F.neighboringOperator
        (k ((Fin.last n).succAbove j))
        (k ((Fin.last n).succAbove j + 1))) ≠ 0 :=
      ne_of_gt ((hpos _ _).trace_pos_of_ne_zero (hedge j))
    rw [Matrix.trace] at htrace
    obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero htrace
    exact ⟨x, hx⟩
  choose x hx using hdiag
  refine ⟨x, ?_⟩
  rw [retainedBulkProduct]
  exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hx j

/-- A finite cyclic word of nonzero positive neighboring operators has a
nonzero diagonal cyclic coefficient.

Source: arXiv:1606.00608, Appendix C.2, Proposition `4to2`, lines
1606--1617. -/
theorem exists_cyclicNeighboringProduct_diag_ne_zero_of_neighboringOperator_ne_zero
    (F : PhysicalSectorFactorization K)
    (hpos : ∀ k h, (F.neighboringOperator k h).PosSemidef)
    {N : ℕ} [NeZero N] (k : Fin N → Fin F.sectorCount)
    (hedge : ∀ i : Fin N, F.neighboringOperator (k i) (k (i + 1)) ≠ 0) :
    ∃ x, F.cyclicNeighboringProduct k x x ≠ 0 := by
  classical
  have hdiag : ∀ i : Fin N, ∃ z : F.NeighborIndex (k i) (k (i + 1)),
      F.neighboringOperator (k i) (k (i + 1)) z z ≠ 0 := by
    intro i
    have htrace : Matrix.trace (F.neighboringOperator (k i) (k (i + 1))) ≠ 0 :=
      ne_of_gt ((hpos _ _).trace_pos_of_ne_zero (hedge i))
    rw [Matrix.trace] at htrace
    obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero htrace
    exact ⟨z, hz⟩
  choose z hz using hdiag
  refine ⟨(F.cyclicEdgeEquiv k).symm z, ?_⟩
  rw [cyclicNeighboringProduct]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
    simpa using hz i

/-- Every cyclic-active sector lies at both ends of a positive-length retained
path with a nonzero diagonal bulk coefficient.

Source: arXiv:1606.00608, Appendix C.2, Proposition `4to2`, lines
1606--1617. -/
theorem exists_retainedBulkProduct_diag_ne_zero_of_isCyclicActiveSector
    (F : PhysicalSectorFactorization K)
    (hpos : ∀ k h, (F.neighboringOperator k h).PosSemidef)
    {q : Fin F.sectorCount} (hq : F.IsCyclicActiveSector q) :
    ∃ n : ℕ, 0 < n ∧ ∃ k : Fin (n + 1) → Fin F.sectorCount,
      k 0 = q ∧ k (Fin.last n) = q ∧
      ∃ x, F.retainedBulkProduct k x x ≠ 0 := by
  classical
  obtain ⟨h, hqh, hreturn⟩ := hq
  obtain ⟨l, hchain, hlast⟩ :=
    List.exists_isChain_cons_of_relationReflTransGen hreturn
  let tail := h :: l
  let n := tail.length
  let k : Fin (n + 1) → Fin F.sectorCount := fun i ↦ (q :: tail).get i
  have hcycle : List.IsChain
      (fun a b ↦ F.neighboringOperator a b ≠ 0) (q :: tail) := by
    exact hchain.cons_cons hqh
  have hn : 0 < n := by simp [n, tail]
  have hk0 : k 0 = q := by simp [k]
  have hklast : k (Fin.last n) = q := by
    change (q :: tail).get (Fin.last n) = q
    simpa [n, tail, List.get_eq_getElem, List.getLast_eq_getElem] using hlast
  have hedge : ∀ j : Fin n,
      F.neighboringOperator
        (k ((Fin.last n).succAbove j))
        (k ((Fin.last n).succAbove j + 1)) ≠ 0 := by
    intro j
    rw [Fin.succAbove_last_apply]
    have hidx : j.castSucc + 1 = j.succ := by
      ext
      simp
    rw [hidx]
    have hj0 : (j : ℕ) < (q :: tail).length := by
      simp [n]
    have hj1 : (j : ℕ) + 1 < (q :: tail).length := by
      simp [n]
    have hj := (List.isChain_iff_getElem.mp hcycle) (j : ℕ) hj1
    have hleft : k j.castSucc = (q :: tail)[(j : ℕ)]'hj0 := by
      simp [k, List.get_eq_getElem]
    have hright : k j.succ = (q :: tail)[(j : ℕ) + 1]'hj1 := by
      simp [k, List.get_eq_getElem]
    rw [hleft, hright]
    exact hj
  exact ⟨n, hn, k, hk0, hklast,
    F.exists_retainedBulkProduct_diag_ne_zero_of_neighboringOperator_ne_zero
      hpos k hedge⟩

/-- Every cyclic-active sector occurs in a cyclic sector word with a nonzero
diagonal coefficient.

Source: arXiv:1606.00608, Appendix C.2, Proposition `4to2`, lines
1606--1617. -/
theorem exists_cyclicNeighboringProduct_diag_ne_zero_of_isCyclicActiveSector
    (F : PhysicalSectorFactorization K)
    (hpos : ∀ k h, (F.neighboringOperator k h).PosSemidef)
    {q : Fin F.sectorCount} (hq : F.IsCyclicActiveSector q) :
    ∃ N : ℕ, ∃ _ : NeZero N, 2 ≤ N ∧ ∃ k : Fin N → Fin F.sectorCount,
      k 0 = q ∧ ∃ x, F.cyclicNeighboringProduct k x x ≠ 0 := by
  classical
  obtain ⟨n, hn, k, hk0, hklast, x, hx⟩ :=
    F.exists_retainedBulkProduct_diag_ne_zero_of_isCyclicActiveSector hpos hq
  obtain ⟨m, rfl⟩ :=
    Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  let : NeZero m.succ := ⟨Nat.succ_ne_zero m⟩
  have hedge : ∀ j : Fin m.succ,
      F.neighboringOperator
        (k ((Fin.last m.succ).succAbove j))
        (k ((Fin.last m.succ).succAbove j + 1)) ≠ 0 := by
    intro j hzero
    rw [retainedBulkProduct] at hx
    have hfactor :
        F.neighboringOperator
          (k ((Fin.last m.succ).succAbove j))
          (k ((Fin.last m.succ).succAbove j + 1))
          (x j) (x j) = 0 := by
      rw [hzero]
      rfl
    exact hx (Finset.prod_eq_zero (Finset.mem_univ j) hfactor)
  let w : Fin m.succ → Fin F.sectorCount := fun i ↦ k i.castSucc
  have hw0 : w 0 = q := by simp [w, hk0]
  have hwedge : ∀ i : Fin m.succ,
      F.neighboringOperator (w i) (w (i + 1)) ≠ 0 := by
    intro i
    rw [show w i = k ((Fin.last m.succ).succAbove i) by
      simp [w, Fin.succAbove_last_apply]]
    have hnext : w (i + 1) =
        k ((Fin.last m.succ).succAbove i + 1) := by
      simp only [w, Fin.succAbove_last_apply]
      by_cases hi : (i : ℕ) + 1 = m.succ
      · have hilast : i = Fin.last m := by
          ext
          simp
          omega
        subst i
        simp [hk0, hklast]
      · have hil : (i : ℕ) + 1 < m.succ := by omega
        apply congrArg k
        ext
        change ((i + 1 : Fin m.succ) : ℕ) =
          ((i.castSucc + 1 : Fin (m.succ + 1)) : ℕ)
        exact (Fin.val_add_one_of_lt
          (Fin.mk_lt_mk.mpr (by omega))).trans
            (Fin.val_add_one_of_lt (Fin.mk_lt_mk.mpr i.isLt)).symm
    rw [hnext]
    exact hedge i
  by_cases hm : m = 0
  · subst m
    let w₂ : Fin 2 → Fin F.sectorCount := fun _ ↦ q
    have hw₂edge : ∀ i : Fin 2,
        F.neighboringOperator (w₂ i) (w₂ (i + 1)) ≠ 0 := by
      intro i
      change F.neighboringOperator q q ≠ 0
      rw [← hk0]
      have h := hwedge 0
      change F.neighboringOperator (k 0) (k 0) ≠ 0 at h
      exact h
    exact ⟨2, inferInstance, le_rfl, w₂, rfl,
      F.exists_cyclicNeighboringProduct_diag_ne_zero_of_neighboringOperator_ne_zero
        hpos w₂ hw₂edge⟩
  · exact ⟨m.succ, inferInstance, by omega, w, hw0,
      F.exists_cyclicNeighboringProduct_diag_ne_zero_of_neighboringOperator_ne_zero
        hpos w hwedge⟩

/-- Concatenate two fixed-sector fiber configurations along a concatenated
sector word.

Source: arXiv:1606.00608, Appendix C.2, Proposition `4to2`, lines
1606--1617. -/
def appendSectorFiber (F : PhysicalSectorFactorization K)
    {L R : ℕ} {k : Fin L → Fin F.sectorCount}
    {t : Fin R → Fin F.sectorCount}
    (x : F.SectorChainFiber k) (z : F.SectorChainFiber t) :
    F.SectorChainFiber (Fin.append k t) :=
  fun i ↦ Fin.addCases
    (motive := fun i ↦ F.SectorIndex ((Fin.append k t) i))
    (fun j ↦ by simpa using x j) (fun j ↦ by simpa using z j) i

/-- The trace of the cyclic tensor product of neighboring operators equals
the product of their individual traces.

Source: arXiv:1606.00608, Appendix C.2, equation `sigmaNK2`, lines
1586--1589. -/
theorem trace_cyclicNeighboringProduct_eq_prod_trace
    (F : PhysicalSectorFactorization K) {N : ℕ} [NeZero N]
    (k : Fin N → Fin F.sectorCount) :
    Matrix.trace (F.cyclicNeighboringProduct k) =
      ∏ i : Fin N, Matrix.trace (F.neighboringOperator (k i) (k (i + 1))) := by
  classical
  rw [Matrix.trace]
  calc
    (∑ x : F.SectorChainFiber k, Matrix.diag (F.cyclicNeighboringProduct k) x) =
        ∑ x : (i : Fin N) → F.NeighborIndex (k i) (k (i + 1)),
          Matrix.diag (F.cyclicNeighboringProduct k)
            ((F.cyclicEdgeEquiv k).symm x) := by
      apply Fintype.sum_equiv (F.cyclicEdgeEquiv k)
      intro x
      rw [Equiv.symm_apply_apply]
    _ = ∑ x : (i : Fin N) → F.NeighborIndex (k i) (k (i + 1)),
          ∏ i : Fin N, F.neighboringOperator (k i) (k (i + 1)) (x i) (x i) := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [Matrix.diag_apply, cyclicNeighboringProduct]
      apply Finset.prod_congr rfl
      intro i _
      have hx := congrFun ((F.cyclicEdgeEquiv k).apply_symm_apply x) i
      simpa only [cyclicEdgeEquiv_apply] using
        congrArg₂ (F.neighboringOperator (k i) (k (i + 1))) hx hx
    _ = _ := by
      simp_rw [Matrix.trace, Matrix.diag_apply]
      rw [Finset.prod_univ_sum
        (fun i : Fin N ↦
          (Finset.univ : Finset (F.NeighborIndex (k i) (k (i + 1)))))
        (fun i x ↦ F.neighboringOperator (k i) (k (i + 1)) x x)]
      simp only [Fintype.piFinset_univ]

/-- The trace of the square of the cyclic tensor product of neighboring
operators equals the product of the traces of their squares.

The proof expands `trace(M²) = ∑_{x,y} M_{x,y}·M_{y,x}`, reindexes through
`cyclicEdgeEquiv` to expose the Kronecker-product entries, then uses
`Finset.prod_univ_sum` to swap sums and products.  The resulting inner sums
give `(η_n²)(x_n, x_n)`, whose sum over `x_n` is `trace(η_n²)`.

Source: arXiv:1606.00608, Appendix C.2, Lemma C.5, lines 1473--1499. -/
theorem trace_cyclicNeighboringProduct_sq_eq_prod_trace_sq
    (F : PhysicalSectorFactorization K) {N : ℕ} [NeZero N]
    (k : Fin N → Fin F.sectorCount) :
    Matrix.trace ((F.cyclicNeighboringProduct k) ^ 2) =
      ∏ i : Fin N, Matrix.trace ((F.neighboringOperator (k i) (k (i + 1))) ^ 2) := by
  classical
  -- Rewrite only the left side to expand trace(M²)
  have h_expand : Matrix.trace ((F.cyclicNeighboringProduct k) ^ 2) =
      ∑ x : F.SectorChainFiber k, ∑ y : F.SectorChainFiber k,
        F.cyclicNeighboringProduct k x y * F.cyclicNeighboringProduct k y x := by
    simp [Matrix.trace, sq, Matrix.diag_apply, Matrix.mul_apply]
  rw [h_expand]
  calc
    (∑ x : F.SectorChainFiber k, ∑ y : F.SectorChainFiber k,
        F.cyclicNeighboringProduct k x y *
          F.cyclicNeighboringProduct k y x) =
      ∑ x : ((n : Fin N) → F.NeighborIndex (k n) (k (n + 1))),
        ∑ y : ((n : Fin N) → F.NeighborIndex (k n) (k (n + 1))),
          F.cyclicNeighboringProduct k
            ((F.cyclicEdgeEquiv k).symm x) ((F.cyclicEdgeEquiv k).symm y) *
          F.cyclicNeighboringProduct k
            ((F.cyclicEdgeEquiv k).symm y) ((F.cyclicEdgeEquiv k).symm x) := by
      apply Fintype.sum_equiv (F.cyclicEdgeEquiv k)
      intro x
      apply Fintype.sum_equiv (F.cyclicEdgeEquiv k)
      intro y
      simp [Equiv.symm_apply_apply]
    _ = ∑ x : ((n : Fin N) → F.NeighborIndex (k n) (k (n + 1))),
          ∑ y : ((n : Fin N) → F.NeighborIndex (k n) (k (n + 1))),
            (∏ n : Fin N,
              F.neighboringOperator (k n) (k (n + 1)) (x n) (y n)) *
            (∏ n : Fin N,
              F.neighboringOperator (k n) (k (n + 1)) (y n) (x n)) := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      simp only [cyclicNeighboringProduct]
      congr 1
      · refine Finset.prod_congr rfl fun n _ => ?_
        have hx := congrFun ((F.cyclicEdgeEquiv k).apply_symm_apply x) n
        have hy := congrFun ((F.cyclicEdgeEquiv k).apply_symm_apply y) n
        simpa only [cyclicEdgeEquiv_apply] using
          congrArg₂ (F.neighboringOperator (k n) (k (n + 1))) hx hy
      · refine Finset.prod_congr rfl fun n _ => ?_
        have hx := congrFun ((F.cyclicEdgeEquiv k).apply_symm_apply y) n
        have hy := congrFun ((F.cyclicEdgeEquiv k).apply_symm_apply x) n
        simpa only [cyclicEdgeEquiv_apply] using
          congrArg₂ (F.neighboringOperator (k n) (k (n + 1))) hx hy
    _ = ∑ x : ((n : Fin N) → F.NeighborIndex (k n) (k (n + 1))),
          ∑ y : ((n : Fin N) → F.NeighborIndex (k n) (k (n + 1))),
            ∏ n : Fin N,
              (F.neighboringOperator (k n) (k (n + 1)) (x n) (y n) *
                F.neighboringOperator (k n) (k (n + 1)) (y n) (x n)) := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      simp [Finset.prod_mul_distrib]
    _ = ∑ x : ((n : Fin N) → F.NeighborIndex (k n) (k (n + 1))),
          ∏ n : Fin N,
            ∑ (y_n : F.NeighborIndex (k n) (k (n + 1))),
              F.neighboringOperator (k n) (k (n + 1)) (x n) y_n *
                F.neighboringOperator (k n) (k (n + 1)) y_n (x n) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Finset.prod_univ_sum, Fintype.piFinset_univ]
    _ = ∑ x : ((n : Fin N) → F.NeighborIndex (k n) (k (n + 1))),
          ∏ n : Fin N,
            ((F.neighboringOperator (k n) (k (n + 1))) ^ 2) (x n) (x n) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      refine Finset.prod_congr rfl fun n _ => ?_
      simp only [sq, Matrix.mul_apply]
    _ = ∏ n : Fin N,
          ∑ (x_n : F.NeighborIndex (k n) (k (n + 1))),
            ((F.neighboringOperator (k n) (k (n + 1))) ^ 2) x_n x_n := by
      simp only [Finset.prod_univ_sum, Fintype.piFinset_univ]
    _ = ∏ n : Fin N,
          Matrix.trace ((F.neighboringOperator (k n) (k (n + 1))) ^ 2) := by
      simp only [Matrix.trace, Matrix.diag_apply]

end MPOTensor.PhysicalSectorFactorization
