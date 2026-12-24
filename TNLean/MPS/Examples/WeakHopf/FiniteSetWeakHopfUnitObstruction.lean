/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.WeakHopf.FiniteSetWeakHopf
public import TNLean.MPS.Tensor.DirectSum.BlockAssembly
public import TNLean.MPS.Tensor.Gauge.WordTupleGauge
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockSumGroundSpace

/-!
# A weak-Hopf average that shrinks the support projection

The weak Hopf algebra \(\mathbb C^2\) of two points acts on a chain of qubits by
\(\rho_n(x)=x_0|0^n\rangle\langle0^n|+x_1|1^n\rangle\langle1^n|\), so \(Q_1=I\) while
\(Q_n=|0^n\rangle\langle0^n|+|1^n\rangle\langle1^n|\ne I\) for \(n\ge2\). The three blocks
\[
  |0\rangle,\qquad|1\rangle,\qquad|0\rangle+|1\rangle
\]
of bond dimension one are jointly injective after blocking two sites, and their direct sum is
compatible with this action: the unit sends the third block to the sum of the first two,
\(Q_n(|0\rangle+|1\rangle)^{\otimes n}=|0^n\rangle+|1^n\rangle\) for every \(n\ge1\). Hence
\(E_n(P_n)=Q_nP_n\ne P_n\) for every \(n\ge2\).

So the projection claim of arXiv:2203.12563v3, Appendix B, lines 2463--2466, does not extend
to blocks that become injective only after blocking. For blocks jointly injective at one site,
the convention of Section 2 of the source, it holds:
`MPOTensor.WeakHopfRepresentation.weakHopfAverage_starProjection_of_wordTupleSpanTop_one`.
See `docs/paper-gaps/glm23_wha_parent_completion.tex`.
-/

public section

open MPTensor

open scoped Matrix

noncomputable section

namespace MPOTensor.FiniteSetWeakHopf

/-- The two-point weak Hopf algebra acting on a qubit by diagonal matrices. -/
abbrev twoPointRepresentation : WeakHopfRepresentation (Fin 2 → ℂ) 2 2 :=
  weakHopfRepresentation (Matrix.diagonalAlgHom ℂ) fun x ↦ by
    simp [Matrix.diagonalAlgHom_apply, Matrix.diagonal_conjTranspose]

/-- The coordinates of the three vectors \(|0\rangle\), \(|1\rangle\), \(|0\rangle+|1\rangle\). -/
def threeVectors : Matrix (Fin 3) (Fin 2) ℂ := !![1, 0; 0, 1; 1, 1]

/-- The product states \(|0\rangle^{\otimes n}\), \(|1\rangle^{\otimes n}\) and
\((|0\rangle+|1\rangle)^{\otimes n}\) as three blocks of bond dimension one. -/
def threeBlocks (k : Fin 3) : MPSTensor 2 1 := fun i ↦ threeVectors k i • 1

/-- Words of a block are products of coordinates. -/
private theorem evalWord_threeBlocks (k : Fin 3) (w : List (Fin 2)) :
    Kraus.evalWord (threeBlocks k) w = (w.map (threeVectors k)).prod • 1 := by
  induction w with
  | nil => simp
  | cons i w ih => rw [Kraus.evalWord_cons, ih, threeBlocks, smul_mul_smul_comm, mul_one,
      List.map_cons, List.prod_cons]

/-- The three blocks are jointly injective after blocking two sites. -/
theorem wordTupleSpanTop_threeBlocks :
    MPSTensor.WordTupleSpanTop (dim := fun _ ↦ 1) threeBlocks 2 := by
  rw [MPSTensor.WordTupleSpanTop, eq_top_iff]
  intro M _
  have hM : M = M 0 0 0 • MPSTensor.wordTuple (dim := fun _ ↦ 1) threeBlocks 2 ![0, 0] +
      M 1 0 0 • MPSTensor.wordTuple (dim := fun _ ↦ 1) threeBlocks 2 ![1, 1] +
      (M 2 0 0 - M 0 0 0 - M 1 0 0) •
        MPSTensor.wordTuple (dim := fun _ ↦ 1) threeBlocks 2 ![0, 1] := by
    funext k
    ext a b
    fin_cases a
    fin_cases b
    have hw : ∀ (w : Fin 2 → Fin 2) (l : Fin 3),
        MPSTensor.wordTuple (dim := fun _ ↦ 1) threeBlocks 2 w l 0 0 =
          threeVectors l (w 0) * threeVectors l (w 1) := by
      intro w l
      rw [MPSTensor.wordTuple, evalWord_threeBlocks]
      simp
    fin_cases k <;> simp [hw] <;> simp [threeVectors]
  rw [hM]
  exact add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))

/-- The boundary vectors of the three blocks. -/
private theorem groundSpaceMap_threeBlocks {n : ℕ}
    (X : Matrix (Fin (∑ _ : Fin 3, 1)) (Fin (∑ _ : Fin 3, 1)) ℂ) (σ : Fin n → Fin 2) :
    MPSTensor.groundSpaceMap (toTensorFromBlocks (dim := fun _ ↦ 1) (fun _ ↦ 1) threeBlocks) n X σ =
      ∑ k, (∏ i, threeVectors k (σ i)) * Matrix.finSigmaDiagonalBlock X k 0 0 := by
  rw [MPSTensor.BlockSumGroundSpace.groundSpaceMap_toTensorFromBlocks_eq_sum_diagonalBlock]
  simp [MPSTensor.groundSpaceMap_apply, evalWord_threeBlocks, List.map_ofFn, List.prod_ofFn,
    Matrix.trace]

/-- The boundary operators: \(\sum_kX_{kk}|k^n\rangle\langle k^n|\). -/
private theorem mpoWithBoundary_twoPoint {n : ℕ} (X : Matrix (Fin 2) (Fin 2) ℂ)
    (σ τ : Fin n → Fin 2) :
    mpoWithBoundary twoPointRepresentation.tensor X n σ τ =
      ∑ k, X k k * ((if σ = fun _ ↦ k then 1 else 0) * (if τ = fun _ ↦ k then 1 else 0)) := by
  have hletter : ∀ s t : Fin 2, twoPointRepresentation.tensor (s, t) =
      Matrix.diagonal fun k ↦ (if s = k then 1 else 0) * (if t = k then 1 else 0) := by
    intro s t
    change Matrix.diagonal (fun k ↦ (Matrix.diagonal (Pi.single k 1) : Matrix _ _ ℂ) s t) = _
    congr 1
    funext k
    fin_cases s <;> fin_cases t <;> fin_cases k <;> simp
  have hword : ∀ (m : ℕ) (σ τ : Fin m → Fin 2),
      evalWord twoPointRepresentation.tensor (List.ofFn σ) (List.ofFn τ) =
        Matrix.diagonal fun k ↦ (if σ = fun _ ↦ k then 1 else 0) *
          (if τ = fun _ ↦ k then 1 else 0) := by
    intro m
    induction m with
    | zero =>
      intro σ τ
      simp [funext_iff]
    | succ m ih =>
      intro σ τ
      rw [List.ofFn_succ, List.ofFn_succ, evalWord_cons, ih, hletter,
        Matrix.diagonal_mul_diagonal]
      congr 1
      funext k
      simp only [funext_iff, Fin.forall_fin_succ (P := fun i ↦ σ i = k),
        Fin.forall_fin_succ (P := fun i ↦ τ i = k), ← ite_and, mul_ite, mul_one, mul_zero]
      congr 1
      exact propext (by tauto)
  rw [mpoWithBoundary, hword]
  simp [Matrix.trace, Matrix.mul_diagonal]

/-- The direct sum of the three blocks is compatible with the two-point weak Hopf algebra. -/
theorem isBoundaryCompatible_threeBlocks :
    IsBoundaryCompatible twoPointRepresentation.tensor
      (toTensorFromBlocks (dim := fun _ ↦ 1) (fun _ ↦ 1) threeBlocks) := by
  intro X Y
  let y : Fin 3 → ℂ := fun k ↦ Matrix.finSigmaDiagonalBlock Y k 0 0
  let z : Fin 3 → ℂ := ![X 0 0 * (y 0 + y 2), X 1 1 * (y 1 + y 2), 0]
  refine ⟨Matrix.reindex finSigmaFinEquiv finSigmaFinEquiv
    (Matrix.blockDiagonal' fun k ↦ z k • (1 : Matrix (Fin 1) (Fin 1) ℂ)), fun n hn ↦ ?_⟩
  have hz : ∀ k, Matrix.finSigmaDiagonalBlock (Matrix.reindex finSigmaFinEquiv finSigmaFinEquiv
      (Matrix.blockDiagonal' fun k ↦ z k • (1 : Matrix (Fin 1) (Fin 1) ℂ))) k 0 0 = z k := by
    intro k
    simp [Matrix.finSigmaDiagonalBlock]
  have hprod : ∀ (k : Fin 3) (s : Fin 2), ∏ _i : Fin n, threeVectors k s = threeVectors k s := by
    intro k s
    fin_cases k <;> fin_cases s <;> simp [threeVectors, hn.ne']
  have hconst : ∀ (s : Fin 2) (σ : Fin n → Fin 2),
      ∏ i, threeVectors (Fin.castLE (by norm_num) s) (σ i) = if σ = fun _ ↦ s then 1 else 0 := by
    intro s σ
    have h1 : ∀ t, threeVectors (Fin.castLE (by norm_num) s) t = if t = s then 1 else 0 := by
      intro t
      fin_cases s <;> fin_cases t <;> simp [threeVectors]
    simp only [h1, Finset.prod_ite_zero, Finset.prod_const_one, Finset.mem_univ, true_implies,
      funext_iff]
  funext σ
  simp only [MPSTensor.mpvWithBoundary_eq_groundSpaceMap, groundSpaceMap_threeBlocks, hz,
    Matrix.mulVec, dotProduct, mpoWithBoundary_twoPoint]
  have h0 := hconst 0 σ
  have h1 := hconst 1 σ
  simp only [Fin.castLE_zero, show Fin.castLE (by norm_num : 2 ≤ 3) 1 = 1 from rfl] at h0 h1
  simp only [Fin.sum_univ_two, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
    mul_one, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hprod,
    Fin.sum_univ_three, h0, h1]
  simp [z, y, threeVectors]

/-- **The average of the support projection can be smaller than the support projection.** The
three blocks are compatible with a weak-Hopf MPO representation and jointly injective after
blocking two sites, but \(E_n(P_n)\ne P_n\) for every \(n\ge2\). Source of the claim that fails:
arXiv:2203.12563v3, Appendix B, lines 2463--2466, read for blocks injective after blocking. -/
theorem weakHopfAverage_starProjection_threeBlocks_ne {n : ℕ} (hn : 2 ≤ n) :
    twoPointRepresentation.weakHopfAverage n
        ((MPSTensor.groundSpace (toTensorFromBlocks (dim := fun _ ↦ 1) (fun _ ↦ 1) threeBlocks)
          n).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap).starProjection.toLinearMap ≠
      ((MPSTensor.groundSpace (toTensorFromBlocks (dim := fun _ ↦ 1) (fun _ ↦ 1) threeBlocks)
        n).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap).starProjection.toLinearMap := by
  intro h
  rw [twoPointRepresentation.weakHopfAverage_starProjection_eq_self_iff
    isBoundaryCompatible_threeBlocks (by omega)] at h
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let σ : Fin n → Fin 2 := fun i ↦ if i = i₀ then 0 else 1
  have hσ : ∀ k, σ ≠ fun _ ↦ k := by
    intro k hk
    have h0 := congrFun hk i₀
    have h1 := congrFun hk i₁
    rw [← h0] at h1
    simp [σ, i₀, i₁] at h1
  have hX := congrFun (h (Matrix.reindex finSigmaFinEquiv finSigmaFinEquiv
    (Matrix.blockDiagonal' fun k : Fin 3 ↦ (if k = 2 then (1 : ℂ) else 0) •
      (1 : Matrix (Fin 1) (Fin 1) ℂ)))) σ
  rw [← NonunitalWeakHopfRepresentation.mpoWithBoundary_boundary] at hX
  simp only [MPSTensor.mpvWithBoundary_eq_groundSpaceMap, groundSpaceMap_threeBlocks,
    Matrix.mulVec, dotProduct, mpoWithBoundary_twoPoint, hσ, ite_false, zero_mul, mul_zero,
    Finset.sum_const_zero] at hX
  simp [Matrix.finSigmaDiagonalBlock, Fin.sum_univ_three] at hX
  have h2 : ∀ s, threeVectors 2 s = 1 := by intro s; fin_cases s <;> simp [threeVectors]
  simp [h2] at hX

end MPOTensor.FiniteSetWeakHopf
