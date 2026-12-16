/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BoundaryMatrix.BNTBlockDiagonalChain

/-!
# Boundary-crossing cyclic interval equations for block-diagonal parent spaces

This file isolates the cyclic-interval step for a block component when the
interval crosses the boundary cut. A right boundary-matrix identity
\(\mu_j^N X_j A^j_\beta = A^j_\beta Y\) on the segment after the cut places the
restricted component in the local block ground space \(G_L(A_j)\), reducing
periodic membership \(\Gamma_N^{A_j}(\mu_j^N X_j)\in\mathcal G_{N,L}(A_j)\) to
boundary-crossing intertwiners supplied by the global change-of-cut theorem in
`BNTBlockDiagonalBoundaryClosing`.
-/

open MPTensor

open scoped Matrix BigOperators

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A local word at a boundary-crossing interval is the segment before the
cut followed by the segment after the cut. -/
theorem ofFn_eq_boundary_crossing_tail_append_head {α : Type*} {L N : ℕ}
    (i : Fin N) (hi : N < i.val + L) (σ : Fin L → α) :
    List.ofFn σ =
      List.ofFn (fun k : Fin (N - i.val) => σ ⟨k.val, by omega⟩) ++
        List.ofFn (fun k : Fin (i.val + L - N) =>
          σ ⟨N - i.val + k.val, by omega⟩) := by
  rw [List.ofFn_congr (show L = (N - i.val) + (i.val + L - N) by omega), List.ofFn_add]
  rfl

omit [DecidableEq α] [Fintype α] in
/-- A site at cyclic offset \(o<L\) from \(i\) carries the window letter \(\sigma_o\). -/
private theorem cyclicCfg_apply_of_offset {N L : ℕ} (hN : 0 < N) (i k : Fin N)
    (σ : Fin L → α) (τ : Fin N → α) {o : ℕ}
    (ho : (k.val + N - i.val) % N = o) (hoL : o < L) :
    cyclicCfg hN L i σ τ k = σ ⟨o, hoL⟩ := by
  subst ho
  simp [cyclicCfg, hoL]

omit [DecidableEq α] [Fintype α] in
/-- A site at cyclic offset at least \(L\) from \(i\) carries the outside letter. -/
private theorem cyclicCfg_apply_of_le_offset {N L : ℕ} (hN : 0 < N) (i k : Fin N)
    (σ : Fin L → α) (τ : Fin N → α)
    (ho : L ≤ (k.val + N - i.val) % N) :
    cyclicCfg hN L i σ τ k = τ k := by
  simp [cyclicCfg, not_lt.mpr ho]

omit [DecidableEq α] [Fintype α] in
/-- Coefficients of a boundary-crossing cyclic restriction.

Let a cyclic interval of length \(L\) begin at \(i\), and suppose it crosses the
boundary cut, so \(N<i+L\).  Put
\[
  \beta=\sigma_{N-i}\cdots\sigma_{L-1},\qquad
  \rho=\tau_{i+L-N}\cdots\tau_{i-1},\qquad
  \alpha=\sigma_0\cdots\sigma_{N-i-1}.
\]
Then, for every local word \(\sigma\),
\[
  R_{i,\tau}\!\left(\Gamma_N^{A_j}(\mu_j^NX_j)\right)(\sigma)
    =
  \operatorname{tr}\!\left(A^j_\beta A^j_\rho A^j_\alpha\,
  \mu_j^NX_j\right).
\]
This is the coefficient identity for the boundary-crossing part of
arXiv:quant-ph/0608197, Theorem 12, proof lines 1436--1456. -/
theorem blockDiagonal_boundary_cyclicRestrict_component_apply_crossing [Finite α]
    {r : ℕ} {dim : Fin r → ℕ}
    (μ : Fin r → ℂ) (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    {L N : ℕ} (hN : 0 < N) (hLN : L ≤ N)
    (X : (j : Fin r) → Matrix (Fin (dim j)) (Fin (dim j)) ℂ)
    (j : Fin r) (i : Fin N) (τ : Fin N → α)
    (hi : N < i.val + L) (σ : Fin L → α) :
    let headWord : List α := List.ofFn fun k : Fin (i.val + L - N) =>
      σ ⟨N - i.val + k.val, by omega⟩
    let middleWord : List α := List.ofFn fun k : Fin (N - L) =>
      τ ⟨i.val + L - N + k.val, by omega⟩
    let tailWord : List α := List.ofFn fun k : Fin (N - i.val) =>
      σ ⟨k.val, by omega⟩
    cyclicRestrictₗ hN L i τ
        (groundSpaceMap (A j) N ((μ j) ^ N • X j)) σ =
      Matrix.trace
        (((Kraus.evalWord (A j) headWord * Kraus.evalWord (A j) middleWord) *
            Kraus.evalWord (A j) tailWord) *
          ((μ j) ^ N • X j)) := by
  have : Fintype α := Fintype.ofFinite α
  classical
  simp only
  let headWord : List α := List.ofFn fun k : Fin (i.val + L - N) =>
    σ ⟨N - i.val + k.val, by omega⟩
  let middleWord : List α := List.ofFn fun k : Fin (N - L) =>
    τ ⟨i.val + L - N + k.val, by omega⟩
  let tailWord : List α := List.ofFn fun k : Fin (N - i.val) =>
    σ ⟨k.val, by omega⟩
  have hcfg :
      List.ofFn (cyclicCfg hN L i σ τ) = headWord ++ (middleWord ++ tailWord) := by
    rw [List.ofFn_congr (show N = (i.val + L - N) + ((N - L) + (N - i.val)) by omega),
      List.ofFn_add, List.ofFn_add]
    refine congrArg₂ (· ++ ·) (List.ofFn_inj.mpr (funext fun k => ?_))
      (congrArg₂ (· ++ ·) (List.ofFn_inj.mpr (funext fun k => ?_))
        (List.ofFn_inj.mpr (funext fun k => ?_)))
    · refine cyclicCfg_apply_of_offset hN i _ σ τ (Nat.mod_eq_of_lt ?_ |>.trans ?_) _ <;>
        simp <;> omega
    · rw [cyclicCfg_apply_of_le_offset hN i _ σ τ]
      · rfl
      · rw [Nat.mod_eq_of_lt] <;> simp <;> omega
    · refine cyclicCfg_apply_of_offset hN i _ σ τ ?_ _
      have hwrap : ∀ x : ℕ, x = k.val + N → x % N = k.val := fun x hx => by
        rw [hx, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      exact hwrap _ (by simp; omega)
  simp only [groundSpaceMap_apply, cyclicRestrictₗ_apply]
  rw [hcfg, Kraus.evalWord_append, Kraus.evalWord_append]
  simp [headWord, middleWord, tailWord, Matrix.mul_assoc]

omit [DecidableEq α] [Fintype α] in
/-- A boundary-crossing interval is local when the boundary matrix
satisfies the displayed boundary identity.

Let the cyclic interval beginning at \(i\) cross the cut, so \(N<i+L\). Write
\(a=i+L-N\). The sites \(0,\ldots,a-1\) carry the segment after the interval
wraps past the cut, the sites \(a,\ldots,i-1\) carry the outside
configuration, and the sites \(i,\ldots,N-1\) carry the segment before the
cut. If there is a matrix \(E\) such that, for every word \(\beta\) on the
segment \(0,\ldots,a-1\),
\[
  \mu_j^N X_j A^j_\beta
    A^j_{\tau_a}\cdots A^j_{\tau_{i-1}}
    =
  A^j_\beta E,
\]
then the restriction is the local vector \(\Gamma_L^{A_j}(E)\).

This is the matrix form of the boundary-crossing comparison in
arXiv:quant-ph/0608197, Theorem 12, proof lines 1436--1456. -/
theorem blockDiagonal_boundary_cyclicRestrict_component_mem_groundSpace_of_crossing_matrix
    [Finite α] {r : ℕ} {dim : Fin r → ℕ}
    (μ : Fin r → ℂ) (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    {L N : ℕ} (hN : 0 < N) (hLN : L ≤ N)
    (X : (j : Fin r) → Matrix (Fin (dim j)) (Fin (dim j)) ℂ)
    (j : Fin r) (i : Fin N) (τ : Fin N → α)
    (hi : N < i.val + L)
    (hIdentity : ∃ E : Matrix (Fin (dim j)) (Fin (dim j)) ℂ,
      ∀ β : Fin (i.val + L - N) → α,
        (((μ j) ^ N • X j) * Kraus.evalWord (A j) (List.ofFn β)) *
            Kraus.evalWord (A j) (List.ofFn fun k : Fin (N - L) =>
              τ ⟨i.val + L - N + k.val, by omega⟩) =
          Kraus.evalWord (A j) (List.ofFn β) * E) :
    cyclicRestrictₗ hN L i τ
        (groundSpaceMap (A j) N ((μ j) ^ N • X j)) ∈
      groundSpace (A j) L := by
  have : Fintype α := Fintype.ofFinite α
  classical
  rcases hIdentity with ⟨E, hE⟩
  rw [groundSpace, LinearMap.mem_range]
  refine ⟨E, ?_⟩
  ext σ
  let headWord : List α := List.ofFn fun k : Fin (i.val + L - N) =>
    σ ⟨N - i.val + k.val, by omega⟩
  let middleWord : List α := List.ofFn fun k : Fin (N - L) =>
    τ ⟨i.val + L - N + k.val, by omega⟩
  let tailWord : List α := List.ofFn fun k : Fin (N - i.val) =>
    σ ⟨k.val, by omega⟩
  let Xj : Matrix (Fin (dim j)) (Fin (dim j)) ℂ := (μ j) ^ N • X j
  have hσ : List.ofFn σ = tailWord ++ headWord := by
    simpa [tailWord, headWord] using
      ofFn_eq_boundary_crossing_tail_append_head i hi σ
  have hIdentityσ :
      (Xj * Kraus.evalWord (A j) headWord) * Kraus.evalWord (A j) middleWord =
        Kraus.evalWord (A j) headWord * E := by
    simpa [Xj, headWord, middleWord] using
      hE (fun k : Fin (i.val + L - N) => σ ⟨N - i.val + k.val, by omega⟩)
  rw [blockDiagonal_boundary_cyclicRestrict_component_apply_crossing
    μ A hN hLN X j i τ hi σ]
  simp only [groundSpaceMap_apply]
  rw [hσ, Kraus.evalWord_append]
  set H := Kraus.evalWord (A j) headWord
  set M := Kraus.evalWord (A j) middleWord
  set T := Kraus.evalWord (A j) tailWord
  calc
    Matrix.trace ((T * H) * E) = Matrix.trace (T * (H * E)) := by
      rw [Matrix.mul_assoc]
    _ = Matrix.trace (T * ((Xj * H) * M)) := by
      rw [hIdentityσ]
    _ = Matrix.trace ((T * Xj) * (H * M)) := by
      rw [← Matrix.mul_assoc T (Xj * H) M]
      rw [← Matrix.mul_assoc T Xj H]
      rw [Matrix.mul_assoc (T * Xj) H M]
    _ = Matrix.trace ((H * M) * (T * Xj)) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (((H * M) * T) * Xj) := by
      rw [← Matrix.mul_assoc (H * M) T Xj]
    _ = Matrix.trace (((H * M) * T) * ((μ j) ^ N • X j)) := by
      rfl

omit [DecidableEq α] [Fintype α] in
/-- A right boundary-matrix identity on the segment after the interval wraps
past the cut gives the local constraint.

Let the cyclic interval beginning at \(i\) cross the cut, so \(N<i+L\), and put
\(a=i+L-N\). If there is a boundary matrix \(Y\) such that, for every word
\(\beta\) of length \(a\),
\[
  \mu_j^N X_j A^j_\beta=A^j_\beta Y
\]
then the restriction belongs to \(G_L(A_j)\).  The middle word
\[
  A^j_{\tau_a}\cdots A^j_{\tau_{i-1}}
\]
is incorporated into the boundary matrix
\(Y A^j_{\tau_a}\cdots A^j_{\tau_{i-1}}\).

This is the equation form of the boundary-crossing reduction used after the
blockwise comparison in arXiv:quant-ph/0608197, Theorem 12, proof lines
1454--1456. -/
theorem blockDiagonal_boundary_cyclicRestrict_component_mem_groundSpace_of_boundary_identity
    [Finite α] {r : ℕ} {dim : Fin r → ℕ}
    (μ : Fin r → ℂ) (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    {L N : ℕ} (hN : 0 < N) (hLN : L ≤ N)
    (X : (j : Fin r) → Matrix (Fin (dim j)) (Fin (dim j)) ℂ)
    (j : Fin r) (i : Fin N) (τ : Fin N → α)
    (hi : N < i.val + L)
    (hBoundary : ∃ Y : Matrix (Fin (dim j)) (Fin (dim j)) ℂ,
      ∀ β : Fin (i.val + L - N) → α,
        ((μ j) ^ N • X j) * Kraus.evalWord (A j) (List.ofFn β) =
          Kraus.evalWord (A j) (List.ofFn β) * Y) :
    cyclicRestrictₗ hN L i τ
        (groundSpaceMap (A j) N ((μ j) ^ N • X j)) ∈
      groundSpace (A j) L := by
  classical
  have : Fintype α := Fintype.ofFinite α
  rcases hBoundary with ⟨Y, hY⟩
  refine blockDiagonal_boundary_cyclicRestrict_component_mem_groundSpace_of_crossing_matrix
    μ A hN hLN X j i τ hi ?_
  refine ⟨Y * Kraus.evalWord (A j) (List.ofFn fun k : Fin (N - L) =>
    τ ⟨i.val + L - N + k.val, by omega⟩), ?_⟩
  intro β
  calc
    (((μ j) ^ N • X j) * Kraus.evalWord (A j) (List.ofFn β)) *
          Kraus.evalWord (A j) (List.ofFn fun k : Fin (N - L) =>
            τ ⟨i.val + L - N + k.val, by omega⟩)
        =
      (Kraus.evalWord (A j) (List.ofFn β) * Y) *
          Kraus.evalWord (A j) (List.ofFn fun k : Fin (N - L) =>
            τ ⟨i.val + L - N + k.val, by omega⟩) := by
          rw [hY β]
    _ =
      Kraus.evalWord (A j) (List.ofFn β) *
        (Y * Kraus.evalWord (A j) (List.ofFn fun k : Fin (N - L) =>
          τ ⟨i.val + L - N + k.val, by omega⟩)) := by
          rw [Matrix.mul_assoc]

omit [DecidableEq α] [Fintype α] in
/-- Right boundary-matrix identities give the periodic constraints for each
block.

Fix block-diagonal boundary conditions \(X_j\).  For every boundary-crossing
cyclic interval \(N<i+L\), put \(a=i+L-N\), and suppose that each block has a
boundary matrix \(Y_{j,i,\tau}\) such that, for every word \(\beta\) of length
\(a\),
\[
  \mu_j^N X_j A^j_\beta=A^j_\beta Y_{j,i,\tau}
\]
Then every component
\[
  \Gamma_N^{A_j}(\mu_j^N X_j)
\]
belongs to \(\mathcal G_{N,L}(A_j)\).

This isolates the equation which remains after comparing the \(j\)-th block
component in arXiv:quant-ph/0608197, Theorem 12; the
non-boundary-crossing intervals are handled by the contiguous calculation. -/
theorem blockDiagonal_boundary_component_chainGroundSpace_of_boundary_identities [Finite α]
    {r : ℕ} {dim : Fin r → ℕ}
    (μ : Fin r → ℂ) (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    {L N : ℕ} (hN : 0 < N) (hLN : L ≤ N)
    (X : (j : Fin r) → Matrix (Fin (dim j)) (Fin (dim j)) ℂ)
    (hBoundary : ∀ (j : Fin r) (i : Fin N) (_ : Fin N → α),
      N < i.val + L →
        ∃ Y : Matrix (Fin (dim j)) (Fin (dim j)) ℂ,
          ∀ β : Fin (i.val + L - N) → α,
            ((μ j) ^ N • X j) * Kraus.evalWord (A j) (List.ofFn β) =
              Kraus.evalWord (A j) (List.ofFn β) * Y) :
    ∀ j : Fin r,
      groundSpaceMap (A j) N ((μ j) ^ N • X j) ∈ chainGroundSpace (A j) L N := by
  classical
  have : Fintype α := Fintype.ofFinite α
  exact blockDiagonal_boundary_component_chainGroundSpace_of_crossing_windows
    μ A hN hLN X fun j i τ hi =>
      blockDiagonal_boundary_cyclicRestrict_component_mem_groundSpace_of_boundary_identity
        μ A hN hLN X j i τ hi (hBoundary j i τ hi)

end MPSTensor
