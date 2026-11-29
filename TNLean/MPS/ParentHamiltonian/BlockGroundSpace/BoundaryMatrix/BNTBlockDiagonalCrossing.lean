/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BoundaryMatrix.BNTBlockDiagonalChain
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BoundaryMatrix.BoundaryMatrixIdentities
import TNLean.MPS.Tensor.GroundSpace.BlockStrip
import TNLean.MPS.Tensor.GroundSpace.WrappingWindow
import QICLean.Kraus.Wielandt.SpanGrowth.CumulativeToWordSpan

/-!
# Boundary-crossing cyclic interval equations for block-diagonal parent spaces

This file isolates the cyclic-interval step for a block component when the
interval crosses the boundary cut.  The input is the blockwise matrix identity
appearing in the boundary-condition comparison of arXiv:quant-ph/0608197,
Theorem 12.

The equality theorem here is conditional on the matrix identities indexed by
complementary words obtained after the source \(C^j,D^j\) comparison and the
normalized \(E^j\)-calculation. The comparison theorem from
arXiv:quant-ph/0608197 below proves the periodic-boundary conclusion for each
block once those identities are in the boundary-crossing form used in
Theorem 12. Deriving these identities
from the source comparison is documented in
`docs/paper-gaps/cpgsv21_block_diagonal_parent_ground_space.tex`.

**Scope restriction (periodic-boundary comparison):** the theorems below whose
hypotheses are the source \(C^j,D^j\) comparison, complementary-word matrix
identities, or a spanning complementary segment take the periodic-boundary
upgrade of arXiv:quant-ph/0608197, Theorem 12, proof lines 1446--1456 (and
arXiv:2011.12127, Section IV.C, lines 2126--2128) as an explicit assumption
rather than deriving it. Documented in
`docs/paper-gaps/cpgsv21_block_diagonal_parent_ground_space.tex`; the
source-range conclusion without this assumption is the global-cut theorem in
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
theorem blockDiagonal_boundary_cyclicRestrict_component_mem_groundSpace_of_crossing_matrix [Finite α]
    {r : ℕ} {dim : Fin r → ℕ}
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
theorem blockDiagonal_boundary_cyclicRestrict_component_mem_groundSpace_of_boundary_identity [Finite α]
    {r : ℕ} {dim : Fin r → ℕ}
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

omit [DecidableEq α] [Fintype α] in
/-- Boundary-crossing matrix identities for a spanning complementary segment give
the periodic constraints for each block.

For each boundary-crossing interval, assume that for every complementary
word \(\rho\) there is a matrix \(E\) such that, for every cut word
\(\beta\),
\[
  \mu_j^N X_jA^j_\beta A^j_\rho=A^j_\beta E
\]
If those complementary word products span the full matrix algebra in each
block, then the word-span stripping theorem gives a right boundary-matrix
identity, and the preceding theorem gives the
periodic-boundary constraint. -/
theorem blockDiagonal_boundary_component_chainGroundSpace_of_complementary_word_identities [Finite α]
    {r : ℕ} {dim : Fin r → ℕ}
    (μ : Fin r → ℂ) (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    {L N : ℕ} (hN : 0 < N) (hLN : L ≤ N)
    (X : (j : Fin r) → Matrix (Fin (dim j)) (Fin (dim j)) ℂ)
    (hSpan : ∀ j : Fin r, Kraus.wordSpan (A j) (N - L) = ⊤)
    (hIdentity : ∀ (j : Fin r) (i : Fin N),
      N < i.val + L →
        ∀ ρ : Fin (N - L) → α,
          ∃ E : Matrix (Fin (dim j)) (Fin (dim j)) ℂ,
            ∀ β : Fin (i.val + L - N) → α,
              (((μ j) ^ N • X j) * Kraus.evalWord (A j) (List.ofFn β)) *
                  Kraus.evalWord (A j) (List.ofFn ρ) =
                Kraus.evalWord (A j) (List.ofFn β) * E) :
    ∀ j : Fin r,
      groundSpaceMap (A j) N ((μ j) ^ N • X j) ∈ chainGroundSpace (A j) L N := by
  classical
  have : Fintype α := Fintype.ofFinite α
  exact blockDiagonal_boundary_component_chainGroundSpace_of_boundary_identities
    μ A hN hLN X fun j i τ hi =>
      exists_common_boundary_matrix_of_word_identities_of_wordSpan_eq_top
        (A := A j)
        (ι := Fin (i.val + L - N) → α)
        (K := N - L)
        (F := fun β => Kraus.evalWord (A j) (List.ofFn β))
        (Z := fun β => ((μ j) ^ N • X j) * Kraus.evalWord (A j) (List.ofFn β))
        (hSpan j)
        (hIdentity j i hi)

omit [DecidableEq α] in
/-- Boundary-crossing matrix identities over a long complementary segment give
the periodic constraints for each block under block injectivity and the
normalization equation.

When \(L+L_0\le N\), the complementary segment has length at least \(L_0\).
Homogeneous word-span propagation then supplies the full matrix algebra in each
block, so the spanning complementary-identity statement applies. -/
theorem
    blockDiagonal_boundary_component_chainGroundSpace_of_complementary_word_identities_of_injective
    {r : ℕ} {dim : Fin r → ℕ}
    (μ : Fin r → ℂ) (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    {L₀ L N : ℕ} (hN : 0 < N) (hLN : L ≤ N)
    (X : (j : Fin r) → Matrix (Fin (dim j)) (Fin (dim j)) ℂ)
    (hBlk : ∀ j : Fin r, Kraus.IsNBlkInjective (A j) L₀)
    (hUnital : ∀ j : Fin r, ∑ a : α, A j a * (A j a)ᴴ = 1)
    (hNlarge : L + L₀ ≤ N)
    (hIdentity : ∀ (j : Fin r) (i : Fin N),
      N < i.val + L →
        ∀ ρ : Fin (N - L) → α,
          ∃ E : Matrix (Fin (dim j)) (Fin (dim j)) ℂ,
            ∀ β : Fin (i.val + L - N) → α,
              (((μ j) ^ N • X j) * Kraus.evalWord (A j) (List.ofFn β)) *
                  Kraus.evalWord (A j) (List.ofFn ρ) =
                Kraus.evalWord (A j) (List.ofFn β) * E) :
    ∀ j : Fin r,
      groundSpaceMap (A j) N ((μ j) ^ N • X j) ∈ chainGroundSpace (A j) L N := by
  classical
  refine blockDiagonal_boundary_component_chainGroundSpace_of_complementary_word_identities
    μ A hN hLN X ?_ hIdentity
  intro j
  exact Kraus.wordSpan_eq_top_of_ge_of_unital (A j) (hUnital j) (hBlk j) (by omega)

omit [DecidableEq α] in
/-- Source complementary-word comparisons give the periodic constraints for each
block under block injectivity.

For each boundary-crossing interval beginning at \(i\), assume there are
matrices \(C^j_{i,\rho}\) indexed by complementary words such that, for every
cut word \(\beta\),
\[
  A^j_\beta C^j_{i,\rho}
  =
  \bigl((\mu_j^NX_j)A^j_\beta\bigr)A^j_\rho .
\]
The normalization \(\sum_\rho A^j_\rho A^{j\dagger}_\rho=I\) and these
compatibility identities give the matrix identities indexed by complementary
words used in the injective periodic-boundary theorem for each block.
This is the boundary-condition comparison at a boundary-crossing interval in
arXiv:quant-ph/0608197, Theorem 12, proof lines 1446--1451, followed by the
periodic conclusion in lines 1454--1456.
-/
theorem
    blockDiagonal_boundary_component_chainGroundSpace_of_pgvwc_comparison_of_injective
    {r : ℕ} {dim : Fin r → ℕ}
    (μ : Fin r → ℂ) (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    {L₀ L N : ℕ} (hN : 0 < N) (hLN : L ≤ N)
    (X : (j : Fin r) → Matrix (Fin (dim j)) (Fin (dim j)) ℂ)
    (hBlk : ∀ j : Fin r, Kraus.IsNBlkInjective (A j) L₀)
    (hUnital : ∀ j : Fin r, ∑ a : α, A j a * (A j a)ᴴ = 1)
    (hNlarge : L + L₀ ≤ N)
    (C : ∀ (j : Fin r) (_ : Fin N),
      (Fin (N - L) → α) → Matrix (Fin (dim j)) (Fin (dim j)) ℂ)
    (hCompat : ∀ (j : Fin r) (i : Fin N),
      N < i.val + L →
        ∀ ρ : Fin (N - L) → α, ∀ β : Fin (i.val + L - N) → α,
          Kraus.evalWord (A j) (List.ofFn β) * C j i ρ =
            (((μ j) ^ N • X j) * Kraus.evalWord (A j) (List.ofFn β)) *
              Kraus.evalWord (A j) (List.ofFn ρ)) :
    ∀ j : Fin r,
      groundSpaceMap (A j) N ((μ j) ^ N • X j) ∈ chainGroundSpace (A j) L N := by
  classical
  refine
    blockDiagonal_boundary_component_chainGroundSpace_of_complementary_word_identities_of_injective
      μ A hN hLN X hBlk hUnital hNlarge ?_
  intro j i hi ρ
  exact pgvwc07_complementary_word_boundary_identities_of_compatibility
    (A := A j) (K := i.val + L - N) (M := N - L)
    (X := ((μ j) ^ N • X j)) (C := C j i)
    (sum_evalWord_mul_conjTranspose_evalWord (A j) (hUnital j) (N - L))
    (hCompat j i hi) ρ

omit [DecidableEq α] in
/-- Matrix identities indexed by complementary words upgrade the block-diagonal boundary
representation to periodic single-block states.

Under the normalized BNT hypotheses, every vector in the block-diagonal
periodic chain space has block-diagonal boundary conditions \(X_j\).  If those
same boundary conditions satisfy the matrix identities, indexed by complementary
words, that the source proof derives after the trace-decomposition comparison
and the normalized \(E^j\)-calculation: for every
boundary-crossing interval \(i\),
cut word \(\beta\), and complementary word \(\rho\),
\[
  \mu_j^N X_jA^j_\beta A^j_\rho=A^j_\beta E_{j,i,\rho},
\]
then the single-block vectors
\[
  \Gamma_N^{A_j}(\mu_j^NX_j)
\]
belong to \(\mathcal G_{N,L}(A_j)\).

These identities are assumptions of this theorem. The boundary-condition
comparison theorem below gives the conclusion for each block from the displayed
boundary-crossing form.

This result follows the block-diagonal boundary conditions of arXiv:2011.12127,
lines 2126--2128, and precedes the final equality in
arXiv:quant-ph/0608197, Theorem 12, proof lines 1454--1456. -/
theorem
    exists_blockDiagonal_boundary_chainGroundSpace_of_complementary_identities_bnt_c1
    {r : ℕ} {dim : Fin r → ℕ} [∀ k, NeZero (dim k)]
    (μ : Fin r → ℂ) (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    (hμ : ∀ k : Fin r, μ k ≠ 0)
    {L₀ L N : ℕ}
    (hIrr : ∀ k, Kraus.IsIrreducibleFamily (A k))
    (hLeft : ∀ k, ∑ i : α, (A k i)ᴴ * (A k i) = 1)
    (hOverlap : ∀ k, Filter.Tendsto (fun N => mpvOverlap (A k) (A k) N)
      Filter.atTop (nhds (1 : ℂ)))
    (hBlocks : BlocksNotGaugePhaseEquiv A)
    (hBlk : ∀ k : Fin r, Kraus.IsNBlkInjective (A k) L₀)
    (hL₀ : 0 < L₀)
    (hUnital : ∀ j : Fin r, ∑ a : α, A j a * (A j a)ᴴ = 1)
    [Nonempty α] (hN : 0 < N) (hL : 0 < L) (hLN : L ≤ N)
    (hRange :
      (L₀ + 1) + (r - 1) * ((L₀ + 1) + ((L₀ + 1) + (L₀ + 1))) + 1 ≤ L)
    (hNlarge : L + L₀ ≤ N)
    {ψ : NSiteSpace α N}
    (hψ : ψ ∈ chainGroundSpace (toTensorFromBlocks (μ := μ) A) L N)
    (hIdentity :
      ∀ X : (j : Fin r) → Matrix (Fin (dim j)) (Fin (dim j)) ℂ,
        ψ = groundSpaceMap (toTensorFromBlocks (μ := μ) A) N
          ((Matrix.reindex finSigmaFinEquiv finSigmaFinEquiv) (Matrix.blockDiagonal' X)) →
        ∀ (j : Fin r) (i : Fin N),
          N < i.val + L →
            ∀ ρ : Fin (N - L) → α,
              ∃ E : Matrix (Fin (dim j)) (Fin (dim j)) ℂ,
                ∀ β : Fin (i.val + L - N) → α,
                  (((μ j) ^ N • X j) * Kraus.evalWord (A j) (List.ofFn β)) *
                      Kraus.evalWord (A j) (List.ofFn ρ) =
                    Kraus.evalWord (A j) (List.ofFn β) * E) :
    ∃ X : (j : Fin r) → Matrix (Fin (dim j)) (Fin (dim j)) ℂ,
      ψ = groundSpaceMap (toTensorFromBlocks (μ := μ) A) N
        ((Matrix.reindex finSigmaFinEquiv finSigmaFinEquiv) (Matrix.blockDiagonal' X)) ∧
      ∀ j : Fin r,
        groundSpaceMap (A j) N ((μ j) ^ N • X j) ∈ chainGroundSpace (A j) L N := by
  classical
  obtain ⟨X, hψX, _hOpen⟩ :=
    exists_blockDiagonal_boundary_of_chainGroundSpace_toTensorFromBlocks_of_bnt_unital_c1
      μ A hμ hIrr hLeft hOverlap hBlocks hBlk hL₀ hUnital hN hL hLN hRange hψ
  refine ⟨X, hψX, ?_⟩
  exact
    blockDiagonal_boundary_component_chainGroundSpace_of_complementary_word_identities_of_injective
      μ A hN hLN X hBlk hUnital hNlarge (hIdentity X hψX)

omit [DecidableEq α] in
/-- Matrix identities indexed by complementary words give the block-diagonal
periodic-boundary equality in the finite BNT range.

This theorem combines two steps of the source boundary-condition argument:
first obtain block-diagonal boundary conditions, then use the matrix form
indexed by complementary words to put each single-block vector in the
corresponding periodic-boundary block space. That matrix form is the result of
the trace-decomposition comparison and the normalized \(E^j\)-calculation; the
theorem assumes it for every boundary-crossing interval and does not derive the
comparison. -/
theorem
    chainGroundSpace_toTensorFromBlocks_eq_iSup_and_iSupIndep_of_complementary_identities
    {r : ℕ} {dim : Fin r → ℕ} [∀ k, NeZero (dim k)]
    (μ : Fin r → ℂ) (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    (hμ : ∀ k : Fin r, μ k ≠ 0)
    {L₀ L N : ℕ}
    (hIrr : ∀ k, Kraus.IsIrreducibleFamily (A k))
    (hLeft : ∀ k, ∑ i : α, (A k i)ᴴ * (A k i) = 1)
    (hOverlap : ∀ k, Filter.Tendsto (fun N => mpvOverlap (A k) (A k) N)
      Filter.atTop (nhds (1 : ℂ)))
    (hBlocks : BlocksNotGaugePhaseEquiv A)
    (hBlk : ∀ k : Fin r, Kraus.IsNBlkInjective (A k) L₀)
    (hL₀ : 0 < L₀)
    (hUnital : ∀ j : Fin r, ∑ a : α, A j a * (A j a)ᴴ = 1)
    [Nonempty α] (hN : 0 < N) (hL : 0 < L) (hLN : L ≤ N)
    (hRange :
      (L₀ + 1) + (r - 1) * ((L₀ + 1) + ((L₀ + 1) + (L₀ + 1))) + 1 ≤ L)
    (hNlarge : L + L₀ ≤ N)
    (hIdentity :
      ∀ {ψ : NSiteSpace α N},
        ψ ∈ chainGroundSpace (toTensorFromBlocks (μ := μ) A) L N →
        ∀ X : (j : Fin r) → Matrix (Fin (dim j)) (Fin (dim j)) ℂ,
          ψ = groundSpaceMap (toTensorFromBlocks (μ := μ) A) N
            ((Matrix.reindex finSigmaFinEquiv finSigmaFinEquiv) (Matrix.blockDiagonal' X)) →
          ∀ (j : Fin r) (i : Fin N),
            N < i.val + L →
              ∀ ρ : Fin (N - L) → α,
                ∃ E : Matrix (Fin (dim j)) (Fin (dim j)) ℂ,
                  ∀ β : Fin (i.val + L - N) → α,
                    (((μ j) ^ N • X j) * Kraus.evalWord (A j) (List.ofFn β)) *
                        Kraus.evalWord (A j) (List.ofFn ρ) =
                      Kraus.evalWord (A j) (List.ofFn β) * E) :
    chainGroundSpace (toTensorFromBlocks (μ := μ) A) L N =
        ⨆ j : Fin r, chainGroundSpace (A j) L N ∧
      iSupIndep (fun j : Fin r => groundSpace (A j) N) := by
  classical
  exact
    chainGroundSpace_toTensorFromBlocks_eq_iSup_and_iSupIndep_of_bnt_c1_blockBoundary
      μ A hμ hIrr hLeft hOverlap hBlocks hBlk hL₀ hUnital hN hL hLN hRange
      (fun ψ hψ =>
        exists_blockDiagonal_boundary_chainGroundSpace_of_complementary_identities_bnt_c1
          μ A hμ hIrr hLeft hOverlap hBlocks hBlk hL₀ hUnital hN hL hLN hRange
          hNlarge hψ (fun X hψX => hIdentity hψ X hψX))

end MPSTensor
