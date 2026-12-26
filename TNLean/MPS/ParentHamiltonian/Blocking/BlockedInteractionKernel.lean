/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.BoundaryMap.BlockedGroundSpaceTransport
public import QICLean.ManyBody.Hamiltonian.Models
public import Mathlib.Analysis.InnerProductSpace.Positive
import TNLean.MPS.ParentHamiltonian.Blocking.BlockedInteractionWindow
import QICLean.ManyBody.Hamiltonian.LocalTermTranslates
import TNLean.Algebra.InstanceShortcuts
import QICLean.Spectral.Eigenvalue.MatrixReindexEuclidean
import QICLean.Spectral.Gap.PositiveComparisonGap

/-!
# Positive interactions on a regrouped chain

For an interaction of range \(R>0\), group \(L>0\) original sites into
one site. The coarse interaction on \(K>0\) grouped sites is the open
original interaction sum on \(KL\) sites, expressed in blocked coordinates.
Its open Hamiltonian decodes to the sum of all original terms inside the
length-\(KL\) windows whose starts are multiples of \(L\).

If \(R+L\leq KL+1\) and \(N\geq K\), these windows cover every original
interaction term on \(NL\) sites. Positivity then gives
\[
 H_h(NL)\leq \mathcal R(H_{h_B}(N))
 \leq (\lfloor (KL-R)/L\rfloor+1)H_h(NL).
\]
In particular, the two operators have exactly the same kernel. An eventual
original MPS-kernel identity therefore persists under blocking, after the
explicit transport of ground spaces.

Source: Nachtergaele, arXiv:cond-mat/9410110, Section 3, equations
(3.12)--(3.14), lines 1547--1570. These are derived regrouping and positive
counting statements for arbitrary positive interactions, requiring no local
MPS-kernel condition. The blocking and comparison results assume positive
physical dimension; the definition and local positivity certificate do not.
No normality, primitivity, or translation-invariance hypothesis is imposed.
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder
open ManyBody (placeAlong chainWindow)
open ManyBody.Interaction (chainTranslates hamiltonian_chainTranslates_eq_sum_range)

namespace MPSTensor
variable {α : Type*} [Fintype α] [DecidableEq α] {R L K N : ℕ}

private theorem aligned_window_cover_bounds (hL : 0 < L)
    (hK : K ≤ N) (hcover : R + L ≤ K * L + 1) {s : ℕ} (hs : s + R ≤ N * L) :
    let i := min (s / L) (N - K)
    i < N + 1 - K ∧ s - i * L < K * L + 1 - R ∧ s = i * L + (s - i * L) := by
  let i := min (s / L) (N - K)
  have hi : i * L ≤ s := (Nat.mul_le_mul_right L (min_le_left _ _)).trans
    (Nat.div_mul_le_self s L)
  change i < N + 1 - K ∧ s - i * L < K * L + 1 - R ∧ s = i * L + (s - i * L)
  refine ⟨?_, ?_, by omega⟩
  · have hiN : i ≤ N - K := min_le_right _ _
    omega
  · by_cases hq : s / L ≤ N - K
    · simp only [i, min_eq_left hq]
      have hmod := Nat.mod_lt s hL
      have hsplit := Nat.mod_add_div s L
      rw [Nat.mul_comm L] at hsplit
      omega
    · simp only [i, min_eq_right (le_of_not_ge hq)]
      have hsplit : (N - K) * L + K * L = N * L := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hK]
      omega

/-- The coarse interaction is the original open sum on \(KL\) sites,
expressed on \(K\) blocked sites. Source: the regrouping convention of
Nachtergaele, arXiv:cond-mat/9410110, Section 3, equations (3.12)--(3.14). -/
noncomputable def blockedInteractionMatrix (h : Matrix (Fin R → α) (Fin R → α) ℂ)
    (L K : ℕ) : Matrix ((Fin K → Fin L → α)) ((Fin K → Fin L → α)) ℂ :=
  Matrix.reindex (Kraus.blockConfigEquiv α K L).symm (Kraus.blockConfigEquiv α K L).symm
    ((chainTranslates R (K * L) h).hamiltonian)

/-- Decoding the coarse interaction recovers its defining original open
sum. Source: Nachtergaele, arXiv:cond-mat/9410110, Section 3,
equations (3.12)--(3.14). -/
@[simp] theorem reindex_blockedInteractionMatrix (h : Matrix (Fin R → α) (Fin R → α) ℂ)
    (L K : ℕ) :
    Matrix.reindex (Kraus.blockConfigEquiv α K L) (Kraus.blockConfigEquiv α K L)
      (blockedInteractionMatrix h L K) = (chainTranslates R (K * L) h).hamiltonian :=
  (Matrix.reindex (Kraus.blockConfigEquiv α K L)
    (Kraus.blockConfigEquiv α K L)).apply_symm_apply _

private theorem placeAlong_chainWindow_hamiltonian_chainTranslates {W n b : ℕ}
    (h : Matrix (Fin R → α) (Fin R → α) ℂ) (hb : b + W ≤ n) :
    placeAlong (X := fun _ ↦ α) (chainWindow b hb) ((chainTranslates R W h).hamiltonian) =
      ∑ j ∈ Finset.range (W + 1 - R),
        if hj : b + j + R ≤ n then
          placeAlong (X := fun _ ↦ α) (chainWindow (b + j) hj) h else 0 := by
  rw [hamiltonian_chainTranslates_eq_sum_range, ManyBody.placeAlong_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j + R ≤ W := by
    have hj'' := Finset.mem_range.mp hj
    omega
  simp only [dite_eq_left hj', dite_eq_left (show b + j + R ≤ n by omega)]
  rw [ManyBody.placeAlong_placeAlong, ManyBody.chainWindow_trans_chainWindow]

omit [Fintype α] in
/-- Each term of an open interaction sum of a positive interaction is positive. -/
private theorem posSemidef_dite_placeAlong_chainWindow [Finite α]
    (h : Matrix (Fin R → α) (Fin R → α) ℂ)
    (hh : h.PosSemidef) (n b : ℕ) :
    (if hb : b + R ≤ n then
      placeAlong (X := fun _ ↦ α) (chainWindow b hb) h else 0).PosSemidef := by
  have : Fintype α := Fintype.ofFinite α
  split_ifs with hb
  · exact ManyBody.posSemidef_placeAlong _ hh
  · exact Matrix.PosSemidef.zero

/-- Positive original interactions give positive coarse interactions,
including coarse windows shorter than the original range. Source:
Nachtergaele, arXiv:cond-mat/9410110, equation (3.12), positivity of its sums. -/
theorem blockedInteractionMatrix_posSemidef (h : Matrix (Fin R → α) (Fin R → α) ℂ)
    (hh : h.PosSemidef) (L K : ℕ) : (blockedInteractionMatrix h L K).PosSemidef :=
  (ManyBody.Interaction.posSemidef_hamiltonian_chainTranslates hh (K * L)).submatrix
    (Kraus.blockConfigEquiv α K L)

variable [NeZero L]

omit [NeZero L] in
/-- The decoded coarse open sum is the sum over aligned coarse starts and
all internal original starts; every pair of starts in the summation ranges
gives a window of the original chain. Source: a regrouping identity for
Nachtergaele, arXiv:cond-mat/9410110, equation (3.12). -/
theorem hamiltonian_chainTranslates_blockedInteractionMatrix_reindex
    (h : Matrix (Fin R → α) (Fin R → α) ℂ) :
    Matrix.reindex (Kraus.blockConfigEquiv α N L) (Kraus.blockConfigEquiv α N L)
      ((chainTranslates K N (blockedInteractionMatrix h L K)).hamiltonian) =
      ∑ i ∈ Finset.range (N + 1 - K), ∑ j ∈ Finset.range (K * L + 1 - R),
        if hij : i * L + j + R ≤ N * L then
          placeAlong (X := fun _ ↦ α) (chainWindow (i * L + j) hij) h else 0 := by
  rw [hamiltonian_chainTranslates_blocking_reindex, reindex_blockedInteractionMatrix]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i + K ≤ N := by
    have hi'' := Finset.mem_range.mp hi
    omega
  have hiL : i * L + K * L ≤ N * L := by
    simpa only [Nat.add_mul] using Nat.mul_le_mul_right L hi'
  simp only [dite_eq_left hiL]
  exact placeAlong_chainWindow_hamiltonian_chainTranslates h hiL

/-- Each value of a nonnegative family occurs at most `W / L + 1` times among the windows
`[i * L, i * L + W]`. -/
private theorem sum_windows_le {M : Type*} [AddCommMonoid M] [PartialOrder M]
    [IsOrderedAddMonoid M] (f : ℕ → M) (hf : ∀ s, 0 ≤ f s) {L : ℕ} (hL : 0 < L) (I W n : ℕ)
    (hn : ∀ s, n ≤ s → f s = 0) :
    ∑ i ∈ Finset.range I, ∑ j ∈ Finset.range (W + 1), f (i * L + j) ≤
      (W / L + 1) • ∑ s ∈ Finset.range n, f s := by
  have h1 (i : ℕ) : ∑ j ∈ Finset.range (W + 1), f (i * L + j) =
      ∑ s ∈ Finset.range n, if i * L ≤ s ∧ s ≤ i * L + W then f s else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_image (f := f) (g := fun j ↦ i * L + j)
      fun _ _ _ _ h ↦ Nat.add_left_cancel h]
    refine (Finset.sum_subset (fun s hs ↦ ?_) fun s hs hs' ↦ ?_).symm
    · obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_image.mpr ⟨s - i * L, Finset.mem_range.mpr (by omega), by omega⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
      have := Finset.mem_range.mp hj
      refine hn _ (not_lt.mp fun h ↦ hs' ?_)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h, by omega, by omega⟩
  simp_rw [h1]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const]
  refine nsmul_le_nsmul_left (hf s) ?_
  calc _ ≤ (Finset.Icc (s / L - W / L) (s / L)).card := Finset.card_le_card fun i hi ↦ by
        obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hi
        have h3 : s / L ≤ W / L + i := by
          rw [← Nat.add_mul_div_right _ _ hL]; exact Nat.div_le_div_right (by omega)
        exact Finset.mem_Icc.mpr ⟨Nat.sub_le_iff_le_add'.mpr h3, (Nat.le_div_iff_mul_le hL).mpr h1⟩
    _ ≤ _ := by
        rw [Nat.card_Icc]; generalize s / L = a; generalize W / L = b; omega

private theorem hamiltonian_chainTranslates_le_sum_aligned_windows
    (h : Matrix (Fin R → α) (Fin R → α) ℂ) (hh : h.PosSemidef)
    (hKN : K ≤ N) (hcover : R + L ≤ K * L + 1) :
    (chainTranslates R (N * L) h).hamiltonian ≤
      ∑ i ∈ Finset.range (N + 1 - K), ∑ j ∈ Finset.range (K * L + 1 - R),
        if hij : i * L + j + R ≤ N * L then
          placeAlong (X := fun _ ↦ α) (chainWindow (i * L + j) hij) h else 0 := by
  let f : ℕ → ℕ × ℕ := fun s =>
    (min (s / L) (N - K), s - min (s / L) (N - K) * L)
  have hf : ∀ s ∈ Finset.range (N * L + 1 - R),
      (f s).1 < N + 1 - K ∧ (f s).2 < K * L + 1 - R ∧
        s = (f s).1 * L + (f s).2 := by
    intro s hs
    exact aligned_window_cover_bounds (NeZero.pos L) hKN hcover (by
      have hs' := Finset.mem_range.mp hs
      omega)
  rw [hamiltonian_chainTranslates_eq_sum_range, ← Finset.sum_product _ _
    (fun q : ℕ × ℕ => if hq : q.1 * L + q.2 + R ≤ N * L then
      placeAlong (X := fun _ ↦ α) (chainWindow (q.1 * L + q.2) hq) h else 0)]
  refine Finset.sum_le_sum_of_injOn f ?_ ?_ ?_ ?_
  · intro s hs t ht he
    exact (hf s hs).2.2.trans
      ((congrArg (fun q : ℕ × ℕ => q.1 * L + q.2) he).trans (hf t ht).2.2.symm)
  · rintro q hq
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (hf s hs).1, Finset.mem_range.mpr (hf s hs).2.1⟩
  · intro s hs
    exact le_of_eq (congrArg (fun j => if hj : j + R ≤ N * L then
      placeAlong (X := fun _ ↦ α) (chainWindow j hj) h else 0) (hf s hs).2.2)
  · intro q _ _
    exact (posSemidef_dite_placeAlong_chainWindow h hh (N * L) (q.1 * L + q.2)).nonneg

/-- Covering every original term gives two-sided positive comparison,
with upper multiplicity \(\lfloor (KL-R)/L\rfloor+1\), the largest number of
aligned windows that contain one original term. For two-block windows and \(1\leq R\leq L\) it
is 2, as in arXiv:quant-ph/0608197, lines 1467--1480.
Source: a positive-term counting form of Nachtergaele,
arXiv:cond-mat/9410110, Section 3, equations (3.12)--(3.14). -/
theorem hamiltonian_chainTranslates_blockedInteractionMatrix_comparison
    (h : Matrix (Fin R → α) (Fin R → α) ℂ) (hh : h.PosSemidef)
    (hKN : K ≤ N) (hcover : R + L ≤ K * L + 1) :
    (chainTranslates R (N * L) h).hamiltonian ≤
        Matrix.reindex (Kraus.blockConfigEquiv α N L) (Kraus.blockConfigEquiv α N L)
          ((chainTranslates K N (blockedInteractionMatrix h L K)).hamiltonian) ∧
      Matrix.reindex (Kraus.blockConfigEquiv α N L) (Kraus.blockConfigEquiv α N L)
          ((chainTranslates K N (blockedInteractionMatrix h L K)).hamiltonian) ≤
        (((K * L - R) / L + 1 : ℕ) : ℂ) • (chainTranslates R (N * L) h).hamiltonian := by
  rw [hamiltonian_chainTranslates_blockedInteractionMatrix_reindex h]
  refine ⟨hamiltonian_chainTranslates_le_sum_aligned_windows h hh hKN hcover,
    ?_⟩
  rw [show K * L + 1 - R = K * L - R + 1 by have := NeZero.pos L; omega,
    hamiltonian_chainTranslates_eq_sum_range, Nat.cast_smul_eq_nsmul]
  exact sum_windows_le (fun s ↦ if hs : s + R ≤ N * L then
      placeAlong (X := fun _ ↦ α) (chainWindow s hs) h else 0)
    (fun s ↦ (posSemidef_dite_placeAlong_chainWindow h hh (N * L) s).nonneg) (NeZero.pos L) _ _ _
    fun s hs ↦ dite_eq_right (by omega)

/-- The two-sided comparison of the coarse and original open Hamiltonians, as operators on
Euclidean space. Source: Nachtergaele, arXiv:cond-mat/9410110, Section 3,
equations (3.12)--(3.14). -/
theorem toEuclideanLin_hamiltonian_chainTranslates_blockedInteractionMatrix_comparison
    (h : Matrix (Fin R → α) (Fin R → α) ℂ) (hh : h.PosSemidef)
    (hKN : K ≤ N) (hcover : R + L ≤ K * L + 1) :
    Matrix.toEuclideanLin ((chainTranslates R (N * L) h).hamiltonian) ≤
        Matrix.toEuclideanLin (Matrix.reindex (Kraus.blockConfigEquiv α N L)
          (Kraus.blockConfigEquiv α N L)
          ((chainTranslates K N (blockedInteractionMatrix h L K)).hamiltonian)) ∧
      Matrix.toEuclideanLin (Matrix.reindex (Kraus.blockConfigEquiv α N L)
          (Kraus.blockConfigEquiv α N L)
          ((chainTranslates K N (blockedInteractionMatrix h L K)).hamiltonian)) ≤
        (((K * L - R) / L + 1 : ℕ) : ℂ) •
          Matrix.toEuclideanLin ((chainTranslates R (N * L) h).hamiltonian) := by
  obtain ⟨hLower, hUpper⟩ :=
    hamiltonian_chainTranslates_blockedInteractionMatrix_comparison h hh hKN hcover
  rw [← map_smul]
  simp only [LinearMap.le_def, ← map_sub, Matrix.isPositive_toEuclideanLin_iff]
  exact ⟨Matrix.le_iff.mp hLower, Matrix.le_iff.mp hUpper⟩

/-- The coarse and original open Hamiltonians have the same kernel after
configuration decoding. Source: the positive comparison mechanism of
Nachtergaele, arXiv:cond-mat/9410110, Section 3, equations (3.13)--(3.14). -/
theorem ker_toEuclideanLin_hamiltonian_chainTranslates_blockedInteractionMatrix_reindex
    (h : Matrix (Fin R → α) (Fin R → α) ℂ) (hh : h.PosSemidef)
    (hKN : K ≤ N) (hcover : R + L ≤ K * L + 1) :
    LinearMap.ker (Matrix.toEuclideanLin
      (Matrix.reindex (Kraus.blockConfigEquiv α N L) (Kraus.blockConfigEquiv α N L)
        ((chainTranslates K N (blockedInteractionMatrix h L K)).hamiltonian))) =
      LinearMap.ker (Matrix.toEuclideanLin ((chainTranslates R (N * L) h).hamiltonian)) := by
  obtain ⟨hLower, hUpper⟩ :=
    toEuclideanLin_hamiltonian_chainTranslates_blockedInteractionMatrix_comparison h hh hKN hcover
  have hP := Matrix.isPositive_toEuclideanLin_iff.mpr
    (ManyBody.Interaction.posSemidef_hamiltonian_chainTranslates hh (N * L))
  have hQ := LinearMap.nonneg_iff_isPositive.mp
    ((LinearMap.nonneg_iff_isPositive.mpr hP).trans hLower)
  have hC : 0 < (((K * L - R) / L + 1 : ℕ) : ℝ) := by positivity
  exact (hP.ker_eq_of_smul_le_of_le_smul hQ zero_lt_one zero_lt_one hC
    (by simpa only [Complex.ofReal_one, one_smul] using hLower)
    (by simpa using hUpper)).symm

/-- Eventual exact original MPS kernels persist for the decoded coarse
Hamiltonian, with the blocked ground space transported by the canonical
configuration isometry. Source: Nachtergaele, arXiv:cond-mat/9410110,
Theorem 1.2 and Section 3, equations (3.12)--(3.14). -/
theorem eventually_ker_blockedInteractionMatrix_reindex_eq_groundSpace
    {D : ℕ} (A : MPTensor α (Fin D)) (h : Matrix (Fin R → α) (Fin R → α) ℂ)
    (hh : h.PosSemidef) (hcover : R + L ≤ K * L + 1)
    (hker : ∀ᶠ n in Filter.atTop,
      LinearMap.ker (Matrix.toEuclideanLin (chainTranslates R n h).hamiltonian) =
        ((groundSpace A n).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap)) :
    ∀ᶠ N in Filter.atTop, LinearMap.ker (Matrix.toEuclideanLin
      (Matrix.reindex (Kraus.blockConfigEquiv α N L) (Kraus.blockConfigEquiv α N L)
        ((chainTranslates K N (blockedInteractionMatrix h L K)).hamiltonian))) =
      ((groundSpace (Kraus.block A L) N).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap).map
        (blockedConfigLinearIsometryEquiv N L).toLinearEquiv.toLinearMap := by
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 hker
  filter_upwards [Filter.eventually_ge_atTop (max K M)] with N hN
  have hKN : K ≤ N := (le_max_left K M).trans hN
  rw [ker_toEuclideanLin_hamiltonian_chainTranslates_blockedInteractionMatrix_reindex
    h hh hKN hcover,
    hM (N * L) ((le_max_right K M).trans (hN.trans (Nat.le_mul_of_pos_right N (NeZero.pos L))))]
  exact (map_groundSpace_blockTensor_map A L N).symm

/-- The configuration isometry maps the complete coarse open kernel onto
the original open kernel. Source: the regrouping and positive comparison
mechanism of Nachtergaele, arXiv:cond-mat/9410110,
Section 3, equations (3.12)--(3.14). -/
theorem ker_toEuclideanLin_hamiltonian_chainTranslates_blockedInteractionMatrix_map
    (h : Matrix (Fin R → α) (Fin R → α) ℂ) (hh : h.PosSemidef)
    (hKN : K ≤ N) (hcover : R + L ≤ K * L + 1) :
    (LinearMap.ker (Matrix.toEuclideanLin
      (chainTranslates K N (blockedInteractionMatrix h L K)).hamiltonian)).map
      (blockedConfigLinearIsometryEquiv N L).toLinearEquiv.toLinearMap =
      LinearMap.ker (Matrix.toEuclideanLin (chainTranslates R (N * L) h).hamiltonian) :=
  (Matrix.ker_toEuclideanLin_reindex_map (Kraus.blockConfigEquiv α N L) _).trans
    (ker_toEuclideanLin_hamiltonian_chainTranslates_blockedInteractionMatrix_reindex
      h hh hKN hcover)

/-- An eventual exact MPS kernel for the original interaction gives the
exact blocked-tensor kernel for the coarse interaction at all sufficiently
large blocked volumes. Source: Nachtergaele, arXiv:cond-mat/9410110,
Theorem 1.2 and Section 3, equations (3.12)--(3.14). -/
theorem eventually_ker_hamiltonian_chainTranslates_blockedInteractionMatrix_eq_map_groundSpace
    {D : ℕ} (A : MPTensor α (Fin D)) (h : Matrix (Fin R → α) (Fin R → α) ℂ)
    (hh : h.PosSemidef) (hcover : R + L ≤ K * L + 1)
    (hker : ∀ᶠ n in Filter.atTop,
      LinearMap.ker (Matrix.toEuclideanLin (chainTranslates R n h).hamiltonian) =
        ((groundSpace A n).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap)) :
    ∀ᶠ N in Filter.atTop,
      LinearMap.ker (Matrix.toEuclideanLin
        (chainTranslates K N (blockedInteractionMatrix h L K)).hamiltonian) =
          ((groundSpace (Kraus.block A L) N).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) := by
  filter_upwards [eventually_ker_blockedInteractionMatrix_reindex_eq_groundSpace
    A h hh hcover hker] with N hN
  apply Submodule.map_injective_of_injective
    (blockedConfigLinearIsometryEquiv N L).injective
  rw [blockedConfigLinearIsometryEquiv, Matrix.ker_toEuclideanLin_reindex_map]
  exact hN

end MPSTensor
