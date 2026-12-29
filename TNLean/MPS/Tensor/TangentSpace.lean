/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import TNLean.MPS.Tensor.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import QICLean.Algebra.Matrix.MatrixTracePairing
import QICLean.Kraus.Injectivity
import QICLean.Kraus.NormalCommutant

/-!
# The tangent space of the matrix product states on a ring

The derivative of the periodic state of `A` in the direction `B` is the sum over the sites of the
states with `B` at one site and `A` at the others. If the products of `L ≥ 1` matrices of `A` span
all matrices and the ring has `N ≥ 3L` sites, this derivative vanishes exactly for the gauge
directions `B i = K * A i - A i * K`. These form a space of dimension `D² - 1`, so the tangent
vectors at `A` span a space of dimension `(d - 1) D² + 1`. It contains the state itself; modulo the
state the dimension is `(d - 1) D²`.

The project result `exists_local_tangent_witness` detects a variation modulo gauge and scale
by a linear combination of words of length \(2L\). The combination annihilates the
background product but has nonzero derivative.

**Local fix (count of the gauge directions):** the source counts `D²` gauge directions, but `K = 1`
gives zero. Its dimension `(d - 1) D²` is that of the tangent vectors modulo the state; see
`docs/paper-gaps/cpgsv21_tangent_space_dimension.tex`.

## References

* [Cirac, Pérez-García, Schuch, Verstraete, *Matrix product states and projected entangled pair
  states*, arXiv:2011.12127, Section III, lines 651-657]
-/

@[expose] public section

open Matrix MPTensor

namespace MPSTensor

variable {d D : ℕ}

/-- The derivative of a product of matrices of `A` in the direction `B`. -/
def wordDerivative (A B : MPSTensor d D) : List (Fin d) → Matrix (Fin D) (Fin D) ℂ
  | [] => 0
  | i :: w => B i * Kraus.evalWord A w + A i * wordDerivative A B w

theorem wordDerivative_append (A B : MPSTensor d D) (u v : List (Fin d)) :
    wordDerivative A B (u ++ v) =
      wordDerivative A B u * Kraus.evalWord A v + Kraus.evalWord A u * wordDerivative A B v := by
  induction u with
  | nil => simp [wordDerivative]
  | cons i u ih =>
    simp only [List.cons_append, wordDerivative, ih, Kraus.evalWord_append, Kraus.evalWord]
    noncomm_ring

/-- The derivative of the periodic state on `N` sites at `A`, as a linear map of the direction. -/
noncomputable def tangentMap (A : MPSTensor d D) (N : ℕ) :
    MPSTensor d D →ₗ[ℂ] ((Fin N → Fin d) → ℂ) where
  toFun B σ := (wordDerivative A B (List.ofFn σ)).trace
  map_add' B C := by
    funext σ
    rw [Pi.add_apply, ← Matrix.trace_add]
    congr 1
    induction List.ofFn σ with
    | nil => simp [wordDerivative]
    | cons i w ih => simp only [wordDerivative, ih, Pi.add_apply]; noncomm_ring
  map_smul' c B := by
    funext σ
    rw [Pi.smul_apply, RingHom.id_apply, ← Matrix.trace_smul]
    congr 1
    induction List.ofFn σ with
    | nil => simp [wordDerivative]
    | cons i w ih =>
      simp only [wordDerivative, ih, Pi.smul_apply, Matrix.smul_mul, Matrix.mul_smul, smul_add]

theorem tangentMap_apply (A B : MPSTensor d D) {N : ℕ} (σ : Fin N → Fin d) :
    tangentMap A N B σ = (wordDerivative A B (List.ofFn σ)).trace := rfl

/-- `tangentMap A N B` is the derivative of the periodic state at `A` in the direction `B`.
Source: CPGSV21, line 652. -/
theorem hasDerivAt_mpv (A B : MPSTensor d D) (N : ℕ) :
    HasDerivAt (fun t : ℂ ↦ (mpv (A + t • B) : (Fin N → Fin d) → ℂ)) (tangentMap A N B) 0 := by
  refine hasDerivAt_pi.mpr fun σ ↦ ?_
  have hw (w : List (Fin d)) (a b : Fin D) :
      HasDerivAt (fun t : ℂ ↦ Kraus.evalWord (A + t • B) w a b) (wordDerivative A B w a b) 0 := by
    induction w generalizing a b with
    | nil => exact hasDerivAt_const _ _
    | cons i w ih =>
      have h1 (c : Fin D) : HasDerivAt (fun t : ℂ ↦ A i a c + t * B i a c) (B i a c) 0 := by
        simpa only [id_eq, one_mul] using HasDerivAt.const_add (A i a c)
          ((hasDerivAt_id (0 : ℂ)).mul_const (B i a c))
      have h2 := HasDerivAt.fun_sum fun c (_ : c ∈ Finset.univ) ↦ (h1 c).mul (ih c b)
      simpa [wordDerivative, Kraus.evalWord, Matrix.mul_apply, Finset.sum_add_distrib] using h2
  have h := HasDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) ↦ hw (List.ofFn σ) a a
  exact h

/-- The state itself is a tangent vector: the direction `A` gives `N` times the state. -/
theorem tangentMap_self (A : MPSTensor d D) (N : ℕ) :
    tangentMap A N A = (N : ℂ) • (mpv A : (Fin N → Fin d) → ℂ) := by
  have hw (w : List (Fin d)) : wordDerivative A A w = (w.length : ℂ) • Kraus.evalWord A w := by
    induction w with
    | nil => simp [wordDerivative]
    | cons i w ih => simp [wordDerivative, ih, Kraus.evalWord, add_smul, add_comm]
  funext σ
  simp [tangentMap_apply, hw, mpv, coeff]

/-- The gauge direction of a matrix `K`. -/
def gaugeDirection (A : MPSTensor d D) : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] MPSTensor d D where
  toFun K i := K * A i - A i * K
  map_add' K K' := by funext i; simp only [Pi.add_apply]; noncomm_ring
  map_smul' c K := by funext i; simp [smul_sub]

private lemma wordDerivative_gaugeDirection (A : MPSTensor d D) (K : Matrix (Fin D) (Fin D) ℂ)
    (w : List (Fin d)) : wordDerivative A (gaugeDirection A K) w =
      K * Kraus.evalWord A w - Kraus.evalWord A w * K := by
  induction w with
  | nil => simp [wordDerivative]
  | cons i w ih =>
    rw [wordDerivative, ih, Kraus.evalWord, show gaugeDirection A K i = K * A i - A i * K from rfl]
    noncomm_ring

/-- Gauge directions do not change the state. Source: CPGSV21, line 657. -/
theorem tangentMap_gaugeDirection (A : MPSTensor d D) (K : Matrix (Fin D) (Fin D) ℂ) (N : ℕ) :
    tangentMap A N (gaugeDirection A K) = 0 := by
  funext σ
  rw [tangentMap_apply, wordDerivative_gaugeDirection, Matrix.trace_sub, Matrix.trace_mul_comm K,
    sub_self, Pi.zero_apply]

private lemma wordDerivative_sub (A B C : MPSTensor d D) (w : List (Fin d)) :
    wordDerivative A (B - C) w = wordDerivative A B w - wordDerivative A C w := by
  induction w with
  | nil => simp [wordDerivative]
  | cons i w ih => simp only [wordDerivative, ih, Pi.sub_apply]; noncomm_ring

/-- Every derivation of the matrix algebra is inner. -/
private lemma exists_eq_commutator [NeZero D]
    (δ : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ)
    (hδ : ∀ X Y, δ (X * Y) = δ X * Y + X * δ Y) : ∃ K, ∀ X, δ X = K * X - X * K := by
  refine ⟨∑ k, δ (Matrix.single k 0 1) * Matrix.single 0 k 1, fun X ↦ ?_⟩
  have h1 : X * ∑ k, δ (Matrix.single k 0 1) * Matrix.single 0 k 1 =
      ∑ k, δ (X * Matrix.single k 0 1) * Matrix.single 0 k 1 - δ X := by
    have h2 : δ X = ∑ k, δ X * Matrix.single k 0 1 * Matrix.single 0 k 1 := by
      simp only [Matrix.mul_assoc, Matrix.single_mul_single_same, mul_one, ← Finset.mul_sum]
      rw [Matrix.sum_single_one, Matrix.mul_one]
    rw [eq_sub_iff_add_eq]
    conv_lhs => rw [h2]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hδ]
    noncomm_ring
  have h3 : ∑ k, δ (X * Matrix.single k 0 1) * Matrix.single 0 k 1 =
      (∑ k, δ (Matrix.single k 0 1) * Matrix.single 0 k 1) * X := by
    have h4 (k : Fin D) : X * Matrix.single k 0 1 = ∑ l, X l k • Matrix.single l 0 1 := by
      ext a b
      by_cases hb : b = 0 <;> simp [Matrix.sum_apply, Matrix.single_apply, Matrix.mul_apply, hb,
        eq_comm]
    have h5 (l : Fin D) : Matrix.single 0 l 1 * X = ∑ k, X l k • Matrix.single (0 : Fin D) k 1 := by
      ext a b
      by_cases ha : a = 0 <;> simp [Matrix.sum_apply, Matrix.single_apply, Matrix.mul_apply, ha,
        eq_comm]
    simp only [h4, map_sum, map_smul, Finset.sum_mul, Matrix.mul_assoc, h5, Finset.mul_sum,
      Matrix.smul_mul, Matrix.mul_smul]
    exact Finset.sum_comm
  rw [h1, h3, sub_sub_cancel]

/-- Products at an injectivity length separate matrices by the trace pairing. -/
theorem eq_zero_of_trace_mul_evalWord {A : MPSTensor d D} {n : ℕ}
    (hA : Kraus.IsNBlkInjective A n) {M : Matrix (Fin D) (Fin D) ℂ}
    (hM : ∀ w : Fin n → Fin d, (M * Kraus.evalWord A (List.ofFn w)).trace = 0) : M = 0 := by
  refine (Matrix.trace_mul_right_eq_zero_iff M).mp fun X ↦ ?_
  have hX : X ∈ Kraus.wordSpan A n := (show Kraus.wordSpan A _ = ⊤ from hA) ▸ Submodule.mem_top
  induction hX using Submodule.span_induction with
  | mem X hX => obtain ⟨w, rfl⟩ := hX; exact hM w
  | zero => simp
  | add X Y _ _ hX hY => rw [Matrix.mul_add, Matrix.trace_add, hX, hY, add_zero]
  | smul c X _ hX => rw [Matrix.mul_smul, Matrix.trace_smul, hX, smul_zero]

/-- If the local derivative preserves all linear relations between the products of
length \(2L\), the direction consists of a rescaling and an infinitesimal gauge change. -/
private lemma exists_smul_add_gaugeDirection [NeZero D] {A B : MPSTensor d D} {L : ℕ}
    (hL : 0 < L) (hA : Kraus.IsNBlkInjective A L)
    (hker : ∀ x : (Fin (L + L) → Fin d) → ℂ,
      (∑ w, x w • Kraus.evalWord A (List.ofFn w)) = 0 →
      (∑ w, x w • wordDerivative A B (List.ofFn w)) = 0) :
    ∃ (K : Matrix (Fin D) (Fin D) ℂ) (e : ℂ), B - gaugeDirection A K = e • A := by
  -- First factor the derivative on two blocks through the product.
  let Φ := Fintype.linearCombination ℂ fun w : Fin (L + L) → Fin d ↦
    Kraus.evalWord A (List.ofFn w)
  let Ψ := Fintype.linearCombination ℂ fun w : Fin (L + L) → Fin d ↦
    wordDerivative A B (List.ofFn w)
  have hΦ : LinearMap.range Φ = ⊤ := by
    rw [Fintype.range_linearCombination]
    exact Kraus.isNBlkInjective_of_le hL hA (by omega)
  obtain ⟨G, hG⟩ := Φ.exists_rightInverse_of_surjective hΦ
  let F := Ψ ∘ₗ G
  have hF₂ (x) : F (Φ x) = Ψ x := by
    change Ψ (G (Φ x)) = Ψ x
    rw [← sub_eq_zero, ← map_sub]
    have hx : Φ (G (Φ x) - x) = 0 := by
      rw [map_sub, ← LinearMap.comp_apply, hG, LinearMap.id_apply, sub_self]
    exact hker _ hx
  -- Lift arbitrary matrices to the first block. The product rule then descends
  -- to the full matrix algebra.
  let φ := Fintype.linearCombination ℂ fun w : Fin L → Fin d ↦ Kraus.evalWord A (List.ofFn w)
  let ψ := Fintype.linearCombination ℂ fun w : Fin L → Fin d ↦ wordDerivative A B (List.ofFn w)
  have hφ : LinearMap.range φ = ⊤ := by
    rw [Fintype.range_linearCombination]; exact hA
  obtain ⟨g, hg⟩ := φ.exists_rightInverse_of_surjective hφ
  have hg' (X) : φ (g X) = X := by rw [← LinearMap.comp_apply, hg, LinearMap.id_apply]
  have hpair (x y : (Fin L → Fin d) → ℂ) :
      F (φ x * φ y) = ψ x * φ y + φ x * ψ y := by
    have hu (u v : Fin L → Fin d) :
        F (Kraus.evalWord A (List.ofFn u) * Kraus.evalWord A (List.ofFn v)) =
          wordDerivative A B (List.ofFn u) * Kraus.evalWord A (List.ofFn v) +
          Kraus.evalWord A (List.ofFn u) * wordDerivative A B (List.ofFn v) := by
      simpa only [Φ, Ψ, Fintype.linearCombination_apply_single, one_smul, List.ofFn_fin_append,
        Kraus.evalWord_append, wordDerivative_append] using hF₂ (Pi.single (Fin.append u v) 1)
    simp only [φ, ψ, Fintype.linearCombination_apply, Finset.sum_mul, Finset.mul_sum,
      Matrix.smul_mul, Matrix.mul_smul, map_sum, map_smul, hu, smul_add, Finset.sum_add_distrib]
  let δ := ψ ∘ₗ g
  have hδ (w : List (Fin d)) (hw : w.length = L) :
      δ (Kraus.evalWord A w) = wordDerivative A B w := by
    subst L
    have he (x) : δ (φ x) = ψ x := by
      have h₁ := hpair (g (φ x)) (g 1)
      have h₂ := hpair x (g 1)
      rw [hg', hg', Matrix.mul_one, Matrix.mul_one] at h₁
      rw [hg', Matrix.mul_one, Matrix.mul_one] at h₂
      exact add_right_cancel (h₁.symm.trans h₂)
    simpa [φ, ψ, Fintype.linearCombination_apply_single] using he (Pi.single w.get 1)
  have hF (X Y : Matrix (Fin D) (Fin D) ℂ) :
      δ X * Y + X * δ Y = δ (X * Y) + X * Y * δ 1 := by
    have h₁ := hpair (g X) (g Y)
    have h₂ := hpair (g (X * Y)) (g 1)
    rw [hg', hg'] at h₁
    rw [hg', hg', Matrix.mul_one, Matrix.mul_one] at h₂
    exact h₁.symm.trans h₂
  have hnormal : Kraus.IsNormal A := ⟨L, hL, hA⟩
  obtain ⟨c, hc⟩ := hnormal.eq_smul_one_of_commute (S := δ 1) fun i ↦ by
    have h := hF 1 (A i)
    rw [Matrix.one_mul, Matrix.one_mul, add_comm] at h
    exact add_left_cancel h
  obtain ⟨K, hK⟩ := exists_eq_commutator (δ - c • LinearMap.id) fun X Y ↦ by
    have h := hF X Y
    rw [hc, Matrix.mul_smul, Matrix.mul_one] at h
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul]
    rw [eq_sub_of_add_eq h.symm]
    abel
  -- remove the gauge direction
  let C : MPSTensor d D := B - gaugeDirection A K
  have hCL (w : List (Fin d)) (hw : w.length = L) :
      wordDerivative A C w = c • Kraus.evalWord A w := by
    have h := hK (Kraus.evalWord A w)
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hδ w hw] at h
    rw [wordDerivative_sub, wordDerivative_gaugeDirection, ← h, sub_sub_cancel]
  have hC2 (w : List (Fin d)) (hw : w.length = 2 * L) :
      wordDerivative A C w = (2 * c) • Kraus.evalWord A w := by
    rw [← List.take_append_drop L w, wordDerivative_append, hCL _ (by simp; omega),
      hCL _ (by simp; omega), Kraus.evalWord_append, Matrix.smul_mul, Matrix.mul_smul, ← add_smul,
      two_mul]
  have hq := Kraus.isNBlkInjective_of_le hL hA (show L ≤ 2 * L - 1 by omega)
  have hcross (i j : Fin d) (X : Matrix (Fin D) (Fin D) ℂ) : C i * X * A j = A i * X * C j := by
    have hX : X ∈ Kraus.wordSpan A (2 * L - 1) :=
      (show Kraus.wordSpan A _ = ⊤ from hq) ▸ Submodule.mem_top
    induction hX using Submodule.span_induction with
    | zero => simp
    | add X Y _ _ hX hY => simp only [Matrix.mul_add, Matrix.add_mul, hX, hY]
    | smul a X _ hX => simp only [Matrix.mul_smul, Matrix.smul_mul, hX]
    | mem X hX =>
      obtain ⟨q, rfl⟩ := hX
      have h1 : wordDerivative A C (i :: (List.ofFn q ++ [j])) =
          wordDerivative A C ((i :: List.ofFn q) ++ [j]) := rfl
      rw [wordDerivative, hC2 _ (by simp; omega), wordDerivative_append,
        hC2 _ (by simp; omega)] at h1
      simp only [Kraus.evalWord_append, Kraus.evalWord, wordDerivative, Matrix.mul_one,
        Matrix.mul_zero, add_zero, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc] at h1
      rw [add_comm] at h1
      exact add_left_cancel h1
  obtain ⟨e, he⟩ := hnormal.eq_smul_of_cross_mul_eq fun i j ↦ by simpa using hcross i j 1
  have hCe : C = e • A := funext he
  exact ⟨K, e, hCe⟩

/-- Every direction that changes the state up to scale is detected by a local covector
on two injective blocks. It kills the unperturbed matrix product and has nonzero
derivative, with no reference to a boundary condition or a ring length. -/
theorem exists_local_tangent_witness [NeZero D] {A B : MPSTensor d D} {L : ℕ}
    (hL : 0 < L) (hA : Kraus.IsNBlkInjective A L)
    (hB : ∀ (K : Matrix (Fin D) (Fin D) ℂ) (e : ℂ), B ≠ e • A + gaugeDirection A K) :
    ∃ x : (Fin (L + L) → Fin d) → ℂ,
      (∑ w, x w • Kraus.evalWord A (List.ofFn w)) = 0 ∧
      (∑ w, x w • wordDerivative A B (List.ofFn w)) ≠ 0 := by
  by_contra! h
  obtain ⟨K, e, he⟩ := exists_smul_add_gaugeDirection hL hA h
  exact hB K e (sub_eq_iff_eq_add.mp he)

/-- **The directions that do not change the state are the gauge directions.** Let the products of
`L ≥ 1` matrices of `A` span all matrices and let `N ≥ 3L`. Source: CPGSV21, line 657. -/
theorem ker_tangentMap [NeZero D] {A : MPSTensor d D} {L N : ℕ} (hL : 0 < L)
    (hA : Kraus.IsNBlkInjective A L) (hN : 3 * L ≤ N) :
    LinearMap.ker (tangentMap A N) = LinearMap.range (gaugeDirection A) := by
  refine le_antisymm (fun B hB ↦ ?_) ?_
  swap
  · rintro _ ⟨K, rfl⟩
    exact tangentMap_gaugeDirection A K N
  rw [LinearMap.mem_ker] at hB
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show L + L ≤ N by omega)
  have hAm := Kraus.isNBlkInjective_of_le hL hA (show L ≤ m by omega)
  have hker (x : (Fin (L + L) → Fin d) → ℂ)
      (hx : (∑ w, x w • Kraus.evalWord A (List.ofFn w)) = 0) :
      (∑ w, x w • wordDerivative A B (List.ofFn w)) = 0 := by
    refine eq_zero_of_trace_mul_evalWord hAm fun v ↦ ?_
    have h (u : Fin (L + L) → Fin d) :
        (wordDerivative A B (List.ofFn u) * Kraus.evalWord A (List.ofFn v)).trace =
          -(Kraus.evalWord A (List.ofFn u) * wordDerivative A B (List.ofFn v)).trace := by
      have h0 := congrFun hB (Fin.append u v)
      rw [tangentMap_apply, List.ofFn_fin_append, wordDerivative_append, Matrix.trace_add] at h0
      exact eq_neg_of_add_eq_zero_left h0
    have h1 : ((∑ w, x w • wordDerivative A B (List.ofFn w)) *
          Kraus.evalWord A (List.ofFn v)).trace =
        -((∑ w, x w • Kraus.evalWord A (List.ofFn w)) *
          wordDerivative A B (List.ofFn v)).trace := by
      simp only [Finset.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul, h,
        smul_neg, Finset.sum_neg_distrib]
    rw [h1, hx, Matrix.zero_mul, Matrix.trace_zero, neg_zero]
  obtain ⟨K, e, hCe⟩ := exists_smul_add_gaugeDirection hL hA hker
  have hC : tangentMap A (L + L + m) (B - gaugeDirection A K) = 0 := by
    rw [map_sub, hB, tangentMap_gaugeDirection, sub_zero]
  have he0 : e = 0 := by
    by_contra he0
    have hAN := Kraus.isNBlkInjective_of_le hL hA (show L ≤ L + L + m by omega)
    refine one_ne_zero (eq_zero_of_trace_mul_evalWord hAN (M := 1) fun w ↦ ?_)
    rw [hCe, map_smul, tangentMap_self, smul_smul, smul_eq_zero] at hC
    have h := congrFun (hC.resolve_left (mul_ne_zero he0 (Nat.cast_ne_zero.mpr (by omega)))) w
    rw [Matrix.one_mul]
    exact h
  refine ⟨K, ?_⟩
  rw [he0, zero_smul] at hCe
  exact (sub_eq_zero.mp hCe).symm

/-- **The dimension of the tangent space.** Let the products of `L ≥ 1` matrices of `A` span all
matrices and let `N ≥ 3L`. The derivatives of the periodic state on `N` sites span a space of
dimension `(d - 1) D² + 1`. Source: CPGSV21, line 651, with the count of the gauge directions
corrected. -/
theorem finrank_range_tangentMap [NeZero D] {A : MPSTensor d D} {L N : ℕ} (hL : 0 < L)
    (hA : Kraus.IsNBlkInjective A L) (hN : 3 * L ≤ N) :
    Module.finrank ℂ (LinearMap.range (tangentMap A N)) = (d - 1) * D ^ 2 + 1 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (tangentMap A N)
  have h2 := LinearMap.finrank_range_add_finrank_ker (gaugeDirection A)
  have h3 : LinearMap.ker (gaugeDirection A) = Submodule.span ℂ {1} := by
    ext K
    rw [Submodule.mem_span_singleton, LinearMap.mem_ker]
    constructor
    · intro hK
      obtain ⟨c, hc⟩ := Kraus.IsNormal.eq_smul_one_of_commute (S := K) ⟨L, hL, hA⟩
        fun i ↦ sub_eq_zero.mp (congrFun hK i)
      exact ⟨c, hc.symm⟩
    · rintro ⟨c, rfl⟩
      funext i
      simp [gaugeDirection]
  rw [h3, finrank_span_singleton one_ne_zero, Module.finrank_matrix] at h2
  rw [ker_tangentMap hL hA hN, Module.finrank_pi_fintype] at h1
  simp only [Module.finrank_matrix, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, Module.finrank_self, mul_one] at h1 h2
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have h4 := eq_zero_of_trace_mul_evalWord hA (M := 1) fun w ↦ (w ⟨0, hL⟩).elim0
      exact absurd h4 one_ne_zero
    · exact hd
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [Nat.add_sub_cancel, pow_two]
  change _ = (k + 1) * (D * D) at h1
  rw [add_mul, one_mul] at h1
  omega

end MPSTensor
