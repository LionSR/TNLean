/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Topology.Instances.Matrix
public import QICLean.Algebra.Matrix.MatrixReindex
public import TNLean.MPS.FundamentalTheorem.Arbitrary.ArbitraryTensor
import TNLean.MPS.FundamentalTheorem.Arbitrary.Basic
import QICLean.Algebra.Combinatorics.FinSum

/-!
# Same states and common limits of gauge transformations

Conjugating a block upper triangular tensor by `diag(t^{-κ_1}, …, t^{-κ_r})`, with increasing
exponents, multiplies the block `(j, k)` by `t^{κ_k - κ_j}`, which tends to zero above the diagonal
as `t → 0⁺`. A tensor with a reduction onto `(C_s)` is therefore a gauge transform away from
tensors converging to `⨁_s C_s ⊕ 0`. Two tensors, padded by zero blocks to a common bond dimension,
generate the same states exactly when suitable gauge transforms of them have a common limit.

## Main results

* `MPSTensor.MultiBlockCompression.exists_isUnit_and_tendsto_conj`: the limit `⨁_s C_s ⊕ 0`.
* `MPSTensor.sameMPV₂Pos_iff_exists_tendsto_conj`: same states and common limits.
-/

@[expose] public section

open MPTensor

open scoped Matrix Topology
open Filter

namespace MPSTensor

variable {α : Type*} {DB DB' : ℕ}

/-! ### Word traces under conjugation, limits and zero padding -/

/-- Conjugation by an invertible matrix commutes with word evaluation. -/
private theorem evalWord_conj {n : ℕ} (A : α → Matrix (Fin n) (Fin n) ℂ)
    {G : Matrix (Fin n) (Fin n) ℂ} (hG : IsUnit G) (w : List (α)) :
    Kraus.evalWord (fun i => G * A i * G⁻¹) w = G * Kraus.evalWord A w * G⁻¹ := by
  have hdet := (Matrix.isUnit_iff_isUnit_det G).1 hG
  induction w with
  | nil => simp [Kraus.evalWord, Matrix.mul_nonsing_inv _ hdet]
  | cons i w ih =>
    simp only [Kraus.evalWord, ih]
    calc G * A i * G⁻¹ * (G * Kraus.evalWord A w * G⁻¹)
        = G * A i * (G⁻¹ * G) * Kraus.evalWord A w * G⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = G * (A i * Kraus.evalWord A w) * G⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one, Matrix.mul_assoc G]

/-- Word evaluation is continuous in the letters: letterwise limits give limits of words. -/
private theorem tendsto_evalWord {n : ℕ} {F : ℝ → α → Matrix (Fin n) (Fin n) ℂ}
    {L : α → Matrix (Fin n) (Fin n) ℂ} {l : Filter ℝ}
    (h : ∀ i, Tendsto (fun t => F t i) l (𝓝 (L i)))
    (w : List (α)) :
    Tendsto (fun t => Kraus.evalWord (F t) w) l (𝓝 (Kraus.evalWord L w)) := by
  induction w with
  | nil => simpa [Kraus.evalWord] using tendsto_const_nhds
  | cons i w ih => simpa [Kraus.evalWord] using (h i).mul ih

/-- **Traces survive a limit of conjugates**: if `G(t) A^i G(t)⁻¹ → L^i` as `t → 0⁺`
with `G(t)` invertible for `t > 0`, then `tr L^w = tr A^w` for every word. -/
private theorem trace_evalWord_eq_of_tendsto_conj {n : ℕ} (A L : α → Matrix (Fin n) (Fin n) ℂ)
    (G : ℝ → Matrix (Fin n) (Fin n) ℂ) (hG : ∀ t : ℝ, 0 < t → IsUnit (G t))
    (h : ∀ i, Tendsto (fun t => G t * A i * (G t)⁻¹) (𝓝[>] 0) (𝓝 (L i))) (w : List (α)) :
    Matrix.trace (Kraus.evalWord L w) = Matrix.trace (Kraus.evalWord A w) := by
  have hw := (continuous_id.matrix_trace.tendsto _).comp (tendsto_evalWord h w)
  refine tendsto_nhds_unique hw (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Function.comp_apply, id]
  rw [evalWord_conj A (hG t ht) w, Matrix.trace_mul_cycle,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (hG t ht)), Matrix.one_mul]

/-- Zero padding commutes with nonempty words. -/
private theorem evalWord_zeroPad {n : ℕ} (B : MPTensor α (Fin DB)) (hn : DB ≤ n) {w : List (α)}
    (hw : w ≠ []) :
    Kraus.evalWord (fun i => Matrix.zeroPad n (B i)) w = Matrix.zeroPad n (Kraus.evalWord B w) := by
  induction w with
  | nil => exact absurd rfl hw
  | cons i w ih =>
    rcases eq_or_ne w [] with rfl | hw'
    · simp [Kraus.evalWord]
    · rw [Kraus.evalWord, ih hw', Kraus.evalWord, Matrix.zeroPad_mul _ _ hn]

/-- Zero padding preserves the trace of a square matrix. -/
private theorem trace_zeroPad {n : ℕ} (X : Matrix (Fin DB) (Fin DB) ℂ) (hn : DB ≤ n) :
    Matrix.trace (Matrix.zeroPad n X) = Matrix.trace X := by
  simp only [Matrix.trace, Matrix.diag]
  rw [Fin.sum_castLE_extend_zero (fun j => X j j) hn]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a.val < DB <;> simp [Matrix.zeroPad, ha]

/-! ### The limit of one tensor -/

/-- **Scaling a block upper triangular matrix**: with `Δ(t)` the diagonal matrix with
entry `t^{-κ(k)}` on the block `k`, conjugation `Δ(t) N Δ(t)⁻¹` multiplies the entry of the blocks
`(k, l)` by `t^{κ(l) - κ(k)}`; for a block upper triangular `N` and an injective order `κ` it tends
to the block diagonal part of `N` as `t → 0⁺`. -/
private theorem tendsto_diagonal_mul_mul_diagonal {K : Type*} [Fintype K] [DecidableEq K]
    {sz : K → ℕ} (κ : K → ℕ) (hκ : Function.Injective κ)
    (N : Matrix (Σ k, Fin (sz k)) (Σ k, Fin (sz k)) ℂ)
    (hN : ∀ x y : Σ k, Fin (sz k), κ y.1 < κ x.1 → N x y = 0) :
    Tendsto (fun t : ℝ => Matrix.diagonal (fun x : Σ k, Fin (sz k) => ((t : ℂ)⁻¹) ^ κ x.1) * N *
        Matrix.diagonal (fun x : Σ k, Fin (sz k) => (t : ℂ) ^ κ x.1)) (𝓝[>] 0)
      (𝓝 (Matrix.blockDiagonal' N.blockDiag')) := by
  refine tendsto_pi_nhds.2 fun x => tendsto_pi_nhds.2 fun y => ?_
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
  rcases lt_trichotomy (κ x.1) (κ y.1) with hlt | heq | hgt
  · have hne : x.1 ≠ y.1 := fun h => hlt.ne (congrArg κ h)
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
    have hlim : Tendsto (fun t : ℝ => (t : ℂ) ^ (k + 1) * N x y) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous fun t : ℝ => (t : ℂ) ^ (k + 1) * N x y :=
        (Complex.continuous_ofReal.pow _).mul continuous_const
      simpa using tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)
    have hx : x = ⟨x.1, x.2⟩ := rfl
    have hy : y = ⟨y.1, y.2⟩ := rfl
    rw [hx, hy, Matrix.blockDiagonal'_apply_ne _ _ _ hne]
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt ht)
    rw [hk, pow_add, inv_pow]
    field_simp
    ring
  · have hxy : x.1 = y.1 := hκ heq
    obtain ⟨k, i⟩ := x
    obtain ⟨k', j⟩ := y
    simp only at hxy
    subst hxy
    rw [Matrix.blockDiagonal'_apply_eq, Matrix.blockDiag'_apply]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt ht)
    rw [inv_pow]
    field_simp
  · have hne : x.1 ≠ y.1 := fun h => hgt.ne' (congrArg κ h)
    have hx : x = ⟨x.1, x.2⟩ := rfl
    have hy : y = ⟨y.1, y.2⟩ := rfl
    rw [hN x y hgt, hx, hy, Matrix.blockDiagonal'_apply_ne _ _ _ hne]
    simp

/-- The number of coordinates of the block space. -/
theorem card_blockSpace {ι : Type*} {D : ι → ℕ} (S : Finset ι) (z : ℕ) :
    Fintype.card (BlockSpace D S z) = ∑ s ∈ S, D s + z := by
  rw [Fintype.card_sigma, Fintype.sum_sum_type]
  simp only [slotSize, Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_one]
  rw [Finset.sum_coe_sort S D]

/-- **The block diagonal limit.** If `B` has a reduction onto `(C_s)` with `z` zero blocks, then in
any order `e` of the coordinates of `⨁_s C_s ⊕ 0` there are matrices `G(t)`, invertible for `t > 0`,
such that `G(t) B^i G(t)⁻¹` tends to `⨁_s C_s^i ⊕ 0` as `t → 0⁺`, for every letter `i`. -/
theorem MultiBlockCompression.exists_isUnit_and_tendsto_conj {ι : Type*} [DecidableEq ι]
    {D : ι → ℕ} {S : Finset ι} {C : ∀ s, MPTensor α (Fin (D s))} {B : MPTensor α (Fin DB)}
    (P : MultiBlockCompression B S C) {z : ℕ} (hz : P.z = z) (e : BlockSpace D S z ≃ Fin DB) :
    ∃ G : ℝ → Matrix (Fin DB) (Fin DB) ℂ, (∀ t : ℝ, 0 < t → IsUnit (G t)) ∧
      ∀ i, Tendsto (fun t => G t * B i * (G t)⁻¹) (𝓝[>] 0)
        (𝓝 (Matrix.reindex e e (Matrix.blockDiagonal' (blockOf D C i)))) := by
  subst hz
  let κ : BlockIndex S P.z → ℕ := fun b => P.ord b
  have hκ : Function.Injective κ := Fin.val_injective.comp P.ord.injective
  let Δ (t : ℝ) := Matrix.diagonal fun x : BlockSpace D S P.z => ((t : ℂ)⁻¹) ^ κ x.1
  let Δ' (t : ℝ) := Matrix.diagonal fun x : BlockSpace D S P.z => (t : ℂ) ^ κ x.1
  let G (t : ℝ) := (Δ t * gaugeMatrix P.gauge).submatrix e.symm id
  let G' (t : ℝ) := (gaugeMatrixInv P.gauge * Δ' t).submatrix id e.symm
  have hG (t : ℝ) (ht : 0 < t) : G t * G' t = 1 := by
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
    rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.mul_assoc,
      ← Matrix.mul_assoc (gaugeMatrix _), gaugeMatrix_mul_gaugeMatrixInv, Matrix.one_mul]
    have hΔ : Δ t * Δ' t = 1 := by
      simp only [Δ, Δ', Matrix.diagonal_mul_diagonal, ← mul_pow, inv_mul_cancel₀ ht0, one_pow,
        Matrix.diagonal_one]
    rw [hΔ, Matrix.submatrix_one_equiv]
  refine ⟨G, fun t ht => (Matrix.isUnit_iff_isUnit_det _).2
    (Matrix.isUnit_det_of_right_inverse (hG t ht)), fun i => ?_⟩
  have hdiag : (conjMatrix P.gauge (B i)).blockDiag' = blockOf D C i :=
    funext (Sum.rec (P.matched i) (P.unmatched i))
  have hlim := ((continuous_id.matrix_submatrix e.symm e.symm).tendsto _).comp
    (tendsto_diagonal_mul_mul_diagonal κ hκ (conjMatrix P.gauge (B i))
      fun x y hxy => P.triangular i (Fin.lt_def.2 hxy))
  rw [hdiag] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Matrix.inv_eq_right_inv (hG t ht)]
  change (Δ t * conjMatrix P.gauge (B i) * Δ' t).submatrix e.symm e.symm = _
  rw [conjMatrix_eq_gaugeMatrix_mul,
    show Δ t * (gaugeMatrix P.gauge * B i * gaugeMatrixInv P.gauge) * Δ' t =
      Δ t * gaugeMatrix P.gauge * B i * (gaugeMatrixInv P.gauge * Δ' t) by
        simp only [Matrix.mul_assoc]]
  rfl

/-! ### Two tensors -/

/-- **Same states and common limits.** Let `B̂` and `B̂'` be `B` and `B'` padded by zero blocks to
any bond dimension `n ≥ D_B, D_{B'}`. Then `B` and `B'` generate the same states at every positive
length if and only if there are a tensor `L` and matrices `G(t)`, `G'(t)`, invertible for `t > 0`,
with `G(t) B̂^i G(t)⁻¹ → L^i` and `G'(t) B̂'^i G'(t)⁻¹ → L^i` as `t → 0⁺`, for every letter `i`. -/
theorem sameMPV₂Pos_iff_exists_tendsto_conj [Finite α] {B : MPTensor α (Fin DB)}
    {B' : MPTensor α (Fin DB')} {n : ℕ} (hn : DB ≤ n) (hn' : DB' ≤ n) :
    SameMPV₂Pos B B' ↔ ∃ (L : MPTensor α (Fin n)) (G G' : ℝ → Matrix (Fin n) (Fin n) ℂ),
      (∀ t : ℝ, 0 < t → IsUnit (G t)) ∧ (∀ t : ℝ, 0 < t → IsUnit (G' t)) ∧
        ∀ i, Tendsto (fun t => G t * Matrix.zeroPad n (B i) * (G t)⁻¹) (𝓝[>] 0) (𝓝 (L i)) ∧
          Tendsto (fun t => G' t * Matrix.zeroPad n (B' i) * (G' t)⁻¹) (𝓝[>] 0) (𝓝 (L i)) := by
  have hpad {D : ℕ} (A : MPTensor α (Fin D)) (hD : D ≤ n) (w : List α) (hw : w ≠ []) :
      (Kraus.evalWord (fun i => Matrix.zeroPad n (A i)) w).trace = (Kraus.evalWord A w).trace := by
    rw [evalWord_zeroPad A hD hw, trace_zeroPad _ hD]
  rw [sameMPV₂Pos_iff_forall_trace_evalWord_eq]
  constructor
  · intro h
    obtain ⟨r, D, C, -, ⟨P⟩, ⟨Q⟩⟩ := sameMPV₂Pos_iff_exists_multiBlockCompression.1
      (sameMPV₂Pos_iff_forall_trace_evalWord_eq.2 fun w hw =>
        ((hpad B hn w hw).trans (h w hw)).trans (hpad B' hn' w hw).symm)
    have hz : Q.z = P.z := by
      have := P.dim_eq
      have := Q.dim_eq
      omega
    let e : BlockSpace D Finset.univ P.z ≃ Fin n :=
      Fintype.equivFinOfCardEq ((card_blockSpace _ _).trans P.dim_eq.symm)
    obtain ⟨G, hG, h1⟩ := P.exists_isUnit_and_tendsto_conj rfl e
    obtain ⟨G', hG', h2⟩ := Q.exists_isUnit_and_tendsto_conj hz e
    exact ⟨_, G, G', hG, hG', fun i => ⟨h1 i, h2 i⟩⟩
  · rintro ⟨L, G, G', hG, hG', h⟩ w hw
    rw [← hpad B hn w hw, ← hpad B' hn' w hw,
      ← trace_evalWord_eq_of_tendsto_conj _ L G hG (fun i => (h i).1) w,
      trace_evalWord_eq_of_tendsto_conj _ L G' hG' (fun i => (h i).2) w]

end MPSTensor
