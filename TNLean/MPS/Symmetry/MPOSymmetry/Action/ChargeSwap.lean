/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Action.BoundaryLevelCount
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# A charge insertion between two copies of a chain

For one fusion channel, exchange the interior and exterior indices of
the two copies, keeping the buffer between them fixed. The resulting
contraction involves only the density matrices on the buffers.

If the output densities intertwine the channel maps up to known
weights, summing over a frame of channels reads the input purity
exactly. This gives a lower bound on the number of levels needed to
hold a fixed amount of weight at either buffer. The argument does not
bound the dimension of the interior or of the two exterior spaces.
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped InnerProductSpace ComplexConjugate Kronecker

namespace MPOTensor.ChargeSwap

variable {I J A B H K : Type*} [Fintype I] [Fintype J] [Fintype A] [Fintype B]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The input has an interior index, a buffer index and an exterior
vector. Keep only the buffer index. -/
def density (x : I → A → H) : Matrix A A ℂ :=
  Matrix.of fun a a' ↦ ∑ i, ⟪x i a', x i a⟫_ℂ

omit [Fintype A] in
theorem density_hermitian (x : I → A → H) : (density x)ᴴ = density x := by
  ext a b
  simp [density, inner_conj_symm]

/-- The map `F` occurs in one copy and its adjoint in the other.
The two multiplicity indices have been exchanged both inside and
outside, leaving the two exterior Hilbert space pairings. -/
def experiment (x : I → A → H) (y : J → B → K) (F : Matrix B A ℂ) : ℂ :=
  ∑ b', ∑ a', ∑ a, ∑ i, ∑ b, ∑ j,
    F b a * conj (F b' a') * (⟪x i a', x i a⟫_ℂ * ⟪y j b, y j b'⟫_ℂ)

/-- Formula for a closed swap in buffer coordinates. -/
def signal (ρ : Matrix A A ℂ) (σ : Matrix B B ℂ) (F : Matrix B A ℂ) : ℂ :=
  (σ * F * ρ * Fᴴ).trace

theorem experiment_eq (x : I → A → H) (y : J → B → K) (F : Matrix B A ℂ) :
    experiment x y F = signal (density x) (density y) F := by
  unfold experiment signal
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply,
    Complex.star_def, density, of_apply, Finset.sum_mul, Finset.mul_sum]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro a' _
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro i _
  exact sum_congr rfl fun b' _ ↦ sum_congr rfl fun j _ ↦ by ring

variable {U : Type*} [Fintype U]

/-- An input density passes through the channels up to weights `w`.
Summing the corresponding swap signals recovers its purity. -/
theorem weighted_sum [DecidableEq A] (ρ : Matrix A A ℂ) (hρ : ρᴴ = ρ)
    {B : U → Type*} [∀ u, Fintype (B u)] (σ : ∀ u, Matrix (B u) (B u) ℂ)
    (F : ∀ u, Matrix (B u) A ℂ) (w : U → ℝ)
    (frame : ∑ u, (F u)ᴴ * F u = 1)
    (transport : ∀ u, F u * ρ = (w u : ℂ) • (σ u * F u)) :
    ∑ u, w u * (signal ρ (σ u) (F u)).re = ∑ a, ∑ b, ‖ρ a b‖ ^ 2 := by
  have eq (u) : (w u : ℂ) * signal ρ (σ u) (F u) =
      ((F u)ᴴ * F u * (ρ * ρ)).trace := by
    unfold signal
    rw [← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.smul_mul, ← Matrix.smul_mul,
      ← transport, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc]
  have h := congrArg Complex.re (Finset.sum_congr (s₁ := univ) rfl fun u _ ↦ eq u)
  rw [← Matrix.trace_sum, ← Finset.sum_mul, frame, Matrix.one_mul,
    Complex.re_sum] at h
  simp only [Complex.re_ofReal_mul] at h
  rw [h]
  conv_lhs => enter [1, 1, 2]; rw [← hρ]
  simp [Matrix.trace, Matrix.mul_apply, Complex.re_sum, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, -Complex.ofReal_pow]

private lemma restrict_sq {U : Type*} [Fintype U]
    (ρ : Matrix A A ℂ) (j : U ↪ A) :
    ∑ i, ∑ k, ‖ρ (j i) (j k)‖ ^ 2 ≤ ∑ a, ∑ b, ‖ρ a b‖ ^ 2 := by
  classical
  have small (f : A → ℝ) (hf : ∀ i, 0 ≤ f i) :
      ∑ i, f (j i) ≤ ∑ a, f a := by
    rw [← Finset.sum_map]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun a _ _ ↦ hf a)
  exact (sum_le_sum fun i _ ↦ small (fun b ↦ ‖ρ (j i) b‖ ^ 2) (fun _ ↦ sq_nonneg _)).trans
    (small (fun a ↦ ∑ b, ‖ρ a b‖ ^ 2) fun a ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma product_sq (V : Matrix I I ℂ) (W : Matrix J J ℂ) (c : ℝ) :
    (∑ i, ∑ j, ‖((c : ℂ) • (V ⊗ₖ W)) i j‖ ^ 2) =
       c ^ 2 * (∑ i, ∑ j, ‖V i j‖ ^ 2) * (∑ i, ∑ j, ‖W i j‖ ^ 2) := by
  simp only [Fintype.sum_prod_type, Matrix.smul_apply, Matrix.kronecker_apply,
    smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [mul_assoc]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

/-- If one diagonal block contains two buffer densities, their product
purity bounds the full sum of signals from below. The embedding may
select just one simple summand and one fusion path. -/
theorem purity_le [DecidableEq A] (ρ : Matrix A A ℂ) (hρ : ρᴴ = ρ)
    {B : U → Type*} [∀ u, Fintype (B u)] (σ : ∀ u, Matrix (B u) (B u) ℂ)
    (F : ∀ u, Matrix (B u) A ℂ) (w : U → ℝ)
    (frame : ∑ u, (F u)ᴴ * F u = 1)
    (transport : ∀ u, F u * ρ = (w u : ℂ) • (σ u * F u))
    (L : Matrix I I ℂ) (R : Matrix J J ℂ)
    (j : (I × J) ↪ A) (c : ℝ)
    (block : ρ.submatrix j j = (c : ℂ) • (L ⊗ₖ R)) :
    c ^ 2 * (∑ i, ∑ k, ‖L i k‖ ^ 2) * (∑ i, ∑ k, ‖R i k‖ ^ 2) ≤
      ∑ u, w u * (signal ρ (σ u) (F u)).re := by
  rw [weighted_sum ρ hρ σ F w frame transport, ← product_sq, ← block]
  exact restrict_sq ρ j

/-- The product of the sizes of two energy windows times the total
signal controls the squared probability they can hold. In an application
the columns of the two amplitudes are indexed by energy eigenvectors. -/
theorem window_weight [DecidableEq A] (ρ : Matrix A A ℂ) (hρ : ρᴴ = ρ)
    {B : U → Type*} [∀ u, Fintype (B u)] (σ : ∀ u, Matrix (B u) (B u) ℂ)
    (F : ∀ u, Matrix (B u) A ℂ) (w : U → ℝ)
    (frame : ∑ u, (F u)ᴴ * F u = 1)
    (transport : ∀ u, F u * ρ = (w u : ℂ) • (σ u * F u))
    {D E : Type*} [Fintype D] [Fintype E] (V : Matrix I D ℂ) (W : Matrix J E ℂ)
    (j : (I × J) ↪ A) (c : ℝ)
    (block : ρ.submatrix j j = (c : ℂ) • ((V * Vᴴ) ⊗ₖ (W * Wᴴ)))
    (s : Finset D) (t : Finset E) :
    (c * (∑ i, ∑ k ∈ s, ‖V i k‖ ^ 2) * (∑ i, ∑ k ∈ t, ‖W i k‖ ^ 2)) ^ 2 ≤
      (s.card : ℝ) * t.card * ∑ u, w u * (signal ρ (σ u) (F u)).re := by
  rw [mul_pow, mul_pow]
  have h := purity_le ρ hρ σ F w frame transport _ _ j c block
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity :
    (0 : ℝ) ≤ (s.card : ℝ) * t.card))
  have hv := BoundaryLevelCount.low_weight_sq V s
  have hw := BoundaryLevelCount.low_weight_sq W t
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hv (sq_nonneg c))
    hw (sq_nonneg _) (mul_nonneg (sq_nonneg c) ((sq_nonneg _).trans hv)))
  exact le_of_eq (by ring)

/-- Quantitative form. The two buffers have at most `M` levels of
interest each, and the weighted signals are bounded by `W * exp (-t)`. -/
theorem count_lower {p W t M : ℝ} {s k : ℕ} {x : ℝ}
    (hW : 0 ≤ W) (hs : (s : ℝ) ≤ M) (hk : (k : ℝ) ≤ M)
    (weight : p ^ 2 ≤ (s : ℝ) * k * x)
    (bound : x ≤ W * Real.exp (-t)) :
    p ^ 2 * Real.exp t ≤ M ^ 2 * W := by
  have m : 0 ≤ M := le_trans (Nat.cast_nonneg _) hs
  have step := weight.trans (mul_le_mul_of_nonneg_left bound
    (show 0 ≤ (s : ℝ) * k by positivity))
  have main : p ^ 2 * Real.exp t ≤ (s : ℝ) * k * W := by
    rw [Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)] at step
    exact step
  rw [sq M]
  exact main.trans (mul_le_mul_of_nonneg_right (mul_le_mul hs hk (Nat.cast_nonneg _) m)
    hW)

end MPOTensor.ChargeSwap
