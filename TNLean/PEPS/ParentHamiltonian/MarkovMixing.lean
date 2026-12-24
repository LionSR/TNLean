/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TNLean.PEPS.ParentHamiltonian.DetailedBalance

/-!
# Mixing times of reversible Markov chains with a spectral gap

Ge, Molnár and Cirac, [arXiv:1508.00570v2](https://arxiv.org/pdf/1508.00570), compare their
algorithm with Monte Carlo algorithms for the Gibbs distribution of a classical Hamiltonian `H`:
"the currently best upper bound to its computational time is `T = O(N²/Δ_stoch)`", for which they
cite Levin, Peres and Wilmer, *Markov Chains and Mixing Times* (the bound of the mixing time by
the relaxation time, Theorem 12.3 there).

The convention is that `S i j` is the rate from `j` to `i`, and `P i j` the probability of a step
from `j` to `i`. The proof diagonalizes the Hermitian matrix `G = -e^{βH/2} S e^{-βH/2}`.

**Local fix (eigenvalues near `-1`):** The gap of the generator `N (P - 1)` does not control the
eigenvalues of `P` near `-1`. The bounds in discrete time therefore assume that the eigenvalues of
`P` are at least `-(1 - Δ/N)`, which holds for lazy chains. The source does not state this
hypothesis; see `docs/paper-gaps/gmc15_preparation_resources.tex`.

## Main results

* `MarkovGenerator.HasSpectralGap` — a spectral gap of the generator.
* `MarkovGenerator.gap_hamiltonian` — the gap of `G`.
* `MarkovGenerator.distance_exp_le`, `MarkovGenerator.distance_pow_le` — the distance to the Gibbs
  distribution in continuous and in discrete time.
* `MarkovGenerator.distance_exp_le_of_le_time`, `MarkovGenerator.distance_pow_le_of_le_time` — for
  `N` sites the mixing times are `O(N/Δ)` and `O(N²/Δ)`.
-/

@[expose] public section

open Matrix NormedSpace
open scoped InnerProductSpace

noncomputable section

namespace TNLean.PEPS.MarkovGenerator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The generator `S` has the spectral gap `Δ`: `0` is a simple eigenvalue of `-S`, and all other
eigenvalues of `-S` are at least `Δ`. -/
structure HasSpectralGap (S : Matrix n n ℝ) (Δ : ℝ) : Prop where
  simple : ∀ x y : n → ℝ, x ≠ 0 → S *ᵥ x = 0 → S *ᵥ y = 0 → ∃ c : ℝ, y = c • x
  gap : ∀ (μ : ℝ) (x : n → ℝ), x ≠ 0 → (-S) *ᵥ x = μ • x → μ ≠ 0 → Δ ≤ μ

/-! ### Hermitian matrices with a one-dimensional kernel -/

section Spectral

variable {G : Matrix n n ℝ} {g : n → ℝ}

omit [DecidableEq n] in
private theorem sum_sq_le (hG : G.IsHermitian) (hg : G *ᵥ g = 0) {r : ℝ} {x y : n → ℝ}
    (hr : 0 ≤ r)
    (h0 : ∀ u, G *ᵥ u = 0 → u ⬝ᵥ y = 0)
    (h1 : ∀ (μ : ℝ) u, u ≠ 0 → μ ≠ 0 → G *ᵥ u = μ • u → u ⬝ᵥ g = 0 → |u ⬝ᵥ y| ≤ r * |u ⬝ᵥ x|) :
    ∑ i, y i ^ 2 ≤ r ^ 2 * ∑ i, x i ^ 2 := by
  classical
  let b := hG.eigenvectorBasis
  have hsum : ∀ z : n → ℝ, ∑ i, z i ^ 2 = ∑ i, ((b i).ofLp ⬝ᵥ z) ^ 2 := fun z ↦ by
    have h2 := b.sum_sq_norm_inner_right (WithLp.toLp 2 z)
    rw [EuclideanSpace.norm_sq_eq] at h2
    simp only [Real.norm_eq_abs, sq_abs, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      at h2
    rw [← h2]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [dotProduct_comm]
  rw [hsum y, hsum x, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hb : G *ᵥ (b i).ofLp = hG.eigenvalues i • (b i).ofLp := hG.mulVec_eigenvectorBasis i
  rw [← mul_pow, ← sq_abs ((b i).ofLp ⬝ᵥ y), ← sq_abs (r * _), abs_mul, abs_of_nonneg hr]
  by_cases hi : hG.eigenvalues i = 0
  · rw [h0 _ (by rw [hb, hi, zero_smul]), abs_zero]
    exact pow_le_pow_left₀ le_rfl (mul_nonneg hr (abs_nonneg _)) 2
  · have hb0 : (b i).ofLp ≠ 0 := fun h ↦ by
      have := b.orthonormal.norm_eq_one i
      rw [show b i = 0 from WithLp.ofLp_injective 2 h, norm_zero] at this
      exact zero_ne_one this
    refine pow_le_pow_left₀ (abs_nonneg _) (h1 (hG.eigenvalues i) (b i).ofLp hb0 hi hb ?_) 2
    have h3 : hG.eigenvalues i * ((b i).ofLp ⬝ᵥ g) = 0 := by
      rw [← smul_eq_mul, ← smul_dotProduct, ← hb, dotProduct_comm, dotProduct_mulVec,
        ← mulVec_transpose, show Gᵀ = G from hG, hg, zero_dotProduct]
    exact (mul_eq_zero.mp h3).resolve_left hi

omit [DecidableEq n] in
private theorem dotProduct_mulVec_of_eigen {F : Matrix n n ℝ} (hF : F.IsHermitian) {u : n → ℝ}
    {c : ℝ} (hu : F *ᵥ u = c • u) (x : n → ℝ) : u ⬝ᵥ (F *ᵥ x) = c * (u ⬝ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, show Fᵀ = F from hF, hu, smul_dotProduct, smul_eq_mul]

open scoped Matrix.Norms.L2Operator in
private theorem exp_mulVec_of_eigen (X : Matrix n n ℝ) {w : n → ℝ} {c : ℝ} (h : X *ᵥ w = c • w) :
    exp X *ᵥ w = Real.exp c • w := by
  have hpow : ∀ k : ℕ, (X ^ k) *ᵥ w = c ^ k • w := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
  let L : Matrix n n ℝ →L[ℝ] (n → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M *ᵥ w
      map_add' := fun M N ↦ add_mulVec M N w
      map_smul' := fun c M ↦ smul_mulVec c M w }
  have hL : ∀ M : Matrix n n ℝ, L M = M *ᵥ w := fun _ ↦ rfl
  have h1 := (exp_series_hasSum_exp' (𝕂 := ℝ) X).mapL L
  have h2 := (exp_series_hasSum_exp' (𝕂 := ℝ) c).smul_const w
  rw [Real.exp_eq_exp_ℝ, ← hL]
  refine h1.unique (h2.congr_fun fun k ↦ ?_)
  rw [map_smul, hL, hpow, smul_smul, smul_eq_mul]

end Spectral

/-! ### The gap of the parent Hamiltonian -/

section Chain

variable {β : ℝ} {H : n → ℝ} {S : Matrix n n ℝ} {Δ : ℝ}

omit [Fintype n] [DecidableEq n] in
theorem groundVector_pos (i : n) : 0 < groundVector β H i := Real.exp_pos _

/-- `S (e^{-βH/2} x) = -e^{-βH/2} G x`. -/
theorem mulVec_groundVector_mul (x : n → ℝ) :
    S *ᵥ (groundVector β H * x) = -(groundVector β H * (hamiltonian β H S *ᵥ x)) := by
  funext i
  simp only [mulVec, dotProduct, Pi.mul_apply, Pi.neg_apply, Finset.mul_sum,
    ← Finset.sum_neg_distrib, hamiltonian_apply, groundVector]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : Real.exp (-(β / 2 * H i)) * Real.exp (β / 2 * H i) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linear_combination (-(S i j * Real.exp (-(β / 2 * H j)) * x j)) * h1

omit [Fintype n] [DecidableEq n] in
private theorem mul_ne_zero_of_ne {x : n → ℝ} (hx : x ≠ 0) : groundVector β H * x ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact Function.ne_iff.mpr ⟨i, mul_ne_zero (groundVector_pos i).ne' hi⟩

omit [Fintype n] [DecidableEq n] in
private theorem mul_injective {x y : n → ℝ} (h : groundVector β H * x = groundVector β H * y) :
    x = y :=
  funext fun i ↦ mul_left_cancel₀ (groundVector_pos (β := β) (H := H) i).ne' (congrFun h i)

/-- **The gap of the parent Hamiltonian** is the gap of the generator: the kernel of `G` is spanned
by `e^{-βH/2} |+⟩^{⊗N}`, and the other eigenvalues of `G` are at least `Δ`. -/
theorem gap_hamiltonian (hgap : HasSpectralGap S Δ) (h : DetailedBalance β H S)
    (h0 : ∀ j, ∑ i, S i j = 0) :
    (∀ x, hamiltonian β H S *ᵥ x = 0 → ∃ c : ℝ, x = c • groundVector β H) ∧
      ∀ (μ : ℝ) (x : n → ℝ), x ≠ 0 → hamiltonian β H S *ᵥ x = μ • x → μ ≠ 0 → Δ ≤ μ := by
  constructor
  · intro x hx
    by_cases hg : groundVector β H = 0
    · refine ⟨0, funext fun i ↦ absurd (congrFun hg i) (groundVector_pos i).ne'⟩
    obtain ⟨c, hc⟩ := hgap.simple _ (groundVector β H * x) (mul_ne_zero_of_ne hg)
      (by rw [mulVec_groundVector_mul, hamiltonian_mulVec_groundVector h h0, mul_zero, neg_zero])
      (by rw [mulVec_groundVector_mul, hx, mul_zero, neg_zero])
    exact ⟨c, mul_injective (hc.trans (mul_smul_comm _ _ _).symm)⟩
  · intro μ x hx hμ hμ0
    refine hgap.gap μ _ (mul_ne_zero_of_ne (β := β) (H := H) hx) ?_ hμ0
    rw [neg_mulVec, mulVec_groundVector_mul, neg_neg, hμ, mul_smul_comm]

/-- The gap as an inequality on the orthogonal complement of the ground vector. -/
theorem sum_sq_hamiltonian_ge (hΔ : 0 ≤ Δ) (hgap : HasSpectralGap S Δ) (h : DetailedBalance β H S)
    (h0 : ∀ j, ∑ i, S i j = 0) {x : n → ℝ} (hx : groundVector β H ⬝ᵥ x = 0) :
    Δ ^ 2 * ∑ i, x i ^ 2 ≤ ∑ i, (hamiltonian β H S *ᵥ x) i ^ 2 := by
  obtain ⟨hker, hG⟩ := gap_hamiltonian hgap h h0
  have h1 := sum_sq_le (hamiltonian_isHermitian h) (hamiltonian_mulVec_groundVector h h0)
    (r := 1) (x := hamiltonian β H S *ᵥ x) (y := Δ • x) zero_le_one
    (fun u hu ↦ by
      obtain ⟨c, rfl⟩ := hker u hu
      rw [smul_dotProduct, dotProduct_smul, hx, smul_zero, smul_zero])
    fun μ u hu hμ hμu _ ↦ by
      rw [dotProduct_mulVec_of_eigen (hamiltonian_isHermitian h) hμu, dotProduct_smul, smul_eq_mul,
        one_mul, abs_mul, abs_mul, abs_of_nonneg hΔ]
      exact mul_le_mul_of_nonneg_right ((hG μ u hu hμu hμ).trans (le_abs_self _)) (abs_nonneg _)
  simpa [mul_pow, Finset.mul_sum] using h1

/-! ### The distance to the Gibbs distribution -/

/-- The Gibbs distribution `e^{-βH(i)} / ∑ e^{-βH(j)}`. -/
def gibbs (β : ℝ) (H : n → ℝ) (i : n) : ℝ := Real.exp (-β * H i) / ∑ j, Real.exp (-β * H j)

/-- The total variation distance between the column `j` of `W`, the distribution of a chain that
starts at `j`, and the Gibbs distribution. -/
def distance (β : ℝ) (H : n → ℝ) (W : Matrix n n ℝ) (j : n) : ℝ := (∑ i, |W i j - gibbs β H i|) / 2

omit [Fintype n] [DecidableEq n] in
theorem groundVector_sq (i : n) : groundVector β H i ^ 2 = Real.exp (-β * H i) := by
  rw [groundVector, ← Real.exp_natCast_mul]; congr 1; push_cast; ring

omit [DecidableEq n] in
theorem gibbs_eq (i : n) : gibbs β H i = groundVector β H i ^ 2 / ∑ j, groundVector β H j ^ 2 := by
  simp only [gibbs, groundVector_sq]

omit [DecidableEq n] in
theorem gibbs_pos (i : n) : 0 < gibbs β H i :=
  div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨i, Finset.mem_univ i⟩)

/-- A function `F = φ(G)` of the parent Hamiltonian with `φ(0) = 1` and `|φ| ≤ q` on the other
eigenvalues gives the matrix `e^{-βH/2} F e^{βH/2}`, whose columns are close to the Gibbs
distribution. -/
theorem distance_le (hgap : HasSpectralGap S Δ) (h : DetailedBalance β H S)
    (h0 : ∀ j, ∑ i, S i j = 0) {F : Matrix n n ℝ} (hF : F.IsHermitian) {φ : ℝ → ℝ}
    (hφ : ∀ (μ : ℝ) (x : n → ℝ), hamiltonian β H S *ᵥ x = μ • x → F *ᵥ x = φ μ • x)
    (hφ0 : φ 0 = 1) {q : ℝ} (hq0 : 0 ≤ q)
    (hq : ∀ (μ : ℝ) (x : n → ℝ), x ≠ 0 → hamiltonian β H S *ᵥ x = μ • x → Δ ≤ μ → |φ μ| ≤ q)
    (j : n) :
    distance β H (diagonal (groundVector β H) * F * diagonal fun i ↦ (groundVector β H i)⁻¹) j ≤
      q / (2 * √(gibbs β H j)) := by
  obtain ⟨hker, hG⟩ := gap_hamiltonian hgap h h0
  have hGg := hamiltonian_mulVec_groundVector h h0
  set g := groundVector β H with hg
  have hgpos : ∀ i, 0 < g i := groundVector_pos
  set Z := ∑ i, g i ^ 2 with hZ
  have hZ0 : 0 < Z := Finset.sum_pos (fun i _ ↦ pow_pos (hgpos i) 2) ⟨j, Finset.mem_univ j⟩
  have hgg : g ⬝ᵥ g = Z := Finset.sum_congr rfl fun i _ ↦ (sq _).symm
  have hFg : F *ᵥ g = (1 : ℝ) • g := by
    rw [← hφ0]; exact hφ 0 g (by rw [hGg, zero_smul])
  let e : n → ℝ := Pi.single j 1
  let y : n → ℝ := F *ᵥ e - (g j / Z) • g
  have hge : g ⬝ᵥ e = g j := by simp [e]
  have h1 := sum_sq_le (hamiltonian_isHermitian h) hGg (r := q) (x := e) (y := y) hq0
    (fun u hu ↦ by
      obtain ⟨c, rfl⟩ := hker u hu
      rw [smul_dotProduct, dotProduct_sub, dotProduct_mulVec_of_eigen hF hFg, dotProduct_smul,
        hgg, hge, smul_eq_mul, smul_eq_mul, div_mul_cancel₀ _ hZ0.ne', one_mul, sub_self, mul_zero])
    fun μ u hu hμ hμu hug ↦ by
      rw [dotProduct_sub, dotProduct_mulVec_of_eigen hF (hφ μ u hμu), dotProduct_smul, hug,
        smul_zero, sub_zero, abs_mul]
      exact mul_le_mul_of_nonneg_right (hq μ u hu hμu (hG μ u hu hμu hμ)) (abs_nonneg _)
  have h2 : ∑ i, e i ^ 2 = 1 := by simp [e, Pi.single_apply]
  rw [h2, mul_one] at h1
  have hy : ∀ i, (diagonal g * F * diagonal fun i ↦ (g i)⁻¹) i j - gibbs β H i =
      (g j)⁻¹ * (g i * y i) := fun i ↦ by
    have h3 : y i = F i j - g j / Z * g i := by simp [y, e]
    rw [mul_diagonal, diagonal_mul, gibbs_eq, ← hg, ← hZ, h3]
    field_simp [(hgpos j).ne']
  have h4 : ∑ i, g i * |y i| ≤ √Z * q := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
    simp only [sq_abs]
    gcongr
    exact Real.sqrt_le_iff.mpr ⟨hq0, h1⟩
  have h5 : √(gibbs β H j) = g j / √Z := by
    rw [gibbs_eq, ← hg, ← hZ, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (hgpos j).le]
  have h6 : ∑ i, |(diagonal g * F * diagonal fun i ↦ (g i)⁻¹) i j - gibbs β H i| =
      (g j)⁻¹ * ∑ i, g i * |y i| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hy, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (hgpos j)), abs_of_pos (hgpos i)]
  have hsZ : 0 < √Z := Real.sqrt_pos.mpr hZ0
  rw [distance, h6, h5]
  calc ((g j)⁻¹ * ∑ i, g i * |y i|) / 2 ≤ (g j)⁻¹ * (√Z * q) / 2 := by
        have := (inv_pos.mpr (hgpos j)).le
        gcongr
    _ = q / (2 * (g j / √Z)) := by field_simp

private theorem diagonal_mul_inv :
    diagonal (groundVector β H) * diagonal (fun i ↦ (groundVector β H i)⁻¹) = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext i
  exact mul_inv_cancel₀ (groundVector_pos i).ne'

private theorem isUnit_diagonal : IsUnit (diagonal (groundVector β H)) :=
  IsUnit.of_mul_eq_one _ diagonal_mul_inv

private theorem inv_diagonal' :
    (diagonal (groundVector β H))⁻¹ = diagonal fun i ↦ (groundVector β H i)⁻¹ :=
  inv_eq_right_inv diagonal_mul_inv

/-- `S = -e^{-βH/2} G e^{βH/2}`. -/
theorem eq_conj : S = diagonal (groundVector β H) * (-hamiltonian β H S) *
    diagonal fun i ↦ (groundVector β H i)⁻¹ := by
  ext i j
  have h1 : ∀ i, (groundVector β H i)⁻¹ = Real.exp (β / 2 * H i) := fun i ↦ by
    rw [groundVector, ← Real.exp_neg, neg_neg]
  have h2 : ∀ i, Real.exp (-(β / 2 * H i)) * Real.exp (β / 2 * H i) = 1 := fun i ↦ by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [mul_diagonal, diagonal_mul, Matrix.neg_apply, hamiltonian_apply, h1, groundVector, neg_neg]
  linear_combination (-(S i j)) * h2 i - S i j * Real.exp (-(β / 2 * H i)) *
    Real.exp (β / 2 * H i) * h2 j

/-- **Convergence in continuous time.** A chain with a generator of gap `Δ` that satisfies detailed
balance is at time `t` within `e^{-tΔ} / (2 √π(j))` of the Gibbs distribution `π`, where `j` is its
initial state. -/
theorem distance_exp_le (hgap : HasSpectralGap S Δ) (h : DetailedBalance β H S)
    (h0 : ∀ j, ∑ i, S i j = 0) {t : ℝ} (ht : 0 ≤ t) (j : n) :
    distance β H (exp (t • S)) j ≤ Real.exp (-(t * Δ)) / (2 * √(gibbs β H j)) := by
  have h1 : exp (t • S) = diagonal (groundVector β H) * exp ((-t) • hamiltonian β H S) *
      diagonal fun i ↦ (groundVector β H i)⁻¹ := by
    rw [← inv_diagonal', ← exp_conj _ _ isUnit_diagonal, inv_diagonal']
    congr 1
    conv_lhs => rw [eq_conj (β := β) (H := H) (S := S)]
    rw [neg_smul, ← smul_neg, mul_smul_comm, smul_mul_assoc]
  rw [h1]
  refine distance_le hgap h h0 (φ := fun μ ↦ Real.exp (-t * μ))
    ((hamiltonian_isHermitian h).smul (IsSelfAdjoint.all (-t))).exp (fun μ x hx ↦ ?_) (by simp)
    (Real.exp_pos _).le (fun μ x _ _ hμ ↦ ?_) j
  · exact exp_mulVec_of_eigen _ (by rw [smul_mulVec, hx, smul_smul])
  · rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by nlinarith)

/-- **Convergence in discrete time.** Let `P` be a transition matrix that satisfies detailed
balance, whose eigenvalue `1` is simple and whose other eigenvalues lie in `[-(1-γ), 1-γ]`. After
`k` steps the chain is within `(1-γ)^k / (2 √π(j))` of the Gibbs distribution `π`, where `j` is its
initial state. -/
theorem distance_pow_le {P : Matrix n n ℝ} {γ : ℝ} (hγ : γ ≤ 1) (hgap : HasSpectralGap (P - 1) γ)
    (hneg : ∀ (μ : ℝ) (x : n → ℝ), x ≠ 0 → P *ᵥ x = μ • x → -(1 - γ) ≤ μ)
    (h : DetailedBalance β H P) (h0 : ∀ j, ∑ i, P i j = 1) (k : ℕ) (j : n) :
    distance β H (P ^ k) j ≤ (1 - γ) ^ k / (2 * √(gibbs β H j)) := by
  have hdb : DetailedBalance β H (P - 1) := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; rfl
    · rw [Matrix.sub_apply, Matrix.sub_apply, one_apply_ne hij, one_apply_ne (Ne.symm hij),
        sub_zero, sub_zero, h i j]
  have hcol : ∀ j, ∑ i, (P - 1) i j = 0 := fun j ↦ by
    simp [Matrix.sub_apply, Finset.sum_sub_distrib, h0, Matrix.one_apply]
  set G := hamiltonian β H (P - 1) with hG
  have hGh : G.IsHermitian := hamiltonian_isHermitian hdb
  have hP : P = diagonal (groundVector β H) * (1 - G) *
      diagonal fun i ↦ (groundVector β H i)⁻¹ := by
    have h1 := eq_conj (β := β) (H := H) (S := P - 1)
    rw [← hG] at h1
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, diagonal_mul_inv]
    rw [Matrix.mul_neg, Matrix.neg_mul] at h1
    rw [sub_eq_add_neg, ← h1, add_sub_cancel]
  have h1 : P ^ k = diagonal (groundVector β H) * (1 - G) ^ k *
      diagonal fun i ↦ (groundVector β H i)⁻¹ := by
    induction k with
    | zero => rw [pow_zero, pow_zero, Matrix.mul_one, diagonal_mul_inv]
    | succ k ih =>
      have h2 : diagonal (fun i ↦ (groundVector β H i)⁻¹) * diagonal (groundVector β H) =
          (1 : Matrix n n ℝ) := mul_eq_one_comm.mp diagonal_mul_inv
      rw [pow_succ, ih]
      nth_rewrite 1 [hP]
      calc _ = diagonal (groundVector β H) * (1 - G) ^ k *
            (diagonal (fun i ↦ (groundVector β H i)⁻¹) * diagonal (groundVector β H)) * (1 - G) *
              diagonal (fun i ↦ (groundVector β H i)⁻¹) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [h2, Matrix.mul_one, Matrix.mul_assoc _ _ (1 - G), ← pow_succ]
  rw [h1]
  refine distance_le hgap hdb hcol (φ := fun μ ↦ (1 - μ) ^ k)
    ((isHermitian_one.sub hGh).pow k) (fun μ x hx ↦ ?_) (by simp) (pow_nonneg (by linarith) k)
    (fun μ x hx0 hx hμ ↦ ?_) j
  · have h2 : (1 - G) *ᵥ x = (1 - μ) • x := by rw [sub_mulVec, one_mulVec, hx, sub_smul, one_smul]
    clear h1
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mulVec_mulVec, h2, mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
  · rw [abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨?_, by linarith⟩) k
    refine hneg (1 - μ) _ (mul_ne_zero_of_ne (β := β) (H := H) hx0) ?_
    have h2 := mulVec_groundVector_mul (β := β) (H := H) (S := P - 1) x
    rw [hx, sub_mulVec, one_mulVec, mul_smul_comm] at h2
    rw [sub_smul, one_smul, sub_eq_add_neg, ← h2, add_sub_cancel]

/-! ### Mixing times -/

omit [DecidableEq n] in
/-- For `N` sites with `d` states, so that there are `d^N` configurations, and an energy of at most
`b N`, the Gibbs distribution is at least `(d e^{2βb})^{-N}`. -/
theorem exp_neg_le_gibbs {N d : ℕ} (hd : 0 < d) (hcard : Fintype.card n = d ^ N) {b : ℝ}
    (hβ : 0 ≤ β) (hH : ∀ i, |H i| ≤ b * N) (j : n) :
    Real.exp (-(N * (Real.log d + 2 * β * b))) ≤ gibbs β H j := by
  have h1 : ∑ i, Real.exp (-β * H i) ≤ Real.exp (N * Real.log d + β * (b * N)) := by
    calc ∑ i, Real.exp (-β * H i) ≤ ∑ _i : n, Real.exp (β * (b * N)) :=
          Finset.sum_le_sum fun i _ ↦ Real.exp_le_exp.mpr (by
            have := (abs_le.mp (hH i)).1
            nlinarith)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Real.exp_add,
            Real.exp_natCast_mul, Real.exp_log (by exact_mod_cast hd)]
          push_cast; rfl
  have h2 : 0 < ∑ i, Real.exp (-β * H i) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨j, Finset.mem_univ j⟩
  rw [gibbs, le_div_iff₀ h2]
  calc _ ≤ Real.exp (-(N * (Real.log d + 2 * β * b))) *
        Real.exp (N * Real.log d + β * (b * N)) := by gcongr
    _ = Real.exp (-β * (b * N)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by have := (abs_le.mp (hH j)).2; nlinarith)

omit [DecidableEq n] in
private theorem exp_div_le {a ε x : ℝ} (hε : 0 < ε) {j : n} (hπ : Real.exp (-a) ≤ gibbs β H j)
    (hx : a / 2 + Real.log (1 / (2 * ε)) ≤ x) :
    Real.exp (-x) / (2 * √(gibbs β H j)) ≤ ε := by
  have h1 : Real.exp (-(a / 2)) ≤ √(gibbs β H j) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← Real.exp_natCast_mul]
    refine (Real.exp_le_exp.mpr ?_).trans hπ
    push_cast; linarith
  have h2 : 0 < √(gibbs β H j) := (Real.exp_pos _).trans_le h1
  rw [div_le_iff₀ (by positivity)]
  calc Real.exp (-x) ≤ Real.exp (-(a / 2) + -Real.log (1 / (2 * ε))) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (-(a / 2)) * (2 * ε) := by
        rw [Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log (by positivity), one_div, inv_inv]
    _ ≤ √(gibbs β H j) * (2 * ε) := by gcongr
    _ = _ := by ring

/-- **The mixing time in continuous time** is `O(N/Δ)` for `N` sites with an energy of at most
`b N`. -/
theorem distance_exp_le_of_le_time (hΔ : 0 < Δ) (hgap : HasSpectralGap S Δ)
    (h : DetailedBalance β H S) (h0 : ∀ j, ∑ i, S i j = 0) {N d : ℕ} (hd : 0 < d)
    (hcard : Fintype.card n = d ^ N) {b : ℝ} (hβ : 0 ≤ β) (hH : ∀ i, |H i| ≤ b * N)
    {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : (N * (Real.log d + 2 * β * b) / 2 + Real.log (1 / (2 * ε))) / Δ ≤ t) (j : n) :
    distance β H (exp (t • S)) j ≤ ε :=
  (distance_exp_le hgap h h0 ht0 j).trans
    (exp_div_le hε (exp_neg_le_gibbs hd hcard hβ hH j) ((div_le_iff₀ hΔ).mp ht))

/-- **The mixing time in discrete time** is `O(N²/Δ)` for `N` sites with an energy of at most
`b N`. A step of the chain `P = 1 + S/N` changes one site, and `Δ` is the gap of the generator
`S = N (P - 1)`; hence the gap of `P` is `Δ/N`. The eigenvalues of `P` are assumed to be at least
`-(1 - Δ/N)`, which holds for lazy chains when `Δ ≤ N`. -/
theorem distance_pow_le_of_le_time {P : Matrix n n ℝ} {N d : ℕ} (hN : 0 < N) (hΔ : 0 < Δ)
    (hΔN : Δ ≤ N) (hgap : HasSpectralGap ((N : ℝ) • (P - 1)) Δ)
    (hneg : ∀ (μ : ℝ) (x : n → ℝ), x ≠ 0 → P *ᵥ x = μ • x → -(1 - Δ / N) ≤ μ)
    (h : DetailedBalance β H P) (h0 : ∀ j, ∑ i, P i j = 1) (hd : 0 < d)
    (hcard : Fintype.card n = d ^ N) {b : ℝ} (hβ : 0 ≤ β) (hH : ∀ i, |H i| ≤ b * N)
    {ε : ℝ} (hε : 0 < ε) {k : ℕ}
    (hk : N * (N * (Real.log d + 2 * β * b) / 2 + Real.log (1 / (2 * ε))) / Δ ≤ k) (j : n) :
    distance β H (P ^ k) j ≤ ε := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hgap' : HasSpectralGap (P - 1) (Δ / N) := by
    refine ⟨fun x y hx hSx hSy ↦ hgap.simple x y hx ?_ ?_, fun μ x hx hμ hμ0 ↦ ?_⟩
    · rw [smul_mulVec, hSx, smul_zero]
    · rw [smul_mulVec, hSy, smul_zero]
    · have h1 := hgap.gap (N * μ) x hx (by rw [← smul_neg, smul_mulVec, hμ, smul_smul])
        (mul_ne_zero hN'.ne' hμ0)
      rwa [div_le_iff₀ hN', mul_comm]
  have hγ : Δ / N ≤ 1 := (div_le_one hN').mpr hΔN
  refine (distance_pow_le hγ hgap' hneg h h0 k j).trans ?_
  refine le_trans ?_ (exp_div_le hε (exp_neg_le_gibbs hd hcard hβ hH j) (x := k * (Δ / N)) ?_)
  · gcongr
    calc (1 - Δ / N) ^ k ≤ Real.exp (-(Δ / N)) ^ k :=
          pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg _) k
      _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; ring
  · rw [div_le_iff₀ hΔ] at hk
    rw [mul_div_assoc', le_div_iff₀ hN']
    linarith

end Chain

end TNLean.PEPS.MarkovGenerator
