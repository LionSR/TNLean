/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.Models
public import QICLean.ManyBody.Hamiltonian.GroundSpace
public import QICLean.Spectral.Gap.FiniteRangeKnabe
public import TNLean.Algebra.HasGapAboveKernel
import QICLean.Algebra.Combinatorics.ZModCyclicSums
import QICLean.Algebra.Hermitian.ProjectionMatrixRange
import QICLean.Analysis.Projection.Geometry
import QICLean.Analysis.Projection.MatrixStarProjection
import QICLean.ManyBody.Hamiltonian.KernelGap
import QICLean.ManyBody.Hamiltonian.LocalTermTranslates
import QICLean.ManyBody.Hamiltonian.Martingale.AbstractCriterion
import QICLean.Spectral.Gap.EigenvalueGap
import TNLean.MPS.ParentHamiltonian.Gap.Comparison.CyclicWindowOpenHamiltonian
import TNLean.MPS.ParentHamiltonian.Gap.Comparison.FiniteRangeKnabeGap
import TNLean.MPS.ParentHamiltonian.ParentInteraction.Transport

/-!
# The improved Knabe bound of Gosset and Mozgunov

Let \(P\) be an orthogonal projection on two neighbouring sites. If the open chain of \(n>2\) sites
has the gap \(\epsilon_n\) above its kernel, every ring of \(N\ge2(n-1)\) sites has the gap

\(\frac56\,\frac{n^2+n}{n^2-4}\Bigl(\epsilon_n-\frac6{n(n+1)}\Bigr)\)

above its kernel. The threshold \(6/(n(n+1))\) improves Knabe's \(1/(n-1)\).

As in the source, the square of the Hamiltonian of the ring is compared with the squares of the
deformed window sums \(B_s=\sum_{j<n-1}c_jh_{s+j}\), \(c_j=(j+1)(n-1-j)\). The source estimates
\(B_s^2\) in a common eigenvector of the Hamiltonian and of the translation. Here one inequality
holds for every vector: with \(A_s=\sum_{j<n-1}h_{s+j}\) and \(G^\perp\) the projection onto
\((\ker A_s)^\perp\), \(\|B_sv-tG^\perp v\|^2\ge0\) gives
\(\|B_sv\|^2\ge2t\langle B_sv,v\rangle-\frac{t^2}{\epsilon_n}\langle A_sv,v\rangle\).
Summation over \(s\) and the optimal \(t\) give the estimate of the source. No translation operator
is needed, and \(N\ge2(n-1)\) suffices in place of \(N>2n\).

## Main results

* `ProjectionGeometry.quadraticForm_sum_projections_of_cyclic_improved_knabe`: the inequality for
  a cyclic family of projections.
* `ManyBody.Interaction.hasGapAboveKernel_translationInvariant_of_gosset_mozgunov`: the bound on
  the rings.
* `ManyBody.Interaction.exists_isGapped_translationInvariant_of_six_div_lt`: one positive gap for
  all rings when \(\epsilon_n>6/(n(n+1))\).

## References

* Gosset and Mozgunov, arXiv:1512.00088, Theorem `thm:per`.
* Cirac, Pérez-García, Schuch and Verstraete, arXiv:2011.12127, lines 2194--2197.
-/

@[expose] public section

open scoped BigOperators ComplexOrder InnerProductSpace MatrixOrder

namespace ProjectionGeometry

/-! ### The weights -/

/-- The weight \(c_j=(j+1)(M-j)\) of the `j`-th of `M` terms of a window. -/
private def windowWeight (M j : ℕ) : ℝ := ((j : ℝ) + 1) * ((M : ℝ) - j)

private lemma sum_windowWeight (M : ℕ) :
    ∑ j ∈ Finset.range M, windowWeight M j = M * (((M : ℝ) + 1) * (M + 2) / 6) := by
  have h (K : ℝ) (n : ℕ) : ∑ j ∈ Finset.range n, ((j : ℝ) + 1) * (K - j) =
      n * (n + 1) * (3 * K - 2 * n + 2) / 6 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  rw [show (∑ j ∈ Finset.range M, windowWeight M j) = _ from h M M]
  ring

/-- The autocorrelation of the weights at distance `x`. -/
private def autocorrelation (M x : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (M - x), windowWeight M j * windowWeight M (j + x)

private lemma autocorrelation_eq {M x : ℕ} (hx : x ≤ M) :
    autocorrelation M x = ((M : ℝ) - x) * (M - x + 1) * (M - x + 2) *
      ((M - x) ^ 2 + 5 * (M - x) * x + 2 * (M - x) + 5 * x ^ 2 + 5 * x + 2) / 30 := by
  have h (K y : ℝ) (n : ℕ) :
      ∑ j ∈ Finset.range n, ((j : ℝ) + 1) * (K + y - j) * ((j + y + 1) * (K - j)) =
        -n * (n + 1) * (-10 * K ^ 2 * n - 15 * K ^ 2 * y - 5 * K ^ 2 + 15 * K * n ^ 2 +
          10 * K * n * y - 5 * K * n - 15 * K * y ^ 2 - 25 * K * y - 10 * K - 6 * n ^ 3 +
          6 * n ^ 2 + 10 * n * y ^ 2 + 10 * n * y + 4 * n - 10 * y ^ 2 - 10 * y - 4) / 30 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  have h' := h ((M : ℝ) - x) x (M - x)
  rw [Nat.cast_sub hx] at h'
  rw [autocorrelation, ← sub_eq_zero, ← sub_eq_zero.mpr h']
  have hsum : ∑ j ∈ Finset.range (M - x), windowWeight M j * windowWeight M (j + x) =
      ∑ j ∈ Finset.range (M - x),
        ((j : ℝ) + 1) * ((M : ℝ) - x + x - j) * ((j + x + 1) * ((M : ℝ) - x - j)) :=
    Finset.sum_congr rfl fun j _ ↦ by
      simp only [windowWeight]
      push_cast
      ring
  rw [hsum]
  ring

/-- The autocorrelation of the weights does not increase with the distance. arXiv:1512.00088, the
autocorrelation lemma in the proof of Theorem `thm:per`, for the weights used there. -/
private lemma autocorrelation_succ_le {M x : ℕ} (hx : x < M) :
    autocorrelation M (x + 1) ≤ autocorrelation M x := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_lt hx
  rw [autocorrelation_eq (by omega), autocorrelation_eq (by omega), ← sub_nonneg]
  push_cast
  have : 0 ≤ ((L : ℝ) + 1) * (L + 2) *
      (L + 3 + 3 * x ^ 2 + x * (2 * L + 6)) / 6 := by positivity
  refine this.trans_eq ?_
  ring

private lemma autocorrelation_le_one {M x : ℕ} (h1 : 1 ≤ x) (hx : x < M) :
    autocorrelation M x ≤ autocorrelation M 1 := by
  induction x, h1 using Nat.le_induction with
  | base => rfl
  | succ x _ ih => exact (autocorrelation_succ_le (by omega)).trans (ih (by omega))

/-! ### Deformed window sums -/

section Cyclic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {N : ℕ} [NeZero N]

/-- The deformed window sum \(\sum_{j<M}c_jh_{s+j}\). -/
private def deformedWindowSum (h : ZMod N → E →ₗ[ℂ] E) (M : ℕ) (s : ZMod N) : E →ₗ[ℂ] E :=
  ∑ j ∈ Finset.range M, (windowWeight M j : ℂ) • h (s + j)

private lemma sum_re_inner_deformedWindowSum (h : ZMod N → E →ₗ[ℂ] E) (M : ℕ) (v : E) :
    ∑ s, (⟪deformedWindowSum h M s v, v⟫_ℂ).re =
      (∑ j ∈ Finset.range M, windowWeight M j) * (⟪(∑ i, h i) v, v⟫_ℂ).re := by
  have hs (s : ZMod N) : (⟪deformedWindowSum h M s v, v⟫_ℂ).re =
      ∑ j ∈ Finset.range M, windowWeight M j * (⟪h (s + j) v, v⟫_ℂ).re := by
    simp only [deformedWindowSum, LinearMap.sum_apply, LinearMap.smul_apply, sum_inner,
      inner_smul_left, Complex.conj_ofReal, Complex.re_sum, Complex.re_ofReal_mul]
  simp_rw [hs]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum, ZModCyclicSums.sum_comp_addRight fun i ↦ (⟪h i v, v⟫_ℂ).re]
  simp [LinearMap.sum_apply, sum_inner]

/-- Cyclic expansion of the squares of the deformed window sums: the cross terms at distance `e`
occur with the autocorrelation of the weights. -/
private lemma sum_re_inner_deformedWindowSum_sq (h : ZMod N → E →ₗ[ℂ] E)
    (hh : ∀ i, (h i).IsSymmetricProjection) (M : ℕ) (v : E) :
    ∑ s, (⟪deformedWindowSum h M s v, deformedWindowSum h M s v⟫_ℂ).re =
      autocorrelation M 0 * (⟪(∑ i, h i) v, v⟫_ℂ).re +
        ∑ e ∈ Finset.Ico 1 M, autocorrelation M e * reInnerCyclicCrossTerms h e v := by
  set T : ZMod N → ZMod N → ℝ := fun i j ↦ (⟪h i v, h j v⟫_ℂ).re with hT
  have hs (s : ZMod N) :
      (⟪deformedWindowSum h M s v, deformedWindowSum h M s v⟫_ℂ).re =
        ∑ q ∈ Finset.range M, ∑ q' ∈ Finset.range M,
          windowWeight M q * windowWeight M q' * T (s + q) (s + q') := by
    simp only [deformedWindowSum, LinearMap.sum_apply, LinearMap.smul_apply, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.re_sum,
      Complex.re_ofReal_mul, hT, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q' _ ↦ by ring
  have htrans (q q' : ℕ) :
      ∑ s : ZMod N, T (s + q) (s + q') = ∑ i : ZMod N, T i (i + (q' - q)) := by
    rw [← ZModCyclicSums.sum_comp_addRight (fun i ↦ T i (i + (q' - q))) (q : ZMod N)]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [add_assoc, add_sub_cancel]
  simp_rw [hs]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun q _ ↦ Finset.sum_comm]
  simp_rw [← Finset.mul_sum, htrans]
  rw [ZModCyclicSums.sum_range_range_eq fun q q' ↦
    windowWeight M q * windowWeight M q' * ∑ i : ZMod N, T i (i + (q' - q))]
  congr 1
  · have hdiag : ∑ i, T i i = (⟪(∑ i, h i) v, v⟫_ℂ).re := by
      rw [LinearMap.sum_apply, sum_inner, Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (hh i).re_inner_apply_apply_self v
    simp only [sub_self, add_zero, hdiag, autocorrelation, Nat.sub_zero, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [autocorrelation, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [reInnerCyclicCrossTerms, Finset.sum_add_distrib, mul_add]
    simp only [Nat.cast_add, add_sub_cancel_left, sub_add_cancel_left, ← sub_eq_add_neg, hT]
    rw [mul_comm (windowWeight M (q + e))]
    rfl

variable [FiniteDimensional ℂ E]

/-- Let `A` have the gap `γ` above its kernel and let the symmetric operator `B` vanish on the
kernel of `A`. Then `2 t γ ⟨B v, v⟩ ≤ γ ‖B v‖² + t² ⟨A v, v⟩` for all real `t`. -/
private lemma two_mul_re_inner_le_of_ker_le {A B : E →ₗ[ℂ] E} (hA : A.IsSymmetric)
    (hB : B.IsSymmetric) (hker : LinearMap.ker A ≤ LinearMap.ker B) {γ : ℝ} (hγ : 0 ≤ γ)
    (hgap : ∀ w ∈ (LinearMap.ker A)ᗮ, γ * ‖w‖ ^ 2 ≤ (⟪w, A w⟫_ℂ).re) (t : ℝ) (v : E) :
    2 * t * γ * (⟪B v, v⟫_ℂ).re ≤ γ * (⟪B v, B v⟫_ℂ).re + t ^ 2 * (⟪A v, v⟫_ℂ).re := by
  set k := (LinearMap.ker A).starProjection v
  set w := v - k with hw
  have hk : A k = 0 := LinearMap.mem_ker.mp (Submodule.starProjection_apply_mem _ _)
  have hBk : B k = 0 := LinearMap.mem_ker.mp (hker (LinearMap.mem_ker.mpr hk))
  have hAw : A w = A v := by rw [hw, map_sub, hk, sub_zero]
  have hBw : ⟪B v, w⟫_ℂ = ⟪B v, v⟫_ℂ := by
    rw [hw, inner_sub_right, hB v k, hBk, inner_zero_right, sub_zero]
  have h1 : γ * ‖w‖ ^ 2 ≤ (⟪A v, v⟫_ℂ).re := by
    refine (hgap w (Submodule.sub_starProjection_mem_orthogonal v)).trans_eq ?_
    rw [← hA w w, hAw, hw, inner_sub_right, hA v k, hk, inner_zero_right, sub_zero]
  have h2 : 0 ≤ ‖B v - (t : ℂ) • w‖ ^ 2 := by positivity
  rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right, hBw, norm_smul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, ← inner_self_eq_norm_sq (𝕜 := ℂ)] at h2
  simp only [RCLike.re_to_complex, Complex.re_ofReal_mul] at h2
  nlinarith [mul_nonneg hγ h2, mul_le_mul_of_nonneg_left h1 (sq_nonneg t)]

/-- **The improved cyclic Knabe inequality.** Let `h i` be symmetric projections indexed by the
cyclic group of order `N ≥ 2 M`, `M ≥ 2`, such that terms that are not neighbours commute. If all
sums `A_s` of `M` consecutive terms have the gap `γ` above their kernels, then `H = ∑ i, h i`
satisfies `H² ≥ δ H` with `δ = 5 / ((M - 1) (M + 3)) * (γ (M + 1) (M + 2) / 6 - 1)`. With
`n = M + 1` sites in a window, `δ = (5/6) (n² + n) / (n² - 4) * (γ - 6 / (n (n + 1)))`.
arXiv:1512.00088, Theorem `thm:per`. -/
theorem quadraticForm_sum_projections_of_cyclic_improved_knabe {M : ℕ} (hM : 2 ≤ M)
    (hN : 2 * M ≤ N) (h : ZMod N → E →ₗ[ℂ] E) (hh : ∀ i, (h i).IsSymmetricProjection)
    (hcomm : ∀ d : ℕ, 2 ≤ d → d + 2 ≤ N → ∀ (i : ZMod N) (v : E),
      h i (h (i + d) v) = h (i + d) (h i v)) {γ : ℝ} (hγ : 0 < γ)
    (hgap : ∀ s, ∀ w ∈ (LinearMap.ker (cyclicWindowSum h M s))ᗮ,
      γ * ‖w‖ ^ 2 ≤ (⟪w, cyclicWindowSum h M s w⟫_ℂ).re) (v : E) :
    5 / (((M : ℝ) - 1) * (M + 3)) * (γ * ((M + 1) * (M + 2)) / 6 - 1) *
        (⟪(∑ i, h i) v, v⟫_ℂ).re ≤ (⟪(∑ i, h i) v, (∑ i, h i) v⟫_ℂ).re := by
  have hM' : (2 : ℝ) ≤ M := by exact_mod_cast hM
  set X := (⟪(∑ i, h i) v, v⟫_ℂ).re
  set Y := (⟪(∑ i, h i) v, (∑ i, h i) v⟫_ℂ).re
  set W := ∑ s, (⟪deformedWindowSum h M s v, deformedWindowSum h M s v⟫_ℂ).re with hW
  set c : ℝ := ((M : ℝ) + 1) * (M + 2) / 6 with hc
  have hc0 : 0 < c := by positivity
  -- the lower bound on the squares of the deformed windows
  have hlow : γ * c ^ 2 * M * X ≤ W := by
    have hwin (s : ZMod N) := by
      refine two_mul_re_inner_le_of_ker_le (A := cyclicWindowSum h M s)
        (B := deformedWindowSum h M s) ?_ ?_ ?_ hγ.le (hgap s) (γ * c) v
      · exact LinearMap.isSymmetric_sum _ fun q _ ↦ (hh _).isSymmetric
      · exact LinearMap.isSymmetric_sum _ fun q _ ↦ (hh _).isSymmetric.smul (Complex.conj_ofReal _)
      · intro w hw
        have hzero := apply_eq_zero_of_sum_apply_eq_zero (fun q : Fin M ↦ h (s + (q : ℕ)))
          (fun q ↦ hh _) (LinearMap.mem_ker.mp hw)
        rw [LinearMap.mem_ker, deformedWindowSum, LinearMap.sum_apply]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [LinearMap.smul_apply, hzero ⟨j, Finset.mem_range.mp hj⟩, smul_zero]
    have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) ↦ hwin s
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hW,
      sum_re_inner_deformedWindowSum, sum_windowWeight,
      show ∑ s, (⟪cyclicWindowSum h M s v, v⟫_ℂ).re = M * X from
        re_inner_cyclicWindowSum_sum_apply h M v] at hsum
    rw [← hc] at hsum
    refine le_of_mul_le_mul_left ?_ hγ
    linear_combination hsum
  -- the upper bound by the square of the Hamiltonian
  have hup : W ≤ autocorrelation M 0 * X + autocorrelation M 1 * (Y - X) := by
    rw [hW, sum_re_inner_deformedWindowSum_sq h hh]
    have hY : X + ∑ e ∈ Finset.Ico 1 M, reInnerCyclicCrossTerms h e v ≤ Y :=
      re_inner_sum_two_ge_sum_cyclicCrossTerms h hh (by omega) hN hM hcomm v
    have hq1 : 0 ≤ autocorrelation M 1 := by
      rw [autocorrelation_eq (by omega)]
      have : (0 : ℝ) ≤ M - 1 := by linarith
      push_cast
      positivity
    refine add_le_add le_rfl (le_trans ?_ (mul_le_mul_of_nonneg_left (by linarith :
      ∑ e ∈ Finset.Ico 1 M, reInnerCyclicCrossTerms h e v ≤ Y - X) hq1))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e he ↦ ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp he
    obtain rfl | h3 := h1.eq_or_lt
    · rfl
    · exact mul_le_mul_of_nonneg_right (autocorrelation_le_one h1 h2)
        (re_inner_cyclicCrossTerms_nonneg h hh hcomm h3 (by omega) v)
  rw [autocorrelation_eq (by omega), autocorrelation_eq (by omega)] at hup
  push_cast at hup
  have hd : 0 < ((M : ℝ) - 1) * (M + 3) := mul_pos (by linarith) (by linarith)
  have hmain : (γ * c - 1) * X ≤ ((M : ℝ) - 1) * (M + 3) / 5 * Y := by
    refine le_of_mul_le_mul_left ?_ (mul_pos hc0 (show (0 : ℝ) < M by linarith))
    have := hlow.trans hup
    rw [hc] at this ⊢
    linarith
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hd]
  rw [hc] at hmain
  linarith

end Cyclic

end ProjectionGeometry

namespace ManyBody.Interaction

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **The improved Knabe bound of Gosset and Mozgunov.** Let `P` be an orthogonal projection on two
neighbouring sites, and let the open chain of `n > 2` sites have the gap `γ` above its kernel. On
every ring of `N ≥ 2 (n - 1)` sites, every nonzero eigenvalue is at least
`(5/6) (n² + n) / (n² - 4) * (γ - 6 / (n (n + 1)))`. The source assumes `N > 2 n`.
arXiv:1512.00088, Theorem `thm:per`. -/
theorem hasGapAboveKernel_translationInvariant_of_gosset_mozgunov
    {P : Matrix (Fin 2 → α) (Fin 2 → α) ℂ} (hP : IsStarProjection P) {n : ℕ} (hn : 2 < n) {γ : ℝ}
    (hOpenGap : HasGapAboveKernel (chainTranslates 2 n P).hamiltonian γ) (N : ℕ) [NeZero N]
    (hN : 2 * (n - 1) ≤ N) :
    HasGapAboveKernel (translationInvariant N P).hamiltonian
      (5 / 6 * (((n : ℝ) ^ 2 + n) / ((n : ℝ) ^ 2 - 4)) * (γ - 6 / (n * (n + 1)))) := by
  classical
  obtain ⟨M, rfl⟩ : ∃ M, n = M + 2 - 1 := ⟨n - 1, by omega⟩
  have hM : 2 ≤ M := by omega
  have hM' : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hcast : ((M + 2 - 1 : ℕ) : ℝ) = M + 1 := by
    rw [show M + 2 - 1 = M + 1 by omega]
    push_cast
    rfl
  have hPos : P.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hP.nonneg
  have hHpos := Matrix.isPositive_toEuclideanLin_iff.mpr
    (posSemidef_hamiltonian_translationInvariant (N := N) hPos)
  have hd : 0 < ((M : ℝ) - 1) * (M + 3) := mul_pos (by linarith) (by linarith)
  have hδeq : 5 / 6 * ((((M + 2 - 1 : ℕ) : ℝ) ^ 2 + (M + 2 - 1 : ℕ)) /
        (((M + 2 - 1 : ℕ) : ℝ) ^ 2 - 4)) *
        (γ - 6 / ((M + 2 - 1 : ℕ) * ((M + 2 - 1 : ℕ) + 1))) =
      5 / (((M : ℝ) - 1) * (M + 3)) * (γ * ((M + 1) * (M + 2)) / 6 - 1) := by
    rw [hcast, show ((M : ℝ) + 1) ^ 2 - 4 = (M - 1) * (M + 3) by ring]
    have h1 : (M : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [hδeq]
  set δ : ℝ := 5 / (((M : ℝ) - 1) * (M + 3)) * (γ * ((M + 1) * (M + 2)) / 6 - 1)
  obtain hδ | hδ := le_or_gt δ 0
  · obtain ⟨η, hη, h⟩ := exists_pos_forall_hasEigenvalue
      (posSemidef_hamiltonian_translationInvariant (N := N) hPos)
    exact forall_hasEigenvalue_mono (hδ.trans hη.le) h
  have hγ : 0 < γ := by
    by_contra! hγ
    have h1 : γ * (((M : ℝ) + 1) * (M + 2)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hγ (by positivity)
    exact hδ.not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
  let T : ZMod N → EuclideanSpace ℂ (Fin N → α) →ₗ[ℂ] EuclideanSpace ℂ (Fin N → α) := fun s ↦
    Matrix.toEuclideanLin ((translationInvariant N P).term ((ZMod.finEquiv N).symm s))
  have hProj (s : ZMod N) : (T s).IsSymmetricProjection :=
    Matrix.isSymmetricProjection_toEuclideanLin_iff.mpr
      (isStarProjection_translationInvariant_term hP _)
  have hWindowGap (s : ZMod N) :
      ∀ w ∈ (LinearMap.ker (ProjectionGeometry.cyclicWindowSum T M s))ᗮ,
        γ * ‖w‖ ^ 2 ≤ (⟪w, ProjectionGeometry.cyclicWindowSum T M s w⟫_ℂ).re := by
    have hpos : (ProjectionGeometry.cyclicWindowSum T M s).IsPositive :=
      LinearMap.isPositive_sum _ fun q _ ↦ (hProj _).isPositive
    exact hpos.forall_hasEigenvalue_iff_re_inner.mp
      (FrustrationFree.forall_hasEigenvalue_of_martingale_of_finiteDimensional hγ hpos fun x ↦
        re_inner_cyclicWindowSum_translationInvariant_ge_of_chainTranslates hPos one_le_two hγ.le
          hOpenGap (by omega) s x)
  refine FrustrationFree.forall_hasEigenvalue_of_martingale_of_finiteDimensional hδ hHpos
    fun x ↦ ?_
  have hx := ProjectionGeometry.quadraticForm_sum_projections_of_cyclic_improved_knabe hM
    (by omega) T hProj (fun e heR heN s y ↦ by
      have h := congrArg (fun M ↦ Matrix.toEuclideanLin M y)
        (commute_translationInvariant_term_finEquiv_symm_add_of_le P P heR heN s).eq
      simpa only [T, Matrix.toEuclideanLin_mul, LinearMap.comp_apply] using h) hγ hWindowGap x
  rwa [sum_toEuclideanLin_translationInvariant_term_finEquiv_symm] at hx

/-- **The improved Knabe criterion.** Let `P` be an orthogonal projection on two neighbouring sites
whose translates on every ring of at least two sites are frustration free. If for some `n > 2` the
smallest nonzero eigenvalue of the open chain of `n` sites is larger than `6 / (n (n + 1))`, the
Hamiltonians on the rings of at least two sites have a spectral gap above the ground energy `0`,
bounded below by one positive constant. arXiv:2011.12127, lines 2194--2197; arXiv:1512.00088,
Theorem `thm:per`. -/
theorem exists_isGapped_translationInvariant_of_six_div_lt
    {P : Matrix (Fin 2 → α) (Fin 2 → α) ℂ} (hP : IsStarProjection P)
    (hff : ∀ (N : ℕ) [NeZero N], 2 ≤ N → groundSpace (translationInvariant N P).hamiltonian 0 ≠ ⊥)
    {n : ℕ} (hn : 2 < n) {γ : ℝ} (hγ : 6 / ((n : ℝ) * (n + 1)) < γ)
    (hOpenGap : HasGapAboveKernel (chainTranslates 2 n P).hamiltonian γ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (N : ℕ) [NeZero N], 2 ≤ N →
      IsGapped (translationInvariant N P).hamiltonian 0 δ := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  have h4 : 0 < (n : ℝ) ^ 2 - 4 := by nlinarith
  obtain ⟨δ, hδ, h⟩ := exists_hasGapAboveKernel_translationInvariant_of_eventual
    (Matrix.nonneg_iff_posSemidef.mp hP.nonneg) (2 * (n - 1))
    (mul_pos (by positivity) (sub_pos.mpr hγ))
    (hasGapAboveKernel_translationInvariant_of_gosset_mozgunov hP hn hOpenGap)
  exact ⟨δ, hδ, fun N _ hN ↦ ⟨hff N hN, fun μ hμ ↦ by simpa using h N μ hμ⟩⟩

end ManyBody.Interaction
