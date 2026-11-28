/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Analysis.Real.ComplexSqrt
import QICLean.Circuit.Model.UnitaryRing
import QICLean.Analysis.Isometry.UnitaryExpectation
import QICLean.Circuit.Protocol.WeightedGHZ
import TNLean.MPS.Preparation.Circuit.StateApproximationError

/-!
# A circuit obstruction to changing GHZ sector weights

A nearest-neighbour unitary circuit of depth `T` on a ring of `N > 4T + 4` qubits
cannot convert `(2|0ᴺ⟩ + |1ᴺ⟩)/√5` to the balanced GHZ vector with overlap error
below `9/5000`. The error is `1 - |⟨ψ|φ⟩|`, as in arXiv:2307.01696v2, eq. (7).

This is a quantitative qualification of the discussion and outlook's informal
same-phase conversion remark: a common degenerate parent groundspace alone does
not determine the selected-vector conversion problem. It imposes no claim about
phase definitions that include coherent sector-weight compatibility, and concerns
unitary circuits without measurements or uncounted gates.

A unit vector prepared in depth `T` has zero connected correlations beyond ring distance `2T`.
The stability bound gives squared target covariance at most `72` times the overlap error,
and hence the lower bound `(2 / 9) (|a|² |b|²)²` for any normalized weighted GHZ target
`a|0ᴺ⟩ + b|1ᴺ⟩` when `N > 4T + 4`. The amplitudes may depend on `N`. These estimates address
the source-rate question in arXiv:2307.01696's inhomogeneous short-range paragraph; the tensor
and positive-part identifications remain open in `docs/paper-gaps/mswc24_inhomogeneous_scope.tex`.
-/

open Matrix QuantumCircuit
open scoped InnerProductSpace

namespace MPSPreparation

variable {N : ℕ} [NeZero N]


/-- A depth-`T` nearest-neighbour unitary cannot change the sector probabilities `(4/5,1/5)`
to `(1/2,1/2)` on a ring with `N > 4T + 4` at overlap error smaller than `9/5000`.
The observable obstruction concerns selected vectors, rather than their common groundspace. -/
theorem ghz_sector_weight_infidelity_lower_bound {T : ℕ}
    {U : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ}
    (hU : IsUnitaryCircuit (Geometry.ring N) T U) (hN : 4 * T + 4 < N) :
    (9 : ℝ) / 5000 ≤ 1 - ‖⟪
      (WithLp.toLp 2 (U *ᵥ ghzState (ι := Fin N)
        ![2 / (Real.sqrt 5 : ℂ), 1 / (Real.sqrt 5 : ℂ)]) :
          EuclideanSpace ℂ (Fin N → Fin 2)),
      WithLp.toLp 2 (ghzState (ι := Fin N) ![Complex.invSqrtTwo, Complex.invSqrtTwo])⟫_ℂ‖ := by
  let a : ℂ := 2 / (Real.sqrt 5 : ℂ)
  let b : ℂ := 1 / (Real.sqrt 5 : ℂ)
  let ψ := U *ᵥ ghzState (ι := Fin N) ![a, b]
  let φ := ghzState (ι := Fin N) ![Complex.invSqrtTwo, Complex.invSqrtTwo]
  have ha : ‖a‖ ^ 2 = (4 : ℝ) / 5 := by
    norm_num [a, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt]
  have hb : ‖b‖ ^ 2 = (1 : ℝ) / 5 := by
    norm_num [b, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt]
  have hstar (z : ℂ) : star z * z = (‖z‖ ^ 2 : ℝ) := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.sq_norm]
  have hab : star a * a + star b * b = 1 := by rw [hstar, hstar, ha, hb]; norm_num
  have hbal : star Complex.invSqrtTwo * Complex.invSqrtTwo +
      star Complex.invSqrtTwo * Complex.invSqrtTwo = 1 := by
    simp only [Complex.star_invSqrtTwo, Complex.invSqrtTwo_mul_self]
    norm_num
  have hψ : ‖(WithLp.toLp 2 ψ : EuclideanSpace ℂ (Fin N → Fin 2))‖ = 1 :=
    (Matrix.norm_eq_of_mulVec_eq hU.mem_unitaryGroup rfl).trans (norm_ghzState_two hab)
  have hφ : ‖(WithLp.toLp 2 φ : EuclideanSpace ℂ (Fin N → Fin 2))‖ = 1 :=
    norm_ghzState_two hbal
  obtain ⟨i, j, k, hsep, hk⟩ := ManyBody.exists_isGraphSeparated_cycleGraph_singletons_notMem hN
  have hRR' : Disjoint ((Geometry.ring N).neighbourhood^[T] {i})
      ((Geometry.ring N).neighbourhood^[T] {j}) := by
    rw [Geometry.iterate_neighbourhood_ring, Geometry.iterate_neighbourhood_ring]
    exact hsep.disjoint_graphNeighborhood
  have hcover : ∃ k, k ∉ (Geometry.ring N).neighbourhood^[T] {i} ∪
      (Geometry.ring N).neighbourhood^[T] {j} := by
    refine ⟨k, ?_⟩
    rw [Geometry.iterate_neighbourhood_ring, Geometry.iterate_neighbourhood_ring]
    exact hk
  let Z (l : Fin N) : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
    diagonal (fun σ => if σ l = 0 then 1 else -1)
  have hZu (l : Fin N) : Z l ∈ unitary _ := by
    rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose]
    simp only [Z, diagonal_conjTranspose, diagonal_mul_diagonal]
    convert (diagonal_one : diagonal (fun _ : Fin N → Fin 2 => (1 : ℂ)) = 1) using 1
    congr 1
    funext σ
    split_ifs with h <;> simp [h]
  have hZs (l : Fin N) : Z l ∈ ManyBody.supportedOperators (fun _ ↦ Fin 2) {l} :=
    ManyBody.diagonal_mem_supportedOperators fun σ τ h ↦ by
      simp only [h l (Finset.mem_singleton_self l)]
  have hcov := norm_covariance_mulVec_ghzState_two_le Geometry.ring_cost_pos hU hRR' hcover
    (hZs i) (hZs j) (hZu i) (hZu j) hab
  have hcov' : ‖star ψ ⬝ᵥ ((Z i * Z j) *ᵥ ψ) -
      star ψ ⬝ᵥ (Z i *ᵥ ψ) * star ψ ⬝ᵥ (Z j *ᵥ ψ)‖ ≤ 16 / 25 :=
    hcov.trans_eq (by rw [ha, hb]; norm_num)
  have hZφ (l : Fin N) : star φ ⬝ᵥ (Z l *ᵥ φ) = 0 := by
    change star (ghzState (ι := Fin N) ![Complex.invSqrtTwo, Complex.invSqrtTwo]) ⬝ᵥ
      (diagonal (fun σ : Fin N → Fin 2 => if σ l = 0 then (1 : ℂ) else -1) *ᵥ
        ghzState (ι := Fin N) ![Complex.invSqrtTwo, Complex.invSqrtTwo]) = 0
    rw [dotProduct_ghzState_diagonal_mulVec, Fin.sum_univ_two]
    simp [Complex.invSqrtTwo_mul_self]
  have hZZφ : star φ ⬝ᵥ ((Z i * Z j) *ᵥ φ) = 1 := by
    change star (ghzState (ι := Fin N) ![Complex.invSqrtTwo, Complex.invSqrtTwo]) ⬝ᵥ
      ((diagonal _ * diagonal _) *ᵥ
        ghzState (ι := Fin N) ![Complex.invSqrtTwo, Complex.invSqrtTwo]) = 1
    rw [diagonal_mul_diagonal, dotProduct_ghzState_diagonal_mulVec, Fin.sum_univ_two]
    norm_num [Complex.invSqrtTwo_mul_self]
  obtain ⟨c, hc, heq⟩ := exists_norm_sub_smul_sq_eq hψ hφ
  have hcφ : ‖(WithLp.toLp 2 (c • φ) : EuclideanSpace ℂ (Fin N → Fin 2))‖ = 1 := by
    change ‖c • (WithLp.toLp 2 φ : EuclideanSpace ℂ (Fin N → Fin 2))‖ = 1
    rw [norm_smul, hc, hφ, mul_one]
  let η := ‖(WithLp.toLp 2 ψ - c • WithLp.toLp 2 φ :
    EuclideanSpace ℂ (Fin N → Fin 2))‖
  have hdiff := norm_covariance_sub_le hψ hcφ (hZu i) (hZu j)
  simp only [star_smul_dotProduct_mulVec_smul hc, hZφ, hZZφ, mul_zero, sub_zero] at hdiff
  have htri : (1 : ℝ) ≤ 16 / 25 + 6 * η := by
    generalize star ψ ⬝ᵥ ((Z i * Z j) *ᵥ ψ) - star ψ ⬝ᵥ (Z i *ᵥ ψ) * star ψ ⬝ᵥ (Z j *ᵥ ψ) = C
      at hcov' hdiff
    calc
      1 = ‖C - (C - 1)‖ := by simp
      _ ≤ ‖C‖ + ‖C - 1‖ := norm_sub_le _ _
      _ ≤ 16 / 25 + 6 * η := add_le_add hcov' hdiff
  have hη : (3 : ℝ) / 50 ≤ η := by linarith
  have hηsq : (9 : ℝ) / 2500 ≤ η ^ 2 := by nlinarith [sq_nonneg (η - 3 / 50)]
  change (9 : ℝ) / 5000 ≤ 1 - ‖⟪WithLp.toLp 2 ψ, WithLp.toLp 2 φ⟫_ℂ‖
  change η ^ 2 = _ at heq
  linarith

/-- A distant connected correlation in a target unit vector has squared modulus
at most `72` times its overlap error with any unit vector prepared in depth `T`.
The supports must be separated by more than `2T` in the ring geometry.

This uses the light-cone argument of arXiv:2307.01696, Supplemental Material,
proof of Theorem 1, with the overlap error of main-text eq. (7). -/
theorem norm_covariance_sq_le_overlap_error_of_isPreparedInDepth {T : ℕ}
    {ψ φ : (Fin N → Fin 2) → ℂ} (hprep : IsPreparedInDepth (Geometry.ring N) T ψ)
    (hψ : ‖(WithLp.toLp 2 ψ : EuclideanSpace ℂ (Fin N → Fin 2))‖ = 1)
    (hφ : ‖(WithLp.toLp 2 φ : EuclideanSpace ℂ (Fin N → Fin 2))‖ = 1)
    {X Y : Finset (Fin N)} (hXY : ManyBody.IsGraphSeparated (SimpleGraph.cycleGraph N) X Y (2 * T))
    {A B : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ}
    (hA : A ∈ ManyBody.supportedOperators (fun _ ↦ Fin 2) X)
    (hB : B ∈ ManyBody.supportedOperators (fun _ ↦ Fin 2) Y)
    (hAu : A ∈ unitary _) (hBu : B ∈ unitary _) :
    ‖(star φ ⬝ᵥ ((A * B) *ᵥ φ)) - (star φ ⬝ᵥ (A *ᵥ φ)) * (star φ ⬝ᵥ (B *ᵥ φ))‖ ^ 2 ≤
      72 * (1 - ‖⟪(WithLp.toLp 2 ψ : EuclideanSpace ℂ (Fin N → Fin 2)),
        WithLp.toLp 2 φ⟫_ℂ‖) := by
  have hnorm : star ψ ⬝ᵥ ψ = 1 := by
    rw [dotProduct_comm]
    change ⟪(WithLp.toLp 2 ψ : EuclideanSpace ℂ (Fin N → Fin 2)),
      WithLp.toLp 2 ψ⟫_ℂ = 1
    rw [inner_self_eq_norm_sq_to_K, hψ]
    norm_num
  have hfactor := hprep.dotProduct_mul_eq_of_isGraphSeparated hnorm hXY hA hB
  obtain ⟨c, hc, heq⟩ := exists_norm_sub_smul_sq_eq hψ hφ
  have hcφ : ‖(WithLp.toLp 2 (c • φ) : EuclideanSpace ℂ (Fin N → Fin 2))‖ = 1 := by
    change ‖c • (WithLp.toLp 2 φ : EuclideanSpace ℂ (Fin N → Fin 2))‖ = 1
    rw [norm_smul, hc, hφ, mul_one]
  have hdiff := norm_covariance_sub_le hψ hcφ hAu hBu
  simp only [star_smul_dotProduct_mulVec_smul hc, hfactor, sub_self, zero_sub, norm_neg] at hdiff
  change ‖(star φ ⬝ᵥ ((A * B) *ᵥ φ)) - (star φ ⬝ᵥ (A *ᵥ φ)) * (star φ ⬝ᵥ (B *ᵥ φ))‖ ≤
    6 * ‖(WithLp.toLp 2 ψ - c • WithLp.toLp 2 φ :
      EuclideanSpace ℂ (Fin N → Fin 2))‖ at hdiff
  have hsquare := (sq_le_sq₀
    (norm_nonneg ((star φ ⬝ᵥ ((A * B) *ᵥ φ)) - (star φ ⬝ᵥ (A *ᵥ φ)) * (star φ ⬝ᵥ (B *ᵥ φ))))
    (by positivity)).mpr hdiff
  nlinarith

/-- On a ring with `N > 4T + 4`, approximation of a normalized weighted GHZ vector
`a|0ᴺ⟩ + b|1ᴺ⟩` by a unit vector prepared in depth `T` has overlap error at least
`(2 / 9) (|a|² |b|²)²`. The amplitudes may depend on `N`.

This is a quantitative obstruction to an accuracy-uniform conclusion from the
qualitative convergence assumption in arXiv:2307.01696's inhomogeneous paragraph;
it does not assume normality of a fixed translation-invariant tensor. -/
theorem weightedGHZ_infidelity_lower_bound_of_isPreparedInDepth {T : ℕ}
    {ψ : (Fin N → Fin 2) → ℂ} (hprep : IsPreparedInDepth (Geometry.ring N) T ψ)
    (hψ : ‖(WithLp.toLp 2 ψ : EuclideanSpace ℂ (Fin N → Fin 2))‖ = 1)
    (hN : 4 * T + 4 < N) {a b : ℂ} (hab : star a * a + star b * b = 1) :
    (2 : ℝ) / 9 * (‖a‖ ^ 2 * ‖b‖ ^ 2) ^ 2 ≤
      1 - ‖⟪(WithLp.toLp 2 ψ : EuclideanSpace ℂ (Fin N → Fin 2)),
        WithLp.toLp 2 (ghzState (ι := Fin N) ![a, b])⟫_ℂ‖ := by
  obtain ⟨i, j, _, hsep, _⟩ := ManyBody.exists_isGraphSeparated_cycleGraph_singletons_notMem hN
  let Z (l : Fin N) : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
    diagonal (fun σ => if σ l = 0 then 1 else -1)
  have hZu (l : Fin N) : Z l ∈ unitary _ := by
    rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose]
    simp only [Z, diagonal_conjTranspose, diagonal_mul_diagonal]
    convert (diagonal_one : diagonal (fun _ : Fin N → Fin 2 => (1 : ℂ)) = 1) using 1
    congr 1
    funext σ
    split_ifs with h <;> simp [h]
  have hZs (l : Fin N) : Z l ∈ ManyBody.supportedOperators (fun _ ↦ Fin 2) {l} :=
    ManyBody.diagonal_mem_supportedOperators fun σ τ h ↦ by
      simp only [h l (Finset.mem_singleton_self l)]
  let φ := ghzState (ι := Fin N) ![a, b]
  have hZφ (l : Fin N) : star φ ⬝ᵥ (Z l *ᵥ φ) = star a * a - star b * b := by
    change star (ghzState (ι := Fin N) ![a, b]) ⬝ᵥ
      (diagonal _ *ᵥ ghzState (ι := Fin N) ![a, b]) = _
    rw [dotProduct_ghzState_diagonal_mulVec, Fin.sum_univ_two]
    simp [sub_eq_add_neg]
  have hZZφ : star φ ⬝ᵥ ((Z i * Z j) *ᵥ φ) = 1 := by
    change star (ghzState (ι := Fin N) ![a, b]) ⬝ᵥ
      ((diagonal _ * diagonal _) *ᵥ ghzState (ι := Fin N) ![a, b]) = _
    rw [diagonal_mul_diagonal, dotProduct_ghzState_diagonal_mulVec, Fin.sum_univ_two]
    simpa using hab
  have hstar (z : ℂ) : star z * z = (‖z‖ ^ 2 : ℝ) := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.sq_norm]
  have hcov : star φ ⬝ᵥ ((Z i * Z j) *ᵥ φ) -
      (star φ ⬝ᵥ (Z i *ᵥ φ)) * (star φ ⬝ᵥ (Z j *ᵥ φ)) =
      ((4 * ‖a‖ ^ 2 * ‖b‖ ^ 2 : ℝ) : ℂ) := by
    rw [hZZφ, hZφ, hZφ]
    calc
      _ = 4 * (star a * a) * (star b * b) := by
        linear_combination -(star a * a + star b * b + 1) * hab
      _ = _ := by rw [hstar, hstar]; push_cast; ring
  have hbound := norm_covariance_sq_le_overlap_error_of_isPreparedInDepth hprep hψ
    (norm_ghzState_two hab) hsep (hZs i) (hZs j) (hZu i) (hZu j)
  change ‖star φ ⬝ᵥ ((Z i * Z j) *ᵥ φ) -
    (star φ ⬝ᵥ (Z i *ᵥ φ)) * (star φ ⬝ᵥ (Z j *ᵥ φ))‖ ^ 2 ≤ _ at hbound
  rw [hcov, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ 4 * ‖a‖ ^ 2 * ‖b‖ ^ 2)] at hbound
  nlinarith

end MPSPreparation
