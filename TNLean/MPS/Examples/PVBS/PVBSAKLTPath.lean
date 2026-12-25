/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.AKLT.AKLT
public import TNLean.MPS.Examples.PVBS.PVBSMultiSpecies
import QICLean.Analysis.Norm.MatrixToEuclidean
import QICLean.Algebra.Combinatorics.TupleEquiv
import QICLean.ManyBody.Hamiltonian.KernelGap
import TNLean.MPS.Examples.AKLT.AKLTParentHamiltonian
import TNLean.MPS.Examples.PVBS.PVBSMultiSpeciesOpenGap
import TNLean.MPS.ParentHamiltonian.Continuity.OpenGapContinuity
import TNLean.MPS.ParentHamiltonian.Interaction.IntersectionParentGap
import TNLean.MPS.ParentHamiltonian.ParentInteraction.OpenHamiltonian
import TNLean.MPS.ParentHamiltonian.ParentInteraction.Transport

/-!
# A gapped path from the AKLT model to a product vacuum with boundary states

Bachmann and Nachtergaele (arXiv:1212.3718, Section 6; announced in arXiv:1112.4097) join the
nearest-neighbour projection of the AKLT model to that of the two-species PVBS model by a path of
projections of rank five. With `x = f(s)` and `k = g(s) sin s / cos² s`, where
`g(s)² + f(s)² cos² s = 1`, the projection has the range spanned by
\(e_+e_+\), \(e_-e_-\), \(e_+e_0+x\,e_0e_+\), \(e_0e_-+x\,e_-e_0\) and
\(e_+e_-+k\,e_0e_0+x^2e_-e_+\). The basis vectors \(e_0,e_+,e_-\) are `0`, `1`, `2` here.

For `s > 0` the local kernel is the two-site ground space of a tensor with the pattern of the AKLT
tensor, whose words of length two span the matrix algebra, and the gap of the open chains follows
from the intersection property. At `s = 0` one matrix of this tensor vanishes; there the model is
the PVBS model with parameters `-1/f(0)`, `-f(0)`, one on each side of the unit circle. The kernel
of every open chain has dimension four at all `s`, so the two gaps combine to a uniform one.

## Main results

* `MPSTensor.exists_uniform_isGapped_akltPVBSPath`: one gap for all lengths and all `s`.
* `MPSTensor.finrank_ker_akltPVBSPath`: the ground space of every open chain is four-dimensional.
* `MPSTensor.akltPVBSLocalMatrix_zero_eq`, `MPSTensor.akltPVBSLocalMatrix_one_two_eq`: the ends of
  the path.

The infinite-volume consequences drawn in the source (automorphic equivalence of the ground
states) are not formalized.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix ComplexOrder

namespace MPSTensor

/-! ### The rank-five projection -/

/-- The five vectors spanning the range of the local projection, as columns
(arXiv:1212.3718, equation (G2)). -/
def akltPVBSVector (x k : ℝ) : Matrix (Fin 2 → Fin 3) (Fin 5) ℂ := fun σ j ↦
  (![!![0, 0, 0; 0, 1, 0; 0, 0, 0], !![0, 0, 0; 0, 0, 0; 0, 0, 1],
    !![0, (x : ℂ), 0; 1, 0, 0; 0, 0, 0], !![0, 0, 1; 0, 0, 0; (x : ℂ), 0, 0],
    !![(k : ℂ), 0, 0; 0, 0, 1; 0, (x : ℂ) ^ 2, 0]] : Fin 5 → Matrix (Fin 3) (Fin 3) ℂ)
    j (σ 0) (σ 1)

/-- The squared norms of the five vectors. -/
def akltPVBSNormSq (x k : ℝ) : Fin 5 → ℝ :=
  ![1, 1, 1 + x ^ 2, 1 + x ^ 2, 1 + k ^ 2 + x ^ 4]

/-- The orthogonal projection onto the span of the five vectors. -/
noncomputable def akltPVBSLocalMatrix (x k : ℝ) : Matrix (Fin 2 → Fin 3) (Fin 2 → Fin 3) ℂ :=
  akltPVBSVector x k * diagonal (fun j ↦ ((akltPVBSNormSq x k j)⁻¹ : ℂ)) * (akltPVBSVector x k)ᴴ

private theorem conjTranspose_akltPVBSVector_mul_self (x k : ℝ) :
    (akltPVBSVector x k)ᴴ * akltPVBSVector x k = diagonal fun j ↦ (akltPVBSNormSq x k j : ℂ) := by
  ext i j
  rw [Matrix.mul_apply, sum_cfg_two]
  fin_cases i <;> fin_cases j <;>
    simp [akltPVBSVector, akltPVBSNormSq, Fin.sum_univ_three] <;> ring

private theorem akltPVBSNormSq_ne_zero (x k : ℝ) (j : Fin 5) : akltPVBSNormSq x k j ≠ 0 := by
  fin_cases j <;> first
    | exact one_ne_zero
    | exact (by positivity : 1 + x ^ 2 ≠ 0)
    | exact (by positivity : 1 + k ^ 2 + x ^ 4 ≠ 0)

private theorem conjTranspose_akltPVBSVector_mul_localMatrix (x k : ℝ) :
    (akltPVBSVector x k)ᴴ * akltPVBSLocalMatrix x k = (akltPVBSVector x k)ᴴ := by
  have h : diagonal (fun j ↦ (akltPVBSNormSq x k j : ℂ)) *
      diagonal (fun j ↦ ((akltPVBSNormSq x k j)⁻¹ : ℂ)) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext j
    exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (akltPVBSNormSq_ne_zero x k j))
  rw [akltPVBSLocalMatrix, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    conjTranspose_akltPVBSVector_mul_self, h, Matrix.one_mul]

theorem isStarProjection_akltPVBSLocalMatrix (x k : ℝ) :
    IsStarProjection (akltPVBSLocalMatrix x k) := by
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem]
    nth_rw 1 [akltPVBSLocalMatrix]
    rw [Matrix.mul_assoc, conjTranspose_akltPVBSVector_mul_localMatrix, akltPVBSLocalMatrix]
  · rw [IsSelfAdjoint, star_eq_conjTranspose, akltPVBSLocalMatrix, conjTranspose_mul,
      conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose, Matrix.mul_assoc]
    congr 3
    funext j
    simp

/-- The kernel of the local projection is cut out by the five vectors. -/
theorem akltPVBSLocalMatrix_mulVec_eq_zero_iff (x k : ℝ) (v : (Fin 2 → Fin 3) → ℂ) :
    akltPVBSLocalMatrix x k *ᵥ v = 0 ↔ v ![1, 1] = 0 ∧ v ![2, 2] = 0 ∧
      v ![1, 0] + x * v ![0, 1] = 0 ∧ v ![0, 2] + x * v ![2, 0] = 0 ∧
      v ![1, 2] + k * v ![0, 0] + x ^ 2 * v ![2, 1] = 0 := by
  have h : akltPVBSLocalMatrix x k *ᵥ v = 0 ↔ (akltPVBSVector x k)ᴴ *ᵥ v = 0 := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [← conjTranspose_akltPVBSVector_mul_localMatrix, ← mulVec_mulVec, h, mulVec_zero]
    · rw [akltPVBSLocalMatrix, ← mulVec_mulVec, h, mulVec_zero]
  rw [h, funext_iff]
  simp only [mulVec, dotProduct, sum_cfg_two, conjTranspose_apply]
  simp [Fin.forall_fin_succ, akltPVBSVector, Fin.sum_univ_three]
  grind

theorem continuous_akltPVBSLocalMatrix :
    Continuous fun p : ℝ × ℝ ↦ akltPVBSLocalMatrix p.1 p.2 := by
  have hV : Continuous fun p : ℝ × ℝ ↦ akltPVBSVector p.1 p.2 := by
    refine continuous_matrix fun σ j ↦ ?_
    simp only [akltPVBSVector]
    generalize σ 0 = a
    generalize σ 1 = b
    fin_cases j <;> fin_cases a <;> fin_cases b <;> first
      | exact continuous_const
      | exact Complex.continuous_ofReal.comp continuous_fst
      | exact Complex.continuous_ofReal.comp continuous_snd
      | exact (Complex.continuous_ofReal.comp continuous_fst).pow 2
  have hc : Continuous fun p : ℝ × ℝ ↦ fun j ↦ ((akltPVBSNormSq p.1 p.2 j)⁻¹ : ℂ) := by
    refine continuous_pi fun j ↦ Continuous.inv₀ ?_ fun p ↦
      Complex.ofReal_ne_zero.mpr (akltPVBSNormSq_ne_zero p.1 p.2 j)
    refine Complex.continuous_ofReal.comp ?_
    fin_cases j <;> first
      | exact continuous_const
      | exact continuous_const.add (continuous_fst.pow 2)
      | exact (continuous_const.add (continuous_snd.pow 2)).add (continuous_fst.pow 4)
  exact (hV.matrix_mul hc.matrix_diagonal).matrix_mul hV.matrix_conjTranspose

private theorem isStarProjection_eq_of_mulVec_eq_zero_iff {n : Type*} [Fintype n]
    {P Q : Matrix n n ℂ} (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (h : ∀ v, P *ᵥ v = 0 ↔ Q *ᵥ v = 0) : P = Q := by
  classical
  have key {P Q : Matrix n n ℂ} (hQ : IsStarProjection Q) (h : ∀ v, Q *ᵥ v = 0 → P *ᵥ v = 0) :
      P = P * Q := by
    refine sub_eq_zero.mp (mulVec_injective (funext fun v ↦ ?_))
    have := h ((1 - Q) *ᵥ v) (by
      rw [mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, hQ.isIdempotentElem.eq, sub_self,
        zero_mulVec])
    rwa [mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, ← zero_mulVec v] at this
  have h₁ := congrArg star (key hQ fun v ↦ (h v).2)
  rw [star_mul, hP.isSelfAdjoint.star_eq, hQ.isSelfAdjoint.star_eq] at h₁
  rw [h₁, ← key hP fun v ↦ (h v).1]

/-! ### The ends of the path and the matrix product states inside it -/

/-- For `k = 0` the projection is that of the two-species PVBS model with parameters `-1/x`, `-x`
and exchange phase `-1`. -/
theorem akltPVBSLocalMatrix_zero_eq {x : ℝ} (hx : 0 < x) :
    akltPVBSLocalMatrix x 0 = pvbsMultiLocalMatrix ![-(x : ℂ)⁻¹, -(x : ℂ)]
      (fun i j ↦ if i = j then 1 else -1) := by
  have hη : IsPVBSExchangePhase (fun i j : Fin 2 ↦ if i = j then (1 : ℂ) else -1) :=
    ⟨fun i j ↦ by split_ifs <;> simp, fun i j ↦ by simp only [eq_comm]; split_ifs <;> simp,
      fun i ↦ by simp⟩
  refine isStarProjection_eq_of_mulVec_eq_zero_iff (isStarProjection_akltPVBSLocalMatrix x 0)
    (isStarProjection_pvbsMultiLocalMatrix _ _) fun v ↦ ?_
  rw [akltPVBSLocalMatrix_mulVec_eq_zero_iff, funext_iff]
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hswap (i j : Fin 3) : (![i, j] : Fin 2 → Fin 3) ∘ Equiv.swap 0 1 = ![j, i] := by
    ext k; fin_cases k <;> simp
  have hall (F : (Fin 2 → Fin 3) → Prop) : (∀ σ, F σ) ↔ ∀ i j, F ![i, j] :=
    ⟨fun h i j ↦ h _, fun h σ ↦ by rw [Matrix.eq_vecCons_fin_two σ]; exact h _ _⟩
  rw [hall]
  simp only [pvbsMultiLocalMatrix_mulVec_apply _ hη, hswap]
  have hc {r : ℝ} (hr : 0 < r) : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have h₁ := hc (show 0 < 1 + (x ^ 2)⁻¹ by positivity)
  have h₂ := hc (show 0 < 1 + x ^ 2 by positivity)
  have h₃ := hc (show 0 < (x ^ 2)⁻¹ + 1 by positivity)
  have h₄ := hc (show 0 < (x ^ 2)⁻¹ + x ^ 2 by positivity)
  have h₅ := hc (show 0 < x ^ 2 + 1 by positivity)
  have h₆ := hc (show 0 < x ^ 2 + (x ^ 2)⁻¹ by positivity)
  push_cast at h₁ h₂ h₃ h₄ h₅ h₆
  simp [Fin.forall_fin_succ, pvbsLocalStep, pvbsMultiExtParam, pvbsMultiExtPhase, abs_of_pos hx,
    (show 0 < 1 + (x ^ 2)⁻¹ by positivity).ne', (show 0 < 1 + x ^ 2 by positivity).ne',
    (show 0 < (x ^ 2)⁻¹ + 1 by positivity).ne', (show 0 < (x ^ 2)⁻¹ + x ^ 2 by positivity).ne',
    (show 0 < x ^ 2 + 1 by positivity).ne', (show 0 < x ^ 2 + (x ^ 2)⁻¹ by positivity).ne',
    h₁, h₂, h₃, h₄, h₅, h₆]
  field_simp
  grind

/-- If the local ground space of a tensor is the kernel of the local projection, then the
projection is the parent interaction of the tensor. -/
private theorem akltPVBSLocalMatrix_eq_parentInteraction {x k : ℝ} {A : MPSTensor 3 2}
    (hA : ∀ v, v ∈ groundSpace A 2 ↔ v ![1, 1] = 0 ∧ v ![2, 2] = 0 ∧
      v ![1, 0] + x * v ![0, 1] = 0 ∧ v ![0, 2] + x * v ![2, 0] = 0 ∧
      v ![1, 2] + k * v ![0, 0] + x ^ 2 * v ![2, 1] = 0) :
    akltPVBSLocalMatrix x k = LinearMap.toMatrix' (parentInteraction A 2) := by
  refine isStarProjection_eq_of_mulVec_eq_zero_iff (isStarProjection_akltPVBSLocalMatrix x k)
    (isStarProjection_toMatrix'_parentInteraction A 2) fun v ↦ ?_
  rw [akltPVBSLocalMatrix_mulVec_eq_zero_iff, ← hA v]
  have h := toEuclideanLin_toMatrix'_parentInteraction_apply_eq_zero_iff A 2 (WithLp.toLp 2 v)
  rw [Matrix.toLpLin_apply, WithLp.toLp_eq_zero, mem_map_groundSpace_iff] at h
  exact h.symm

/-- For `x = 1`, `k = 2` the projection is the two-site parent interaction of the AKLT tensor, the
projection onto total spin `2`. -/
theorem akltPVBSLocalMatrix_one_two_eq :
    akltPVBSLocalMatrix 1 2 = LinearMap.toMatrix' (parentInteraction akltTensor 2) :=
  akltPVBSLocalMatrix_eq_parentInteraction fun v ↦ by
    rw [mem_aklt_groundSpace_two_iff]
    push_cast
    grind

/-- The matrices \(w_i(s)\) of the path (arXiv:1212.3718, equation (wMatrices)), transposed, in
the order `0, +, -`. -/
noncomputable def akltPVBSTensor (x g s : ℝ) : MPSTensor 3 2 :=
  akltFamilyTensor (-Real.cos s) (x * Real.cos s) (Real.sin s) (-g)

/-- Inside the path the projection is the parent interaction of the matrices \(w_i(s)\). -/
theorem akltPVBSLocalMatrix_eq_toMatrix'_parentInteraction {x g s : ℝ} (hx : x ≠ 0) (hg : g ≠ 0)
    (hs : Real.sin s ≠ 0) (hc : Real.cos s ≠ 0) :
    akltPVBSLocalMatrix x (g * Real.sin s / Real.cos s ^ 2) =
      LinearMap.toMatrix' (parentInteraction (akltPVBSTensor x g s) 2) :=
  akltPVBSLocalMatrix_eq_parentInteraction fun v ↦ by
    have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
    have hg' : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg
    have hs' : (Real.sin s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
    have hc' : (Real.cos s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
    rw [akltPVBSTensor, mem_groundSpace_two_akltFamilyTensor_iff (neg_ne_zero.mpr hc')
      (mul_ne_zero hx' hc') hs' (neg_ne_zero.mpr hg')]
    push_cast [-Complex.ofReal_sin, -Complex.ofReal_cos]
    generalize (Real.sin s : ℂ) = S at *
    generalize (Real.cos s : ℂ) = C at *
    field_simp
    grind

/-! ### The uniform gap -/

section Path

variable {f g : ℝ → ℝ} {s₀ : ℝ}

/-- The parameters of the PVBS model at the beginning of the path. -/
private theorem akltPVBS_parameters {x : ℝ} (hx : 0 < x) (hx1 : x < 1) (i : Fin 2) :
    ![-(x : ℂ)⁻¹, -(x : ℂ)] i ≠ 0 ∧ ‖![-(x : ℂ)⁻¹, -(x : ℂ)] i‖ ≠ 1 := by
  have := (one_lt_inv₀ hx).mpr hx1
  fin_cases i <;> simp [abs_of_pos hx, hx.ne', hx1.ne]

private theorem akltPVBS_exchangePhase :
    IsPVBSExchangePhase (fun i j : Fin 2 ↦ if i = j then (1 : ℂ) else -1) :=
  ⟨fun i j ↦ by split_ifs <;> simp, fun i j ↦ by simp only [eq_comm]; split_ifs <;> simp,
    fun i ↦ by simp⟩

/-- Either the tensor of the path is available, or `s = 0`. -/
private theorem akltPVBS_ne_zero (hs₀ : s₀ < Real.pi / 2)
    (hf : ∀ s ∈ Set.Icc 0 s₀, 0 < f s ∧ f s ≤ 1)
    (hfg : ∀ s ∈ Set.Icc 0 s₀, g s ^ 2 + f s ^ 2 * Real.cos s ^ 2 = 1) {s : ℝ}
    (hs : s ∈ Set.Icc 0 s₀) (h0 : s ≠ 0) :
    g s ≠ 0 ∧ Real.sin s ≠ 0 ∧ Real.cos s ≠ 0 := by
  have hpos : 0 < s := lt_of_le_of_ne hs.1 h0.symm
  have hsin : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [hs.2, Real.pi_pos])
  have hcos : 0 < Real.cos s :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [hs.2]⟩
  refine ⟨fun hg ↦ ?_, hsin.ne', hcos.ne'⟩
  have h := hfg s hs
  rw [hg] at h
  have h1 : f s ^ 2 ≤ 1 := pow_le_one₀ (hf s hs).1.le (hf s hs).2
  nlinarith [Real.sin_sq_add_cos_sq s, pow_pos hsin 2, sq_nonneg (Real.cos s)]

variable (hs₀ : s₀ < Real.pi / 2) (hf : ∀ s ∈ Set.Icc 0 s₀, 0 < f s ∧ f s ≤ 1) (hf0 : f 0 < 1)
  (hfg : ∀ s ∈ Set.Icc 0 s₀, g s ^ 2 + f s ^ 2 * Real.cos s ^ 2 = 1)
include hs₀ hf hf0 hfg

/-- **The ground spaces along the path.** Every open chain of `N ≥ 2` sites on the path from the
PVBS model to the AKLT model has a four-dimensional kernel (arXiv:1212.3718, Section 6). -/
theorem finrank_ker_akltPVBSPath {s : ℝ} (hs : s ∈ Set.Icc 0 s₀) {N : ℕ} (hN : 2 ≤ N) :
    Module.finrank ℂ (LinearMap.ker (toEuclideanLin (Interaction.chainTranslates 2 N
      (akltPVBSLocalMatrix (f s) (g s * Real.sin s / Real.cos s ^ 2))).hamiltonian)) = 4 := by
  have hx := (hf s hs).1
  rcases eq_or_ne s 0 with rfl | h0
  · rw [Real.sin_zero, mul_zero, zero_div, akltPVBSLocalMatrix_zero_eq hx]
    exact finrank_ker_pvbsMultiOpenInteraction_of_le
      (fun i ↦ (akltPVBS_parameters hx hf0 i).1) akltPVBS_exchangePhase hN
  · obtain ⟨hg, hsin, hcos⟩ := akltPVBS_ne_zero hs₀ hf hfg hs h0
    have hc := Complex.ofReal_ne_zero.mpr hcos
    have ha := neg_ne_zero.mpr hc
    have hd := mul_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne') hc
    have hb := Complex.ofReal_ne_zero.mpr hsin
    have hc' := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hg)
    have hinj := isNBlkInjective_two_akltFamilyTensor ha hd hb hc'
    rw [akltPVBSLocalMatrix_eq_toMatrix'_parentInteraction hx.ne' hg hsin hcos]
    refine (congrArg (fun K : Submodule ℂ _ ↦ Module.finrank ℂ K)
      (ker_hamiltonian_parentChainInteraction_eq_of_intersection two_pos hinj
        (fun _ ↦ mem_groundSpace_three_akltFamilyTensor ha hd hb hc') hN)).trans ?_
    rw [map_groundSpace_finrank_eq_of_isNBlkInjective
      (Kraus.isNBlkInjective_of_le (by norm_num) hinj hN)]
    norm_num

/-- At a fixed point of the path the open chains have one gap for all lengths. -/
private theorem exists_pos_hasGapAboveKernel_akltPVBSPath {s : ℝ} (hs : s ∈ Set.Icc 0 s₀) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ N : ℕ, 2 ≤ N → HasGapAboveKernel (Interaction.chainTranslates 2 N
      (akltPVBSLocalMatrix (f s) (g s * Real.sin s / Real.cos s ^ 2))).hamiltonian γ := by
  have hx := (hf s hs).1
  rcases eq_or_ne s 0 with rfl | h0
  · obtain ⟨γ, hγ, hgap⟩ := exists_pos_isGapped_pvbsMultiOpen
      (fun i ↦ (akltPVBS_parameters hx hf0 i).2) akltPVBS_exchangePhase
    refine ⟨γ, hγ, fun N hN ↦ ?_⟩
    rw [Real.sin_zero, mul_zero, zero_div, akltPVBSLocalMatrix_zero_eq hx]
    exact (isGapped_zero_iff.mp (hgap hN)).2
  · obtain ⟨hg, hsin, hcos⟩ := akltPVBS_ne_zero hs₀ hf hfg hs h0
    have hc := Complex.ofReal_ne_zero.mpr hcos
    have ha := neg_ne_zero.mpr hc
    have hd := mul_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne') hc
    have hb := Complex.ofReal_ne_zero.mpr hsin
    have hc' := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hg)
    rw [akltPVBSLocalMatrix_eq_toMatrix'_parentInteraction hx.ne' hg hsin hcos]
    exact exists_hamiltonian_parentChainInteraction_gap_of_intersection two_pos
      (isNBlkInjective_two_akltFamilyTensor ha hd hb hc')
      fun _ ↦ mem_groundSpace_three_akltFamilyTensor ha hd hb hc'

/-- **A gapped path from the PVBS model to the AKLT model** (arXiv:1212.3718, Section 6). Let
`0 < f ≤ 1` and `g` be continuous on `[0, s₀]`, `s₀ < π / 2`, with `f(0) < 1` and
`g(s)² + f(s)² cos² s = 1`. The open chains with the projections `h(s)` have ground energy zero and
one positive gap for all `s` and all lengths `N ≥ 2`. The source has `f(0) = 1/√2`, `f(s₀) = 1`,
`sin² s₀ = 2/3`; then `h(s₀)` is the AKLT projection (`akltPVBSLocalMatrix_one_two_eq`). -/
theorem exists_uniform_isGapped_akltPVBSPath (hfc : ContinuousOn f (Set.Icc 0 s₀))
    (hgc : ContinuousOn g (Set.Icc 0 s₀)) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ s ∈ Set.Icc 0 s₀, ∀ N : ℕ, 2 ≤ N →
      IsGapped (Interaction.chainTranslates 2 N
        (akltPVBSLocalMatrix (f s) (g s * Real.sin s / Real.cos s ^ 2))).hamiltonian 0 γ := by
  have hcos (s) (hs : s ∈ Set.Icc 0 s₀) : Real.cos s ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1, Real.pi_pos],
      by linarith [hs.2]⟩).ne'
  have hk : ContinuousOn (fun s ↦ g s * Real.sin s / Real.cos s ^ 2) (Set.Icc 0 s₀) :=
    (hgc.mul Real.continuousOn_sin).div (Real.continuousOn_cos.pow 2) hcos
  have hcont : ContinuousOn
      (fun s ↦ akltPVBSLocalMatrix (f s) (g s * Real.sin s / Real.cos s ^ 2)) (Set.Icc 0 s₀) :=
    Continuous.comp_continuousOn (g := fun p : ℝ × ℝ ↦ akltPVBSLocalMatrix p.1 p.2)
      (f := fun s ↦ (f s, g s * Real.sin s / Real.cos s ^ 2)) continuous_akltPVBSLocalMatrix
      (hfc.prodMk hk)
  obtain ⟨γ, hγ, hgap⟩ := Interaction.exists_uniform_hasGapAboveKernel_chainTranslates
    isCompact_Icc (fun s _ ↦ isStarProjection_akltPVBSLocalMatrix _ _) hcont one_le_two
    (fun N hN s hs t ht ↦ (finrank_ker_akltPVBSPath hs₀ hf hf0 hfg hs hN).trans
      (finrank_ker_akltPVBSPath hs₀ hf hf0 hfg ht hN).symm)
    fun s hs ↦ exists_pos_hasGapAboveKernel_akltPVBSPath hs₀ hf hf0 hfg hs
  refine ⟨γ, hγ, fun s hs N hN ↦ isGapped_zero_iff.mpr ⟨fun h ↦ ?_, hgap s hs N hN⟩⟩
  have h4 := finrank_ker_akltPVBSPath hs₀ hf hf0 hfg hs hN
  rw [← groundSpace_zero, h, finrank_bot] at h4
  exact absurd h4 (by norm_num)

end Path

end MPSTensor
