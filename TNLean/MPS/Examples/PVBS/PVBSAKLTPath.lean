/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.AKLT.AKLT
public import TNLean.MPS.Examples.PVBS.PVBSMultiSpecies
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import QICLean.Analysis.Norm.MatrixToEuclidean
import QICLean.Algebra.Combinatorics.TupleEquiv
import QICLean.ManyBody.Hamiltonian.KernelGap
import TNLean.Algebra.ReducedProjectionSumGap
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
* `MPSTensor.akltPVBSPath_endpoints_and_uniform_gap`, `MPSTensor.exists_gapped_path_pvbs_aklt`:
  the path joins the PVBS and AKLT models.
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

/-- The entries of the projection depend smoothly on `x` and `k`. -/
theorem contDiff_akltPVBSLocalMatrix_apply {m : WithTop ℕ∞} (σ τ : Fin 2 → Fin 3) :
    ContDiff ℝ m fun p : ℝ × ℝ ↦ akltPVBSLocalMatrix p.1 p.2 σ τ := by
  have hV (σ j) : ContDiff ℝ m fun p : ℝ × ℝ ↦ akltPVBSVector p.1 p.2 σ j := by
    simp only [akltPVBSVector]
    have hx : ContDiff ℝ m fun p : ℝ × ℝ ↦ (p.1 : ℂ) := Complex.ofRealCLM.contDiff.comp contDiff_fst
    have hk : ContDiff ℝ m fun p : ℝ × ℝ ↦ (p.2 : ℂ) := Complex.ofRealCLM.contDiff.comp contDiff_snd
    generalize σ 0 = a
    generalize σ 1 = b
    fin_cases j <;> fin_cases a <;> fin_cases b <;> first
      | exact contDiff_const
      | exact hx
      | exact hk
      | exact hx.pow 2
  have hN (j) : ContDiff ℝ m fun p : ℝ × ℝ ↦ ((akltPVBSNormSq p.1 p.2 j)⁻¹ : ℂ) := by
    simp only [← Complex.ofReal_inv]
    refine Complex.ofRealCLM.contDiff.comp (ContDiff.inv ?_ fun p ↦ ?_)
    · fin_cases j <;> first
        | exact contDiff_const
        | exact contDiff_const.add (contDiff_fst.pow 2)
        | exact (contDiff_const.add (contDiff_snd.pow 2)).add (contDiff_fst.pow 4)
    · exact akltPVBSNormSq_ne_zero p.1 p.2 j
  simp only [akltPVBSLocalMatrix, Matrix.mul_apply (M := _ * diagonal _), Matrix.mul_diagonal,
    conjTranspose_apply]
  exact ContDiff.sum fun j _ ↦ ((hV σ j).mul (hN j)).mul (Complex.conjCLE.contDiff.comp (hV τ j))

theorem continuous_akltPVBSLocalMatrix :
    Continuous fun p : ℝ × ℝ ↦ akltPVBSLocalMatrix p.1 p.2 :=
  continuous_matrix fun σ τ ↦ (contDiff_akltPVBSLocalMatrix_apply (m := 0) σ τ).continuous

/-! ### The ends of the path and the matrix product states inside it -/

/-- For `k = 0` the projection is that of the two-species PVBS model with parameters `-1/x`, `-x`
and exchange phase `-1`. -/
theorem akltPVBSLocalMatrix_zero_eq {x : ℝ} (hx : 0 < x) :
    akltPVBSLocalMatrix x 0 = pvbsMultiLocalMatrix ![-(x : ℂ)⁻¹, -(x : ℂ)]
      (fun i j ↦ if i = j then 1 else -1) := by
  have hη : IsPVBSExchangePhase (fun i j : Fin 2 ↦ if i = j then (1 : ℂ) else -1) :=
    ⟨fun i j ↦ by split_ifs <;> simp, fun i j ↦ by simp only [eq_comm]; split_ifs <;> simp,
      fun i ↦ by simp⟩
  refine (isStarProjection_akltPVBSLocalMatrix x 0).eq_of_mulVec_eq_zero_iff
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
    akltPVBSLocalMatrix x k = LinearMap.toMatrix' (parentInteraction A 2) :=
  eq_toMatrix'_parentInteraction_of_mulVec_eq_zero_iff A
    (isStarProjection_akltPVBSLocalMatrix x k) fun v ↦
      (akltPVBSLocalMatrix_mulVec_eq_zero_iff x k v).trans (hA v).symm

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

private theorem continuousOn_akltPVBSPath (hs₀ : s₀ < Real.pi / 2)
    (hfc : ContinuousOn f (Set.Icc 0 s₀)) (hgc : ContinuousOn g (Set.Icc 0 s₀)) :
    ContinuousOn (fun s ↦ akltPVBSLocalMatrix (f s) (g s * Real.sin s / Real.cos s ^ 2))
      (Set.Icc 0 s₀) :=
  Continuous.comp_continuousOn (g := fun p : ℝ × ℝ ↦ akltPVBSLocalMatrix p.1 p.2)
    (f := fun s ↦ (f s, g s * Real.sin s / Real.cos s ^ 2)) continuous_akltPVBSLocalMatrix
    (hfc.prodMk ((hgc.mul Real.continuousOn_sin).div (Real.continuousOn_cos.pow 2) fun s hs ↦
      pow_ne_zero 2 (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hs.1, Real.pi_pos], by linarith [hs.2]⟩).ne'))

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
one positive gap for all `s` and all lengths `N ≥ 2`. -/
theorem exists_uniform_isGapped_akltPVBSPath (hfc : ContinuousOn f (Set.Icc 0 s₀))
    (hgc : ContinuousOn g (Set.Icc 0 s₀)) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ s ∈ Set.Icc 0 s₀, ∀ N : ℕ, 2 ≤ N →
      IsGapped (Interaction.chainTranslates 2 N
        (akltPVBSLocalMatrix (f s) (g s * Real.sin s / Real.cos s ^ 2))).hamiltonian 0 γ := by
  obtain ⟨γ, hγ, hgap⟩ := Interaction.exists_uniform_hasGapAboveKernel_chainTranslates
    isCompact_Icc (fun s _ ↦ isStarProjection_akltPVBSLocalMatrix _ _)
    (continuousOn_akltPVBSPath hs₀ hfc hgc) one_le_two
    (fun N hN s hs t ht ↦ (finrank_ker_akltPVBSPath hs₀ hf hf0 hfg hs hN).trans
      (finrank_ker_akltPVBSPath hs₀ hf hf0 hfg ht hN).symm)
    fun s hs ↦ exists_pos_hasGapAboveKernel_akltPVBSPath hs₀ hf hf0 hfg hs
  refine ⟨γ, hγ, fun s hs N hN ↦ isGapped_zero_iff.mpr ⟨fun h ↦ ?_, hgap s hs N hN⟩⟩
  have h4 := finrank_ker_akltPVBSPath hs₀ hf hf0 hfg hs hN
  rw [← groundSpace_zero, h, finrank_bot] at h4
  exact absurd h4 (by norm_num)

end Path

/-- **The path of arXiv:1212.3718 between the PVBS and AKLT models** (Section 6). Let
`s₀ = arcsin √(2/3)`, let `0 < f ≤ 1` be continuous on `[0, s₀]` with `f(0) = 1/√2` and
`f(s₀) = 1`, and `g = √(1 - f² cos²)`. The projections `h(s)` form a continuous path from the
two-species PVBS model with parameters `-√2`, `-1/√2` and exchange phase `-1` to the AKLT model,
and the open chains have one positive gap for all `s` and all lengths `N ≥ 2`. The source also
takes `f` increasing and continuously differentiable; see `contDiffOn_akltPVBSPath`. -/
theorem akltPVBSPath_endpoints_and_uniform_gap {s₀ : ℝ} (hs₀ : s₀ = Real.arcsin √(2 / 3))
    {f : ℝ → ℝ} (hfc : ContinuousOn f (Set.Icc 0 s₀)) (hf : ∀ s ∈ Set.Icc 0 s₀, 0 < f s ∧ f s ≤ 1)
    (hf0 : f 0 = (√2)⁻¹) (hf1 : f s₀ = 1) {h : ℝ → Matrix (Fin 2 → Fin 3) (Fin 2 → Fin 3) ℂ}
    (hh : ∀ s, h s = akltPVBSLocalMatrix (f s)
      (√(1 - f s ^ 2 * Real.cos s ^ 2) * Real.sin s / Real.cos s ^ 2)) :
    ContinuousOn h (Set.Icc 0 s₀) ∧
      h 0 = pvbsMultiLocalMatrix ![-(√2 : ℂ), -(√2 : ℂ)⁻¹] (fun i j ↦ if i = j then 1 else -1) ∧
      h s₀ = LinearMap.toMatrix' (parentInteraction akltTensor 2) ∧
      ∃ γ : ℝ, 0 < γ ∧ ∀ s ∈ Set.Icc 0 s₀, ∀ N : ℕ, 2 ≤ N →
        IsGapped (Interaction.chainTranslates 2 N (h s)).hamiltonian 0 γ := by
  obtain rfl : h = _ := funext hh
  have h1 : √(2 / 3 : ℝ) < 1 := (Real.sqrt_lt' one_pos).mpr (by norm_num)
  have hlt : s₀ < Real.pi / 2 := hs₀ ▸ Real.arcsin_lt_pi_div_two.mpr h1
  have hsin : Real.sin s₀ = √(2 / 3) := by
    rw [hs₀, Real.sin_arcsin (by linarith [Real.sqrt_nonneg (2 / 3 : ℝ)]) h1.le]
  have hsq : Real.sin s₀ ^ 2 = 2 / 3 := by rw [hsin, Real.sq_sqrt (by norm_num)]
  have hcos : Real.cos s₀ ^ 2 = 1 / 3 := by linarith [Real.sin_sq_add_cos_sq s₀]
  have h2 : 1 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hfg (s) (hs : s ∈ Set.Icc 0 s₀) :
      √(1 - f s ^ 2 * Real.cos s ^ 2) ^ 2 + f s ^ 2 * Real.cos s ^ 2 = 1 := by
    rw [Real.sq_sqrt (sub_nonneg.mpr ((mul_le_of_le_one_left (sq_nonneg _)
      (pow_le_one₀ (hf s hs).1.le (hf s hs).2)).trans (Real.cos_sq_le_one s))), sub_add_cancel]
  have hgc : ContinuousOn (fun s ↦ √(1 - f s ^ 2 * Real.cos s ^ 2)) (Set.Icc 0 s₀) :=
    (continuousOn_const.sub ((hfc.pow 2).mul (Real.continuousOn_cos.pow 2))).sqrt
  refine ⟨continuousOn_akltPVBSPath hlt hfc hgc, ?_, ?_,
    exists_uniform_isGapped_akltPVBSPath hlt hf (hf0 ▸ inv_lt_one_of_one_lt₀ h2) hfg hfc hgc⟩
  · simp only [Real.sin_zero, mul_zero, zero_div, hf0]
    rw [akltPVBSLocalMatrix_zero_eq (by positivity)]
    simp
  · rw [← akltPVBSLocalMatrix_one_two_eq]
    simp only [hf1, hcos, hsin]
    rw [show (1 - 1 ^ 2 * (1 / 3) : ℝ) = 2 / 3 by norm_num, ← sq, Real.sq_sqrt (by norm_num)]
    norm_num

/-- If `|f| ≤ 1`, `|f(0)| < 1` and `f` is of class `C^m` on `[0, s₀]`, `s₀ < π / 2`, then the
entries of the projections `h(s)`, with `g = √(1 - f² cos²)`, are of class `C^m`
(arXiv:1212.3718, Section 6, the lemma on the smoothness of the Hamiltonians, where `m = 1`). -/
theorem contDiffOn_akltPVBSPath {m : WithTop ℕ∞} {s₀ : ℝ} (hs₀ : s₀ < Real.pi / 2) {f : ℝ → ℝ}
    (hfm : ContDiffOn ℝ m f (Set.Icc 0 s₀)) (hf : ∀ s ∈ Set.Icc 0 s₀, |f s| ≤ 1)
    (hf0 : |f 0| < 1) (σ τ : Fin 2 → Fin 3) :
    ContDiffOn ℝ m (fun s ↦ akltPVBSLocalMatrix (f s)
      (√(1 - f s ^ 2 * Real.cos s ^ 2) * Real.sin s / Real.cos s ^ 2) σ τ) (Set.Icc 0 s₀) := by
  have hcos (s) (hs : s ∈ Set.Icc 0 s₀) : 0 < Real.cos s :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1, Real.pi_pos], by linarith [hs.2]⟩
  have hc : ContDiffOn ℝ m (fun s ↦ Real.cos s ^ 2) (Set.Icc 0 s₀) :=
    (Real.contDiff_cos.pow 2).contDiffOn
  have hlt (s) (hs : s ∈ Set.Icc 0 s₀) : f s ^ 2 * Real.cos s ^ 2 < 1 := by
    rcases hs.1.eq_or_lt with rfl | h0
    · simpa using (sq_lt_one_iff_abs_lt_one _).mpr hf0
    · have hsin := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [hs.2, Real.pi_pos])
      have hle : f s ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr (hf s hs)
      nlinarith [Real.sin_sq_add_cos_sq s, pow_pos hsin 2, sq_nonneg (Real.cos s)]
  have hg : ContDiffOn ℝ m (fun s ↦ √(1 - f s ^ 2 * Real.cos s ^ 2)) (Set.Icc 0 s₀) :=
    ContDiffOn.sqrt (contDiffOn_const.sub ((hfm.pow 2).mul hc)) fun s hs ↦
      (sub_pos.mpr (hlt s hs)).ne'
  have hk := (hg.mul Real.contDiff_sin.contDiffOn).div hc fun s hs ↦
    pow_ne_zero 2 (hcos s hs).ne'
  have h := contDiff_akltPVBSLocalMatrix_apply (m := m) σ τ
  generalize akltPVBSLocalMatrix = M at h ⊢
  exact h.comp_contDiffOn (hfm.prodMk hk)

/-- The hypotheses of `akltPVBSPath_endpoints_and_uniform_gap` hold for the affine function `f`:
the two-species PVBS model with parameters `-√2`, `-1/√2` and the AKLT model are joined by a
continuous path of nearest-neighbour projections with one gap for all open chains. -/
theorem exists_gapped_path_pvbs_aklt :
    ∃ h : ℝ → Matrix (Fin 2 → Fin 3) (Fin 2 → Fin 3) ℂ, ContinuousOn h (Set.Icc 0 1) ∧
      h 0 = pvbsMultiLocalMatrix ![-(√2 : ℂ), -(√2 : ℂ)⁻¹] (fun i j ↦ if i = j then 1 else -1) ∧
      h 1 = LinearMap.toMatrix' (parentInteraction akltTensor 2) ∧
      (∀ t, IsStarProjection (h t)) ∧
      ∃ γ : ℝ, 0 < γ ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ N : ℕ, 2 ≤ N →
        IsGapped (Interaction.chainTranslates 2 N (h t)).hamiltonian 0 γ := by
  set s₀ := Real.arcsin √(2 / 3) with hs₀
  have hpos : 0 < s₀ := Real.arcsin_pos.mpr (by positivity)
  have h2 : (√2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.le_sqrt_of_sq_le (by norm_num))
  have h0 : 0 < (√2)⁻¹ := by positivity
  have hmem (s) (hs : s ∈ Set.Icc 0 s₀) : 0 ≤ s / s₀ ∧ s / s₀ ≤ 1 :=
    ⟨div_nonneg hs.1 hpos.le, (div_le_one hpos).mpr hs.2⟩
  obtain ⟨hc, hz, ho, γ, hγ, hgap⟩ := akltPVBSPath_endpoints_and_uniform_gap hs₀
    (f := fun s ↦ (√2)⁻¹ + (1 - (√2)⁻¹) * (s / s₀)) (by fun_prop)
    (fun s hs ↦ ⟨by nlinarith [hmem s hs], by nlinarith [hmem s hs]⟩) (by simp)
    (by simp [hpos.ne']) fun _ ↦ rfl
  have hmaps (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : t * s₀ ∈ Set.Icc 0 s₀ :=
    ⟨mul_nonneg ht.1 hpos.le, mul_le_of_le_one_left hpos.le ht.2⟩
  exact ⟨fun t ↦ _, hc.comp (f := fun t ↦ t * s₀) (by fun_prop) hmaps, by simpa using hz,
    by simpa using ho, fun _ ↦ isStarProjection_akltPVBSLocalMatrix _ _, γ, hγ,
    fun t ht ↦ hgap _ (hmaps t ht)⟩

end MPSTensor
