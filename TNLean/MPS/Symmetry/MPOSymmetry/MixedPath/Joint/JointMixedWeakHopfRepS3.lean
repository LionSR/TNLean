/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Analysis.Real.ComplexSqrt
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedWeakHopfObstruction
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedWeakHopfWeightedAxioms

/-!
# Weighted C*-weak-Hopf realization on the `Rep(S₃)` regular module

Constructs the concrete non-invertible unequal-dimension realization of the weighted
Böhm--Nill--Szlachányi (BNS) C\*-weak-Hopf axioms on the regular module of `Rep(S₃)`
(`r = s = 3`, bond dimensions `d = (1, 2, 1)`, physical dimension `|S₃| = 6`, Frobenius--Perron
weights `w = (1, 2, 1)`), and proves the sharp separation against the unweighted path:

* `repS3RegularFusionBase`: `JointMixedFusionBase 3 3 6 6 repS3Dim repS3Dim` built from monomial
  unitary irreps of `S₃` and real Clebsch--Gordan isometries.
* `repS3RegularFrobeniusReciprocity`: `WeightedFrobeniusReciprocity repS3RegularFusionBase
  repS3Weight` with all reciprocity signs equal to `+1`.
* `repS3Regular_isBNSWeakHopfData`: all 15 BNS C\*-weak-Hopf axioms hold on the regular module of
  `Rep(S₃)` via `WeightedJointMixedFusionData.weakHopfAxioms_of_weightedFrobeniusReciprocity`.
* `not_exists_jointMixedFusionData_repS3Regular`: no unweighted `JointMixedFusionData` extends
  `repS3RegularFusionBase`, regardless of the dual involution or endpoint gauge data.

## References
* Böhm--Nill--Szlachányi, J. Algebra 221 (1999), 385--438, Definitions 2.1 and 3.1.
* Garre-Rubio--Lootens--Molnár, arXiv:2203.12563v3, Section 5 and Appendix B.
-/

set_option maxSynthPendingDepth 3

open scoped Matrix BigOperators Kronecker ComplexOrder
open MPTensor
open MPOTensor (physicalAdjointTensor mulTensor actTensor)

noncomputable section

namespace MPSTensor.MPOSymmetry

section PrimitiveCubeRoot

private def omega3 : ℂ := ⟨-(1 / 2), Real.sqrt 3 / 2⟩

private theorem omega3_sq : omega3 ^ 2 = ⟨-(1 / 2), -(Real.sqrt 3 / 2)⟩ := by
  apply Complex.ext
  · simp [omega3, pow_two]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  · simp [omega3, pow_two]; ring

private theorem omega3_sq_add_add_one : omega3 ^ 2 + omega3 + 1 = 0 := by
  rw [omega3_sq]; apply Complex.ext
  · simp [omega3]; ring
  · simp [omega3]

private theorem omega3_cube : omega3 ^ 3 = 1 := by
  rw [pow_succ, omega3_sq]; apply Complex.ext
  · simp [omega3]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  · simp [omega3]; ring

private theorem conj_omega3 : starRingEnd ℂ omega3 = omega3 ^ 2 := by
  rw [omega3_sq]; apply Complex.ext <;> simp [omega3]

private theorem conj_omega3_sq : (starRingEnd ℂ omega3) ^ 2 = omega3 := by
  rw [conj_omega3]
  calc (omega3 ^ 2) ^ 2 = omega3 ^ 3 * omega3 := by ring
    _ = omega3 := by rw [omega3_cube, one_mul]

private theorem omega3_mul_sq : omega3 * omega3 ^ 2 = 1 := by
  rw [← pow_succ', omega3_cube]

private theorem omega3_sq_mul : omega3 ^ 2 * omega3 = 1 := by
  rw [← pow_succ, omega3_cube]

private theorem omega3_sq_mul_sq : omega3 ^ 2 * omega3 ^ 2 = omega3 := by
  calc omega3 ^ 2 * omega3 ^ 2 = omega3 ^ 3 * omega3 := by ring
    _ = omega3 := by rw [omega3_cube, one_mul]

private theorem omega3_pow4 : omega3 ^ 4 = omega3 := by
  calc omega3 ^ 4 = omega3 ^ 3 * omega3 := by ring
    _ = omega3 := by rw [omega3_cube, one_mul]

private theorem omega3_pow5 : omega3 ^ 5 = omega3 ^ 2 := by
  calc omega3 ^ 5 = omega3 ^ 3 * omega3 ^ 2 := by ring
    _ = omega3 ^ 2 := by rw [omega3_cube, one_mul]

private theorem omega3_pow6 : omega3 ^ 6 = 1 := by
  calc omega3 ^ 6 = (omega3 ^ 3) ^ 2 := by ring
    _ = 1 := by rw [omega3_cube, one_pow]

private theorem invSqrtTwo_mul_add_self :
    Complex.invSqrtTwo * Complex.invSqrtTwo + Complex.invSqrtTwo * Complex.invSqrtTwo = 1 := by
  rw [Complex.invSqrtTwo_mul_self]; norm_num

private theorem invSqrtTwo_def' : Complex.invSqrt 2 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := rfl

private theorem sqrt_two_mul_invSqrtTwo' :
    ((Real.sqrt 2 : ℝ) : ℂ) * Complex.invSqrtTwo = 1 :=
  Complex.sqrt_mul_invSqrt two_pos

private theorem sum_fin_2x1 {α : Type*} [AddCommMonoid α] (f : Fin (2 * 1) → α) :
    ∑ x, f x = f 0 + f 1 := Fin.sum_univ_two f

private theorem sum_fin_1x2 {α : Type*} [AddCommMonoid α] (f : Fin (1 * 2) → α) :
    ∑ x, f x = f 0 + f 1 := Fin.sum_univ_two f

private theorem sum_fin_2x2 {α : Type*} [AddCommMonoid α] (f : Fin (2 * 2) → α) :
    ∑ x, f x = f 0 + f 1 + f 2 + f 3 := Fin.sum_univ_four f

private theorem fp_mk {m n : ℕ} (a : Fin m) (b : Fin n) :
    finProdFinEquiv (a, b) = ⟨b.1 + n * a.1, (finProdFinEquiv (a, b)).2⟩ :=
  Fin.ext (finProdFinEquiv_apply_val (a, b))

end PrimitiveCubeRoot

section RepS3Definitions

/-- Bond dimensions `(1, 2, 1)` of the three simple objects `(1, σ, ε)` of `Rep(S₃)`. -/
@[reducible] def repS3Dim : Fin 3 → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 1

/-- Positive Frobenius--Perron block weights `w = (1, 2, 1)` on the `Rep(S₃)` regular module. -/
def repS3Weight : Fin 3 → ℝ
  | 0 => 1
  | 1 => 2
  | 2 => 1

private def diag2 (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![a, 0; 0, b]
private def anti2 (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, a; b, 0]

private def repS3Std : Fin 6 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => diag2 1 1
  | 1 => diag2 omega3 (omega3 ^ 2)
  | 2 => diag2 (omega3 ^ 2) omega3
  | 3 => anti2 1 1
  | 4 => anti2 omega3 (omega3 ^ 2)
  | 5 => anti2 (omega3 ^ 2) omega3

/-- Monomial unitary irreducible representations `(1, σ, ε)` of `S₃` on `Fin 6`. -/
def repS3Irrep : ∀ a : Fin 3, MPSTensor 6 (repS3Dim a)
  | 0, _ => 1
  | 1, g => repS3Std g
  | 2, g => if g.1 < 3 then 1 else -1

/-- Diagonal endpoint MPO tensors `O_a(i, j) = δ_{i,j} ρ_a(i)` for `Rep(S₃)`. -/
def repS3MPO (a : Fin 3) : MPOTensor 6 (repS3Dim a) :=
  fun (i, j) ↦ if i = j then repS3Irrep a i else 0

/-- Fusion multiplicities `N_{a,b}^c = M_{a,b,c} ∈ {0, 1}` of `Rep(S₃)`. -/
@[reducible] def repS3Mult : Fin 3 → Fin 3 → Fin 3 → ℕ
  | 0, b, c => if b = c then 1 else 0
  | 1, 0, c => if c = 1 then 1 else 0
  | 1, 1, _ => 1
  | 1, 2, c => if c = 1 then 1 else 0
  | 2, 0, c => if c = 2 then 1 else 0
  | 2, 1, c => if c = 1 then 1 else 0
  | 2, 2, c => if c = 0 then 1 else 0

/-- Real Clebsch--Gordan isometries `W_{a,b}^c` for `Rep(S₃)`, with `W_{σ,ε}^σ = diag(-1, 1)`
so every weighted Frobenius reciprocity sign equals `+1` under the bond gauge `![I₁, σₓ, I₁]`. -/
def repS3CG : ∀ (a b c : Fin 3),
    Fin (repS3Mult a b c) → Matrix (Fin (repS3Dim a * repS3Dim b)) (Fin (repS3Dim c)) ℂ
  | 0, 0, 0, _ => 1
  | 0, 1, 1, _ => 1
  | 0, 2, 2, _ => 1
  | 1, 0, 1, _ => 1
  | 1, 1, 0, _ => !![0; Complex.invSqrtTwo; Complex.invSqrtTwo; 0]
  | 1, 1, 1, _ => !![0, 1; 0, 0; 0, 0; 1, 0]
  | 1, 1, 2, _ => !![0; Complex.invSqrtTwo; -Complex.invSqrtTwo; 0]
  | 1, 2, 1, _ => !![-1, 0; 0, 1]
  | 2, 0, 2, _ => 1
  | 2, 1, 1, _ => !![1, 0; 0, -1]
  | 2, 2, 0, _ => 1
  | 0, 0, 1, μ | 0, 0, 2, μ | 0, 1, 0, μ | 0, 1, 2, μ | 0, 2, 0, μ | 0, 2, 1, μ
  | 1, 0, 0, μ | 1, 0, 2, μ | 1, 2, 0, μ | 1, 2, 2, μ
  | 2, 0, 0, μ | 2, 0, 1, μ | 2, 1, 0, μ | 2, 1, 2, μ | 2, 2, 1, μ | 2, 2, 2, μ => μ.elim0

private def repS3Gauge : ∀ a : Fin 3, Matrix (Fin (repS3Dim a)) (Fin (repS3Dim a)) ℂ
  | 0 => 1
  | 1 => anti2 1 1
  | 2 => 1

end RepS3Definitions

section IrrepProperties

private theorem diag2_unitary {u v : ℂ} (hu : u * starRingEnd ℂ u = 1)
    (hv : v * starRingEnd ℂ v = 1) :
    diag2 u v * (diag2 u v)ᴴ = 1 ∧ (diag2 u v)ᴴ * diag2 u v = 1 := by
  have hu' : starRingEnd ℂ u * u = 1 := by rw [mul_comm]; exact hu
  have hv' : starRingEnd ℂ v * v = 1 := by rw [mul_comm]; exact hv
  constructor <;> (ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;>
    simp [diag2, Matrix.conjTranspose_apply, hu, hv, hu', hv'])

private theorem anti2_unitary {u v : ℂ} (hu : u * starRingEnd ℂ u = 1)
    (hv : v * starRingEnd ℂ v = 1) :
    anti2 u v * (anti2 u v)ᴴ = 1 ∧ (anti2 u v)ᴴ * anti2 u v = 1 := by
  have hu' : starRingEnd ℂ u * u = 1 := by rw [mul_comm]; exact hu
  have hv' : starRingEnd ℂ v * v = 1 := by rw [mul_comm]; exact hv
  constructor <;> (ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;>
    simp [anti2, Matrix.conjTranspose_apply, hu, hv, hu', hv'])

private theorem repS3Irrep_unitary (a : Fin 3) (g : Fin 6) :
    repS3Irrep a g * (repS3Irrep a g)ᴴ = 1 ∧ (repS3Irrep a g)ᴴ * repS3Irrep a g = 1 := by
  have h1 : omega3 * starRingEnd ℂ omega3 = 1 := by rw [conj_omega3, omega3_mul_sq]
  have h2 : omega3 ^ 2 * starRingEnd ℂ (omega3 ^ 2) = 1 := by
    rw [map_pow, conj_omega3_sq, omega3_sq_mul]
  match a with
  | 0 => simp [repS3Irrep]
  | 2 => fin_cases g <;> simp [repS3Irrep]
  | 1 =>
    match g with
    | 0 => exact diag2_unitary (by simp) (by simp)
    | 1 => exact diag2_unitary h1 h2
    | 2 => exact diag2_unitary h2 h1
    | 3 => exact anti2_unitary (by simp) (by simp)
    | 4 => exact anti2_unitary h1 h2
    | 5 => exact anti2_unitary h2 h1

private theorem repS3Gauge_unitary (a : Fin 3) :
    repS3Gauge a * (repS3Gauge a)ᴴ = 1 ∧ (repS3Gauge a)ᴴ * repS3Gauge a = 1 := by
  match a with
  | 0 | 2 => simp [repS3Gauge]
  | 1 => exact anti2_unitary (by simp) (by simp)

private theorem diag2_conj {u v : ℂ} (hu : starRingEnd ℂ u = v) (hv : starRingEnd ℂ v = u) :
    (diag2 u v).map (starRingEnd ℂ) = anti2 1 1 * diag2 u v * (anti2 1 1)ᴴ := by
  ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [diag2, anti2, Matrix.conjTranspose_apply, hu, hv]

private theorem anti2_conj {u v : ℂ} (hu : starRingEnd ℂ u = v) (hv : starRingEnd ℂ v = u) :
    (anti2 u v).map (starRingEnd ℂ) = anti2 1 1 * anti2 u v * (anti2 1 1)ᴴ := by
  ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [anti2, Matrix.conjTranspose_apply, hu, hv]

private theorem repS3Irrep_conj_eq (a : Fin 3) (g : Fin 6) :
    (repS3Irrep a g).map (starRingEnd ℂ) = repS3Gauge a * repS3Irrep a g * (repS3Gauge a)ᴴ := by
  have hc2 : starRingEnd ℂ (omega3 ^ 2) = omega3 := by rw [map_pow, conj_omega3_sq]
  match a with
  | 0 => ext i j; fin_cases i; fin_cases j; simp [repS3Irrep, repS3Gauge]
  | 2 => fin_cases g <;> (ext i j; fin_cases i; fin_cases j; simp [repS3Irrep, repS3Gauge])
  | 1 =>
    match g with
    | 0 => exact diag2_conj (by simp) (by simp)
    | 1 => exact diag2_conj conj_omega3 hc2
    | 2 => exact diag2_conj hc2 conj_omega3
    | 3 => exact anti2_conj (by simp) (by simp)
    | 4 => exact anti2_conj conj_omega3 hc2
    | 5 => exact anti2_conj hc2 conj_omega3

private theorem repS3Irrep_schur_entry (x y : Fin 3) (i j : Fin (repS3Dim x))
    (k l : Fin (repS3Dim y)) :
    ∑ g : Fin 6, ((repS3Dim x : ℂ) / 6 * star (repS3Irrep x g i j)) * repS3Irrep y g k l =
      if h : x = y then
        if i = h ▸ k ∧ j = h ▸ l then 1 else 0
      else 0 := by
  have h1 : omega3 ^ 2 + omega3 + 1 = 0 := omega3_sq_add_add_one
  match x, y with
  | 0, 0 => fin_cases i; fin_cases j; fin_cases k; fin_cases l; simp [repS3Irrep]
  | 0, 2 | 2, 0 =>
    fin_cases i; fin_cases j; fin_cases k; fin_cases l; simp [repS3Irrep, Fin.sum_univ_six]
  | 2, 2 =>
    fin_cases i; fin_cases j; fin_cases k; fin_cases l
    simp [repS3Irrep, Fin.sum_univ_six]; norm_num
  | 0, 1 =>
    fin_cases i; fin_cases j; fin_cases k <;> fin_cases l <;>
      (simp [repS3Irrep, repS3Std, diag2, anti2, Fin.sum_univ_six];
        linear_combination (1 / 6) * h1)
  | 1, 0 =>
    fin_cases i <;> fin_cases j <;>
      (fin_cases k; fin_cases l;
        simp [repS3Irrep, repS3Std, diag2, anti2, Fin.sum_univ_six, conj_omega3];
        ring_nf; rw [omega3_pow4]; linear_combination (1 / 3) * h1)
  | 2, 1 =>
    fin_cases i; fin_cases j; fin_cases k <;> fin_cases l
    · simp [repS3Irrep, repS3Std, diag2, anti2, Fin.sum_univ_six]; linear_combination (1 / 6) * h1
    · simp [repS3Irrep, repS3Std, diag2, anti2, Fin.sum_univ_six]; linear_combination -(1 / 6) * h1
    · simp [repS3Irrep, repS3Std, diag2, anti2, Fin.sum_univ_six]; linear_combination -(1 / 6) * h1
    · simp [repS3Irrep, repS3Std, diag2, anti2, Fin.sum_univ_six]; linear_combination (1 / 6) * h1
  | 1, 2 =>
    fin_cases i <;> fin_cases j <;>
      (fin_cases k; fin_cases l;
        simp [repS3Irrep, repS3Std, diag2, anti2, Fin.sum_univ_six, conj_omega3];
        ring_nf; rw [omega3_pow4];
        first | linear_combination (1 / 3) * h1 | linear_combination -(1 / 3) * h1)
  | 1, 1 =>
    have h1' : (1 / 3 : ℂ) + omega3 * (1 / 3) + omega3 ^ 2 * (1 / 3) = 0 := by
      linear_combination (1 / 3) * h1
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [repS3Irrep, repS3Std, diag2, anti2, Fin.sum_univ_six, conj_omega3]
    all_goals
      ring_nf
      simp only [omega3_cube, omega3_pow4, omega3_pow5, omega3_pow6, h1']
      try ring

private theorem repS3Irrep_schur (x : Fin 3) (i j : Fin (repS3Dim x)) :
    ∑ g : Fin 6, ((repS3Dim x : ℂ) / 6 * star (repS3Irrep x g i j)) •
      (fun y ↦ repS3Irrep y g) = Pi.single x (Matrix.single i j 1) := by
  funext y; ext k l
  rw [Finset.sum_apply, Matrix.sum_apply]
  have h := repS3Irrep_schur_entry x y i j k l
  by_cases hxy : x = y
  · subst hxy; simpa [Pi.single_eq_same, Matrix.single_apply, smul_eq_mul] using h
  · simpa [Pi.single_eq_of_ne (Ne.symm hxy), hxy, smul_eq_mul] using h

private theorem repS3Irrep_wordTupleSpanTop : MPSTensor.WordTupleSpanTop repS3Irrep 1 := by
  rw [MPSTensor.wordTupleSpanTop_one_iff]
  refine top_unique fun X _ ↦ ?_
  have hmem (x : Fin 3) (i j : Fin (repS3Dim x)) :
      Pi.single x (Matrix.single i j (1 : ℂ)) ∈
        Submodule.span ℂ (Set.range fun g : Fin 6 ↦ fun y ↦ repS3Irrep y g) := by
    rw [← repS3Irrep_schur x i j]
    exact Submodule.sum_mem _ fun g _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
  have hX : X = ∑ x : Fin 3, ∑ i : Fin (repS3Dim x), ∑ j : Fin (repS3Dim x),
      X x i j • Pi.single x (Matrix.single i j (1 : ℂ)) := by
    funext y; ext k l
    simp only [Finset.sum_apply, Matrix.sum_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single y (fun x _ hxy ↦ by simp [Pi.single_eq_of_ne (Ne.symm hxy)])
      (by simp)]
    simp only [Pi.single_eq_same, Matrix.single_apply]
    rw [Finset.sum_eq_single k (fun i _ hik ↦ by simp [hik]) (by simp),
      Finset.sum_eq_single l (fun j _ hjl ↦ by simp [hjl]) (by simp)]
    simp
  rw [hX]
  exact Submodule.sum_mem _ fun x _ ↦ Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (hmem x i j)

private theorem repS3MPO_isNormal (a : Fin 3) : Kraus.IsNormal (repS3MPO a) := by
  refine Kraus.IsInjective.isNormal (top_unique fun X _ ↦ ?_)
  have hmem (i j : Fin (repS3Dim a)) :
      Matrix.single i j (1 : ℂ) ∈ Submodule.span ℂ (Set.range (repS3MPO a)) := by
    have h := congrFun (repS3Irrep_schur a i j) a
    rw [Pi.single_eq_same] at h; rw [← h, Finset.sum_apply]
    exact Submodule.sum_mem _ fun g _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(g, g), by simp [repS3MPO]⟩)
  have hX : X = ∑ i, ∑ j, X i j • Matrix.single i j (1 : ℂ) := by
    ext k l
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k (fun i _ hik ↦ by simp [hik]) (by simp),
      Finset.sum_eq_single l (fun j _ hjl ↦ by simp [hjl]) (by simp)]
    simp
  rw [hX]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (hmem i j)

private theorem repS3MPO_blocksNotGaugePhaseEquiv :
    MPSTensor.BlocksNotGaugePhaseEquiv repS3MPO := by
  intro a b hab hdim ⟨X, ζ, _, hX⟩
  have h02 : (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) := by
    fin_cases a <;> fin_cases b <;> simp at hab hdim ⊢
  have eval_eq (h0 : repS3MPO 0 (0, 0) = 1) (h20 : repS3MPO 2 (0, 0) = 1)
      (h03 : repS3MPO 0 (3, 3) = 1) (h23 : repS3MPO 2 (3, 3) = -1) :
      ∀ {c₁ c₂ : Fin 3} (hc : repS3Dim c₁ = repS3Dim c₂)
        (Y : GL (Fin (repS3Dim c₂)) ℂ) (ξ : ℂ),
        (∀ p, repS3MPO c₂ p = ξ • ((Y : Matrix _ _ ℂ) *
          cast (congr_arg (fun k ↦ MPTensor (Fin 6 × Fin 6) (Fin k)) hc) (repS3MPO c₁) p *
          ((Y⁻¹ : GL _ ℂ) : Matrix _ _ ℂ))) →
        (c₁ = 0 ∧ c₂ = 2) ∨ (c₁ = 2 ∧ c₂ = 0) → False := by
    rintro c₁ c₂ hc Y ξ hY (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · have ha := hY (0, 0); have hb := hY (3, 3)
      simp only [h0, h20, h03, h23, cast_eq, Matrix.mul_one, ← Units.val_mul, mul_inv_cancel,
        Units.val_one] at ha hb
      have h1 := congrFun (congrFun ha 0) 0; have h2 := congrFun (congrFun hb 0) 0
      simp only [Matrix.one_apply_eq, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul,
        mul_one] at h1 h2
      norm_num [← h1] at h2
    · have ha := hY (0, 0); have hb := hY (3, 3)
      simp only [h0, h20, h03, h23, cast_eq, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul,
        ← Units.val_mul, mul_inv_cancel, Units.val_one] at ha hb
      have h1 := congrFun (congrFun ha 0) 0; have h2 := congrFun (congrFun hb 0) 0
      simp only [Matrix.one_apply_eq, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul,
        mul_one, mul_neg] at h1 h2
      norm_num [← h1] at h2
  exact eval_eq (by simp [repS3MPO, repS3Irrep]) (by simp [repS3MPO, repS3Irrep])
    (by simp [repS3MPO, repS3Irrep]) (by simp [repS3MPO, repS3Irrep]) hdim X ζ hX h02

end IrrepProperties

section ClebschGordanProperties

private theorem repS3CG_retract (a b c : Fin 3) (μ : Fin (repS3Mult a b c)) :
    (repS3CG a b c μ)ᴴ * repS3CG a b c μ = 1 := by
  match a, b, c with
  | 0, 0, 0 | 0, 1, 1 | 0, 2, 2 | 1, 0, 1 | 2, 0, 2 | 2, 2, 0 => simp [repS3CG]
  | 1, 2, 1 =>
    ext i j; rw [Matrix.mul_apply, sum_fin_2x1]
    fin_cases i <;> fin_cases j <;> simp [repS3CG, Matrix.conjTranspose_apply]
  | 2, 1, 1 =>
    ext i j; rw [Matrix.mul_apply, sum_fin_1x2]
    fin_cases i <;> fin_cases j <;> simp [repS3CG, Matrix.conjTranspose_apply]
  | 1, 1, 0 =>
    ext i j; rw [Matrix.mul_apply, sum_fin_2x2]; fin_cases i; fin_cases j
    simp [repS3CG, Matrix.conjTranspose_apply, invSqrtTwo_mul_add_self]
  | 1, 1, 1 =>
    ext i j; rw [Matrix.mul_apply, sum_fin_2x2]
    fin_cases i <;> fin_cases j <;> simp [repS3CG, Matrix.conjTranspose_apply]
  | 1, 1, 2 =>
    ext i j; rw [Matrix.mul_apply, sum_fin_2x2]; fin_cases i; fin_cases j
    simp [repS3CG, Matrix.conjTranspose_apply, invSqrtTwo_mul_add_self]
  | 0, 0, 1 | 0, 0, 2 | 0, 1, 0 | 0, 1, 2 | 0, 2, 0 | 0, 2, 1
  | 1, 0, 0 | 1, 0, 2 | 1, 2, 0 | 1, 2, 2
  | 2, 0, 0 | 2, 0, 1 | 2, 1, 0 | 2, 1, 2 | 2, 2, 1 | 2, 2, 2 => exact μ.elim0

private theorem repS3CG_orth (a b c₁ c₂ : Fin 3) (μ₁ : Fin (repS3Mult a b c₁))
    (μ₂ : Fin (repS3Mult a b c₂))
    (hne : (⟨c₁, μ₁⟩ : Σ c, Fin (repS3Mult a b c)) ≠ ⟨c₂, μ₂⟩) :
    (repS3CG a b c₁ μ₁)ᴴ * repS3CG a b c₂ μ₂ = 0 := by
  have hcne : c₁ ≠ c₂ := by
    rintro rfl; exact hne (by congr 1; exact Fin.ext (by
      have hle : repS3Mult a b c₁ ≤ 1 := by fin_cases a <;> fin_cases b <;> fin_cases c₁ <;> decide
      omega))
  match a, b, c₁, c₂ with
  | 1, 1, 0, 1 | 1, 1, 1, 0 | 1, 1, 0, 2 | 1, 1, 2, 0 | 1, 1, 1, 2 | 1, 1, 2, 1 =>
    ext i j; rw [Matrix.mul_apply, sum_fin_2x2]
    fin_cases i <;> fin_cases j <;> simp [repS3CG, Matrix.conjTranspose_apply]
  | 0, 0, 0, 0 | 0, 1, 1, 1 | 0, 2, 2, 2 | 1, 0, 1, 1 | 1, 1, 0, 0 | 1, 1, 1, 1 | 1, 1, 2, 2
  | 1, 2, 1, 1 | 2, 0, 2, 2 | 2, 1, 1, 1 | 2, 2, 0, 0 => exact (hcne rfl).elim
  | 0, 0, 1, _ | 0, 0, 2, _ | 0, 1, 0, _ | 0, 1, 2, _ | 0, 2, 0, _ | 0, 2, 1, _
  | 1, 0, 0, _ | 1, 0, 2, _ | 1, 2, 0, _ | 1, 2, 2, _
  | 2, 0, 0, _ | 2, 0, 1, _ | 2, 1, 0, _ | 2, 1, 2, _ | 2, 2, 1, _ | 2, 2, 2, _ => exact μ₁.elim0
  | 0, 0, 0, 1 | 0, 0, 0, 2 | 0, 1, 1, 0 | 0, 1, 1, 2 | 0, 2, 2, 0 | 0, 2, 2, 1
  | 1, 0, 1, 0 | 1, 0, 1, 2 | 1, 2, 1, 0 | 1, 2, 1, 2
  | 2, 0, 2, 0 | 2, 0, 2, 1 | 2, 1, 1, 0 | 2, 1, 1, 2 | 2, 2, 0, 1 | 2, 2, 0, 2 => exact μ₂.elim0

private theorem repS3CG_complete (a b : Fin 3) :
    ∑ c : Fin 3, ∑ μ : Fin (repS3Mult a b c), repS3CG a b c μ * (repS3CG a b c μ)ᴴ = 1 := by
  match a, b with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 2, 0 | 2, 2 => simp [Fin.sum_univ_three, repS3CG]
  | 1, 2 | 2, 1 =>
    ext i j
    simp only [Matrix.sum_apply, Fin.sum_univ_three, Fin.sum_univ_one, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [repS3CG]
  | 1, 1 =>
    ext i j
    simp only [Matrix.sum_apply, Fin.sum_univ_three, Fin.sum_univ_one, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [repS3CG, invSqrtTwo_mul_add_self]

private theorem kron_diag2_intertwine_110 {u v : ℂ} (huv : u * v = 1) :
    ((diag2 u v) ⊗ₖ (diag2 u v)).submatrix finProdFinEquiv.symm finProdFinEquiv.symm *
      (!![0; Complex.invSqrtTwo; Complex.invSqrtTwo; 0] : Matrix (Fin (2 * 2)) (Fin 1) ℂ) =
      (!![0; Complex.invSqrtTwo; Complex.invSqrtTwo; 0] : Matrix (Fin (2 * 2)) (Fin 1) ℂ) *
        (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  have hvu : v * u = 1 := by rw [mul_comm]; exact huv
  ext i j; rw [Matrix.mul_apply, sum_fin_2x2, Matrix.mul_apply, Fin.sum_univ_one]
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, finProdFinEquiv_symm_apply]
  fin_cases i <;> fin_cases j <;>
    simp [diag2, Fin.divNat, Fin.modNat, Matrix.one_apply, huv, hvu]

private theorem kron_anti2_intertwine_110 {u v : ℂ} (huv : u * v = 1) :
    ((anti2 u v) ⊗ₖ (anti2 u v)).submatrix finProdFinEquiv.symm finProdFinEquiv.symm *
      (!![0; Complex.invSqrtTwo; Complex.invSqrtTwo; 0] : Matrix (Fin (2 * 2)) (Fin 1) ℂ) =
      (!![0; Complex.invSqrtTwo; Complex.invSqrtTwo; 0] : Matrix (Fin (2 * 2)) (Fin 1) ℂ) *
        (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  have hvu : v * u = 1 := by rw [mul_comm]; exact huv
  ext i j; rw [Matrix.mul_apply, sum_fin_2x2, Matrix.mul_apply, Fin.sum_univ_one]
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, finProdFinEquiv_symm_apply]
  fin_cases i <;> fin_cases j <;>
    simp [anti2, Fin.divNat, Fin.modNat, Matrix.one_apply, huv, hvu]

private theorem kron_diag2_intertwine_112 {u v : ℂ} (huv : u * v = 1) :
    ((diag2 u v) ⊗ₖ (diag2 u v)).submatrix finProdFinEquiv.symm finProdFinEquiv.symm *
      (!![0; Complex.invSqrtTwo; -Complex.invSqrtTwo; 0] : Matrix (Fin (2 * 2)) (Fin 1) ℂ) =
      (!![0; Complex.invSqrtTwo; -Complex.invSqrtTwo; 0] : Matrix (Fin (2 * 2)) (Fin 1) ℂ) *
        (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  have hvu : v * u = 1 := by rw [mul_comm]; exact huv
  ext i j; rw [Matrix.mul_apply, sum_fin_2x2, Matrix.mul_apply, Fin.sum_univ_one]
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, finProdFinEquiv_symm_apply]
  fin_cases i <;> fin_cases j <;>
    simp [diag2, Fin.divNat, Fin.modNat, Matrix.one_apply, huv, hvu]

private theorem kron_anti2_intertwine_112 {u v : ℂ} (huv : u * v = 1) :
    ((anti2 u v) ⊗ₖ (anti2 u v)).submatrix finProdFinEquiv.symm finProdFinEquiv.symm *
      (!![0; Complex.invSqrtTwo; -Complex.invSqrtTwo; 0] : Matrix (Fin (2 * 2)) (Fin 1) ℂ) =
      (!![0; Complex.invSqrtTwo; -Complex.invSqrtTwo; 0] : Matrix (Fin (2 * 2)) (Fin 1) ℂ) *
        (-1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  have hvu : v * u = 1 := by rw [mul_comm]; exact huv
  ext i j; rw [Matrix.mul_apply, sum_fin_2x2, Matrix.mul_apply, Fin.sum_univ_one]
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, finProdFinEquiv_symm_apply]
  fin_cases i <;> fin_cases j <;>
    simp [anti2, Fin.divNat, Fin.modNat, huv, hvu]

private theorem kron_diag2_intertwine_111 {u v : ℂ} (hu : u * u = v) (hv : v * v = u) :
    ((diag2 u v) ⊗ₖ (diag2 u v)).submatrix finProdFinEquiv.symm finProdFinEquiv.symm *
      (!![0, 1; 0, 0; 0, 0; 1, 0] : Matrix (Fin (2 * 2)) (Fin 2) ℂ) =
      (!![0, 1; 0, 0; 0, 0; 1, 0] : Matrix (Fin (2 * 2)) (Fin 2) ℂ) * diag2 u v := by
  ext i j; rw [Matrix.mul_apply, sum_fin_2x2, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, finProdFinEquiv_symm_apply]
  fin_cases i <;> fin_cases j <;> simp [diag2, Fin.divNat, Fin.modNat, hu, hv]

private theorem kron_anti2_intertwine_111 {u v : ℂ} (hu : u * u = v) (hv : v * v = u) :
    ((anti2 u v) ⊗ₖ (anti2 u v)).submatrix finProdFinEquiv.symm finProdFinEquiv.symm *
      (!![0, 1; 0, 0; 0, 0; 1, 0] : Matrix (Fin (2 * 2)) (Fin 2) ℂ) =
      (!![0, 1; 0, 0; 0, 0; 1, 0] : Matrix (Fin (2 * 2)) (Fin 2) ℂ) * anti2 u v := by
  ext i j; rw [Matrix.mul_apply, sum_fin_2x2, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, finProdFinEquiv_symm_apply]
  fin_cases i <;> fin_cases j <;> simp [anti2, Fin.divNat, Fin.modNat, hu, hv]

private theorem kron_121_diag {u v : ℂ} :
    ((diag2 u v) ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)).submatrix
        finProdFinEquiv.symm finProdFinEquiv.symm *
      (!![-1, 0; 0, 1] : Matrix (Fin (2 * 1)) (Fin 2) ℂ) =
      (!![-1, 0; 0, 1] : Matrix (Fin (2 * 1)) (Fin 2) ℂ) * diag2 u v := by
  ext i j; rw [Matrix.mul_apply, sum_fin_2x1, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, finProdFinEquiv_symm_apply]
  fin_cases i <;> fin_cases j <;> simp [diag2, Fin.divNat, Fin.modNat, Matrix.one_apply]

private theorem kron_121_anti {u v : ℂ} :
    ((anti2 u v) ⊗ₖ (-1 : Matrix (Fin 1) (Fin 1) ℂ)).submatrix
        finProdFinEquiv.symm finProdFinEquiv.symm *
      (!![-1, 0; 0, 1] : Matrix (Fin (2 * 1)) (Fin 2) ℂ) =
      (!![-1, 0; 0, 1] : Matrix (Fin (2 * 1)) (Fin 2) ℂ) * anti2 u v := by
  ext i j; rw [Matrix.mul_apply, sum_fin_2x1, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, finProdFinEquiv_symm_apply]
  fin_cases i <;> fin_cases j <;> simp [anti2, Fin.divNat, Fin.modNat]

private theorem kron_211_diag {u v : ℂ} :
    ((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ (diag2 u v)).submatrix
        finProdFinEquiv.symm finProdFinEquiv.symm *
      (!![1, 0; 0, -1] : Matrix (Fin (1 * 2)) (Fin 2) ℂ) =
      (!![1, 0; 0, -1] : Matrix (Fin (1 * 2)) (Fin 2) ℂ) * diag2 u v := by
  ext i j; rw [Matrix.mul_apply, sum_fin_1x2, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, finProdFinEquiv_symm_apply]
  fin_cases i <;> fin_cases j <;> simp [diag2, Fin.divNat, Fin.modNat, Matrix.one_apply]

private theorem kron_211_anti {u v : ℂ} :
    ((-1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ (anti2 u v)).submatrix
        finProdFinEquiv.symm finProdFinEquiv.symm *
      (!![1, 0; 0, -1] : Matrix (Fin (1 * 2)) (Fin 2) ℂ) =
      (!![1, 0; 0, -1] : Matrix (Fin (1 * 2)) (Fin 2) ℂ) * anti2 u v := by
  ext i j; rw [Matrix.mul_apply, sum_fin_1x2, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, finProdFinEquiv_symm_apply]
  fin_cases i <;> fin_cases j <;> simp [anti2, Fin.divNat, Fin.modNat]

private theorem repS3CG_intertwine (a b c : Fin 3) (μ : Fin (repS3Mult a b c)) (g : Fin 6) :
    ((repS3Irrep a g) ⊗ₖ (repS3Irrep b g)).submatrix finProdFinEquiv.symm finProdFinEquiv.symm *
      repS3CG a b c μ = repS3CG a b c μ * repS3Irrep c g := by
  have hsq : omega3 * omega3 = omega3 ^ 2 := (pow_two omega3).symm
  match a, b, c with
  | 0, 0, 0 | 0, 2, 2 | 2, 0, 2 | 2, 2, 0 =>
    fin_cases g <;> (ext i j; fin_cases i; fin_cases j; simp [repS3Irrep, repS3CG])
  | 0, 1, 1 =>
    ext i j; rw [Matrix.mul_apply, sum_fin_1x2, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, finProdFinEquiv_symm_apply]
    fin_cases i <;> fin_cases j <;>
      simp [repS3Irrep, repS3CG, Fin.divNat, Fin.modNat, Matrix.one_apply]
  | 1, 0, 1 =>
    ext i j; rw [Matrix.mul_apply, sum_fin_2x1, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, finProdFinEquiv_symm_apply]
    fin_cases i <;> fin_cases j <;>
      simp [repS3Irrep, repS3CG, Fin.divNat, Fin.modNat, Matrix.one_apply]
  | 1, 2, 1 =>
    match g with
    | 0 => exact kron_121_diag
    | 1 => exact kron_121_diag
    | 2 => exact kron_121_diag
    | 3 => exact kron_121_anti
    | 4 => exact kron_121_anti
    | 5 => exact kron_121_anti
  | 2, 1, 1 =>
    match g with
    | 0 => exact kron_211_diag
    | 1 => exact kron_211_diag
    | 2 => exact kron_211_diag
    | 3 => exact kron_211_anti
    | 4 => exact kron_211_anti
    | 5 => exact kron_211_anti
  | 1, 1, 0 =>
    match g with
    | 0 => exact kron_diag2_intertwine_110 (mul_one 1)
    | 1 => exact kron_diag2_intertwine_110 omega3_mul_sq
    | 2 => exact kron_diag2_intertwine_110 omega3_sq_mul
    | 3 => exact kron_anti2_intertwine_110 (mul_one 1)
    | 4 => exact kron_anti2_intertwine_110 omega3_mul_sq
    | 5 => exact kron_anti2_intertwine_110 omega3_sq_mul
  | 1, 1, 2 =>
    match g with
    | 0 => exact kron_diag2_intertwine_112 (mul_one 1)
    | 1 => exact kron_diag2_intertwine_112 omega3_mul_sq
    | 2 => exact kron_diag2_intertwine_112 omega3_sq_mul
    | 3 => exact kron_anti2_intertwine_112 (mul_one 1)
    | 4 => exact kron_anti2_intertwine_112 omega3_mul_sq
    | 5 => exact kron_anti2_intertwine_112 omega3_sq_mul
  | 1, 1, 1 =>
    match g with
    | 0 => exact kron_diag2_intertwine_111 (mul_one 1) (mul_one 1)
    | 1 => exact kron_diag2_intertwine_111 hsq omega3_sq_mul_sq
    | 2 => exact kron_diag2_intertwine_111 omega3_sq_mul_sq hsq
    | 3 => exact kron_anti2_intertwine_111 (mul_one 1) (mul_one 1)
    | 4 => exact kron_anti2_intertwine_111 hsq omega3_sq_mul_sq
    | 5 => exact kron_anti2_intertwine_111 omega3_sq_mul_sq hsq
  | 0, 0, 1 | 0, 0, 2 | 0, 1, 0 | 0, 1, 2 | 0, 2, 0 | 0, 2, 1
  | 1, 0, 0 | 1, 0, 2 | 1, 2, 0 | 1, 2, 2
  | 2, 0, 0 | 2, 0, 1 | 2, 1, 0 | 2, 1, 2 | 2, 2, 1 | 2, 2, 2 => exact μ.elim0

private theorem repS3Irrep_kronecker_decomp (a b : Fin 3) (g : Fin 6) :
    ((repS3Irrep a g) ⊗ₖ (repS3Irrep b g)).submatrix finProdFinEquiv.symm finProdFinEquiv.symm =
      ∑ q : Σ c, Fin (repS3Mult a b c),
        repS3CG a b q.1 q.2 * repS3Irrep q.1 g * (repS3CG a b q.1 q.2)ᴴ := by
  let K := ((repS3Irrep a g) ⊗ₖ (repS3Irrep b g)).submatrix
    finProdFinEquiv.symm finProdFinEquiv.symm
  calc K = K * 1 := (Matrix.mul_one K).symm
    _ = K * ∑ c, ∑ μ, repS3CG a b c μ * (repS3CG a b c μ)ᴴ := by rw [repS3CG_complete]
    _ = ∑ c, ∑ μ, (K * repS3CG a b c μ) * (repS3CG a b c μ)ᴴ := by
      simp_rw [Matrix.mul_sum, Matrix.mul_assoc]
    _ = ∑ q : Σ c, Fin (repS3Mult a b c),
          repS3CG a b q.1 q.2 * repS3Irrep q.1 g * (repS3CG a b q.1 q.2)ᴴ := by
      rw [Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun μ _ ↦ by
        rw [repS3CG_intertwine]

private theorem repS3_fusion_decomp (a b : Fin 3) :
    IsBiorthogonalDecomposition (mulTensor (repS3MPO a) (repS3MPO b))
      (fun q : Σ c, Fin (repS3Mult a b c) ↦ repS3MPO q.1)
      (fun q ↦ (repS3CG a b q.1 q.2)ᴴ) (fun q ↦ repS3CG a b q.1 q.2) where
  retract q := repS3CG_retract a b q.1 q.2
  orthogonal q₁ q₂ h := repS3CG_orth a b q₁.1 q₂.1 q₁.2 q₂.2 h
  letter p := by
    rcases p with ⟨i, j⟩
    by_cases hij : i = j
    · subst hij
      have hmul : mulTensor (repS3MPO a) (repS3MPO b) (i, i) =
          ((repS3Irrep a i) ⊗ₖ (repS3Irrep b i)).submatrix
            finProdFinEquiv.symm finProdFinEquiv.symm := by
        simp only [MPOTensor.mulTensor_apply, repS3MPO]
        rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [Ne.symm hki]) (by simp)]; simp
      rw [hmul, repS3Irrep_kronecker_decomp]
      exact Finset.sum_congr rfl fun q _ ↦ by simp [repS3MPO]
    · have hmul : mulTensor (repS3MPO a) (repS3MPO b) (i, j) = 0 := by
        simp only [MPOTensor.mulTensor_apply, repS3MPO]
        rw [Finset.sum_eq_zero fun k _ ↦ by
          by_cases h : i = k
          · subst h; simp [hij]
          · simp [h]]; simp
      rw [hmul]
      exact (Finset.sum_eq_zero fun q _ ↦ by simp [repS3MPO, hij]).symm

private theorem repS3_action_decomp (a x : Fin 3) :
    IsBiorthogonalDecomposition (actTensor (repS3MPO a) (repS3Irrep x))
      (fun q : Σ y, Fin (repS3Mult a x y) ↦ repS3Irrep q.1)
      (fun q ↦ (repS3CG a x q.1 q.2)ᴴ) (fun q ↦ repS3CG a x q.1 q.2) where
  retract q := repS3CG_retract a x q.1 q.2
  orthogonal q₁ q₂ h := repS3CG_orth a x q₁.1 q₂.1 q₁.2 q₂.2 h
  letter g := by
    have hact : actTensor (repS3MPO a) (repS3Irrep x) g =
        ((repS3Irrep a g) ⊗ₖ (repS3Irrep x g)).submatrix
          finProdFinEquiv.symm finProdFinEquiv.symm := by
      simp only [MPOTensor.actTensor_apply, repS3MPO]
      rw [Finset.sum_eq_single g (fun k _ hkg ↦ by simp [Ne.symm hkg]) (by simp)]; simp
    rw [hact, repS3Irrep_kronecker_decomp]

private theorem repS3CG_weighted_frobenius (a y x : Fin 3) (μ : Fin (repS3Mult a y x))
    (α : Fin (repS3Dim a)) (r' : Fin (repS3Dim y)) (k : Fin (repS3Dim x)) :
    star (repS3CG a y x μ (finProdFinEquiv (α, r')) k) =
      ((Real.sqrt (repS3Weight x / repS3Weight y) : ℝ) : ℂ) *
        ∑ ν : Fin (repS3Mult a x y), (1 : ℂ) *
          ∑ α' : Fin (repS3Dim a), repS3Gauge a α α' *
            repS3CG a x y ν (finProdFinEquiv (α', k)) r' := by
  match a, y, x with
  | 0, 0, 0 | 0, 2, 2 | 2, 0, 2 | 2, 2, 0 =>
    fin_cases α; fin_cases r'; fin_cases k
    simp only [fp_mk]; simp [repS3Weight, repS3CG, repS3Gauge, Matrix.one_apply]
  | 0, 1, 1 =>
    fin_cases α; fin_cases r' <;> fin_cases k <;>
      (simp only [fp_mk]; simp [repS3Weight, repS3CG, repS3Gauge, Matrix.one_apply])
  | 1, 0, 1 =>
    fin_cases α <;> fin_cases r' <;> fin_cases k <;>
      (simp only [Fin.sum_univ_one, Fin.sum_univ_two, fp_mk];
        simp [repS3Weight, repS3Dim, repS3CG, repS3Gauge, anti2, Matrix.one_apply,
          sqrt_two_mul_invSqrtTwo'])
  | 1, 1, 0 =>
    fin_cases α <;> fin_cases r' <;> fin_cases k <;>
      (simp only [Fin.sum_univ_two, fp_mk];
        simp [repS3Weight, repS3Dim, repS3CG, repS3Gauge, anti2, Matrix.one_apply, invSqrtTwo_def'])
  | 1, 1, 1 =>
    fin_cases α <;> fin_cases r' <;> fin_cases k <;>
      (simp only [Fin.sum_univ_one, Fin.sum_univ_two, fp_mk];
        simp [repS3Weight, repS3Dim, repS3CG, repS3Gauge, anti2])
  | 1, 1, 2 =>
    fin_cases α <;> fin_cases r' <;> fin_cases k <;>
      (simp only [Fin.sum_univ_two, fp_mk];
        simp [repS3Weight, repS3Dim, repS3CG, repS3Gauge, anti2, invSqrtTwo_def'])
  | 1, 2, 1 =>
    fin_cases α <;> fin_cases r' <;> fin_cases k <;>
      (simp only [Fin.sum_univ_one, Fin.sum_univ_two, fp_mk];
        simp [repS3Weight, repS3Dim, repS3CG, repS3Gauge, anti2, sqrt_two_mul_invSqrtTwo'])
  | 2, 1, 1 =>
    fin_cases α; fin_cases r' <;> fin_cases k <;>
      (simp only [Fin.sum_univ_one, fp_mk];
        simp [repS3Weight, repS3CG, repS3Gauge, Matrix.one_apply])
  | 0, 0, 1 | 0, 0, 2 | 0, 1, 0 | 0, 1, 2 | 0, 2, 0 | 0, 2, 1
  | 1, 0, 0 | 1, 0, 2 | 1, 2, 0 | 1, 2, 2
  | 2, 0, 0 | 2, 0, 1 | 2, 1, 0 | 2, 1, 2 | 2, 2, 1 | 2, 2, 2 => exact μ.elim0

end ClebschGordanProperties

section RealizationAndObstruction

/-- Multi-block fusion base `JointMixedFusionBase 3 3 6 6 repS3Dim repS3Dim` for the regular
module of `Rep(S₃)`. Source: GLM23, Section 5. -/
def repS3RegularFusionBase : JointMixedFusionBase 3 3 6 6 repS3Dim repS3Dim where
  A₀ := repS3Irrep
  A₁ := repS3Irrep
  hSpan₀ := repS3Irrep_wordTupleSpanTop
  hSpan₁ := repS3Irrep_wordTupleSpanTop
  hD₀ := fun x ↦ by fin_cases x <;> decide
  hD₁ := fun x ↦ by fin_cases x <;> decide
  χ₀ := repS3Dim
  χ₁ := repS3Dim
  hDim₀ := fun a ↦ by fin_cases a <;> decide
  O₀ := repS3MPO
  O₁ := repS3MPO
  hNorm₀ := repS3MPO_isNormal
  hNorm₁ := repS3MPO_isNormal
  N := repS3Mult
  M := repS3Mult
  hM_pos := fun a ↦ ⟨0, a, by fin_cases a <;> decide⟩
  VF₀ := fun a b c μ ↦ (repS3CG a b c μ)ᴴ
  WF₀ := repS3CG
  VF₁ := fun a b c μ ↦ (repS3CG a b c μ)ᴴ
  WF₁ := repS3CG
  VA₀ := fun a x y μ ↦ (repS3CG a x y μ)ᴴ
  WA₀ := repS3CG
  VA₁ := fun a x y μ ↦ (repS3CG a x y μ)ᴴ
  WA₁ := repS3CG
  hF₀ := repS3_fusion_decomp
  hF₁ := repS3_fusion_decomp
  hA₀ := repS3_action_decomp
  hA₁ := repS3_action_decomp
  hL := fun _ _ _ _ ↦ rfl
  dual := id
  unit := 0
  hχ₀_unit := rfl
  hχ₁_unit := rfl
  hO₀_unit := fun i j ↦ by simp [repS3MPO, repS3Irrep]
  hO₁_unit := fun i j ↦ by simp [repS3MPO, repS3Irrep]
  hM_unit := fun x y ↦ by fin_cases x <;> fin_cases y <;> rfl
  hVA₀_unit := fun x μ r' k α ↦ by
    match x with
    | 0 | 2 => fin_cases r'; fin_cases k; fin_cases α; simp only [fp_mk]; simp [repS3CG]
    | 1 => fin_cases r' <;> fin_cases k <;> fin_cases α <;>
        (simp only [fp_mk]; simp [repS3CG, Matrix.conjTranspose_apply])
  hWA₀_unit := fun x μ α k r' ↦ by
    match x with
    | 0 | 2 =>
      fin_cases r'; fin_cases k; fin_cases α; simp only [fp_mk]; simp [repS3CG, Matrix.one_apply]
    | 1 => fin_cases r' <;> fin_cases k <;> fin_cases α <;>
        (simp only [fp_mk]; simp [repS3CG, Matrix.one_apply])
  hVA₁_unit := fun x μ r' k α ↦ by
    match x with
    | 0 | 2 => fin_cases r'; fin_cases k; fin_cases α; simp only [fp_mk]; simp [repS3CG]
    | 1 => fin_cases r' <;> fin_cases k <;> fin_cases α <;>
        (simp only [fp_mk]; simp [repS3CG, Matrix.conjTranspose_apply])
  hWA₁_unit := fun x μ α k r' ↦ by
    match x with
    | 0 | 2 =>
      fin_cases r'; fin_cases k; fin_cases α; simp only [fp_mk]; simp [repS3CG, Matrix.one_apply]
    | 1 => fin_cases r' <;> fin_cases k <;> fin_cases α <;>
        (simp only [fp_mk]; simp [repS3CG, Matrix.one_apply])
  hDistinct₀ := repS3MPO_blocksNotGaugePhaseEquiv

/-- Weighted unitary Frobenius reciprocity on `repS3RegularFusionBase` with Frobenius--Perron
weights `repS3Weight = (1, 2, 1)`. Source: BNS Def. 2.1; GLM23, Section 5. -/
def repS3RegularFrobeniusReciprocity :
    WeightedFrobeniusReciprocity repS3RegularFusionBase repS3Weight where
  hw := fun x ↦ by fin_cases x <;> norm_num [repS3Weight]
  hO₀_row := fun a i j ↦ by
    change ∑ k, repS3MPO a (i, k) * (repS3MPO a (j, k))ᴴ = if i = j then 1 else 0
    rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [repS3MPO, Ne.symm hki]) (by simp)]
    by_cases hij : i = j
    · subst hij; simpa [repS3MPO] using (repS3Irrep_unitary a i).1
    · simp [repS3MPO, hij, Ne.symm hij]
  hO₀_col := fun a i j ↦ by
    change ∑ k, (repS3MPO a (k, i))ᴴ * repS3MPO a (k, j) = if i = j then 1 else 0
    rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [repS3MPO, hki]) (by simp)]
    by_cases hij : i = j
    · subst hij; simpa [repS3MPO] using (repS3Irrep_unitary a i).2
    · simp [repS3MPO, hij]
  hO₁_row := fun a i j ↦ by
    change ∑ k, repS3MPO a (i, k) * (repS3MPO a (j, k))ᴴ = if i = j then 1 else 0
    rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [repS3MPO, Ne.symm hki]) (by simp)]
    by_cases hij : i = j
    · subst hij; simpa [repS3MPO] using (repS3Irrep_unitary a i).1
    · simp [repS3MPO, hij, Ne.symm hij]
  hO₁_col := fun a i j ↦ by
    change ∑ k, (repS3MPO a (k, i))ᴴ * repS3MPO a (k, j) = if i = j then 1 else 0
    rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [repS3MPO, hki]) (by simp)]
    by_cases hij : i = j
    · subst hij; simpa [repS3MPO] using (repS3Irrep_unitary a i).2
    · simp [repS3MPO, hij]
  hCompF₀ := repS3CG_complete
  hCompF₁ := repS3CG_complete
  hIsoF₀ := fun _ _ _ _ ↦ rfl
  hIsoF₁ := fun _ _ _ _ ↦ rfl
  hCompA₀ := repS3CG_complete
  hCompA₁ := repS3CG_complete
  hIsoA₀ := fun _ _ _ _ ↦ rfl
  hIsoA₁ := fun _ _ _ _ ↦ rfl
  U₀ := repS3Gauge
  U₁ := repS3Gauge
  hU₀_mul := fun a ↦ (repS3Gauge_unitary a).1
  hU₀_hmul := fun a ↦ (repS3Gauge_unitary a).2
  hU₁_mul := fun a ↦ (repS3Gauge_unitary a).1
  hU₁_hmul := fun a ↦ (repS3Gauge_unitary a).2
  hT₀ := fun a i j ↦ by
    change physicalAdjointTensor (repS3MPO a) (i, j) =
      repS3Gauge a * repS3MPO a (i, j) * (repS3Gauge a)ᴴ
    by_cases hij : i = j
    · subst hij
      simpa only [repS3MPO, ↓reduceIte] using
        (show physicalAdjointTensor (repS3MPO a) (i, i) =
            (repS3Irrep a i).map (starRingEnd ℂ) by
          ext u v; simp [physicalAdjointTensor, repS3MPO]).trans (repS3Irrep_conj_eq a i)
    · ext u v; simp [physicalAdjointTensor, repS3MPO, hij, Ne.symm hij]
  hT₁ := fun a i j ↦ by
    change physicalAdjointTensor (repS3MPO a) (i, j) =
      repS3Gauge a * repS3MPO a (i, j) * (repS3Gauge a)ᴴ
    by_cases hij : i = j
    · subst hij
      simpa only [repS3MPO, ↓reduceIte] using
        (show physicalAdjointTensor (repS3MPO a) (i, i) =
            (repS3Irrep a i).map (starRingEnd ℂ) by
          ext u v; simp [physicalAdjointTensor, repS3MPO]).trans (repS3Irrep_conj_eq a i)
    · ext u v; simp [physicalAdjointTensor, repS3MPO, hij, Ne.symm hij]
  M₀ := fun _ _ _ ↦ Matrix.of fun _ _ ↦ 1
  M₁ := fun _ _ _ ↦ Matrix.of fun _ _ ↦ 1
  hM₀_mul := fun a y x ↦ by
    ext μ ν; rw [Matrix.mul_apply]
    fin_cases a <;> fin_cases y <;> fin_cases x <;>
      first | exact μ.elim0 | (fin_cases μ; fin_cases ν; simp; rfl)
  hM₀_hmul := fun a y x ↦ by
    ext μ ν; rw [Matrix.mul_apply]
    fin_cases a <;> fin_cases y <;> fin_cases x <;>
      first | exact μ.elim0 | (fin_cases μ; fin_cases ν; simp; rfl)
  c := fun _ ↦ 1
  hc_unit := fun _ ↦ by simp
  hM₁_eq := fun _ _ _ ↦ by ext μ ν; simp
  hFrob₀ := repS3CG_weighted_frobenius
  hFrob₁ := repS3CG_weighted_frobenius

/-- Weighted multi-block weak-Hopf realization data on the `Rep(S₃)` regular module.
Source: Böhm--Nill--Szlachányi Defs. 2.1, 3.1; GLM23, Section 5. -/
def repS3RegularWeightedData : WeightedJointMixedFusionData 3 3 6 6 repS3Dim repS3Dim :=
  WeightedJointMixedFusionData.ofWeightedFrobeniusReciprocity repS3RegularFrobeniusReciprocity

/-- **All 15 Böhm--Nill--Szlachányi C\*-weak-Hopf axioms on the `Rep(S₃)` regular module:**
the weighted realization `repS3RegularWeightedData` satisfies every axiom of `IsBNSWeakHopfData`
on the non-invertible unequal-dimension regular module (`d = (1, 2, 1)`).
Source: Böhm--Nill--Szlachányi Defs. 2.1 and 3.1; GLM23, Section 5 and Appendix B. -/
theorem repS3Regular_isBNSWeakHopfData :
    IsBNSWeakHopfData repS3RegularWeightedData.boundaryStar
      repS3RegularWeightedData.weakHopfRepresentation.pullThrough
      repS3RegularWeightedData.weakHopfRepresentation.integral :=
  WeightedJointMixedFusionData.weakHopfAxioms_of_weightedFrobeniusReciprocity
    repS3RegularFrobeniusReciprocity

/-- **Sharp separation against the unweighted path:** no unweighted `JointMixedFusionData`
extends `repS3RegularFusionBase`, regardless of the dual involution or endpoint dual-gauge data,
because `D.mul_D₀_D₁_eq_of_dualGauge 1 0 1` forces `1 = 4 * D.M (D.dual 1) 0 1`.
In contrast, `repS3Regular_isBNSWeakHopfData` satisfies all 15 BNS C\*-weak-Hopf axioms on the
same boundary pre-bialgebra using block weights `w = (1, 2, 1)`.
Source: GLM23, Section 5. -/
theorem not_exists_jointMixedFusionData_repS3Regular :
    ¬ ∃ D : JointMixedFusionData 3 3 6 6 repS3Dim repS3Dim,
        D.toJointMixedFusionBase = repS3RegularFusionBase := by
  rintro ⟨D, hD⟩
  have h := D.mul_D₀_D₁_eq_of_dualGauge 1 0 1
  have hM : D.M 1 1 0 = 1 := by rw [congrArg JointMixedFusionBase.M hD]; rfl
  rw [hM] at h; dsimp [repS3Dim] at h; omega

end RealizationAndObstruction

end MPSTensor.MPOSymmetry
