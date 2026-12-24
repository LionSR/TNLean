/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.KrausMap.KrausRank
public import TNLean.MPS.FundamentalTheorem.Refinement.Defs
public import TNLean.MPS.Transfer.Irreducible.Periodic
public import QICLean.Analysis.Norm.RootChannel
import QICLean.Channel.Peripheral.Asymptotic.PrimitivePositiveMap
import QICLean.Channel.PSDConeAutomorphism.SparsePositiveCoupling
import QICLean.Kraus.Wielandt.Stochastic
import TNLean.MPS.CanonicalForm.Definitions
import TNLean.MPS.FundamentalTheorem.Refinement.RefinableOfDivisible
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.RingTheory.PiTensorProduct
import QICLean.Channel.KrausMap.CompletelyPositiveClosure
import QICLean.Channel.KrausMap.KrausMap
import QICLean.Channel.KrausMap.KrausRepresentation
import QICLean.Channel.Schwarz.Closure
import QICLean.Kraus.Transfer

/-!
# Converse obstructions and nilpotent-deletion failure for Theorem 4.1

This module formalizes four obstructions and structural calculations for the
converse of arXiv:1708.00029, Theorem 4.1, lines 812--818, documented in
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`:

1. Anticommuting second-order perturbation identity: `(F + t • H) ^ 2 = E + t ^ 2 • H ^ 2`.
2. Multi-block trace-rigidity counterexample on `M_2(ℂ)` (`K = [[0, 2], [1/2, 0]]`).
3. Nilpotent zero-eigenspace deletion breaking positivity for the `4 × 4` rational
   matrices `P = Q + N` (`F_P` primitive CPTP of Choi rank 16, `F_Q` trace preserving
   with `F_Q ^ 2 = F_P ^ 2` and `(F_Q(E_{11}))_{00} = -1/10 < 0`).
4. Primitive `(1, 3, 3, 1, 1)` self-loop family with unequal positive reset states:
   Choi ranks 18 and 16, both primitive, with a sparse-coupled alternative channel root
   of Choi rank at most 14 yielding 2-refinability of the 16-letter period-one target.
-/

@[expose] public section

open MPTensor
open scoped Matrix BigOperators ComplexOrder MatrixOrder

namespace MPSTensor

/-! ## Diagonal classical-channel endomorphisms -/

section DiagChannelMap

variable {D : ℕ}

/-- The complex-linear endomorphism `X ↦ diag(R · diag(X))` on `M_D(ℂ)` induced
by a real `D × D` matrix `R` (not necessarily nonnegative). Source context:
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
def diagChannelMap (R : Matrix (Fin D) (Fin D) ℝ) :
    Module.End ℂ (Matrix (Fin D) (Fin D) ℂ) where
  toFun X := Matrix.diagonal fun i => ∑ j : Fin D, (R i j : ℂ) * X j j
  map_add' X Y := by
    ext i j; by_cases h : i = j
    · subst h; simp [mul_add, Finset.sum_add_distrib]
    · simp [h]
  map_smul' c X := by
    ext i j; by_cases h : i = j
    · subst h; simp [Finset.mul_sum, mul_left_comm]
    · simp [h]

private theorem diagChannelMap_apply (R : Matrix (Fin D) (Fin D) ℝ) (X) :
    diagChannelMap R X = Matrix.diagonal fun i => ∑ j : Fin D, (R i j : ℂ) * X j j := rfl
private theorem diagChannelMap_zero : diagChannelMap (0 : Matrix (Fin D) (Fin D) ℝ) = 0 := by
  ext X i j; by_cases h : i = j <;> simp [diagChannelMap_apply, h]
private theorem diagChannelMap_linear (a b : ℝ) (R S : Matrix (Fin D) (Fin D) ℝ) :
    diagChannelMap (a • R + b • S) =
      (a : ℂ) • diagChannelMap R + (b : ℂ) • diagChannelMap S := by
  ext X i j; by_cases h : i = j
  · subst h
    simp [diagChannelMap_apply, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  · simp [diagChannelMap_apply, h]

/-- `diagChannelMap` is multiplicative on matrix products: `F_{R S} = F_R ∘ F_S`. -/
theorem diagChannelMap_mul (R S : Matrix (Fin D) (Fin D) ℝ) :
    diagChannelMap (R * S) = diagChannelMap R * diagChannelMap S := by
  ext X i j; by_cases h : i = j
  · subst h
    simp only [diagChannelMap_apply, mul_apply_eq_comp, Matrix.diagonal_apply_eq,
      Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul,
      Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  · simp [diagChannelMap_apply, h]

/-- Positive powers of `diagChannelMap R` match `diagChannelMap (R ^ n)`. -/
theorem diagChannelMap_pow (R : Matrix (Fin D) (Fin D) ℝ) {n : ℕ} (hn : 0 < n) :
    diagChannelMap (R ^ n) = (diagChannelMap R) ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ R (m + 1), pow_succ (diagChannelMap R) (m + 1), diagChannelMap_mul,
      ih (Nat.succ_pos m)]

/-- Column sums equal to one imply trace preservation for `diagChannelMap R` (even if signed). -/
theorem diagChannelMap_isTracePreservingMap (R : Matrix (Fin D) (Fin D) ℝ)
    (hCol : ∀ j : Fin D, ∑ i : Fin D, R i j = 1) : IsTracePreservingMap (diagChannelMap R) := by
  intro X; rw [diagChannelMap_apply, Matrix.trace_diagonal, Matrix.trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, show (∑ i : Fin D, (R i j : ℂ)) = 1 by exact_mod_cast hCol j, one_mul]; rfl

private theorem diagChannelMap_eq_stochasticFamily (R : Matrix (Fin D) (Fin D) ℝ)
    (hR : ∀ i j, 0 ≤ R i j) : diagChannelMap R = Kraus.mapLM (Kraus.stochasticFamily R) := by
  ext X i j; rw [Kraus.stochasticFamily_mapLM R hR X]; rfl

/-- A column-stochastic real matrix induces a quantum channel. -/
theorem diagChannelMap_isChannel (R : Matrix (Fin D) (Fin D) ℝ)
    (hR : ∀ i j, 0 ≤ R i j) (hCol : ∀ j : Fin D, ∑ i : Fin D, R i j = 1) :
    IsChannel (diagChannelMap R) :=
  ⟨by rw [diagChannelMap_eq_stochasticFamily R hR]; exact Kraus.isCPMap_mapLM _,
   diagChannelMap_isTracePreservingMap R hCol⟩

/-- The Choi rank of `diagChannelMap R` for nonnegative `R` is its number of nonzero entries. -/
theorem choiRank_diagChannelMap [NeZero D] (R : Matrix (Fin D) (Fin D) ℝ) (hR : ∀ i j, 0 ≤ R i j) :
    Channel.choiRank (diagChannelMap R) =
      (Finset.univ.filter fun p : Fin D × Fin D => R p.1 p.2 ≠ 0).card := by
  classical
  rw [diagChannelMap_eq_stochasticFamily R hR]
  change (ChoiRectangular.choiMatrix (Kraus.mapLM (Kraus.stochasticFamily R))).rank = _
  have hchoi := Kraus.stochasticFamily_choiMatrix_pow_succ R hR 0
  rw [Nat.zero_add, pow_one, pow_one] at hchoi
  rw [hchoi, Matrix.rank_diagonal, Fintype.card_subtype]
  refine congrArg Finset.card (Finset.filter_congr fun p _ => ?_)
  have hD : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D)
  exact not_congr (by rw [div_eq_zero_iff, Complex.ofReal_eq_zero]; exact or_iff_left hD)

/-- Any strictly negative entry of `R` witnesses non-positivity of `diagChannelMap R`. -/
theorem diagChannelMap_not_isPositiveMap_of_neg (R : Matrix (Fin D) (Fin D) ℝ)
    {a b : Fin D} (hneg : R a b < 0) : ¬ IsPositiveMap (diagChannelMap R) := by
  intro hPos
  have hSingle : (Matrix.single b b (1 : ℂ)).PosSemidef := by
    rw [← Matrix.diagonal_single, Matrix.posSemidef_diagonal_iff]
    intro i; by_cases hi : i = b <;> simp [hi]
  have hDiag := (hPos _ hSingle).diag_nonneg (i := a)
  rw [show (diagChannelMap R (Matrix.single b b (1 : ℂ))) a a = (R a b : ℂ) by
    simp [diagChannelMap_apply, Matrix.single_apply]] at hDiag
  exact not_lt_of_ge (Complex.nonneg_iff.mp hDiag).1 hneg

/-- A strictly positive real matrix sends every density matrix to a positive definite diagonal. -/
theorem diagChannelMap_posDef_of_entry_pos [NeZero D] (R : Matrix (Fin D) (Fin D) ℝ)
    (hRpos : ∀ i j, 0 < R i j) : ∀ ρ ∈ densityMatrices D, (diagChannelMap R ρ).PosDef := by
  intro ρ hρ; rw [diagChannelMap_apply, Matrix.posDef_diagonal_iff]; intro i
  have hre : ∀ j, 0 ≤ (ρ j j).re := fun j => (Complex.nonneg_iff.mp hρ.1.diag_nonneg).1
  have him : ∀ j, (ρ j j).im = 0 := fun j => (Complex.nonneg_iff.mp hρ.1.diag_nonneg).2.symm
  have hsum : ∑ j : Fin D, (ρ j j).re = 1 := by
    simpa [Matrix.trace, Matrix.diag] using congrArg Complex.re hρ.2
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin D, 0 < (ρ j₀ j₀).re := by
    by_contra h; push Not at h; linarith [Finset.sum_nonpos (s := Finset.univ) fun j _ => h j]
  have hpos : 0 < ∑ j : Fin D, R i j * (ρ j j).re :=
    lt_of_lt_of_le (mul_pos (hRpos i j₀) hj₀) (Finset.single_le_sum
      (f := fun j => R i j * (ρ j j).re) (fun j _ => mul_nonneg (hRpos i j).le (hre j))
      (Finset.mem_univ j₀))
  rw [show (∑ j : Fin D, (R i j : ℂ) * ρ j j) = ((∑ j : Fin D, R i j * (ρ j j).re : ℝ) : ℂ) by
    push_cast; refine Finset.sum_congr rfl fun j _ => ?_
    congr 1; exact Complex.ext rfl (by simpa using him j)]
  exact Complex.zero_lt_real.mpr hpos

/-- A column-stochastic matrix with a strictly positive positive power induces a primitive and
irreducible channel (Wolf Theorem 6.7). -/
theorem diagChannelMap_isPrimitive_and_irreducible_of_pow_entry_pos [NeZero D]
    (R : Matrix (Fin D) (Fin D) ℝ) (hR : ∀ i j, 0 ≤ R i j)
    (hCol : ∀ j : Fin D, ∑ i : Fin D, R i j = 1) {n : ℕ} (hn : 0 < n)
    (hPowPos : ∀ i j, 0 < (R ^ n) i j) :
    IsPrimitive (diagChannelMap R) ∧ IsIrreducibleMap (diagChannelMap R) := by
  have hC := diagChannelMap_isChannel R hR hCol
  have hIrrPow := WolfTheorem67.irreduciblePowers_of_strictlyPositivePower (diagChannelMap R)
    hC.pos hC.tp ⟨n, fun ρ hρ => by
      rw [← diagChannelMap_pow R hn]; exact diagChannelMap_posDef_of_entry_pos _ hPowPos ρ hρ⟩
  have hSpec := (WolfTheorem67.simpleFaithfulPeripheralSpectrum_iff _).mp
    (WolfTheorem67.simpleFaithfulPeripheralSpectrum_of_irreduciblePowers _ hC.pos hC.tp hIrrPow)
  exact ⟨hSpec.1, by simpa only [pow_one] using hIrrPow.1 1 zero_lt_one⟩

end DiagChannelMap

/-! ## Anticommuting second-order perturbation identity -/

section AnticommutingPerturbation

/-- If `F ^ 2 = E` and `F * H + H * F = 0`, then
`(F + t • H) ^ 2 = E + t ^ 2 • H ^ 2` in any algebra over a commutative
semiring. Source: `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`,
equation `eq:dccsp17_root_tangent_second_order`. -/
theorem sq_add_smul_of_anticommute {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {F H E : A} (hSq : F ^ 2 = E) (hAnti : F * H + H * F = 0) (t : R) :
    (F + t • H) ^ 2 = E + t ^ 2 • H ^ 2 := by
  calc
    (F + t • H) ^ 2
        = F * F + (F * (t • H) + (t • H) * F) + (t • H) * (t • H) := by
          simp only [pow_two, add_mul, mul_add]; ac_rfl
    _ = F ^ 2 + t • (F * H + H * F) + (t ^ 2) • H ^ 2 := by
          simp only [pow_two, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_add, smul_smul]
    _ = E + t ^ 2 • H ^ 2 := by rw [hSq, hAnti, smul_zero, add_zero]

/-- Real-parameter channel specialization of `sq_add_smul_of_anticommute`.
Source: `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`, equation
`eq:dccsp17_root_tangent_second_order`. -/
theorem channel_sq_add_smul_of_anticommute {D : ℕ}
    {F H E : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)}
    (hSq : F ^ 2 = E) (hAnti : F * H + H * F = 0) (t : ℝ) :
    (F + (t : ℂ) • H) ^ 2 = E + ((t ^ 2 : ℝ) : ℂ) • H ^ 2 := by
  rw [Complex.ofReal_pow]
  exact sq_add_smul_of_anticommute (R := ℂ) hSq hAnti (t : ℂ)

end AnticommutingPerturbation

/-! ## Multi-block trace-rigidity counterexample -/

namespace TraceRigidityCounterexample

/-- The `2 × 2` involutive Kraus matrix `K = [[0, 2], [1/2, 0]]`. -/
noncomputable def rootKraus : Matrix (Fin 2) (Fin 2) ℂ := ![![0, 2], ![(2 : ℂ)⁻¹, 0]]
/-- The single-Kraus completely positive map `X ↦ K X K†` on `M_2(ℂ)`. -/
noncomputable def rootMap : Module.End ℂ (Matrix (Fin 2) (Fin 2) ℂ) :=
  Kraus.mapLM (![rootKraus] : MPSTensor 1 2)
/-- The one-letter identity tensor on `M_2(ℂ)` (a two-block irreducible form). -/
def identityTarget : MPSTensor 1 2 := ![1]
private def unitOneBlock : MPSTensor 1 1 := ![1]

private theorem unitOneBlock_periodic : IsPeriodic 1 unitOneBlock := by
  have hMap : Kraus.mapLM unitOneBlock = LinearMap.id := by
    ext X i j; fin_cases i; fin_cases j; simp [unitOneBlock]
  have hN := isNormalTensor_of_bondDim_one_of_transferMap_eq_id unitOneBlock hMap
  exact (IsPeriodic.one_iff_primitive unitOneBlock).2
    ⟨hN.no_invariant_proj, by unfold IsLeftCanonical Kraus.IsTP; simp [unitOneBlock],
     hN.primitive_transfer⟩

/-- The involutive Kraus matrix satisfies `K ^ 2 = I_2`. -/
theorem rootKraus_sq : rootKraus ^ 2 = 1 := by
  rw [pow_two]; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> norm_num [rootKraus]

/-- The single-Kraus map `X ↦ K X K†` squares to the identity on `M_2(ℂ)`. -/
theorem rootMap_sq : rootMap ^ 2 = 1 := by
  apply LinearMap.ext; intro X; rw [pow_two, mul_apply_eq_comp, one_apply_eq_self]
  have hE (Y : Matrix (Fin 2) (Fin 2) ℂ) : rootMap Y = rootKraus * Y * rootKrausᴴ := by
    simp [rootMap]
  have hAdj : rootKrausᴴ * rootKrausᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, ← pow_two, rootKraus_sq, Matrix.conjTranspose_one]
  rw [hE, hE, show rootKraus * (rootKraus * X * rootKrausᴴ) * rootKrausᴴ =
      (rootKraus ^ 2) * X * (rootKrausᴴ * rootKrausᴴ) by simp only [pow_two, Matrix.mul_assoc],
    rootKraus_sq, hAdj, Matrix.one_mul, Matrix.mul_one]

/-- On `E_{00}`, `rootMap` has output trace `1/4`, violating trace preservation. -/
theorem trace_rootMap_single_zero :
    (rootMap (Matrix.single 0 0 (1 : ℂ))).trace = (4 : ℂ)⁻¹ := by
  simp only [rootMap, Kraus.transferMap_apply, Fin.sum_univ_one, Matrix.trace, Matrix.diag,
    Fin.sum_univ_two, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply, rootKraus]
  norm_num

/-- The identity tensor on `M_2(ℂ)` is a two-block irreducible form with unit weights. -/
theorem identityTarget_irreducibleForm : Nonempty (IsIrreducibleForm identityTarget) := by
  refine ⟨{
    r := 2, dim := fun _ => 1, blocks := fun _ => unitOneBlock, μ := fun _ => 1,
    period := fun _ => 1, periodic := fun _ => unitOneBlock_periodic,
    weight_pos := fun _ => by norm_num, sameMPV := fun N σ => ?_ }⟩
  rw [mpv_toTensorFromBlocks_eq_sum]
  have hEval {m : ℕ} (T : MPSTensor 1 m) (hT : ∀ i, T i = 1) :
      Kraus.evalWord T (List.ofFn σ) = 1 := by
    induction N with
    | zero => simp
    | succ N ih => simp [List.ofFn_succ, Kraus.evalWord_cons, hT, ih]
  simp [mpv_eq, hEval identityTarget fun i => by fin_cases i; rfl,
    hEval unitOneBlock fun i => by fin_cases i; rfl]

end TraceRigidityCounterexample

/-- Single-block root trace-preservation rigidity does not extend to multi-block irreducible
form II: the `2 × 2` identity channel is a two-block irreducible form with unit weights, yet
admits the non-trace-preserving CP square root `X ↦ K X K†` with `K = [[0, 2], [1/2, 0]]`.
Source: `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem multiBlock_root_trace_rigidity_counterexample :
    Nonempty (IsIrreducibleForm TraceRigidityCounterexample.identityTarget) ∧
      IsChannel (Kraus.mapLM TraceRigidityCounterexample.identityTarget) ∧
      IsCPMap TraceRigidityCounterexample.rootMap ∧
      Kraus.mapLM TraceRigidityCounterexample.identityTarget =
        TraceRigidityCounterexample.rootMap ^ 2 ∧
      (TraceRigidityCounterexample.rootMap (Matrix.single 0 0 (1 : ℂ))).trace = (4 : ℂ)⁻¹ ∧
      ¬ IsTracePreservingMap TraceRigidityCounterexample.rootMap := by
  have hIdMap : Kraus.mapLM TraceRigidityCounterexample.identityTarget = 1 := by
    ext X i j; simp [TraceRigidityCounterexample.identityTarget]
  have hIdTP : Kraus.IsTP TraceRigidityCounterexample.identityTarget := by
    unfold Kraus.IsTP; simp [TraceRigidityCounterexample.identityTarget]
  refine ⟨TraceRigidityCounterexample.identityTarget_irreducibleForm,
    Kraus.isChannel_mapLM _ hIdTP, Kraus.isCPMap_mapLM _,
    hIdMap.trans TraceRigidityCounterexample.rootMap_sq.symm,
    TraceRigidityCounterexample.trace_rootMap_single_zero, fun hTP => ?_⟩
  have hTr := hTP (Matrix.single 0 0 (1 : ℂ))
  rw [TraceRigidityCounterexample.trace_rootMap_single_zero,
    show (Matrix.single 0 0 (1 : ℂ) : Matrix (Fin 2) (Fin 2) ℂ).trace = 1 by
      simp [Matrix.trace, Matrix.diag, Matrix.single_apply]] at hTr
  norm_num at hTr

/-! ## Nilpotent zero-eigenspace deletion breaks positivity -/

namespace NilpotentDeletionCounterexample

/-- The integer numerator of the first matrix of the counterexample, with denominator `120`. -/
def intP : Matrix (Fin 4) (Fin 4) ℤ :=
  (2 : ℤ) • ![![21, 1, 21, 17], ![15, 29, 3, 13], ![18, 22, 6, 14], ![6, 8, 30, 16]]

/-- The integer numerator of the second matrix of the counterexample, with denominator `120`. -/
def intQ : Matrix (Fin 4) (Fin 4) ℤ :=
  (3 : ℤ) • ![![12, -4, 20, 12], ![9, 17, 5, 9], ![10, 10, 10, 10], ![9, 17, 5, 9]]

/-- The column vector of the rank-one nilpotent perturbation. -/
def intU : Fin 4 → ℤ := ![2, 1, 2, -5]

/-- The row vector of the rank-one nilpotent perturbation. -/
def intV : Fin 4 → ℤ := ![3, 7, -9, -1]

/-- The rank-one nilpotent perturbation as an integer matrix. -/
def intN : Matrix (Fin 4) (Fin 4) ℤ := Matrix.vecMulVec intU intV

/-- Integer matrices regarded as real matrices. -/
noncomputable abbrev castM : Matrix (Fin 4) (Fin 4) ℤ →+* Matrix (Fin 4) (Fin 4) ℝ :=
  RingHom.mapMatrix (Int.castRingHom ℝ)

/-- An integer matrix divided by `120`. -/
noncomputable abbrev lift120 (A : Matrix (Fin 4) (Fin 4) ℤ) :
    Matrix (Fin 4) (Fin 4) ℝ := (120 : ℝ)⁻¹ • castM A

/-- Column vector `u = (2, 1, 2, -5)ᵀ` generating the nilpotent part `N`. -/
def vecU : Fin 4 → ℝ := fun i => (intU i : ℝ)
/-- Row vector `v = (3, 7, -9, -1)ᵀ` generating the nilpotent part `N`. -/
def vecV : Fin 4 → ℝ := fun j => (intV j : ℝ)
/-- Strictly positive `4 × 4` column-stochastic matrix `P = (1/60) [...]`. -/
noncomputable def matP : Matrix (Fin 4) (Fin 4) ℝ := lift120 intP
/-- Semisimple `4 × 4` column-sum-one matrix `Q = (1/40) [...]` (`Q 0 1 = -1/10`). -/
noncomputable def matQ : Matrix (Fin 4) (Fin 4) ℝ := lift120 intQ
/-- Rank-one nilpotent matrix `N = u vᵀ / 120`. -/
noncomputable def matN : Matrix (Fin 4) (Fin 4) ℝ := lift120 intN
/-- Primitive diagonal channel `F_P` induced by `matP`. -/
noncomputable def rootChannel : Module.End ℂ (Matrix (Fin 4) (Fin 4) ℂ) := diagChannelMap matP
/-- Zero-eigenspace deletion `F_Q` induced by `matQ`. -/
noncomputable def deletedMap : Module.End ℂ (Matrix (Fin 4) (Fin 4) ℂ) := diagChannelMap matQ
/-- Nilpotent zero-eigenspace part `F_N` induced by `matN`. -/
noncomputable def nilpotentPart : Module.End ℂ (Matrix (Fin 4) (Fin 4) ℂ) := diagChannelMap matN
/-- Target channel `E = F_P ^ 2`, which has a semisimple zero eigenspace. -/
noncomputable def squareChannel : Module.End ℂ (Matrix (Fin 4) (Fin 4) ℂ) := rootChannel ^ 2

private theorem lift120_mul (A B : Matrix (Fin 4) (Fin 4) ℤ) :
    lift120 A * lift120 B = ((120 : ℝ)⁻¹ ^ 2) • castM (A * B) := by
  simp only [lift120, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_two, map_mul]

private theorem lift120_col_sum {A : Matrix (Fin 4) (Fin 4) ℤ}
    (h : ∀ j : Fin 4, ∑ i : Fin 4, A i j = 120) (j : Fin 4) :
    ∑ i : Fin 4, lift120 A i j = 1 := by
  simp only [lift120, castM, RingHom.mapMatrix_apply, Matrix.smul_apply, Matrix.map_apply,
    Int.coe_castRingHom, smul_eq_mul, ← Finset.mul_sum]
  rw [show (∑ i : Fin 4, (A i j : ℝ)) = 120 by exact_mod_cast h j]; norm_num

private theorem matP_entry_pos (i j : Fin 4) : 0 < matP i j :=
  mul_pos (by norm_num) (Int.cast_pos.mpr (by fin_cases i <;> fin_cases j <;> decide))

private theorem matP_sq_entry_pos (i j : Fin 4) : 0 < (matP ^ 2) i j := by
  rw [pow_two, Matrix.mul_apply]
  exact Finset.sum_pos (fun k _ => mul_pos (matP_entry_pos i k) (matP_entry_pos k j))
    ⟨0, Finset.mem_univ 0⟩

/-- Exact rational algebraic identities for `P`, `Q`, and `N`:
`P = Q + N`, `N = u vᵀ / 120`, `N ^ 2 = 0`, `Q N = 0`, `N Q = 0`,
`Q (Q - I) (5 Q - I) = 0`, and `P ^ 2 = Q ^ 2`. Source:
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`, equation
`eq:dccsp17_nilpotent_deletion_identities`. -/
theorem matrix_identities :
    matP = matQ + matN ∧ matN = (120 : ℝ)⁻¹ • Matrix.vecMulVec vecU vecV ∧
      matN ^ 2 = 0 ∧ matQ * matN = 0 ∧ matN * matQ = 0 ∧
      matQ * (matQ - 1) * ((5 : ℝ) • matQ - 1) = 0 ∧ matP ^ 2 = matQ ^ 2 := by
  have hIntPQ : intP = intQ + intN := by decide
  have hIntN2 : intN * intN = 0 := by decide
  have hIntQN : intQ * intN = 0 := by decide
  have hIntNQ : intN * intQ = 0 := by decide
  have hIntPoly : intQ * (intQ - 120) * (5 * intQ - 120) = 0 := by decide
  have hPQ : matP = matQ + matN := by
    simp only [matP, matQ, matN, lift120, hIntPQ, map_add, smul_add]
  have hNuv : matN = (120 : ℝ)⁻¹ • Matrix.vecMulVec vecU vecV := by
    ext i j; simp [matN, lift120, castM, intN, vecU, vecV, Matrix.vecMulVec]
  have hN2 : matN ^ 2 = 0 := by rw [pow_two, matN, lift120_mul, hIntN2, map_zero, smul_zero]
  have hQN : matQ * matN = 0 := by rw [matQ, matN, lift120_mul, hIntQN, map_zero, smul_zero]
  have hNQ : matN * matQ = 0 := by rw [matQ, matN, lift120_mul, hIntNQ, map_zero, smul_zero]
  have hPoly : matQ * (matQ - 1) * ((5 : ℝ) • matQ - 1) = 0 := by
    have hCastQ : castM intQ = (120 : ℝ) • matQ := by simp [matQ, lift120, smul_smul]
    have hM := congrArg castM hIntPoly
    simp only [map_mul, map_sub, map_ofNat, map_zero, hCastQ] at hM
    have hNat (k : ℕ) : (k : Matrix (Fin 4) (Fin 4) ℝ) = (k : ℝ) • 1 := by
      rw [← Algebra.algebraMap_eq_smul_one, map_natCast]
    have h5 : (5 : Matrix (Fin 4) (Fin 4) ℝ) * ((120 : ℝ) • matQ) =
        (120 : ℝ) • ((5 : ℝ) • matQ) := by
      rw [show (5 : Matrix (Fin 4) (Fin 4) ℝ) = (5 : ℝ) • 1 from hNat 5,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_comm]
    rw [h5, show (120 : Matrix (Fin 4) (Fin 4) ℝ) = (120 : ℝ) • 1 from hNat 120,
      ← smul_sub, ← smul_sub] at hM
    have hPull : ((120 : ℝ) ^ 3) • (matQ * (matQ - 1) * ((5 : ℝ) • matQ - 1)) = 0 := by
      simpa only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ, pow_zero, one_mul,
        mul_assoc] using hM
    exact (smul_eq_zero.mp hPull).resolve_left (by norm_num)
  have hP2 : matP ^ 2 = matQ ^ 2 := by
    calc
      matP ^ 2 = (matQ + matN) * (matQ + matN) := by rw [hPQ, pow_two]
      _ = matQ * matQ + matQ * matN + matN * matQ + matN * matN := by noncomm_ring
      _ = matQ ^ 2 := by
        rw [hQN, hNQ, ← pow_two, ← pow_two, hN2, add_zero, add_zero, add_zero]
  exact ⟨hPQ, hNuv, hN2, hQN, hNQ, hPoly, hP2⟩

private theorem deletedMap_eq_zero_of_sq_eq_zero (X : Matrix (Fin 4) (Fin 4) ℂ)
    (hX : (deletedMap ^ 2) X = 0) : deletedMap X = 0 := by
  have hMat : matQ = (6 : ℝ) • (matQ ^ 2) + (-5 : ℝ) • (matQ ^ 3) := by
    ext i j
    have hij := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i j) matrix_identities.2.2.2.2.2.1
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_assoc,
      Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
      pow_succ, pow_zero, Matrix.one_mul] at hij ⊢
    linarith
  have hMap : deletedMap = (6 : ℂ) • (deletedMap ^ 2) + (-5 : ℂ) • (deletedMap ^ 3) := by
    have h1 := congrArg diagChannelMap hMat
    rw [diagChannelMap_linear, diagChannelMap_pow matQ (by norm_num),
      diagChannelMap_pow matQ (by norm_num)] at h1
    simpa [deletedMap] using h1
  have hX3 : (deletedMap ^ 3) X = 0 := by
    rw [show (3 : ℕ) = 1 + 2 from rfl, pow_add, pow_one, mul_apply_eq_comp, hX, map_zero]
  rw [hMap]; simp [hX, hX3]

end NilpotentDeletionCounterexample

/-- **Nilpotent zero-eigenspace deletion breaks positivity.**
For the `4 × 4` rational matrices `P = Q + N`, `F_P` is a primitive irreducible
channel of Choi rank 16 sending every density matrix to a positive definite
matrix, and `E = F_P ^ 2` has Choi rank 16 and semisimple zero eigenspace
(`ker E ^ 2 = ker E`). The diagonal map `F_Q` is the exact zero-eigenspace
deletion of `F_P`, satisfies `F_Q ^ 2 = E`, and preserves trace, yet fails
positivity because `(F_Q(E_{11}))_{00} = -1/10 < 0`. Source:
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem nilpotent_deletion_positivity_obstruction :
    let F := NilpotentDeletionCounterexample.rootChannel
    let E := NilpotentDeletionCounterexample.squareChannel
    let G := NilpotentDeletionCounterexample.deletedMap
    let N := NilpotentDeletionCounterexample.nilpotentPart
    IsChannel F ∧ IsPrimitive F ∧ IsIrreducibleMap F ∧
      (∀ ρ ∈ densityMatrices 4, (F ρ).PosDef) ∧
      Channel.choiRank F = 16 ∧ Channel.choiRank E = 16 ∧
      LinearMap.ker (E ^ 2) = LinearMap.ker E ∧ F = G + N ∧ N ≠ 0 ∧ N ^ 2 = 0 ∧
      (∀ X ∈ LinearMap.ker E, G X = 0) ∧ (∀ X ∈ LinearMap.range E, G X = F X) ∧
      G ^ 2 = E ∧ IsTracePreservingMap G ∧
      (G (Matrix.single 1 1 (1 : ℂ))) 0 0 = -(10 : ℂ)⁻¹ ∧ ¬ IsPositiveMap G := by
  open NilpotentDeletionCounterexample in
  have hIds := matrix_identities
  have hPnn : ∀ i j, 0 ≤ matP i j := fun i j => (matP_entry_pos i j).le
  have hPcol := lift120_col_sum (A := intP) fun j => by fin_cases j <;> decide
  have hPrimIrr := diagChannelMap_isPrimitive_and_irreducible_of_pow_entry_pos matP hPnn hPcol
    (n := 1) zero_lt_one (by simpa [pow_one] using matP_entry_pos)
  have hRank16 {R : Matrix (Fin 4) (Fin 4) ℝ} (hpos : ∀ i j, 0 < R i j) :
      Channel.choiRank (diagChannelMap R) = 16 := by
    rw [choiRank_diagChannelMap R (fun i j => (hpos i j).le),
      show (Finset.univ.filter fun p : Fin 4 × Fin 4 => R p.1 p.2 ≠ 0) = Finset.univ by
        ext p; simp [ne_of_gt (hpos p.1 p.2)]]
    decide
  have hSqEq : squareChannel = diagChannelMap (matP ^ 2) :=
    (diagChannelMap_pow matP (by norm_num)).symm
  have hDelSq : deletedMap ^ 2 = squareChannel := by
    rw [hSqEq, deletedMap, ← diagChannelMap_pow matQ (by norm_num), hIds.2.2.2.2.2.2]
  have hDecomp : rootChannel = deletedMap + nilpotentPart := by
    simpa [rootChannel, deletedMap, nilpotentPart, ← hIds.1] using
      (diagChannelMap_linear 1 1 matQ matN)
  have hKerSemi : LinearMap.ker (squareChannel ^ 2) = LinearMap.ker squareChannel := by
    ext X; simp only [LinearMap.mem_ker]
    refine ⟨fun hX => ?_, fun hX => by rw [pow_two, mul_apply_eq_comp, hX, map_zero]⟩
    have hQ4 : (deletedMap ^ 2) ((deletedMap ^ 2) X) = 0 := by
      simpa [← hDelSq, pow_two, mul_apply_eq_comp] using hX
    have hQ3 : (deletedMap ^ 2) (deletedMap X) = 0 := by
      simpa [pow_two, mul_apply_eq_comp] using
        deletedMap_eq_zero_of_sq_eq_zero ((deletedMap ^ 2) X) hQ4
    rw [← hDelSq]
    simpa [pow_two, mul_apply_eq_comp] using deletedMap_eq_zero_of_sq_eq_zero (deletedMap X) hQ3
  have hDelRange : ∀ X ∈ LinearMap.range squareChannel, deletedMap X = rootChannel X := by
    rintro X ⟨Y, rfl⟩; rw [hDecomp, LinearMap.add_apply]
    have hMul : nilpotentPart * squareChannel = 0 := by
      rw [← hDelSq, pow_two, ← mul_assoc, nilpotentPart, deletedMap, ← diagChannelMap_mul,
        hIds.2.2.2.2.1, diagChannelMap_zero, zero_mul]
    rw [show nilpotentPart (squareChannel Y) = 0 by
      simpa only [mul_apply_eq_comp, LinearMap.zero_apply] using
        congrArg (fun T : Module.End ℂ (Matrix (Fin 4) (Fin 4) ℂ) => T Y) hMul, add_zero]
  have hQ01 : matQ 0 1 = -(10 : ℝ)⁻¹ := by
    simp only [matQ, lift120, castM, RingHom.mapMatrix_apply, Matrix.smul_apply, Matrix.map_apply,
      Int.coe_castRingHom, smul_eq_mul]
    rw [show intQ 0 1 = -12 by rfl]; norm_num
  refine ⟨diagChannelMap_isChannel matP hPnn hPcol, hPrimIrr.1, hPrimIrr.2,
    diagChannelMap_posDef_of_entry_pos matP matP_entry_pos, hRank16 matP_entry_pos,
    hSqEq ▸ hRank16 matP_sq_entry_pos, hKerSemi, hDecomp, fun h0 => ?_, ?_,
    fun X hX => deletedMap_eq_zero_of_sq_eq_zero X (by rw [hDelSq]; exact LinearMap.mem_ker.mp hX),
    hDelRange, hDelSq,
    diagChannelMap_isTracePreservingMap matQ (lift120_col_sum fun j => by fin_cases j <;> decide),
    by simp [deletedMap, diagChannelMap_apply, Matrix.single_apply, hQ01],
    diagChannelMap_not_isPositiveMap_of_neg matQ (a := 0) (b := 1) (by rw [hQ01]; norm_num)⟩
  · have hE := congrArg (fun T : Module.End ℂ (Matrix (Fin 4) (Fin 4) ℂ) =>
      T (Matrix.single 0 0 (1 : ℂ)) 0 0) h0
    simp [nilpotentPart, diagChannelMap_apply, Matrix.single_apply, matN, lift120, castM,
      intN, intU, intV] at hE
  · rw [nilpotentPart, ← diagChannelMap_pow matN (by norm_num), hIds.2.2.1, diagChannelMap_zero]

/-! ## Primitive `(1, 3, 3, 1, 1)` self-loop family with unequal reset states -/

namespace PrimitiveSelfLoopFamily

/-- The five cyclic sectors of dimensions `(1, 3, 3, 1, 1)` on `Fin 9`. -/
def sector9 : Fin 9 → Fin 5 := ![0, 1, 1, 1, 2, 2, 2, 3, 4]
/-- Within-sector coordinate index for the two three-dimensional sectors. -/
def subIdx : Fin 9 → Fin 3 := ![0, 0, 1, 2, 0, 1, 2, 0, 0]

/-- Nine-dimensional stochastic matrix with sector dimensions `(1, 3, 3, 1, 1)`,
reset distribution `a` in sector 1, middle branch `M` from sector 1 to sector 2,
and self-loop weight `p` at sector 4. -/
def coupledRootMatrix (a : Fin 3 → ℝ) (p : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 9) (Fin 9) ℝ :=
  Matrix.of fun i j =>
    match sector9 i, sector9 j with
    | 1, 0 => a (subIdx i) | 2, 1 => M (subIdx i) (subIdx j)
    | 3, 2 => 1 | 4, 3 => 1 | 0, 4 => 1 - p | 4, 4 => p | _, _ => 0

/-- The rank-18 root matrix for reset distributions `a, b` and self-loop weight `p`. -/
def rootMatrix (a b : Fin 3 → ℝ) (p : ℝ) : Matrix (Fin 9) (Fin 9) ℝ :=
  coupledRootMatrix a p (Matrix.of fun u _ => b u)

/-- Closed-form matrix of the square of `rootMatrix a b p`, supported on 16 entries. -/
def squareMatrix (a b : Fin 3 → ℝ) (p : ℝ) : Matrix (Fin 9) (Fin 9) ℝ :=
  Matrix.of fun i j =>
    match sector9 i, sector9 j with
    | 2, 0 => b (subIdx i) | 3, 1 => 1 | 4, 2 => 1 | 0, 3 => 1 - p
    | 4, 3 => p | 0, 4 => p * (1 - p) | 1, 4 => (1 - p) * a (subIdx i) | 4, 4 => p * p | _, _ => 0

private def rootSupport (q : Fin 9 × Fin 9) : Bool :=
  match sector9 q.1, sector9 q.2 with
  | 1, 0 | 2, 1 | 3, 2 | 4, 3 | 0, 4 | 4, 4 => true | _, _ => false
private def squareSupport (q : Fin 9 × Fin 9) : Bool :=
  match sector9 q.1, sector9 q.2 with
  | 2, 0 | 3, 1 | 4, 2 | 0, 3 | 4, 3 | 0, 4 | 1, 4 | 4, 4 => true | _, _ => false
private def outsideSupport (q : Fin 9 × Fin 9) : Bool :=
  match sector9 q.1, sector9 q.2 with
  | 1, 0 | 3, 2 | 4, 3 | 0, 4 | 4, 4 => true | _, _ => false
private theorem card_rootSupport :
    (Finset.univ.filter fun q : Fin 9 × Fin 9 => rootSupport q = true).card = 18 := by decide
private theorem card_squareSupport :
    (Finset.univ.filter fun q : Fin 9 × Fin 9 => squareSupport q = true).card = 16 := by decide
private theorem card_outsideSupport :
    (Finset.univ.filter fun q : Fin 9 × Fin 9 => outsideSupport q = true).card = 9 := by decide

private theorem sum_fin9_sector (f : Fin 9 → ℝ) :
    ∑ k : Fin 9, f k = f 0 + (f 1 + f 2 + f 3) + (f 4 + f 5 + f 6) + f 7 + f 8 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_eight]
  change f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 = _
  ring

private theorem coupledRootMatrix_nonneg {a : Fin 3 → ℝ} {p : ℝ}
    {M : Matrix (Fin 3) (Fin 3) ℝ} (ha : ∀ u, 0 ≤ a u) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hM : ∀ u v, 0 ≤ M u v) (i j : Fin 9) : 0 ≤ coupledRootMatrix a p M i j := by
  dsimp only [coupledRootMatrix, Matrix.of_apply]
  generalize sector9 i = si; generalize sector9 j = sj
  fin_cases si <;> fin_cases sj <;> dsimp only
  all_goals first | exact le_rfl | exact zero_le_one | exact ha _ | exact hM _ _ | exact hp0 |
    exact sub_nonneg.mpr hp1

private theorem coupledRootMatrix_col_sum {a : Fin 3 → ℝ} {p : ℝ}
    {M : Matrix (Fin 3) (Fin 3) ℝ} (haSum : ∑ u : Fin 3, a u = 1)
    (hMcol : ∀ v : Fin 3, ∑ u : Fin 3, M u v = 1) (j : Fin 9) :
    ∑ i : Fin 9, coupledRootMatrix a p M i j = 1 := by
  rw [sum_fin9_sector]; dsimp only [coupledRootMatrix, Matrix.of_apply]
  have ha' : a 0 + a 1 + a 2 = 1 := by simpa [Fin.sum_univ_three, add_assoc] using haSum
  have hM' : M 0 (subIdx j) + M 1 (subIdx j) + M 2 (subIdx j) = 1 := by
    simpa [Fin.sum_univ_three, add_assoc] using hMcol (subIdx j)
  generalize sector9 j = sj
  fin_cases sj <;> (dsimp only; simp [sector9, subIdx] at hM' ⊢) <;> linarith

/-- Replacing the middle reset branch by any column-stochastic matrix `M`
carrying `a` to `b` leaves the square equal to `squareMatrix a b p`. -/
theorem coupledRootMatrix_sq {a b : Fin 3 → ℝ} {p : ℝ} {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hMcol : ∀ v : Fin 3, ∑ u : Fin 3, M u v = 1)
    (hMa : ∀ u : Fin 3, ∑ v : Fin 3, M u v * a v = b u) :
    coupledRootMatrix a p M ^ 2 = squareMatrix a b p := by
  ext i j
  rw [pow_two, Matrix.mul_apply, sum_fin9_sector]
  dsimp only [coupledRootMatrix, squareMatrix, Matrix.of_apply]
  have hM' (v : Fin 3) : M 0 v + M 1 v + M 2 v = 1 := by
    simpa [Fin.sum_univ_three, add_assoc] using hMcol v
  have hMa' (u : Fin 3) : M u 0 * a 0 + M u 1 * a 1 + M u 2 * a 2 = b u := by
    simpa [Fin.sum_univ_three, add_assoc] using hMa u
  rw [show sector9 0 = 0 from rfl, show sector9 1 = 1 from rfl, show sector9 2 = 1 from rfl,
    show sector9 3 = 1 from rfl, show sector9 4 = 2 from rfl, show sector9 5 = 2 from rfl,
    show sector9 6 = 2 from rfl, show sector9 7 = 3 from rfl, show sector9 8 = 4 from rfl,
    show subIdx 1 = 0 from rfl, show subIdx 2 = 1 from rfl, show subIdx 3 = 2 from rfl,
    show subIdx 4 = 0 from rfl, show subIdx 5 = 1 from rfl, show subIdx 6 = 2 from rfl]
  generalize sector9 i = si; generalize sector9 j = sj
  fin_cases si <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, zero_mul, add_zero, zero_add, one_mul]
  all_goals
    fin_cases sj <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, add_zero,
      zero_add, mul_one, hM', hMa']
  all_goals ring

private theorem entry_mul_ge_single (A B : Matrix (Fin 9) (Fin 9) ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) (i k j : Fin 9) :
    A i k * B k j ≤ (A * B) i j := by
  rw [Matrix.mul_apply]
  exact Finset.single_le_sum (f := fun m => A i m * B m j)
    (fun m _ => mul_nonneg (hA i m) (hB m j)) (Finset.mem_univ k)

private theorem matPow_nonneg (R : Matrix (Fin 9) (Fin 9) ℝ) (hR : ∀ i j, 0 ≤ R i j) :
    ∀ n i j, 0 ≤ (R ^ n) i j
  | 0, i, j => by by_cases h : i = j <;> simp [h]
  | n + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (matPow_nonneg R hR n i k) (hR k j)

private theorem pow_four_pos_of_chain {R : Matrix (Fin 9) (Fin 9) ℝ} (hR : ∀ i j, 0 ≤ R i j)
    {x₀ x₁ x₂ x₃ x₄ : Fin 9} (h1 : 0 < R x₀ x₁) (h2 : 0 < R x₁ x₂) (h3 : 0 < R x₂ x₃)
    (h4 : 0 < R x₃ x₄) : 0 < (R ^ 4) x₀ x₄ := by
  have h12 := lt_of_lt_of_le (mul_pos h1 h2) (entry_mul_ge_single R R hR hR x₀ x₁ x₂)
  have h34 := lt_of_lt_of_le (mul_pos h3 h4) (entry_mul_ge_single R R hR hR x₂ x₃ x₄)
  have hR2 : ∀ i j, 0 ≤ (R * R) i j := by simpa [pow_two] using matPow_nonneg R hR 2
  rw [show R ^ 4 = (R * R) * (R * R) by simp [pow_succ, mul_assoc]]
  exact lt_of_lt_of_le (mul_pos h12 h34) (entry_mul_ge_single _ _ hR2 hR2 x₀ x₂ x₄)

private def nextStep : Fin 9 → Fin 9 := ![1, 4, 4, 4, 7, 7, 7, 8, 8]
private def prevStep : Fin 9 → Fin 9 := ![8, 0, 0, 0, 1, 1, 1, 4, 8]

/-- The eighth power of `rootMatrix a b p` is entrywise strictly positive. -/
theorem rootMatrix_pow_eight_pos {a b : Fin 3 → ℝ} {p : ℝ} (ha : ∀ u, 0 < a u)
    (hb : ∀ u, 0 < b u) (hp0 : 0 < p) (hp1 : p < 1) (i j : Fin 9) :
    0 < (rootMatrix a b p ^ 8) i j := by
  set R := rootMatrix a b p
  have hR : ∀ x y, 0 ≤ R x y :=
    coupledRootMatrix_nonneg (fun u => (ha u).le) hp0.le hp1.le (fun u _ => (hb u).le)
  have hN (k : Fin 9) : 0 < R (nextStep k) k := match k with
    | 0 => ha 0
    | 1 | 2 | 3 => hb 0
    | 4 | 5 | 6 | 7 => zero_lt_one' ℝ
    | 8 => hp0
  have hP (k : Fin 9) : 0 < R k (prevStep k) := match k with
    | 0 => sub_pos.mpr hp1
    | 1 | 2 | 3 => ha _
    | 4 | 5 | 6 => hb _
    | 7 => zero_lt_one' ℝ
    | 8 => hp0
  clear_value R
  have hN4 : ∀ k : Fin 9, nextStep (nextStep (nextStep (nextStep k))) = 8 := by decide
  have hP4 : ∀ k : Fin 9, prevStep (prevStep (prevStep (prevStep k))) = 8 := by decide
  -- generalizing the step maps and `R ^ 4` keeps elaboration from unfolding them
  have hTo8 : 0 < (R ^ 4) 8 j := by
    generalize nextStep = f at hN hN4
    have h := pow_four_pos_of_chain hR (hN (f (f (f j)))) (hN (f (f j))) (hN (f j)) (hN j)
    rwa [hN4 j] at h
  have hFrom8 : 0 < (R ^ 4) i 8 := by
    generalize prevStep = f at hP hP4
    have h := pow_four_pos_of_chain hR (hP i) (hP (f i)) (hP (f (f i))) (hP (f (f (f i))))
    rwa [hP4 i] at h
  rw [show R ^ 8 = R ^ 4 * R ^ 4 by rw [← pow_add]]
  have hS := matPow_nonneg R hR 4
  generalize R ^ 4 = S at hS hFrom8 hTo8 ⊢
  exact (mul_pos hFrom8 hTo8).trans_le (entry_mul_ge_single S S hS hS i 8 j)

/-- Exact Choi rank 18 of the primitive `(1, 3, 3, 1, 1)` self-loop root. -/
theorem choiRank_rootMatrix {a b : Fin 3 → ℝ} {p : ℝ}
    (ha : ∀ u, 0 < a u) (hb : ∀ u, 0 < b u) (hp0 : 0 < p) (hp1 : p < 1) :
    Channel.choiRank (diagChannelMap (rootMatrix a b p)) = 18 := by
  have hR : ∀ i j, 0 ≤ rootMatrix a b p i j :=
    coupledRootMatrix_nonneg (fun u => (ha u).le) hp0.le hp1.le (fun u _ => (hb u).le)
  rw [choiRank_diagChannelMap (rootMatrix a b p) hR, ← card_rootSupport]
  refine congrArg Finset.card (Finset.filter_congr fun ⟨i, j⟩ _ => ?_)
  dsimp only [rootMatrix, coupledRootMatrix, Matrix.of_apply, rootSupport]
  generalize sector9 i = si; generalize sector9 j = sj
  fin_cases si <;> fin_cases sj <;> dsimp only
  all_goals first | exact iff_of_false (not_not.mpr rfl) Bool.false_ne_true |
    exact iff_of_true one_ne_zero rfl | exact iff_of_true (ne_of_gt (ha _)) rfl |
    exact iff_of_true (ne_of_gt (hb _)) rfl | exact iff_of_true (ne_of_gt hp0) rfl |
    exact iff_of_true (ne_of_gt (sub_pos.mpr hp1)) rfl

/-- Exact Choi rank 16 of the square of the primitive `(1, 3, 3, 1, 1)` self-loop root. -/
theorem choiRank_squareMatrix {a b : Fin 3 → ℝ} {p : ℝ}
    (ha : ∀ u, 0 < a u) (hb : ∀ u, 0 < b u) (haSum : ∑ u : Fin 3, a u = 1)
    (hbSum : ∑ u : Fin 3, b u = 1) (hp0 : 0 < p) (hp1 : p < 1) :
    Channel.choiRank ((diagChannelMap (rootMatrix a b p)) ^ 2) = 16 := by
  have hSq : rootMatrix a b p ^ 2 = squareMatrix a b p :=
    coupledRootMatrix_sq (fun _ => hbSum) (fun u => by simp [← Finset.mul_sum, haSum])
  have hSqNN : ∀ i j, 0 ≤ squareMatrix a b p i j := fun i j =>
    hSq ▸ matPow_nonneg _ (coupledRootMatrix_nonneg (fun u => (ha u).le)
      hp0.le hp1.le (fun u _ => (hb u).le)) 2 i j
  rw [← diagChannelMap_pow _ (by norm_num), hSq, choiRank_diagChannelMap _ hSqNN,
    ← card_squareSupport]
  refine congrArg Finset.card (Finset.filter_congr fun ⟨i, j⟩ _ => ?_)
  dsimp only [squareMatrix, Matrix.of_apply, squareSupport]
  generalize sector9 i = si; generalize sector9 j = sj
  fin_cases si <;> fin_cases sj <;> dsimp only
  all_goals first | exact iff_of_false (not_not.mpr rfl) Bool.false_ne_true |
    exact iff_of_true one_ne_zero rfl | exact iff_of_true (ne_of_gt (hb _)) rfl |
    exact iff_of_true (ne_of_gt hp0) rfl | exact iff_of_true (ne_of_gt (sub_pos.mpr hp1)) rfl |
    exact iff_of_true (mul_ne_zero (ne_of_gt hp0) (ne_of_gt (sub_pos.mpr hp1))) rfl |
    exact iff_of_true (mul_ne_zero (ne_of_gt (sub_pos.mpr hp1)) (ne_of_gt (ha _))) rfl |
    exact iff_of_true (mul_ne_zero (ne_of_gt hp0) (ne_of_gt hp0)) rfl

private theorem exists_sparse_stochastic_coupling {a b : Fin 3 → ℝ}
    (ha : ∀ u, 0 < a u) (hb : ∀ u, 0 < b u)
    (haSum : ∑ u : Fin 3, a u = 1) (hbSum : ∑ u : Fin 3, b u = 1) :
    ∃ M : Matrix (Fin 3) (Fin 3) ℝ,
      (∀ u v, 0 ≤ M u v) ∧ (∀ v : Fin 3, ∑ u : Fin 3, M u v = 1) ∧
      (∀ u : Fin 3, ∑ v : Fin 3, M u v * a v = b u) ∧
      (Finset.univ.filter fun q : Fin 3 × Fin 3 => M q.1 q.2 ≠ 0).card ≤ 5 := by
  classical
  obtain ⟨r, row, col, w, hr, hw, hrow, hcol⟩ := SparseCoupling.exists_probability_coupling a b
    (fun u => (ha u).le) (fun u => (hb u).le) haSum hbSum
  have hr5 : r ≤ 5 := by have := Fintype.card_fin 3; omega
  let S (u v : Fin 3) : ℝ := ∑ k : Fin r, if col k = u ∧ row k = v then w k else 0
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun u v => (a v)⁻¹ * S u v
  have hS (u v : Fin 3) : 0 ≤ S u v :=
    Finset.sum_nonneg fun k _ => by split_ifs; exacts [hw k, le_rfl]
  refine ⟨M, fun u v => show 0 ≤ (a v)⁻¹ * S u v from
      mul_nonneg (inv_nonneg.mpr (ha v).le) (hS u v), ?_, ?_, ?_⟩
  · intro v
    change ∑ u : Fin 3, (a v)⁻¹ * S u v = 1
    rw [← Finset.mul_sum, show ∑ u : Fin 3, S u v = a v from by
      rw [Finset.sum_comm]
      have hIn (k : Fin r) : (∑ u : Fin 3, if col k = u ∧ row k = v then w k else 0) =
          if row k = v then w k else 0 := by
        simp only [ite_and, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      simp_rw [hIn]; exact hrow v]
    exact inv_mul_cancel₀ (ne_of_gt (ha v))
  · intro u
    change ∑ v : Fin 3, ((a v)⁻¹ * S u v) * a v = b u
    simp_rw [mul_right_comm _ (S u _), inv_mul_cancel₀ (ne_of_gt (ha _)), one_mul]
    rw [Finset.sum_comm]
    have hIn (k : Fin r) : (∑ v : Fin 3, if col k = u ∧ row k = v then w k else 0) =
        if col k = u then w k else 0 := by
      simp only [and_comm (a := col k = u), ite_and, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp_rw [hIn]; exact hcol u
  · refine (Finset.card_le_card (t := Finset.univ.image fun k : Fin r => (col k, row k)) ?_).trans
      (Finset.card_image_le.trans (by simpa using hr5))
    intro ⟨u, v⟩ hq
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show S u v ≠ 0 from fun h0 => (Finset.mem_filter.mp hq).2 (by simp [M, h0]))
    have hEq : col k = u ∧ row k = v := by by_contra hnot; exact hk (by simp [hnot])
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, Prod.ext hEq.1 hEq.2⟩

private def midPair (uv : Fin 3 × Fin 3) : Fin 9 × Fin 9 :=
  (⟨uv.1.val + 4, by omega⟩, ⟨uv.2.val + 1, by omega⟩)

private theorem choiRank_coupledRootMatrix_le {a : Fin 3 → ℝ} {p : ℝ}
    {M : Matrix (Fin 3) (Fin 3) ℝ} (ha : ∀ u, 0 < a u) (hp0 : 0 < p) (hp1 : p < 1)
    (hM : ∀ u v, 0 ≤ M u v)
    (hCard : (Finset.univ.filter fun q : Fin 3 × Fin 3 => M q.1 q.2 ≠ 0).card ≤ 5) :
    Channel.choiRank (diagChannelMap (coupledRootMatrix a p M)) ≤ 14 := by
  classical
  rw [choiRank_diagChannelMap _ (coupledRootMatrix_nonneg (fun u => (ha u).le) hp0.le hp1.le hM)]
  refine (Finset.card_le_card
      (t := (Finset.univ.filter fun q => outsideSupport q = true) ∪
        (Finset.univ.filter fun uv : Fin 3 × Fin 3 => M uv.1 uv.2 ≠ 0).image midPair) ?_).trans
    ((Finset.card_union_le _ _).trans ?_)
  · intro ⟨i, j⟩ hq
    have hNe : coupledRootMatrix a p M i j ≠ 0 := (Finset.mem_filter.mp hq).2
    by_cases hMid : sector9 i = 2 ∧ sector9 j = 1
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(subIdx i, subIdx j),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [coupledRootMatrix, hMid.1, hMid.2]
          using hNe⟩, ?_⟩)
      rcases hMid with ⟨hi, hj⟩; ext
      · fin_cases i <;> simp [sector9] at hi <;> simp [midPair, subIdx]
      · fin_cases j <;> simp [sector9] at hj <;> simp [midPair, subIdx]
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      dsimp only [outsideSupport]; dsimp only [coupledRootMatrix, Matrix.of_apply] at hNe
      generalize hsi : sector9 i = si at hNe hMid ⊢
      generalize hsj : sector9 j = sj at hNe hMid ⊢
      fin_cases si <;> fin_cases sj <;> dsimp only at hNe hMid ⊢
      all_goals first | rfl | exact False.elim (hNe rfl) | exact False.elim (hMid ⟨rfl, rfl⟩)
  · rw [card_outsideSupport]
    exact (Nat.add_le_add_left Finset.card_image_le 9).trans (by omega)

end PrimitiveSelfLoopFamily

/-- **Primitive `(1, 3, 3, 1, 1)` self-loop family with unequal reset states.**
For positive three-state reset distributions `a, b` and self-loop weight
`p ∈ (0, 1)`, there is a 16-letter period-one irreducible-form tensor `B` whose
transfer map equals the square of the primitive rank-18 channel
`diagChannelMap (rootMatrix a b p)`. The supplied root and its square are
primitive channels of Choi ranks 18 and 16, while replacing the middle branch by
a sparse coupling yields an alternative channel root of Choi rank at most 14 and
hence `IsPRefinable B 2`. Source:
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem primitive_selfLoop_rank_reduction {a b : Fin 3 → ℝ} {p : ℝ}
    (ha : ∀ u, 0 < a u) (hb : ∀ u, 0 < b u)
    (haSum : ∑ u : Fin 3, a u = 1) (hbSum : ∑ u : Fin 3, b u = 1)
    (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ (B : MPSTensor 16 9) (G : Module.End ℂ (Matrix (Fin 9) (Fin 9) ℂ)),
      let F := diagChannelMap (PrimitiveSelfLoopFamily.rootMatrix a b p)
      IsPeriodic 1 B ∧ Nonempty (IsIrreducibleForm B) ∧ Kraus.mapLM B = F ^ 2 ∧
        IsChannel F ∧ IsPrimitive F ∧ IsPrimitive (Kraus.mapLM B) ∧
        Channel.choiRank F = 18 ∧ Channel.choiRank (Kraus.mapLM B) = 16 ∧
        ¬ Channel.HasKrausRankLE F 16 ∧ IsChannel G ∧ Kraus.mapLM B = G ^ 2 ∧
        Channel.choiRank G ≤ 14 ∧ IsPRefinable B 2 := by
  open PrimitiveSelfLoopFamily in
  -- stated before `set`, and `h8` passed at reducible transparency, so that elaboration does
  -- not unfold the real inequalities over matrix powers
  have h8 := @rootMatrix_pow_eight_pos a b p ha hb hp0 hp1
  have hRnn : ∀ i j, 0 ≤ rootMatrix a b p i j :=
    coupledRootMatrix_nonneg (fun u => (ha u).le) hp0.le hp1.le (fun u _ => (hb u).le)
  have hRcol : ∀ j : Fin 9, ∑ i : Fin 9, rootMatrix a b p i j = 1 :=
    coupledRootMatrix_col_sum haSum (fun _ => hbSum)
  have hFprimIrr := diagChannelMap_isPrimitive_and_irreducible_of_pow_entry_pos
    (rootMatrix a b p) hRnn hRcol (n := 8) (by norm_num) (by with_reducible exact h8)
  set R := rootMatrix a b p; set F := diagChannelMap R
  have hFchan : IsChannel F := diagChannelMap_isChannel R hRnn hRcol
  have hSqEq : F ^ 2 = diagChannelMap (R ^ 2) := (diagChannelMap_pow R (by norm_num)).symm
  have hSqPrimIrr : IsPrimitive (F ^ 2) ∧ IsIrreducibleMap (F ^ 2) := by
    rw [hSqEq]
    refine diagChannelMap_isPrimitive_and_irreducible_of_pow_entry_pos (R ^ 2)
      (matPow_nonneg R hRnn 2) (fun j => ?_) (n := 4) (by norm_num)
      (fun i j => by rw [← pow_mul, show 2 * 4 = 8 from rfl]; with_reducible exact h8 i j)
    rw [pow_two]; simp_rw [Matrix.mul_apply]; rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hRcol, one_mul]; exact hRcol j
  have hRankF : Channel.choiRank F = 18 := choiRank_rootMatrix ha hb hp0 hp1
  have hRankSq : Channel.choiRank (F ^ 2) = 16 := choiRank_squareMatrix ha hb haSum hbSum hp0 hp1
  have hSqChan : IsChannel (F ^ 2) := ⟨hFchan.cp.pow 2, hFchan.tp.pow 2⟩
  obtain ⟨B, hB⟩ := exists_tensor_of_hasKrausRankLE (d := 16) (D := 9)
    ⟨16, le_rfl, hRankSq ▸ Channel.hasKrausCard_choiRank_of_cp hSqChan.cp⟩
  have hBper : IsPeriodic 1 B := (IsPeriodic.one_iff_primitive B).2
    ⟨Kraus.isIrreducibleFamily_of_isIrreducibleMap_mapLM B
      (by rw [hB]; exact hSqPrimIrr.2),
     kraus_sum_conjTranspose_mul_of_tp B (Kraus.mapLM B) (fun _ => rfl) (hB ▸ hSqChan.tp),
     hB ▸ hSqPrimIrr.1⟩
  have hBform : Nonempty (IsIrreducibleForm B) := ⟨{
    r := 1, dim := fun _ => 9, blocks := fun _ => B, μ := fun _ => 1, period := fun _ => 1,
    periodic := fun _ => hBper, weight_pos := fun _ => by norm_num,
    sameMPV := fun N σ => by rw [mpv_toTensorFromBlocks_eq_sum]; simp }⟩
  obtain ⟨M, hMnn, hMcol, hMa, hMcard⟩ := exists_sparse_stochastic_coupling ha hb haSum hbSum
  let R' := coupledRootMatrix a p M; let G := diagChannelMap R'
  have hGchan : IsChannel G := diagChannelMap_isChannel R'
    (coupledRootMatrix_nonneg (fun u => (ha u).le) hp0.le hp1.le hMnn)
    (coupledRootMatrix_col_sum haSum hMcol)
  have hGsq : Kraus.mapLM B = G ^ 2 := by
    have hRsq : R ^ 2 = squareMatrix a b p :=
      coupledRootMatrix_sq (fun _ => hbSum) (fun u => by simp [← Finset.mul_sum, haSum])
    rw [hB, hSqEq, hRsq, ← coupledRootMatrix_sq hMcol hMa, diagChannelMap_pow R' (by norm_num)]
  have hGrank : Channel.choiRank G ≤ 14 := choiRank_coupledRootMatrix_le ha hp0 hp1 hMnn hMcard
  refine ⟨B, G, hBper, hBform, hB, hFchan, hFprimIrr.1, hB ▸ hSqPrimIrr.1, hRankF, hB ▸ hRankSq,
    fun hle => by have := Channel.choiRank_le_of_hasKrausRankLE hle; omega, hGchan, hGsq, hGrank,
    isPRefinable_of_channel_root_hasKrausRankLE B (by norm_num) G hGsq
      ⟨Channel.choiRank G, by omega, Channel.hasKrausCard_choiRank_of_cp hGchan.cp⟩⟩

end MPSTensor
