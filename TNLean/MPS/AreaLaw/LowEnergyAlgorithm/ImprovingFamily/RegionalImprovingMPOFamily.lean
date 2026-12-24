/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Entropy.Cut.RegionalViability
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.EnergyEstimate.SoftRegionalEnergy
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.SoftLDTreeCalibration
import QICLean.Algebra.Module.FinSpanOfFinrank
import QICLean.Analysis.Subspace.FamilyImage
import QICLean.Probability.Sampling.ViableSubspaceBootstrap
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.ShortRegionViableFamily
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.SoftLDTreeAsymptotics
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.SoftLDTreeFamily
import TNLean.MPS.Tensor.OpenMPS.OpenMPSCutRank
import TNLean.MPS.Tensor.OpenMPS.OpenMPSProduct
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Viability-improving matrix product operators on an arbitrary interval

This module states the efficient approximate ground-space projectors of ALVV,
arXiv:1602.08828v2, over the full range of inputs of the source: every partition of the chain
into three consecutive blocks, every local dimension, every cutoff and every regional energy
estimate accurate to `10`.

One theorem produces the operators, `exists_regional_improving_mpo_family`. For an interval `J`
and a buffer `w > 0` it gives `D²` matrix product operators on `J`, chosen before the cutoff,
which improve the viability of every subspace of `ℋ_J` from a window `Thi` to a window `Tlo`
bracketing the spectral spaces of `H` below `ε₀ + η` and `ε₀ + η - 3 w`. On an interval of more
than `4 ℓ` sites these are the coefficients of a Chebyshev polynomial of the soft-truncated
Hamiltonian. On a shorter interval there is nothing to truncate: the `q^{2|J|} ≤ D²` matrix units
carry every nonzero subspace onto the whole of `ℋ_J`.

The two source theorems differ only in the choice of the buffer. Under low density,
`3 w = μ / log n` is the prescribed loss of energy. Above a spectral gap `γ`, any `3 w < γ` makes
both spectral spaces equal to the ground space, and then the two windows coincide by dimension.

**Local fix (energy of the regional operator):** in both theorems the source's second item is
false as printed (`TNLean.MPS.AreaLaw.ALVV.regionalEnergyChain_norm_gt`,
`TNLean.MPS.AreaLaw.ALVV.restrictedEnergyCounterexample_approx_gt_half`). It is proved here for
an operator centred at the given estimate, with the least energy taken over all of `ℋ_J`; see
`docs/paper-gaps/alvv16_efficient_low_density_agsp.tex`.

## Main definitions

* `TNLean.MPS.AreaLaw.ALVV.IsViabilityImproving`: a family of operators on an interval turns
  `δ`-viability for one space into `Δ / (1 - δ)²`-viability for another.

## Main results

* `TNLean.MPS.AreaLaw.ALVV.exists_regional_improving_mpo_family`: the family on any interval.
* `TNLean.MPS.AreaLaw.ALVV.exists_efficient_low_density_agsp`: Theorem `t:aisgaplessefficient`,
  and with it the existence Theorem `t:aisgapless`.
* `TNLean.MPS.AreaLaw.ALVV.exists_efficient_gapped_agsp`: Theorem `t:aisefficient`, and with it
  the existence Theorem `t:ais`.
-/

@[expose] public section

open ManyBody (interval)
open Matrix
open scoped ComplexOrder MatrixOrder TensorProduct Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw.ALVV

section Improving

variable {L q K : ℕ}

/-- The operators `W i` on the sites `J` improve viability from `Thi` to `Tlo` with parameter `Δ`:
if a subspace `S` of `ℋ_J` is `δ`-viable for `Thi`, `δ < 1`, then the span of the images `W i S`
is `Δ / (1 - δ)²`-viable for `Tlo`. ALVV, arXiv:1602.08828v2, Theorems `t:ais` and
`t:aisgapless`, last item, lines 1010–1035. -/
def IsViabilityImproving (J : Finset (Fin L))
    (W : Fin K → Matrix (J → Fin q) (J → Fin q) ℂ)
    (Thi Tlo : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))) (Delta : ℝ) : Prop :=
  let Tm := Entropy.regionTensorCoordinates q J
  ∀ (S : Submodule ℂ (EuclideanSpace ℂ (J → Fin q))) (delta : ℝ),
    Submodule.IsViable (F := EuclideanSpace ℂ ({v // v ∉ J} → Fin q)) delta S
      (Thi.map Tm.toLinearEquiv.toLinearMap) → delta < 1 →
    Submodule.IsViable (F := EuclideanSpace ℂ ({v // v ∉ J} → Fin q)) (Delta / (1 - delta) ^ 2)
      (⨆ i, S.map (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := J → Fin q) (W i)).toLinearMap)
      (Tlo.map Tm.toLinearEquiv.toLinearMap)

/-- Viability improvement is monotone in its parameter. -/
theorem IsViabilityImproving.of_le {J : Finset (Fin L)}
    {W : Fin K → Matrix (J → Fin q) (J → Fin q) ℂ}
    {Thi Tlo : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))} {Delta Delta' : ℝ}
    (h : IsViabilityImproving J W Thi Tlo Delta) (hle : Delta ≤ Delta') :
    IsViabilityImproving J W Thi Tlo Delta' := fun S delta hS hdelta ↦
  (h S delta hS hdelta).of_le (div_le_div_of_nonneg_right hle (sq_nonneg _))

/-- One application of an improving family makes a space viable with error `1 / 5` for the upper
spectral space viable with error `1 / 1000` for the lower one, the accuracy required by the energy
estimate `TNLean.MPS.AreaLaw.ALVV.IsRegionalEnergyOperator.exists_compressed_energy`. ALVV,
arXiv:1602.08828v2, Figure `fig:algo1`, lines 1631–1632. -/
theorem IsViabilityImproving.isViable_iSup_map {J : Finset (Fin L)}
    {W : Fin K → Matrix (J → Fin q) (J → Fin q) ℂ}
    {Ghi Glo Thi Tlo : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))} {Delta : ℝ}
    (h : IsViabilityImproving J W Thi Tlo Delta) (hDelta0 : 0 ≤ Delta)
    (hDelta : Delta ≤ 1 / 100000) (hhi : Submodule.IsCloseTo (1 / 10000) Ghi Thi)
    (hlo : Submodule.IsCloseTo (1 / 10000) Tlo Glo)
    {S : Submodule ℂ (EuclideanSpace ℂ (J → Fin q))}
    (hS : Submodule.IsViable (F := EuclideanSpace ℂ ({v // v ∉ J} → Fin q)) (1 / 5) S
      (Ghi.map (Entropy.regionTensorCoordinates q J).toLinearEquiv.toLinearMap)) :
    Submodule.IsViable (F := EuclideanSpace ℂ ({v // v ∉ J} → Fin q)) (1 / 1000)
      (⨆ i, S.map (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := J → Fin q) (W i)).toLinearMap)
      (Glo.map (Entropy.regionTensorCoordinates q J).toLinearEquiv.toLinearMap) := by
  let Tm := Entropy.regionTensorCoordinates q J
  have h1 := Submodule.IsCloseTo.trans hS ((Submodule.isCloseTo_map_iff Tm).mpr hhi) (by norm_num)
  have h2 := h S _ h1 (by norm_num)
  refine (Submodule.IsCloseTo.trans h2 ((Submodule.isCloseTo_map_iff Tm).mpr hlo) ?_).of_le ?_
  · positivity
  · norm_num
    linarith only [hDelta]

/-- Every family improves viability for the zero space. -/
theorem isViabilityImproving_bot (J : Finset (Fin L))
    (W : Fin K → Matrix (J → Fin q) (J → Fin q) ℂ)
    (Thi : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))) (Delta : ℝ) :
    IsViabilityImproving J W Thi ⊥ Delta := by
  intro S delta _ _
  rw [Submodule.map_bot]
  refine Submodule.isCloseTo_iff.mpr fun v hv ↦ ?_
  rw [Submodule.mem_bot] at hv
  simp [hv]

/-- A finite family of matrices can be padded by zero matrices to any larger cardinality
without changing the span of its images. -/
theorem exists_matrix_family_padding {m ι : Type*} [Fintype m] [DecidableEq m] [Fintype ι]
    (U : ι → Matrix m m ℂ) (hK : Fintype.card ι ≤ K) :
    ∃ W : Fin K → Matrix m m ℂ, (∀ j, W j = 0 ∨ ∃ i, W j = U i) ∧
      ∀ S : Submodule ℂ (EuclideanSpace ℂ m),
        (⨆ j, S.map (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := m) (W j)).toLinearMap) =
          ⨆ i, S.map (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := m) (U i)).toLinearMap := by
  classical
  obtain ⟨f, B, hB, hB0, hspan⟩ := Submodule.exists_clm_family_extension_of_card_le hK
    fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (n := m) (U i)
  refine ⟨fun j ↦ (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := m)).symm (B j), fun j ↦ ?_, fun S ↦ ?_⟩
  · by_cases hj : j ∈ Set.range f
    · obtain ⟨i, rfl⟩ := hj
      exact Or.inr ⟨i, by beta_reduce; rw [hB i]; exact StarAlgEquiv.symm_apply_apply _ _⟩
    · exact Or.inl (by beta_reduce; rw [hB0 j hj, map_zero])
  · simp only [StarAlgEquiv.apply_symm_apply]
    exact hspan S

end Improving

section MatrixUnits

variable {L q p r K : ℕ}

/-- The matrix entries of an operator on the interval `[p, r)`, in the increasing coordinates of
its sites, read as a vector on `r - p` sites with paired alphabet. -/
def intervalOperatorVector (hpr : p ≤ r) (hrL : r ≤ L)
    (W : Matrix (interval L p r → Fin q) (interval L p r → Fin q) ℂ) :
    (Fin (r - p) → Fin (q * q)) → ℂ := fun x ↦ W
  (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm
    (x ((intervalShiftOrderIso hpr hrL).symm v))).1)
  (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm
    (x ((intervalShiftOrderIso hpr hrL).symm v))).2)

/-- The zero operator is a matrix product operator of bond dimension one. -/
theorem isOpenMPS_intervalOperatorVector_zero (hpr : p ≤ r) (hrL : r ≤ L) :
    IsOpenMPS (r - p) (q * q) 1 (intervalOperatorVector hpr hrL 0) := by
  have h : intervalOperatorVector (q := q) hpr hrL 0 =
      (0 : ℂ) • fun x ↦ ∏ v : Fin (r - p), (fun _ _ ↦ (1 : ℂ)) v (x v) := by
    rw [zero_smul]; rfl
  rw [h]
  exact (isOpenMPS_prod fun _ _ ↦ 1).smul 0

/-- A matrix unit of configurations is a matrix product operator of bond dimension one. -/
theorem isOpenMPS_intervalOperatorVector_single (hpr : p ≤ r) (hrL : r ≤ L)
    (a b : interval L p r → Fin q) :
    IsOpenMPS (r - p) (q * q) 1 (intervalOperatorVector hpr hrL (Matrix.single a b 1)) := by
  classical
  let e := intervalShiftOrderIso hpr hrL
  let f : Fin (r - p) → Fin (q * q) → ℂ := fun v i ↦
    if (finProdFinEquiv.symm i).1 = a (e v) ∧ (finProdFinEquiv.symm i).2 = b (e v) then 1 else 0
  have heq : intervalOperatorVector hpr hrL (Matrix.single a b 1) =
      fun x ↦ ∏ v, f v (x v) := by
    funext x
    simp only [f, intervalOperatorVector, Matrix.single_apply, Finset.prod_ite_zero,
      Finset.prod_const_one, Finset.mem_univ, true_imp_iff, forall_and]
    refine if_congr (and_congr ?_ ?_) rfl rfl
    · exact ⟨fun h v ↦ by simpa [e] using (congrFun h (e v)).symm,
        fun h ↦ funext fun v ↦ by simpa [e] using (h (e.symm v)).symm⟩
    · exact ⟨fun h v ↦ by simpa [e] using (congrFun h (e v)).symm,
        fun h ↦ funext fun v ↦ by simpa [e] using (h (e.symm v)).symm⟩
  rw [heq]
  exact isOpenMPS_prod f

/-- If `q^{2|J|} ≤ K`, the matrix units on the interval `J`, padded by zero, are `K` matrix product
operators of bond dimension one that carry each nonzero subspace onto `ℋ_J`. ALVV,
arXiv:1602.08828v2, Theorems `t:ais` and `t:aisgapless`, lines 1010–1041, for blocks shorter than
the truncation collars. -/
theorem exists_matrixUnit_spanning_family (hpr : p ≤ r) (hrL : r ≤ L)
    (hK : q ^ (2 * (interval L p r).card) ≤ K) :
    ∃ W : Fin K → Matrix (interval L p r → Fin q) (interval L p r → Fin q) ℂ,
      (∀ i, IsOpenMPS (r - p) (q * q) 1 (intervalOperatorVector hpr hrL (W i))) ∧
      ∀ S : Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q)), S ≠ ⊥ →
        ⨆ i, S.map (Matrix.toEuclideanCLM (𝕜 := ℂ)
          (n := interval L p r → Fin q) (W i)).toLinearMap = ⊤ := by
  classical
  let mid := interval L p r → Fin q
  let U : mid × mid → Matrix mid mid ℂ := fun s ↦ Matrix.single s.1 s.2 1
  obtain ⟨W, hW, hspan⟩ := exists_matrix_family_padding (K := K) U (by
    simpa only [mid, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
      ← pow_add, ← two_mul] using hK)
  refine ⟨W, fun i ↦ ?_, fun S hS0 ↦ ?_⟩
  · rcases hW i with h | ⟨s, h⟩
    · rw [h]; exact isOpenMPS_intervalOperatorVector_zero hpr hrL
    · rw [h]; exact isOpenMPS_intervalOperatorVector_single hpr hrL s.1 s.2
  · let b : Module.Basis mid ℂ (EuclideanSpace ℂ mid) := (EuclideanSpace.basisFun mid ℂ).toBasis
    have hU (s : mid × mid) :
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := mid) (U s)).toLinearMap =
          (b.coord s.2).smulRight (b s.1) := by
      refine b.ext fun c ↦ ?_
      ext x
      by_cases hc : c = s.2 <;>
        simp [U, b, hc, Matrix.single_apply, PiLp.single_apply, eq_comm]
    rw [hspan S]
    simp only [hU]
    rw [iSup_prod]
    exact Submodule.iSup_map_basis_matrixUnits_eq_top b S hS0

/-- **Short intervals.** A spanning family of operators on the interval `J` improves viability for
every space with every nonnegative parameter, for words of every length: words of positive length
carry each nonzero subspace onto `ℋ_J`. ALVV, arXiv:1602.08828v2, Theorems `t:ais` and
`t:aisgapless`, lines 1010–1041, for blocks shorter than the truncation collars. -/
theorem isViable_iSup_map_words_of_spanning
    {W : Fin K → Matrix (interval L p r → Fin q) (interval L p r → Fin q) ℂ}
    (hW : ∀ S : Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q)), S ≠ ⊥ →
      ⨆ i, S.map (Matrix.toEuclideanCLM (𝕜 := ℂ)
        (n := interval L p r → Fin q) (W i)).toLinearMap = ⊤)
    (T : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))) {Delta : ℝ} (hDelta : 0 ≤ Delta)
    (pow : ℕ) (S : Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q))) (delta : ℝ)
    (hS : Submodule.IsViable (F := EuclideanSpace ℂ ({v // v ∉ interval L p r} → Fin q)) delta S
      (T.map (Entropy.regionTensorCoordinates q (interval L p r)).toLinearEquiv.toLinearMap))
    (hdelta : delta < 1) :
    Submodule.IsViable (F := EuclideanSpace ℂ ({v // v ∉ interval L p r} → Fin q))
      (Delta ^ pow / (1 - delta) ^ 2)
      (⨆ u : Fin pow → Fin K, S.map ((List.ofFn fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ)
        (n := interval L p r → Fin q) (W (u j))).prod : _ →ₗ[ℂ] _))
      (T.map (Entropy.regionTensorCoordinates q (interval L p r)).toLinearEquiv.toLinearMap) := by
  by_cases hT : T.map
      (Entropy.regionTensorCoordinates q (interval L p r)).toLinearEquiv.toLinearMap = ⊥
  · rw [hT]
    refine Submodule.isCloseTo_iff.mpr fun v hv ↦ ?_
    rw [Submodule.mem_bot] at hv
    simp [hv]
  have hS0 : S ≠ ⊥ := Submodule.isViable_ne_bot_of_target_ne_bot hS hdelta hT
  cases pow with
  | zero =>
    have hSup : (⨆ u : Fin 0 → Fin K, S.map ((List.ofFn fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ)
        (n := interval L p r → Fin q) (W (u j))).prod : _ →ₗ[ℂ] _)) = S := by
      simp only [List.ofFn_zero, List.prod_nil, ciSup_unique]
      exact Submodule.map_id S
    rw [hSup]
    refine Submodule.IsCloseTo.of_le hS ?_
    rw [pow_zero, le_div_iff₀ (pow_pos (by linarith only [hdelta]) 2)]
    rcases le_or_gt 0 delta with h | h
    · nlinarith only [h, hdelta, mul_nonneg h (sub_nonneg.mpr hdelta.le)]
    · nlinarith only [h, sq_nonneg (1 - delta)]
  | succ k =>
    have hne : (⊤ : Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q))) ≠ ⊥ :=
      fun h ↦ hS0 (eq_bot_iff.mpr (h ▸ le_top))
    rw [Submodule.iSup_map_word_eq_top (fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℂ)
      (n := interval L p r → Fin q) (W i)) S (hW S hS0) (hW ⊤ hne) k]
    exact Submodule.isViable_top _ (div_nonneg (pow_nonneg hDelta _) (sq_nonneg _)) _

/-- The matrix units on an interval improve every space viable for a nonzero target, for ordered
words of every length and for one normalized application. They serve the intervals of at most
`4 * ell` sites in ALVV, arXiv:1602.08828v2, Figure `fig:algo1`, lines 1621–1643. -/
theorem exists_matrixUnit_target_word_family {D : ℕ} (hpr : p ≤ r) (hrL : r ≤ L)
    (hK : q ^ (2 * (interval L p r).card) ≤ D) {Delta : ℝ}
    (hDelta0 : 0 ≤ Delta) (T : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))) (hT : T ≠ ⊥) :
    ∃ F : Fin D → EuclideanSpace ℂ (interval L p r → Fin q) →L[ℂ]
      EuclideanSpace ℂ (interval L p r → Fin q),
    (∀ (power : ℕ) (S : Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q))) (delta : ℝ),
      Submodule.IsViable delta S (T.map (Entropy.regionTensorCoordinates q
        (interval L p r)).toLinearEquiv.toLinearMap) → delta < 1 →
      let grow := ⨆ w : Fin power → Fin D,
        S.map ((List.ofFn (fun j ↦ F (w j))).prod : _ →ₗ[ℂ] _)
      Module.finrank ℂ grow ≤ D ^ power * Module.finrank ℂ S ∧
        Submodule.IsViable (Delta ^ power / (1 - delta) ^ 2) grow
          (T.map (Entropy.regionTensorCoordinates q
            (interval L p r)).toLinearEquiv.toLinearMap)) ∧
    ∀ delta, 0 ≤ delta → delta < 1 →
      ∀ S : Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q)),
      Submodule.IsCloseTo delta (Submodule.prodExt S ({v // v ∉ interval L p r} → Fin q))
        (T.map (Entropy.regionConfigurationSplit q
          (interval L p r)).toLinearEquiv.toLinearMap) →
      Submodule.IsCloseTo (Delta * delta / (1 - delta + Delta * delta))
        (Submodule.prodExt (⨆ i, S.map (F i).toLinearMap)
          ({v // v ∉ interval L p r} → Fin q))
        (T.map (Entropy.regionConfigurationSplit q
          (interval L p r)).toLinearEquiv.toLinearMap) := by
  classical
  obtain ⟨W, _, hW⟩ := exists_matrixUnit_spanning_family hpr hrL hK
  let F := fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (n := interval L p r → Fin q) (W i)
  refine ⟨F, fun power S delta hS hdelta1 ↦ ⟨?_,
    isViable_iSup_map_words_of_spanning hW T hDelta0 power S delta hS hdelta1⟩,
    fun delta hdelta0 hdelta1 S hS ↦ ?_⟩
  · refine (Submodule.finrank_iSup_map_le_card_mul S _).trans_eq ?_
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  · have hS0 : S ≠ ⊥ := Submodule.isViable_ne_bot_of_target_ne_bot
      ((Entropy.isCloseTo_prodExt_region_iff_isViable (interval L p r) S T).mp hS) hdelta1
      (fun h ↦ hT (Submodule.map_injective_of_injective (LinearEquiv.injective _)
        (h.trans (Submodule.map_bot _).symm)))
    refine (Entropy.isCloseTo_prodExt_region_iff_isViable (interval L p r) _ T).mpr ?_
    rw [show ⨆ i, S.map (F i).toLinearMap = ⊤ from hW S hS0]
    exact Submodule.isViable_top _ (div_nonneg (mul_nonneg hDelta0 hdelta0)
      (add_nonneg (sub_nonneg.mpr hdelta1.le) (mul_nonneg hDelta0 hdelta0))) _

/-- **Short intervals.** If `q^{2|J|} ≤ K`, the matrix units on the interval `J`, padded by zero,
are `K` matrix product operators of bond dimension one that improve viability for every space
with every nonnegative parameter. ALVV, arXiv:1602.08828v2, Theorems `t:ais` and `t:aisgapless`,
lines 1010–1041, for blocks shorter than the truncation collars. -/
theorem exists_matrixUnit_improving_family (hpr : p ≤ r) (hrL : r ≤ L)
    (hK : q ^ (2 * (interval L p r).card) ≤ K) :
    ∃ W : Fin K → Matrix (interval L p r → Fin q) (interval L p r → Fin q) ℂ,
      (∀ i, IsOpenMPS (r - p) (q * q) 1 (intervalOperatorVector hpr hrL (W i))) ∧
      ∀ (T : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))) (Delta : ℝ), 0 ≤ Delta →
        IsViabilityImproving (interval L p r) W T T Delta := by
  obtain ⟨W, hWB, hW⟩ := exists_matrixUnit_spanning_family hpr hrL hK
  refine ⟨W, hWB, fun T Delta hDelta S delta hS hdelta ↦ ?_⟩
  have h := isViable_iSup_map_words_of_spanning hW T hDelta 1 S delta hS hdelta
  rwa [pow_one, Submodule.iSup_map_ofFn_prod_fin_one (fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℂ)
    (n := interval L p r → Fin q) (W i)) S] at h

/-- On an interval of at most `4 ℓ` sites the number `q^{2|J|}` of matrix units is at most the
number `Dc²` of operators of the soft-truncated Chebyshev family. ALVV, arXiv:1602.08828v2,
Theorems `t:ais` and `t:aisgapless`, first item, lines 1010–1041. -/
theorem pow_two_mul_card_interval_le_softCount {ell : ℕ} (hq : 1 ≤ q) (hell : 1 ≤ ell)
    (hpr : p ≤ r) (hrL : r ≤ L) (hlen : r - p ≤ 4 * ell) :
    q ^ (2 * (interval L p r).card) ≤
      ((4 * ell ^ 2 + 1) * (q * ell ^ 2) ^ (36 * ell + 4 * (ell ^ 2 / ell))) ^ 2 := by
  have hcard : (interval L p r).card = r - p := by
    rw [← Fintype.card_coe, ← Fintype.card_congr (intervalShiftOrderIso hpr hrL).toEquiv,
      Fintype.card_fin]
  have hk : 1 ≤ ell ^ 2 := Nat.one_le_pow _ _ (by omega)
  rw [hcard]
  calc q ^ (2 * (r - p)) ≤ (q * ell ^ 2) ^ (2 * (r - p)) :=
        Nat.pow_le_pow_left (Nat.le_mul_of_pos_right q hk) _
    _ ≤ (q * ell ^ 2) ^ ((36 * ell + 4 * (ell ^ 2 / ell)) * 2) :=
        Nat.pow_le_pow_right (Nat.mul_pos hq hk) (by omega)
    _ = ((q * ell ^ 2) ^ (36 * ell + 4 * (ell ^ 2 / ell))) ^ 2 := pow_mul _ _ _
    _ ≤ _ := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) 2

end MatrixUnits

section Family

variable {L q p r : ℕ}

/-- A strict contraction bound leaves room for a positive parameter. -/
private theorem exists_pos_contraction {D : ℕ} (hD : 1 ≤ D) {Delta : ℝ} (h0 : 0 ≤ Delta)
    (h : (D : ℝ) ^ 12 * Delta < 1 / 100000) :
    ∃ Delta', 0 < Delta' ∧ Delta ≤ Delta' ∧ (D : ℝ) ^ 12 * Delta' < 1 / 100000 := by
  have hD0 : (0 : ℝ) < (D : ℝ) ^ 12 := pow_pos (by exact_mod_cast hD) _
  have hlt : Delta < 1 / 100000 / (D : ℝ) ^ 12 := by
    rwa [lt_div_iff₀ hD0, mul_comm]
  obtain ⟨Delta', h1, h2⟩ := exists_between hlt
  exact ⟨Delta', h0.trans_lt h1, h1.le, by rwa [lt_div_iff₀ hD0, mul_comm] at h2⟩

/-- **Viability-improving matrix product operators on an interval.** Let `H` be a
nearest-neighbour Hamiltonian with `0 ≤ h_i ≤ 1` on `L` sites, `J = [p, r)` any interval, `w > 0`
and `η_max ≥ 0`, and put `S = log (q / min w 1) + log (η_max + 3) + 20` and
`ℓ = ⌈10¹² (η_max + 3)² S² / min w 1⌉`. There are `D²` matrix product operators on `J` with
`log D ≤ 581 ℓ S` and bond dimension `B`, `log B ≤ 11 ℓ² (10 log(L + 2) + 101 S) log q`, chosen
before the cutoff, such that for every `η ≤ η_max` there are subspaces `Tlo ≤ Thi` with
`H_{[ε₀, ε₀ + η]}` close to `Thi`, `Tlo` close to `H_{[ε₀, ε₀ + η - 3 w]}`, and a `Δ > 0` with
`D¹² Δ < 10⁻⁵` for which the operators improve viability from `Thi` to `Tlo`.

This is the common content of ALVV, arXiv:1602.08828v2, Theorems `t:ais`, `t:aisgapless`,
`t:aisefficient` and `t:aisgaplessefficient`, lines 1010–1041 and 1360–1457. -/
theorem exists_regional_improving_mpo_family [NeZero q] (hpr : p ≤ r) (hrL : r ≤ L)
    {w etaMax : ℝ} (hw : 0 < w) (hetaMax : 0 ≤ etaMax) (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1) :
    let S := fourthOrderLogScale q (min w 1) etaMax
    let ell := softLDTreeEll q w etaMax
    let hH : Φ.hamiltonian.IsHermitian :=
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
    let G := fun eta : ℝ ↦ Submodule.spectralSpanLE
      hH.eigenvectorBasis hH.eigenvalues (minEigenvalue hH + eta)
    ∃ (D B : ℕ) (W : Fin (D ^ 2) →
        Matrix (interval L p r → Fin q) (interval L p r → Fin q) ℂ),
      1 ≤ D ∧ 1 ≤ B ∧ Real.log D ≤ 581 * (ell : ℝ) * S ∧
      Real.log B ≤ 11 * (ell : ℝ) ^ 2 * (10 * Real.log ((L : ℝ) + 2) + 101 * S) * Real.log q ∧
      (∀ i, IsOpenMPS (r - p) (q * q) B (intervalOperatorVector hpr hrL (W i))) ∧
      ∀ eta ≤ etaMax, ∃ (Thi Tlo : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))) (Delta : ℝ),
        Tlo ≤ Thi ∧ Submodule.IsCloseTo (1 / 10000) (G eta) Thi ∧
        Submodule.IsCloseTo (1 / 10000) Tlo (G (eta - 3 * w)) ∧
        0 < Delta ∧ (D : ℝ) ^ 12 * Delta < 1 / 100000 ∧
        IsViabilityImproving (interval L p r) W Thi Tlo Delta := by
  intro S ell hH G
  have hq1 : 1 ≤ q := Nat.pos_of_neZero q
  have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq1)
  have hLL : 0 ≤ Real.log ((L : ℝ) + 2) :=
    Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) L])
  have hS20 : 20 ≤ S := (softLDTree_scale_bounds hq1 hw hetaMax).1
  have hGmono (eta : ℝ) : G (eta - 3 * w) ≤ G eta :=
    Submodule.spectralSpanLE_mono_cutoff _ _ (by linarith only [hw])
  -- A family of matrix units serves whenever its cardinality fits.
  have hshort (D : ℕ) (hD : 1 ≤ D) (hDlog : Real.log D ≤ 581 * (ell : ℝ) * S)
      (hcard : q ^ (2 * (interval L p r).card) ≤ D ^ 2) :
      ∃ (D B : ℕ) (W : Fin (D ^ 2) →
          Matrix (interval L p r → Fin q) (interval L p r → Fin q) ℂ),
        1 ≤ D ∧ 1 ≤ B ∧ Real.log D ≤ 581 * (ell : ℝ) * S ∧
        Real.log B ≤ 11 * (ell : ℝ) ^ 2 * (10 * Real.log ((L : ℝ) + 2) + 101 * S) * Real.log q ∧
        (∀ i, IsOpenMPS (r - p) (q * q) B (intervalOperatorVector hpr hrL (W i))) ∧
        ∀ eta ≤ etaMax, ∃ (Thi Tlo : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q)))
            (Delta : ℝ),
          Tlo ≤ Thi ∧ Submodule.IsCloseTo (1 / 10000) (G eta) Thi ∧
          Submodule.IsCloseTo (1 / 10000) Tlo (G (eta - 3 * w)) ∧
          0 < Delta ∧ (D : ℝ) ^ 12 * Delta < 1 / 100000 ∧
          IsViabilityImproving (interval L p r) W Thi Tlo Delta := by
    obtain ⟨W, hWB, hWv⟩ := exists_matrixUnit_improving_family hpr hrL hcard
    obtain ⟨Delta, hDelta, -, hDD⟩ := exists_pos_contraction hD le_rfl (by norm_num)
    refine ⟨D, 1, W, hD, le_rfl, hDlog, ?_, hWB, fun eta _ ↦ ⟨G eta, G eta, Delta, le_rfl,
      Submodule.isCloseTo_of_le (by norm_num) le_rfl,
      Submodule.isCloseTo_of_le (by norm_num) (hGmono eta), hDelta, hDD, hWv _ _ hDelta.le⟩⟩
    rw [Nat.cast_one, Real.log_one]
    positivity
  rcases Nat.lt_or_ge 1 q with hq | hq
  swap
  · obtain rfl : q = 1 := le_antisymm hq hq1
    exact hshort 1 le_rfl (by rw [Nat.cast_one, Real.log_one]; positivity) (by simp)
  obtain ⟨hell100, hDc2, -, -, hlogD2, -, -, hbond⟩ :=
    softLDTree_parameter_summary (L := L) hq hw hetaMax
  have hlogD : Real.log (((4 * ell ^ 2 + 1) * (q * ell ^ 2) ^
      (36 * ell + 4 * (ell ^ 2 / ell)) : ℕ) : ℝ) ≤ 581 * (ell : ℝ) * S := by
    rw [Nat.cast_pow, Real.log_pow] at hlogD2
    push_cast at hlogD2 ⊢
    linarith only [hlogD2]
  rcases Nat.lt_or_ge (4 * ell) (r - p) with hlong | hlen
  swap
  · exact hshort _ (one_le_two.trans hDc2) hlogD
      (pow_two_mul_card_interval_le_softCount hq1 (by omega) hpr hrL hlen)
  obtain ⟨-, -, -, -, -, -, -, n, U, hn, hUB, hU⟩ :=
    exists_long_interval_fourthOrder_soft_ld_word_family q hq w hw etaMax hetaMax L p r hpr hrL
      hlong Φ h0 h1
  obtain ⟨W, hW, hspan⟩ := exists_matrix_family_padding U ((Fintype.card_fin n).trans_le hn)
  have hlogB := Real.log_le_log (by positivity) hbond
  rw [Real.log_exp] at hlogB
  refine ⟨_, _, W, one_le_two.trans hDc2, Nat.one_le_pow _ _ (Nat.succ_pos _), hlogD, hlogB,
    fun i ↦ ?_, fun eta heta ↦ ?_⟩
  · rcases hW i with h | ⟨j, h⟩
    · rw [h]
      exact (isOpenMPS_intervalOperatorVector_zero hpr hrL).mono (Nat.one_le_pow _ _ (by omega))
    · rw [h]; exact hUB j
  · rcases lt_or_ge eta 0 with hneg | hpos
    · have hbot (c : ℝ) (hc : c < 0) : G c = ⊥ :=
        spectralSpanLE_eq_bot_of_lt_minEigenvalue hH (by linarith only [hc])
      obtain ⟨Delta, hDelta, -, hDD⟩ :=
        exists_pos_contraction (one_le_two.trans hDc2) le_rfl (by norm_num)
      exact ⟨⊥, ⊥, Delta, le_rfl, Submodule.isCloseTo_of_le (by norm_num) bot_le,
        Submodule.isCloseTo_of_le (by norm_num) (hbot _ (by linarith only [hneg, hw])).le,
        hDelta, hDD, isViabilityImproving_bot _ _ _ _⟩
    · obtain ⟨a, b, -, -, e, x, E, -, -, -, -, -, hcenter⟩ := hU
      obtain ⟨-, -, -, -, -, hwin⟩ := hcenter e (fun j _ ↦ by linarith only) (fun j _ ↦ le_rfl)
      obtain ⟨Thi, Tlo, Delta, hDelta, hle, hhi, hlo, hDD, hv⟩ := hwin eta hpos heta
      rw [Nat.cast_pow, ← pow_mul] at hDD
      obtain ⟨Delta', hpos', hle', hDD'⟩ :=
        exists_pos_contraction (one_le_two.trans hDc2) hDelta hDD
      refine ⟨Thi, Tlo, Delta', hle, hhi, hlo, hpos', hDD', IsViabilityImproving.of_le ?_ hle'⟩
      intro T delta hT hdelta
      have h := (hv 1 T delta hT hdelta).2
      rw [pow_one] at h
      rw [hspan T, ← Submodule.iSup_map_ofFn_prod_fin_one (fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℂ)
        (n := interval L p r → Fin q) (U i)) T]
      exact h

/-- **Efficient approximate ground-space projectors under low density** (ALVV,
arXiv:1602.08828v2, Theorem `t:aisgaplessefficient`, lines 1424–1437, containing the existence
Theorem `t:aisgapless`, lines 1027–1041; energy item corrected). Let `H` be a nearest-neighbour
Hamiltonian with `0 ≤ h_i ≤ 1` on `L ≥ 2` sites, `M = [p, r)` any interval, `η_max ≥ 0` and
`μ > 0`. With `K = 2 · 10¹² (η_max + 3)² (μ + 12)`, `Λ = log(L + 2)` and
`S = log (q / min (μ / (3 log L)) 1) + log (η_max + 3) + 20`, there are `D²` matrix product
operators on `M` with

* `log D ≤ 581 K (Λ / μ) S³` and bond dimension at most `exp (1221 K² (Λ³ / μ²) log q S⁵)`;
* for every `η₁ ≤ η_max`, subspaces `Tlo ≤ Thi` with `H_{[ε₀, ε₀ + η₁]}` being `0.005`-close to
  `Thi` and `Tlo` being `0.005`-close to `H_{[ε₀, ε₀ + η₁ - μ / log L]}`, and a `Δ > 0` with
  `D¹² Δ < 10⁻⁵` such that the operators improve viability from `Thi` to `Tlo`;
* for every estimate `|ε_M - ε'| ≤ 10`, a Hermitian matrix product operator `Z` on `M` of norm at
  most `144` with `|ε_M - (ε' - 10 + λ₁(Z))| < 1 / 2`.

The density assumption of the source is not needed for these conclusions. -/
theorem exists_efficient_low_density_agsp [NeZero q] (hL : 2 ≤ L) (hpr : p ≤ r) (hrL : r ≤ L)
    {mu etaMax : ℝ} (hmu : 0 < mu) (hetaMax : 0 ≤ etaMax) (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1) :
    let K : ℝ := (2000000000000 : ℝ) * (etaMax + 3) ^ 2 * (mu + 12)
    let S := fourthOrderLogScale q (min (mu / (3 * Real.log L)) 1) etaMax
    let LL := Real.log ((L : ℝ) + 2)
    let hH : Φ.hamiltonian.IsHermitian :=
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
    let hHM := (posSemidef_regionalHamiltonian hpr hrL h0).isHermitian
    let G := fun eta : ℝ ↦ Submodule.spectralSpanLE
      hH.eigenvectorBasis hH.eigenvalues (minEigenvalue hH + eta)
    (∃ (D B : ℕ) (W : Fin (D ^ 2) →
        Matrix (interval L p r → Fin q) (interval L p r → Fin q) ℂ),
      1 ≤ D ∧ 1 ≤ B ∧ Real.log D ≤ 581 * K * (LL / mu) * S ^ 3 ∧
      Real.log B ≤ 11 * K ^ 2 * 111 * (LL ^ 3 / mu ^ 2) * Real.log q * S ^ 5 ∧
      (∀ i, IsOpenMPS (r - p) (q * q) B (intervalOperatorVector hpr hrL (W i))) ∧
      ∀ eta₁ ≤ etaMax,
        ∃ (Thi Tlo : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))) (Delta : ℝ),
          Tlo ≤ Thi ∧ Submodule.IsCloseTo 0.005 (G eta₁) Thi ∧
          Submodule.IsCloseTo 0.005 Tlo (G (eta₁ - mu / Real.log L)) ∧
          0 < Delta ∧ (D : ℝ) ^ 12 * Delta < 1 / 100000 ∧
          IsViabilityImproving (interval L p r) W Thi Tlo Delta) ∧
    ∃ B : ℕ, 1 ≤ B ∧ Real.log B ≤ (30 * LL + 160) * Real.log q ∧
      ∀ epsHat : ℝ, |minEigenvalue hHM - epsHat| ≤ 10 →
        ∃ (Z : Matrix (Fin (r - p) → Fin q) (Fin (r - p) → Fin q) ℂ) (hZ : Z.IsHermitian),
          IsOpenMPS (r - p) (q * q) B (fun w ↦ Z
            (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).1)
            (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).2)) ∧
          ‖Z‖ ≤ 144 ∧ |minEigenvalue hHM - (epsHat - 10 + minEigenvalue hZ)| < 1 / 2 := by
  intro K S LL hH hHM G
  refine ⟨?_, exists_centered_regional_energy_mpo (by omega) hpr hrL Φ h0 h1⟩
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hlogL : 0 < Real.log (L : ℝ) := Real.log_pos (by linarith only [hLR])
  have hLL : Real.log (L : ℝ) ≤ LL :=
    Real.log_le_log (by linarith only [hLR]) (by linarith only)
  have hw : 0 < mu / (3 * Real.log L) := by positivity
  have hwlo : mu / (12 * LL) ≤ mu / (3 * Real.log L) :=
    div_le_div_of_nonneg_left hmu.le (by positivity) (by linarith only [hLL, hlogL])
  have hLL1 : 1 ≤ LL := by
    have h4 : (4 : ℝ) ≤ (L : ℝ) + 2 := by linarith only [hLR]
    exact (Real.le_log_iff_exp_le (by positivity)).mpr
      (by linarith only [Real.exp_one_lt_d9, h4])
  obtain ⟨hS20, hell, hbb⟩ := softLDTreeEll_shrinking_bounds (q := q) hL
    (Nat.pos_of_neZero q) hetaMax hmu hmu.le
      (le_mul_of_one_le_right hmu.le hLL1) hw hwlo
  obtain ⟨D, B, W, hD, hB, hlogD, hlogB, hWB, hwin⟩ :=
    exists_regional_improving_mpo_family hpr hrL hw hetaMax Φ h0 h1
  refine ⟨D, B, W, hD, hB, ?_, hlogB.trans hbb, hWB, fun eta₁ heta ↦ ?_⟩
  · have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hell (by norm_num : (0 : ℝ) ≤ 581))
      (by linarith only [hS20] : 0 ≤ S)
    refine hlogD.trans (h.trans_eq ?_)
    dsimp only [K, LL, S]; ring
  · obtain ⟨Thi, Tlo, Delta, hle, hhi, hlo, hrest⟩ := hwin eta₁ heta
    have h3w : 3 * (mu / (3 * Real.log L)) = mu / Real.log L := by field_simp
    rw [h3w] at hlo
    exact ⟨Thi, Tlo, Delta, hle, hhi.of_le (by norm_num), hlo.of_le (by norm_num), hrest⟩

/-- **Efficient approximate ground-space projectors above a spectral gap** (ALVV,
arXiv:1602.08828v2, Theorem `t:aisefficient`, lines 1360–1420, containing the existence Theorem
`t:ais`, lines 1010–1024; energy item corrected). Let `H` be a nearest-neighbour Hamiltonian with
`0 ≤ h_i ≤ 1` whose spectrum lies in `{ε₀} ∪ [ε₀ + γ, ∞)`, `γ > 0`, and let `M = [p, r)` be any
interval. With `g = min γ 1`, `K = 192 · 10¹²`, and `S = log (6 q / g) + log 4 + 20`, there are
`D²` matrix product operators on `M` with

* `log D ≤ 581 K S³ / g` and bond dimension at most
  `exp (11 (K S² / g)² (10 log(L + 2) + 101 S) log q)`;
* a subspace `T`, mutually `0.005`-close to the ground space, and a `Δ > 0` with
  `D¹² Δ < 10⁻⁵` such that the operators improve viability for `T`;
* for every estimate `|ε_M - ε'| ≤ 10`, a Hermitian matrix product operator `Z` on `M` of norm at
  most `144` with `|ε_M - (ε' - 10 + λ₁(Z))| < 1 / 2`.

The degeneracy of the ground space plays no role. -/
theorem exists_efficient_gapped_agsp [NeZero q] (hL : 0 < L) (hpr : p ≤ r) (hrL : r ≤ L)
    {gamma : ℝ} (hgamma : 0 < gamma) (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    (hgap : let hH : Φ.hamiltonian.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      ∀ i, hH.eigenvalues i = minEigenvalue hH ∨
        minEigenvalue hH + gamma ≤ hH.eigenvalues i) :
    let g := min gamma 1
    let K : ℝ := 192000000000000
    let S := Real.log (6 * q / g) + Real.log 4 + 20
    let LL := Real.log ((L : ℝ) + 2)
    let hH : Φ.hamiltonian.IsHermitian :=
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
    let hHM := (posSemidef_regionalHamiltonian hpr hrL h0).isHermitian
    let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues (minEigenvalue hH)
    (∃ (D B : ℕ) (W : Fin (D ^ 2) →
        Matrix (interval L p r → Fin q) (interval L p r → Fin q) ℂ)
        (T : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q))) (Delta : ℝ),
      1 ≤ D ∧ 1 ≤ B ∧ Real.log D ≤ 581 * K * S ^ 3 / g ∧
      Real.log B ≤ 11 * (K * S ^ 2 / g) ^ 2 * (10 * LL + 101 * S) * Real.log q ∧
      (∀ i, IsOpenMPS (r - p) (q * q) B (intervalOperatorVector hpr hrL (W i))) ∧
      Submodule.IsCloseTo 0.005 G T ∧ Submodule.IsCloseTo 0.005 T G ∧
      0 < Delta ∧ (D : ℝ) ^ 12 * Delta < 1 / 100000 ∧
      IsViabilityImproving (interval L p r) W T T Delta) ∧
    ∃ B : ℕ, 1 ≤ B ∧ Real.log B ≤ (30 * LL + 160) * Real.log q ∧
      ∀ epsHat : ℝ, |minEigenvalue hHM - epsHat| ≤ 10 →
        ∃ (Z : Matrix (Fin (r - p) → Fin q) (Fin (r - p) → Fin q) ℂ) (hZ : Z.IsHermitian),
          IsOpenMPS (r - p) (q * q) B (fun w ↦ Z
            (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).1)
            (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).2)) ∧
          ‖Z‖ ≤ 144 ∧ |minEigenvalue hHM - (epsHat - 10 + minEigenvalue hZ)| < 1 / 2 := by
  intro g K S LL hH hHM G
  refine ⟨?_, exists_centered_regional_energy_mpo hL hpr hrL Φ h0 h1⟩
  have hg : 0 < g := lt_min hgamma one_pos
  have hg1 : g ≤ 1 := min_le_right _ _
  have hw : 0 < g / 6 := by positivity
  have hwmin : min (g / 6) 1 = g / 6 := min_eq_left (by linarith only [hg1])
  have hS : fourthOrderLogScale q (min (g / 6) 1) 1 = S := by
    rw [hwmin, fourthOrderLogScale, show (q : ℝ) / (g / 6) = 6 * q / g by field_simp]
    norm_num [S]
  obtain ⟨hS20, hell⟩ := softLDTree_scale_bounds (Nat.pos_of_neZero q) hw zero_le_one
  obtain ⟨D, B, W, hD, hB, hlogD, hlogB, hWB, hwin⟩ :=
    exists_regional_improving_mpo_family hpr hrL hw zero_le_one Φ h0 h1
  rw [hS] at hS20 hell hlogD hlogB
  have hellK : (softLDTreeEll q (g / 6) 1 : ℝ) ≤ K * S ^ 2 / g := by
    refine hell.trans_eq ?_
    rw [hwmin]; dsimp only [K]; field_simp; norm_num
  have hLL : 0 ≤ LL := Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) L])
  have hlogq : 0 ≤ Real.log (q : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (Nat.pos_of_neZero q : 1 ≤ q))
  -- Below the gap both spectral spaces are the ground space.
  have hGeq : Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues
      (minEigenvalue hH + g / 2) = G := by
    unfold G Submodule.spectralSpanLE
    congr 2
    ext i
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun h ↦ ?_, fun h ↦ h.trans (by linarith only [hg])⟩
    rcases hgap i with hi | hi
    · exact hi.le
    · linarith only [h, hi, hg, min_le_left gamma 1, show g = min gamma 1 from rfl]
  obtain ⟨Thi, Tlo, Delta, hle, hhi, hlo, hDelta, hDD, hv⟩ :=
    hwin (g / 2) (by linarith only [hg1])
  beta_reduce at hhi hlo
  rw [hGeq] at hhi
  rw [show g / 2 - 3 * (g / 6) = 0 by ring, add_zero] at hlo
  obtain ⟨rfl, -⟩ := Submodule.eq_and_isCloseTo_of_le hle hlo hhi (by norm_num) (by norm_num)
  refine ⟨D, B, W, Tlo, Delta, hD, hB, ?_, hlogB.trans ?_, hWB, hhi.of_le (by norm_num),
    hlo.of_le (by norm_num), hDelta, hDD, hv⟩
  · have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hellK (by norm_num : (0 : ℝ) ≤ 581))
      (by linarith only [hS20] : 0 ≤ S)
    refine hlogD.trans (h.trans_eq ?_)
    ring
  · gcongr

end Family

end TNLean.MPS.AreaLaw.ALVV
