/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.PhysicalIntervalTransport
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.OperatorMPOFromCutRank
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.SoftTruncationMPOAccuracy
import TNLean.MPS.Tensor.OpenMPS.IntervalSlice
import QICLean.ManyBody.Hamiltonian.Chain.ConsecutiveRegions
import TNLean.MPS.Operator.Periodic.TraceChainHermitian
import QICLean.ManyBody.Sites.Twirl
import QICLean.Spectral.Filter.SoftTruncationHeatExpansion
import QICLean.Analysis.Exponential.TraceExponentialPerturbation
import Mathlib.Tactic.Module

/-!
# A common middle approximation before the estimated energy

The heat operators are constructed at one lower regional energy. Their
Hermitian native approximations are chosen once. The estimated energy enters
only through powers of one scalar in the closing matrix; the site tensors
are fixed before that estimate is supplied.

These are supporting operator constructions for ALVV, arXiv:1602.08828v2,
`lem:exp-approx-eff` and `prop:Cheby-AGSP-eff`, lines 1262–1268 and
1311–1333. No spectral gap or running-time estimate is asserted.

**Local fix (cluster cutoff and normalization):** the approximants use the
corrected interaction-label cluster estimate and its lower-energy
normalization. See `docs/paper-gaps/alvv16_cluster_approximation.tex`.
The physical lower-estimate convention remains that of `def:soft-trunc`.
-/

open ManyBody (interval)

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace TNLean.MPS.AreaLaw.ALVV

/-- The native soft middle has one fixed family of site tensors and
polynomial closing coefficients before every estimated lower energy. The
scalar estimated-energy identity is left outside the middle approximation.
All heat atoms are constructed from the original positive nearest-neighbour
interactions. Supporting ALVV, arXiv:1602.08828v2, `def:soft-trunc`,
`lem:exp-approx-eff` and `prop:Cheby-AGSP-eff`, lines 1178–1189,
1262–1268 and 1311–1333. -/
theorem exists_uniform_native_soft_middle_mpo {N q l r m : ℕ}
    (hq : 0 < q) (hlr : l ≤ r) (hrL : r ≤ N + 1) (hm : 0 < m)
    (Φ : ManyBody.BondInteraction (N + 1) q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    (e t xi : ℝ)
    (hlo : (e : ℂ) • 1 ≤ Φ.partialHamiltonian (Finset.univ.filter
      (fun i : Fin N ↦ l ≤ i.val ∧ i.val + 1 < r)))
    (hscale : 3 * (m : ℝ) ≤ t) (hxi : 0 < xi) :
    let A := Φ.partialHamiltonian (Finset.univ.filter
      (fun i : Fin N ↦ l ≤ i.val ∧ i.val + 1 < r))
    let sigma0 : Fin (N + 1) → Fin q := fun _ ↦ ⟨0, hq⟩
    let insert := insertInterval (L := r - l) l sigma0
    let eJ := intervalShiftOrderIso hlr hrL
    let W := t * (2 : ℝ) ^ (m + 1)
    let base := 2 * (Real.exp (1 / 3 : ℝ) - 1)
    let order := max 1 ⌈(Real.log (max 1 ((N : ℝ) ^ 2)) -
      Real.log (Real.log (1 + xi / W))) / (-Real.log base)⌉₊
    let bond := ((order ^ 2 * q ^ order) * 2) * (m + 1)
    ∃ (Acore : Fin (r - l) → MPOTensor q bond)
      (C : Fin (m + 1) → Matrix (Fin bond) (Fin bond) ℂ),
      let Z := fun z : ℂ ↦ MPOTensor.traceChainOperator Acore
        (∑ a : Fin (m + 1), z ^ a.val • C a)
      let Zphys := fun z : ℂ ↦ ManyBody.place (X := fun _ ↦ Fin q) (interval (N + 1) l r)
        (ManyBody.placeAlong (X := fun _ ↦ Fin q) eJ.toEquiv.toEmbedding (Z z))
      (∀ z : ℂ, IsOpenMPS (r - l) (q * q) bond (fun w ↦ Z z
        (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).1)
        (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).2))) ∧
      (∀ z : ℝ, (Z (z : ℂ)).IsHermitian ∧ (Zphys (z : ℂ)).IsHermitian) ∧
      ∀ p : ℝ, p ≤ e →
        let z := Real.exp ((p - e) / t)
        let P := cfc (Real.softTruncation t m) (A - (p : ℂ) • 1)
        0 < z ∧ z ≤ 1 ∧
          ‖P.submatrix insert insert - Z (z : ℂ)‖ ≤ xi ∧
          ‖P - Zphys (z : ℂ)‖ ≤ xi := by
  classical
  intro A sigma0 insert eJ W base order bond
  let Ψ := Φ.restrict fun i : Fin N ↦ l ≤ i.val ∧ i.val + 1 < r
  have hgs (i : Fin N) : ManyBody.IsSupportedOn (X := fun _ ↦ Fin q)
      (Ψ.term i) {i.castSucc, i.succ} :=
    ManyBody.BondInteraction.term_mem_supportedOperators_chainBond Ψ i
  have hgb (i : Fin N) : 0 ≤ Ψ.term i ∧ Ψ.term i ≤ 1 :=
    ⟨ManyBody.Interaction.restrict_term_nonneg (h0 i),
      ManyBody.Interaction.restrict_term_le_one (h1 i)⟩
  have hsumg : (∑ i, Ψ.term i) = A := ManyBody.Interaction.hamiltonian_restrict Φ _
  have hA : A.IsHermitian := by
    rw [← hsumg]
    exact isHermitian_sum _ (fun i _ ↦ (hgb i).1.posSemidef.isHermitian)
  let U := A - (e : ℂ) • 1
  have hU : U.IsHermitian := hA.sub (isHermitian_one.smul (by simp [isSelfAdjoint_iff]))
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have ht : 0 < t := lt_of_lt_of_le (by positivity : 0 < 3 * (m : ℝ)) hscale
  have hb := softHeat_base_bounds
  have hbasePos : 0 < base := hb.1
  have hbudget := Real.exponential_geometric_tail_order (N : ℝ) W base xi
    (by dsimp only [W]; positivity) hb.1 hb.2 hxi
  change 0 < order ∧ W * (Real.exp ((N : ℝ) ^ 2 * base ^ order) - 1) ≤ xi at hbudget
  let delta := Real.exp ((N : ℝ) ^ 2 * base ^ order) - 1
  have hdelta : 0 ≤ delta := sub_nonneg.mpr (Real.one_le_exp
    (mul_nonneg (sq_nonneg (N : ℝ)) (pow_nonneg hbasePos.le order)))
  have htime (a : Fin (m + 1)) : 0 ≤ (a.val : ℝ) / t ∧ (a.val : ℝ) / t ≤ 1 / 3 := by
    refine ⟨by positivity, (div_le_iff₀ ht).mpr ?_⟩
    have ha : (a.val : ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ a.isLt
    linarith only [ha, hscale]
  let heat := fun a : Fin (m + 1) ↦ NormedSpace.exp (-(((a.val : ℝ) / t) • U))
  have hheat (a : Fin (m + 1)) : (heat a).IsHermitian :=
    (hU.smul (IsSelfAdjoint.all ((a.val : ℝ) / t))).neg.isSelfAdjoint.exp.isHermitian
  have hheatSupport (a : Fin (m + 1)) :
      ManyBody.IsSupportedOn (X := fun _ ↦ Fin q)
        (heat a) (interval (N + 1) l r) := by
    change _ ∈ ManyBody.supportedOperators _ _
    let V := ManyBody.supportedOperators (fun _ ↦ Fin q)
      (interval (N + 1) l r : Finset (Fin (N + 1)))
    have hAs : A ∈ V := ManyBody.BondInteraction.isSupportedOn_sum_internal_bonds (N + 1) q l r Φ
    have hUs : U ∈ V := sub_mem hAs
      (SMulMemClass.smul_mem _ (one_mem (ManyBody.supportedOperators _ _)))
    dsimp only [heat]
    rw [← neg_smul, hU.exp_smul_eq_cfc]
    exact (ManyBody.cfc_mem_supportedOperators _ hUs)
  have hglobal (a : Fin (m + 1)) :
      ∃ B : Fin (N + 1) → MPOTensor q ((order ^ 2 * q ^ order) * 2),
        (MPOTensor.traceChainOperator B 1).IsHermitian ∧
        IsOpenMPS (N + 1) (q * q) ((order ^ 2 * q ^ order) * 2) (fun w ↦
          MPOTensor.traceChainOperator B 1
            (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).1)
            (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).2)) ∧
        ‖heat a - MPOTensor.traceChainOperator B 1‖ ≤ delta := by
    obtain ⟨B0, hB0rank, hB0⟩ := exists_shifted_heat_mpo (N := N) (q := q) (r := order)
      (by omega) hbudget.1 Ψ.term hgs
      (fun i ↦ (hgb i).1.posSemidef.isHermitian)
      (fun i ↦ (CStarAlgebra.norm_le_one_iff_of_nonneg (Ψ.term i) (hgb i).1).mpr (hgb i).2)
      e ((a.val : ℝ) / t) (hlo.trans_eq hsumg.symm) (htime a).1
      ((mul_le_mul_of_nonneg_left
        (sub_le_sub_right (Real.exp_le_exp.mpr (htime a).2) 1) (by norm_num)).trans hb.2.le)
    have hErr : ‖heat a - MPOTensor.traceChainOperator B0 1‖ ≤ delta := by
      change ‖NormedSpace.exp (-(((a.val : ℝ) / t) •
        ((∑ i, Ψ.term i) - (e : ℂ) • 1))) - _‖ ≤ _ at hB0
      rw [hsumg] at hB0
      refine hB0.trans ?_
      have hba : 0 ≤ 2 * (Real.exp ((a.val : ℝ) / t) - 1) :=
        mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.one_le_exp (htime a).1))
      have hbaseBound : 2 * (Real.exp ((a.val : ℝ) / t) - 1) ≤ base :=
        mul_le_mul_of_nonneg_left
          (sub_le_sub_right (Real.exp_le_exp.mpr (htime a).2) 1) (by norm_num)
      exact sub_le_sub_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hba hbaseBound order)
          (sq_nonneg (N : ℝ)))) 1
    obtain ⟨B, hB⟩ := MPOTensor.exists_traceChainOperator_selfAdjointPart (by omega) B0
    refine ⟨B, ?_, ?_, ?_⟩
    · rw [← hB]
      exact (selfAdjointPart ℝ (MPOTensor.traceChainOperator B0 1)).property
    · rw [← hB, MPOTensor.isOpenMPS_paired_iff_internal_operatorSchmidtRank_le]
      intro cut _ _
      let S := interval (N + 1) 0 cut
      let φ := Matrix.reindexAlgEquiv ℂ ℂ (ManyBody.cutEquiv (fun _ : Fin (N + 1) ↦ Fin q) S)
      have hself : (selfAdjointPart ℝ (MPOTensor.traceChainOperator B0 1) :
          Matrix (Fin (N + 1) → Fin q) (Fin (N + 1) → Fin q) ℂ) =
          ((2 : ℂ)⁻¹) • (MPOTensor.traceChainOperator B0 1 +
            (MPOTensor.traceChainOperator B0 1)ᴴ) := by
        simp [selfAdjointPart_apply_coe, invOf_eq_inv, ← Complex.coe_smul,
          Matrix.star_eq_conjTranspose]
      change Matrix.operatorSchmidtRank (φ _) ≤ _
      rw [hself, map_smul, map_add]
      have h1 : Matrix.operatorSchmidtRank (φ (MPOTensor.traceChainOperator B0 1)) ≤
          order ^ 2 * q ^ order := hB0rank cut
      have h2 : Matrix.operatorSchmidtRank (φ (MPOTensor.traceChainOperator B0 1)ᴴ) ≤
          order ^ 2 * q ^ order :=
        (MPOTensor.operatorSchmidtRank_cutOperator_conjTranspose_le S _).trans (hB0rank cut)
      exact ((Matrix.operatorSchmidtRank_smul_le _ _).trans
        ((Matrix.operatorSchmidtRank_add_le _ _).trans (Nat.add_le_add h1 h2))).trans_eq
          (by omega)
    · rw [← hB]
      exact ((hheat a).norm_sub_selfAdjointPart_le _).trans hErr
  let sites : Fin (r - l) ↪ Fin (N + 1) :=
    eJ.toEquiv.toEmbedding.trans (Function.Embedding.subtype _)
  have hnative (a : Fin (m + 1)) :
      ∃ (B : Fin (r - l) → MPOTensor q ((order ^ 2 * q ^ order) * 2))
        (C : Matrix (Fin ((order ^ 2 * q ^ order) * 2))
          (Fin ((order ^ 2 * q ^ order) * 2)) ℂ),
        (MPOTensor.traceChainOperator B C).IsHermitian ∧
        IsOpenMPS (r - l) (q * q) ((order ^ 2 * q ^ order) * 2) (fun w ↦
          MPOTensor.traceChainOperator B C
            (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).1)
            (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).2)) ∧
        heat a = ManyBody.placeAlong (X := fun _ ↦ Fin q) sites
          ((heat a).submatrix insert insert) ∧
        ‖(heat a).submatrix insert insert - MPOTensor.traceChainOperator B C‖ ≤ delta := by
    obtain ⟨B, hBH, hBopen, hErr⟩ := hglobal a
    obtain ⟨Bcore, C, hZeq, hZ, _hZphys, hRecon, hNativeErr, _hPlacedErr⟩ :=
      exists_native_interval_slice_of_mpo_approximation hq hlr hrL (heat a)
        (hheatSupport a) B hBH delta hErr
    let ψ : EuclideanSpace ℂ (Fin (N + 1) → Fin (q * q)) :=
      WithLp.toLp 2 fun w ↦ MPOTensor.traceChainOperator B 1
        (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).1)
        (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).2)
    let σ₀p : Fin (N + 1) → Fin (q * q) := fun i ↦ finProdFinEquiv (sigma0 i, sigma0 i)
    have hsliceOpen : IsOpenMPS (r - l) (q * q) ((order ^ 2 * q ^ order) * 2)
        (fun w ↦ intervalSlice (L := r - l) ψ l σ₀p w) :=
      hBopen.intervalSlice (L := r - l) l (by omega) σ₀p
    have hsliceEq : (fun w : Fin (r - l) → Fin (q * q) ↦
        intervalSlice (L := r - l) ψ l σ₀p w) =
        (fun w ↦ MPOTensor.traceChainOperator Bcore C
          (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).1)
          (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).2)) := by
      funext w
      rw [hZeq]
      change MPOTensor.traceChainOperator B 1 _ _ = MPOTensor.traceChainOperator B 1 _ _
      congr 1 <;> funext v <;>
        by_cases hv : l ≤ v.val ∧ v.val < l + (r - l) <;>
        simp [insertInterval, σ₀p, sigma0, hv]
    rw [hsliceEq] at hsliceOpen
    exact ⟨Bcore, C, hZ, hsliceOpen, hRecon, hNativeErr⟩
  choose Binput Cinput hinputHerm hinputOpen hinputRecon hinputErr using hnative
  obtain ⟨Acore, Cbase, hrepr⟩ :=
    MPOTensor.exists_traceChainOperator_common_linearCombination Binput Cinput
  let C : Fin (m + 1) → Matrix (Fin bond) (Fin bond) ℂ :=
    fun a ↦ (Real.softTruncationHeatCoefficient t m a.val : ℂ) • Cbase a
  refine ⟨Acore, C, ?_⟩
  intro Z Zphys
  have hreprZ (z : ℂ) : Z z = ∑ a : Fin (m + 1),
      ((Real.softTruncationHeatCoefficient t m a.val : ℂ) * z ^ a.val) •
        MPOTensor.traceChainOperator (Binput a) (Cinput a) := by
    simpa only [Z, C, smul_smul, mul_comm] using
      (hrepr (fun a ↦ (Real.softTruncationHeatCoefficient t m a.val : ℂ) * z ^ a.val)).symm
  have hZopen (z : ℂ) : IsOpenMPS (r - l) (q * q) bond (fun w ↦ Z z
      (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).1)
      (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).2)) := by
    rw [MPOTensor.isOpenMPS_paired_iff_internal_operatorSchmidtRank_le]
    intro cut hcut0 hcutR
    let S := interval (r - l) 0 cut
    let φ := Matrix.reindexAlgEquiv ℂ ℂ (ManyBody.cutEquiv (fun _ : Fin (r - l) ↦ Fin q) S)
    change Matrix.operatorSchmidtRank (φ (Z z)) ≤ bond
    rw [hreprZ z, map_sum]
    refine (Matrix.operatorSchmidtRank_sum_le Finset.univ _).trans ?_
    have hterm (a : Fin (m + 1)) : Matrix.operatorSchmidtRank
        (φ (((Real.softTruncationHeatCoefficient t m a.val : ℂ) * z ^ a.val) •
          MPOTensor.traceChainOperator (Binput a) (Cinput a))) ≤
        (order ^ 2 * q ^ order) * 2 := by
      rw [map_smul]
      exact (Matrix.operatorSchmidtRank_smul_le _ _).trans
        ((MPOTensor.isOpenMPS_paired_iff_internal_operatorSchmidtRank_le _).mp
          (hinputOpen a) cut hcut0 hcutR)
    exact (Finset.sum_le_sum fun a _ ↦ hterm a).trans_eq (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, bond]
      ring)
  have hZH (z : ℝ) : (Z (z : ℂ)).IsHermitian := by
    rw [hreprZ]
    exact isHermitian_sum _ (fun a _ ↦ (hinputHerm a).smul (by simp [isSelfAdjoint_iff]))
  refine ⟨hZopen, fun z ↦ ⟨hZH z, ?_⟩, ?_⟩
  · have hplaced : (ManyBody.placeAlong (X := fun _ ↦ Fin q) sites (Z (z : ℂ))).IsHermitian :=
      ManyBody.isHermitian_placeAlong (X := fun _ ↦ Fin q) sites (hZH z)
    simpa only [Zphys, ← ManyBody.placeAlong_subtype, ManyBody.placeAlong_placeAlong,
      sites] using hplaced
  intro p hp z P
  have hz : 0 < z := Real.exp_pos _
  have hz1 : z ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp) ht.le)
  have hsoft : P = ∑ a : Fin (m + 1),
      ((Real.softTruncationHeatCoefficient t m a.val : ℂ) * (z : ℂ) ^ a.val) • heat a := by
    change cfc (Real.softTruncation t m) (A - (p : ℂ) • 1) = _
    have hAP : (A - (p : ℂ) • 1).IsHermitian :=
      hA.sub (isHermitian_one.smul (by simp [isSelfAdjoint_iff]))
    have hexpansion := hAP.cfc_softTruncation_eq_sum_heat t m
    rw [← Fin.sum_univ_eq_sum_range] at hexpansion
    rw [hexpansion]
    apply Finset.sum_congr rfl
    intro a _ha
    rw [heat_shift_to_fixed_center A e p t a.val]
    simp only [heat, U, z, smul_smul, ← Complex.coe_smul,
      Complex.ofReal_pow]
  have hsoftNative : P.submatrix insert insert = ∑ a : Fin (m + 1),
      ((Real.softTruncationHeatCoefficient t m a.val : ℂ) * (z : ℂ) ^ a.val) •
        (heat a).submatrix insert insert := by
    ext sigma tau
    have hentry := congrArg (fun X ↦ X (insert sigma) (insert tau)) hsoft
    simpa only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply] using hentry
  have hcoeff (a : Fin (m + 1)) :
      ‖(Real.softTruncationHeatCoefficient t m a.val : ℂ) * (z : ℂ) ^ a.val‖ ≤
        |Real.softTruncationHeatCoefficient t m a.val| := by
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (pow_le_one₀ hz.le hz1)
  have hNativeErr : ‖P.submatrix insert insert - Z (z : ℂ)‖ ≤ xi := by
    rw [hsoftNative, hreprZ, ← Finset.sum_sub_distrib]
    simp only [← smul_sub]
    have hc := Real.sum_abs_softTruncationHeatCoefficient_le t m ht.le
    rw [← Fin.sum_univ_eq_sum_range] at hc
    calc
      _ ≤ ∑ a : Fin (m + 1),
          ‖((Real.softTruncationHeatCoefficient t m a.val : ℂ) * (z : ℂ) ^ a.val) •
            ((heat a).submatrix insert insert -
              MPOTensor.traceChainOperator (Binput a) (Cinput a))‖ := norm_sum_le _ _
      _ ≤ ∑ a : Fin (m + 1), |Real.softTruncationHeatCoefficient t m a.val| * delta := by
        apply Finset.sum_le_sum
        intro a _ha
        rw [norm_smul]
        exact mul_le_mul (hcoeff a) (hinputErr a) (norm_nonneg _) (abs_nonneg _)
      _ = (∑ a : Fin (m + 1), |Real.softTruncationHeatCoefficient t m a.val|) * delta :=
        (Finset.sum_mul _ _ _).symm
      _ ≤ W * delta := mul_le_mul_of_nonneg_right hc hdelta
      _ ≤ xi := hbudget.2
  let E := (ManyBody.placeAlongHom (X := fun _ ↦ Fin q) sites).toLinearMap
  have hRecon : P = E (P.submatrix insert insert) := by
    rw [hsoftNative, map_sum]
    simp only [map_smul]
    rw [hsoft]
    apply Finset.sum_congr rfl
    intro a _ha
    exact congrArg (fun X ↦
      ((Real.softTruncationHeatCoefficient t m a.val : ℂ) * (z : ℂ) ^ a.val) • X)
      (hinputRecon a)
  have hDifference : P - ManyBody.placeAlong (X := fun _ ↦ Fin q) sites (Z (z : ℂ)) =
      ManyBody.placeAlong (X := fun _ ↦ Fin q) sites
        (P.submatrix insert insert - Z (z : ℂ)) := by
    exact (congrArg (fun K ↦ K - ManyBody.placeAlong (X := fun _ ↦ Fin q) sites (Z (z : ℂ)))
      hRecon).trans (ManyBody.placeAlong_sub (X := fun _ ↦ Fin q) sites
        (P.submatrix insert insert) (Z (z : ℂ))).symm
  have hPlacedErr : ‖P - ManyBody.placeAlong (X := fun _ ↦ Fin q) sites (Z (z : ℂ))‖ ≤ xi := by
    rw [hDifference]
    exact (ManyBody.norm_placeAlong_le (X := fun _ ↦ Fin q) sites _).trans hNativeErr
  exact ⟨hz, hz1, hNativeErr, by
    simpa only [Zphys, ← ManyBody.placeAlong_subtype, ManyBody.placeAlong_placeAlong,
      sites] using hPlacedErr⟩

end TNLean.MPS.AreaLaw.ALVV
