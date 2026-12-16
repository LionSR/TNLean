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
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.PhysicalPolynomialTensorFamily
import TNLean.MPS.Operator.Periodic.TraceChainLinearCombination
import QICLean.ManyBody.Sites.Placement.PlaceAlong
import QICLean.Algebra.Kronecker.FiniteKroneckerProduct
import QICLean.Algebra.Polynomial.MatrixPolynomialDegree
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.IntervalMPOTransfer
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.RetainedCoreFamilies
import TNLean.MPS.Operator.Periodic.TraceChainOperator
import QICLean.Algebra.OperatorSchmidt.MatrixFactorExchange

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

section UniformSoftMiddleMPO

open ManyBody (interval)

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace TNLean.MPS.AreaLaw.ALVV

/-- Native Hermitian interval-slice MPO approximation for one shifted heat atom. -/
private theorem exists_native_heat_atom_mpo {N q l r order : ℕ}
    (hq : 0 < q) (hlr : l ≤ r) (hrL : r ≤ N + 1) (horder : 0 < order)
    (Φ : ManyBody.BondInteraction (N + 1) q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    (e s : ℝ)
    (hlo : (e : ℂ) • 1 ≤ Φ.partialHamiltonian (Finset.univ.filter
      (fun i : Fin N ↦ l ≤ i.val ∧ i.val + 1 < r)))
    (hs0 : 0 ≤ s) (hs13 : s ≤ 1 / 3) :
    let A := Φ.partialHamiltonian (Finset.univ.filter
      (fun i : Fin N ↦ l ≤ i.val ∧ i.val + 1 < r))
    let sigma0 : Fin (N + 1) → Fin q := fun _ ↦ ⟨0, hq⟩
    let insert := insertInterval (L := r - l) l sigma0
    let eJ := intervalShiftOrderIso hlr hrL
    let sites : Fin (r - l) ↪ Fin (N + 1) :=
      eJ.toEquiv.toEmbedding.trans (Function.Embedding.subtype _)
    let base := 2 * (Real.exp (1 / 3 : ℝ) - 1)
    let delta := Real.exp ((N : ℝ) ^ 2 * base ^ order) - 1
    let heat := NormedSpace.exp (-(s • (A - (e : ℂ) • 1)))
    ∃ (B : Fin (r - l) → MPOTensor q ((order ^ 2 * q ^ order) * 2))
      (C : Matrix (Fin ((order ^ 2 * q ^ order) * 2))
        (Fin ((order ^ 2 * q ^ order) * 2)) ℂ),
      (MPOTensor.traceChainOperator B C).IsHermitian ∧
      IsOpenMPS (r - l) (q * q) ((order ^ 2 * q ^ order) * 2) (fun w ↦
        MPOTensor.traceChainOperator B C
          (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).1)
          (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).2)) ∧
      heat = ManyBody.placeAlong (X := fun _ ↦ Fin q) sites (heat.submatrix insert insert) ∧
      ‖heat.submatrix insert insert - MPOTensor.traceChainOperator B C‖ ≤ delta := by
  classical
  intro A sigma0 insert eJ sites base delta heat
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
  have hb := softHeat_base_bounds
  have hheat : heat.IsHermitian :=
    (hU.smul (IsSelfAdjoint.all s)).neg.isSelfAdjoint.exp.isHermitian
  have hheatSupport : ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) heat (interval (N + 1) l r) := by
    change _ ∈ ManyBody.supportedOperators _ _
    let V := ManyBody.supportedOperators (fun _ ↦ Fin q)
      (interval (N + 1) l r : Finset (Fin (N + 1)))
    have hAs : A ∈ V := ManyBody.BondInteraction.isSupportedOn_sum_internal_bonds (N + 1) q l r Φ
    have hUs : U ∈ V := sub_mem hAs
      (SMulMemClass.smul_mem _ (one_mem (ManyBody.supportedOperators _ _)))
    dsimp only [heat]
    rw [← neg_smul, hU.exp_smul_eq_cfc]
    exact ManyBody.cfc_mem_supportedOperators _ hUs
  obtain ⟨B0, hB0rank, hB0⟩ := exists_shifted_heat_mpo (N := N) (q := q) (r := order)
    (by omega) horder Ψ.term hgs
    (fun i ↦ (hgb i).1.posSemidef.isHermitian)
    (fun i ↦ (CStarAlgebra.norm_le_one_iff_of_nonneg (Ψ.term i) (hgb i).1).mpr (hgb i).2)
    e s (hlo.trans_eq hsumg.symm) hs0
    ((mul_le_mul_of_nonneg_left
      (sub_le_sub_right (Real.exp_le_exp.mpr hs13) 1) (by norm_num)).trans hb.2.le)
  have hErr : ‖heat - MPOTensor.traceChainOperator B0 1‖ ≤ delta := by
    change ‖NormedSpace.exp (-(s • ((∑ i, Ψ.term i) - (e : ℂ) • 1))) - _‖ ≤ _ at hB0
    rw [hsumg] at hB0
    refine hB0.trans ?_
    have hba : 0 ≤ 2 * (Real.exp s - 1) :=
      mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.one_le_exp hs0))
    have hbaseBound : 2 * (Real.exp s - 1) ≤ base :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right (Real.exp_le_exp.mpr hs13) 1) (by norm_num)
    exact sub_le_sub_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hba hbaseBound order) (sq_nonneg (N : ℝ)))) 1
  obtain ⟨B, hB⟩ := MPOTensor.exists_traceChainOperator_selfAdjointPart (by omega) B0
  have hBH : (MPOTensor.traceChainOperator B 1).IsHermitian := by
    rw [← hB]
    exact (selfAdjointPart ℝ (MPOTensor.traceChainOperator B0 1)).property
  have hBopen : IsOpenMPS (N + 1) (q * q) ((order ^ 2 * q ^ order) * 2) (fun w ↦
      MPOTensor.traceChainOperator B 1
        (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).1)
        (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).2)) := by
    rw [← hB, MPOTensor.isOpenMPS_paired_iff_internal_operatorSchmidtRank_le]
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
      ((Matrix.operatorSchmidtRank_add_le _ _).trans (Nat.add_le_add h1 h2))).trans_eq (by omega)
  have hBErr : ‖heat - MPOTensor.traceChainOperator B 1‖ ≤ delta := by
    rw [← hB]
    exact (hheat.norm_sub_selfAdjointPart_le _).trans hErr
  obtain ⟨Bcore, C, hZeq, hZ, _hZphys, hRecon, hNativeErr, _hPlacedErr⟩ :=
    exists_native_interval_slice_of_mpo_approximation hq hlr hrL heat hheatSupport B hBH delta hBErr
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
  have hA : A.IsHermitian := isHermitian_sum _ fun i _ ↦ (h0 i).posSemidef.isHermitian
  let U := A - (e : ℂ) • 1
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
        ‖(heat a).submatrix insert insert - MPOTensor.traceChainOperator B C‖ ≤ delta :=
    exists_native_heat_atom_mpo hq hlr hrL hbudget.1 Φ h0 h1 e ((a.val : ℝ) / t) hlo
      (htime a).1 (htime a).2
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

end UniformSoftMiddleMPO

section CommonClosingPolynomialFamily

/-!
## Common physical polynomial families for polynomial closing matrices

A fixed native core and polynomial closing matrix determine one physical family
before the closing parameter and exterior operators are chosen. Integer
interpolation nodes affect only which existing common physical family is
selected. Their union retains each individual open-boundary bond bound.
The exterior operators remain fixed during interpolation, even when they
are later chosen as functions of the requested parameter.

The displayed open bond is `(B + 2) ^ k`, inherited from the physical family
(a local fix of the printed `B ^ k` documented in
`docs/paper-gaps/alvv16_chebyshev_middle_bond.tex`). The common spanning
interpolation is documented at:
https://sirui-lu.com/QICLean/paper-gaps/aklv13_interpolation_and_word_count.pdf

Supporting ALVV, arXiv:1602.08828v2, Proposition 5.7, lines 1311–1333,
and its use in the soft construction, lines 1373–1420.
-/

open ManyBody (interval)

open Matrix QuantumCircuit
open scoped BigOperators Kronecker Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw

/-- The union of common families at fixed closing matrices represents every
weighted sum of their polynomial evaluations. The union is chosen before
the exterior operators, polynomial and weights. Auxiliary to ALVV,
arXiv:1602.08828v2, Proposition 5.7, lines 1311–1333. -/
private theorem exists_common_physical_closing_nodes_family_fin
    {alpha : Type*} [Fintype alpha] {L q ell a b B k : ℕ}
    (WL WR : Fin (2 * ell) → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
    (hleft : ∀ r, ManyBody.IsSupportedOn (WL r)
      (interval L (a + r.val) (a + r.val + 2)))
    (hright : ∀ r, ManyBody.IsSupportedOn (WR r)
      (interval L (b + r.val) (b + r.val + 2)))
    (hab : a + 2 * ell ≤ b) (hb : b + 2 * ell ≤ L - 1)
    (hell : 1 ≤ ell) (hq : 2 ≤ q) (hk : 1 ≤ k)
    (Acore : Fin ((b + 1) - (a + 2 * ell)) → MPOTensor q B)
    (C : alpha → Matrix (Fin B) (Fin B) ℂ)
    (hopen : ∀ r : alpha, IsOpenMPS ((b + 1) - (a + 2 * ell)) (q * q) B (fun w ↦
      MPOTensor.traceChainOperator Acore (C r)
        (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).1)
        (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).2))) :
    let Ksites := interval L (a + 2 * ell) (b + 1)
    let eK := intervalShiftOrderIso
      (show a + 2 * ell ≤ b + 1 by omega) (show b + 1 ≤ L by omega)
    let Pmid := fun r ↦ ManyBody.place (X := fun _ ↦ Fin q) Ksites
      (ManyBody.placeAlong (X := fun _ ↦ Fin q) eK.toEquiv.toEmbedding
        (MPOTensor.traceChainOperator Acore (C r)))
    let J := interval L (a + ell) (b + ell + 1)
    let eJ := intervalShiftOrderIso
      (show a + ell ≤ b + ell + 1 by omega) (show b + ell + 1 ≤ L by omega)
    let D := (q * k) ^ (18 * ell + 2 * (k / ell))
    let beta := fun _ : Fin L ↦ Fin q
    let tau := (ManyBody.cutEquiv beta J).trans (Equiv.prodComm _ _)
    let H := fun PL PR r ↦ ∑ i, Sum.elim (Sum.elim WL WR) ![PL, Pmid r, PR] i
    ∃ (N : ℕ) (W : Fin N → Matrix (J → Fin q) (J → Fin q) ℂ),
      N ≤ Fintype.card alpha * D ^ 2 ∧
      (∀ i, IsOpenMPS ((b + ell + 1) - (a + ell)) (q * q)
        ((B + 2) ^ k) (fun w ↦ W i
          (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w (eJ.symm v))).1)
          (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w (eJ.symm v))).2))) ∧
      ∀ PL PR, ManyBody.IsSupportedOn PL (interval L 0 (a + 1)) →
        ManyBody.IsSupportedOn PR (interval L (b + 2 * ell) L) →
        ∀ Q : Polynomial ℂ, Q.natDegree ≤ k → ∀ c : alpha → ℂ,
        ∃ M : Fin N → Matrix (ManyBody.ComplConfig beta J)
            (ManyBody.ComplConfig beta J) ℂ,
          (∑ r, c r • Polynomial.aeval (H PL PR r) Q) =
            (∑ i, M i ⊗ₖ W i).submatrix tau tau := by
  classical
  intro Ksites eK Pmid J eJ D beta tau H
  have hnodes (r : alpha) := exists_common_physical_aeval_mpo_family_fin
    (L := L) (q := q) (ell := ell) (a := a) (b := b) (B := B) (k := k)
    WL WR hleft hright hab hb hell hq hk
    (MPOTensor.traceChainOperator Acore (C r)) (hopen r)
  choose n Wnode hn hbond hnodePoly using hnodes
  obtain ⟨N, W, hN, hmember, hflatten⟩ :=
    exists_flattened_kronecker_family (μ := ManyBody.ComplConfig beta J) n Wnode
  have hcount : N ≤ Fintype.card alpha * D ^ 2 := by
    calc
      N = ∑ r, n r := hN
      _ ≤ ∑ _r : alpha, D ^ 2 := Finset.sum_le_sum fun r _ ↦ hn r
      _ = _ := by simp
  have hW : ∀ i, IsOpenMPS ((b + ell + 1) - (a + ell)) (q * q)
      ((B + 2) ^ k) (fun w ↦ W i
        (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w (eJ.symm v))).1)
        (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w (eJ.symm v))).2)) := by
    intro i
    obtain ⟨r, j, hij⟩ := hmember i
    rw [hij]
    exact hbond r j
  refine ⟨N, W, hcount, hW, ?_⟩
  intro PL PR hPL hPR Q hQ c
  have hnode (r : alpha) :
      ∃ M : Fin (n r) → Matrix (ManyBody.ComplConfig beta J)
          (ManyBody.ComplConfig beta J) ℂ,
        Polynomial.aeval (H PL PR r) Q =
          (∑ i, M i ⊗ₖ Wnode r i).submatrix tau tau :=
    hnodePoly r PL PR hPL hPR Q hQ
  choose Mnode hMnode using hnode
  obtain ⟨M, hM⟩ := hflatten Mnode c
  refine ⟨M, ?_⟩
  calc
    (∑ r, c r • Polynomial.aeval (H PL PR r) Q) =
        ∑ r, c r • (∑ i, Mnode r i ⊗ₖ Wnode r i).submatrix tau tau := by
      apply Finset.sum_congr rfl
      intro r _
      exact congrArg (fun X ↦ c r • X) (hMnode r)
    _ = (∑ r, c r • (∑ i, Mnode r i ⊗ₖ Wnode r i)).submatrix tau tau := by
      ext sigma rho
      simp only [Matrix.sum_apply, Matrix.submatrix_apply, Matrix.smul_apply]
    _ = _ := congrArg (fun X ↦ X.submatrix tau tau) hM

/-- One actual physical family represents every polynomial in the closing
parameter, before that parameter, the exterior terms and the polynomial are
chosen. The individual open bond `(B + 2) ^ k` is unchanged by taking the
finite node union. Supporting ALVV, arXiv:1602.08828v2, Proposition 5.7,
lines 1311–1333, and the soft construction at lines 1373–1420. No spectral
or running-time conclusion is asserted. -/
theorem exists_common_physical_polynomial_closing_family_fin
    {L q ell a b B k m : ℕ}
    (WL WR : Fin (2 * ell) → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
    (hleft : ∀ r, ManyBody.IsSupportedOn (WL r)
      (interval L (a + r.val) (a + r.val + 2)))
    (hright : ∀ r, ManyBody.IsSupportedOn (WR r)
      (interval L (b + r.val) (b + r.val + 2)))
    (hab : a + 2 * ell ≤ b) (hb : b + 2 * ell ≤ L - 1)
    (hell : 1 ≤ ell) (hq : 2 ≤ q) (hk : 1 ≤ k)
    (Acore : Fin ((b + 1) - (a + 2 * ell)) → MPOTensor q B)
    (C : Fin (m + 1) → Matrix (Fin B) (Fin B) ℂ)
    (hopen : ∀ z : ℂ, IsOpenMPS ((b + 1) - (a + 2 * ell)) (q * q) B (fun w ↦
      MPOTensor.traceChainOperator Acore (∑ a, z ^ a.val • C a)
        (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).1)
        (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).2))) :
    let Ksites := interval L (a + 2 * ell) (b + 1)
    let eK := intervalShiftOrderIso
      (show a + 2 * ell ≤ b + 1 by omega) (show b + 1 ≤ L by omega)
    let Cpoly := fun z : ℂ ↦ ∑ a, z ^ a.val • C a
    let Pmid := fun z ↦ ManyBody.place (X := fun _ ↦ Fin q) Ksites
      (ManyBody.placeAlong (X := fun _ ↦ Fin q) eK.toEquiv.toEmbedding
        (MPOTensor.traceChainOperator Acore (Cpoly z)))
    let J := interval L (a + ell) (b + ell + 1)
    let eJ := intervalShiftOrderIso
      (show a + ell ≤ b + ell + 1 by omega) (show b + ell + 1 ≤ L by omega)
    let D := (q * k) ^ (18 * ell + 2 * (k / ell))
    let beta := fun _ : Fin L ↦ Fin q
    let tau := (ManyBody.cutEquiv beta J).trans (Equiv.prodComm _ _)
    let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ tau
    let Phi := ((EuclideanSpace.basisFun (ManyBody.ComplConfig beta J) ℂ).tensorProduct
      (EuclideanSpace.basisFun (ManyBody.RegionConfig beta J) ℂ)).repr
    let T := U.trans Phi.symm
    let Tm := T.trans (TensorProduct.commIsometry ℂ
      (EuclideanSpace ℂ (ManyBody.ComplConfig beta J))
      (EuclideanSpace ℂ (ManyBody.RegionConfig beta J)))
    ∃ (N : ℕ) (W : Fin N → Matrix (J → Fin q) (J → Fin q) ℂ),
      N ≤ (m * k + 1) * D ^ 2 ∧
      (∀ i, IsOpenMPS ((b + ell + 1) - (a + ell)) (q * q)
        ((B + 2) ^ k) (fun w ↦ W i
          (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w (eJ.symm v))).1)
          (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w (eJ.symm v))).2))) ∧
      ∀ (z : ℂ) PL PR, ManyBody.IsSupportedOn PL (interval L 0 (a + 1)) →
        ManyBody.IsSupportedOn PR (interval L (b + 2 * ell) L) →
        let H := ∑ i, Sum.elim (Sum.elim WL WR) ![PL, Pmid z, PR] i
        ∀ Q : Polynomial ℂ, Q.natDegree ≤ k →
        ∃ M : Fin N → Matrix (ManyBody.ComplConfig beta J)
            (ManyBody.ComplConfig beta J) ℂ,
          Polynomial.aeval H Q = (∑ i, M i ⊗ₖ W i).submatrix tau tau ∧
          Tm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
              Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin L → Fin q) (Polynomial.aeval H Q) ∘L
              Tm.symm.toContinuousLinearEquiv.toContinuousLinearMap =
            ∑ i, TensorProduct.mapL
              (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ManyBody.RegionConfig beta J) (W i))
              (Matrix.toEuclideanCLM (𝕜 := ℂ)
                (n := ManyBody.ComplConfig beta J) (M i)) := by
  classical
  intro Ksites eK Cpoly Pmid J eJ D beta tau U Phi T Tm
  have hnodes := exists_common_physical_closing_nodes_family_fin
    (L := L) (q := q) (ell := ell) (a := a) (b := b) (B := B) (k := k)
    WL WR hleft hright hab hb hell hq hk Acore
    (fun r : Fin (m * k + 1) ↦ Cpoly (r.val : ℂ))
    (fun r : Fin (m * k + 1) ↦ hopen (r.val : ℂ))
  obtain ⟨N, W, hN, hW, hdecomp⟩ := hnodes
  have hcount : N ≤ (m * k + 1) * D ^ 2 := by
    simpa only [Fintype.card_fin] using hN
  let Bcoef := fun a : Fin (m + 1) ↦ ManyBody.place (X := fun _ ↦ Fin q) Ksites
    (ManyBody.placeAlong (X := fun _ ↦ Fin q) eK.toEquiv.toEmbedding
      (MPOTensor.traceChainOperator Acore (C a)))
  have hPmid (z : ℂ) : Pmid z = ∑ a, z ^ a.val • Bcoef a := by
    let placement := (ManyBody.placeHom (X := fun _ ↦ Fin q) Ksites).toLinearMap.comp
      (ManyBody.placeAlongHom (X := fun _ ↦ Fin q) eK.toEquiv.toEmbedding).toLinearMap
    change placement (MPOTensor.traceChainOperator Acore (∑ a, z ^ a.val • C a)) =
      ∑ a, z ^ a.val • placement (MPOTensor.traceChainOperator Acore (C a))
    simp only [MPOTensor.traceChainOperator_sum_smul_closing, map_sum, map_smul]
  let B0 := fun PL PR : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ ↦
    (∑ r, WL r) + (∑ r, WR r) + PL + PR
  have hH (z : ℂ) (PL PR : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) :
      (∑ i, Sum.elim (Sum.elim WL WR) ![PL, Pmid z, PR] i) =
        B0 PL PR + ∑ a, z ^ a.val • Bcoef a := by
    simp only [Fintype.sum_sumElim, Fin.sum_univ_three]
    change ((∑ r, WL r) + (∑ r, WR r)) + (PL + Pmid z + PR) = _
    rw [hPmid z]
    dsimp only [B0]
    abel
  refine ⟨N, W, hcount, hW, ?_⟩
  intro z PL PR hPL hPR H Q hQ
  have hinterp := Matrix.aeval_polynomial_parameter_eq_sum_lagrange
    (B0 PL PR) Bcoef Q hQ z
  have hinterp' : Polynomial.aeval H Q =
      ∑ r : Fin (m * k + 1),
        (Polynomial.eval z (Lagrange.basis Finset.univ
          (fun s : Fin (m * k + 1) ↦ (s.val : ℂ)) r)) •
          Polynomial.aeval
            (∑ i, Sum.elim (Sum.elim WL WR) ![PL, Pmid (r.val : ℂ), PR] i) Q := by
    simpa only [← hH] using hinterp
  obtain ⟨M, hnode⟩ := hdecomp PL PR hPL hPR Q hQ
    (fun r ↦ Polynomial.eval z (Lagrange.basis Finset.univ
      (fun s : Fin (m * k + 1) ↦ (s.val : ℂ)) r))
  have hmatrix : Polynomial.aeval H Q = (∑ i, M i ⊗ₖ W i).submatrix tau tau :=
    hinterp'.trans hnode
  exact ⟨M, hmatrix, Matrix.toEuclideanCLM_middleFirst_conjugation_of_kronecker_sum
    tau M W (Polynomial.aeval H Q) hmatrix⟩

end TNLean.MPS.AreaLaw

end CommonClosingPolynomialFamily

section TraceIntervalTransfer

/-!
## Trace presentations under a change of interval

The actual regional matrix factor is a fixed-configuration slice on the common
interval, extended by a matrix unit on the newly retained sites. A supplied
site-dependent trace presentation therefore transfers with exactly the same
virtual dimension. Its new cap may differ from the original cap.

The prescribed regional middle family, its cardinality and its exterior
coefficient identity remain unchanged. These are explicit trace-algebra
consequences supporting ALVV, arXiv:1602.08828v2, Proposition 5.7,
lines 1332–1333. No open-boundary representation or cap-rank assumption is used.
-/

open ManyBody (interval)

open Matrix
open scoped BigOperators Kronecker Matrix

noncomputable section

namespace TNLean.MPS.AreaLaw

/-- The actual change of regional middle factor preserves a supplied trace
presentation with its virtual dimension. The new cap and site tensors are
chosen before the variable natural row and column configurations. The removed
and inserted configurations and the common overlap are the actual canonical
regional coordinates. Supporting ALVV, arXiv:1602.08828v2, Proposition 5.7,
lines 1332–1333. No open-boundary or cap-rank hypothesis is used. -/
theorem exists_traceChainOperator_changingRegionalMiddleFactor
    {T q c d u v D : ℕ} (hq : 0 < q)
    (hcd : c ≤ d) (hd : d ≤ T) (huv : u ≤ v) (hv : v ≤ T)
    (hover : max c u ≤ min d v)
    (Vphys : Matrix (ManyBody.RegionConfig (fun _ : Fin T ↦ Fin q) (interval T c d))
      (ManyBody.RegionConfig (fun _ : Fin T ↦ Fin q) (interval T c d)) ℂ)
    (hV : let eE := intervalShiftOrderIso hcd hd
      ∃ C : Matrix (Fin D) (Fin D) ℂ, ∃ A : Fin (d - c) → MPOTensor q D,
        Vphys.submatrix (fun σ z ↦ σ (eE.symm z))
          (fun σ z ↦ σ (eE.symm z)) = MPOTensor.traceChainOperator A C)
    (αr αc : ManyBody.RegionConfig (fun _ : Fin T ↦ Fin q)
      (interval T c d \ interval T u v))
    (ηr ηc : ManyBody.RegionConfig (fun _ : Fin T ↦ Fin q)
      (interval T u v \ interval T c d)) :
    let old := changingOldMiddleConfigEquiv
      (fun _ : Fin T ↦ Fin q) (interval T c d) (interval T u v)
    let new := changingNewMiddleConfigEquiv
      (fun _ : Fin T ↦ Fin q) (interval T c d) (interval T u v)
    let Wphys := ((Matrix.single ηr ηc (1 : ℂ)) ⊗ₖ
      Matrix.operatorBlock (Vphys.reindex old old) αr αc).reindex new.symm new.symm
    let eJ := intervalShiftOrderIso huv hv
    ∃ Cnew : Matrix (Fin D) (Fin D) ℂ, ∃ Anew : Fin (v - u) → MPOTensor q D,
      Wphys.submatrix (fun σ z ↦ σ (eJ.symm z))
        (fun σ z ↦ σ (eJ.symm z)) = MPOTensor.traceChainOperator Anew Cnew := by
  obtain ⟨C, A, hA⟩ := hV
  obtain ⟨a, b, len, ha, hb, fixedRow, fixedCol, outsideRow, outsideCol, hentry⟩ :=
    exists_intervalSlice_changingRegionalMiddleFactor
      hq hcd hd huv hv hover Vphys αr αc ηr ηc
  obtain ⟨Cnew, Anew, htrace⟩ :=
    MPOTensor.exists_traceChainOperator_intervalSlice_extend_by_configuration
      A C a ha fixedRow fixedCol b hb outsideRow outsideCol
  rw [hA] at hentry
  exact ⟨Cnew, Anew, hentry.trans htrace⟩

/-- The same prescribed changing-region family has trace presentations at
exactly the original virtual dimensions. Its cardinality and decomposition
for every later exterior family are the canonical regional ones. The middle
family is not chosen again. Supporting ALVV, arXiv:1602.08828v2,
Proposition 5.7, lines 1332–1333, as an explicit trace-algebra consequence. -/
theorem changingRegionalMiddleFamily_trace_and_global_decomposition
    {T q c d u v : ℕ} {ι : Type*} [Fintype ι]
    (hq : 0 < q) (hcd : c ≤ d) (hd : d ≤ T) (huv : u ≤ v) (hv : v ≤ T)
    (hover : max c u ≤ min d v)
    (V : ι → Matrix (ManyBody.RegionConfig (fun _ : Fin T ↦ Fin q) (interval T c d))
      (ManyBody.RegionConfig (fun _ : Fin T ↦ Fin q) (interval T c d)) ℂ)
    (D : ι → ℕ)
    (hV : ∀ t, let eE := intervalShiftOrderIso hcd hd
      ∃ C : Matrix (Fin (D t)) (Fin (D t)) ℂ,
      ∃ A : Fin (d - c) → MPOTensor q (D t),
        (V t).submatrix (fun σ z ↦ σ (eE.symm z))
          (fun σ z ↦ σ (eE.symm z)) = MPOTensor.traceChainOperator A C) :
    let β := fun _ : Fin T ↦ Fin q
    let E := interval T c d
    let J := interval T u v
    let A := E \ J
    let B := J \ E
    let I := ι × (ManyBody.RegionConfig β A × ManyBody.RegionConfig β A) ×
      (ManyBody.RegionConfig β B × ManyBody.RegionConfig β B)
    let W := changingRegionalMiddleFamily β E J V
    let eJ := intervalShiftOrderIso huv hv
    Fintype.card I = Fintype.card ι * q ^ (2 * A.card + 2 * B.card) ∧
      (∀ r : I, ∃ Cnew : Matrix (Fin (D r.1)) (Fin (D r.1)) ℂ,
        ∃ Anew : Fin (v - u) → MPOTensor q (D r.1),
          (W r).submatrix (fun σ z ↦ σ (eJ.symm z))
            (fun σ z ↦ σ (eJ.symm z)) = MPOTensor.traceChainOperator Anew Cnew) ∧
      ∀ M : ι → Matrix (ManyBody.ComplConfig β E)
          (ManyBody.ComplConfig β E) ℂ,
        ∃ Mnew : I → Matrix (ManyBody.ComplConfig β J)
            (ManyBody.ComplConfig β J) ℂ,
          (∑ t, M t ⊗ₖ V t).submatrix
            ((ManyBody.cutEquiv β E).trans (Equiv.prodComm _ _))
            ((ManyBody.cutEquiv β E).trans (Equiv.prodComm _ _)) =
          (∑ r, Mnew r ⊗ₖ W r).submatrix
            ((ManyBody.cutEquiv β J).trans (Equiv.prodComm _ _))
            ((ManyBody.cutEquiv β J).trans (Equiv.prodComm _ _)) := by
  let β := fun _ : Fin T ↦ Fin q
  let E := interval T c d
  let J := interval T u v
  let A := E \ J
  let B := J \ E
  let I := ι × (ManyBody.RegionConfig β A × ManyBody.RegionConfig β A) ×
    (ManyBody.RegionConfig β B × ManyBody.RegionConfig β B)
  let W := changingRegionalMiddleFamily β E J V
  let eJ := intervalShiftOrderIso huv hv
  have hcard : Fintype.card I = Fintype.card ι * q ^ (2 * A.card + 2 * B.card) := by
    calc
      Fintype.card I = Fintype.card ι *
          Fintype.card (ManyBody.RegionConfig β A) ^ 2 *
          Fintype.card (ManyBody.RegionConfig β B) ^ 2 :=
        Matrix.card_exchangedMiddleFamily_index
      _ = Fintype.card ι * q ^ (2 * A.card + 2 * B.card) := by
        simp only [ManyBody.RegionConfig, β, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_coe, ← pow_mul]
        rw [Nat.mul_assoc, ← pow_add]
        rw [show A.card * 2 + B.card * 2 = 2 * A.card + 2 * B.card by omega]
  have hW : ∀ r : I, ∃ Cnew : Matrix (Fin (D r.1)) (Fin (D r.1)) ℂ,
      ∃ Anew : Fin (v - u) → MPOTensor q (D r.1),
        (W r).submatrix (fun σ z ↦ σ (eJ.symm z))
          (fun σ z ↦ σ (eJ.symm z)) = MPOTensor.traceChainOperator Anew Cnew := by
    intro r
    obtain ⟨Cnew, Anew, hfactor⟩ :=
      exists_traceChainOperator_changingRegionalMiddleFactor hq hcd hd huv hv hover
        (V r.1) (hV r.1) r.2.1.1 r.2.1.2 r.2.2.1 r.2.2.2
    refine ⟨Cnew, Anew, ?_⟩
    convert hfactor using 1;
      (ext σ τ;
        simp only [W, changingRegionalMiddleFamily, β, E, J, eJ,
          Matrix.exchangedMiddleFamily, Matrix.exchangedMiddleFactor, Matrix.reindex_apply,
          Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.single_apply,
          Equiv.symm_symm];
        split_ifs <;> rfl)
  refine ⟨hcard, hW, ?_⟩
  intro M
  exact exists_changingRegional_exterior_family β E J V M

end TNLean.MPS.AreaLaw

end

end TraceIntervalTransfer
