/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Circuit.RankTwoCircuitRecursion
public import QICLean.Circuit.Core.Qudit
public import QICLean.Circuit.Geometry.Graph
public import QICLean.Circuit.Model.CleanWorkspace
public import QICLean.Algebra.SpinCover.Basic
import QICLean.Circuit.Compile.SwapRouting
import TNLean.MPS.MPU.Circuit.Bounds.PolynomialOverheadBounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Exact circuits for qubit unitaries of consecutive operator cut rank at most two

Every `N`-qubit unitary whose operator Schmidt rank is at most two across every
consecutive cut admits an exact circuit of `O(N ^ (log 6 / log 2))` one- and
two-qubit gates with `3 * Nat.clog 2 N + 1 = O(log (N + 1))` clean auxiliary
qubits initialized and returned to zero. Routing arbitrary pairs on a
one-dimensional nearest-neighbor chain multiplies the gate count by at most
`2 * (N + a)` and yields both gate count and depth `O(N ^ (1 + log 6 / log 2))`
with the same auxiliary space.

## Main results

* `MPUCircuit.rankTwoAuxCount`, `MPUCircuit.rankTwoCircuitGateCount`,
  `MPUCircuit.rankTwoLineGateCount`
* `MPUCircuit.rankTwoAuxCount_le_log`, `MPUCircuit.rankTwoCtrlGateCount_le_pow`,
  `MPUCircuit.rankTwoCircuitGateCount_le_rpow`, `MPUCircuit.rankTwoLineGateCount_le_rpow`
* `MPUCircuit.exists_clean_exact_circuit_of_cutRank_le_two`
* `MPUCircuit.exists_clean_exact_circuit_of_cutRank_le_two_bounds`

Source: `docs/audits/2026-10-02_mpu_rank_two_circuits.tex`, Section 3
(Theorem `thm:circuits`, following `RankTwoMPUCircuits2026`).
-/

@[expose] public section

noncomputable section

open Matrix ManyBody MPSTensor QuantumCircuit MPUCircuit.RankTwo
open scoped BigOperators Kronecker Matrix

namespace MPUCircuit

/-! ### Auxiliary-qubit and gate-count definitions -/

/-- Number of clean auxiliary qubits for an `N`-qubit rank-two exact circuit:
`3` reusable qubits per balanced recursion level plus `1` root control qubit. -/
def rankTwoAuxCount (N : ℕ) : ℕ := 3 * Nat.clog 2 N + 1

/-- All-to-all one- and two-qubit gate bound for an `N`-qubit rank-two exact circuit. -/
def rankTwoCircuitGateCount (N : ℕ) : ℕ := rankTwoCtrlGateCount (Nat.clog 2 N) + 2

/-- Nearest-neighbor one-dimensional line gate and depth bound for an `N`-qubit
rank-two exact circuit. -/
def rankTwoLineGateCount (N : ℕ) : ℕ :=
  2 * (N + rankTwoAuxCount N) * rankTwoCircuitGateCount N


/-! ### Quantitative asymptotic resource bounds -/

private theorem two_pow_clog_le_two_mul {N : ℕ} (hN : 1 ≤ N) :
    2 ^ Nat.clog 2 N ≤ 2 * N := by
  by_cases h1 : N = 1
  · subst h1; norm_num
  · have hlt := Nat.pow_pred_clog_lt_self 2 (by omega : 1 < N)
    have hpos : 0 < Nat.clog 2 N := Nat.clog_pos (by decide) (by omega)
    calc 2 ^ Nat.clog 2 N = 2 ^ (Nat.clog 2 N - 1 + 1) := by congr 1; omega
      _ = 2 * 2 ^ (Nat.clog 2 N - 1) := by rw [pow_succ, mul_comm]
      _ ≤ 2 * N := Nat.mul_le_mul_left 2 hlt.le

private theorem clog_two_le_pred {N : ℕ} (hN : 1 ≤ N) : Nat.clog 2 N ≤ N - 1 := by
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  simpa only [Nat.add_sub_cancel] using Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := k))

/-- The auxiliary-qubit count `3 * Nat.clog 2 N + 1` is `O(log (N + 1))`. -/
theorem rankTwoAuxCount_le_log {N : ℕ} (hN : 1 ≤ N) :
    (rankTwoAuxCount N : ℝ) ≤ 11 * Real.log ((N : ℝ) + 1) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog_ge : Real.log 2 ≤ Real.log ((N : ℝ) + 1) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ N + 1 by omega))
  have hpow : ((2 : ℝ) ^ Nat.clog 2 N) ≤ ((N : ℝ) + 1) ^ 2 := by
    have h1 : 2 ^ Nat.clog 2 N ≤ (N + 1) ^ 2 := by
      calc 2 ^ Nat.clog 2 N ≤ 2 * N := two_pow_clog_le_two_mul hN
        _ ≤ (N + 1) * (N + 1) := by nlinarith
        _ = (N + 1) ^ 2 := (sq _).symm
    exact_mod_cast h1
  have hlog_pow : (Nat.clog 2 N : ℝ) * Real.log 2 ≤ 2 * Real.log ((N : ℝ) + 1) := by
    have h := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow, Real.log_pow, Nat.cast_ofNat] at h
  have h3 : (rankTwoAuxCount N : ℝ) * Real.log 2 ≤ 7 * Real.log ((N : ℝ) + 1) := by
    simp only [rankTwoAuxCount, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; linarith
  have h11 : 7 * Real.log ((N : ℝ) + 1) ≤ (11 * Real.log ((N : ℝ) + 1)) * Real.log 2 := by
    nlinarith [lt_of_lt_of_le hlog2_gt hlog_ge]
  exact le_of_mul_le_mul_right (h3.trans h11) hlog2_pos

/-- Constant-branching real upper bound on `rankTwoCtrlGateCount L`, proved via
`MPUCircuit.cost_le_pow_of_constant_branching`. -/
theorem rankTwoCtrlGateCount_le_pow (L : ℕ) :
    (rankTwoCtrlGateCount L : ℝ) ≤ (1 + (rankTwoNodeOverhead : ℝ)) * (6 : ℝ) ^ L := by
  have h := cost_le_pow_of_constant_branching (fun j ↦ (rankTwoCtrlGateCount j : ℝ))
    1 (rankTwoNodeOverhead : ℝ) 6 (Nat.cast_nonneg _) (by norm_num)
    (by simp [rankTwoCtrlGateCount]) (fun j ↦ by simp [rankTwoCtrlGateCount]) L
  linarith [Nat.cast_nonneg (α := ℝ) rankTwoNodeOverhead]

/-- Explicit `O(N ^ (log 6 / log 2))` upper bound on the all-to-all gate count. -/
theorem rankTwoCircuitGateCount_le_rpow {N : ℕ} (hN : 1 ≤ N) :
    (rankTwoCircuitGateCount N : ℝ) ≤
      (6 * (3 + (rankTwoNodeOverhead : ℝ))) * (N : ℝ) ^ (Real.log 6 / Real.log 2) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog6_pos : 0 < Real.log 6 := Real.log_pos (by norm_num)
  have hlog_clog : (Nat.clog 2 N : ℝ) * Real.log 2 ≤ Real.log 2 + Real.log (N : ℝ) := by
    have h := Real.log_le_log (by positivity)
      (by exact_mod_cast two_pow_clog_le_two_mul hN : ((2 : ℝ) ^ Nat.clog 2 N) ≤ 2 * (N : ℝ))
    rwa [Real.log_pow, Real.log_mul (by norm_num) hN_pos.ne'] at h
  have hclog_le : (Nat.clog 2 N : ℝ) ≤ 1 + Real.log (N : ℝ) / Real.log 2 := by
    rw [← mul_le_mul_iff_left₀ hlog2_pos]
    have h2 : (1 + Real.log (N : ℝ) / Real.log 2) * Real.log 2 =
        Real.log 2 + Real.log (N : ℝ) := by field_simp
    linarith
  have hpow6 : ((6 : ℝ) ^ Nat.clog 2 N) ≤ 6 * (N : ℝ) ^ (Real.log 6 / Real.log 2) := by
    rw [Real.rpow_def_of_pos hN_pos]
    rw [show ((6 : ℝ) ^ Nat.clog 2 N) = Real.exp ((Nat.clog 2 N : ℝ) * Real.log 6) by
      rw [← Real.log_pow, Real.exp_log (by positivity)],
      show 6 * Real.exp (Real.log (N : ℝ) * (Real.log 6 / Real.log 2)) =
        Real.exp (Real.log 6 + Real.log (N : ℝ) * (Real.log 6 / Real.log 2)) by
      rw [Real.exp_add, Real.exp_log (by norm_num)]]
    apply Real.exp_le_exp.mpr
    calc (Nat.clog 2 N : ℝ) * Real.log 6
        ≤ (1 + Real.log (N : ℝ) / Real.log 2) * Real.log 6 :=
          mul_le_mul_of_nonneg_right hclog_le hlog6_pos.le
      _ = Real.log 6 + Real.log (N : ℝ) * (Real.log 6 / Real.log 2) := by ring
  have h6_ge_one : (1 : ℝ) ≤ (6 : ℝ) ^ Nat.clog 2 N := one_le_pow₀ (by norm_num)
  have hctrl := rankTwoCtrlGateCount_le_pow (Nat.clog 2 N)
  calc (rankTwoCircuitGateCount N : ℝ)
      = (rankTwoCtrlGateCount (Nat.clog 2 N) : ℝ) + 2 := by simp [rankTwoCircuitGateCount]
    _ ≤ (3 + (rankTwoNodeOverhead : ℝ)) * (6 : ℝ) ^ Nat.clog 2 N := by linarith
    _ ≤ (3 + (rankTwoNodeOverhead : ℝ)) * (6 * (N : ℝ) ^ (Real.log 6 / Real.log 2)) :=
        mul_le_mul_of_nonneg_left hpow6 (by positivity)
    _ = (6 * (3 + (rankTwoNodeOverhead : ℝ))) * (N : ℝ) ^ (Real.log 6 / Real.log 2) := by ring

/-- Explicit `O(N ^ (1 + log 6 / log 2))` upper bound on the nearest-neighbor line
gate count and depth. -/
theorem rankTwoLineGateCount_le_rpow {N : ℕ} (hN : 1 ≤ N) :
    (rankTwoLineGateCount N : ℝ) ≤
      (48 * (3 + (rankTwoNodeOverhead : ℝ))) * (N : ℝ) ^ (1 + Real.log 6 / Real.log 2) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have htotalR : ((N + rankTwoAuxCount N : ℕ) : ℝ) ≤ 4 * (N : ℝ) := by
    have hclog := clog_two_le_pred hN
    exact_mod_cast (show N + rankTwoAuxCount N ≤ 4 * N by simp only [rankTwoAuxCount]; omega)
  have hcirc := rankTwoCircuitGateCount_le_rpow hN
  calc (rankTwoLineGateCount N : ℝ)
      = 2 * ((N + rankTwoAuxCount N : ℕ) : ℝ) * (rankTwoCircuitGateCount N : ℝ) := by
        simp [rankTwoLineGateCount]
    _ ≤ 2 * (4 * (N : ℝ)) *
          ((6 * (3 + (rankTwoNodeOverhead : ℝ))) * (N : ℝ) ^ (Real.log 6 / Real.log 2)) := by
        gcongr
    _ = (48 * (3 + (rankTwoNodeOverhead : ℝ))) *
          ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (Real.log 6 / Real.log 2)) := by
        rw [Real.rpow_one]; ring
    _ = (48 * (3 + (rankTwoNodeOverhead : ℝ))) * (N : ℝ) ^ (1 + Real.log 6 / Real.log 2) := by
        rw [Real.rpow_add hN_pos]

/-! ### Main exact circuit theorems for cut rank two -/

/-- **Exact circuits at consecutive cut rank two (explicit resource bounds).**
Every `N`-qubit unitary (`N ≥ 1`) whose consecutive operator Schmidt ranks are at most
two admits an exact clean circuit using `rankTwoAuxCount N = 3 * Nat.clog 2 N + 1`
auxiliary qubits initialized and returned to zero, with at most
`rankTwoCircuitGateCount N` one- and two-qubit gates on arbitrary pairs, and at most
`rankTwoLineGateCount N` nearest-neighbor two-qubit gates and circuit depth on a
one-dimensional line.

Source: `docs/audits/2026-10-02_mpu_rank_two_circuits.tex`, Theorem `thm:circuits`. -/
theorem exists_clean_exact_circuit_of_cutRank_le_two
    {N : ℕ} (hN : 1 ≤ N)
    (U : Matrix (Cfg 2 N) (Cfg 2 N) ℂ)
    (hU : U ∈ unitaryGroup (Cfg 2 N) ℂ)
    (hbound : ∀ j : Fin (N + 1), cutRank (interval N 0 j.val) (operatorCoefficientTensor U) ≤ 2) :
    ∃ C : Matrix (Cfg 2 (N + rankTwoAuxCount N)) (Cfg 2 (N + rankTwoAuxCount N)) ℂ,
      IsCleanImplementation
        (basisInclusion (workspaceEmbedding (n := N) (0 : Fin (rankTwoAuxCount N) → Fin 2)))
        C U ∧
      IsGateProduct (Qubit.geometry (N + rankTwoAuxCount N)) (rankTwoCircuitGateCount N) C ∧
      IsGateProduct (Geometry.graph (SimpleGraph.pathGraph (N + rankTwoAuxCount N)))
        (rankTwoLineGateCount N) C ∧
      IsUnitaryCircuit (Geometry.graph (SimpleGraph.pathGraph (N + rankTwoAuxCount N)))
        (rankTwoLineGateCount N) C := by
  let L := Nat.clog 2 N
  let a := rankTwoAuxCount N
  let M := N + a
  let phys : Fin N ↪ Fin M := Fin.castAddEmb a
  let cRoot : Fin M := Fin.natAdd N ⟨0, by simp [a, rankTwoAuxCount]⟩
  let auxRec : Fin (3 * L) ↪ Fin M :=
    ⟨fun k ↦ Fin.natAdd N ⟨k.val + 1, by simp only [a, rankTwoAuxCount, L]; omega⟩,
      fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; simp at this; omega)⟩
  have hc_phys : cRoot ∉ Finset.univ.map phys := by
    simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists]
    intro i hi
    have h1 : (phys i).val = i.val := rfl
    have h2 : cRoot.val = N := by simp [cRoot]
    have h3 := congrArg Fin.val hi
    omega
  have hc_aux : cRoot ∉ Finset.univ.map auxRec := by
    simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists]
    intro k hk; have := congrArg Fin.val hk; simp [auxRec, cRoot] at this
  have hphys_aux : Disjoint (Finset.univ.map phys) (Finset.univ.map auxRec) := by
    rw [Finset.disjoint_left]; intro s hs1 hs2
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hs1
    obtain ⟨k, -, hk⟩ := Finset.mem_map.mp hs2
    have h1 : (phys i).val = i.val := rfl
    have h2 : (auxRec k).val = N + (k.val + 1) := rfl
    have h3 := congrArg Fin.val hk
    omega
  obtain ⟨W, hW_gate, hW_clean⟩ := exists_clean_controlled_rankTwo_circuit L hN le_rfl
    cRoot phys auxRec hc_phys hc_aux hphys_aux U hU hbound
  let Xc : QubitOp (Fin M) := placeAt (X := Qudits (Fin M) 2) cRoot (SpinCover.pauli 0)
  let C : QubitOp (Fin M) := Xc * W * Xc
  have hXc_g : IsGateProduct (Qubit.geometry M) 1 Xc :=
    isGateProduct_placeAt_one cRoot pauliX_mem_unitaryGroup
  have hC_all : IsGateProduct (Qubit.geometry M) (rankTwoCircuitGateCount N) C :=
    (isGateProduct_conj_gate hXc_g hW_gate).mono (by simp only [rankTwoCircuitGateCount, L]; omega)
  have hC_line : IsGateProduct (Geometry.graph (SimpleGraph.pathGraph M))
      (rankTwoLineGateCount N) C :=
    hC_all.of_sitesAndPairs le_rfl
  let Aall : Finset (Fin M) := insert cRoot (Finset.univ.map auxRec)
  have hAall_eq : Aall = Finset.univ.map (Fin.natAddEmb N : Fin a ↪ Fin M) := by
    ext s; simp only [Aall, Finset.mem_insert, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | ⟨k, rfl⟩)
      · exact ⟨⟨0, by simp [a, rankTwoAuxCount]⟩, rfl⟩
      · exact ⟨⟨k.val + 1, by simp only [a, rankTwoAuxCount, L]; omega⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      by_cases hj : j.val = 0
      · exact Or.inl (congrArg (Fin.natAdd N) (Fin.ext hj))
      · exact Or.inr ⟨⟨j.val - 1, by simp only [a, rankTwoAuxCount, L] at j ⊢; omega⟩,
          congrArg (Fin.natAdd N) (Fin.ext (by dsimp; omega))⟩
  have hXc_cR : Commute Xc (zeroProj (Finset.univ.map auxRec)) :=
    commute_zeroProj_of_disjoint
      (placeAt_mem_supportedOperators (X := Qudits (Fin M) 2) cRoot (SpinCover.pauli 0))
      (Finset.disjoint_singleton_left.mpr hc_aux)
  have hXc_proj : Xc * siteProj cRoot 0 = siteProj cRoot 1 * Xc := by
    ext x y; simp only [Xc, siteProj, mul_diagonal, diagonal_mul, placeAt_apply]
    by_cases h : ∀ u, u ≠ cRoot → x u = y u
    · rw [ite_eq_left h]
      generalize x cRoot = bx; generalize y cRoot = by_
      fin_cases bx <;> fin_cases by_ <;> simp [SpinCover.pauli_zero]
    · rw [ite_eq_right h]; simp
  have hXc_sq : Xc * Xc = 1 := by
    rw [← placeAt_mul (X := Qudits (Fin M) 2), show (SpinCover.pauli 0) * (SpinCover.pauli 0) = 1 by
      ext i j; fin_cases i <;> fin_cases j <;> simp [SpinCover.pauli_zero, Matrix.mul_apply,
          Fin.sum_univ_two],
      placeAt_one (X := Qudits (Fin M) 2)]
  have hXc_cU : Commute Xc (placeAlong (X := Qudits (Fin M) 2) phys U) :=
    commute_of_mem_supportedOperators_of_disjoint
      (placeAt_mem_supportedOperators (X := Qudits (Fin M) 2) cRoot (SpinCover.pauli 0))
      (placeAlong_mem_supportedOperators (X := Qudits (Fin M) 2) phys U)
      (Finset.disjoint_singleton_left.mpr hc_phys)
  have hctrl1 : ctrlOn cRoot (placeAlong (X := Qudits (Fin M) 2) phys U) * siteProj cRoot 1 =
      placeAlong (X := Qudits (Fin M) 2) phys U * siteProj cRoot 1 := by
    have hcommU := commute_siteProj_of_notMem 1
      (placeAlong_mem_supportedOperators (X := Qudits (Fin M) 2) phys U) hc_phys
    simp only [ctrlOn, ctrlElem, Matrix.add_mul, Matrix.mul_assoc,
      (siteProj_isIdempotentElem cRoot 1).one_sub_mul_self, add_zero]
    rw [← hcommU.eq, ← Matrix.mul_assoc, (siteProj_isIdempotentElem cRoot 1).eq]
  have hrc0 : Commute (zeroProj (Finset.univ.map auxRec)) (siteProj cRoot 0) :=
    commute_of_mem_supportedOperators_of_disjoint (zeroProj_mem_supportedOperators _)
      (siteProj_mem_supportedOperators cRoot 0) (Finset.disjoint_singleton_right.mpr hc_aux)
  have hrc1 : Commute (zeroProj (Finset.univ.map auxRec)) (siteProj cRoot 1) :=
    commute_of_mem_supportedOperators_of_disjoint (zeroProj_mem_supportedOperators _)
      (siteProj_mem_supportedOperators cRoot 1) (Finset.disjoint_singleton_right.mpr hc_aux)
  have hC_proj : C * zeroProj Aall = placeAlong (X := Qudits (Fin M) 2) phys U * zeroProj Aall := by
    calc C * zeroProj Aall
        = Xc * (W * zeroProj (Finset.univ.map auxRec)) * (siteProj cRoot 1 * Xc) := by
          simp only [C, Aall, zeroProj_insert, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Xc (zeroProj _), hXc_cR.eq, Matrix.mul_assoc, hXc_proj]
      _ = Xc * (ctrlOn cRoot (placeAlong (X := Qudits (Fin M) 2) phys U) *
            siteProj cRoot 1) * (Xc * zeroProj (Finset.univ.map auxRec)) := by
          rw [hW_clean]; simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (zeroProj _), hrc1.eq, Matrix.mul_assoc (siteProj cRoot 1),
            ← hXc_cR.eq]
      _ = placeAlong (X := Qudits (Fin M) 2) phys U * (Xc * (siteProj cRoot 1 * Xc)) *
            zeroProj (Finset.univ.map auxRec) := by
          rw [hctrl1]; simp only [← Matrix.mul_assoc, hXc_cU.eq]
      _ = placeAlong (X := Qudits (Fin M) 2) phys U * zeroProj Aall := by
          rw [← hXc_proj, ← Matrix.mul_assoc Xc, hXc_sq, Matrix.one_mul, Matrix.mul_assoc]
          dsimp only [Aall]; rw [zeroProj_insert, hrc0.eq]
  have hclean : IsCleanImplementation
      (basisInclusion (workspaceEmbedding (n := N) (0 : Fin a → Fin 2))) C U := by
    ext z x
    rw [mul_basisInclusion_apply, basisInclusion_workspaceEmbedding_mul_apply]
    have hdiag_col : ∀ Y : QubitOp (Fin M),
        (Y * zeroProj Aall) z (workspaceEmbedding (n := N) (0 : Fin a → Fin 2) x) =
        Y z (workspaceEmbedding (n := N) (0 : Fin a → Fin 2) x) := fun Y ↦ by
      simp only [zeroProj, ctrlProj, mul_diagonal, hAall_eq]
      rw [ite_eq_left (fun s hs ↦ by
        obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hs
        exact Fin.append_right x (0 : Fin a → Fin 2) j), mul_one]
    rw [← hdiag_col C, hC_proj, hdiag_col, placeAlong_apply]
    have hiff : (∀ v, (∀ u, phys u ≠ v) → z v =
          workspaceEmbedding (n := N) (0 : Fin a → Fin 2) x v) ↔
        ∀ j : Fin a, z (Fin.natAdd N j) = 0 := by
      refine ⟨fun h j ↦ ?_, fun h v ↦ Fin.addCases
        (motive := fun v ↦ (∀ u, phys u ≠ v) →
          z v = workspaceEmbedding (n := N) (0 : Fin a → Fin 2) x v)
        (fun i hv ↦ absurd rfl (hv i)) (fun j _ ↦ by simp [h j]) v⟩
      simpa using h (Fin.natAdd N j) (fun u hu ↦ by
        have h1 : (phys u).val = u.val := rfl
        have h2 : (Fin.natAdd N j).val = N + j.val := rfl
        have h3 := congrArg Fin.val hu
        omega)
    simp only [hiff, Pi.zero_apply]
    split_ifs
    · congr 1; funext i
      exact Fin.append_left x (0 : Fin a → Fin 2) i
    · rfl
  exact ⟨C, hclean, hC_all, hC_line, hC_line.isUnitaryCircuit⟩

/-- **Exact circuits at consecutive cut rank two (universal asymptotic constants).**
There exist absolute positive constants `c_gate, c_line, c_aux` such that for every
`N ≥ 1` and every `N`-qubit unitary `U` of consecutive operator Schmidt ranks at most
two, `U` admits an exact clean circuit using `a ≤ c_aux * log (N + 1)` auxiliary qubits
initialized and returned to zero, with at most `c_gate * N ^ (log 6 / log 2)` one- and
two-qubit gates on arbitrary pairs, and at most `c_line * N ^ (1 + log 6 / log 2)`
nearest-neighbor gates and depth on a one-dimensional line.

Source: `docs/audits/2026-10-02_mpu_rank_two_circuits.tex`, Theorem `thm:circuits`. -/
theorem exists_clean_exact_circuit_of_cutRank_le_two_bounds :
    ∃ (c_gate c_line c_aux : ℝ), 0 < c_gate ∧ 0 < c_line ∧ 0 < c_aux ∧
      ∀ {N : ℕ} (_hN : 1 ≤ N) (U : Matrix (Cfg 2 N) (Cfg 2 N) ℂ),
        U ∈ unitaryGroup (Cfg 2 N) ℂ →
        (∀ j : Fin (N + 1), cutRank (interval N 0 j.val) (operatorCoefficientTensor U) ≤ 2) →
        ∃ (a K_all K_line : ℕ) (C : Matrix (Cfg 2 (N + a)) (Cfg 2 (N + a)) ℂ),
          (a : ℝ) ≤ c_aux * Real.log ((N : ℝ) + 1) ∧
          (K_all : ℝ) ≤ c_gate * (N : ℝ) ^ (Real.log 6 / Real.log 2) ∧
          (K_line : ℝ) ≤ c_line * (N : ℝ) ^ (1 + Real.log 6 / Real.log 2) ∧
          IsCleanImplementation
            (basisInclusion (workspaceEmbedding (n := N) (0 : Fin a → Fin 2))) C U ∧
          IsGateProduct (Qubit.geometry (N + a)) K_all C ∧
          IsGateProduct (Geometry.graph (SimpleGraph.pathGraph (N + a))) K_line C ∧
          IsUnitaryCircuit (Geometry.graph (SimpleGraph.pathGraph (N + a))) K_line C := by
  refine ⟨6 * (3 + (rankTwoNodeOverhead : ℝ)), 48 * (3 + (rankTwoNodeOverhead : ℝ)), 11,
    by positivity, by positivity, by norm_num, ?_⟩
  intro N hN U hU hbound
  obtain ⟨C, hclean, hall, hline, hdepth⟩ :=
    exists_clean_exact_circuit_of_cutRank_le_two hN U hU hbound
  exact ⟨rankTwoAuxCount N, rankTwoCircuitGateCount N, rankTwoLineGateCount N, C,
    rankTwoAuxCount_le_log hN, rankTwoCircuitGateCount_le_rpow hN,
    rankTwoLineGateCount_le_rpow hN, hclean, hall, hline, hdepth⟩


end MPUCircuit

end
