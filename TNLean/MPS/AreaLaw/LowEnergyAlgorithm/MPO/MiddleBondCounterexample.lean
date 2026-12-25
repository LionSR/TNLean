/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.PingPongFullChain
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.OperatorMPOFromCutRank
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.PingPongCoreLowerBound
import TNLean.MPS.AreaLaw.Spectral.TwoWindowPolynomialCutRank

/-!
# Exponential refutation of the printed `B ^ k` middle bond bound for `B ≥ 2`

This module completes the negative half of the sharp `B = 1` versus `B ≥ 2` dichotomy for ALVV
Proposition 5.7 (`exists_common_physical_aeval_mpo_family_fin`):

* `operatorSchmidtRank_cutOperator_aeval_alvvCounterexampleHam_bond_two_ge`: explicit full-chain
  midpoint lower bound `7168 ^ m ≤ 2 ^ (8 * m) * (8 * m + 1).choose (2 * m) ≤ rank` at `B = 2`,
  `k = 12 * m` (valid for all `q ≥ 2`, in particular qutrits `q = 3`).
* `operatorSchmidtRank_cutOperator_aeval_alvvCounterexampleHam_general_ge`: explicit full-chain
  midpoint lower bound `4 ^ m * B ^ k ≤ B ^ j * j.choose (2 * s) ≤ rank` for general `B ≥ 2`,
  `j = 4 * B ^ 2 * m`, `k = (4 * B ^ 2 + 4) * m` (valid for all `q ≥ 2`, in particular
  `q = max 3 B`).
* `not_alvv_prop57_middle_bond_pow_for_bond_ge_two`: unconditional refutation showing that for
  every `B ≥ 2`, every `q ≥ 2`, and every constant `C : ℕ`, there exists a valid ALVV16
  instance with `k ≥ 1`, `ell = max 3 (Nat.sqrt k)`, two-local orthogonal projections in both
  windows, `PL = PR = 0`, and positive semidefinite middle core `Mcore` of open-boundary bond
  dimension `B`, such that for every degree-`k` polynomial `P` with `P.coeff k ≠ 0`, no
  decomposition of `Polynomial.aeval H P` across the middle interval `J` with open-boundary
  middle bond at most `B ^ k` can have at most `((q * k) ^ (C * (ell + k / ell))) ^ 2` terms.

## References

Refutes the printed middle bond dimension `B ^ k` for `B ≥ 2` in ALVV, arXiv:1602.08828v2,
Proposition 5.7 (`prop:Cheby-AGSP-eff`, lines 1311–1333); documented in
`docs/paper-gaps/alvv16_chebyshev_middle_bond.tex`.
-/

@[expose] public section

open ManyBody (interval mem_interval)
open Matrix
open scoped BigOperators ComplexOrder Kronecker Matrix

noncomputable section

namespace TNLean.MPS.AreaLaw

/-! ## Full-chain cut-rank lower bounds -/

/-- A polynomial in the full-chain Hamiltonian is the same polynomial in the core Hamiltonian,
placed `2 * ell` sites from the left end. -/
private theorem exists_aeval_alvvCounterexampleHam_eq_placeAlong {q : ℕ} (hq : 2 ≤ q)
    (B k ell : ℕ) (hell : 1 ≤ ell) (P : Polynomial ℂ) :
    ∃ e : Fin (pingPongCoreLen B k) ↪ Fin (alvvCounterexampleLen B k ell),
      (∀ i, (e i).val = 2 * ell + i.val) ∧
      Polynomial.aeval (alvvCounterexampleHam hq B k ell) P =
        ManyBody.placeAlong (X := fun _ ↦ Fin q) e
          (Polynomial.aeval (pingPongCoreHam hq B k) P) := by
  refine ⟨((Fin.castOrderIso (by omega)).trans (intervalShiftOrderIso
    (L := alvvCounterexampleLen B k ell) (a := 2 * ell) (b := 2 * ell + pingPongCoreLen B k)
    (by omega) (by dsimp [alvvCounterexampleLen]; omega))).toEquiv.toEmbedding.trans
      (Function.Embedding.subtype _), fun i ↦ rfl, ?_⟩
  rw [alvvCounterexampleHam_eq_place hq B k ell hell, place_placeAlong_aeval,
    ← ManyBody.placeAlong_subtype, ManyBody.placeAlong_placeAlong]

private theorem coreRank_le_fullCutRank {q : ℕ} (hq : 2 ≤ q) (B k ell : ℕ) (hell : 1 ≤ ell)
    (P : Polynomial ℂ) :
    Matrix.operatorSchmidtRank
        (ManyBody.cutOperator (X := fun _ ↦ Fin q)
          (interval (pingPongCoreLen B k) 0 (pingPongMidCut B k))
          (Polynomial.aeval (pingPongCoreHam hq B k) P)) ≤
      Matrix.operatorSchmidtRank
        (ManyBody.cutOperator (X := fun _ ↦ Fin q)
          (interval (alvvCounterexampleLen B k ell) 0 (2 * ell + pingPongMidCut B k))
          (Polynomial.aeval (alvvCounterexampleHam hq B k ell) P)) := by
  obtain ⟨e, he, hH⟩ := exists_aeval_alvvCounterexampleHam_eq_placeAlong hq B k ell hell P
  rw [hH]
  exact AKLV.operatorSchmidtRank_le_placeAlong e _ _
    (fun v ↦ by simp only [mem_interval, he]; omega) (fun _ ↦ ⟨0, by omega⟩) _

/-- Explicit full-chain midpoint operator Schmidt rank lower bound at `B = 2` and `k = 12 * m`
(valid for every `q ≥ 2`, in particular qutrits `q = 3`):
`7168 ^ m ≤ 2 ^ (8 * m) * (8 * m + 1).choose (2 * m) ≤ rank`. -/
theorem operatorSchmidtRank_cutOperator_aeval_alvvCounterexampleHam_bond_two_ge
    {q : ℕ} (hq : 2 ≤ q) (m ell : ℕ) (hell : 1 ≤ ell) (P : Polynomial ℂ)
    (hdeg : P.natDegree ≤ 12 * m) (hlead : P.coeff (12 * m) ≠ 0) :
    7168 ^ m ≤ 2 ^ (8 * m) * (8 * m + 1).choose (2 * m) ∧
      2 ^ (8 * m) * (8 * m + 1).choose (2 * m) ≤
        Matrix.operatorSchmidtRank
          (ManyBody.cutOperator (X := fun _ ↦ Fin q)
            (interval (alvvCounterexampleLen 2 (12 * m) ell) 0
              (2 * ell + pingPongMidCut 2 (12 * m)))
            (Polynomial.aeval (alvvCounterexampleHam hq 2 (12 * m) ell) P)) := by
  have hcore := operatorSchmidtRank_cutOperator_aeval_pingPongCoreHam_bond_two_ge
    hq m P hdeg hlead
  exact ⟨hcore.1, hcore.2.trans (coreRank_le_fullCutRank hq 2 (12 * m) ell hell P)⟩

/-- Explicit full-chain midpoint operator Schmidt rank lower bound for general `B ≥ 2`,
`s = m`, `j = 4 * B ^ 2 * m`, `k = (4 * B ^ 2 + 4) * m` (valid for every `q ≥ 2`, in particular
`q = max 3 B`):
`4 ^ m * B ^ k ≤ B ^ j * j.choose (2 * s) ≤ rank`. -/
theorem operatorSchmidtRank_cutOperator_aeval_alvvCounterexampleHam_general_ge
    {q B : ℕ} (hq : 2 ≤ q) (hB : 2 ≤ B) (m ell : ℕ) (hell : 1 ≤ ell) (P : Polynomial ℂ)
    (hdeg : P.natDegree ≤ (4 * B ^ 2 + 4) * m)
    (hlead : P.coeff ((4 * B ^ 2 + 4) * m) ≠ 0) :
    4 ^ m * B ^ ((4 * B ^ 2 + 4) * m) ≤
        B ^ (4 * B ^ 2 * m) * (4 * B ^ 2 * m).choose (2 * m) ∧
      B ^ (4 * B ^ 2 * m) * (4 * B ^ 2 * m).choose (2 * m) ≤
        Matrix.operatorSchmidtRank
          (ManyBody.cutOperator (X := fun _ ↦ Fin q)
            (interval (alvvCounterexampleLen B ((4 * B ^ 2 + 4) * m) ell) 0
              (2 * ell + pingPongMidCut B ((4 * B ^ 2 + 4) * m)))
            (Polynomial.aeval (alvvCounterexampleHam hq B ((4 * B ^ 2 + 4) * m) ell) P)) := by
  have hcore := operatorSchmidtRank_cutOperator_aeval_pingPongCoreHam_general_ge
    hq hB m P hdeg hlead
  exact ⟨hcore.1,
    hcore.2.trans (coreRank_le_fullCutRank hq B ((4 * B ^ 2 + 4) * m) ell hell P)⟩

/-! ## Middle-family slicing bound and unconditional refutation -/

private theorem coreRank_le_middleFamily_mul {q : ℕ} (hq : 2 ≤ q) (B k ell N Dmid : ℕ)
    (hell : 1 ≤ ell) (P : Polynomial ℂ)
    (W : Fin N →
      Matrix (interval (alvvCounterexampleLen B k ell) (0 + ell)
          ((2 * ell + pingPongCoreLen B k - 1) + ell + 1) → Fin q)
        (interval (alvvCounterexampleLen B k ell) (0 + ell)
          ((2 * ell + pingPongCoreLen B k - 1) + ell + 1) → Fin q) ℂ)
    (M : Fin N →
      Matrix ({v : Fin (alvvCounterexampleLen B k ell) //
          v ∉ interval (alvvCounterexampleLen B k ell) (0 + ell)
            ((2 * ell + pingPongCoreLen B k - 1) + ell + 1)} → Fin q)
        ({v : Fin (alvvCounterexampleLen B k ell) //
          v ∉ interval (alvvCounterexampleLen B k ell) (0 + ell)
            ((2 * ell + pingPongCoreLen B k - 1) + ell + 1)} → Fin q) ℂ)
    (hW : ∀ r : Fin N, IsOpenMPS
        (((2 * ell + pingPongCoreLen B k - 1) + ell + 1) - (0 + ell)) (q * q) Dmid
        (fun w ↦ W r
          (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm
            (w ((intervalShiftOrderIso
              (L := alvvCounterexampleLen B k ell)
              (a := 0 + ell) (b := (2 * ell + pingPongCoreLen B k - 1) + ell + 1)
              (by dsimp [pingPongCoreLen]; omega)
              (by dsimp [alvvCounterexampleLen, pingPongCoreLen]; omega)).symm v))).1)
          (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm
            (w ((intervalShiftOrderIso
              (L := alvvCounterexampleLen B k ell)
              (a := 0 + ell) (b := (2 * ell + pingPongCoreLen B k - 1) + ell + 1)
              (by dsimp [pingPongCoreLen]; omega)
              (by dsimp [alvvCounterexampleLen, pingPongCoreLen]; omega)).symm v))).2)))
    (hdecomp : Polynomial.aeval (alvvCounterexampleHam hq B k ell) P =
      (∑ r : Fin N, M r ⊗ₖ W r).submatrix
        ((ManyBody.cutEquiv (fun _ : Fin (alvvCounterexampleLen B k ell) ↦ Fin q)
          (interval (alvvCounterexampleLen B k ell) (0 + ell)
            ((2 * ell + pingPongCoreLen B k - 1) + ell + 1))).trans (Equiv.prodComm _ _))
        ((ManyBody.cutEquiv (fun _ : Fin (alvvCounterexampleLen B k ell) ↦ Fin q)
          (interval (alvvCounterexampleLen B k ell) (0 + ell)
            ((2 * ell + pingPongCoreLen B k - 1) + ell + 1))).trans (Equiv.prodComm _ _))) :
    Matrix.operatorSchmidtRank
        (ManyBody.cutOperator (X := fun _ ↦ Fin q)
          (interval (pingPongCoreLen B k) 0 (pingPongMidCut B k))
          (Polynomial.aeval (pingPongCoreHam hq B k) P)) ≤ N * Dmid := by
  let L := alvvCounterexampleLen B k ell
  let b := 2 * ell + pingPongCoreLen B k - 1
  let c := pingPongMidCut B k
  have hN : pingPongCoreLen B k = 2 * wordSiteCount 2 k + 2 * wordSiteCount B k + 2 := rfl
  have hc : c = 1 + wordSiteCount 2 k + wordSiteCount B k := rfl
  let J := interval L (0 + ell) (b + ell + 1)
  let NJ := (b + ell + 1) - (0 + ell)
  let eJ := intervalShiftOrderIso (L := L) (a := 0 + ell) (b := b + ell + 1)
    (by dsimp [b]; omega) (by dsimp [L, b, alvvCounterexampleLen]; omega)
  let Wnat : Fin N → Matrix (Fin NJ → Fin q) (Fin NJ → Fin q) ℂ := fun r ↦
    (W r).submatrix (fun σ v ↦ σ (eJ.symm v)) (fun σ v ↦ σ (eJ.symm v))
  let z0 : {v : Fin L // v ∉ J} → Fin q := fun _ ↦ ⟨0, by omega⟩
  obtain ⟨e, he, hH⟩ := exists_aeval_alvvCounterexampleHam_eq_placeAlong hq B k ell hell P
  let e' : Fin (pingPongCoreLen B k) ↪ Fin NJ :=
    ⟨fun i ↦ ⟨ell + i.val, by dsimp [NJ, b]; omega⟩, fun i j hij ↦
      Fin.ext (Nat.add_left_cancel (congrArg Fin.val hij))⟩
  have he' (i) : (e' i).val = ell + i.val := rfl
  let ι : Fin NJ ↪ Fin L := eJ.toEquiv.toEmbedding.trans (Function.Embedding.subtype _)
  have hι : e = e'.trans ι := by
    ext i
    change (e i).val = 0 + ell + (ell + i.val)
    rw [he]
    omega
  -- Fixing the sites outside `J` to `0` turns the decomposition into one of the core operator.
  have hslice : ManyBody.placeAlong (X := fun _ ↦ Fin q) e'
      (Polynomial.aeval (pingPongCoreHam hq B k) P) = ∑ r, M r z0 z0 • Wnat r := by
    ext σ τ
    let f : (Fin NJ → Fin q) → Fin L → Fin q := fun ρ ↦
      (ManyBody.cutEquiv (fun _ : Fin L ↦ Fin q) J).symm (fun v ↦ ρ (eJ.symm v), z0)
    have hf (ρ : Fin NJ → Fin q) (u : Fin NJ) : f ρ (ι u) = ρ u := by
      refine (ManyBody.cutEquiv_symm_apply_mem _ _ (eJ u).property).trans ?_
      exact congrArg ρ (eJ.symm_apply_apply u)
    have hout (v : Fin L) (hv : ∀ u, ι u ≠ v) : f σ v = f τ v := by
      have hvJ : v ∉ J := fun h ↦ hv (eJ.symm ⟨v, h⟩)
        (congrArg Subtype.val (eJ.apply_symm_apply ⟨v, h⟩))
      have h0 (ρ) : f ρ v = z0 ⟨v, hvJ⟩ := ManyBody.cutEquiv_symm_apply_not_mem _ _ hvJ
      rw [h0, h0]
    have hfJ (ρ) : ((ManyBody.cutEquiv (fun _ : Fin L ↦ Fin q) J).trans (Equiv.prodComm _ _))
        (f ρ) = (z0, fun v ↦ ρ (eJ.symm v)) :=
      congrArg Prod.swap (Equiv.apply_symm_apply _ _)
    have hent := congrFun (congrFun hdecomp (f σ)) (f τ)
    rw [hH, hι, ← ManyBody.placeAlong_placeAlong (X := fun _ ↦ Fin q),
      ManyBody.placeAlong_apply (X := fun _ ↦ Fin q) ι, ite_eq_left hout] at hent
    simp only [hf] at hent
    rw [hent, Matrix.submatrix_apply, hfJ, hfJ]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply,
      Matrix.submatrix_apply, Wnat]
    rfl
  refine (AKLV.operatorSchmidtRank_le_placeAlong e' _ (interval NJ 0 (ell + c))
    (fun v ↦ by
      simp only [mem_interval, he', c]
      omega)
    (fun _ ↦ ⟨0, by omega⟩) _).trans ?_
  rw [hslice]
  convert operatorSchmidtRank_sum_smul_le (fun r ↦ M r z0 z0)
    (fun r ↦ ManyBody.cutOperator (X := fun _ ↦ Fin q) (interval NJ 0 (ell + c)) (Wnat r))
    (fun r ↦ (MPOTensor.isOpenMPS_paired_iff_internal_operatorSchmidtRank_le (Wnat r)).mp (hW r)
      (ell + c) (by omega) (by dsimp [NJ, b]; omega)) using 2
  ext σ τ
  simp [ManyBody.cutOperator, Matrix.sum_apply]

private theorem sq_lt_two_mul_two_pow (t : ℕ) (ht : 4 ≤ t) : t * t < 2 * 2 ^ t := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases ht4 : 4 ≤ t
    · have ih' := ih ht4
      have hlin : 2 * t + 1 < t * t := by nlinarith
      calc
        (t + 1) * (t + 1) = t * t + (2 * t + 1) := by ring
        _ < t * t + t * t := Nat.add_lt_add_left hlin _
        _ = 2 * (t * t) := by ring
        _ < 2 * (2 * 2 ^ t) := Nat.mul_lt_mul_of_pos_left ih' (by omega)
        _ = 2 * 2 ^ (t + 1) := by rw [pow_succ]; ring
    · have ht3 : t = 3 := by omega
      subst ht3; decide

private theorem bound_lt_four_pow {B q : ℕ} (hB : 2 ≤ B) (C : ℕ) :
    let A := 4 * B ^ 2 + 4
    let t := 4 * C * A * (q * A + 2) + 4
    let m := 2 ^ (2 * t)
    let k := A * m
    let ell := max 3 (Nat.sqrt k)
    ((q * k) ^ (C * (ell + k / ell))) ^ 2 < 4 ^ m := by
  intro A t m k ell
  have hA : 20 ≤ A := by
    have hB2 : 4 ≤ B ^ 2 := by nlinarith
    dsimp [A]; omega
  have ht4 : 4 ≤ t := by omega
  have h2t_le_sqrt : 2 ^ t ≤ Nat.sqrt k := by
    rw [Nat.le_sqrt]
    have hsq : 2 ^ t * 2 ^ t = m := by dsimp [m]; rw [← pow_add, ← two_mul]
    rw [hsq]
    exact Nat.le_mul_of_pos_left m (by omega)
  have h2t_le_ell : 2 ^ t ≤ ell := h2t_le_sqrt.trans (le_max_right 3 _)
  have hsqrt_le : Nat.sqrt k ≤ A * 2 ^ t := by
    by_contra hlt
    push Not at hlt
    have hsq : (A * 2 ^ t) * (A * 2 ^ t) = (A * A) * m := by
      dsimp [m]; rw [show 2 * t = t + t by omega, pow_add]; ring
    have hkle : k ≤ (A * 2 ^ t) * (A * 2 ^ t) := by
      rw [hsq]; exact Nat.mul_le_mul_right m (Nat.le_mul_of_pos_left A (by omega))
    have hlt2 : (A * 2 ^ t) * (A * 2 ^ t) < Nat.sqrt k * Nat.sqrt k :=
      Nat.mul_lt_mul'' hlt hlt
    exact not_lt_of_ge (Nat.sqrt_le k) (lt_of_le_of_lt hkle hlt2)
  have hell_le : ell ≤ A * 2 ^ t := by
    refine max_le ?_ hsqrt_le
    have h1 : 1 ≤ 2 ^ t := Nat.one_le_pow _ _ (by omega)
    exact (show 3 ≤ A by omega).trans (Nat.le_mul_of_pos_right A (by omega))
  have hk_div_le : k / ell ≤ A * 2 ^ t := by
    refine Nat.div_le_of_le_mul ?_
    have hsq : (A * 2 ^ t) * 2 ^ t = k := by
      dsimp [k, m]; rw [show 2 * t = t + t by omega, pow_add]; ring
    calc
      k = (A * 2 ^ t) * 2 ^ t := hsq.symm
      _ ≤ (A * 2 ^ t) * ell := Nat.mul_le_mul_left _ h2t_le_ell
      _ = ell * (A * 2 ^ t) := mul_comm _ _
  have hsum_le : ell + k / ell ≤ 2 * A * 2 ^ t := by
    calc
      ell + k / ell ≤ A * 2 ^ t + A * 2 ^ t := Nat.add_le_add hell_le hk_div_le
      _ = 2 * A * 2 ^ t := by ring
  have hqk_le : q * k ≤ 2 ^ (q * A + 2 * t) := by
    have hqA : q * A ≤ 2 ^ (q * A) := Nat.lt_two_pow_self.le
    calc
      q * k = (q * A) * 2 ^ (2 * t) := by dsimp [k, m]; ring
      _ ≤ 2 ^ (q * A) * 2 ^ (2 * t) := Nat.mul_le_mul_right _ hqA
      _ = 2 ^ (q * A + 2 * t) := (pow_add 2 _ _).symm
  have hexp_lt : (q * A + 2 * t) * (4 * C * A * 2 ^ t) < 2 * m := by
    have hlin : q * A + 2 * t ≤ (q * A + 2) * t := by
      have h1 : q * A ≤ q * A * t := Nat.le_mul_of_pos_right _ (by omega)
      calc
        q * A + 2 * t ≤ q * A * t + 2 * t := Nat.add_le_add_right h1 _
        _ = (q * A + 2) * t := by ring
    have hprod : (q * A + 2 * t) * (4 * C * A) ≤ t * t := by
      calc
        (q * A + 2 * t) * (4 * C * A) ≤ (q * A + 2) * t * (4 * C * A) :=
          Nat.mul_le_mul_right _ hlin
        _ = (4 * C * A * (q * A + 2)) * t := by ring
        _ ≤ t * t := Nat.mul_le_mul_right _ (by dsimp [t]; omega)
    have hsq_lt : (q * A + 2 * t) * (4 * C * A) < 2 * 2 ^ t :=
      lt_of_le_of_lt hprod (sq_lt_two_mul_two_pow t ht4)
    have h2t_pos : 0 < 2 ^ t := Nat.pos_of_ne_zero (pow_ne_zero t (by omega))
    calc
      (q * A + 2 * t) * (4 * C * A * 2 ^ t)
          = ((q * A + 2 * t) * (4 * C * A)) * 2 ^ t := by ring
      _ < (2 * 2 ^ t) * 2 ^ t := Nat.mul_lt_mul_of_pos_right hsq_lt h2t_pos
      _ = 2 * m := by dsimp [m]; rw [show 2 * t = t + t by omega, pow_add]; ring
  have h4eq : 4 ^ m = 2 ^ (2 * m) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
  have h2C : 2 * (C * (ell + k / ell)) ≤ 4 * C * A * 2 ^ t := by
    calc
      2 * (C * (ell + k / ell)) ≤ 2 * (C * (2 * A * 2 ^ t)) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left C hsum_le)
      _ = 4 * C * A * 2 ^ t := by ring
  calc
    ((q * k) ^ (C * (ell + k / ell))) ^ 2
        = (q * k) ^ (2 * (C * (ell + k / ell))) := by
          rw [← pow_mul, mul_comm (C * (ell + k / ell)) 2]
    _ ≤ (2 ^ (q * A + 2 * t)) ^ (2 * (C * (ell + k / ell))) :=
          Nat.pow_le_pow_left hqk_le _
    _ = 2 ^ ((q * A + 2 * t) * (2 * (C * (ell + k / ell)))) := (pow_mul 2 _ _).symm
    _ ≤ 2 ^ ((q * A + 2 * t) * (4 * C * A * 2 ^ t)) :=
          Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ h2C)
    _ < 2 ^ (2 * m) := Nat.pow_lt_pow_right (by omega) hexp_lt
    _ = 4 ^ m := h4eq.symm

private theorem isOpenMPS_cast_len {N₁ N₂ q D : ℕ} (h : N₁ = N₂)
    (M : Matrix (Fin N₂ → Fin q) (Fin N₂ → Fin q) ℂ)
    (hM : IsOpenMPS N₂ (q * q) D (fun w ↦ M
      (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).1)
      (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).2))) :
    IsOpenMPS N₁ (q * q) D (fun w ↦ M.submatrix
      (fun σ i ↦ σ (Fin.cast h.symm i)) (fun σ i ↦ σ (Fin.cast h.symm i))
      (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).1)
      (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).2)) := by
  subst h; exact hM

/-- **Unconditional refutation of the printed `B ^ k` middle bond bound for `B ≥ 2`:**
for every `B ≥ 2`, every local dimension `q ≥ 2` (in particular qutrits `q = 3` at `B = 2` and
`q = max 3 B` in general), and every constant `C : ℕ`, there exist `k ≥ 1`,
`ell = max 3 (Nat.sqrt k)`, chain length `L`, window intervals with `a + 2 * ell ≤ b` and
`b + 2 * ell ≤ L - 1`, two-local orthogonal projection windows `WL`, `WR`, and a positive
semidefinite middle core `Mcore` of open-boundary bond dimension `B` (with exterior operators
`PL = PR = 0`), such that for every degree-`k` polynomial `P ∈ ℂ[X]` with nonzero leading
coefficient `P.coeff k ≠ 0`, no decomposition
`Polynomial.aeval H P = (∑ r : Fin N, M r ⊗ₖ W r).submatrix ...` with open-boundary middle
bond at most `B ^ k` can have `N ≤ ((q * k) ^ (C * (ell + k / ell))) ^ 2`.

Refutes the printed bond dimension `B ^ k` of ALVV, arXiv:1602.08828v2, Proposition 5.7
(`prop:Cheby-AGSP-eff`, lines 1311–1333) for all `B ≥ 2`; documented in
`docs/paper-gaps/alvv16_chebyshev_middle_bond.tex`. -/
theorem not_alvv_prop57_middle_bond_pow_for_bond_ge_two
    {B q : ℕ} (hB : 2 ≤ B) (hq : 2 ≤ q) (C : ℕ) :
    ∃ (k ell a b L : ℕ)
      (WL WR : Fin (2 * ell) → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
      (Mcore : Matrix (Fin ((b + 1) - (a + 2 * ell)) → Fin q)
        (Fin ((b + 1) - (a + 2 * ell)) → Fin q) ℂ),
      1 ≤ k ∧
      ∃ (hell : ell = max 3 (Nat.sqrt k))
        (hab : a + 2 * ell ≤ b) (hb : b + 2 * ell ≤ L - 1),
        (∀ r, ManyBody.IsSupportedOn (WL r) (interval L (a + r.val) (a + r.val + 2))) ∧
        (∀ r, ManyBody.IsSupportedOn (WR r) (interval L (b + r.val) (b + r.val + 2))) ∧
        (∀ r, (WL r).IsHermitian ∧ WL r * WL r = WL r ∧
          (WL r).PosSemidef ∧ (1 - WL r).PosSemidef) ∧
        (∀ r, (WR r).IsHermitian ∧ WR r * WR r = WR r ∧
          (WR r).PosSemidef ∧ (1 - WR r).PosSemidef) ∧
        Mcore.PosSemidef ∧
        IsOpenMPS ((b + 1) - (a + 2 * ell)) (q * q) B (fun w ↦ Mcore
          (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).1)
          (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).2)) ∧
        let Ksites := interval L (a + 2 * ell) (b + 1)
        let eK := intervalShiftOrderIso
          (show a + 2 * ell ≤ b + 1 by omega)
          (show b + 1 ≤ L by
            have h3 : 3 ≤ ell := hell ▸ le_max_left 3 _
            omega)
        let Pmid := ManyBody.place (X := fun _ ↦ Fin q) Ksites
          (ManyBody.placeAlong (X := fun _ ↦ Fin q) eK.toEquiv.toEmbedding Mcore)
        let J := interval L (a + ell) (b + ell + 1)
        let eJ := intervalShiftOrderIso
          (show a + ell ≤ b + ell + 1 by omega)
          (show b + ell + 1 ≤ L by
            have h3 : 3 ≤ ell := hell ▸ le_max_left 3 _
            omega)
        let F : ((Fin (2 * ell) ⊕ Fin (2 * ell)) ⊕ Fin 3) →
            Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ :=
          Sum.elim (Sum.elim WL WR) ![0, Pmid, 0]
        ∀ (P : Polynomial ℂ), P.natDegree ≤ k → P.coeff k ≠ 0 →
          ∀ (N : ℕ) (W : Fin N → Matrix (J → Fin q) (J → Fin q) ℂ)
            (M : Fin N → Matrix ({v // v ∉ J} → Fin q) ({v // v ∉ J} → Fin q) ℂ),
            (∀ r, IsOpenMPS ((b + ell + 1) - (a + ell)) (q * q) (B ^ k) (fun w ↦ W r
              (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w (eJ.symm v))).1)
              (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w (eJ.symm v))).2))) →
            Polynomial.aeval (∑ x, F x) P =
              (∑ r, M r ⊗ₖ W r).submatrix
                ((ManyBody.cutEquiv (fun _ : Fin L ↦ Fin q) J).trans (Equiv.prodComm _ _))
                ((ManyBody.cutEquiv (fun _ : Fin L ↦ Fin q) J).trans (Equiv.prodComm _ _)) →
            ¬ N ≤ ((q * k) ^ (C * (ell + k / ell))) ^ 2 := by
  let A := 4 * B ^ 2 + 4
  have hA : 20 ≤ A := by
    have hB2 : 4 ≤ B ^ 2 := by nlinarith
    dsimp [A]; omega
  let t := 4 * C * A * (q * A + 2) + 4
  let m := 2 ^ (2 * t)
  have hm_pos : 1 ≤ m := Nat.one_le_pow _ _ (by omega)
  let k := A * m
  have hk1 : 1 ≤ k := Nat.mul_pos (by omega) hm_pos
  let ell := max 3 (Nat.sqrt k)
  have hell : 1 ≤ ell := le_trans (by omega) (le_max_left 3 _)
  let a := 0
  let b := 2 * ell + pingPongCoreLen B k - 1
  let L := alvvCounterexampleLen B k ell
  have hlen : (b + 1) - (a + 2 * ell) = pingPongCoreLen B k := by
    dsimp [a, b, pingPongCoreLen]; omega
  let Mcore : Matrix (Fin ((b + 1) - (a + 2 * ell)) → Fin q)
      (Fin ((b + 1) - (a + 2 * ell)) → Fin q) ℂ :=
    (pingPongCoreMPO hq B k).submatrix
      (fun σ i ↦ σ (Fin.cast hlen.symm i)) (fun σ i ↦ σ (Fin.cast hlen.symm i))
  have hvalid := alvvCounterexample_valid hq B k ell hell
  refine ⟨k, ell, a, b, L, alvvCounterexampleWL hq B k ell, alvvCounterexampleWR hq B k ell,
    Mcore, hk1, rfl, hvalid.1.1, hvalid.1.2, hvalid.2.1, hvalid.2.2.1,
    hvalid.2.2.2.1, hvalid.2.2.2.2.1, (pingPongCoreMPO_posSemidef hq B k).submatrix _,
    isOpenMPS_cast_len hlen _ (pingPongCoreMPO_isOpenMPS hq hB k), ?_⟩
  intro Ksites eK Pmid J eJ F P hdeg hlead N W M hW hdecomp hNle
  have hlow_core := operatorSchmidtRank_cutOperator_aeval_pingPongCoreHam_general_ge
    hq hB m P hdeg hlead
  have hup : Matrix.operatorSchmidtRank
      (ManyBody.cutOperator (X := fun _ ↦ Fin q)
        (interval (pingPongCoreLen B k) 0 (pingPongMidCut B k))
        (Polynomial.aeval (pingPongCoreHam hq B k) P)) ≤ N * B ^ k :=
    coreRank_le_middleFamily_mul hq B k ell N (B ^ k) hell P W M hW hdecomp
  have h4m_mul : 4 ^ m * B ^ k ≤ N * B ^ k := (hlow_core.1.trans hlow_core.2).trans hup
  have hBk_pos : 0 < B ^ k := Nat.pos_of_ne_zero (pow_ne_zero k (by omega))
  have h4m_le_N : 4 ^ m ≤ N := Nat.le_of_mul_le_mul_right h4m_mul hBk_pos
  have hbound_lt : ((q * k) ^ (C * (ell + k / ell))) ^ 2 < 4 ^ m :=
    bound_lt_four_pow hB C
  exact not_lt_of_ge (h4m_le_N.trans hNle) hbound_lt

end TNLean.MPS.AreaLaw

end
