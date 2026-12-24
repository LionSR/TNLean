/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.PhysicalSector.CommutingOverlappingCoordinates
import TNLean.MPS.Operator.PhysicalSector.GSNNCHSectorSum
import TNLean.MPS.Operator.PhysicalSector.PhysicalSectorBondTransport
import TNLean.MPS.FundamentalTheorem.PhysicalSupport.PhysicalSupportBondTransport

/-!
# One bond for the GSNNCH form at length four

In Definition 4.8 of arXiv:1606.00608, lines 838--850, a chain operator is proportional to a sum
over orthogonal one-site sectors of products of commuting bonds, with natural multiplicities.
Bonds of different sectors annihilate each other on overlapping windows, so the sum of the
suitably rescaled bonds is one positive bond with the same product. Its neighbouring translates
commute, which is the hypothesis of the decomposition of arXiv:1606.00608, Appendix C.2, lines
1581--1605.
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder Kronecker
open ManyBody

namespace MPOTensor

variable {d : ℕ}

/-- Two-site projections onto orthogonal one-site sectors multiply to zero on windows that share a
site. -/
theorem placeAlong_mul_eq_zero_of_orthogonal {N : ℕ} {v w : Fin 2 ↪ Fin N} {a b : Fin 2}
    (hvw : v a = w b) {P Q : Matrix (Fin d) (Fin d) ℂ} (hPQ : P * Q = 0) :
    placeAlong (X := fun _ ↦ Fin d) v (twoSiteSectorProjection P) *
      placeAlong (X := fun _ ↦ Fin d) w (twoSiteSectorProjection Q) = 0 := by
  classical
  have h (u : Fin 2 ↪ Fin N) (R : Matrix (Fin d) (Fin d) ℂ) :
      placeAlong (X := fun _ ↦ Fin d) u (twoSiteSectorProjection R) =
        Matrix.piKronecker fun n ↦ if ∃ c, u c = n then R else 1 := by
    rw [← piKronecker_two_eq_twoSiteSectorProjection]
    exact placeAlong_piKronecker (X := fun _ ↦ Fin d) u _ _ (fun c ↦ by simp)
      fun n hn ↦ by simp [hn]
  rw [h, h, Matrix.piKronecker_mul]
  ext σ τ
  rw [Matrix.piKronecker_apply]
  refine Finset.prod_eq_zero (Finset.mem_univ (v a)) ?_
  rw [ite_eq_left ⟨a, rfl⟩, ite_eq_left ⟨b, hvw.symm⟩, hPQ]
  rfl

namespace GSNNCHData

/-- Bonds of different sectors annihilate each other on windows that share a site. -/
theorem placeAlong_bond_mul_eq_zero {N : ℕ} (data : GSNNCHData d N)
    {M : ℕ} {v w : Fin 2 ↪ Fin M} {a b : Fin 2} (hvw : v a = w b)
    {x y : Fin data.sectorCount} (hxy : x ≠ y) :
    placeAlong (X := fun _ ↦ Fin d) v (data.bond x) *
      placeAlong (X := fun _ ↦ Fin d) w (data.bond y) = 0 := by
  rw [← data.bond_supported x, ← data.bond_supported y]
  simp only [placeAlong_mul]
  have h := placeAlong_mul_eq_zero_of_orthogonal hvw (data.sectorProjection_orthogonal hxy)
  calc
    _ = placeAlong (X := fun _ ↦ Fin d) v (twoSiteSectorProjection (data.sectorProjection x)) *
        placeAlong (X := fun _ ↦ Fin d) v (data.bond x) *
        (placeAlong (X := fun _ ↦ Fin d) v (twoSiteSectorProjection (data.sectorProjection x)) *
          placeAlong (X := fun _ ↦ Fin d) w
            (twoSiteSectorProjection (data.sectorProjection y))) *
        placeAlong (X := fun _ ↦ Fin d) w (data.bond y) *
        placeAlong (X := fun _ ↦ Fin d) w
          (twoSiteSectorProjection (data.sectorProjection y)) := by
      simp only [Matrix.mul_assoc]
    _ = 0 := by simp [h]

/-- **One bond for all sectors.** A length-four operator realized by GSNNCH data is the product of
the translates of one positive bond, and these translates commute. The commutation on two
overlapping windows is also stated in the coordinates of a three-fold tensor product. Each sector bond is
rescaled by the fourth root of the overall scalar times its multiplicity.

Source: arXiv:1606.00608, Definition 4.8, lines 838--850. -/
theorem exists_singleBond (data : GSNNCHData d 4) {ρ : ChainOperator d 4} (hρ : data.Realizes ρ) :
    ∃ B : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ, B.PosSemidef ∧
      (Matrix.leftOverlappingLift (pairBondMatrix B) *
          Matrix.rightOverlappingLift (pairBondMatrix B) =
        Matrix.rightOverlappingLift (pairBondMatrix B) *
          Matrix.leftOverlappingLift (pairBondMatrix B)) ∧
      (∀ i j : Fin 4, Commute
        (placeAlong (X := fun _ ↦ Fin d) (ringWindow (by decide : 2 ≤ 4) i) B)
        (placeAlong (X := fun _ ↦ Fin d) (ringWindow (by decide : 2 ≤ 4) j) B)) ∧
      ρ = (List.ofFn fun i : Fin 4 ↦
        placeAlong (X := fun _ ↦ Fin d) (ringWindow (by decide : 2 ≤ 4) i) B).prod := by
  classical
  obtain ⟨c, hc, rfl⟩ := hρ
  let r (x : Fin data.sectorCount) : ℝ := (c * data.multiplicity x) ^ ((4 : ℕ) : ℝ)⁻¹
  have hr0 (x) : 0 ≤ c * (data.multiplicity x : ℝ) := by positivity
  have hr (x) : (r x : ℂ) ^ 4 = c * data.multiplicity x := by
    have h : r x ^ 4 = c * data.multiplicity x :=
      Real.rpow_inv_natCast_pow (hr0 x) (by decide)
    exact_mod_cast h
  let f (i : Fin 4) (x : Fin data.sectorCount) : ChainOperator d 4 := (r x : ℂ) • data.bondAt x i
  let B := ∑ x, (r x : ℂ) • data.bond x
  have hB (i : Fin 4) :
      placeAlong (X := fun _ ↦ Fin d) (ringWindow (by decide : 2 ≤ 4) i) B = ∑ x, f i x := by
    simp only [B, placeAlong_sum, placeAlong_smul]
    rfl
  have hcross (i : Fin 4) {x y : Fin data.sectorCount} (hxy : x ≠ y) :
      f i x * f (i + 1) y = 0 ∧ f (i + 1) y * f i x = 0 := by
    have hw : ringWindow (by decide : 2 ≤ 4) i 1 = ringWindow (by decide : 2 ≤ 4) (i + 1) 0 := by
      revert i; decide
    simp only [f, Matrix.smul_mul, Matrix.mul_smul]
    constructor
    · rw [bondAt, bondAt, data.placeAlong_bond_mul_eq_zero hw hxy, smul_zero, smul_zero]
    · rw [bondAt, bondAt, data.placeAlong_bond_mul_eq_zero hw.symm hxy.symm, smul_zero, smul_zero]
  have hmul (i : Fin 4) : (∑ x, f i x) * ∑ y, f (i + 1) y = ∑ x, f i x * f (i + 1) x := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦
      Finset.sum_eq_single x (fun y _ hyx ↦ (hcross i hyx.symm).1) (by simp)
  have hmul' (i : Fin 4) : (∑ y, f (i + 1) y) * ∑ x, f i x = ∑ x, f (i + 1) x * f i x := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦
      Finset.sum_eq_single x (fun y _ hyx ↦ (hcross i hyx).2) (by simp)
  have hBpos : B.PosSemidef := by
    refine Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h h' ↦ h.add h')
      Matrix.PosSemidef.zero fun x _ ↦ (data.bond_pos x).smul ?_
    exact_mod_cast Real.rpow_nonneg (hr0 x) _
  have hcomm4 : placeAlong (X := fun _ ↦ Fin d) (ringWindow (by decide : 2 ≤ 4) 0) B *
        placeAlong (X := fun _ ↦ Fin d) (ringWindow (by decide : 2 ≤ 4) 1) B =
      placeAlong (X := fun _ ↦ Fin d) (ringWindow (by decide : 2 ≤ 4) 1) B *
        placeAlong (X := fun _ ↦ Fin d) (ringWindow (by decide : 2 ≤ 4) 0) B := by
    rw [hB, hB]
    refine (hmul 0).trans (Eq.trans ?_ (hmul' 0).symm)
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [f, Matrix.smul_mul, Matrix.mul_smul]
    rw [data.bondAt_comm x 0 (0 + 1)]
  refine ⟨B, hBpos, ?_, (ofBond (by decide : 2 ≤ 4) B hBpos hcomm4).bondAt_comm (0 : Fin 1), ?_⟩
  · have hcomm3 : placeAlong (X := fun _ ↦ Fin d) (ringWindow (by decide : 2 ≤ 3) 0) B *
          placeAlong (X := fun _ ↦ Fin d) (ringWindow (by decide : 2 ≤ 3) 1) B =
        placeAlong (X := fun _ ↦ Fin d) (ringWindow (by decide : 2 ≤ 3) 1) B *
          placeAlong (X := fun _ ↦ Fin d) (ringWindow (by decide : 2 ≤ 3) 0) B := by
      rcases isEmpty_or_nonempty (Fin d) with _ | _
      · exact Matrix.ext fun σ ↦ isEmptyElim (σ 0)
      apply placeAlong_injective (X := fun _ ↦ Fin d)
        (ringWindow (by decide : 3 ≤ 4) (0 : Fin 4))
      simp only [placeAlong_mul]
      rw [PhysicalSectorFactorization.placeAlong_ringWindow_two_zero_nested,
        PhysicalSectorFactorization.placeAlong_ringWindow_two_one_nested]
      exact hcomm4
    rw [← reindex_placeAlong_ringWindow_zero_eq_leftOverlappingLift,
      ← reindex_placeAlong_ringWindow_one_eq_rightOverlappingLift]
    simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, hcomm3]
  · have hassoc : (List.ofFn fun i : Fin 4 ↦
        placeAlong (X := fun _ ↦ Fin d) (ringWindow (by decide : 2 ≤ 4) i) B).prod =
        ∑ x, f 0 x * f 1 x * (f 2 x * f 3 x) := by
      simp only [hB]
      rw [show (List.ofFn fun i : Fin 4 ↦ ∑ x, f i x).prod =
        ((∑ x, f 0 x) * ∑ x, f 1 x) * ((∑ x, f 2 x) * ∑ x, f 3 x) by
          simp [List.ofFn_succ, Matrix.mul_assoc]]
      rw [show (∑ x, f 0 x) * ∑ x, f 1 x = ∑ x, f 0 x * f 1 x from hmul 0,
        show (∑ x, f 2 x) * ∑ x, f 3 x = ∑ x, f 2 x * f 3 x from hmul 2, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦
        Finset.sum_eq_single x (fun y _ hyx ↦ ?_) (by simp)
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (f 1 x),
        show f 1 x * f 2 y = 0 from (hcross 1 hyx.symm).1]
      simp
    rw [hassoc, unnormalizedState, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [smul_smul, ← hr x, sectorProduct]
    simp only [f, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    congr 1
    ring

end GSNNCHData

end MPOTensor
