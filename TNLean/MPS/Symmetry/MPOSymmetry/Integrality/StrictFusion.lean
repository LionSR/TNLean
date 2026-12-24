/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Fusion.FusionRing
public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.RegularFamily
public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.TracePowers
public import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Fusion rings represented with power-sum traces have integral global dimension

Let a fusion ring with constants `N_{ab}^c` act by matrices `X_a(L)`, one representation for each
length `L`, and suppose that `tr X_a(L) = tr M_a ^ L`. If a nonzero rational number `q` is a simple
eigenvalue of `M_e` for the unit `e` and not an eigenvalue of any other `M_a`, then the global
dimension `∑_a d_a²` of the ring is an integer.

The Casimir element `∑_a a a*` of the ring has the eigenvalue `∑_a d_a²`. Its spectral projection
`P` acts at every length as an idempotent, whose rank `∑_a x_a tr M_a ^ L` is an integer. The
coefficient of `q ^ L` in this rank is the coefficient `x_e` of the unit in `P`, which is therefore
rational. Since `tr P = (∑_a d_a²) x_e` in the regular representation, the global dimension is
rational, and it is an algebraic integer.

## Main results

* `MPOTensor.IsFusionRing.isRegularFamily`.
* `MPOTensor.IsFusionRing.exists_nat_eq_sum_sq_perronFrobeniusDim`.
-/

@[expose] public section

open Polynomial

open scoped Matrix

namespace MPOTensor

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The complex matrices of left multiplication by the labels of a fusion ring. -/
def leftMulMatrix (N : ι → ι → ι → ℕ) (a : ι) : Matrix ι ι ℂ :=
  Matrix.of fun c b => (N a b c : ℂ)

/-- The Perron–Frobenius dimension of a label is an algebraic integer. -/
theorem isIntegral_perronFrobeniusDim (N : ι → ι → ι → ℕ) (a : ι) :
    IsIntegral ℤ (perronFrobeniusDim N a) := by
  set A : Matrix ι ι ℤ := (fusionMatrix N a).map (Nat.cast : ℕ → ℤ)
  have hA : (fusionMatrix N a).map (Nat.cast : ℕ → ℂ) = A.map (algebraMap ℤ ℂ) := by
    ext; simp [A]
  have h := perronFrobeniusDim_mem_spectrum N a
  rw [hA, Matrix.mem_spectrum_iff_isRoot_charpoly,
    Matrix.charpoly_map] at h
  have hint : IsIntegral ℤ (perronFrobeniusDim N a : ℂ) :=
    ⟨A.charpoly, A.charpoly_monic, by rwa [IsRoot, eval_map] at h⟩
  exact (isIntegral_algHom_iff (Complex.ofRealAm.restrictScalars ℤ) Complex.ofReal_injective).1 hint

/-- A real number that is rational and an algebraic integer is an integer. -/
theorem exists_int_eq_of_isIntegral {x : ℝ} (hx : IsIntegral ℤ x) (h : ∃ r : ℚ, x = r) :
    ∃ m : ℤ, x = m := by
  obtain ⟨r, rfl⟩ := h
  have hr : IsIntegral ℤ r :=
    (isIntegral_algHom_iff (Algebra.ofId ℚ ℝ |>.restrictScalars ℤ) Rat.cast_injective).1 hx
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hr
  exact ⟨m, by rw [← hm]; simp⟩

namespace IsFusionRing

variable {N : ι → ι → ι → ℕ} {e : ι} {dual : ι → ι}

/-- The left multiplication matrices of a fusion ring form a regular family. -/
theorem isRegularFamily (hN : IsFusionRing N e dual) :
    IsRegularFamily (leftMulMatrix N) e dual 1 where
  apply_unit a c := by simp [leftMulMatrix, (hN.isFusionUnit a c).2]
  unit := by
    ext c b
    simp [leftMulMatrix, (hN.isFusionUnit b c).1, Matrix.one_apply]
  mul a b := by
    ext f x
    simp only [leftMulMatrix, Matrix.mul_apply, Matrix.of_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul]
    have := hN.assoc a b x f
    simp only [mul_comm (N a _ f : ℂ)]
    exact_mod_cast this.symm
  conjTranspose a := by
    ext c b
    simp [leftMulMatrix, Matrix.conjTranspose_apply, hN.frobenius_left a c b]
  unit_comm a b := by
    simp [leftMulMatrix, hN.apply_unit, eq_comm (a := b), hN.dual_eq_iff]

/-- The vector of Perron–Frobenius dimensions is an eigenvector of left multiplication by `a`, with
eigenvalue `d_a`. -/
theorem leftMulMatrix_mulVec_perronFrobeniusDim (hN : IsFusionRing N e dual) (a : ι) :
    leftMulMatrix N a *ᵥ (fun b => (perronFrobeniusDim N b : ℂ)) =
      (perronFrobeniusDim N a : ℂ) • fun b => (perronFrobeniusDim N b : ℂ) := by
  ext c
  have h := hN.isFusionCharacter_perronFrobeniusDim.2 (dual a) c
  rw [hN.perronFrobeniusDim_dual] at h
  simp only [Matrix.mulVec, dotProduct, leftMulMatrix, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
    hN.frobenius_left a _ c]
  exact_mod_cast h.symm

/-- The global dimension `∑_a d_a²` is an eigenvalue of the Casimir element. -/
theorem sum_sq_mem_casimirNodes (hN : IsFusionRing N e dual) :
    ((∑ a, perronFrobeniusDim N a ^ 2 : ℝ) : ℂ) ∈ casimirNodes (leftMulMatrix N) := by
  rw [mem_casimirNodes, ← Matrix.mem_spectrum_iff_isRoot_charpoly, ← Matrix.spectrum_mulVecLin,
    ← Module.End.hasEigenvalue_iff_mem_spectrum]
  refine Module.End.hasEigenvalue_of_hasEigenvector
    (x := fun b => (perronFrobeniusDim N b : ℂ)) ⟨Module.End.mem_eigenspace_iff.2 ?_, fun h => ?_⟩
  · have hd := hN.leftMulMatrix_mulVec_perronFrobeniusDim
    simp only [Matrix.mulVecLin_apply, casimir, Matrix.sum_mulVec, ← Matrix.mulVec_mulVec,
      hN.isRegularFamily.conjTranspose, Pi.one_apply, one_smul, hd, Matrix.mulVec_smul, smul_smul,
      hN.perronFrobeniusDim_dual, ← Finset.sum_smul]
    push_cast
    simp only [pow_two]
  · exact (hN.perronFrobeniusDim_pos e).ne' (Complex.ofReal_eq_zero.1 (congrFun h e))

/-- **Integral global dimension from power-sum traces.** Let matrices `X_a(L)` represent a fusion
ring at every positive length, with `tr X_a(L) = tr M_a ^ L`, and let the nonzero rational number
`q` be a simple eigenvalue of `M_e` and of no other `M_a`. Then `∑_a d_a²` is an integer. -/
theorem exists_nat_eq_sum_sq_perronFrobeniusDim (hN : IsFusionRing N e dual) {q : ℚ} (hq : q ≠ 0)
    {H : ℕ → Type*} [∀ L, Fintype (H L)] {D : ι → ℕ}
    (M : ∀ a, Matrix (Fin (D a)) (Fin (D a)) ℂ) (X : ∀ (_ : ι) (L : ℕ), Matrix (H L) (H L) ℂ)
    (hX : ∀ L, 0 < L → ∀ a b, X a L * X b L = ∑ c, (N a b c : ℂ) • X c L)
    (htr : ∀ a L, 0 < L → (X a L).trace = (M a ^ L).trace)
    (hM : ∀ a, (M a).charpoly.rootMultiplicity (q : ℂ) = if a = e then 1 else 0) :
    ∃ m : ℕ, ∑ a, perronFrobeniusDim N a ^ 2 = m := by
  have hR := hN.isRegularFamily
  set G := ∑ a, perronFrobeniusDim N a ^ 2
  set P := casimirProjection (leftMulMatrix N) G
  obtain ⟨c, hc⟩ := Matrix.exists_rat_eq_sum_mul_rootMultiplicity M (fun a => P a e) hq
    fun L hL => by
      obtain ⟨k, hk⟩ := hR.exists_nat_eq_sum_trace (Q := fun a => X a L) (hX L hL)
        (hR.casimirProjection_mem G) casimirProjection_mul_self
      exact ⟨k, by simpa [← htr _ L hL] using hk⟩
  simp only [hM, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hc
  obtain ⟨k, hk0, hk⟩ := exists_nat_eq_trace_casimirProjection hN.sum_sq_mem_casimirNodes
  rw [hR.trace_casimirProjection] at hk
  have hGc : G * c = k := by
    have : (G : ℂ) * c = k := by rw [← hc]; exact hk
    exact_mod_cast this
  have hc0 : (c : ℝ) ≠ 0 := fun h => hk0 (by rw [h, mul_zero] at hGc; exact_mod_cast hGc.symm)
  obtain ⟨m, hm⟩ := exists_int_eq_of_isIntegral (x := G)
    (IsIntegral.sum _ fun a _ => (isIntegral_perronFrobeniusDim N a).pow 2)
    ⟨k / c, by push_cast; rw [← hGc, mul_div_cancel_right₀ _ hc0]⟩
  have hm0 : 0 ≤ m := by
    have : (0 : ℝ) ≤ m := hm ▸ Finset.sum_nonneg fun a _ => sq_nonneg _
    exact_mod_cast this
  exact ⟨m.toNat, by rw [hm]; exact_mod_cast (Int.toNat_of_nonneg hm0).symm⟩

end IsFusionRing

end MPOTensor
