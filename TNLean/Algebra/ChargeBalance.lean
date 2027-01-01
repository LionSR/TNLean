/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Balanced families of energy probes

After aligning the spin pairing, one-sided tests on a suitable finite
family force equality of the entire energy. The balancing condition
is equality of two weighted second moments. The proof uses only the
energy bound on the pairing and polarization, without spectral theory.

See the measurement bounds for the finite shift problem in TNLean #11725.
-/

@[expose] public section

namespace ChargeSpectrum

open LinearMap (BilinMap)

variable {ι U : Type*} [Fintype ι] [AddCommGroup U] [Module ℝ U]
  {Q R : QuadraticForm ℝ U} {B : BilinMap ℝ U ℝ}
  {x y : ι → U} {w : ι → ℝ}

/-- A spanning family of reference charges and spin-dual partners with the same
weighted second moment. In orthonormal chiral coordinates, the partner
flips the sign of the right component. -/
structure IsBalanced (Q : QuadraticForm ℝ U) (B : BilinMap ℝ U ℝ)
    (x y : ι → U) (w : ι → ℝ) : Prop where
  weight : ∀ i, 0 < w i
  span : Submodule.span ℝ (Set.range x) = ⊤
  paired : ∀ i z, Q.polarBilin (x i) z = 2 * B (y i) z
  moment : ∀ T : QuadraticForm ℝ U, ∑ i, w i * T (x i) = ∑ i, w i * T (y i)

/-- Saturation of the bilinear bound determines a whole row of the energy form. -/
theorem polar_of_tight (bound : ∀ u v, 2 * B u v ≤ R u + R v)
    {u v : U} (he : R u + R v = 2 * B u v) (z : U) :
    R.polarBilin v z = 2 * B u z := by
  have h (t : ℝ) : 0 ≤ R z + t * (R.polarBilin v z - 2 * B u z) := by
    have ht := bound (t • u) (t • v + z)
    rw [map_smul, LinearMap.smul_apply, map_add, map_smul, R.map_smul,
      QuadraticMap.map_add R, R.map_smul, R.polar_smul_left] at ht
    simp only [smul_eq_mul] at ht
    rw [QuadraticMap.polarBilin_apply_apply]
    linarith only [ht, congrArg (fun a ↦ t * t * a) he]
  by_contra hne
  have ht := h ((-R z - 1) / (R.polarBilin v z - 2 * B u z))
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hne)] at ht
  linarith

/-- The reference is the unique minimizer of a positive weighted sum of the
probe energies among all quadratic forms satisfying the pairing bound. -/
theorem IsBalanced.eq_of_sum_le (h : IsBalanced Q B x y w)
    (bound : ∀ u v, 2 * B u v ≤ R u + R v)
    (le : ∑ i, w i * R (x i) ≤ ∑ i, w i * Q (x i)) : R = Q := by
  have diag (i : ι) : 2 * Q (x i) = 2 * B (y i) (x i) := by
    simpa only [QuadraticMap.polarBilin_apply_apply, Q.polar_self, two_nsmul, two_mul]
      using h.paired i (x i)
  let loss (i : ι) := w i * (R (y i) + R (x i) - 2 * Q (x i))
  have nonneg (i) (_ : i ∈ Finset.univ) : 0 ≤ loss i :=
    mul_nonneg (h.weight i).le (sub_nonneg.mpr ((diag i).le.trans (bound _ _)))
  have sum : ∑ i, loss i = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg nonneg)
    simp only [loss, mul_sub, mul_add, mul_left_comm (w _) (2 : ℝ), Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← h.moment R]
    linarith only [le]
  have rows : R.polarBilin = Q.polarBilin := by
    apply LinearMap.ext_on_range h.span
    intro i
    have hz := (Finset.sum_eq_zero_iff_of_nonneg nonneg).mp sum i (Finset.mem_univ _)
    have tight := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (h.weight i).ne')
    exact LinearMap.ext fun z ↦ (polar_of_tight bound (tight.trans (diag i)) z).trans
      (h.paired i z).symm
  ext z
  have eq := LinearMap.congr_fun (LinearMap.congr_fun rows z) z
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polarBilin_apply_apply,
    R.polar_self, Q.polar_self, two_nsmul, two_nsmul] at eq
  linarith

end ChargeSpectrum
