/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Regular.Orbit
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Intertwiners of a cyclic operator and its rescalings

The image of a cyclic vector is cyclic in the image of an intertwiner.
When the rank is at least `D−1` and the trace vanishes, comparison of
the characteristic recurrence in these two orbits determines all its
coefficients. This gives a bijective intertwiner for the same scalar.
-/

@[expose] public section

noncomputable section

open Module LinearMap

namespace MPSTensor.WordGrowth.Regular

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

variable {S T : Submodule F (End F V)} {X Y : End F V} {n N : ℕ}

variable {v : V} {μ : F} {D : ℕ}

/-- The orbit basis of a cyclic vector. -/
def Generates.basis (h : Generates X v) (hD : D = finrank F V) : Basis (Fin D) F V :=
  let he : finrank F (orbit X v) = D := by rw [h.orbit_eq, finrank_top, hD]
  Basis.mk (independent he.ge)
    (by change ⊤ ≤ initial X v D; rw [initial_eq_orbit he, h.orbit_eq])

/-- Evaluation of the orbit basis. -/
theorem Generates.basis_apply (h : Generates X v) (hD : D = finrank F V) (i : Fin D) :
    h.basis hD i = (X ^ i.val) v :=
  by simp only [basis, Basis.mk_apply]

omit [Module.Finite F V] in
/-- The image of a generator remains cyclic for a twisted intertwiner. -/
theorem Generates.image_orbit (h : Generates X v) (he : Y * X = μ • (X * Y)) (hm : μ ≠ 0) :
    orbit X (Y v) = range Y := by
  refine le_antisymm (orbit_le (mem_range_self _ _) ?_) ?_
  · rintro _ ⟨w, rfl⟩
    refine ⟨μ⁻¹ • X w, ?_⟩
    rw [map_smul, ← mul_apply_eq_comp, he, LinearMap.smul_apply, inv_smul_smul₀ hm,
      mul_apply_eq_comp]
  have hh : (orbit X (Y v)).comap Y = ⊤ := by
    apply h _ (mem_orbit X (Y v))
    intro w hw
    change Y (X w) ∈ orbit X (Y v)
    rw [← mul_apply_eq_comp, he, LinearMap.smul_apply, mul_apply_eq_comp]
    exact Submodule.smul_mem _ _ (apply_mem_orbit hw)
  rintro _ ⟨w, rfl⟩
  exact (show w ∈ (orbit X (Y v)).comap Y by rw [hh]; exact Submodule.mem_top)

/-- The first powers multiplying an intertwiner are independent
up to its rank. -/
theorem Generates.independent_mul (h : Generates X v) (he : Y * X = μ • (X * Y))
    (hm : μ ≠ 0) (hn : n ≤ finrank F (range Y)) :
    LinearIndependent F (fun i : Fin n ↦ X ^ i.val * Y) := by
  rw [← h.image_orbit he hm] at hn
  exact LinearIndependent.of_comp (applyₗ v) (independent hn)

omit [Module.Finite F V] in
/-- Intertwining persists for all powers. -/
theorem twist_pow (he : Y * X = μ • (X * Y)) (n : ℕ) :
    Y * X ^ n = μ ^ n • (X ^ n * Y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← mul_assoc, he, smul_mul_assoc, mul_assoc, ih, mul_smul_comm, smul_smul,
      ← mul_assoc, pow_succ']

/-- A missing highest subleading coefficient in the characteristic
recurrence for a traceless operator. -/
theorem recurrence (hd : 0 < D) (hD : D = finrank F V) (ht : trace F V X = 0) :
    X ^ D = ∑ i : Fin (D - 1), -X.charpoly.coeff i.val • X ^ i.val := by
  let : Nonempty (Fin D) := Fin.pos_iff_nonempty.mp hd
  let b : Basis (Fin D) F V := (Module.finBasis F V).reindex (finCongr hD.symm)
  have hc : X.charpoly.coeff (D - 1) = 0 := by
    rwa [trace_eq_matrix_trace F b, Matrix.trace_eq_neg_charpoly_coeff, Fintype.card_fin,
      charpoly_toMatrix, neg_eq_zero] at ht
  have hh := X.aeval_self_charpoly
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ,
    Polynomial.coeff_natDegree, X.charpoly_monic.leadingCoeff, one_smul,
    charpoly_natDegree, ← hD] at hh
  have ha : (∑ i ∈ Finset.range D, X.charpoly.coeff i • X ^ i) =
      ∑ i ∈ Finset.range (D - 1), X.charpoly.coeff i • X ^ i := by
    conv_lhs => rw [← Nat.sub_add_cancel hd, Finset.sum_range_succ, hc, zero_smul, add_zero]
  rw [ha, add_comm, add_eq_zero_iff_eq_neg] at hh
  rw [← Fin.sum_univ_eq_sum_range] at hh
  simpa only [neg_smul, Finset.sum_neg_distrib] using hh

/-- A rank loss of at most one determines the rescaled recurrence. -/
theorem Generates.scale_coeff (h : Generates X v) (hd : 0 < D) (hD : D = finrank F V)
    (ht : trace F V X = 0) (he : Y * X = μ • (X * Y)) (hm : μ ≠ 0)
    (hr : D - 1 ≤ finrank F (range Y)) (i : Fin (D - 1)) :
    (-X.charpoly.coeff i.val) * μ ^ i.val = μ ^ D * (-X.charpoly.coeff i.val) := by
  have hh := twist_pow he D
  rw [recurrence hd hD ht, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum] at hh
  simp only [mul_smul_comm, smul_mul_assoc, twist_pow he, smul_smul] at hh
  let f (i : Fin (D - 1)) :=
    (-X.charpoly.coeff i.val) * μ ^ i.val - μ ^ D * (-X.charpoly.coeff i.val)
  have hz : ∑ i : Fin (D - 1), f i • (X ^ i.val * Y) = 0 := by
    simp only [f, sub_smul, Finset.sum_sub_distrib, hh, sub_self]
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp (h.independent_mul he hm hr) f hz i)

/-- Prescribe the image of the generator once the recurrence is
compatible with rescaling. -/
theorem Generates.lift (h : Generates X v) (hd : 0 < D) (hD : D = finrank F V)
    (ht : trace F V X = 0)
    (hc : ∀ i : Fin (D - 1), (-X.charpoly.coeff i.val) * μ ^ i.val =
      μ ^ D * (-X.charpoly.coeff i.val)) (w : V) :
    ∃ H : End F V, H v = w ∧ H * X = μ • (X * H) := by
  let b := h.basis hD
  let H : End F V := b.constr F fun i ↦ μ ^ i.val • (X ^ i.val) w
  have he (i : ℕ) (hi : i < D) : H ((X ^ i) v) = μ ^ i • (X ^ i) w := by
    rw [← h.basis_apply hD ⟨i, hi⟩]
    exact b.constr_basis F _ _
  have hD' : H ((X ^ D) v) = μ ^ D • (X ^ D) w := by
    rw [recurrence hd hD ht, LinearMap.sum_apply, LinearMap.sum_apply, map_sum,
      Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, he _ (by omega), smul_smul,
      smul_smul, hc]
  refine ⟨H, by simpa using he 0 hd, ?_⟩
  apply b.ext
  intro i
  rw [h.basis_apply hD, mul_apply_eq_comp, LinearMap.smul_apply, mul_apply_eq_comp, he _ i.isLt,
    map_smul, smul_smul, ← mul_apply_eq_comp X, ← pow_succ', ← mul_apply_eq_comp X, ← pow_succ',
    ← pow_succ']
  rcases (show i.val + 1 ≤ D from i.isLt).eq_or_lt with hi | hi
  · rw [hi]; exact hD'
  exact he _ hi

/-- For a traceless cyclic operator, losing one rank in an intertwiner
already implies a genuine similarity with the rescaled operator. -/
theorem Generates.similarity (h : Generates X v) (hd : 0 < D) (hD : D = finrank F V)
    (ht : trace F V X = 0) (he : Y * X = μ • (X * Y)) (hm : μ ≠ 0)
    (hr : D - 1 ≤ finrank F (range Y)) :
    ∃ H : (End F V)ˣ, H.val * X = μ • (X * H.val) := by
  obtain ⟨H, hv, hh⟩ := h.lift hd hD ht (h.scale_coeff hd hD ht he hm hr) v
  have hi : IsUnit H := (isUnit_iff_range_eq_top _).mpr (by
    rw [← h.image_orbit hh hm, hv, h.orbit_eq])
  exact ⟨hi.unit, hh⟩

omit [Module.Finite F V] in
/-- A similarity of a unit to a scalar multiple forces a root of unity. -/
theorem root_of_similarity (hx : IsUnit X) (hy : IsUnit Y) (he : Y * X = μ • (X * Y)) :
    μ ^ finrank F V = 1 := by
  have hh := congrArg LinearMap.det he
  rw [map_mul, LinearMap.det_smul, map_mul, mul_comm (LinearMap.det Y)] at hh
  exact mul_right_cancel₀
    (mul_ne_zero (LinearMap.isUnit_det X hx).ne_zero (LinearMap.isUnit_det Y hy).ne_zero)
    (hh.symm.trans (one_mul _).symm)
end MPSTensor.WordGrowth.Regular
