/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.Wielandt.RenewalSpan
public import TNLean.MPS.Transfer.Primitivity.Spreading
import QICLean.Algebra.Matrix.MatrixSingleSpan
import QICLean.Kraus.Wielandt.SpanGrowth.VectorToMatrixSpan

/-!
# Vector spreading, full span and the return-time gcd

A missing framed matrix unit obstructs spreading from a single input.
It suffices to test the first input coordinate at the given length
and every later length. Full span and uniform spreading therefore
start together, exactly when all sufficiently long paddings can be made.

Project result for the two indices of arXiv:0909.5347, Section II.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Fin.NatCast
open Matrix

namespace MPSTensor.Renewal

variable {D : ℕ} [NeZero D] {u : Fin D → ℂ}

variable {n : ℕ}

/-- The first coordinate of a reset has to be nonzero to reach the
first output from any fixed input after the pure shift has vanished. -/
theorem first_ne_zero_of_spread (hn : D ≤ n) {φ : Fin D → ℂ}
    (h : Kraus.vectorSpreadSpan (tensor u) φ n = ⊤) : u 0 ≠ 0 := by
  intro hu
  obtain ⟨X, hx, he⟩ := Kraus.vectorSpreadSpan_eq_top_iff.mp h (Pi.single 0 1)
  have hz (j : Fin D) : X 0 j = 0 := by
    have hle : Kraus.wordSpan (tensor u) n ≤ LinearMap.ker (entryLinearMap ℂ ℂ 0 j) := by
      rw [wordSpan_eq u hn, Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      apply LinearMap.mem_ker.mpr
      have h0 (i : Fin D) : frame u 0 i = 0 := by
        rw [frame, Matrix.of_apply, step_pow_mulVec]
        split
        · rename_i hi
          have : i = 0 := Fin.ext (by simp only [Fin.val_zero] at hi ⊢; omega)
          simpa [this] using hu
        · rfl
      change (frame u * Matrix.single p.val.1 p.val.2 (1 : ℂ)) 0 j = 0
      simp [Matrix.mul_apply, h0]
    exact LinearMap.mem_ker.mp (hle hx)
  have := congrFun he 0
  simp [Matrix.mulVec_apply, dotProduct, hz] at this

/-- For the basis input `e_j` every framed output row must be present. -/
theorem admissible_of_spread (hn : D ≤ n) {j : Fin D}
    (h : Kraus.vectorSpreadSpan (tensor u) (Pi.single j 1) n = ⊤) (i : Fin D) :
    admissible u n i j := by
  by_contra ha
  have hi := (isUnit_iff_isUnit_det _).mp (frame_isUnit (first_ne_zero_of_spread hn h))
  obtain ⟨X, hx, he⟩ := Kraus.vectorSpreadSpan_eq_top_iff.mp h (frame u *ᵥ Pi.single i 1)
  let f := (entryLinearMap ℂ ℂ i j).comp (LinearMap.mulLeft ℂ (frame u)⁻¹)
  have hle : Kraus.wordSpan (tensor u) n ≤ LinearMap.ker f := by
    rw [wordSpan_eq u hn, Submodule.span_le]
    rintro _ ⟨⟨⟨a, b⟩, hab⟩, rfl⟩
    apply LinearMap.mem_ker.mpr
    change ((frame u)⁻¹ * (frame u * Matrix.single a b (1 : ℂ))) i j = 0
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hi, Matrix.one_mul, single_apply]
    exact ite_eq_right (by rintro ⟨rfl, rfl⟩; exact ha hab)
  have hz : ((frame u)⁻¹ * X) i j = 0 := LinearMap.mem_ker.mp (hle hx)
  have ht := congrArg (fun v ↦ (frame u)⁻¹ *ᵥ v) he
  change (frame u)⁻¹ *ᵥ X *ᵥ Pi.single j 1 = (frame u)⁻¹ *ᵥ frame u *ᵥ Pi.single i 1 at ht
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hi, one_mulVec,
    Matrix.mulVec_single_one] at ht
  simpa [Matrix.col_apply, hz] using congrFun ht i

/-- A full list of framed coordinates gives the whole matrix algebra. -/
theorem wordSpan_eq_top_of_admissible (hu : u 0 ≠ 0) (h : ∀ i j, admissible u n i j) :
    Kraus.wordSpan (tensor u) n = ⊤ := by
  let T := (Kraus.wordSpan (tensor u) n).comap (LinearMap.mulLeft ℂ (frame u))
  have ht : T = ⊤ := T.eq_top_of_forall_single_mem fun i j ↦ unit_mem_wordSpan (h i j)
  apply Submodule.eq_top_iff'.mpr
  intro X
  have hx : (frame u)⁻¹ * X ∈ T := by rw [ht]; exact Submodule.mem_top
  change frame u * ((frame u)⁻¹ * X) ∈ Kraus.wordSpan (tensor u) n at hx
  rwa [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp
    (frame_isUnit hu)), Matrix.one_mul] at hx

/-- For positive lengths, spreading and full word span have the same
arithmetic criterion. The worst boundary pair costs `2D-1` letters. -/
theorem spreading_iff (hn : 0 < n) :
    (∀ φ, φ ≠ 0 → Kraus.vectorSpreadSpan (tensor u) φ n = ⊤) ↔
      u 0 ≠ 0 ∧ 2 * D - 1 ≤ n ∧
        ∀ t ≥ n + 1 - 2 * D, t ∈ AddSubmonoid.closure (returns u) := by
  constructor
  · intro h
    have hp (m : ℕ) (hm : n ≤ m) :=
      Kraus.vectorSpreadSpan_eq_top_of_le hn h hm (Pi.single 0 1) (by simp)
    have hu := first_ne_zero_of_spread (le_max_right n D) (hp _ (le_max_left _ _))
    obtain ⟨t, _, ht⟩ := admissible_of_spread (le_max_right n D)
      (hp _ (le_max_left _ _)) (last D)
    simp only [last_val, Fin.val_zero] at ht
    refine ⟨hu, by omega, fun k hk ↦ ?_⟩
    have := NeZero.pos D
    obtain ⟨l, hl, he⟩ := admissible_of_spread (n := 2 * D - 1 + k) (by omega)
      (hp _ (by omega)) (last D)
    simp only [last_val, Fin.val_zero] at he
    rwa [show k = l by omega]
  · rintro ⟨hu, hle, h⟩
    apply Kraus.vectorSpreadSpan_eq_top_of_wordSpan_eq_top
    apply wordSpan_eq_top_of_admissible hu
    intro i j
    exact ⟨n - (i.val + (D - j.val)), h _ (by omega), by omega⟩

/-- The full-rank test agrees with the positivity-improving test at every
positive length, even before assuming normality. -/
theorem full_iff_spreading (hn : 0 < n) :
    Kraus.IsNBlkInjective (tensor u) n ↔
      ∀ φ, φ ≠ 0 → Kraus.vectorSpreadSpan (tensor u) φ n = ⊤ := by
  refine ⟨Kraus.vectorSpreadSpan_eq_top_of_wordSpan_eq_top _, fun h ↦ ?_⟩
  obtain ⟨hu, hle, _⟩ := (spreading_iff hn).mp h
  exact wordSpan_eq_top_of_admissible hu fun i j ↦
    admissible_of_spread (by omega) (h (Pi.single j 1) (by simp)) i

/-- Normality holds precisely for coprime returns with a nonzero initial
coefficient. -/
theorem normal_iff : Kraus.IsNormal (tensor u) ↔ u 0 ≠ 0 ∧ Nat.setGcd (returns u) = 1 := by
  constructor
  · rintro ⟨n, hn, h⟩
    obtain ⟨hu, -, ht⟩ := (spreading_iff hn).mp ((full_iff_spreading hn).mp h)
    let k := n + 1 - 2 * D
    have h0 := Nat.setGcd_dvd_of_mem_closure (ht k le_rfl)
    have h1 := Nat.setGcd_dvd_of_mem_closure (ht (k + 1) (Nat.le_succ _))
    exact ⟨hu, Nat.dvd_one.mp ((Nat.dvd_add_iff_right h0).mpr h1)⟩
  · rintro ⟨hu, hg⟩
    obtain ⟨k, hk⟩ := Nat.exists_mem_closure_of_ge (returns u)
    have := NeZero.pos D
    have hn : 0 < 2 * D - 1 + k := by omega
    exact ⟨_, hn, (full_iff_spreading hn).mpr ((spreading_iff hn).mpr
      ⟨hu, by omega, fun t ht ↦ hk t (by omega) (by rw [hg]; exact one_dvd _)⟩)⟩

end MPSTensor.Renewal
