/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.Wielandt.CompanionMatrix
public import QICLean.Kraus.Wielandt.SpanGrowth.EigenvectorSpreading

/-!
# One input obstructs vector spreading at length `D(D-1)`

Choose `φ` with `B^D φ = e₀`. A path of length at least `D` from `φ`
to the last coordinate has length `D + (D-1) + a(D-1) + bD`. The first
two terms are forced by the boundary conditions and each reset contributes
a combination of the two return lengths. This excludes `D(D-1)`, including
in dimension two, without enumerating words.

Project result on the indices of arXiv:0909.5347, Section II.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Fin.NatCast
open Matrix

namespace MPSTensor.CompanionWielandt

variable {D : ℕ} [NeZero D]

/-- A walk from the first to the last coordinate uses `D-1` initial steps
and an arbitrary combination of the two cycle lengths. -/
theorem length_of_entry_ne_zero (hD : 2 ≤ D) (k : ℕ)
    (h : (companion D ^ k) ((D - 1 : ℕ) : Fin D) 0 ≠ 0) :
    ∃ a b : ℕ, k = D - 1 + a * (D - 1) + b * D := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k < D
    · rw [pow_last_zero k hk] at h
      exact ⟨0, 0, by split at h <;> simp_all⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hk)
    rw [pow_add, pow_dim hD, Matrix.add_mul, Matrix.one_mul, ← pow_succ', Matrix.add_apply] at h
    by_cases hn : (companion D ^ n) ((D - 1 : ℕ) : Fin D) 0 = 0
    · rw [hn, zero_add] at h
      obtain ⟨a, b, he⟩ := ih (n + 1) (by omega) h
      exact ⟨a + 1, b, by rw [Nat.add_mul, one_mul]; omega⟩
    obtain ⟨a, b, he⟩ := ih n (by omega) hn
    exact ⟨a, b + 1, by rw [Nat.add_mul, one_mul]; omega⟩

/-- Each reset restarts a walk from the first coordinate. Keeping a
prefix of `r` companion steps makes the same recurrence apply to the
empty word and to every suffix after a reset. -/
theorem length_of_output_ne_zero (hD : 2 ≤ D) {φ : Fin D → ℂ}
    (hφ : companion D ^ D *ᵥ φ = Pi.single 0 1)
    (w : List (Fin 2)) (r : ℕ) (hr : D ≤ r + w.length)
    (h : (companion D ^ r *ᵥ Kraus.evalWord (tensor D) w *ᵥ φ)
      ((D - 1 : ℕ) : Fin D) ≠ 0) :
    ∃ a b : ℕ, r + w.length = D + (D - 1) + a * (D - 1) + b * D := by
  induction w generalizing r with
  | nil =>
    simp only [List.length_nil, add_zero] at hr ⊢
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [Kraus.evalWord_nil, one_mulVec, Nat.add_comm D, pow_add, ← mulVec_mulVec, hφ,
      mulVec_single_one, col_apply] at h
    obtain ⟨a, b, he⟩ := length_of_entry_ne_zero hD k h
    exact ⟨a, b, by omega⟩
  | cons i w ih =>
    rw [List.length_cons] at hr ⊢
    rw [Kraus.evalWord_cons, ← mulVec_mulVec] at h
    fin_cases i
    · rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, tensor_zero, mulVec_mulVec, ← pow_succ] at h
      rw [show r + (w.length + 1) = r + 1 + w.length by omega]
      exact ih _ (by omega) h
    · rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, tensor_one, reset, ← mulVec_mulVec,
        single_mulVec_eq, one_mul, mulVec_smul, Pi.smul_apply, smul_eq_mul,
        mulVec_single_one, col_apply] at h
      obtain ⟨a, b, ha⟩ := length_of_entry_ne_zero hD r (right_ne_zero_of_mul h)
      obtain ⟨c, d, hc⟩ := ih D (by omega) (left_ne_zero_of_mul h)
      exact ⟨a + c, b + d, by rw [Nat.add_mul, Nat.add_mul]; omega⟩

omit [NeZero D] in
private theorem no_padding (hD : 2 ≤ D) {a b : ℕ} :
    D * (D - 1) ≠ D + (D - 1) + a * (D - 1) + b * D := by
  intro h
  have he : D * (D - 1) = (a + 1) * (D - 1) + (b + 1) * D := by
    rw [Nat.add_mul, Nat.add_mul, one_mul, one_mul]
    omega
  have hc : Nat.Coprime (D - 1) D := by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ D)] using
      (Nat.coprime_self_add_right (m := D - 1) (n := 1)).mpr (by simp)
  have hdvd : D - 1 ∣ b + 1 := by
    apply hc.dvd_of_dvd_mul_right
    apply (Nat.dvd_add_right (Nat.dvd_mul_left (D - 1) (a + 1))).mp
    rw [← he]
    exact Nat.dvd_mul_left _ _
  have hle := Nat.mul_le_mul_right D (Nat.le_of_dvd (by omega : 0 < b + 1) hdvd)
  rw [Nat.mul_comm (D - 1)] at hle
  have : 0 < (a + 1) * (D - 1) := Nat.mul_pos (by omega) (by omega)
  omega

/-- A single nonzero input fails to spread to the last coordinate at the
entire cyclic family's spanning length. -/
theorem exists_vectorSpreadSpan_ne_top (hD : 2 ≤ D) :
    ∃ φ : Fin D → ℂ, φ ≠ 0 ∧
      Kraus.vectorSpreadSpan (tensor D) φ (D * (D - 1)) ≠ ⊤ := by
  let φ := (companion D ^ D)⁻¹ *ᵥ Pi.single 0 1
  have he : companion D ^ D *ᵥ φ = Pi.single 0 1 := by
    dsimp only [φ]
    rw [mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
        ((companion_isUnit hD).pow D)), one_mulVec]
  have hφ : φ ≠ 0 := by
    intro h
    rw [h, mulVec_zero] at he
    simpa using congrFun he 0
  refine ⟨φ, hφ, fun htop ↦ ?_⟩
  let j : Fin D := ((D - 1 : ℕ) : Fin D)
  let p : (Fin D → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj j
  have hle : Kraus.vectorSpreadSpan (tensor D) φ (D * (D - 1)) ≤ LinearMap.ker p := by
    apply Submodule.span_le.mpr
    rintro _ ⟨σ, rfl⟩
    apply LinearMap.mem_ker.mpr
    change (Kraus.evalWord (tensor D) (List.ofFn σ) *ᵥ φ) j = 0
    by_contra hn
    have hd : D ≤ D * (D - 1) := Nat.le_mul_of_pos_right D (by omega)
    obtain ⟨a, b, ha⟩ := length_of_output_ne_zero hD he (List.ofFn σ) 0
      (by simpa) (by simpa using hn)
    exact no_padding hD (a := a) (b := b) (by simpa using ha)
  rw [htop] at hle
  have h := LinearMap.mem_ker.mp (hle (show Pi.single j 1 ∈ (⊤ : Submodule ℂ (Fin D → ℂ))
    from Submodule.mem_top))
  simp [p] at h

end MPSTensor.CompanionWielandt
