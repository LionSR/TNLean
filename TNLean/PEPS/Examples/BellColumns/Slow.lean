/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.GroundSpace
public import Mathlib.LinearAlgebra.Matrix.Permutation
import QICLean.Algebra.Matrix.MatrixAux

/-!
# A pinned exchange chain with a vanishing gap

On `n + 1` qubits, adjacent exchanges cost one minus the swap and an occupied
first site costs one. The vacuum is the unique zero-energy state. The uniform
sum of all one-particle states has squared norm `n + 1` and energy one.
-/

@[expose] public section

open Finset Matrix ManyBody
open scoped InnerProductSpace ComplexOrder

noncomputable section

namespace BellColumns.Slow

/-- Occupations of a chain with `n` bonds. -/
abbrev State (n : ℕ) := Fin (n + 1) → Bool

/-- Energy one for an occupied first spin. -/
def pin (n : ℕ) : Matrix (State n) (State n) ℂ :=
  diagonal fun x ↦ if x 0 then 1 else 0

variable {n : ℕ}

/-- Exchange the two spins on bond `i`. -/
def swapSites (i : Fin n) : Equiv.Perm (State n) :=
  (Equiv.swap i.castSucc i.succ).arrowCongr (Equiv.refl Bool)

/-- The exchange term is twice the projection onto the antisymmetric state. -/
def exchange (i : Fin n) : Matrix (State n) (State n) ℂ :=
  1 - (swapSites i).permMatrix ℂ

/-- The regional Hamiltonian. -/
def H (n : ℕ) : Matrix (State n) (State n) ℂ :=
  pin n + ∑ i : Fin n, exchange i

theorem pin_mulVec (v : State n → ℂ) (x : State n) :
    (pin n *ᵥ v) x = if x 0 then v x else 0 := by
  simp [pin, mulVec_diagonal, ite_mul]

theorem exchange_mulVec (i : Fin n) (v : State n → ℂ) (x : State n) :
    (exchange i *ᵥ v) x = v x - v (swapSites i x) := by
  simp [exchange, sub_mulVec, permMatrix_mulVec]

theorem pin_posSemidef (n : ℕ) : (pin n).PosSemidef :=
  posSemidef_diagonal_iff.mpr fun x ↦ by split <;> simp

theorem exchange_posSemidef (i : Fin n) : (exchange i).PosSemidef := by
  let S := (swapSites i).permMatrix ℂ
  have hs : Sᴴ = S := conjTranspose_permMatrix (swapSites i)
  have he : S * S = 1 := by
    unfold S
    rw [← permMatrix_mul, show swapSites i * swapSites i = 1 from inv_mul_cancel (swapSites i),
      permMatrix_one]
  have h : exchange i = (2 : ℂ)⁻¹ • ((1 - S)ᴴ * (1 - S)) := by
    change 1 - S = _
    rw [conjTranspose_sub, conjTranspose_one, hs, sub_mul, one_mul, mul_sub, he, mul_one]
    module
  rw [h]
  exact (posSemidef_conjTranspose_mul_self _).smul (by positivity)

theorem H_posSemidef (n : ℕ) : (H n).PosSemidef :=
  (pin_posSemidef n).add (posSemidef_sum _ fun i _ ↦ exchange_posSemidef i)

theorem H_mulVec_vacuum (n : ℕ) : H n *ᵥ Pi.single (fun _ ↦ false) 1 = 0 := by
  let z : State n := fun _ ↦ false
  have hp : pin n *ᵥ Pi.single z 1 = 0 := by
    ext x
    by_cases h : x = z
    · simp [pin_mulVec, h, z]
    · simp [pin_mulVec, h]
  have hs (i : Fin n) : exchange i *ᵥ Pi.single z 1 = 0 := by
    ext x
    have he : swapSites i x = z ↔ x = z := by
      change swapSites i x = swapSites i z ↔ x = z
      exact (swapSites i).apply_eq_iff_eq
    simp [exchange_mulVec, Pi.single_apply, he]
  rw [H, add_mulVec, sum_mulVec, hp, sum_eq_zero fun i _ ↦ hs i, add_zero]

/-- Every ground vector vanishes on each nonempty configuration. -/
theorem eq_zero_of_occupied {v : State n → ℂ} (hv : H n *ᵥ v = 0)
    (i : Fin (n + 1)) (x : State n) (hx : x i = true) : v x = 0 := by
  have hp := (pin_posSemidef n).mulVec_eq_zero_left
    (posSemidef_sum _ fun i _ ↦ exchange_posSemidef (n := n) i) v hv
  rw [H, add_mulVec, hp, zero_add] at hv
  induction i using Fin.induction generalizing x with
  | zero => simpa [pin_mulVec, hx] using congrFun hp x
  | succ i ih =>
    have he := PosSemidef.mulVec_eq_zero_of_sum_mulVec_eq_zero exchange_posSemidef hv i
    have h := congrFun he x
    rw [exchange_mulVec, Pi.zero_apply, sub_eq_zero] at h
    rw [h]
    apply ih
    change x (Equiv.swap i.castSucc i.succ i.castSucc) = true
    rwa [Equiv.swap_apply_left]

/-- The kernel consists exactly of scalar multiples of the vacuum. -/
theorem groundSpace_eq (n : ℕ) :
    groundSpace (H n) 0 = Submodule.span ℂ {EuclideanSpace.single (fun _ ↦ false) 1} := by
  let z : State n := fun _ ↦ false
  apply le_antisymm
  · intro v hv
    have h : H n *ᵥ v.ofLp = 0 := by simpa using mem_groundSpace_iff_mulVec.mp hv
    refine Submodule.mem_span_singleton.mpr ⟨v z, ?_⟩
    ext x
    by_cases hx : x = z
    · simp [hx, z]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have h₁ := eq_zero_of_occupied h i x (by simpa [z] using hi)
    change (v z • EuclideanSpace.single z (1 : ℂ)) x = v x
    simp [hx, h₁]
  · refine Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
    apply mem_groundSpace_iff_mulVec.mpr
    rw [Complex.ofReal_zero, zero_smul]
    exact H_mulVec_vacuum n

private def particle (i : Fin (n + 1)) : State n := fun j ↦ decide (j = i)

private theorem swap_particle (i : Fin n) (j : Fin (n + 1)) :
    swapSites i (particle j) = particle (Equiv.swap i.castSucc i.succ j) := by
  ext k
  change decide (Equiv.swap i.castSucc i.succ k = j) = decide (k = Equiv.swap i.castSucc i.succ j)
  exact decide_eq_decide.mpr Equiv.swap_apply_eq_iff

/-- Pinning before and after the first exchange gives different actions on the
constant vector at a particle on site zero. -/
theorem not_commute (hn : 0 < n) :
    ¬ Commute (pin n) (exchange ⟨0, hn⟩) := by
  let i : Fin n := ⟨0, hn⟩
  have h0 : i.castSucc = 0 := rfl
  intro h
  have he := congrFun (congrArg (fun M ↦ M *ᵥ fun _ ↦ (1 : ℂ)) h.eq) (particle i.castSucc)
  simp only [← mulVec_mulVec, pin_mulVec, exchange_mulVec, swap_particle]
    at he
  simp [particle, h0, i] at he

/-- The uniform one-particle state gives a Rayleigh quotient at most `1 / (n + 1)`
on the orthogonal complement of the full ground space. -/
theorem exists_slow_vector (n : ℕ) :
    ∃ v : EuclideanSpace ℂ (State n), v ≠ 0 ∧
      (∀ w ∈ groundSpace (H n) 0, ⟪w, v⟫_ℂ = 0) ∧
      ((n : ℝ) + 1) * (⟪v, toEuclideanLin (H n) v⟫_ℂ).re ≤ ‖v‖ ^ 2 := by
  let v : EuclideanSpace ℂ (State n) :=
    ∑ i : Fin (n + 1), EuclideanSpace.single (particle i) (1 : ℂ)
  have hinj : Function.Injective (particle (n := n)) := by
    intro i j h
    simpa [particle] using congrFun h i
  have hv (i : Fin (n + 1)) : v (particle i) = 1 := by
    calc
      _ = ⟪EuclideanSpace.single (particle i) 1, v⟫_ℂ := by
        rw [EuclideanSpace.inner_single_left, map_one, one_mul]
      _ = _ := by
        simp [v, inner_sum, EuclideanSpace.inner_single_left, PiLp.single_apply, hinj.eq_iff]
  refine ⟨v, fun h ↦ ?_, ?_, ?_⟩
  · simpa [h] using hv 0
  · intro w hw
    have h : H n *ᵥ w.ofLp = 0 := by simpa using mem_groundSpace_iff_mulVec.mp hw
    have hz (i : Fin (n + 1)) : w (particle i) = 0 :=
      eq_zero_of_occupied h i _ (by simp [particle])
    simp [v, inner_sum, EuclideanSpace.inner_single_right, hz]
  · have he (j : Fin (n + 1)) : toEuclideanLin (H n) v (particle j) =
        if j = 0 then 1 else 0 := by
      change (H n *ᵥ v.ofLp) (particle j) = _
      simp only [H, add_mulVec, Pi.add_apply, pin_mulVec, sum_mulVec, Finset.sum_apply,
        exchange_mulVec,
        swap_particle, hv, sub_self, sum_const_zero, add_zero]
      simp [particle, eq_comm]
    have hi (w : EuclideanSpace ℂ (State n)) :
        ⟪v, w⟫_ℂ = ∑ i : Fin (n + 1), w (particle i) := by
      simp only [v, sum_inner, EuclideanSpace.inner_single_left, map_one, one_mul]
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex, hi, hi]
    simp [he, hv]

end BellColumns.Slow
