/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.PVBSRingQuadratic
public import TNLean.MPS.Examples.PVBS.PVBSPeriodicDispersion
import TNLean.MPS.ParentHamiltonian.Gap.Fermion.OneParticle
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Fourier modes with a boundary twist

Moving the twist uniformly around the ring shifts every momentum. The
Dirichlet boundary condition of the open chain is replaced here by
integer or half-integer Fourier momenta, depending on the parity.

The dispersion in Bachmann and Nachtergaele, arXiv:1112.4097, Section II,
following equation (8), is used with the finite-ring normalization.
-/

@[expose] public section

noncomputable section

open Matrix Polynomial ManyBody.Fermion SpinChain
open scoped Real

namespace MPSTensor

variable {N : ℕ} [NeZero N]

/-- Fourier waves on the sites of the ring, in the sign convention of
the periodic PVBS dispersion. -/
def pvbsSiteWave (N : ℕ) (m j : Fin N) : ℂ :=
  Complex.exp (-(2 * π * (m.val : ℝ) * (j.val : ℝ) / (N : ℝ)) * Complex.I)

/-- The site waves form a basis, independent of all couplings. -/
theorem linearIndependent_pvbsSiteWave (N : ℕ) [NeZero N] :
    LinearIndependent ℂ (pvbsSiteWave N) := by
  let t (m : Fin N) : ℝ := -(2 * π * m.val / N)
  let z (m : Fin N) : ℂ := Complex.exp ((t m : ℂ) * Complex.I)
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have ht (m : Fin N) : t m ∈ Set.Ioc (-(2 * π)) 0 := by
    unfold t
    exact ⟨neg_lt_neg ((div_lt_iff₀ hn).mpr (by gcongr; exact m.isLt)), neg_nonpos.mpr
      (by positivity)⟩
  have hz : Function.Injective z := by
    intro i j hij
    have he := Circle.exp_injOn_Ioc (by linarith : 0 - -(2 * π) ≤ 2 * π)
      (ht i) (ht j) (Circle.ext hij)
    unfold t at he
    rw [neg_inj, div_left_inj₀ hn.ne', mul_right_inj' Real.two_pi_pos.ne'] at he
    exact Fin.ext (by exact_mod_cast he)
  have hf : pvbsSiteWave N = (vandermonde z).row := by
    funext m j
    rw [pvbsSiteWave, row_apply, vandermonde_apply]
    unfold z t
    rw [← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [hf]
  exact linearIndependent_rows_of_det_ne_zero (det_vandermonde_ne_zero_iff.mpr hz)

/-- At odd parity the usual periodic Fourier modes diagonalize the
one-particle Gram matrix, including all repeated energies. -/
theorem charpoly_pvbsRingFactor_odd (μ θ : ℝ) (hN : 2 ≤ N) :
    let q := (μ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    let B := pvbsRingFactor q (-1) N
    (Bᴴ * B).charpoly = ∏ m, (X - C (pvbsPeriodicDispersion μ θ N m : ℂ)) := by
  intro q B
  refine Matrix.charpoly_eq_of_mulVec_eq_smul (linearIndependent_pvbsSiteWave N) fun m ↦ ?_
  have h := toEuclideanLin_hamiltonian_parentRingInteraction_pvbs_fourierMode μ θ hN m
  have he : (parentRingInteraction (pvbsTensor q) 2 N).hamiltonian *ᵥ
      oneMagnon (pvbsSiteWave N m) =
      (pvbsPeriodicDispersion μ θ N m : ℂ) • oneMagnon (pvbsSiteWave N m) :=
    congrArg WithLp.ofLp h
  rw [hamiltonian_parentRingInteraction_pvbs_eq_quadratic q hN (Or.inr rfl)
    (fermionParity_oneMagnon _), quadratic_oneMagnon] at he
  funext j
  simpa only [Pi.smul_apply, oneMagnon_singleDown] using congrFun he (singleDown j)

private theorem pvbsRing_twist_phase (α : ℝ) {p : ℂ}
    (hp : Complex.exp (((N : ℝ) * α : ℝ) * Complex.I) = -p)
    (i : Fin N) :
    let w := fun j : Fin N ↦ Complex.exp (((-((j.val : ℝ) * α) : ℝ) : ℂ) * Complex.I)
    (if i.val + 1 = N then -p else 1) * w i =
      w (cyclicSuccessorEquiv N i) * Complex.exp ((α : ℂ) * Complex.I) := by
  intro w
  have hs : (cyclicSuccessorEquiv N i).val = (i.val + 1) % N := by
    rw [cyclicSuccessorEquiv_apply]
    rfl
  unfold w
  split
  · rename_i hi
    rw [hi, Nat.mod_self] at hs
    rw [← hp, hs, ← Complex.exp_add, ← Complex.exp_add,
      show (N : ℝ) = (↑(i.val + 1) : ℝ) by rw [hi]]
    congr 1
    push_cast
    ring
  · rw [Nat.mod_eq_of_lt (by omega)] at hs
    rw [one_mul, hs, ← Complex.exp_add]
    congr 1
    push_cast
    ring

private theorem diagonal_exp_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ι → ℝ) :
    (diagonal fun i ↦ Complex.exp ((t i : ℂ) * Complex.I)) ∈
      Matrix.unitaryGroup ι ℂ := by
  rw [mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, diagonal_conjTranspose,
    diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  simp [← Complex.exp_conj, ← Complex.exp_add]

/-- A twist of `exp(i N α)` on the last bond shifts the periodic
wave numbers by `α`. The equality is one of characteristic polynomials,
so multiplicities and accidental degeneracies are retained. -/
theorem charpoly_pvbsRingFactor_twist (q p : ℂ) (α : ℝ)
    (hp : Complex.exp (((N : ℝ) * α : ℝ) * Complex.I) = -p) :
    let B := pvbsRingFactor q p N
    let B' := pvbsRingFactor (q * Complex.exp ((α : ℂ) * Complex.I)) (-1) N
    (Bᴴ * B).charpoly = (B'ᴴ * B').charpoly := by
  intro B B'
  let t := fun i : Fin N ↦ -((i.val : ℝ) * α)
  let w := fun i : Fin N ↦ Complex.exp ((t i : ℂ) * Complex.I)
  let U := diagonal w
  let W := diagonal (fun i ↦ w (cyclicSuccessorEquiv N i))
  have hU : U * Uᴴ = 1 := (diagonal_exp_unitary t).2
  have hW : Wᴴ * W = 1 := (diagonal_exp_unitary (fun i ↦ t (cyclicSuccessorEquiv N i))).1
  have hp' : ‖-p‖ = 1 := by rw [← hp, Complex.norm_exp_ofReal_mul_I]
  have hg : B * U = W * B' := by
    apply Matrix.ext
    intro i j
    let z : ℂ := if i.val + 1 = N then -p else 1
    have hz : ‖z‖ = 1 := by unfold z; split <;> simp only [hp', norm_one]
    have hphase : z * w i = w (cyclicSuccessorEquiv N i) *
        Complex.exp ((α : ℂ) * Complex.I) := pvbsRing_twist_phase α hp i
    have hq : (if i.val + 1 = N then -p * q else q) = z * q := by
      unfold z
      split <;> simp
    rw [show U = diagonal w from rfl, show W = diagonal _ from rfl,
      mul_diagonal, diagonal_mul]
    simp only [B, B', pvbsRingFactor, of_apply, hq, neg_neg, one_mul, ite_self, pvbsBondRow,
      norm_mul, hz, Complex.norm_exp_ofReal_mul_I, mul_one]
    have h1 : (if j = cyclicSuccessorEquiv N i then (1 : ℂ) else 0) * w j =
        w (cyclicSuccessorEquiv N i) * (if j = cyclicSuccessorEquiv N i then 1 else 0) := by
      split
      · rename_i he
        rw [he, mul_one, one_mul]
      · simp
    have h2 : (if j = i then z * q else 0) * w j = w (cyclicSuccessorEquiv N i) *
        (if j = i then q * Complex.exp ((α : ℂ) * Complex.I) else 0) := by
      split
      · subst j
        linear_combination q * hphase
      · simp
    rw [mul_assoc, sub_mul, h1, h2, ← mul_sub, mul_left_comm]
  calc
    _ = (Uᴴ * (Bᴴ * B) * U).charpoly := by
      rw [Matrix.charpoly_mul_comm (Uᴴ * _) U, ← Matrix.mul_assoc, hU, Matrix.one_mul]
    _ = _ := by
      rw [← Matrix.mul_assoc, ← conjTranspose_mul, Matrix.mul_assoc, hg, conjTranspose_mul,
        ← Matrix.mul_assoc, Matrix.mul_assoc B'ᴴ, hW, Matrix.mul_one]

end MPSTensor
