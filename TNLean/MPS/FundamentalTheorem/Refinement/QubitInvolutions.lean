/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.QubitPencil
public import TNLean.MPS.FundamentalTheorem.Refinement.InvolutionMixture
import QICLean.Channel.KrausMap.KrausMap
import QICLean.Channel.KrausMap.KrausRepresentation
import QICLean.Channel.KrausMap.SingleKrausPositivity
import QICLean.Channel.Irreducible.AdjointFamily
import QICLean.Channel.Peripheral.Irreducible.AbstractEigenvectors
import Mathlib.Tactic.Linarith

/-!
# From a traceless Kraus pencil to two involutions

For two anticommuting letters, each Gram matrix is fixed by the
unital adjoint. Irreducibility makes these Gram matrices scalar.
Normalizing the letters gives unitaries whose conjugation channels
commute and square to the identity.
-/

@[expose] public section

open Matrix Channel
open scoped ComplexOrder

namespace MPSTensor.LayerCut

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ
local notation "End" => Module.End ℂ Mat

private theorem scalar_gram {X Y : Mat} (hi : IsIrreducibleMap (Kraus.mapLM ![X, Y]))
    (hp : Xᴴ * X + Yᴴ * Y = 1) (ha : X * Y = -(Y * X)) :
    ∃ c : ℂ, Xᴴ * X = c • (1 : Mat) := by
  let K := ![X, Y]
  let T := Kraus.mapLM (fun i ↦ (K i)ᴴ)
  have h₁ : T 1 = 1 := by simp [T, K, Fin.sum_univ_two, hp]
  have he : Yᴴ * (Xᴴ * X) * Y = Xᴴ * (Yᴴ * Y) * X := by
    calc
      _ = (X * Y)ᴴ * (X * Y) := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [ha]; simp only [Matrix.conjTranspose_neg, Matrix.neg_mul,
        Matrix.mul_neg, neg_neg, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  apply SchwarzMap.fixed_eq_scalar_of_irreducible_unital T (Kraus.isPositiveMap_mapLM _)
    h₁ (Kraus.isIrreducibleMap_mapLM_conjTranspose K hi)
  simp only [T, K, Kraus.mapLM_apply, Kraus.map_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.conjTranspose_conjTranspose, he]
  rw [← Matrix.add_mul, ← Matrix.mul_add, hp, Matrix.mul_one]

private theorem positive_weight {X : Mat} (hx : X ≠ 0) {c : ℂ}
    (he : Xᴴ * X = c • (1 : Mat)) : ∃ r : ℝ, 0 < r ∧ c = r := by
  have h₀ := (Matrix.posSemidef_conjTranspose_mul_self X).diag_nonneg (i := 0)
  rw [he, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h₀
  obtain ⟨hp, hi⟩ := Complex.nonneg_iff.mp h₀
  have hc : c = (c.re : ℂ) := Complex.ext rfl hi.symm
  refine ⟨c.re, lt_of_le_of_ne hp ?_, hc⟩
  intro hh
  apply hx
  rw [← Matrix.conjTranspose_mul_self_eq_zero, he, hc, ← hh, Complex.ofReal_zero, zero_smul]

private theorem normalize_letter {X : Mat} (ht : X.trace = 0) {r : ℝ} (hr : 0 < r)
    (he : Xᴴ * X = (r : ℂ) • (1 : Mat)) :
    ∃ (A : End) (a : ℂ), IsChannel A ∧ A * A = 1 ∧
      A = a • singleKrausMap X ∧ (r : ℂ) • A = singleKrausMap X := by
  let s := ((Real.sqrt r : ℂ))⁻¹
  let U := s • X
  have hr' : (r : ℂ) * (s * s) = 1 := by
    unfold s
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hr.le,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne')]
  have hs : star s = s := by simp [s]
  have hu : Uᴴ * U = 1 := by
    unfold U
    rw [Matrix.conjTranspose_smul, hs, Matrix.smul_mul, Matrix.mul_smul, he, smul_smul,
      smul_smul, mul_comm, hr', one_smul]
  have ha : singleKrausMap U = (s * s) • singleKrausMap X := by
    ext Z : 1
    simp only [U, LinearMap.smul_apply, singleKrausMap_apply, Matrix.conjTranspose_smul, hs,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  refine ⟨_, _, singleKrausMap_isChannel U hu, ?_, ha, ?_⟩
  · rw [Module.End.mul_eq_comp, singleKrausMap_comp]
    have hc (Z : Mat) : U * U * Z = Z * (U * U) := by
      have htr : U.trace = 0 := by rw [show U = _ from rfl, Matrix.trace_smul, ht, smul_zero]
      rw [← pow_two U, square_two, htr, zero_smul, zero_sub, Matrix.neg_mul,
        Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    have hv := mul_eq_one_comm.mp hu
    ext Z : 1
    rw [singleKrausMap_apply, hc, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U Uᴴ, hv, Matrix.one_mul, Matrix.mul_one]
    rfl
  · rw [ha, smul_smul, hr', one_smul]

private theorem commute_letters {X Y : Mat} (ha : X * Y = -(Y * X)) :
    singleKrausMap X * singleKrausMap Y = singleKrausMap Y * singleKrausMap X := by
  rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, singleKrausMap_comp, singleKrausMap_comp, ha]
  ext Z : 1
  simp

/-- An irreducible rank-two channel on a two-dimensional system
with traceless Kraus operators is a mixture of commuting involutions. -/
theorem isInvolutionMixture_of_traceless {α : Type*} [Fintype α] {K : α → Mat}
    (hK : IsChannel (Kraus.mapLM K)) (hi : Kraus.IsIrreducibleFamily K)
    (hr : choiRank (Kraus.mapLM K) = 2) (ht : ∀ i, (K i).trace = 0) :
    IsInvolutionMixture (Kraus.mapLM K) := by
  obtain ⟨X, Y, hx, htX, htY, ha, he⟩ := exists_anticommuting_letters hK hi hr ht
  have hI := Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily K hi
  rw [← he] at hK hr hI ⊢
  have hy : Y ≠ 0 := by
    intro h0
    have hle : choiRank (Kraus.mapLM ![X, Y]) ≤ 1 :=
      choiRank_le_of_hasKrausCard ⟨fun _ : Fin 1 ↦ X, fun Z ↦ by simp [h0, Fin.sum_univ_two]⟩
    exact absurd (hr ▸ hle : 2 ≤ 1) (by decide)
  have hp : Xᴴ * X + Yᴴ * Y = 1 := by
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using
      kraus_sum_conjTranspose_mul_of_tp ![X, Y] _ (fun _ ↦ rfl) hK.tp
  obtain ⟨c, hc⟩ := scalar_gram hI hp ha
  obtain ⟨r, hpos, rfl⟩ := positive_weight hx.ne_zero hc
  have hd : Yᴴ * Y = ((1 - r : ℝ) : ℂ) • (1 : Mat) := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, ← hc]
    exact eq_sub_of_add_eq' hp
  have hm := (positive_weight hy hd)
  obtain ⟨s, hs, hsr⟩ := hm
  obtain rfl := Complex.ofReal_injective hsr
  obtain ⟨A, a, hA, hA₂, hax, hxA⟩ := normalize_letter htX hpos hc
  obtain ⟨B, b, hB, hB₂, hby, hyB⟩ := normalize_letter htY hs hd
  refine ⟨A, B, 2 * r - 1, hA, hB, hA₂, hB₂, ?_, ⟨by linarith, by linarith⟩, ?_⟩
  · rw [hax, hby, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, commute_letters ha, smul_comm]
  · rw [mixture, show (1 + (2 * r - 1)) / 2 = r by ring,
      show (1 - (2 * r - 1)) / 2 = 1 - r by ring, hxA, hyB]
    ext Z : 1
    simp [Fin.sum_univ_two]

end MPSTensor.LayerCut
