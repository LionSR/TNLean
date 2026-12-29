/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.Basic
public import TNLean.MPS.FundamentalTheorem.Refinement.SectorCoordinates
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Channel.FixedPoint.DirectSum.DirectSumBlockRetraction
import QICLean.Channel.KrausMap.KrausCPTP

/-!
# The recurrent part of a channel projection

A trace-preserving completely positive projection onto a direct sum of
density blocks has little freedom on the supporting corner. It discards
the noisy coordinates by noiseless trace and annihilates the coherences
between that corner and its orthogonal complement.

The key equality is local. If the projection fixes both a positive
semidefinite matrix and its product with a logical observable, its adjoint
fixes that observable on the support of the matrix. This avoids imposing
a faithful state in the ambient space for the application to the converse
of arXiv:1708.00029, Theorem 4.1, lines 812--818.
-/

@[expose] public section

noncomputable section

open Matrix Finset
open scoped ComplexOrder

namespace MPSTensor.SectorTransport

variable {D : ℕ} {P : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)}

/-- A channel fixing both \(ρ\) and \(Aρ\) fixes \(A\) in the Heisenberg
picture on the support of \(ρ\). This holds for singular \(ρ\) as well. -/
theorem traceAdjointMap_mul_eq_of_fixed (hP : IsChannel P)
    {ρ A : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosSemidef) (hfix : P ρ = ρ)
    (hA : P (A * ρ) = A * ρ) : traceAdjointMap P A * ρ = A * ρ := by
  have hA' : P (ρ * Aᴴ) = ρ * Aᴴ := by
    simpa only [← hP.pos.map_conjTranspose, conjTranspose_mul, hρ.isHermitian.eq] using
      congrArg Matrix.conjTranspose hA
  let B := traceAdjointMap P A
  have hgap := hP.cp.traceAdjointMap.kadison_schwarz_of_map_one_eq_one hP.traceAdjointMap_one A
  have h₁ : (traceAdjointMap P (Aᴴ * A) * ρ).trace = (Aᴴ * A * ρ).trace := by
    rw [trace_traceAdjointMap_mul, hfix]
  have h₂ : (Bᴴ * A * ρ).trace = (Aᴴ * A * ρ).trace := by
    unfold B
    rw [← hP.cp.traceAdjointMap.isPositiveMap.map_conjTranspose, Matrix.mul_assoc,
      trace_traceAdjointMap_mul,
      hA, Matrix.mul_assoc]
  have h₃ : (Aᴴ * B * ρ).trace = (Aᴴ * A * ρ).trace := by
    unfold B
    rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, trace_traceAdjointMap_mul, hA',
      ← Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  have hz : ((B - A)ᴴ * (B - A) * ρ).trace = 0 := by
    apply le_antisymm _ ((posSemidef_conjTranspose_mul_self _).trace_mul_nonneg hρ)
    have hle : 0 ≤ ((traceAdjointMap P (Aᴴ * A) - Bᴴ * B) * ρ).trace :=
      hgap.trace_mul_nonneg hρ
    rw [Matrix.sub_mul, trace_sub, h₁, sub_nonneg] at hle
    simp only [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, trace_sub, h₂, h₃]
    simpa using sub_nonpos.mpr hle
  have hzero := (posSemidef_conjTranspose_mul_self _).mul_eq_zero_of_trace_mul_eq_zero hρ hz
  rw [← sub_eq_zero, ← Matrix.sub_mul]
  apply Matrix.conjTranspose_mul_self_eq_zero.mp
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (B - A), hzero, Matrix.mul_zero]

variable {κ : Type} [Fintype κ] {m d : κ → ℕ}
  {W : Matrix (Fin D) ((i : κ) × (Fin (m i) × Fin (d i))) ℂ}
  {w : ∀ i, Fin (m i) → ℝ}

/-- Partial traces over the noisy factors. The orthogonal complement of the
sectors is ignored. -/
def noiseless (W : Matrix (Fin D) ((i : κ) × (Fin (m i) × Fin (d i))) ℂ)
    (Y : Matrix (Fin D) (Fin D) ℂ) (i : κ) : Matrix (Fin (d i)) (Fin (d i)) ℂ :=
  ∑ a, read W Y i a

private theorem trace_noiseless_mul (Y : Matrix (Fin D) (Fin D) ℂ)
    (X : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    ∑ i, (noiseless W Y i * X i).trace =
      (Y * assemble W (fun i _ ↦ X i)).trace := by
  simp only [noiseless, Matrix.sum_mul, trace_sum, sum_trace_read_mul]

private theorem embed_one_posSemidef (hw : ∀ i a, 0 < w i a) :
    (embed W w 1).PosSemidef := by
  refine Matrix.posSemidef_sum _ fun i _ ↦ Matrix.posSemidef_sum _ fun a _ ↦ ?_
  have h : 0 ≤ (w i a : ℂ) := by exact_mod_cast (hw i a).le
  exact (Matrix.PosSemidef.one.smul h).mul_mul_conjTranspose_same _

variable [DecidableEq κ]

/-- Tracing out each noisy register recovers the logical data. -/
theorem noiseless_embed (hW : W.IsIsometry) (hw₁ : ∀ i, ∑ a, w i a = 1)
    (X : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) : noiseless W (embed W w X) = X := by
  funext i
  simp only [noiseless, embed, read_assemble hW, ← Finset.sum_smul, ← Complex.ofReal_sum,
    hw₁, Complex.ofReal_one, one_smul]

private theorem traceAdjointMap_mul_sectorProj (hP : IsChannel P) (hW : W.IsIsometry)
    (hw : ∀ i a, 0 < w i a) (hfix : ∀ X, P (embed W w X) = embed W w X)
    (X : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    traceAdjointMap P (assemble W fun i _ ↦ X i) * sectorProj W =
      assemble W fun i _ ↦ X i := by
  let A := assemble W fun i _ ↦ X i
  let C := assemble W fun i a ↦ (w i a : ℂ)⁻¹ • (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ)
  have hA : A * embed W w 1 = embed W w X := by
    simp only [A, embed, assemble_mul hW, Pi.one_apply, Matrix.mul_smul, Matrix.mul_one]
  have hC : embed W w 1 * C = sectorProj W := by
    have hn (i a) : (w i a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw i a).ne'
    simp only [embed, C, sectorProj, assemble_mul hW, Pi.one_apply, Matrix.smul_mul,
      Matrix.one_mul, smul_smul, mul_inv_cancel₀ (hn _ _), one_smul]
  have h := traceAdjointMap_mul_eq_of_fixed hP (embed_one_posSemidef hw) (hfix 1)
    (A := A) (by rw [hA, hfix])
  rw [← hC, ← Matrix.mul_assoc, h, Matrix.mul_assoc, hC]
  simp only [A, sectorProj, assemble_mul hW, Matrix.mul_one]

/-- On the recurrent input the projection resets the noisy factors. -/
theorem projection_sectorProj_mul (hP : IsChannel P) (hW : W.IsIsometry)
    (hw : ∀ i a, 0 < w i a) (hw₁ : ∀ i, ∑ a, w i a = 1)
    (hfix : ∀ X, P (embed W w X) = embed W w X)
    (hran : ∀ Y, ∃ X, P Y = embed W w X) (Y : Matrix (Fin D) (Fin D) ℂ) :
    P (sectorProj W * Y) = embed W w (noiseless W Y) := by
  obtain ⟨X, hX⟩ := hran (sectorProj W * Y)
  have heq : noiseless W (P (sectorProj W * Y)) = noiseless W Y := by
    apply Matrix.eq_of_sum_trace_mul_eq
    intro Z
    rw [trace_noiseless_mul, trace_noiseless_mul, trace_mul_comm, ← trace_traceAdjointMap_mul,
      ← Matrix.mul_assoc, traceAdjointMap_mul_sectorProj hP hW hw hfix, trace_mul_comm]
  rw [hX, noiseless_embed hW hw₁] at heq
  rw [hX, heq]

/-- The projection discards all coherences between the recurrent subspace
and its orthogonal complement. Only the complement allows a free choice. -/
theorem projection_split (hP : IsChannel P) (hW : W.IsIsometry)
    (hw : ∀ i a, 0 < w i a) (hw₁ : ∀ i, ∑ a, w i a = 1)
    (hfix : ∀ X, P (embed W w X) = embed W w X)
    (hran : ∀ Y, ∃ X, P Y = embed W w X) (Y : Matrix (Fin D) (Fin D) ℂ) :
    P Y = embed W w (noiseless W Y) + P ((1 - sectorProj W) * Y * (1 - sectorProj W)) := by
  have h := projection_sectorProj_mul hP hW hw hw₁ hfix hran
  have off (Z : Matrix (Fin D) (Fin D) ℂ) : P (sectorProj W * (Z * (1 - sectorProj W))) = 0 := by
    have hz : noiseless W (Z * (1 - sectorProj W)) = 0 := by
      funext i
      simp only [noiseless, read, Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul,
        sectorProj_mul_slice hW, sub_self, Matrix.mul_zero, sum_const_zero, Pi.zero_apply]
    rw [h, hz]
    simp [embed, assemble]
  have off' : P ((1 - sectorProj W) * Y * sectorProj W) = 0 := by
    simpa only [← hP.pos.map_conjTranspose, conjTranspose_mul, conjTranspose_sub,
      sectorProj_hermitian, conjTranspose_one, conjTranspose_conjTranspose, conjTranspose_zero]
      using congrArg Matrix.conjTranspose (off Yᴴ)
  rw [Matrix.mul_sub, Matrix.mul_one, map_sub, off', sub_zero, Matrix.sub_mul, Matrix.one_mul,
    map_sub, h, add_sub_cancel]

end MPSTensor.SectorTransport
