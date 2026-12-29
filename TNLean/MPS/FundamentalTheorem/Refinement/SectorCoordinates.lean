/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Unitary.MatrixUnitaryBetween
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Coordinates for the noisy and noiseless parts of a sector

Choose an orthonormal basis of each noisy factor. The columns of an isometry
indexed by a sector and a noisy basis vector then embed one copy of the
noiseless factor into the virtual space. The two operations below compress
to one such copy and assemble a block diagonal matrix from all of them.

These coordinates let us implement the sparse classical transports by Kraus
operators while transmitting an arbitrary quantum state within each sector.
The application is the converse of arXiv:1708.00029, Theorem 4.1, lines 812--818.
-/

@[expose] public section

noncomputable section

open Matrix

namespace MPSTensor.SectorTransport

variable {κ : Type} {D : ℕ} {m d : κ → ℕ}

/-- The columns associated with one basis vector of a noisy factor. -/
def slice (W : Matrix (Fin D) ((i : κ) × (Fin (m i) × Fin (d i))) ℂ)
    (i : κ) (a : Fin (m i)) : Matrix (Fin D) (Fin (d i)) ℂ :=
  W.submatrix id fun x ↦ ⟨i, a, x⟩

variable (W : Matrix (Fin D) ((i : κ) × (Fin (m i) × Fin (d i))) ℂ)

/-- Compression to one copy of the noiseless factor. -/
def read (Y : Matrix (Fin D) (Fin D) ℂ) (i : κ) (a : Fin (m i)) :
    Matrix (Fin (d i)) (Fin (d i)) ℂ :=
  (slice W i a)ᴴ * Y * slice W i a

variable {W}

/-- Each copy of the noiseless factor embeds isometrically. -/
theorem slice_isIsometry [DecidableEq κ] (hW : W.IsIsometry) (i : κ) (a : Fin (m i)) :
    (slice W i a).IsIsometry := by
  unfold IsIsometry at *
  ext x y
  change (Wᴴ * W) ⟨i, a, x⟩ ⟨i, a, y⟩ = _
  simp [hW, Matrix.one_apply]

/-- Different sectors have orthogonal images. -/
theorem slice_orthogonal [DecidableEq κ] (hW : W.IsIsometry) {i j : κ} (hij : i ≠ j)
    (a : Fin (m i)) (b : Fin (m j)) : (slice W i a)ᴴ * slice W j b = 0 := by
  unfold IsIsometry at hW
  ext x y
  change (Wᴴ * W) ⟨i, a, x⟩ ⟨j, b, y⟩ = _
  simp [hW, hij]

/-- Distinct noisy labels in one sector have orthogonal images. -/
theorem slice_orthogonal_of_ne [DecidableEq κ] (hW : W.IsIsometry)
    {i : κ} {a b : Fin (m i)} (hab : a ≠ b) :
    (slice W i a)ᴴ * slice W i b = 0 := by
  unfold IsIsometry at hW
  ext x y
  change (Wᴴ * W) ⟨i, a, x⟩ ⟨i, b, y⟩ = _
  simp [hW, hab]

variable (W) [Fintype κ]

/-- Assemble the diagonal blocks in the chosen coordinates. -/
def assemble (X : ∀ i, Fin (m i) → Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    Matrix (Fin D) (Fin D) ℂ :=
  ∑ i, ∑ a, slice W i a * X i a * (slice W i a)ᴴ

/-- Put back the prescribed noisy state in every sector. -/
def embed (w : ∀ i, Fin (m i) → ℝ) (X : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    Matrix (Fin D) (Fin D) ℂ :=
  assemble W fun i a ↦ (w i a : ℂ) • X i

variable {W}

/-- Restricting an assembled block matrix to a slice selects that block. -/
theorem assemble_mul_slice [DecidableEq κ] (hW : W.IsIsometry)
    (X : ∀ i, Fin (m i) → Matrix (Fin (d i)) (Fin (d i)) ℂ) (i : κ) (a : Fin (m i)) :
    assemble W X * slice W i a = slice W i a * X i a := by
  have h : (slice W i a)ᴴ * slice W i a = 1 := slice_isIsometry hW i a
  simp only [assemble, Matrix.sum_mul, Matrix.mul_assoc]
  rw [Finset.sum_eq_single i, Finset.sum_eq_single a]
  · rw [h, Matrix.mul_one]
  · intro b _ hb
    rw [slice_orthogonal_of_ne hW hb]
    simp
  · simp
  · intro j _ hj
    exact Finset.sum_eq_zero fun b _ ↦ by
      rw [slice_orthogonal hW hj]
      simp
  · simp

/-- Reading all diagonal blocks recovers the data used in assembly. -/
theorem read_assemble [DecidableEq κ] (hW : W.IsIsometry)
    (X : ∀ i, Fin (m i) → Matrix (Fin (d i)) (Fin (d i)) ℂ) (i : κ) (a : Fin (m i)) :
    read W (assemble W X) i a = X i a := by
  have h : (slice W i a)ᴴ * slice W i a = 1 := slice_isIsometry hW i a
  rw [read, Matrix.mul_assoc, assemble_mul_slice hW, ← Matrix.mul_assoc, h, Matrix.one_mul]

/-- Products of block diagonal matrices multiply their blocks pointwise. -/
theorem assemble_mul [DecidableEq κ] (hW : W.IsIsometry)
    (X Y : ∀ i, Fin (m i) → Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    assemble W X * assemble W Y = assemble W fun i a ↦ X i a * Y i a := by
  conv_lhs => rhs; unfold assemble
  simp only [Matrix.mul_sum, ← Matrix.mul_assoc, assemble_mul_slice hW]
  simp only [assemble, Matrix.mul_assoc]

/-- Taking adjoints commutes with assembling the diagonal blocks. -/
theorem assemble_conjTranspose (X : ∀ i, Fin (m i) → Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    (assemble W X)ᴴ = assemble W fun i a ↦ (X i a)ᴴ := by
  simp only [assemble, conjTranspose_sum, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_assoc]

/-- Orthogonal projection onto all sectors, including their noisy coordinates. -/
def sectorProj (W : Matrix (Fin D) ((i : κ) × (Fin (m i) × Fin (d i))) ℂ) :
    Matrix (Fin D) (Fin D) ℂ :=
  assemble W fun _ _ ↦ 1

/-- The sum of the slice projections is Hermitian. -/
theorem sectorProj_hermitian : (sectorProj W)ᴴ = sectorProj W := by
  simp only [sectorProj, assemble_conjTranspose, conjTranspose_one]

/-- Orthogonality of the slices makes their sum a projection. -/
theorem sectorProj_sq [DecidableEq κ] (hW : W.IsIsometry) :
    sectorProj W * sectorProj W = sectorProj W := by
  simp only [sectorProj, assemble_mul hW, Matrix.one_mul]

/-- Each slice is supported on the sector projection. -/
theorem sectorProj_mul_slice [DecidableEq κ] (hW : W.IsIsometry) (i : κ) (a : Fin (m i)) :
    sectorProj W * slice W i a = slice W i a := by
  rw [sectorProj, assemble_mul_slice hW, Matrix.mul_one]

/-- The adjoint of a slice vanishes on the complementary input. -/
theorem conjTranspose_slice_mul_sectorProj [DecidableEq κ] (hW : W.IsIsometry) (i : κ)
    (a : Fin (m i)) : (slice W i a)ᴴ * sectorProj W = (slice W i a)ᴴ := by
  simpa only [conjTranspose_mul, sectorProj_hermitian] using
    congrArg Matrix.conjTranspose (sectorProj_mul_slice hW i a)

/-- The sector projection fixes every assembled output. -/
theorem sectorProj_mul_assemble [DecidableEq κ] (hW : W.IsIsometry)
    (X : ∀ i, Fin (m i) → Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    sectorProj W * assemble W X = assemble W X := by
  simp only [sectorProj, assemble_mul hW, Matrix.one_mul]

/-- Traces against an assembled observable depend only on diagonal blocks. -/
theorem sum_trace_read_mul (Y : Matrix (Fin D) (Fin D) ℂ)
    (X : ∀ i, Fin (m i) → Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    ∑ i, ∑ a, (read W Y i a * X i a).trace = (Y * assemble W X).trace := by
  simp only [assemble, Matrix.mul_sum, trace_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [read, Matrix.mul_assoc]
  rw [trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- Supported outputs with equal diagonal blocks have equal trace. -/
theorem trace_eq_of_read_eq {Y Z : Matrix (Fin D) (Fin D) ℂ}
    (hY : sectorProj W * Y = Y) (hZ : sectorProj W * Z = Z)
    (h : read W Y = read W Z) : Y.trace = Z.trace := by
  have he (X : Matrix (Fin D) (Fin D) ℂ) (hX : sectorProj W * X = X) :
      ∑ i, ∑ a, (read W X i a).trace = X.trace := by
    have heq := sum_trace_read_mul (W := W) X (fun _ _ ↦ 1)
    simp only [Matrix.mul_one] at heq
    exact heq.trans ((trace_mul_comm X (sectorProj W)).trans (congrArg Matrix.trace hX))
  rw [← he _ hY, ← he _ hZ, h]

end MPSTensor.SectorTransport
