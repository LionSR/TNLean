/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.Peripheral.Asymptotic.CycleStructure
public import TNLean.MPS.FundamentalTheorem.Refinement.SectorCoordinates
import QICLean.Channel.KrausMap.KrausCPTP

/-!
# Choosing noisy coordinates for peripheral dynamics

Diagonalizing the faithful state on each noisy factor gives a family of
positive classical distributions. The noiseless factors still undergo exactly
the same unitary maps and permutation of sectors. We use the cycle structure
of Wolf and Pérez-García (arXiv:1005.4545) in the density-block form of
Wolf's Theorem 6.16.

This coordinate choice is for the converse of arXiv:1708.00029, Theorem 4.1,
lines 812--818.
-/

@[expose] public section

noncomputable section

open Matrix Finset
open scoped Kronecker ComplexOrder

namespace MPSTensor.SectorTransport

variable {κ : Type} [Fintype κ] [DecidableEq κ] {D : ℕ} {m d : κ → ℕ}
  {W : Matrix (Fin D) ((i : κ) × (Fin (m i) × Fin (d i))) ℂ}

private theorem densityBlockMap_diagonal (w : ∀ i, Fin (m i) → ℝ)
    (X : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    densityBlockMap W (fun i ↦ diagonal fun a ↦ (w i a : ℂ)) X = embed W w X := by
  let B (i) := (diagonal fun a ↦ (w i a : ℂ)) ⊗ₖ X i
  have h (y i a x) : (W * blockDiagonal' B) y ⟨i, a, x⟩ =
      (slice W i a * ((w i a : ℂ) • X i)) y x := by
    rw [Matrix.mul_apply, Fintype.sum_sigma, sum_eq_single i,
      Fintype.sum_prod_type, sum_eq_single a]
    · simp only [blockDiagonal'_apply_eq, B, kroneckerMap_apply, diagonal_apply_eq,
        Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, slice, submatrix_apply, id_eq]
    · intro b _ hb
      simp [B, diagonal_apply_ne _ hb]
    · simp
    · intro j _ hj
      exact sum_eq_zero fun z _ ↦ by rw [blockDiagonal'_apply_ne _ _ _ hj, mul_zero]
    · simp
  rw [densityBlockMap_apply]
  change W * blockDiagonal' B * Wᴴ = _
  ext y z
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  simp only [Fintype.sum_prod_type, h, embed, assemble, Matrix.sum_apply]
  rfl

private theorem change_noisy_basis
    {σ : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℂ}
    (hW : W.IsIsometry) (hσ : ∀ i, (σ i).PosDef) (hσ₁ : ∀ i, (σ i).trace = 1) :
    ∃ (V : Matrix (Fin D) ((i : κ) × (Fin (m i) × Fin (d i))) ℂ)
      (w : ∀ i, Fin (m i) → ℝ),
      V.IsIsometry ∧ (∀ i a, 0 < w i a) ∧ (∀ i, ∑ a, w i a = 1) ∧
      ∀ X, densityBlockMap W σ X = embed V w X := by
  let Z (i) := (hσ i).isHermitian.eigenvectorUnitary.val
  let w (i) := (hσ i).isHermitian.eigenvalues
  let B (i) := Z i ⊗ₖ (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ)
  have hB (i) : (B i).IsIsometry :=
    IsIsometry.kronecker _ _
      (isUnitaryBetween_coe_unitaryGroup (hσ i).isHermitian.eigenvectorUnitary).1
      (by simp [IsIsometry])
  have he (i) : σ i = Z i * (diagonal fun a ↦ (w i a : ℂ)) * (Z i)ᴴ := by
    conv_lhs => rw [(hσ i).isHermitian.spectral_theorem]
    rfl
  refine ⟨W * blockDiagonal' B, w, IsIsometry.mul _ _ hW ?_,
    fun i a ↦ (hσ i).eigenvalues_pos a, fun i ↦ ?_, fun X ↦ ?_⟩
  · have hb (i) : (B i)ᴴ * B i = 1 := hB i
    unfold IsIsometry
    rw [blockDiagonal'_conjTranspose, ← blockDiagonal'_mul]
    simp only [hb]
    exact blockDiagonal'_one
  · have ht := hσ₁ i
    rw [(hσ i).isHermitian.trace_eq_sum_eigenvalues] at ht
    change ∑ a, (w i a : ℂ) = 1 at ht
    rw [← Complex.ofReal_sum] at ht
    exact_mod_cast ht
  · rw [← densityBlockMap_diagonal, densityBlockMap_apply, densityBlockMap_apply,
      conjTranspose_mul, blockDiagonal'_conjTranspose]
    have hBX (i) :
        B i * ((diagonal fun a ↦ (w i a : ℂ)) ⊗ₖ X i) * (B i)ᴴ = σ i ⊗ₖ X i := by
      rw [he i]
      simp only [B, conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one,
        Matrix.one_mul, Matrix.mul_one]
    conv_rhs =>
      rw [Matrix.mul_assoc W (blockDiagonal' B), ← blockDiagonal'_mul, ← Matrix.mul_assoc,
        Matrix.mul_assoc W, ← blockDiagonal'_mul]
    simp only [hBX]

private theorem reindex_unitary {a b : ℕ} (h : a = b) (V : unitaryGroup (Fin b) ℂ) :
    ∃ U : Matrix (Fin b) (Fin a) ℂ, U.IsUnitaryBetween ∧
      ∀ X : Matrix (Fin a) (Fin a) ℂ,
        V.val * reindex (finCongr h) (finCongr h) X * V.valᴴ = U * X * Uᴴ := by
  subst a
  exact ⟨V.val, isUnitaryBetween_coe_unitaryGroup V, fun _ ↦ rfl⟩

/-- Put the noisy factors of the peripheral space in diagonal form while
keeping the noiseless conjugations as rectangular unitaries. -/
theorem exists_peripheral_coordinates
    {F : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)} (hF : IsChannel F) :
    ∃ (K : ℕ) (d m : Fin K → ℕ)
      (V : Matrix (Fin D) ((i : Fin K) × (Fin (m i) × Fin (d i))) ℂ)
      (w : ∀ i, Fin (m i) → ℝ) (π : Equiv.Perm (Fin K))
      (U : ∀ i, Matrix (Fin (d i)) (Fin (d (π i))) ℂ),
      V.IsIsometry ∧ (∀ i, 0 < d i) ∧ (∀ i, 0 < m i) ∧
      (∀ i a, 0 < w i a) ∧ (∀ i, ∑ a, w i a = 1) ∧ (∀ i, (U i).IsUnitaryBetween) ∧
      (∀ Y, Y ∈ F.peripheralSubspace ↔ ∃ X, Y = embed V w X) ∧
      ∀ X, F (embed V w X) = embed V w fun i ↦ U i * X (π i) * (U i)ᴴ := by
  obtain ⟨K, d, m, W, σ, π, hπ, Z, hW, hd, hm, hσ, hσ₁, hmem, hact⟩ :=
    hF.pos.exists_peripheralSubspace_densityBlocks hF.tp (fun X ↦ by
      simpa only [hF.cp.traceAdjointMap.isPositiveMap.map_conjTranspose] using
        hF.cp.traceAdjointMap.kadison_schwarz_of_map_one_eq_one hF.traceAdjointMap_one X)
  obtain ⟨V, w, hV, hw, hw₁, he⟩ := change_noisy_basis (W := W) hW hσ hσ₁
  choose U hU hZ using fun i ↦ reindex_unitary (hπ i) (Z i)
  refine ⟨K, d, m, V, w, π, U, hV, hd, hm, hw, hw₁, hU, fun Y ↦ ?_, fun X ↦ ?_⟩
  · simp only [hmem, he]
  · rw [← he, hact, he]
    simp only [hZ]

end MPSTensor.SectorTransport

/-!
## Recovering one logical sector from any future time

Any one noisy slice with nonzero probability contains the logical state.
The inverse unitary along the sector's path therefore recovers that state
by a single rectangular filter, at every future time. The filter need only
be used for a rank comparison and need not preserve the trace.
-/

open Matrix Finset

namespace MPSTensor.SectorTransport

variable {κ : Type} {D : ℕ} {m d : κ → ℕ}
  {W : Matrix (Fin D) ((i : κ) × (Fin (m i) × Fin (d i))) ℂ}
  {π : κ → κ} {U : ∀ i, Matrix (Fin (d i)) (Fin (d (π i))) ℂ}
  {w : ∀ i, Fin (m i) → ℝ}

/-- Ordered unitary transport from the input to the output sector. -/
def pathProduct (π : κ → κ) (U : ∀ i, Matrix (Fin (d i)) (Fin (d (π i))) ℂ) :
    (n : ℕ) → (i : κ) → Matrix (Fin (d i)) (Fin (d (π^[n] i))) ℂ
  | 0, i => (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ)
  | n + 1, i => pathProduct π U n i * U (π^[n] i)

/-- The product of the logical transports along a path is unitary. -/
theorem isUnitaryBetween_pathProduct (hU : ∀ i, (U i).IsUnitaryBetween) (p : ℕ) (i : κ) :
    (pathProduct π U p i).IsUnitaryBetween := by
  induction p with
  | zero =>
    change (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ).IsUnitaryBetween
    simp [IsUnitaryBetween, IsIsometry, IsCoisometry]
  | succ p ih => exact IsUnitaryBetween.mul _ _ ih (hU (π^[p] i))

variable [Fintype κ] {F : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)}

/-- Iteration composes the sector permutation and logical unitaries. -/
theorem pow_embed (hact : ∀ X, F (embed W w X) = embed W w fun i ↦ U i * X (π i) * (U i)ᴴ)
    (n : ℕ) (X : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    (F ^ n) (embed W w X) = embed W w fun i ↦
      pathProduct π U n i * X (π^[n] i) * (pathProduct π U n i)ᴴ := by
  induction n generalizing X with
  | zero =>
    change embed W w X = embed W w fun i ↦
      (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ) * X i * (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ)ᴴ
    simp
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, hact, ih]
    congr 1
    funext i
    change _ = pathProduct π U n i * U (π^[n] i) * X (π (π^[n] i)) *
      (pathProduct π U n i * U (π^[n] i))ᴴ
    simp only [conjTranspose_mul, Matrix.mul_assoc]

variable [DecidableEq κ]

private theorem extract_slice (hW : W.IsIsometry) (hw : ∀ i b, 0 < w i b)
    (i : κ) (a : Fin (m i)) :
    ∃ L : Matrix (Fin (d i)) (Fin D) ℂ,
      ∀ X, L * embed W w X * Lᴴ = X i := by
  refine ⟨(Real.sqrt (w i a) : ℂ)⁻¹ • (slice W i a)ᴴ, fun X ↦ ?_⟩
  have hr : (slice W i a)ᴴ * embed W w X * slice W i a = (w i a : ℂ) • X i :=
    read_assemble hW _ _ _
  simp only [conjTranspose_smul, star_inv₀, Complex.star_def, Complex.conj_ofReal,
    conjTranspose_conjTranspose, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hr]
  rw [← mul_assoc, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (hw i a).le,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hw i a).ne'), one_smul]

/-- Follow the permutation back from a future output, recover one logical
state by selecting a single noisy slice, and undo its unitary transport. -/
theorem exists_sector_filter (hW : W.IsIsometry) (hm : ∀ i, 0 < m i)
    (hw : ∀ i a, 0 < w i a) (hπ : Function.Bijective π)
    (hU : ∀ i, (U i).IsUnitaryBetween)
    (hact : ∀ X, F (embed W w X) = embed W w fun i ↦ U i * X (π i) * (U i)ᴴ)
    (n : ℕ) (i : κ) :
    ∃ L : Matrix (Fin (d i)) (Fin D) ℂ, ∀ X, L * (F ^ n) (embed W w X) * Lᴴ = X i := by
  obtain ⟨j, rfl⟩ := (hπ.iterate n).2 i
  obtain ⟨L, hl⟩ := extract_slice hW hw j ⟨0, hm j⟩
  let T := pathProduct π U n j
  have ht : Tᴴ * T = 1 := (isUnitaryBetween_pathProduct hU n j).1
  refine ⟨Tᴴ * L, fun X ↦ ?_⟩
  rw [pow_embed hact, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
    Matrix.mul_assoc, ← Matrix.mul_assoc L, ← Matrix.mul_assoc _ Lᴴ, hl]
  change Tᴴ * (T * _ * Tᴴ * T) = _
  rw [Matrix.mul_assoc _ Tᴴ, ht, Matrix.mul_one, ← Matrix.mul_assoc, ht, Matrix.one_mul]

end MPSTensor.SectorTransport
