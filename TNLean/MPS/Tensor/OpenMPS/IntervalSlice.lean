/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.VaryingBond.OpenMPS
import TNLean.MPS.Tensor.OpenMPS.OpenMPSCutRank
import TNLean.MPS.Tensor.VaryingBond.OpenMPSRank

/-!
# Fixing the exterior coordinates of an MPS

Fixing the configuration outside a contiguous interval gives a vector whose
internal coefficient matrices are submatrices of the corresponding full-chain
coefficient matrices. Its cut ranks, and hence its MPS bond bound, cannot increase.
A nonzero scalar rescaling preserves the same bond bound.

Source: Schuch, Wolf, Verstraete, and Cirac, arXiv:0705.0292v2,
`paper_v2.tex`, lines 436–470. This supplies the bond-bound step when product
replacement separates a chain into consecutive blocks.
-/

@[expose] public section

open ManyBody (interval mem_interval)

noncomputable section
open ManyBody (cutMatrix)
namespace TNLean.MPS.AreaLaw

variable {T L q : ℕ}

/-- Replace one contiguous interval of a fixed full configuration. -/
def insertInterval (a : ℕ) (σ₀ : Fin T → Fin q) (x : Fin L → Fin q) : Fin T → Fin q :=
  fun i ↦ if h : a ≤ i.val ∧ i.val < a + L then x ⟨i.val - a, by omega⟩ else σ₀ i

/-- Fix every physical coordinate outside one interval. -/
def intervalSlice (ψ : EuclideanSpace ℂ (Fin T → Fin q)) (a : ℕ)
    (σ₀ : Fin T → Fin q) : EuclideanSpace ℂ (Fin L → Fin q) :=
  WithLp.toLp 2 fun x ↦ ψ (insertInterval a σ₀ x)

/-- Extend prefix coordinates by the fixed exterior configuration. -/
private def prefixMap (a j : ℕ) (hj : j ≤ L) (σ₀ : Fin T → Fin q)
    (x : (v : {v : Fin L // v ∈ interval L 0 j}) → Fin q) :
    (v : {v : Fin T // v ∈ interval T 0 (a + j)}) → Fin q :=
  fun v ↦ if ha : a ≤ v.val.val then
    x ⟨⟨v.val.val - a, by have := (mem_interval.mp v.property).2; omega⟩,
      mem_interval.mpr ⟨Nat.zero_le _,
        by dsimp only; have := (mem_interval.mp v.property).2; omega⟩⟩
  else σ₀ v.val

/-- Extend suffix coordinates by the fixed exterior configuration. -/
private def suffixMap (a j : ℕ) (σ₀ : Fin T → Fin q)
    (x : (v : {v : Fin L // v ∉ interval L 0 j}) → Fin q) :
    (v : {v : Fin T // v ∉ interval T 0 (a + j)}) → Fin q :=
  fun v ↦ if hb : v.val.val < a + L then
    x ⟨⟨v.val.val - a, by
        have := v.property; simp only [mem_interval, Nat.zero_le, true_and] at this; omega⟩,
      (by
        have := v.property
        simp only [mem_interval, Nat.zero_le, true_and] at this ⊢
        omega)⟩
  else σ₀ v.val

/-- An interval slice at a local cut is a submatrix at the corresponding full cut. -/
private theorem cutMatrix_intervalSlice (ψ : EuclideanSpace ℂ (Fin T → Fin q))
    (a j : ℕ) (hj : j ≤ L) (σ₀ : Fin T → Fin q) :
    cutMatrix (interval L 0 j) (intervalSlice (L := L) ψ a σ₀) =
      (cutMatrix (interval T 0 (a + j)) ψ).submatrix (prefixMap a j hj σ₀)
        (suffixMap a j σ₀) := by
  ext x y
  change ψ (insertInterval a σ₀
    ((ManyBody.cutEquiv (fun _ ↦ Fin q) (interval L 0 j)).symm (x, y))) =
      ψ ((ManyBody.cutEquiv (fun _ ↦ Fin q) (interval T 0 (a + j))).symm
        (prefixMap a j hj σ₀ x, suffixMap a j σ₀ y))
  apply congrArg ψ
  funext i
  by_cases hi : i.val < a + j
  · rw [ManyBody.cutEquiv_symm_apply_mem _ _ (mem_interval.mpr ⟨Nat.zero_le _, hi⟩)]
    by_cases ha : a ≤ i.val
    · have hb : i.val < a + L := lt_of_lt_of_le hi (Nat.add_le_add_left hj a)
      simp only [insertInterval,
        dite_eq_left (show a ≤ i.val ∧ i.val < a + L from ⟨ha, hb⟩),
        prefixMap, dite_eq_left ha]
      rw [ManyBody.cutEquiv_symm_apply_mem _ _
          (mem_interval.mpr ⟨Nat.zero_le _, by dsimp only; omega⟩)]
    · simp [insertInterval, prefixMap, ha]
  · rw [ManyBody.cutEquiv_symm_apply_not_mem _ _ (fun h ↦ hi (mem_interval.mp h).2)]
    by_cases hb : i.val < a + L
    · have ha : a ≤ i.val := by omega
      simp only [insertInterval,
        dite_eq_left (show a ≤ i.val ∧ i.val < a + L from ⟨ha, hb⟩),
        suffixMap, dite_eq_left hb]
      rw [ManyBody.cutEquiv_symm_apply_not_mem _ _
          (by simp only [mem_interval, Nat.zero_le, true_and]; omega)]
    · simp [insertInterval, suffixMap, hb]

/-- Fixing the coordinates outside an interval cannot increase its internal cut ranks. -/
theorem rank_cutMatrix_intervalSlice_le (ψ : EuclideanSpace ℂ (Fin T → Fin q))
    (a j : ℕ) (hj : j ≤ L) (σ₀ : Fin T → Fin q) :
    (cutMatrix (interval L 0 j) (intervalSlice (L := L) ψ a σ₀)).rank ≤
      (cutMatrix (interval T 0 (a + j)) ψ).rank := by
  rw [cutMatrix_intervalSlice ψ a j hj σ₀]
  exact Matrix.rank_submatrix_le_of_finite_width _ _ _

/-- The usual cut-rank bound for a full chain also bounds every interval slice. -/
theorem IsOpenMPS.intervalSlice {D : ℕ}
    {ψ : EuclideanSpace ℂ (Fin T → Fin q)}
    (hψ : IsOpenMPS T q D (fun x ↦ ψ x))
    (a : ℕ) (ha : a + L ≤ T) (σ₀ : Fin T → Fin q) :
    IsOpenMPS L q D (fun x ↦ intervalSlice (L := L) ψ a σ₀ x) := by
  apply isOpenMPS_of_internal_cutMatrix_rank_le
  intro j hj0 hjL
  exact (rank_cutMatrix_intervalSlice_le ψ a j hjL.le σ₀).trans
    (hψ.rank_cutMatrix_le (by omega) (by omega))

/-- A nonzero scalar multiple of an interval slice has the same MPS bond bound. -/
theorem IsOpenMPS.of_intervalSlice_eq_mul {D : ℕ}
    {ψ : EuclideanSpace ℂ (Fin T → Fin q)}
    (hψ : IsOpenMPS T q D (fun x ↦ ψ x))
    (a : ℕ) (ha : a + L ≤ T) (σ₀ : Fin T → Fin q)
    (φ : EuclideanSpace ℂ (Fin L → Fin q)) (c : ℂ) (hc : c ≠ 0)
    (hslice : ∀ x, TNLean.MPS.AreaLaw.intervalSlice ψ a σ₀ x = c * φ x) :
    IsOpenMPS L q D (fun x ↦ φ x) := by
  obtain ⟨A, z, hA, hcoeff⟩ := hψ.intervalSlice a ha σ₀
  refine ⟨A, c⁻¹ * z, hA, ?_⟩
  intro x
  apply mul_left_cancel₀ hc
  rw [← hslice]
  change (fun x ↦ TNLean.MPS.AreaLaw.intervalSlice ψ a σ₀ x) x = _
  rw [hcoeff]
  simp [← mul_assoc, hc]

end TNLean.MPS.AreaLaw
