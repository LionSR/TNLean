/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Gap.SiteExtension.ProductFrame
public import QICLean.ManyBody.Hamiltonian.FrustrationFree
import QICLean.Circuit.Gate.ExactSubspaceAmplification

/-!
# Isometric extension of a local interaction

On each support embed the original term and set a scalar energy on
the unused space. The scalar may depend on the term. In the sector
with active sites `b` the interaction reduces to the original one with
each term meeting an inactive site replaced by its prescribed scalar.

This generalizes the two-site extension used in physical deformation
paths to site-dependent Hilbert spaces and arbitrary finite supports.
The transfer and spectral statements here are project results.
-/

@[expose] public section

noncomputable section

open Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Matrix

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {U : Matrix Y X ℂ} {H : Matrix X X ℂ} {c : ℝ}

/-- Extend an operator along an isometry, putting energy `c` on its
orthogonal complement. -/
def extendBy (U : Matrix Y X ℂ) (c : ℝ) (H : Matrix X X ℂ) : Matrix Y Y ℂ :=
  (c : ℂ) • 1 - U * ((c : ℂ) • 1 - H) * Uᴴ

omit [Fintype Y] in
theorem IsHermitian.extendBy (hH : H.IsHermitian) (U : Matrix Y X ℂ) (c : ℝ) :
    (U.extendBy c H).IsHermitian := by
  unfold Matrix.extendBy
  have hc : IsSelfAdjoint (c : ℂ) := by simp [IsSelfAdjoint]
  refine (isHermitian_one.smul hc).sub ?_
  rw [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_mul,
    ((isHermitian_one.smul hc).sub hH).eq, Matrix.mul_assoc]

theorem IsIsometry.extendBy_mul (hU : U.IsIsometry) (c : ℝ) (H : Matrix X X ℂ) :
    U.extendBy c H * U = U * H := by
  rw [extendBy, Matrix.sub_mul, Matrix.mul_assoc _ Uᴴ U, show Uᴴ * U = 1 from hU,
    Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_sub,
    Matrix.mul_smul, Matrix.mul_one, sub_sub_cancel]

theorem extendBy_mul_of_orthogonal {W : Matrix Y X ℂ} (h : Uᴴ * W = 0)
    (c : ℝ) (H : Matrix X X ℂ) :
    U.extendBy c H * W = W * ((c : ℂ) • (1 : Matrix X X ℂ)) := by
  rw [extendBy, Matrix.sub_mul, Matrix.mul_assoc _ Uᴴ W, h, Matrix.mul_zero,
    sub_zero, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]

omit [Fintype Y] in
theorem extendBy_le (h : H ≤ (c : ℂ) • 1) (U : Matrix Y X ℂ) :
    U.extendBy c H ≤ (c : ℂ) • 1 :=
  sub_le_self _ (nonneg_iff_posSemidef.mpr ((Matrix.le_iff.mp h).mul_mul_conjTranspose_same U))

/-- A nonnegative penalty preserves positivity. -/
theorem IsIsometry.extendBy_nonneg (hU : U.IsIsometry) (hc : 0 ≤ c) (h : 0 ≤ H) :
    0 ≤ U.extendBy c H := by
  have hp := (isStarProjection_mul_conjTranspose_of_isometry U hU).one_sub.nonneg
  have hq : 0 ≤ U * H * Uᴴ :=
    nonneg_iff_posSemidef.mpr ((nonneg_iff_posSemidef.mp h).mul_mul_conjTranspose_same U)
  rw [extendBy, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, ← sub_add, ← smul_sub]
  exact add_nonneg (smul_nonneg (by exact_mod_cast hc : 0 ≤ (c : ℂ)) hp) hq

end Matrix

namespace ManyBody

open SiteExtension

variable {V : Type*} [Fintype V] [DecidableEq V] {X Y : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] [∀ v, DecidableEq (X v)]
  [∀ v, DecidableEq (Y v)] {U : (v : V) → Matrix (Y v) (X v) ℂ}
  {ι : Type*} {T : ι → Finset V}

namespace Interaction

/-- The local matrix of one term, in the coordinates of its stated support. -/
def localMatrix (Φ : Interaction X T) (t : ι) :
    Matrix (RegionConfig X (T t)) (RegionConfig X (T t)) ℂ :=
  (exists_eq_place_of_mem_supportedOperators (Φ.mem t)).choose

theorem place_localMatrix (Φ : Interaction X T) (t : ι) :
    place (T t) (Φ.localMatrix t) = Φ.term t :=
  (exists_eq_place_of_mem_supportedOperators (Φ.mem t)).choose_spec.symm

/-- Replace all terms touching the inactive sites by their scalar energies. -/
def replaceInactive (Φ : Interaction X T) (c : ι → ℝ) (b : V → Bool) : Interaction X T where
  term t := if ∀ v ∈ T t, b v = true then Φ.term t else (c t : ℂ) • 1
  mem t := by
    split
    · exact Φ.mem t
    · exact SMulMemClass.smul_mem _ (one_mem _)

theorem replaceInactive_all (Φ : Interaction X T) (c : ι → ℝ) :
    Φ.replaceInactive c (fun _ ↦ true) = Φ := by
  cases Φ
  simp [replaceInactive]

/-- Isometric extension term by term, keeping the original supports. -/
def extendSites (Φ : Interaction X T) (U : (v : V) → Matrix (Y v) (X v) ℂ)
    (c : ι → ℝ) : Interaction Y T where
  term t := place (T t) ((regionMap U (T t)).extendBy (c t) (Φ.localMatrix t))
  mem _ := place_mem_supportedOperators _

variable {Φ : Interaction X T} {c : ι → ℝ}

theorem isHermitian_replaceInactive_term (hh : ∀ i, (Φ.term i).IsHermitian)
    (c : ι → ℝ) (b : V → Bool) (i : ι) : ((Φ.replaceInactive c b).term i).IsHermitian := by
  simp only [replaceInactive]
  split
  · exact hh _
  · exact isHermitian_one.smul (by simp [IsSelfAdjoint])

variable [∀ v, Nonempty (X v)]

theorem isHermitian_extendSites_term (hh : ∀ i, (Φ.term i).IsHermitian)
    (U : (v : V) → Matrix (Y v) (X v) ℂ) (c : ι → ℝ) (i : ι) :
    ((Φ.extendSites U c).term i).IsHermitian := by
  have hh' : (Φ.localMatrix i).IsHermitian := place_injective (X := X) (T i) (by
    rw [place_conjTranspose, place_localMatrix, (hh i).eq])
  exact isHermitian_place (hh'.extendBy _ _)

theorem extendSites_term_le (hh : ∀ i, Φ.term i ≤ (c i : ℂ) • 1)
    (U : (v : V) → Matrix (Y v) (X v) ℂ) (i : ι) :
    (Φ.extendSites U c).term i ≤ (c i : ℂ) • 1 := by
  have hi : Φ.localMatrix i ≤ (c i : ℂ) • 1 := by
    rw [← place_le_place_iff, place_localMatrix, place_smul, place_one]
    exact hh i
  simpa only [extendSites, place_smul, place_one] using
    place_le_place (D := T i) (extendBy_le hi (regionMap U _))

theorem extendSites_term_nonneg (hU : ∀ v, (U v).IsIsometry)
    (hh : ∀ i, 0 ≤ Φ.term i) (hc : ∀ i, 0 ≤ c i) (i : ι) :
    0 ≤ (Φ.extendSites U c).term i := by
  have hi : 0 ≤ Φ.localMatrix i := by
    rw [← place_le_place_iff, place_zero, place_localMatrix]
    exact hh i
  exact Matrix.nonneg_iff_posSemidef.mpr (posSemidef_place (Matrix.nonneg_iff_posSemidef.mp
    ((regionMap_isIsometry hU _).extendBy_nonneg (hc i) hi)))

end Interaction

end ManyBody
