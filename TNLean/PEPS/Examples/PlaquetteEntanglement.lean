/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.UnitaryGroup
import QICLean.Algebra.Matrix.MatrixRankBaseChange
import QICLean.Algebra.Unitary.MatrixGramUnitary

/-!
# Local entanglement around a plaquette

Adding maximally entangled pairs to a PEPS changes the site map `P` to `P ⊗ 1`. A GHZ state on the
four sites of a plaquette is local entanglement of another kind. One unitary on the plaquette
prepares it from a product state, but as a PEPS it adds to `P` the map `|a, b⟩ ↦ δ_{ab} |a⟩` on the
two new bonds of each corner. This map has a kernel, so the new site map has a smaller rank than
`P ⊗ 1` on the same bonds, and no change of basis takes one kernel to the other.

## References

* Schuch, Pérez-García and Cirac, arXiv:1010.3732, lines 1555–1570.
-/

public section

open Matrix
open scoped Kronecker

namespace TNLean.PEPS

variable {q : ℕ}

/-- The corner of a plaquette GHZ state: the map `|a, b⟩ ↦ δ_{ab} |a⟩` on the two bonds of the
plaquette which meet at the site. -/
def ghzCorner (q : ℕ) : Matrix (Fin q) (Fin q × Fin q) ℂ :=
  Matrix.of fun s p ↦ if p.1 = s ∧ p.2 = s then 1 else 0

/-- The unnormalized GHZ vector on the four sites of a plaquette. -/
def ghzVector (q : ℕ) : (Fin 4 → Fin q) → ℂ :=
  fun s ↦ if ∀ i, s i = s 0 then 1 else 0

/-- Four corners contracted along the four bonds of a plaquette give the GHZ state. Source:
arXiv:1010.3732, lines 1555–1570. -/
theorem sum_prod_ghzCorner (s : Fin 4 → Fin q) :
    ∑ b : Fin 4 → Fin q, ∏ i, ghzCorner q (s i) (b i, b (i + 1)) = ghzVector q s := by
  have h (b : Fin 4 → Fin q) : ∏ i, ghzCorner q (s i) (b i, b (i + 1)) =
      if (∀ i, s i = s 0) ∧ b = s then 1 else 0 := by
    simp only [ghzCorner, Matrix.of_apply, Finset.prod_ite_zero, Finset.prod_const_one]
    congr 1
    simp only [funext_iff, Fin.forall_fin_succ, Finset.mem_univ, forall_true_left, eq_iff_iff]
    simp
    grind
  simp only [h, ite_and, ghzVector]
  split_ifs <;> simp

/-- The GHZ state on a plaquette is locally equivalent to a product state: a unitary on the four
sites takes `|x x x x⟩` to it, up to normalization. Source: arXiv:1010.3732, lines 1563–1566. -/
theorem exists_unitary_mulVec_eq_ghzVector (x : Fin q) :
    ∃ U ∈ unitaryGroup (Fin 4 → Fin q) ℂ,
      U *ᵥ Pi.single (fun _ ↦ x) ((√q : ℝ) : ℂ) = ghzVector q := by
  have hsum : ∑ s : Fin 4 → Fin q, star (ghzVector q s) * ghzVector q s = q := by
    rw [← Finset.sum_subset
        (Finset.subset_univ (Finset.univ.image fun (y : Fin q) (_ : Fin 4) ↦ y)),
      Finset.sum_image fun y _ z _ h ↦ congrFun h 0]
    · simp [ghzVector]
    · intro s _ hs
      have : ¬ ∀ i, s i = s 0 := fun h ↦
        hs (Finset.mem_image.mpr ⟨s 0, Finset.mem_univ _, funext fun i ↦ (h i).symm⟩)
      simp [ghzVector, this]
  obtain ⟨U, hU⟩ := Matrix.exists_unitary_mul_eq_of_conjTranspose_mul_eq
    (replicateCol Unit (ghzVector q))
    (replicateCol Unit (Pi.single (fun _ ↦ x) ((√q : ℝ) : ℂ))) (by
      ext
      have hq : ((√q : ℝ) : ℂ) * ((√q : ℝ) : ℂ) = q := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt q.cast_nonneg, Complex.ofReal_natCast]
      simpa [Matrix.mul_apply, Pi.single_apply, apply_ite, hq] using hsum)
  refine ⟨U, U.property, funext fun s ↦ ?_⟩
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using (congrFun₂ hU s ()).symm

/-- **Plaquette entanglement is not of the form `P ⊗ 1`.** For a nonzero site map `P` and `q ≥ 2`
the site map with a corner of a plaquette GHZ state has a smaller rank, hence a larger kernel, than
`P ⊗ 1` on the same bonds. Source: arXiv:1010.3732, lines 1563–1567. -/
theorem rank_kronecker_ghzCorner_lt {m n : Type*} [Finite m] [Finite n]
    (hq : 2 ≤ q) {P : Matrix m n ℂ} (hP : P ≠ 0) :
    (P ⊗ₖ ghzCorner q).rank < (P ⊗ₖ (1 : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)).rank := by
  classical
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  rw [Matrix.rank_kronecker, Matrix.rank_kronecker, Matrix.rank_one, Fintype.card_prod,
    Fintype.card_fin]
  have h1 := (ghzCorner q).rank_le_card_height
  rw [Fintype.card_fin] at h1
  have h2 : 0 < P.rank := by
    refine Nat.pos_of_ne_zero fun h ↦ hP ?_
    have h' : P.mulVecLin = 0 := LinearMap.range_eq_bot.mp
      (Submodule.finrank_eq_zero.mp (P.range_mulVecLin ▸ h))
    exact Matrix.ext_of_mulVec_single fun j ↦ by simpa using LinearMap.congr_fun h' (Pi.single j 1)
  exact Nat.mul_lt_mul_of_pos_left (h1.trans_lt (by nlinarith)) h2

end TNLean.PEPS
