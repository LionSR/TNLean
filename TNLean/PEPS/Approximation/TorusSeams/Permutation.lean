/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSeams.Windows
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Following a labelled window through a site permutation

Both the vector and the labels move in the same direction. On the
duplicated lattice it suffices to move sites on the first copy.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace TNLean.PEPS.TorusSeams

open Approximation TorusInformation

variable {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
  {x y : EuclideanSpace ℂ (V → Fin q)} {A B D E S : Finset V} {δ μ : ℝ}

open Function

variable {T W : Type} [Fintype T] [DecidableEq T] [Fintype W] [DecidableEq W]
  {z : EuclideanSpace ℂ (W → Fin q)} {f : T ↪ V} {g : T ↪ W}

theorem matches_symm (h : Matches f g x z δ) : Matches g f z x δ := by
  intro M hM
  rw [norm_sub_rev]
  exact h M hM

theorem matches_mono (h : Matches f g x z δ) (hd : δ ≤ μ) : Matches f g x z μ :=
  fun M hM ↦ (h M hM).trans hd

/-- The site permutation acting on the state vector. -/
noncomputable abbrev move (π : Equiv.Perm V) (x : EuclideanSpace ℂ (V → Fin q)) :=
  toEuclideanLin (sitePermOp (α := Fin q) π) x

theorem norm_move (π : Equiv.Perm V) (x : EuclideanSpace ℂ (V → Fin q)) :
    ‖move π x‖ = ‖x‖ := unitary_norm (sitePermOp_mem_unitary _) x

private theorem conjugated {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hu : U ∈ unitaryGroup ι ℂ) (M : Matrix ι ι ℂ)
    (v : EuclideanSpace ℂ ι) :
    ⟪toEuclideanLin U v, toEuclideanLin (U * M * Uᴴ) (toEuclideanLin U v)⟫_ℂ =
      ⟪v, toEuclideanLin M v⟫_ℂ := by
  have hu' : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hu
  rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
    ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply,
    Matrix.mul_assoc, Matrix.mul_assoc (U * M), hu', Matrix.mul_one, ← Matrix.mul_assoc, hu',
    Matrix.one_mul]

theorem matches_move (π : Equiv.Perm V) (f : T ↪ V) (x : EuclideanSpace ℂ (V → Fin q)) :
    Matches f (f.trans π.toEmbedding) x (move π x) 0 := by
  intro M _
  unfold move
  rw [← sitePermOp_mul_placeAlong_mul_conjTranspose, conjugated (sitePermOp_mem_unitary _),
    sub_self, norm_zero]

/-- The first copy is permuted, leaving the second in place. -/
theorem move_first (π : Equiv.Perm V) (x y : EuclideanSpace ℂ (V → Fin q)) :
    move (π.sumCongr (Equiv.refl V)) (pairState x y) = pairState (move π x) y := by
  ext c
  change (sitePermOp (π.sumCongr (Equiv.refl V)) *ᵥ (pairState x y).ofLp) c = _
  rw [sitePermOp_mulVec]
  change x ((c ∘ Sum.inl) ∘ π) * y (c ∘ Sum.inr) =
    (sitePermOp π *ᵥ x.ofLp) (c ∘ Sum.inl) * y (c ∘ Sum.inr)
  rw [sitePermOp_mulVec]

end TNLean.PEPS.TorusSeams
