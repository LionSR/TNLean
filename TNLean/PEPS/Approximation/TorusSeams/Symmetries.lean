/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSeams.Relocation
import QICLean.Algebra.Matrix.MatrixAux

/-!
# Exact density symmetries of a ground line

The state vector may transform by a phase. What is needed for
sewing strips is the invariance of its regional density matrices.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace TNLean.PEPS.TorusSeams

open Approximation TorusInformation

variable {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
  {x y : EuclideanSpace ℂ (V → Fin q)} {A B D E S : Finset V} {δ μ : ℝ}

open scoped ComplexConjugate

theorem move_density (π : Equiv.Perm V) (x : EuclideanSpace ℂ (V → Fin q)) :
    vecMulVec (move π x).ofLp (star (move π x).ofLp) =
      sitePermOp π * vecMulVec x.ofLp (star x.ofLp) * (sitePermOp π)ᴴ :=
  (mul_vecMulVec_mul_conjTranspose _ _ _).symm

theorem region_invariant {π : Equiv.Perm V}
    (h : Commute (vecMulVec x.ofLp (star x.ofLp)) (sitePermOp π)) (A : Finset V) :
    regionState (move π x) A = regionState x A := by
  have hu : sitePermOp (α := Fin q) π * (sitePermOp π)ᴴ = 1 :=
    mem_unitaryGroup_iff.mp (sitePermOp_mem_unitary _)
  rw [regionState, move_density, ← h.eq, Matrix.mul_assoc, hu, Matrix.mul_one]
  rfl

/-- A symmetry of a Hamiltonian with a unique ground line commutes
with its pure ground density, with no choice of momentum sector. -/
theorem ground_invariant {π : Equiv.Perm V} {H : Matrix (V → Fin q) (V → Fin q) ℂ}
    {e : ℝ} (hx : ‖x‖ = 1) (hl : groundSpace H e = ℂ ∙ x)
    (h : sitePermOp π * H * (sitePermOp π)ᴴ = H) :
    Commute (vecMulVec x.ofLp (star x.ofLp)) (sitePermOp π) := by
  have hu := sitePermOp_mem_unitary (α := Fin q) π
  have hh := groundSpace_unitary_conj_eq_span hu hl
  rw [h, hl] at hh
  have hv : move π x ∈ ℂ ∙ x := by
    rw [hh]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp hv
  have hn := (norm_move π x).trans hx
  rw [← hz, norm_smul, hx, mul_one] at hn
  have he := move_density π x
  rw [← hz] at he
  have hs : vecMulVec (z • x).ofLp (star (z • x).ofLp) =
      vecMulVec x.ofLp (star x.ofLp) := by
    ext i j
    simp only [vecMulVec_apply, PiLp.smul_apply, Pi.star_apply, smul_eq_mul, star_mul',
      Complex.star_def]
    have hz' : z * conj z = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; norm_num
    linear_combination x i * conj (x j) * hz'
  rw [hs] at he
  have ht : (sitePermOp (α := Fin q) π)ᴴ * sitePermOp π = 1 :=
    mem_unitaryGroup_iff'.mp hu
  exact (congrArg (· * sitePermOp π) he).trans (by rw [Matrix.mul_assoc _ _ (sitePermOp π),
    ht, Matrix.mul_one])

/-- All translates of one interaction term automatically supply the
symmetries used in the strip construction. -/
theorem translates_invariant [AddCommGroup V] {T : Type} [Fintype T]
    (w : V → T ↪ V) (a : T → V) (hw : ∀ v i, w v i = v + a i)
    {M : Matrix (T → Fin q) (T → Fin q) ℂ} {e : ℝ} (hx : ‖x‖ = 1)
    (hl : groundSpace (Interaction.translates w M).hamiltonian e = ℂ ∙ x)
    (t : V) : Commute (vecMulVec x.ofLp (star x.ofLp)) (sitePermOp (Equiv.addLeft t)) := by
  apply ground_invariant hx hl
  unfold Interaction.translates
  rw [Interaction.hamiltonian_ofPlaceAlong, Finset.mul_sum, Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.addLeft t) _ _ fun v ↦ ?_
  have he : (w v).trans (Equiv.addLeft t).toEmbedding = w (t + v) := by
    ext i
    change t + w v i = _
    rw [hw, hw, add_assoc]
  rw [sitePermOp_mul_placeAlong_mul_conjTranspose, he]
  rfl

theorem matches_invariant {T : Type}
    [Fintype T] [DecidableEq T] {π : Equiv.Perm V}
    (h : Commute (vecMulVec x.ofLp (star x.ofLp)) (sitePermOp π)) (f : T ↪ V) :
    Matches f (f.trans π.toEmbedding) x x 0 := by
  have h' := matches_iff.mp (matches_move π f x)
  apply matches_iff.mpr
  rwa [region_invariant h] at h'

end TNLean.PEPS.TorusSeams
