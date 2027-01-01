/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSeams.Relocation
import QICLean.ManyBody.Sites.RegisterPurification

/-!
# A labelled physical marginal

Use the same labels both to measure a marginal and to purify a
matrix on a second copy of the spins. The register will be discarded
at pure extraction.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace TNLean.PEPS.TorusSeams

open Approximation TorusInformation

variable {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
  {x y : EuclideanSpace ℂ (V → Fin q)} {A B D E S : Finset V} {δ μ : ℝ}

open Function
open scoped ComplexOrder

variable {T W : Type} [Fintype T] [DecidableEq T] [Fintype W] [DecidableEq W]
  {z : EuclideanSpace ℂ (W → Fin q)} {g : V ↪ W}

/-- The physical density matrix in the coordinates of `g`. -/
noncomputable def readout (g : V ↪ W) (z : EuclideanSpace ℂ (W → Fin q)) :
    Matrix (V → Fin q) (V → Fin q) ℂ :=
  let e := windowConfigEquiv (X := Qudits W q) g
  (regionState z (Finset.univ.map g)).submatrix e e

theorem readout_test (g : V ↪ W) (z : EuclideanSpace ℂ (W → Fin q))
    (M : Matrix (V → Fin q) (V → Fin q) ℂ) :
    trace (readout g z * M) =
      ⟪z, toEuclideanLin (placeAlong (X := Qudits W q) g M) z⟫_ℂ :=
  trace_regionState_submatrix_mul (windowConfigEquiv (X := Qudits W q) g).symm z M

omit [DecidableEq V] in
theorem readout_pos (g : V ↪ W) (z : EuclideanSpace ℂ (W → Fin q)) :
    (readout g z).PosSemidef :=
  (regionState_posSemidef _ z).submatrix _

theorem readout_trace (g : V ↪ W) (z : EuclideanSpace ℂ (W → Fin q)) :
    trace (readout g z) = ((‖z‖ ^ 2 : ℝ) : ℂ) :=
  (trace_submatrix_equiv _ _).trans (trace_regionState _ z)

private theorem gram_readout (C : Matrix (V → Fin q) (V → Fin q) ℂ) :
    let z : EuclideanSpace ℂ (V ⊕ V → Fin q) := WithLp.toLp 2 fun x ↦ C (x ∘ Sum.inl) (x ∘ Sum.inr)
    readout Embedding.inl z = C * Cᴴ := by
  intro z
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro M
  rw [readout_test, trace_mul_cycle, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Matrix.trace]
  simp only [Matrix.diag_apply]
  conv_rhs => arg 2; ext; rw [Matrix.mul_apply]
  rw [← Finset.sum_product']
  refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow V V (Fin q)) _ _ fun c ↦ ?_
  let g := fun a : V → Fin q ↦ Sum.elim a (c ∘ Sum.inr)
  have hg : ∀ a v, (∀ u, Sum.inl u ≠ v) → g a v = c v := by
    rintro a (v | v) h
    · exact absurd rfl (h v)
    · rfl
  change ((placeAlong (X := Qudits (V ⊕ V) q) Embedding.inl M *ᵥ z.ofLp) c) *
    star (z c) = (M * C) (c ∘ Sum.inl) (c ∘ Sum.inr) * Cᴴ (c ∘ Sum.inr) (c ∘ Sum.inl)
  rw [placeAlong_mulVec_apply_of (X := Qudits (V ⊕ V) q) Embedding.inl M z.ofLp c g
    (fun _ _ ↦ rfl) hg]
  rfl

theorem purify_readout {ρ : Matrix (V → Fin q) (V → Fin q) ℂ} (hp : ρ.PosSemidef)
    (ht : ρ.trace = 1) :
    ∃ z : EuclideanSpace ℂ (V ⊕ V → Fin q), ‖z‖ = 1 ∧ readout Embedding.inl z = ρ := by
  obtain ⟨C, hC⟩ := exists_gram_on_register hp (rank_le_card_width ρ)
  let z : EuclideanSpace ℂ (V ⊕ V → Fin q) := WithLp.toLp 2 fun x ↦ C (x ∘ Sum.inl) (x ∘ Sum.inr)
  have he : readout Embedding.inl z = ρ := (gram_readout C).trans hC
  refine ⟨z, ?_, he⟩
  have h := (readout_trace _ z).symm.trans ((congrArg trace he).trans ht)
  apply (sq_eq_sq₀ (norm_nonneg z) zero_le_one).mp
  rw [one_pow]
  exact_mod_cast h

end TNLean.PEPS.TorusSeams
