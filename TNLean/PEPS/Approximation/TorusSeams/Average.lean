/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSeams.Readout

/-!
# Averaging a family of labelled marginals

Taking the uniform average preserves every common test estimate.
Any permutation of physical sites that simply permutes the list
of embeddings is an exact symmetry of the result.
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

variable {I : Type} [Fintype I] [Nonempty I]

/-- The uniform mixture of the same state seen through different
physical labels. -/
noncomputable def average (a : I → V ↪ W) (z : EuclideanSpace ℂ (W → Fin q)) :
    Matrix (V → Fin q) (V → Fin q) ℂ :=
  (Fintype.card I : ℝ)⁻¹ • ∑ i, readout (a i) z

theorem average_trace (a : I → V ↪ W) (hz : ‖z‖ = 1) :
    trace (average a z) = 1 := by
  have hn : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [average, trace_smul, trace_sum, readout_trace, hz, Complex.real_smul, hn]

omit [DecidableEq V] in
theorem average_pos (a : I → V ↪ W) (z : EuclideanSpace ℂ (W → Fin q)) :
    (average a z).PosSemidef :=
  (Matrix.posSemidef_sum Finset.univ (fun i _ ↦ readout_pos (a i) z)).smul (by positivity)

omit [DecidableEq T] [Nonempty I] in
theorem average_test (a : I → V ↪ W) (z : EuclideanSpace ℂ (W → Fin q))
    (f : T ↪ V) (M : Matrix (T → Fin q) (T → Fin q) ℂ) :
    trace (average a z * placeAlong (X := Qudits V q) f M) =
      (Fintype.card I : ℝ)⁻¹ • ∑ i,
        ⟪z, toEuclideanLin (placeAlong (X := Qudits W q) (f.trans (a i)) M) z⟫_ℂ := by
  rw [average, smul_mul_assoc, trace_smul, Finset.sum_mul, trace_sum]
  simp only [readout_test, placeAlong_placeAlong]

omit [Nonempty I] in
theorem average_commute (a : I → V ↪ W) (z : EuclideanSpace ℂ (W → Fin q))
    (π : Equiv.Perm V) (σ : Equiv.Perm I) (he : ∀ i, π.toEmbedding.trans (a i) = a (σ i)) :
    Commute (average a z) (sitePermOp π) := by
  let U := sitePermOp (α := Fin q) π
  have hu : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp (sitePermOp_mem_unitary _)
  have h : Uᴴ * average a z * U = average a z := by
    apply Matrix.ext_iff_trace_mul_right.mpr
    intro M
    rw [Matrix.mul_assoc Uᴴ, Matrix.mul_assoc Uᴴ,
      trace_mul_comm Uᴴ, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc U]
    have hp : U * M * Uᴴ = placeAlong (X := Qudits V q) π.toEmbedding M := by
      have h₁ := sitePermOp_mul_placeAlong_mul_conjTranspose (Embedding.refl V) π M
      rw [placeAlong_refl] at h₁
      exact h₁
    rw [hp, average_test]
    conv_rhs => rw [← placeAlong_refl (X := Qudits V q) M, average_test]
    refine congrArg ((Fintype.card I : ℝ)⁻¹ • ·) (Fintype.sum_equiv σ _ _ fun i ↦ by rw [he]; rfl)
  change average a z * U = U * average a z
  simpa only [← Matrix.mul_assoc, hu, Matrix.one_mul] using congrArg (U * ·) h

private theorem mean_estimate {x : ℂ} {u : I → ℂ} (h : ∀ i, ‖x - u i‖ ≤ δ) :
    ‖x - (Fintype.card I : ℝ)⁻¹ • ∑ i, u i‖ ≤ δ := by
  have hn : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have he : (Fintype.card I : ℝ)⁻¹ • ∑ i, (x - u i) =
      x - (Fintype.card I : ℝ)⁻¹ • ∑ i, u i := by
    rw [Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hn]
  rw [← he, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le_of_le Finset.univ
    (fun i _ ↦ h i)) (by positivity : 0 ≤ (Fintype.card I : ℝ)⁻¹)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hn]

/-- A test estimate that holds in each chart holds in any
purification of the average. -/
theorem average_matches {A : Type} [Fintype A] [DecidableEq A] {f : T ↪ A}
    {d : T ↪ V} {a : I → V ↪ W} {Ω : EuclideanSpace ℂ (A → Fin q)}
    {p : EuclideanSpace ℂ (V ⊕ V → Fin q)}
    (he : readout Embedding.inl p = average a z)
    (h : ∀ i, Matches f (d.trans (a i)) Ω z δ) :
    Matches f (d.trans Embedding.inl) Ω p δ := by
  intro M hM
  rw [← placeAlong_placeAlong, ← readout_test Embedding.inl p, he, average_test]
  exact mean_estimate fun i ↦ h i M hM

end TNLean.PEPS.TorusSeams
