/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.FiniteSpectrum
import QICLean.Analysis.FunctionalCalculus.CfcConjugation
import QICLean.Analysis.FunctionalCalculus.TraceCFC

/-!
# Spectral counting by intertwining families

A rectangular family of intertwiners can resolve one identity on
the left and a collection of identities on the right. Tracing both
ways gives all multiplicities without finding an eigenbasis adapted
to the family.
-/

@[expose] public section

open Finset

namespace Matrix

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Y] {H : Matrix Y Y ℂ} {K : B → Matrix X X ℂ}
  {W : B → A → Matrix Y X ℂ} {d : ℕ} {c : B → ℕ}

/-- Trace identity obtained by taking the left and right Gram sums
of an intertwining family. -/
theorem trace_eq_sum_of_intertwining
    (hY : ∑ b, ∑ i, W b i * (W b i)ᴴ = (d : ℂ) • 1)
    (hX : ∀ b, ∑ i, (W b i)ᴴ * W b i = (c b : ℂ) • 1)
    (h : ∀ b i, H * W b i = W b i * K b) :
    (d : ℂ) * H.trace = ∑ b, (c b : ℂ) * (K b).trace := by
  calc
    _ = (H * (∑ b, ∑ i, W b i * (W b i)ᴴ)).trace := by
      rw [hY, Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul]
    _ = ∑ b, ((∑ i, (W b i)ᴴ * W b i) * K b).trace := by
      simp only [Matrix.mul_sum, Matrix.sum_mul, trace_sum]
      refine sum_congr rfl fun b _ ↦ sum_congr rfl fun i _ ↦ ?_
      rw [← Matrix.mul_assoc, h, trace_mul_cycle]
    _ = _ := by simp only [hX, Matrix.smul_mul, Matrix.one_mul, trace_smul, smul_eq_mul]

/-- A trace identity for every real test function on the spectra.
All eigenvalues occur with their multiplicities. -/
theorem IsHermitian.sum_eigenvalues_of_intertwining (hH : H.IsHermitian)
    (hK : ∀ b, (K b).IsHermitian)
    (hY : ∑ b, ∑ i, W b i * (W b i)ᴴ = (d : ℂ) • 1)
    (hX : ∀ b, ∑ i, (W b i)ᴴ * W b i = (c b : ℂ) • 1)
    (h : ∀ b i, H * W b i = W b i * K b) (f : ℝ → ℝ) :
    d * (∑ j, f (hH.eigenvalues j)) = ∑ b, c b * ∑ i, f ((hK b).eigenvalues i) := by
  have ht := trace_eq_sum_of_intertwining hY hX (H := cfc f H) (K := fun b ↦ cfc f (K b))
    (fun b i ↦ ConditionalMovement.QuantumSSA.cfc_intertwine hH (hK b) _ (h b i) f)
  simpa only [Complex.re_sum, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    zero_mul, sub_zero, hH.re_trace_cfc,
    (hK _).re_trace_cfc] using congrArg Complex.re ht

omit [Fintype X] [Fintype A] [Fintype B] [DecidableEq X] in
/-- Counting the eigenvalues at one energy gives the dimension of
the corresponding eigenspace, including energies outside the spectrum. -/
theorem IsHermitian.sum_indicator_eigenvalues (hH : H.IsHermitian) (E : ℝ) :
    (∑ j, if hH.eigenvalues j = E then (1 : ℝ) else 0) =
      Module.finrank ℂ (Module.End.eigenspace (toEuclideanLin H) (E : ℂ)) := by
  rw [hH.finrank_eigenspace_of_charpoly (d := fun i ↦ (hH.eigenvalues i : ℂ))
    hH.charpoly_eq, Fintype.card_subtype, sum_boole]
  simp

/-- The corresponding integer multiplicity identity. -/
theorem IsHermitian.finrank_eigenspace_of_intertwining (hH : H.IsHermitian)
    (hK : ∀ b, (K b).IsHermitian)
    (hY : ∑ b, ∑ i, W b i * (W b i)ᴴ = (d : ℂ) • 1)
    (hX : ∀ b, ∑ i, (W b i)ᴴ * W b i = (c b : ℂ) • 1)
    (h : ∀ b i, H * W b i = W b i * K b) (E : ℝ) :
    d * Module.finrank ℂ (Module.End.eigenspace (toEuclideanLin H) (E : ℂ)) =
      ∑ b, c b * Module.finrank ℂ (Module.End.eigenspace (toEuclideanLin (K b)) (E : ℂ)) := by
  have he := hH.sum_eigenvalues_of_intertwining hK hY hX h
    (fun a ↦ if a = E then 1 else 0)
  simp only [IsHermitian.sum_indicator_eigenvalues] at he
  exact_mod_cast he

end Matrix
