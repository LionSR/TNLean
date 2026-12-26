/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.GroundSpace
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Symmetries of a unique ground state

A unique ground state inherits the symmetries of its Hamiltonian: it is an eigenvector of every
operator that commutes with the Hamiltonian, and conjugating an observable with a unitary symmetry
does not change its expectation value. For the translations of a ring, the reduced density matrices
of a unique ground state therefore do not depend on the position.

## References

* [Cirac, Pérez-García, Schuch, Verstraete, *Matrix product states and projected entangled pair
  states*, arXiv:2011.12127, line 191 of `Papers/2011.12127/TN-Review-main.tex`]
  (https://arxiv.org/abs/2011.12127)
-/

public section

open Matrix

namespace ManyBody

variable {n : Type*} [Fintype n] [DecidableEq n] {H V : Matrix n n ℂ} {E : ℝ}
  {ψ : EuclideanSpace ℂ n}

/-- A unique ground state is an eigenvector of every operator that commutes with the Hamiltonian.
Source: arXiv:2011.12127, line 191. -/
theorem exists_apply_eq_smul_of_finrank_groundSpace_eq_one
    (h1 : Module.finrank ℂ (groundSpace H E) = 1) (hV : Commute H V) (hψ : ψ ∈ groundSpace H E) :
    ∃ χ : ℂ, toEuclideanLin V ψ = χ • ψ := by
  obtain rfl | h0 := eq_or_ne ψ 0
  · exact ⟨0, by simp⟩
  have h2 : toEuclideanLin V ψ ∈ groundSpace H E := by
    rw [mem_groundSpace_iff_mulVec] at hψ ⊢
    change H *ᵥ (V *ᵥ WithLp.ofLp ψ) = _ • (V *ᵥ WithLp.ofLp ψ)
    rw [mulVec_mulVec, hV.eq, ← mulVec_mulVec, hψ, mulVec_smul]
  obtain ⟨χ, hχ⟩ := (finrank_eq_one_iff_of_ne_zero' (⟨ψ, hψ⟩ : groundSpace H E)
    fun h => h0 (congrArg Subtype.val h)).mp h1 ⟨_, h2⟩
  exact ⟨χ, (congrArg Subtype.val hχ).symm⟩

/-- **Expectation values in a unique ground state are invariant under the unitary symmetries of the
Hamiltonian.** Source: arXiv:2011.12127, line 191. -/
theorem star_dotProduct_conj_mulVec_of_finrank_groundSpace_eq_one
    (h1 : Module.finrank ℂ (groundSpace H E) = 1) (hV : Commute H V)
    (hU : V ∈ unitaryGroup n ℂ) (hψ : ψ ∈ groundSpace H E) (O : Matrix n n ℂ) :
    star ψ.ofLp ⬝ᵥ (Vᴴ * O * V) *ᵥ ψ.ofLp = star ψ.ofLp ⬝ᵥ O *ᵥ ψ.ofLp := by
  obtain ⟨χ, hχ⟩ := exists_apply_eq_smul_of_finrank_groundSpace_eq_one h1 hV hψ
  have hχ' : V *ᵥ ψ.ofLp = χ • ψ.ofLp := congrArg WithLp.ofLp hχ
  have hO (P : Matrix n n ℂ) : star ψ.ofLp ⬝ᵥ (Vᴴ * P * V) *ᵥ ψ.ofLp =
      star χ * χ * (star ψ.ofLp ⬝ᵥ P *ᵥ ψ.ofLp) := by
    rw [mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, hχ',
      mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
  obtain h0 | h0 := eq_or_ne ψ.ofLp 0
  · simp [h0]
  have h := hO 1
  rw [mul_one, ← star_eq_conjTranspose, (mem_unitaryGroup_iff').mp hU, one_mulVec] at h
  open scoped ComplexOrder in
  have h2 : star ψ.ofLp ⬝ᵥ ψ.ofLp ≠ 0 := fun h => h0 (dotProduct_star_self_eq_zero.mp h)
  rw [hO, mul_right_cancel₀ h2 (h.symm.trans (one_mul _).symm), one_mul]

end ManyBody
