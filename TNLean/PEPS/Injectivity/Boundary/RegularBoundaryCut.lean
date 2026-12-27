/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Injectivity.Boundary.RegularBoundaryMarginals
public import QICLean.Algebra.Kronecker.PartialTranspose
public import QICLean.Representation.Character.RegularTrace
public import QICLean.Analysis.Norm.SchattenNorm
import QICLean.Analysis.TraceNorm.KroneckerTraceNorm
import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra

/-!
# Reduction to two regular registers at every cut

Use the first label **on each side** as a reference, then collect the spectator
labels. This reduces both the noisy density and its partial transpose to two
regular registers and a uniform tensor factor. The regrouping of sites is arbitrary.

## References

* Schuch, Cirac and Pérez-García, arXiv:1001.3807, Theorem 6.9 (virtual boundary).
* `docs/new-results/regular-boundary.md`.
-/

@[expose] public section

noncomputable section

open Matrix PermutationRepresentation
open scoped Kronecker ComplexOrder

namespace TNLean.PEPS.RegularBoundary

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {a b n : ℕ}

section Noise

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- Visibility `v` with uniform background. -/
def noisy (v : ℝ) (ρ : Matrix X X ℂ) : Matrix X X ℂ :=
  (v : ℂ) • ρ + (1 - (v : ℂ)) • mixed X

/-- Negativity of a unit-trace state with respect to the displayed bipartition. -/
def negativity (ρ : Matrix (X × Y) (X × Y) ℂ) : ℝ :=
  (traceNorm (partialTransposeLeft ρ) - 1) / 2

theorem mixed_submatrix (e : X ≃ Y) : (mixed Y).submatrix e e = mixed X := by
  ext i j
  simp [mixed, Matrix.one_apply, Fintype.card_congr e]

theorem noisy_submatrix (v : ℝ) (e : X ≃ Y) (ρ : Matrix Y Y ℂ) :
    (noisy v ρ).submatrix e e = noisy v (ρ.submatrix e e) := by
  rw [noisy, noisy, ← mixed_submatrix e]
  rfl

end Noise

/-- The state of the two reference registers. -/
def pair (G : Type*) [Group G] [Fintype G] [DecidableEq G] : Matrix (G × G) (G × G) ℂ :=
  (Fintype.card (G × G) : ℂ)⁻¹ •
    ∑ g : G, permOp (regular G) g ⊗ₖ permOp (regular G) g

/-- Local orbit coordinates followed by a shuffle of the four registers. -/
def block (G : Type*) [Group G] (a b : ℕ) :
    (Fin (a + 1) → G) × (Fin (b + 1) → G) ≃
      (G × G) × (Fin a → G) × (Fin b → G) :=
  (Equiv.prodCongr (regularBoundaryRelativeEquiv a) (regularBoundaryRelativeEquiv b)).trans
    (Equiv.prodProdProdComm _ _ _ _)

/-- Write the original state on the two sides chosen by `e`. -/
def cut (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (e : Fin (n + 1) ≃ Fin (a + 1) ⊕ Fin (b + 1)) :=
  (regularBoundaryDensity (G := G) n).submatrix (join e) (join e)

variable (e : Fin (n + 1) ≃ Fin (a + 1) ⊕ Fin (b + 1))

omit [Fintype G] [DecidableEq G] in
private theorem join_smul (g : G) (x : (Fin (a + 1) → G) × (Fin (b + 1) → G)) :
    g • join e x = join e (g • x.1, g • x.2) := by
  funext i
  simp only [join, Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.symm_symm,
    Function.comp_apply, Equiv.refl_apply, Pi.smul_apply]
  cases e i <;> rfl

/-- Relative coordinates separate one reference register on each side from uniform spectators. -/
theorem cut_eq_pair :
    cut G e = (pair G ⊗ₖ mixed ((Fin a → G) × (Fin b → G))).submatrix
      (block G a b) (block G a b) := by
  have hc := Fintype.card_congr ((join (G := G) e).symm.trans (block G a b))
  rw [Fintype.card_prod] at hc
  ext ⟨x, y⟩ ⟨z, t⟩
  simp only [cut, submatrix_apply, density_apply, hc, Nat.cast_mul, mul_inv,
    join_smul, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, pair, mixed, kroneckerMap_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, permOp_apply_apply, Matrix.one_apply]
  rw [mul_mul_mul_comm, mul_mul_mul_comm]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [← (regularBoundaryRelativeEquiv a).injective.eq_iff (a := g • z),
    ← (regularBoundaryRelativeEquiv b).injective.eq_iff (a := g • t),
    regularBoundaryRelativeEquiv_smul, regularBoundaryRelativeEquiv_smul]
  simp only [block, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.prodProdProdComm,
    Equiv.coe_fn_mk, Prod.map_apply, Prod.ext_iff, regular, MulAction.toPermHom_apply,
    MulAction.toPerm_apply, smul_eq_mul, regularBoundaryRelativeEquiv]
  split_ifs <;> simp only [mul_zero, zero_mul, mul_one] <;> grind

/-- The reduction commutes with white noise. -/
theorem noisy_cut (v : ℝ) :
    noisy v (cut G e) = (noisy v (pair G) ⊗ₖ mixed ((Fin a → G) × (Fin b → G))).submatrix
      (block G a b) (block G a b) := by
  rw [cut_eq_pair, ← noisy_submatrix]
  congr 1
  rw [noisy, noisy, add_kronecker, smul_kronecker, smul_kronecker,
    mixed_prod (X := G × G)]

/-- Partial transposition acts on the first reference register alone. -/
theorem partialTranspose_noisy_cut (v : ℝ) :
    partialTransposeLeft (noisy v (cut G e)) =
      (partialTransposeLeft (noisy v (pair G)) ⊗ₖ mixed ((Fin a → G) × (Fin b → G))).submatrix
        (block G a b) (block G a b) := by
  rw [noisy_cut]
  ext ⟨x, y⟩ ⟨z, t⟩
  simp only [partialTransposeLeft_apply, submatrix_apply, kroneckerMap_apply, mixed,
    Matrix.smul_apply, Matrix.one_apply, block, Equiv.trans_apply, Equiv.prodCongr_apply,
    Equiv.prodProdProdComm, Equiv.coe_fn_mk, Prod.map_apply, Prod.ext_iff]
  simp only [eq_comm (a := (regularBoundaryRelativeEquiv a z).2)]

/-- Tensoring with the uniform spectators leaves the noisy negativity unchanged. -/
theorem negativity_cut (v : ℝ) :
    negativity (noisy v (cut G e)) = negativity (noisy v (pair G)) := by
  rw [negativity, partialTranspose_noisy_cut]
  change (traceNorm (reindex (block G a b).symm (block G a b).symm
    (partialTransposeLeft (noisy v (pair G)) ⊗ₖ mixed _)) - 1) / 2 = _
  rw [traceNorm_reindex,
    traceNorm_kronecker, traceNorm_eq_re_trace_of_posSemidef mixed_posSemidef,
    trace_mixed, Complex.one_re, mul_one]
  rfl

end TNLean.PEPS.RegularBoundary
