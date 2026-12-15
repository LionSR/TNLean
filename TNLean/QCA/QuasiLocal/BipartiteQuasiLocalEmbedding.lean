/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.QCA.LocalAlgebra.BipartiteLocalAlgebra
import TNLean.QCA.QuasiLocal.QuasiLocal

/-!
# Faithful bipartite matrix embeddings into the quasi-local algebra

Specializes `SpinSystem.bipartiteMatrixToQuasiLocalObservable` and its factor-range theorems to
the one-dimensional homogeneous spin chain `SpinChain`.

Source: GNVW, arXiv:0910.3675v2, ordered finite local coordinates in lines 1251--1278;
Cirac et al., arXiv:1703.09188, lines 2292--2300.
-/

open scoped Kronecker

namespace SpinChain

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] {Λ Γ : Finset ℤ}

/-- Canonical finite-to-quasi-local embedding in ordered bipartite coordinates.
Source: GNVW, arXiv:0910.3675v2, lines 1251--1278. -/
noncomputable abbrev bipartiteMatrixToQuasiLocalObservable (h : Disjoint Λ Γ) :
    Matrix (Config α Λ × Config α Γ) (Config α Λ × Config α Γ) ℂ →⋆ₐ[ℂ]
      QuasiLocalAlgebra α :=
  SpinSystem.bipartiteMatrixToQuasiLocalObservable (X := fun _ : ℤ ↦ α) h

theorem bipartiteMatrixToQuasiLocalObservable_injective (h : Disjoint Λ Γ) :
    Function.Injective (bipartiteMatrixToQuasiLocalObservable (α := α) h) :=
  SpinSystem.bipartiteMatrixToQuasiLocalObservable_injective (X := fun _ : ℤ ↦ α) h

theorem bipartiteMatrixToQuasiLocalObservable_leftKroneckerEmbed
    (h : Disjoint Λ Γ) (A : Matrix (Config α Λ) (Config α Λ) ℂ) :
    bipartiteMatrixToQuasiLocalObservable h (Matrix.leftKroneckerEmbed A) =
      matrixToQuasiLocalObservable α Λ A :=
  SpinSystem.bipartiteMatrixToQuasiLocalObservable_leftKroneckerEmbed (X := fun _ : ℤ ↦ α) h A

theorem bipartiteMatrixToQuasiLocalObservable_rightKroneckerEmbed
    (h : Disjoint Λ Γ) (A : Matrix (Config α Γ) (Config α Γ) ℂ) :
    bipartiteMatrixToQuasiLocalObservable h (Matrix.rightKroneckerEmbed A) =
      matrixToQuasiLocalObservable α Γ A :=
  SpinSystem.bipartiteMatrixToQuasiLocalObservable_rightKroneckerEmbed (X := fun _ : ℤ ↦ α) h A

theorem bipartiteMatrixToQuasiLocalObservable_kronecker
    (h : Disjoint Λ Γ) (A : Matrix (Config α Λ) (Config α Λ) ℂ)
    (B : Matrix (Config α Γ) (Config α Γ) ℂ) :
    bipartiteMatrixToQuasiLocalObservable h (A ⊗ₖ B) =
      matrixToQuasiLocalObservable α Λ A * matrixToQuasiLocalObservable α Γ B :=
  SpinSystem.bipartiteMatrixToQuasiLocalObservable_kronecker (X := fun _ : ℤ ↦ α) h A B

theorem map_range_leftKroneckerEmbed_bipartiteMatrixToQuasiLocalObservable
    (h : Disjoint Λ Γ) :
    (Matrix.leftKroneckerEmbed (m := Config α Λ) (n := Config α Γ)).range.map
      (bipartiteMatrixToQuasiLocalObservable h) = (quasiLocalObservable α Λ).range :=
  SpinSystem.map_range_leftKroneckerEmbed_bipartiteMatrixToQuasiLocalObservable
    (X := fun _ : ℤ ↦ α) h

theorem map_range_rightKroneckerEmbed_bipartiteMatrixToQuasiLocalObservable
    (h : Disjoint Λ Γ) :
    (Matrix.rightKroneckerEmbed (m := Config α Λ) (n := Config α Γ)).range.map
      (bipartiteMatrixToQuasiLocalObservable h) = (quasiLocalObservable α Γ).range :=
  SpinSystem.map_range_rightKroneckerEmbed_bipartiteMatrixToQuasiLocalObservable
    (X := fun _ : ℤ ↦ α) h

end SpinChain
