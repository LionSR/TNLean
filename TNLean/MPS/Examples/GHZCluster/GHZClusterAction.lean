/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import QICLean.Algebra.Matrix.MonomialMatrix
public import TNLean.MPS.Examples.GHZCluster.GHZCluster
public import QICLean.Algebra.Matrix.ComplexOfRing
public import QICLean.Algebra.SpinCover.Basic
import TNLean.MPS.FundamentalTheorem.Compression.SparseEvaluation

/-!
# The GHZ–cluster physical representation and literal action table

The onsite representation and virtual matrices of arXiv:2502.20257,
`example:z4z2`, lines 4481–4489. Physical coordinates are
`|p,s,r⟩ ↔ 4*p + 2*s + r`: the blocked cluster tensor stores its first
factor as the units digit of `q = 2*s + r`. Thus physical qubits 2 and 3 correspond
to the second and first stored cluster factors, respectively.

Only the representation and block covariance are treated here, not L-symbols,
block independence, defect normalization, or gauging.
-/

@[expose] public section

open scoped Matrix BigOperators
open Matrix

namespace MPSTensor

/-- The physical basis permutation for `(a,b)`, obtained by applying
`(X₁ ⊗ X₂) CNOT₁→₂` `a` times and `X₃` `b` times.
Source: arXiv:2502.20257, `example:z4z2`. -/
def z4z2GHZClusterBasisAction (g : ZMod 4 × ZMod 2) (i : Fin 8) : Fin 8 :=
  finProdFinEquiv
    ((![![0, 1, 2, 3], ![3, 2, 0, 1], ![1, 0, 3, 2], ![2, 3, 1, 0]]
      g.1 ((finProdFinEquiv (m := 4) (n := 2)).symm i).1 : Fin 4),
      ((finProdFinEquiv (m := 4) (n := 2)).symm i).2 + (⟨g.2.val, g.2.val_lt⟩ : Fin 2))

private theorem basisAction_zero : ∀ i, z4z2GHZClusterBasisAction 0 i = i := by
  decide +kernel

private theorem basisAction_add : ∀ g h i,
    z4z2GHZClusterBasisAction (g + h) i =
      z4z2GHZClusterBasisAction g (z4z2GHZClusterBasisAction h i) := by
  decide +kernel

/-- The finite permutation representation underlying the onsite symmetry. -/
def z4z2GHZClusterPerm : Multiplicative (ZMod 4 × ZMod 2) →* Equiv.Perm (Fin 8) where
  toFun g :=
    { toFun := z4z2GHZClusterBasisAction g.toAdd
      invFun := z4z2GHZClusterBasisAction (-g.toAdd)
      left_inv i := by
        rw [← basisAction_add]
        exact (congrArg (z4z2GHZClusterBasisAction · i) (neg_add_cancel _)).trans
          (basisAction_zero i)
      right_inv i := by
        rw [← basisAction_add]
        exact (congrArg (z4z2GHZClusterBasisAction · i) (add_neg_cancel _)).trans
          (basisAction_zero i) }
  map_one' := Equiv.ext (by exact basisAction_zero)
  map_mul' g h := Equiv.ext (by exact basisAction_add g.toAdd h.toAdd)

/-- The source's onsite Z₄ × Z₂ representation as eight-dimensional matrices. -/
noncomputable def z4z2GHZClusterAction :
    Multiplicative (ZMod 4 × ZMod 2) →* Matrix (Fin 8) (Fin 8) ℂ where
  toFun g := monomial (z4z2GHZClusterPerm g) (fun _ ↦ 1)
  map_one' := by rw [map_one]; exact monomial_one
  map_mul' g h := by simp [monomial_mul_monomial]

/-- Every physical action matrix is unitary. -/
theorem z4z2GHZClusterAction_unitary (g : Multiplicative (ZMod 4 × ZMod 2)) :
    z4z2GHZClusterAction g ∈ Matrix.unitaryGroup (Fin 8) ℂ :=
  monomial_mem_unitaryGroup _ _ (by simp)

/-- The two rows of the action table of arXiv:2502.20257, lines 4483–4487.
The inner columns are ordered `(0,0),(0,1),(1,0),(1,1),...,(3,1)`;
this is the printed table reordered by the standard product coordinates. -/
noncomputable def z4z2GHZClusterVirtual (g : ZMod 4 × ZMod 2) (x : Fin 2) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (![![![1, (SpinCover.pauli 2)], ![(SpinCover.pauli 0), (SpinCover.pauli 1)],
        ![(SpinCover.pauli 0), (SpinCover.pauli 1)], ![1, (SpinCover.pauli 2)]],
      ![![1, (SpinCover.pauli 2)], ![1, (SpinCover.pauli 2)],
        ![(SpinCover.pauli 0), (SpinCover.pauli 1)], ![(SpinCover.pauli 0), (SpinCover.pauli 1)]]]
      x) g.1 g.2

/-- The action on block labels is parity of the first group coordinate. -/
def z4z2GHZClusterBlockAction (g : ZMod 4 × ZMod 2) (x : Fin 2) : Fin 2 :=
  x + ⟨g.1.val % 2, Nat.mod_lt _ (by decide)⟩

/-! ### Gaussian integer coordinates -/
/-- The inclusion of the Gaussian integers, applied to every entry of a matrix. -/
noncomputable abbrev complexOfGaussian {m n : Type*} (X : Matrix m n GaussianInt) :
    Matrix m n ℂ :=
  Matrix.complexOfRing GaussianInt.toComplex X

/-- The action tensors `z4z2GHZClusterVirtual` over the Gaussian integers. -/
def z4z2GHZClusterVirtualGaussian (g : ZMod 4 × ZMod 2) (x : Fin 2) :
    Matrix (Fin 2) (Fin 2) GaussianInt :=
  let X : Matrix (Fin 2) (Fin 2) GaussianInt := !![0, 1; 1, 0]
  let Y : Matrix (Fin 2) (Fin 2) GaussianInt := !![0, ⟨0, -1⟩; ⟨0, 1⟩, 0]
  let Z : Matrix (Fin 2) (Fin 2) GaussianInt := !![1, 0; 0, -1]
  (![![![1, Z], ![X, Y], ![X, Y], ![1, Z]], ![![1, Z], ![1, Z], ![X, Y], ![X, Y]]] x) g.1 g.2

private theorem complexOfGaussian_fin_two (a b c d : GaussianInt) :
    complexOfGaussian !![a, b; c, d] = !![(a : ℂ), b; c, d] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The Pauli `X` matrix over the Gaussian integers. -/
theorem pauliX_eq_complexOfGaussian : (SpinCover.pauli 0) = complexOfGaussian !![0, 1; 1, 0] := by
  rw [complexOfGaussian_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [SpinCover.pauli_zero]

/-- The Pauli `Z` matrix over the Gaussian integers. -/
theorem pauliZ_eq_complexOfGaussian : (SpinCover.pauli 2) = complexOfGaussian !![1, 0; 0, -1] := by
  rw [complexOfGaussian_fin_two]
  simp [SpinCover.pauli_two]

/-- The action tensors have Gaussian integer entries. -/
theorem z4z2GHZClusterVirtual_eq_complexOfGaussian (g : ZMod 4 × ZMod 2) (x : Fin 2) :
    z4z2GHZClusterVirtual g x = complexOfGaussian (z4z2GHZClusterVirtualGaussian g x) := by
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) = complexOfGaussian 1 :=
    (Matrix.complexOfRing_one _).symm
  have hY : (SpinCover.pauli 1) = complexOfGaussian !![0, ⟨0, -1⟩; ⟨0, 1⟩, 0] := by
    rw [complexOfGaussian_fin_two]
    simp [SpinCover.pauli_one, GaussianInt.toComplex_def]
  obtain ⟨a, b⟩ := g
  rw [z4z2GHZClusterVirtual, h1, pauliX_eq_complexOfGaussian, pauliZ_eq_complexOfGaussian, hY]
  fin_cases x <;> fin_cases a <;> fin_cases b <;> rfl

private theorem clusterBlocked_table (q : Fin 4) :
    clusterBlocked q =
      ![(1 / 2 : ℂ) • !![1, 0; 1, 0], (1 / 2 : ℂ) • !![1, 0; -1, 0],
        (1 / 2 : ℂ) • !![0, 1; 0, 1], (1 / 2 : ℂ) • !![0, -1; 0, 1]] q := by
  fin_cases q <;> simp

/-- Twice the blocked cluster tensor over the Gaussian integers. -/
private def clusterBlockedGaussian : Fin 4 → Matrix (Fin 2) (Fin 2) GaussianInt :=
  ![!![1, 0; 1, 0], !![1, 0; -1, 0], !![0, 1; 0, 1], !![0, -1; 0, 1]]

private theorem clusterBlocked_eq_complexOfGaussian (q : Fin 4) :
    clusterBlocked q = (1 / 2 : ℂ) • complexOfGaussian (clusterBlockedGaussian q) := by
  rw [clusterBlocked_table]
  have h : ∀ (a b c d : GaussianInt),
      (1 / 2 : ℂ) • !![(a : ℂ), b; c, d] = (1 / 2 : ℂ) • complexOfGaussian !![a, b; c, d] :=
    fun a b c d => congrArg _ (complexOfGaussian_fin_two a b c d).symm
  fin_cases q
  · exact Eq.trans (by simp) (h 1 0 1 0)
  · exact Eq.trans (by simp) (h 1 0 (-1) 0)
  · exact Eq.trans (by simp) (h 0 1 0 1)
  · exact Eq.trans (by simp) (h 0 (-1) 0 1)

private theorem block_table (x : Fin 2) (i : Fin 8) :
    z4z2GHZClusterBlock x i =
      if ((finProdFinEquiv (m := 2) (n := 4)).symm i).1 = x then
        clusterBlocked ((finProdFinEquiv (m := 2) (n := 4)).symm i).2 else 0 := by
  simpa using z4z2GHZClusterBlock_apply x
    ((finProdFinEquiv (m := 2) (n := 4)).symm i).1
    ((finProdFinEquiv (m := 2) (n := 4)).symm i).2

private theorem z4z2GHZClusterBlock_eq_complexOfGaussian (x : Fin 2) (i : Fin 8) :
    z4z2GHZClusterBlock x i = (1 / 2 : ℂ) • complexOfGaussian
      (if ((finProdFinEquiv (m := 2) (n := 4)).symm i).1 = x then
        clusterBlockedGaussian ((finProdFinEquiv (m := 2) (n := 4)).symm i).2 else 0) := by
  rw [block_table]
  split_ifs
  · exact clusterBlocked_eq_complexOfGaussian _
  · exact ((congrArg _ (Matrix.complexOfRing_zero _)).trans (smul_zero _)).symm

/-- Every literal action tensor is Hermitian. -/
theorem z4z2GHZClusterVirtual_adjoint (g : ZMod 4 × ZMod 2) (x : Fin 2) :
    (z4z2GHZClusterVirtual g x)ᴴ = z4z2GHZClusterVirtual g x := by
  have h : ∀ (g : ZMod 4 × ZMod 2) (x : Fin 2),
      (z4z2GHZClusterVirtualGaussian g x)ᴴ = z4z2GHZClusterVirtualGaussian g x := by
    decide +kernel
  rw [z4z2GHZClusterVirtual_eq_complexOfGaussian]
  ext i j
  exact (GaussianInt.toComplex_star _).symm.trans
    (congrArg GaussianInt.toComplex (congrFun (congrFun (h g x) i) j))

/-- Exact covariance for all sixteen virtual matrices in the printed table.
The physical index is transported forward by the onsite permutation.
Source: arXiv:2502.20257, `example:z4z2`, lines 4481–4487. -/
theorem z4z2GHZClusterBlock_transport (g : ZMod 4 × ZMod 2) (x : Fin 2) (i : Fin 8) :
    z4z2GHZClusterBlock (z4z2GHZClusterBlockAction g x)
        (z4z2GHZClusterBasisAction g i) =
      z4z2GHZClusterVirtual g x * z4z2GHZClusterBlock x i *
        (z4z2GHZClusterVirtual g x)ᴴ := by
  have h : ∀ (g : ZMod 4 × ZMod 2) (x : Fin 2) (i : Fin 8),
      (if ((finProdFinEquiv (m := 2) (n := 4)).symm (z4z2GHZClusterBasisAction g i)).1 =
          z4z2GHZClusterBlockAction g x then
        clusterBlockedGaussian
          ((finProdFinEquiv (m := 2) (n := 4)).symm (z4z2GHZClusterBasisAction g i)).2 else 0) =
      z4z2GHZClusterVirtualGaussian g x *
        (if ((finProdFinEquiv (m := 2) (n := 4)).symm i).1 = x then
          clusterBlockedGaussian ((finProdFinEquiv (m := 2) (n := 4)).symm i).2 else 0) *
        z4z2GHZClusterVirtualGaussian g x := by
    decide_sparse
  rw [z4z2GHZClusterVirtual_adjoint, z4z2GHZClusterBlock_eq_complexOfGaussian,
    z4z2GHZClusterBlock_eq_complexOfGaussian, z4z2GHZClusterVirtual_eq_complexOfGaussian, h,
    Matrix.mul_smul, Matrix.smul_mul, ← Matrix.complexOfRing_mul, ← Matrix.complexOfRing_mul]

/-- Three-qubit coordinates, with the source's qubit order. -/
def z4z2GHZClusterIndex (p s r : Fin 2) : Fin 8 :=
  finProdFinEquiv (p, finProdFinEquiv (s, r))

/-- The source generators and the square of the first generator, stated on
computational basis columns. These are precisely `(X₁⊗X₂) CNOT₁→₂`, `X₃`,
and `X₂`, respectively (arXiv:2502.20257, lines 4481 and 4489). -/
theorem z4z2GHZClusterAction_generators (p s r : Fin 2) (i : Fin 8) :
    (z4z2GHZClusterAction (.ofAdd (1, 0)) i (z4z2GHZClusterIndex p s r) =
      if i = z4z2GHZClusterIndex (p + 1) (s + p + 1) r then 1 else 0) ∧
    (z4z2GHZClusterAction (.ofAdd (0, 1)) i (z4z2GHZClusterIndex p s r) =
      if i = z4z2GHZClusterIndex p s (r + 1) then 1 else 0) ∧
    (z4z2GHZClusterAction (.ofAdd (2, 0)) i (z4z2GHZClusterIndex p s r) =
      if i = z4z2GHZClusterIndex p (s + 1) r then 1 else 0) := by
  have h : ∀ p s r,
      z4z2GHZClusterBasisAction (1, 0) (z4z2GHZClusterIndex p s r) =
        z4z2GHZClusterIndex (p + 1) (s + p + 1) r ∧
      z4z2GHZClusterBasisAction (0, 1) (z4z2GHZClusterIndex p s r) =
        z4z2GHZClusterIndex p s (r + 1) ∧
      z4z2GHZClusterBasisAction (2, 0) (z4z2GHZClusterIndex p s r) =
        z4z2GHZClusterIndex p (s + 1) r := by decide
  simp [z4z2GHZClusterAction, monomial_apply, z4z2GHZClusterPerm,
    (h p s r).1, (h p s r).2.1, (h p s r).2.2]

/-- The exact table in the paper's printed column order, with no projective
replacement of Y by a real Pauli product. -/
theorem z4z2GHZClusterVirtual_table :
    (fun x : Fin 2 ↦ ![z4z2GHZClusterVirtual (0, 0) x,
      z4z2GHZClusterVirtual (2, 0) x, z4z2GHZClusterVirtual (0, 1) x,
      z4z2GHZClusterVirtual (2, 1) x, z4z2GHZClusterVirtual (1, 0) x,
      z4z2GHZClusterVirtual (3, 0) x, z4z2GHZClusterVirtual (1, 1) x,
      z4z2GHZClusterVirtual (3, 1) x]) =
    ![![1, (SpinCover.pauli 0), (SpinCover.pauli 2), (SpinCover.pauli 1), (SpinCover.pauli 0), 1,
        (SpinCover.pauli 1), (SpinCover.pauli 2)],
      ![1, (SpinCover.pauli 0), (SpinCover.pauli 2), (SpinCover.pauli 1), 1, (SpinCover.pauli 0),
        (SpinCover.pauli 2), (SpinCover.pauli 1)]] := by
  funext x
  fin_cases x <;> rfl

/-- All virtual representatives in the literal table are involutions. -/
theorem z4z2GHZClusterVirtual_sq (g : ZMod 4 × ZMod 2) (x : Fin 2) :
    z4z2GHZClusterVirtual g x * z4z2GHZClusterVirtual g x = 1 := by
  have h : ∀ (g : ZMod 4 × ZMod 2) (x : Fin 2),
      z4z2GHZClusterVirtualGaussian g x * z4z2GHZClusterVirtualGaussian g x = 1 := by
    decide_sparse
  rw [z4z2GHZClusterVirtual_eq_complexOfGaussian, ← Matrix.complexOfRing_mul, h,
    Matrix.complexOfRing_one]

/-- The onsite matrix action on each block is given by the literal
virtual representative, while its block label changes by parity of `a`.
This is the block action claim of arXiv:2502.20257, `example:z4z2`;
no normalization claim about defect tensors is made here. -/
theorem z4z2GHZClusterBlock_covariance (g : Multiplicative (ZMod 4 × ZMod 2))
    (x : Fin 2) (i : Fin 8) :
    twistedTensor (z4z2GHZClusterBlock x) z4z2GHZClusterAction g i =
      z4z2GHZClusterVirtual g.toAdd x *
        z4z2GHZClusterBlock (z4z2GHZClusterBlockAction g.toAdd x) i *
        (z4z2GHZClusterVirtual g.toAdd x)ᴴ := by
  obtain ⟨j, rfl⟩ := (z4z2GHZClusterPerm g).surjective i
  have htw : twistedTensor (z4z2GHZClusterBlock x) z4z2GHZClusterAction g
      (z4z2GHZClusterPerm g j) = z4z2GHZClusterBlock x j := by
    simp [twistedTensor, z4z2GHZClusterAction, monomial_apply,
      (z4z2GHZClusterPerm g).injective.eq_iff]
  rw [htw]
  change _ = _ * z4z2GHZClusterBlock _ (z4z2GHZClusterBasisAction g.toAdd j) * _
  rw [z4z2GHZClusterBlock_transport, z4z2GHZClusterVirtual_adjoint]
  simp only [← mul_assoc, z4z2GHZClusterVirtual_sq, one_mul]
  rw [mul_assoc, z4z2GHZClusterVirtual_sq, mul_one]

/-- On the unbroken subgroup `(2a,b)`, the table is the cluster
projective representation with swapped physical coordinates and the literal
phase `-i` at `(a,b)=(1,1)`. In particular the Y entries are not the real
product ZX. Source: arXiv:2502.20257, line 4489. -/
theorem z4z2GHZClusterVirtual_stabilizer (a b : ZMod 2) (x : Fin 2) :
    z4z2GHZClusterVirtual (2 * (a.val : ZMod 4), b) x =
      (if a = 1 ∧ b = 1 then -Complex.I else 1) •
        (clusterProjRep.X (.ofAdd (b, a)) : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hv : ∀ (a b : ZMod 2) (x : Fin 2),
      z4z2GHZClusterVirtual (2 * (a.val : ZMod 4), b) x =
        if a = 0 then (if b = 0 then 1 else (SpinCover.pauli 2))
        else (if b = 0 then (SpinCover.pauli 0) else (SpinCover.pauli 1)) := by
    intro a b x
    fin_cases a <;> fin_cases b <;> fin_cases x <;> rfl
  rw [hv]
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;>
    norm_num [SpinCover.pauli_one, clusterProjRep, clusterRepX,
      SpinCover.pauli_zero, SpinCover.pauli_two, Matrix.one_fin_two]

end MPSTensor
