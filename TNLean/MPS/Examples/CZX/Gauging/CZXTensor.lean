/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.CZX.Gauging.CZXGaussCircuitTuple
public import TNLean.MPS.Operator.Unitary.Basic
import TNLean.MPS.Operator.Periodic.OperatorCyclicSum
import QICLean.Algebra.Matrix.MatrixSingleSpan
import QICLean.Algebra.Combinatorics.GeneralizeDecide

/-!
# The exact FBC25 CZX matrix product unitary

The shared bond-two tensor is the once-blocked, Z-decorated tensor of
arXiv:2502.20257, `eq:MPU_CZX` (lines 4503–4547). The weight in `eq:CZ`
and `eq:deltas` (lines 3795–3851) is the unnormalized Hadamard weight
`W = √2 H`. Thus this is not the block of the normalized tensor printed in
arXiv:1703.09188, lines 1906–1943: if that tensor is P, the present tensor is
`(Z ⊗ Z)` acting on the two-site blocking of `√2 • P`. The output Z gates are
part of the 2025 diagram.

We use exactly the two-bit ordering of `CZX.siteBits`. No GHZ, fusion,
defect, injectivity or classification assertion is made here.

## Injectivity of the exact FBC25 CZX tensor

The once-blocked tensor in arXiv:2502.20257, `eq:MPU_CZX`
(lines 4505–4547), is injective. We use the shared tensor, including its
output Z gates and unnormalized Hadamard weights, not the normalized
2017 tensor (see `docs/paper-gaps/mpu_czx_tensor_normalization.tex`).

Writing $B_{ij}$ for its physical letters and $E_{ij}$ for the bond matrix
units, the four identities are
$E_{00}=(B_{03}-B_{12})/2$, $E_{01}=(B_{03}+B_{12})/2$,
$E_{10}=-(B_{21}+B_{30})/2$, and $E_{11}=(B_{30}-B_{21})/2$.
They show that the physical letters span the full bond matrix algebra.
-/

@[expose] public section

section

noncomputable section

open scoped BigOperators

namespace MPOTensor.CZX

/-- The corrected and output-Z-decorated one-qubit constituent of FBC25
`eq:MPU_CZX`; its Hadamard weight is unnormalized (`eq:CZ`, `eq:deltas`). -/
def decoratedSiteTensor : MPOTensor 2 2 :=
  fun (u, d) l r ↦ if u = 1 - (d : ZMod 2) ∧ l = u then
    (-1 : ℂ) ^ (u.val + l.val * r.val) else 0

/-- The single shared CZX tensor, FBC25 `eq:MPU_CZX`, lines 4503–4547.
Uses the existing two-site physical blocking, in the ordering `2a+b`.
Unlike the tensor printed in arXiv:1703.09188, lines 1906–1943, the
constituent uses `√2 H` and an output Z gate. -/
def tensor : MPOTensor 4 2 :=
  reindexPhysical (finProdFinEquiv.symm.trans (finTwoArrowEquiv (Fin 2)).symm)
    (decoratedSiteTensor.blockOp 2)

/-- Both matter bits complemented, in the established site encoding. -/
def complementSite : Equiv.Perm (Fin 4) :=
  siteBits.trans ((Equiv.prodCongr (Equiv.subLeft (1 : ZMod 2))
    (Equiv.subLeft (1 : ZMod 2))).trans siteBits.symm)

/-- Complement every matter bit in the periodic configuration. -/
def complement (N : ℕ) : Equiv.Perm (Fin N → Fin 4) :=
  Equiv.piCongrRight fun _ ↦ complementSite

/-- The local integer exponent `a+b+ab+br` in FBC25 `eq:MPU_CZX`.
Bit values are natural numbers, so no parity representative is implicit. -/
def edgeExponent (i : Fin 4) (r : Fin 2) : ℕ :=
  (siteBits i).1.val + (siteBits i).2.val +
    (siteBits i).1.val * (siteBits i).2.val + (siteBits i).2.val * r.val

/-- A letter of the once-blocked CZX tensor is the product of two decorated site letters. -/
theorem tensor_apply_pair (i j : Fin 4) :
    tensor (i, j) =
      decoratedSiteTensor (((finProdFinEquiv (m := 2) (n := 2)).symm i).1,
          ((finProdFinEquiv (m := 2) (n := 2)).symm j).1) *
        decoratedSiteTensor (((finProdFinEquiv (m := 2) (n := 2)).symm i).2,
          ((finProdFinEquiv (m := 2) (n := 2)).symm j).2) := by
  simp [tensor, reindexPhysical]

/-- The displayed bond-two coordinates of FBC25 `eq:MPU_CZX`. -/
theorem tensor_apply (i j : Fin 4) (l r : Fin 2) :
    tensor (i, j) l r =
      if i = complementSite j ∧ l = (show Fin 2 from (siteBits i).1) then
        (-1 : ℂ) ^ edgeExponent i r else 0 := by
  let D : Fin 2 × Fin 2 → Fin 2 → Fin 2 → ℤ := fun (u, d) l r ↦
    if u = 1 - (d : ZMod 2) ∧ l = u then (-1) ^ (u.val + l.val * r.val) else 0
  have hD : ∀ p l r, decoratedSiteTensor p l r = (D p l r : ℂ) := fun p l r ↦ by
    simp only [D, decoratedSiteTensor, Int.cast_ite, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_zero]
  have h : ∀ (i j : Fin 4) (l r : Fin 2),
      ∑ m, D (((finProdFinEquiv (m := 2) (n := 2)).symm i).1,
          ((finProdFinEquiv (m := 2) (n := 2)).symm j).1) l m *
        D (((finProdFinEquiv (m := 2) (n := 2)).symm i).2,
          ((finProdFinEquiv (m := 2) (n := 2)).symm j).2) m r =
      if i = complementSite j ∧ l = (show Fin 2 from (siteBits i).1) then
        (-1) ^ edgeExponent i r else 0 := by
    decide +kernel
  rw [tensor_apply_pair, Matrix.mul_apply]
  simp only [hD]
  exact_mod_cast congrArg (Int.cast : ℤ → ℂ) (h i j l r)

/-- FBC25 `eq:MPU_CZX` written with the six individual binary coordinates.
The three conditions are the three Kronecker deltas in the diagram. -/
theorem tensor_apply_bits (a b c d l r : ZMod 2) :
    tensor (siteBits.symm (a, b), siteBits.symm (c, d)) l r =
      if a = 1 - c ∧ b = 1 - d ∧ l = a then
        (-1 : ℂ) ^ (a.val + b.val + a.val * b.val + b.val * r.val) else 0 := by
  refine (tensor_apply (siteBits.symm (a, b)) (siteBits.symm (c, d)) l r).trans ?_
  have hc : (siteBits.symm (a, b) = complementSite (siteBits.symm (c, d)) ∧
      l = (show Fin 2 from (siteBits (siteBits.symm (a, b))).1)) ↔
      (a = 1 - c ∧ b = 1 - d ∧ l = a) := by
    generalize_decide a, b, c, d, l
  have he : edgeExponent (siteBits.symm (a, b)) r =
      a.val + b.val + a.val * b.val + b.val * r.val := by
    unfold edgeExponent
    rw [Equiv.apply_symm_apply]
    rfl
  exact ite_congr (propext hc) (fun _ ↦ congrArg (fun n ↦ (-1 : ℂ) ^ n) he) (fun _ ↦ rfl)

/-- The exponent summed around a periodic chain, with cyclic successor `j+1`. -/
def cyclicExponent {N : ℕ} [NeZero N] (s : Fin N → Fin 4) : ℕ :=
  ∑ j, edgeExponent (s j) (siteBits (s (j + 1))).1

/-- Exact all-positive-length cyclic contraction of FBC25 `eq:MPU_CZX`.
The output configuration supplies the displayed exponent. -/
theorem mpo_tensor_apply {N : ℕ} [NeZero N] (s t : Fin N → Fin 4) :
    mpo tensor N s t = if s = complement N t then
      (-1 : ℂ) ^ cyclicExponent s else 0 := by
  rw [mpo_apply_of_forced_left_bond tensor_apply, cyclicExponent, ← Finset.prod_pow_eq_pow_sum]
  rfl

/-- Monomial form with the phase attached to the input column. It is evaluated
on the complemented input, so no extraneous length-dependent phase occurs. -/
theorem mpo_tensor {N : ℕ} [NeZero N] :
    mpo tensor N = Matrix.monomial (complement N)
      (fun t ↦ (-1 : ℂ) ^ cyclicExponent (complement N t)) := by
  ext s t
  rw [mpo_tensor_apply, Matrix.monomial_apply]
  split_ifs with h
  · rw [h]
  · rfl

/-- The FBC25 CZX operator is unitary at every positive blocked length,
including one (stronger than the `IsMPU` length requirement). -/
theorem mpo_tensor_mem_unitaryGroup {N : ℕ} [NeZero N] :
    mpo tensor N ∈ Matrix.unitaryGroup (Fin N → Fin 4) ℂ := by
  rw [mpo_tensor]
  refine Matrix.monomial_mem_unitaryGroup _ _ fun t ↦ ?_
  rw [star_pow, star_neg, star_one, ← mul_pow]
  simp

/-- The exact shared FBC25 tensor is an MPU. -/
theorem tensor_isMPU : IsMPU tensor := by
  intro N hN
  let : NeZero N := ⟨by omega⟩
  exact mpo_tensor_mem_unitaryGroup

end MPOTensor.CZX
end

end

section

noncomputable section

open scoped BigOperators

namespace MPOTensor.CZX

private theorem single_eq_tensor_combination (i j : Fin 2) :
    Matrix.single i j (1 : ℂ) =
      (if i = 0 then (1 / 2 : ℂ) else -1 / 2) •
        tensor (if i = 0 then 0 else 2, if i = 0 then 3 else 1) +
      (if j = 0 then (-1 / 2 : ℂ) else 1 / 2) •
        tensor (if i = 0 then 1 else 3, if i = 0 then 2 else 0) := by
  let T : Fin 4 → Fin 4 → Fin 2 → Fin 2 → ℤ := fun u d l r ↦
    if u = complementSite d ∧ l = (show Fin 2 from (siteBits u).1) then
      (-1) ^ edgeExponent u r else 0
  have hT : ∀ u d l r, tensor (u, d) l r = (T u d l r : ℂ) := fun u d l r ↦ by
    simp only [T, tensor_apply, Int.cast_ite, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_zero]
  have h : ∀ i j l r : Fin 2, 2 * (if i = l ∧ j = r then 1 else 0) =
      (if i = 0 then 1 else -1) * T (if i = 0 then 0 else 2) (if i = 0 then 3 else 1) l r +
        (if j = 0 then -1 else 1) * T (if i = 0 then 1 else 3) (if i = 0 then 2 else 0) l r := by
    decide +kernel
  ext l r
  have h := congrArg (Int.cast : ℤ → ℂ) (h i j l r)
  push_cast at h
  simp only [Matrix.add_apply, Matrix.smul_apply, hT, Matrix.single_apply, smul_eq_mul]
  rw [show (if i = 0 then (1 / 2 : ℂ) else -1 / 2) = (if i = 0 then 1 else -1) / 2 by
      split_ifs <;> rfl,
    show (if j = 0 then (-1 / 2 : ℂ) else 1 / 2) = (if j = 0 then -1 else 1) / 2 by
      split_ifs <;> rfl]
  linear_combination h / 2

/-- The once-blocked CZX tensor is injective, as asserted immediately before
arXiv:2502.20257, `eq:MPU_CZX` (lines 4505–4547). Its four nonzero physical
letters span all bond matrix units by half-sums and half-differences. -/
theorem tensor_isInjective : Kraus.IsInjective tensor := by
  rw [Kraus.IsInjective]
  let S := Submodule.span ℂ (Set.range tensor)
  have hletter (i j : Fin 4) : tensor (i, j) ∈ S := Submodule.subset_span ⟨(i, j), rfl⟩
  have hunit (i j : Fin 2) : Matrix.single i j (1 : ℂ) ∈ S := by
    rw [single_eq_tensor_combination]
    exact S.add_mem (S.smul_mem _ (hletter _ _)) (S.smul_mem _ (hletter _ _))
  exact Submodule.eq_top_of_forall_single_mem S hunit

end MPOTensor.CZX
end

end
