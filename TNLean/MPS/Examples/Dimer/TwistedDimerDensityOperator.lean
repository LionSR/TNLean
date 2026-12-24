/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.Dimer.TwistedDimerMPDO
public import QICLean.Algebra.Kronecker.PiKronecker
import QICLean.Algebra.Combinatorics.IndexInduction
import TNLean.MPS.FundamentalTheorem.Compression.AssemblyLemmas
import TNLean.MPS.Operator.PairAlphabet
import Mathlib.Analysis.Matrix.Order

/-!
# Positivity of the $\mathbb Z_2$-twisted quantum dimer

**Scope: the closed operator family.**  This file proves that the
$\mathbb Z_2$-twisted quantum dimer `T` of `TNLean.MPS.Examples.Dimer.TwistedDimer` is a
matrix product density operator: the operator it generates on a ring of `N`
sites is positive semidefinite for every positive `N`.  The tensor is a project
example motivated by the length-dependence question after Theorem 4.14 of
arXiv:1606.00608 (lines 995--1010); it is not a tensor stated in that source.

## Main definitions

* `unitTensor` — the bond-four tensors whose letter at a pair of indices is a
  single matrix unit, the common shape of the horizontal blocks of `T` and of
  its flag sectors.

## Main results

* `mpo_unitTensor_apply` — the closed-chain entry formula for a matrix-unit
  tensor: the cyclic bond-matching indicator times the product of the
  coefficients;
* `mpo_T_eq_sum_block` — the closed operator is the sum of those of the two
  horizontal blocks;
* `mpo_T_entry_formula` — the closed-chain entry formula: the matrix element of
  the closed operator at a pair of physical strings is the cyclic bond-matching
  indicator times the sum over the two horizontal block labels of the product
  of the one-site coefficients;
* `mpo_T_eq_smul_hadamard` — the resulting Schur-product factorization of the
  closed operator;
* `T_isMPDO` — the closed operator is positive semidefinite on every ring of
  positive length.

## The argument

The tensor is the direct sum of its two horizontal blocks $k = 0, 1$, and every
letter of a block is a multiple of a matrix unit.  A product of letters of a
block vanishes unless consecutive letters match on their bond bits; closing the
trace adds the wraparound match, so the closed operator entry is the cyclic
bond-matching indicator times $\sum_k\prod_n\text{coefficient}$.

The one-site coefficient is half of $C_k[l,l']\,(\tau_k)_{ff}\,\delta_{ff'}$,
which is the entry of the four-by-four matrix `gLoc k` at the pairs
(flag bit, left bit) read off the two physical indices.  So the coefficient
product over the ring is $2^{-N}$ times an entry of the $N$-fold Kronecker
power `gPow k N`, and the closed operator is $2^{-N}$ times the Hadamard
product of the rank-one bond-matching indicator with the pullback of
`gPow 0 N + gPow 1 N`.  The Schur product theorem reduces positivity to
positive semidefiniteness of that sum of Kronecker powers.

The sum of the two Kronecker powers is not a Kronecker power itself, so it is
handled together with the difference: peeling the last site off the ring gives
$$
  g_0^{\otimes(N+1)} \pm g_1^{\otimes(N+1)}
    = \tfrac12\Bigl[(g_0^{\otimes N} + g_1^{\otimes N})\otimes(g_0 \pm g_1)
      + (g_0^{\otimes N} - g_1^{\otimes N})\otimes(g_0 \mp g_1)\Bigr],
$$
and both local combinations $g_0 \pm g_1$ are positive semidefinite: each is
block diagonal in the flag bit, with the rank-one blocks
$\tfrac74\,\lvert{+}\rangle\langle{+}\rvert$ and
$\tfrac14\,\lvert{-}\rangle\langle{-}\rvert$ in the two flag sectors, the
sectors being exchanged between the sum and the difference.  The induction
therefore proves the two statements simultaneously.

## References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2017] arXiv:1606.00608,
  Section 4, equation `eq:III_MPDOform`, lines 623--630 (matrix product density
  operators) and lines 995--1010 (the length-dependence question motivating this
  project example)
-/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

noncomputable section

namespace MPOTensor.TwistedDimer

/-! ### The bond-matching conditions -/

/-- The **open bond-matching condition** on a physical string of positive
length: the right bit of each letter is the left bit of the next one along the
segment.  A product of letters of a matrix-unit tensor vanishes unless its ket and
bra strings both satisfy it (`evalWord_unitTensor_ofFn`).

Project example; not from CPSV16. -/
def IsOpenBondMatched {n : ℕ} (σ : Fin (n + 1) → Fin 8) : Prop :=
  ∀ i : Fin n, IsBondMatchedPair (σ i.castSucc) (σ i.succ)

/-- The open bond-matching condition is a finite conjunction of equalities of
bits, hence decidable. -/
instance decidableIsOpenBondMatched {n : ℕ} (σ : Fin (n + 1) → Fin 8) :
    Decidable (IsOpenBondMatched σ) :=
  inferInstanceAs (Decidable (∀ i : Fin n, IsBondMatchedPair (σ i.castSucc) (σ i.succ)))

/-- The **cyclic bond-matching condition** on a physical string: the right bit
of each letter is the left bit of the next one around the ring, with the
successor given by `finRotate`.  It is the open condition together with the
wraparound step (`isCyclicBondMatched_succ`).

Project example; not from CPSV16. -/
def IsCyclicBondMatched (N : ℕ) (σ : Fin N → Fin 8) : Prop :=
  ∀ n : Fin N, IsBondMatchedPair (σ n) (σ (finRotate N n))

/-- The cyclic bond-matching condition is a finite conjunction of equalities of
bits, hence decidable. -/
instance decidableIsCyclicBondMatched (N : ℕ) (σ : Fin N → Fin 8) :
    Decidable (IsCyclicBondMatched N σ) :=
  inferInstanceAs (Decidable (∀ n : Fin N, IsBondMatchedPair (σ n) (σ (finRotate N n))))

/-- Peeling the first site off the open bond-matching condition: the condition
on a string of length at least two is the match across the first bond together
with the condition on the tail. -/
lemma isOpenBondMatched_succ {n : ℕ} (σ : Fin (n + 2) → Fin 8) :
    IsOpenBondMatched σ ↔
      IsBondMatchedPair (σ 0) (σ (Fin.succ 0)) ∧ IsOpenBondMatched (fun i => σ i.succ) := by
  rw [IsOpenBondMatched, IsOpenBondMatched, Fin.forall_fin_succ]
  simp only [Fin.castSucc_zero, Fin.succ_castSucc]

/-- The cyclic bond-matching condition is the open condition on the segment
together with the wraparound match from the last letter back to the first. -/
lemma isCyclicBondMatched_succ {n : ℕ} (σ : Fin (n + 1) → Fin 8) :
    IsCyclicBondMatched (n + 1) σ ↔
      IsOpenBondMatched σ ∧ IsBondMatchedPair (σ (Fin.last n)) (σ 0) := by
  rw [IsCyclicBondMatched, Fin.forall_fin_succ', IsOpenBondMatched]
  simp only [Fin.finRotate_succ_castSucc, finRotate_last]

/-! ### The open-chain product of letters -/

/-- The tensor with eight-valued physical indices and bond dimension four whose
letter at the pair `(i, j)` is the matrix unit at the left bits over the right
bits, with coefficient `c i j`.  The horizontal blocks of the twisted dimer and
its flag sectors are all of this shape.

Project example; not from CPSV16. -/
def unitTensor (c : Fin 8 → Fin 8 → ℂ) : MPOTensor 8 4 := fun (i, j) =>
  Matrix.single (finProdFinEquiv (bitL i, bitL j)) (finProdFinEquiv (bitR i, bitR j)) (c i j)

/-- The horizontal block `k` of the twisted dimer is the matrix-unit tensor of
its one-site coefficients. -/
lemma block_eq_unitTensor (k : Fin 2) : block k = unitTensor (coef k) := rfl

/-- A matrix unit with row index a pair of right bits and column index an
arbitrary pair, multiplied on the left by a letter of a matrix-unit tensor,
is again a matrix unit or zero according to the bond-matching condition. -/
lemma unitTensor_mul_single (c : Fin 8 → Fin 8 → ℂ) (i j : Fin 8) (l l' r r' : Fin 2)
    (u : ℂ) :
    unitTensor c (i, j) * Matrix.single (finProdFinEquiv (l, l')) (finProdFinEquiv (r, r')) u =
      if bitR i = l ∧ bitR j = l' then
        Matrix.single (finProdFinEquiv (bitL i, bitL j)) (finProdFinEquiv (r, r')) (c i j * u)
      else 0 := by
  unfold unitTensor
  dsimp only
  by_cases h : bitR i = l ∧ bitR j = l'
  · obtain ⟨h1, h2⟩ := h
    rw [ite_eq_left ⟨h1, h2⟩, h1, h2, Matrix.single_mul_single_same]
  · rw [ite_eq_right h, Matrix.single_mul_single_of_ne]
    intro heq
    exact h (by simpa [Prod.mk.injEq] using finProdFinEquiv.injective heq)

/-- **Open-chain product formula for matrix-unit tensors.**  The ordered
product of the letters along a pair of words vanishes unless both words
satisfy the open bond-matching condition, in which case it is the single matrix
unit whose row is read off the left bits of the first letters, whose column is
read off the right bits of the last letters, and whose coefficient is the
product of the coefficients.

Project example; not from CPSV16. -/
lemma evalWord_unitTensor_ofFn (c : Fin 8 → Fin 8 → ℂ) :
    ∀ (n : ℕ) (σ τ : Fin (n + 1) → Fin 8),
      evalWord (unitTensor c) (List.ofFn σ) (List.ofFn τ) =
        if IsOpenBondMatched σ ∧ IsOpenBondMatched τ then
          Matrix.single (finProdFinEquiv (bitL (σ 0), bitL (τ 0)))
            (finProdFinEquiv (bitR (σ (Fin.last n)), bitR (τ (Fin.last n))))
            (∏ i : Fin (n + 1), c (σ i) (τ i))
        else 0 := by
  intro n
  induction n with
  | zero =>
      intro σ τ
      have hopen : ∀ ρ : Fin 1 → Fin 8, IsOpenBondMatched ρ := fun ρ i => i.elim0
      rw [ite_eq_left ⟨hopen σ, hopen τ⟩]
      simp only [List.ofFn_succ, List.ofFn_zero, evalWord_cons, evalWord_nil, mul_one,
        Fin.last_zero, Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
      rfl
  | succ n ih =>
      intro σ τ
      rw [List.ofFn_succ, List.ofFn_succ (f := τ), evalWord_cons,
        ih (fun i => σ i.succ) (fun i => τ i.succ)]
      by_cases hs : IsOpenBondMatched (fun i => σ i.succ) ∧ IsOpenBondMatched (fun i => τ i.succ)
      · rw [ite_eq_left hs, unitTensor_mul_single]
        by_cases hg : bitR (σ 0) = bitL (σ (Fin.succ 0)) ∧ bitR (τ 0) = bitL (τ (Fin.succ 0))
        · rw [ite_eq_left hg, ite_eq_left ⟨
              (isOpenBondMatched_succ σ).2 ⟨hg.1, hs.1⟩,
              (isOpenBondMatched_succ τ).2 ⟨hg.2, hs.2⟩⟩]
          conv_rhs => rw [Fin.prod_univ_succ]
          rw [Fin.succ_last]
        · rw [ite_eq_right hg, ite_eq_right]
          rintro ⟨hcσ, hcτ⟩
          exact hg ⟨((isOpenBondMatched_succ σ).1 hcσ).1, ((isOpenBondMatched_succ τ).1 hcτ).1⟩
      · rw [ite_eq_right hs, mul_zero, ite_eq_right]
        rintro ⟨hcσ, hcτ⟩
        exact hs ⟨((isOpenBondMatched_succ σ).1 hcσ).2, ((isOpenBondMatched_succ τ).1 hcτ).2⟩

/-! ### The closed-chain entry formula -/

/-- The indicator matrix of the cyclic bond-matching condition: the entry at a
pair of physical strings is one when both strings satisfy the condition and
zero otherwise.  It is the outer product of the indicator vector of the
condition with itself, hence rank one and positive semidefinite
(`chainIndicator_posSemidef`).

Project example; not from CPSV16. -/
def chainIndicator (N : ℕ) : Matrix (Fin N → Fin 8) (Fin N → Fin 8) ℂ :=
  Matrix.of fun σ τ => if IsCyclicBondMatched N σ ∧ IsCyclicBondMatched N τ then (1 : ℂ) else 0

/-- The chain indicator is the outer product of the indicator vector of the
cyclic bond-matching condition with itself, hence positive semidefinite. -/
lemma chainIndicator_posSemidef (N : ℕ) : (chainIndicator N).PosSemidef := by
  convert Matrix.posSemidef_vecMulVec_self_star fun σ =>
    if IsCyclicBondMatched N σ then (1 : ℂ) else 0
  ext σ τ
  by_cases hσ : IsCyclicBondMatched N σ <;> by_cases hτ : IsCyclicBondMatched N τ <;>
    simp [chainIndicator, Matrix.vecMulVec_apply, hσ, hτ]

/-- **Closed-chain entry formula for matrix-unit tensors.**  For a positive
chain length, the matrix element of the closed operator at a pair of words is
the cyclic bond-matching indicator times the product of the coefficients along
the ring.

Project example; not from CPSV16. -/
theorem mpo_unitTensor_apply (c : Fin 8 → Fin 8 → ℂ) {N : ℕ} (hN : 0 < N)
    (σ τ : Fin N → Fin 8) :
    mpo (unitTensor c) N σ τ = chainIndicator N σ τ * ∏ n : Fin N, c (σ n) (τ n) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  simp only [mpo_apply, mpoMatrixEntry]
  rw [evalWord_unitTensor_ofFn c n σ τ]
  by_cases hopen : IsOpenBondMatched σ ∧ IsOpenBondMatched τ
  · rw [ite_eq_left hopen]
    by_cases hw : IsBondMatchedPair (σ (Fin.last n)) (σ 0) ∧
        IsBondMatchedPair (τ (Fin.last n)) (τ 0)
    · have hchain : IsCyclicBondMatched (n + 1) σ ∧ IsCyclicBondMatched (n + 1) τ :=
        ⟨(isCyclicBondMatched_succ σ).2 ⟨hopen.1, hw.1⟩,
          (isCyclicBondMatched_succ τ).2 ⟨hopen.2, hw.2⟩⟩
      rw [chainIndicator, Matrix.of_apply, ite_eq_left hchain, one_mul]
      rw [show finProdFinEquiv (bitR (σ (Fin.last n)), bitR (τ (Fin.last n))) =
          finProdFinEquiv (bitL (σ 0), bitL (τ 0)) from by rw [hw.1, hw.2]]
      exact Matrix.trace_single_eq_same _ _
    · have hchain : ¬ (IsCyclicBondMatched (n + 1) σ ∧ IsCyclicBondMatched (n + 1) τ) := fun h =>
        hw ⟨((isCyclicBondMatched_succ σ).1 h.1).2, ((isCyclicBondMatched_succ τ).1 h.2).2⟩
      rw [chainIndicator, Matrix.of_apply, ite_eq_right hchain, zero_mul]
      refine Matrix.trace_single_eq_of_ne _ _ _ ?_
      rw [Ne, finProdFinEquiv.injective.eq_iff, Prod.mk.injEq]
      rintro ⟨h1, h2⟩
      exact hw ⟨h1.symm, h2.symm⟩
  · have hchain : ¬ (IsCyclicBondMatched (n + 1) σ ∧ IsCyclicBondMatched (n + 1) τ) := fun h =>
      hopen ⟨((isCyclicBondMatched_succ σ).1 h.1).1, ((isCyclicBondMatched_succ τ).1 h.2).1⟩
    rw [ite_eq_right hopen, chainIndicator, Matrix.of_apply, ite_eq_right hchain, zero_mul,
      Matrix.trace_zero]

/-- The bond index `(p, p', k)` of the tensor read as the block label `k`
together with the block bond index `(p, p')`. -/
def blockBondEquiv : (Σ _k : Fin 2, Fin 4) ≃ Fin 8 where
  toFun x := physIdx ((finProdFinEquiv (m := 2) (n := 2)).symm x.2).1
    ((finProdFinEquiv (m := 2) (n := 2)).symm x.2).2 x.1
  invFun b := ⟨bitF b, finProdFinEquiv (bitL b, bitR b)⟩
  left_inv := by rintro ⟨k, a⟩; simp
  right_inv b := by simp [physIdx_bits]

/-- The closed operator of the twisted dimer is the sum of the closed operators of its two
horizontal blocks. -/
theorem mpo_T_eq_sum_block (N : ℕ) : mpo T N = ∑ k : Fin 2, mpo (block k) N := by
  have hT : T = fun a => (Matrix.blockDiagonal' fun k => block k a).submatrix
      blockBondEquiv.symm blockBondEquiv.symm := by
    ext a b b'
    obtain ⟨p, p', k, rfl⟩ := exists_eq_physIdx b
    obtain ⟨q, q', k', rfl⟩ := exists_eq_physIdx b'
    rw [T_apply_blocks, Matrix.submatrix_apply]
    by_cases hk : k = k'
    · subst hk
      simp [blockBondEquiv, Matrix.blockDiagonal'_apply_eq]
    · simp [blockBondEquiv, hk, Matrix.blockDiagonal'_apply_ne]
  ext σ τ
  rw [Matrix.sum_apply]
  simp only [mpo_apply_eq_trace_kraus_evalWord]
  rw [hT]
  exact MPSTensor.trace_evalWord_blockDiagonal'_submatrix blockBondEquiv (fun a k => block k a) _

/-- **Closed-chain entry formula.**  For a positive chain length, the matrix
element of the closed operator at a pair of physical strings is the cyclic
bond-matching indicator times the sum over the two horizontal block labels of
the product of the one-site coefficients along the ring.

Both horizontal blocks contribute with the same bond-matching condition, because the
block label is part of the bond index and is preserved by every letter product;
closing the trace adds the wraparound match to the open condition.

Project example; not from CPSV16. -/
theorem mpo_T_entry_formula {N : ℕ} (hN : 0 < N) (σ τ : Fin N → Fin 8) :
    mpo T N σ τ = chainIndicator N σ τ * ∑ k : Fin 2, ∏ n : Fin N, coef k (σ n) (τ n) := by
  rw [mpo_T_eq_sum_block, Matrix.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => mpo_unitTensor_apply (coef k) hN σ τ

/-! ### The local four-by-four factors -/

/-- The local four-by-four factor of the horizontal block `k`, indexed by pairs
(flag bit, left bit): it is diagonal in the flag bit, with the block
$C_k\,(\tau_k)_{ff}$ in the flag sector $f$.  The one-site coefficient of the
tensor is half of its entry at the flag and left bits of the two physical
indices (`coef_eq_gLoc`).

Project example; not from CPSV16. -/
def gLoc (k : Fin 2) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun a b => if a.1 = b.1 then ((Cmat k a.2 b.2 * tau k a.1 : ℝ) : ℂ) else 0

private lemma gLoc_zero_apply (a b : Fin 2 × Fin 2) :
    gLoc 0 a b = if a.1 = b.1 then (if a.2 = b.2 then 1 / 2 else 3 / 8) else 0 := by
  simp only [gLoc, Matrix.of_apply, Cmat, tau_zero, cDiag_eq, cOff_eq, iff_true, mul_one]
  split_ifs <;> push_cast <;> rfl

private lemma gLoc_one_apply (a b : Fin 2 × Fin 2) :
    gLoc 1 a b = if a.1 = b.1 then
      (if a.2 = b.2 then 3 / 8 else 1 / 2) * (if a.1 = 1 then -1 else 1) else 0 := by
  simp only [gLoc, Matrix.of_apply, Cmat, tau, cDiag_eq, cOff_eq, one_ne_zero, iff_false,
    ite_not, true_and]
  split_ifs <;> push_cast <;> rfl

/-- The constant-family finite Kronecker product, indexed by configurations. -/
def powN {α : Type*} [Fintype α] (A : Matrix α α ℂ) (N : ℕ) :
    Matrix (Fin N → α) (Fin N → α) ℂ :=
  Matrix.piKronecker fun _ : Fin N => A

/-- The `N`-fold Kronecker power of the local factor `gLoc k`, written
entrywise: the entry at a pair of strings of (flag bit, left bit) pairs is the
product of the local entries along the string.

Project example; not from CPSV16. -/
def gPow (k : Fin 2) (N : ℕ) :
    Matrix (Fin N → Fin 2 × Fin 2) (Fin N → Fin 2 × Fin 2) ℂ :=
  powN (gLoc k) N

/-- Reading a physical string through its flag and left bits.  It pulls the
Kronecker powers back to the physical configuration space of the closed
operator.

Project example; not from CPSV16. -/
def flagLeft (N : ℕ) (σ : Fin N → Fin 8) : Fin N → Fin 2 × Fin 2 :=
  fun i => (bitF (σ i), bitL (σ i))

/-- The one-site coefficient of the tensor is half the entry of the local
factor at the flag and left bits of the two physical indices. -/
lemma coef_eq_gLoc (k : Fin 2) (i j : Fin 8) :
    coef k i j = (1 / 2 : ℂ) * gLoc k (bitF i, bitL i) (bitF j, bitL j) := by
  by_cases h : bitF i = bitF j
  · simp only [coef, gLoc, Matrix.of_apply, h]
    push_cast
    ring
  · simp [coef, gLoc, h]

/-- The sum of the two local factors is positive semidefinite: it is block
diagonal in the flag bit, equal to $\tfrac74$ times the projector onto the
uniform vector in the sector $f = 0$ and to $\tfrac14$ times the projector onto
the alternating vector in the sector $f = 1$. -/
lemma gLoc_add_posSemidef : (gLoc 0 + gLoc 1).PosSemidef := by
  set u : Fin 2 × Fin 2 → ℂ := fun a => if a.1 = 0 then 1 else 0 with hu
  set w : Fin 2 × Fin 2 → ℂ := fun a => if a.1 = 1 then (if a.2 = 0 then 1 else -1) else 0 with hw
  have h_eq : gLoc 0 + gLoc 1 =
      (7 / 8 : ℂ) • Matrix.vecMulVec u (star u) + (1 / 8 : ℂ) • Matrix.vecMulVec w (star w) := by
    ext ⟨f, l⟩ ⟨f', l'⟩
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, gLoc_zero_apply,
      gLoc_one_apply, hu, hw, Pi.star_apply, smul_eq_mul]
    fin_cases f <;> fin_cases l <;> fin_cases f' <;> fin_cases l' <;> norm_num
  rw [h_eq]
  exact ((Matrix.posSemidef_vecMulVec_self_star u).smul (by positivity)).add
    ((Matrix.posSemidef_vecMulVec_self_star w).smul (by positivity))

/-- The difference of the two local factors is positive semidefinite: it is the
sum of the two projectors of `gLoc_add_posSemidef` with the flag sectors
exchanged. -/
lemma gLoc_sub_posSemidef : (gLoc 0 - gLoc 1).PosSemidef := by
  set u : Fin 2 × Fin 2 → ℂ := fun a => if a.1 = 0 then (if a.2 = 0 then 1 else -1) else 0 with hu
  set w : Fin 2 × Fin 2 → ℂ := fun a => if a.1 = 1 then 1 else 0 with hw
  have h_eq : gLoc 0 - gLoc 1 =
      (1 / 8 : ℂ) • Matrix.vecMulVec u (star u) + (7 / 8 : ℂ) • Matrix.vecMulVec w (star w) := by
    ext ⟨f, l⟩ ⟨f', l'⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      gLoc_zero_apply, gLoc_one_apply, hu, hw, Pi.star_apply, smul_eq_mul]
    fin_cases f <;> fin_cases l <;> fin_cases f' <;> fin_cases l' <;> norm_num
  rw [h_eq]
  exact ((Matrix.posSemidef_vecMulVec_self_star u).smul (by positivity)).add
    ((Matrix.posSemidef_vecMulVec_self_star w).smul (by positivity))

/-! ### Positivity of the Kronecker powers -/

/-- **The sum and the difference of the two Kronecker powers are positive
semidefinite.**  Neither combination is itself a Kronecker power, so the two
statements are proved together by induction on the chain length: peeling the
last site off the ring writes each combination at length `N + 1` as half the
sum of the Kronecker products of the two combinations at length `N` with the
two combinations of the local factors, all four of which are positive
semidefinite.

Project example; not from CPSV16. -/
lemma gPow_add_sub_posSemidef (N : ℕ) :
    (gPow 0 N + gPow 1 N).PosSemidef ∧ (gPow 0 N - gPow 1 N).PosSemidef := by
  induction N with
  | zero =>
      have h : ∀ k : Fin 2, gPow k 0 = 1 := by
        intro k
        ext a b
        have hab : a = b := Subsingleton.elim _ _
        subst hab
        simp [gPow, powN, Matrix.piKronecker]
      rw [h 0, h 1]
      exact ⟨Matrix.PosSemidef.one.add Matrix.PosSemidef.one,
        by simpa using Matrix.PosSemidef.zero⟩
  | succ N ih =>
      set e : (Fin (N + 1) → Fin 2 × Fin 2) ≃ (Fin N → Fin 2 × Fin 2) × (Fin 2 × Fin 2) :=
        Fin.succFunEquiv (Fin 2 × Fin 2) N
      have h_fst : ∀ f : Fin (N + 1) → Fin 2 × Fin 2, (e f).1 = f ∘ Fin.castSucc :=
        fun _ => funext fun _ => rfl
      have h_snd : ∀ f : Fin (N + 1) → Fin 2 × Fin 2, (e f).2 = f (Fin.last N) :=
        fun _ => rfl
      have hadd : gPow 0 (N + 1) + gPow 1 (N + 1) =
          ((1 / 2 : ℂ) •
            (Matrix.kroneckerMap (· * ·) (gPow 0 N + gPow 1 N) (gLoc 0 + gLoc 1) +
              Matrix.kroneckerMap (· * ·) (gPow 0 N - gPow 1 N)
                (gLoc 0 - gLoc 1))).submatrix e e := by
        ext a b
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.submatrix_apply,
          Matrix.kroneckerMap_apply, gPow, powN, Matrix.piKronecker_apply,
          Fin.prod_univ_castSucc, smul_eq_mul, h_fst, h_snd, Function.comp_apply]
        ring
      have hsub : gPow 0 (N + 1) - gPow 1 (N + 1) =
          ((1 / 2 : ℂ) •
            (Matrix.kroneckerMap (· * ·) (gPow 0 N + gPow 1 N) (gLoc 0 - gLoc 1) +
              Matrix.kroneckerMap (· * ·) (gPow 0 N - gPow 1 N)
                (gLoc 0 + gLoc 1))).submatrix e e := by
        ext a b
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.submatrix_apply,
          Matrix.kroneckerMap_apply, gPow, powN, Matrix.piKronecker_apply,
          Fin.prod_univ_castSucc, smul_eq_mul, h_fst, h_snd, Function.comp_apply]
        ring
      refine ⟨hadd ▸ ?_, hsub ▸ ?_⟩
      · exact (((ih.1.kronecker gLoc_add_posSemidef).add
          (ih.2.kronecker gLoc_sub_posSemidef)).smul (by positivity)).submatrix e
      · exact (((ih.1.kronecker gLoc_sub_posSemidef).add
          (ih.2.kronecker gLoc_add_posSemidef)).smul (by positivity)).submatrix e

/-! ### The twisted dimer is a density-operator tensor -/

/-- The product of the one-site coefficients of one horizontal block along the
ring is the corresponding entry of the Kronecker power of the local factor,
scaled by the site normalization $2^{-N}$. -/
lemma prod_coef_eq_gPow (k : Fin 2) {N : ℕ} (σ τ : Fin N → Fin 8) :
    (∏ n : Fin N, coef k (σ n) (τ n)) =
      (1 / 2 : ℂ) ^ N * gPow k N (flagLeft N σ) (flagLeft N τ) := by
  simp only [coef_eq_gLoc, gPow, powN, flagLeft, Matrix.piKronecker_apply, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **The closed operator as a Schur product.**  For a positive chain length,
the closed operator is $2^{-N}$ times the Hadamard product of the cyclic
bond-matching indicator with the pullback, along the flag and left bits, of the
sum of the two Kronecker powers.

Project example; not from CPSV16. -/
theorem mpo_T_eq_smul_hadamard {N : ℕ} (hN : 0 < N) :
    mpo T N = (1 / 2 : ℂ) ^ N •
      (chainIndicator N ⊙ (gPow 0 N + gPow 1 N).submatrix (flagLeft N) (flagLeft N)) := by
  ext σ τ
  rw [mpo_T_entry_formula hN, Fin.sum_univ_two, prod_coef_eq_gPow, prod_coef_eq_gPow]
  simp only [Matrix.smul_apply, Matrix.hadamard_apply, Matrix.submatrix_apply, Matrix.add_apply,
    smul_eq_mul]
  ring

/-- **The twisted quantum dimer is a matrix product density operator.**  The
closed operator is positive semidefinite for every positive chain length: it is
a nonnegative multiple of the Hadamard product of the rank-one bond-matching
indicator with the pullback of the sum of the two Kronecker powers, and the
Schur product theorem turns positive semidefiniteness of the two factors into
positive semidefiniteness of the product.

Source: arXiv:1606.00608, Section 4, equation `eq:III_MPDOform`, lines
623--630, for the notion of a matrix product density operator; the tensor is a
project example motivated by lines 995--1010, not a tensor stated in
CPSV16. -/
theorem T_isMPDO : IsMPDO T := by
  intro N hN
  rw [mpo_T_eq_smul_hadamard hN]
  exact ((chainIndicator_posSemidef N).hadamard
    ((gPow_add_sub_posSemidef N).1.submatrix (flagLeft N))).smul (by positivity)

end MPOTensor.TwistedDimer
