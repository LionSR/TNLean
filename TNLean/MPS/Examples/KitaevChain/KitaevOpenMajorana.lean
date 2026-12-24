/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.GroundSpace
public import TNLean.MPS.Examples.KitaevChain.GradedMPS
public import TNLean.MPS.Tensor.GroundSpace.GroundSpace
import TNLean.Algebra.InstanceShortcuts
import QICLean.Analysis.Real.ComplexSqrt
import Mathlib.Algebra.Order.Star.Real
import QICLean.Algebra.Hermitian.ProjectionMatrixRange
import QICLean.Analysis.Norm.MatrixOperatorSpace

/-!
# Open-chain Kitaev Majorana Hamiltonian: edge modes, ground space, and exact gap

Formalizes Kitaev 2001 (arXiv:cond-mat/0010440, Eqs. (4)--(16)) and the open-boundary MPS bridge
to `kitaevTensor` (Bultinck--Williamson--Haegeman--Verstraete 2017, arXiv:1610.07849, §II,
`References/1610.07849/source/FermionicMPS.tex` lines 264--286): Jordan--Wigner Clifford algebra,
fermion parity \(P_F\), bond stabilizers \(K_j = X_j X_{j+1}\), \(H_{\mathrm{open}, N}\) and
\(H_{\mathrm{open}, N}^{\mathrm{FF}} \ge 0\), unpaired edge modes \(\gamma_0, \gamma_{2N-1}\),
Hadamard diagonalization, two-dimensional ground space, MPS bridge, and uniform gap \(\Delta = 2\).
-/

@[expose] public section

open MPTensor
open scoped Matrix BigOperators InnerProductSpace ComplexConjugate ComplexOrder
open Matrix Finset

noncomputable section

namespace MPSTensor

/-- Matrices on the configurations of a chain of `N` two-level sites. -/
abbrev ChainMat (N : ℕ) := Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ

/-- State vectors of a chain of `N` two-level sites. -/
abbrev ChainVec (N : ℕ) := EuclideanSpace ℂ (Fin N → Fin 2)

/-! ### Site Pauli operators and Jordan--Wigner strings -/

/-- The configuration `σ` with the occupation of site `j` flipped. -/
def flipBit {N : ℕ} (j : Fin N) (σ : Fin N → Fin 2) : Fin N → Fin 2 :=
  Function.update σ j (σ j + 1)
private lemma flipBit_invol {N : ℕ} (j : Fin N) (σ : Fin N → Fin 2) :
    flipBit j (flipBit j σ) = σ := funext fun k => by
  by_cases h : k = j
  · subst h; simp only [flipBit, Function.update_self]; generalize σ k = a; fin_cases a <;> rfl
  · simp [flipBit, h]
private lemma flipBit_comm {N : ℕ} (j k : Fin N) (σ : Fin N → Fin 2) :
    flipBit j (flipBit k σ) = flipBit k (flipBit j σ) := funext fun m => by
  by_cases h1 : m = j <;> by_cases h2 : m = k <;> simp_all [flipBit]
private lemma prod_flipBit_erase {N : ℕ} (S : Finset (Fin N)) (j : Fin N) (σ : Fin N → Fin 2)
    (f : Fin N → Fin 2 → ℂ) :
    (∏ k ∈ S.erase j, f k (flipBit j σ k)) = ∏ k ∈ S.erase j, f k (σ k) :=
  prod_congr rfl fun k hk => by simp [flipBit, ne_of_mem_erase hk]

/-- Single-site Pauli \(X_j\) on an `N`-qubit chain. -/
def kitaevSiteX {N : ℕ} (j : Fin N) : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  Matrix.of fun σ τ => if τ = flipBit j σ then 1 else 0
/-- Single-site Pauli \(Z_j\) on an `N`-qubit chain. -/
def kitaevSiteZ {N : ℕ} (j : Fin N) : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  diagonal fun σ => (-1 : ℂ) ^ (σ j).val
/-- Single-site Pauli \(Y_j = -i Z_j X_j\) on an `N`-qubit chain. -/
def kitaevSiteY {N : ℕ} (j : Fin N) : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  (-Complex.I) • (kitaevSiteZ j * kitaevSiteX j)
/-- Jordan--Wigner Pauli-\(Z\) string \(\prod_{k \in S} Z_k\) on a subset `S` of sites. -/
def kitaevZString {N : ℕ} (S : Finset (Fin N)) : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  diagonal fun σ => ∏ k ∈ S, (-1 : ℂ) ^ (σ k).val

private lemma siteX_mul_apply {N : ℕ} (j : Fin N) (M : ChainMat N) (σ τ : Fin N → Fin 2) :
    (kitaevSiteX j * M) σ τ = M (flipBit j σ) τ := by simp [Matrix.mul_apply, kitaevSiteX]
private lemma siteX_herm {N : ℕ} (j : Fin N) : (kitaevSiteX j).IsHermitian := by
  rw [IsHermitian]; ext σ τ
  have h : (σ = flipBit j τ) ↔ (τ = flipBit j σ) :=
    ⟨fun h => by rw [h, flipBit_invol], fun h => by rw [h, flipBit_invol]⟩
  simp only [conjTranspose_apply, kitaevSiteX, of_apply, h]; split_ifs <;> simp
private lemma siteX_sq {N : ℕ} (j : Fin N) : kitaevSiteX j * kitaevSiteX j = 1 := by
  ext σ τ; rw [siteX_mul_apply, kitaevSiteX, of_apply, flipBit_invol, Matrix.one_apply]
  by_cases h : σ = τ <;> simp [h, eq_comm]
private lemma siteX_comm {N : ℕ} (j k : Fin N) :
    kitaevSiteX j * kitaevSiteX k = kitaevSiteX k * kitaevSiteX j := by
  ext σ τ; rw [siteX_mul_apply, siteX_mul_apply]; simp only [kitaevSiteX, of_apply, flipBit_comm]
private lemma zString_bot {N : ℕ} : kitaevZString (⊥ : Finset (Fin N)) = 1 := by
  ext σ τ; simp [kitaevZString, diagonal_apply, Matrix.one_apply]
private lemma zString_singleton {N : ℕ} (j : Fin N) : kitaevZString {j} = kitaevSiteZ j := by
  ext σ τ; simp [kitaevZString, kitaevSiteZ]
private lemma zString_herm {N : ℕ} (S : Finset (Fin N)) : (kitaevZString S).IsHermitian := by
  rw [kitaevZString, isHermitian_diagonal_iff]; intro σ; simp [IsSelfAdjoint]
private lemma zString_mul {N : ℕ} (S T : Finset (Fin N)) :
    kitaevZString S * kitaevZString T = kitaevZString (symmDiff S T) := by
  rw [kitaevZString, kitaevZString, kitaevZString, diagonal_mul_diagonal]; congr 1; funext σ
  have hf : ∀ U : Finset (Fin N), (∏ k ∈ U, (-1 : ℂ) ^ (σ k).val) =
      ∏ k : Fin N, if k ∈ U then (-1 : ℂ) ^ (σ k).val else 1 := fun _ => by simp
  rw [hf S, hf T, hf (symmDiff S T), ← prod_mul_distrib]; refine prod_congr rfl fun k _ => ?_
  by_cases hS : k ∈ S <;> by_cases hT : k ∈ T <;>
    simp [Finset.mem_symmDiff, hS, hT, ← pow_add, ← two_mul, pow_mul]
private lemma siteX_mul_zString {N : ℕ} (j : Fin N) (S : Finset (Fin N)) :
    kitaevSiteX j * kitaevZString S =
      (if j ∈ S then (-1 : ℂ) else 1) • (kitaevZString S * kitaevSiteX j) := by
  ext σ τ; rw [siteX_mul_apply, kitaevZString, diagonal_apply, Matrix.smul_apply, smul_eq_mul,
    diagonal_mul]; simp only [kitaevSiteX, of_apply]
  by_cases hτ : τ = flipBit j σ
  · subst hτ; simp only [↓reduceIte, mul_one]; by_cases hj : j ∈ S
    · simp only [hj, ↓reduceIte, neg_one_mul]; rw [← mul_prod_erase S _ hj, ← mul_prod_erase S _ hj,
        prod_flipBit_erase S j σ (fun _ b => (-1 : ℂ) ^ b.val), flipBit, Function.update_self]
      generalize σ j = a; fin_cases a <;> norm_num
    · simp only [hj, ↓reduceIte, one_mul]
      exact prod_congr rfl fun k hk => by simp [flipBit, show k ≠ j from fun h => hj (h ▸ hk)]
  · simp [hτ, Ne.symm hτ]
private lemma zString_siteX_mul {N : ℕ} (S T : Finset (Fin N)) (j k : Fin N) :
    (kitaevZString S * kitaevSiteX j) * (kitaevZString T * kitaevSiteX k) =
      (if j ∈ T then (-1 : ℂ) else 1) •
        (kitaevZString (symmDiff S T) * (kitaevSiteX j * kitaevSiteX k)) := by
  rw [mul_assoc, ← mul_assoc (kitaevSiteX j), siteX_mul_zString, Matrix.smul_mul, Matrix.mul_smul,
    ← mul_assoc, ← mul_assoc (kitaevZString S), zString_mul, mul_assoc]
private lemma toEucl_mul {N : ℕ} (A B : ChainMat N) (v : ChainVec N) :
    toEuclideanLin A (toEuclideanLin B v) = toEuclideanLin (A * B) v := by
  rw [← LinearMap.comp_apply, ← toEuclideanLin_mul]

/-! ### Jordan--Wigner Majorana operators, Clifford algebra, and fermion parity -/

/-- Source: arXiv:cond-mat/0010440, Eqs. (4)--(5). Majorana operators
\(\gamma_{2j} = (\prod_{k<j} Z_k) X_j\), \(\gamma_{2j+1} = (\prod_{k<j} Z_k) Y_j\). -/
def kitaevMajorana (N : ℕ) (a : Fin (2 * N)) : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  let j : Fin N := ⟨a.val / 2, by omega⟩
  if a.val % 2 = 0 then kitaevZString (univ.filter (· < j)) * kitaevSiteX j
  else kitaevZString (univ.filter (· < j)) * kitaevSiteY j

/-- Explicit formulas for \(\gamma_{2j}\) and \(\gamma_{2j+1}\). -/
theorem kitaevMajorana_even_odd (N : ℕ) (j : Fin N) :
    kitaevMajorana N ⟨2 * j.val, by omega⟩ =
        kitaevZString (univ.filter (· < j)) * kitaevSiteX j ∧
      kitaevMajorana N ⟨2 * j.val + 1, by omega⟩ =
        kitaevZString (univ.filter (· < j)) * kitaevSiteY j :=
  ⟨by simp only [kitaevMajorana, Nat.mul_mod_right, ↓reduceIte,
        show (⟨(2 * j.val) / 2, by omega⟩ : Fin N) = j from Fin.ext (by dsimp; omega)],
   by simp only [kitaevMajorana, show (2 * j.val + 1) % 2 ≠ 0 by omega, ↓reduceIte,
        show (⟨(2 * j.val + 1) / 2, by omega⟩ : Fin N) = j from Fin.ext (by dsimp; omega)]⟩

private lemma majorana_eq_zString_siteX (N : ℕ) (a : Fin (2 * N)) :
    kitaevMajorana N a = (if a.val % 2 = 0 then (1 : ℂ) else -Complex.I) •
      (kitaevZString (univ.filter fun k : Fin N => 2 * k.val < a.val) *
        kitaevSiteX ⟨a.val / 2, by omega⟩) := by
  unfold kitaevMajorana; set j : Fin N := ⟨a.val / 2, by omega⟩; split_ifs with h
  · rw [show (univ.filter fun k : Fin N => 2 * k.val < a.val) = univ.filter (· < j) by
      ext k; simp [Fin.lt_def, j]; omega, one_smul]
  · simp only [kitaevSiteY, ← zString_singleton j, Matrix.mul_smul, ← mul_assoc, zString_mul]
    congr 3; ext k; simp [Fin.lt_def, Fin.ext_iff, symmDiff_def, j]; omega

/-- Source: arXiv:cond-mat/0010440, Eq. (5). Every Majorana operator is Hermitian. -/
theorem kitaevMajorana_isHermitian (N : ℕ) (a : Fin (2 * N)) :
    (kitaevMajorana N a).IsHermitian := by
  rw [majorana_eq_zString_siteX, IsHermitian, conjTranspose_smul, conjTranspose_mul,
    (siteX_herm _).eq, (zString_herm _).eq, siteX_mul_zString, smul_smul]
  split_ifs with h1 h2 <;> simp_all <;> omega

/-- Every Majorana operator squares to the identity: \(\gamma_a^2 = I\). -/
theorem kitaevMajorana_mul_self (N : ℕ) (a : Fin (2 * N)) :
    kitaevMajorana N a * kitaevMajorana N a = 1 := by
  rw [majorana_eq_zString_siteX, Matrix.smul_mul, Matrix.mul_smul, smul_smul, zString_siteX_mul,
    symmDiff_self, zString_bot, siteX_sq, one_mul, smul_smul]
  split_ifs with h1 h2 <;> simp_all <;> omega

/-- Source: arXiv:cond-mat/0010440, Eq. (5). Clifford anticommutation relations. -/
theorem kitaevMajorana_anticomm (N : ℕ) (a b : Fin (2 * N)) :
    kitaevMajorana N a * kitaevMajorana N b + kitaevMajorana N b * kitaevMajorana N a =
      if a = b then (2 : ℂ) • 1 else 0 := by
  have hlt : ∀ {x y : Fin (2 * N)}, x.val < y.val →
      kitaevMajorana N x * kitaevMajorana N y + kitaevMajorana N y * kitaevMajorana N x = 0 := by
    intro x y hxy; rw [majorana_eq_zString_siteX N x, majorana_eq_zString_siteX N y,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, zString_siteX_mul,
      zString_siteX_mul]
    simp only [show (⟨x.val / 2, by omega⟩ : Fin N) ∈ univ.filter fun k : Fin N =>
        2 * k.val < y.val by simp; omega,
      show (⟨y.val / 2, by omega⟩ : Fin N) ∉ univ.filter fun k : Fin N =>
        2 * k.val < x.val by simp; omega, ↓reduceIte, one_smul, neg_one_smul, smul_neg, smul_smul,
      symmDiff_comm (univ.filter fun k : Fin N => 2 * k.val < x.val),
      siteX_comm (⟨x.val / 2, by omega⟩ : Fin N) (⟨y.val / 2, by omega⟩ : Fin N),
      mul_comm _ (if x.val % 2 = 0 then _ else _), neg_add_cancel]
  rcases lt_trichotomy a.val b.val with h | h | h
  · simp only [show a ≠ b from fun e => by subst e; exact lt_irrefl _ h, ↓reduceIte]; exact hlt h
  · obtain rfl : a = b := Fin.ext h; simp [kitaevMajorana_mul_self, two_smul]
  · simp only [show a ≠ b from fun e => by subst e; exact lt_irrefl _ h, ↓reduceIte]
    rw [add_comm]; exact hlt h

/-- Source: arXiv:cond-mat/0010440, Eq. (16); arXiv:1610.07849, §II. Fermion parity \(P_F\). -/
def kitaevFermionParity (N : ℕ) : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ := kitaevZString univ

/-- Hermiticity, involution, bridge to `physicalParityAction kitaevParity`,
factorization \(P_F = \prod_j (-i\gamma_{2j}\gamma_{2j+1})\), and \(\{P_F, \gamma_a\} = 0\). -/
theorem kitaevFermionParity_props (N : ℕ) :
    (kitaevFermionParity N).IsHermitian ∧ kitaevFermionParity N * kitaevFermionParity N = 1 ∧
      (∀ ψ : (Fin N → Fin 2) → ℂ,
        kitaevFermionParity N *ᵥ ψ = physicalParityAction kitaevParity ψ) ∧
      kitaevFermionParity N = ((List.finRange N).map fun j : Fin N =>
          (-Complex.I) • (kitaevMajorana N ⟨2 * j.val, by omega⟩ *
            kitaevMajorana N ⟨2 * j.val + 1, by omega⟩)).prod ∧
      ∀ a : Fin (2 * N), kitaevFermionParity N * kitaevMajorana N a +
          kitaevMajorana N a * kitaevFermionParity N = 0 := by
  refine ⟨zString_herm _, by rw [kitaevFermionParity, zString_mul, symmDiff_self, zString_bot],
    fun ψ => by ext σ; rw [kitaevFermionParity, kitaevZString, mulVec_diagonal,
      physicalParityAction_kitaevParity_eq_prod_pauliZ]; exact congrArg (· * ψ σ) <|
      prod_congr rfl fun k _ => by generalize σ k = a; fin_cases a <;> simp [pauliZ], ?_,
    fun a => by
      rw [kitaevFermionParity, majorana_eq_zString_siteX, Matrix.mul_smul, Matrix.smul_mul,
        mul_assoc, siteX_mul_zString, Matrix.mul_smul, ← mul_assoc, ← mul_assoc, zString_mul,
        zString_mul, symmDiff_comm univ]
      simp only [mem_univ, ↓reduceIte, neg_one_smul, smul_neg, add_neg_cancel]⟩
  have hsite : ∀ j : Fin N, (-Complex.I) • (kitaevMajorana N ⟨2 * j.val, by omega⟩ *
      kitaevMajorana N ⟨2 * j.val + 1, by omega⟩) = kitaevSiteZ j := fun j => by
    rw [(kitaevMajorana_even_odd N j).1, (kitaevMajorana_even_odd N j).2, kitaevSiteY,
      Matrix.mul_smul, Matrix.mul_smul, smul_smul, ← mul_assoc (kitaevZString _),
      ← zString_singleton j, zString_mul, zString_siteX_mul, symmDiff_symmDiff_cancel_left,
      zString_singleton, siteX_sq, mul_one]; simp [Finset.mem_symmDiff]
  have hlist : ∀ l : List (Fin N), l.Nodup →
      (l.map kitaevSiteZ).prod = kitaevZString l.toFinset := fun l hl => by
    induction l with
    | nil => exact zString_bot.symm
    | cons a l ih =>
      rw [List.nodup_cons] at hl; rw [List.map_cons, List.prod_cons, ih hl.2, ← zString_singleton a,
        zString_mul]; congr 1; ext k; by_cases hka : k = a <;> simp [symmDiff_def, hka, hl.1]
  simp_rw [hsite]; rw [hlist _ (List.nodup_finRange N), kitaevFermionParity]; congr 1; ext j; simp

/-! ### Sweet-spot open Kitaev Hamiltonian and commuting bond stabilizers -/

/-- Source: arXiv:cond-mat/0010440, Eqs. (14)--(15). Bond stabilizer \(K_j\). -/
def kitaevBondStabilizer (N : ℕ) (j : Fin (N - 1)) : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  (-Complex.I) • (kitaevMajorana N ⟨2 * j.val + 1, by omega⟩ *
    kitaevMajorana N ⟨2 * j.val + 2, by omega⟩)

/-- Every \(K_j\) equals \(X_j X_{j+1}\), is Hermitian and involutive, and commutes with \(K_\ell\)
and \(P_F\). -/
theorem kitaevBondStabilizer_props (N : ℕ) (j ℓ : Fin (N - 1)) :
    kitaevBondStabilizer N j = kitaevSiteX ⟨j.val, by omega⟩ * kitaevSiteX ⟨j.val + 1, by omega⟩ ∧
      (kitaevBondStabilizer N j).IsHermitian ∧
      kitaevBondStabilizer N j * kitaevBondStabilizer N j = 1 ∧
      Commute (kitaevBondStabilizer N j) (kitaevBondStabilizer N ℓ) ∧
      Commute (kitaevBondStabilizer N j) (kitaevFermionParity N) := by
  have hXX : ∀ m : Fin (N - 1), kitaevBondStabilizer N m =
      kitaevSiteX ⟨m.val, by omega⟩ * kitaevSiteX ⟨m.val + 1, by omega⟩ := fun m => by
    rw [kitaevBondStabilizer,
      show (⟨2 * m.val + 2, by omega⟩ : Fin (2 * N)) = ⟨2 * (m.val + 1), by omega⟩ from rfl,
      (kitaevMajorana_even_odd N ⟨m.val, by omega⟩).2,
      (kitaevMajorana_even_odd N ⟨m.val + 1, by omega⟩).1, kitaevSiteY, Matrix.mul_smul,
      Matrix.smul_mul, smul_smul, ← mul_assoc (kitaevZString _), ← zString_singleton, zString_mul,
      show symmDiff (univ.filter (· < (⟨m.val, by omega⟩ : Fin N))) {⟨m.val, by omega⟩} =
        univ.filter (· < (⟨m.val + 1, by omega⟩ : Fin N)) by
          ext k; simp [Finset.mem_symmDiff, Fin.lt_def, Fin.ext_iff]; omega,
      zString_siteX_mul, symmDiff_self, zString_bot, one_mul]; simp [Fin.lt_def]
  have hcommK : Commute (kitaevBondStabilizer N j) (kitaevBondStabilizer N ℓ) := by
    rw [hXX j, hXX ℓ]; exact (Commute.mul_right (siteX_comm _ _) (siteX_comm _ _)).mul_left
      (Commute.mul_right (siteX_comm _ _) (siteX_comm _ _))
  refine ⟨hXX j, by rw [hXX j, IsHermitian, conjTranspose_mul, (siteX_herm _).eq,
      (siteX_herm _).eq, siteX_comm],
    by rw [hXX j, mul_assoc, ← mul_assoc (kitaevSiteX ⟨j.val + 1, by omega⟩), siteX_comm,
      mul_assoc, ← mul_assoc, siteX_sq, one_mul, siteX_sq], hcommK, ?_⟩
  have hanti := fun a => eq_neg_of_add_eq_zero_right ((kitaevFermionParity_props N).2.2.2.2 a)
  change kitaevBondStabilizer N j * kitaevFermionParity N = _
  rw [kitaevBondStabilizer, Matrix.smul_mul, Matrix.mul_smul, mul_assoc, hanti, mul_neg,
    ← mul_assoc, hanti, neg_mul, neg_neg, mul_assoc]

/-- Source: arXiv:cond-mat/0010440, Eq. (14). Open Kitaev Hamiltonian \(H_{\mathrm{open}, N}\). -/
def kitaevOpenHamiltonian (N : ℕ) : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  ∑ j : Fin (N - 1), Complex.I • (kitaevMajorana N ⟨2 * j.val + 1, by omega⟩ *
    kitaevMajorana N ⟨2 * j.val + 2, by omega⟩)
/-- Shifted frustration-free Hamiltonian \(H_{\mathrm{open}, N}^{\mathrm{FF}}\). -/
def kitaevOpenFFHamiltonian (N : ℕ) : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  kitaevOpenHamiltonian N + ((N - 1 : ℕ) : ℂ) • 1

/-- Forms, Hermiticity, parity symmetry, and positivity of \(H_{\mathrm{open}, N}\). -/
theorem kitaevOpenHamiltonian_forms_and_posSemidef (N : ℕ) :
    kitaevOpenHamiltonian N = -∑ j : Fin (N - 1), kitaevBondStabilizer N j ∧
      kitaevOpenHamiltonian N =
        -∑ j : Fin (N - 1), kitaevSiteX ⟨j.val, by omega⟩ * kitaevSiteX ⟨j.val + 1, by omega⟩ ∧
      (kitaevOpenHamiltonian N).IsHermitian ∧
      Commute (kitaevOpenHamiltonian N) (kitaevFermionParity N) ∧
      kitaevOpenFFHamiltonian N =
        ∑ j : Fin (N - 1), (1 - kitaevSiteX ⟨j.val, by omega⟩ * kitaevSiteX ⟨j.val + 1, by omega⟩) ∧
      (kitaevOpenFFHamiltonian N).PosSemidef := by
  have h1 : kitaevOpenHamiltonian N = -∑ j : Fin (N - 1), kitaevBondStabilizer N j := by
    rw [kitaevOpenHamiltonian, ← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by rw [kitaevBondStabilizer, neg_smul, neg_neg]
  have hFF : kitaevOpenFFHamiltonian N = ∑ j : Fin (N - 1), (1 - kitaevBondStabilizer N j) := by
    rw [kitaevOpenFFHamiltonian, h1, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ, sub_eq_neg_add]
  have hK := fun j : Fin (N - 1) => kitaevBondStabilizer_props N j j
  refine ⟨h1, by rw [h1]; simp_rw [fun j => (hK j).1],
    by rw [h1, IsHermitian, conjTranspose_neg, conjTranspose_sum]
       exact congrArg (-·) <| sum_congr rfl fun j _ => (hK j).2.1.eq,
    by rw [h1]; exact (Commute.sum_left univ _ _ fun j _ => (hK j).2.2.2.2).neg_left,
    by rw [hFF]; simp_rw [fun j => (hK j).1], ?_⟩
  rw [hFF]; refine sum_induction _ PosSemidef (fun _ _ => PosSemidef.add) PosSemidef.zero
    fun j _ => ?_
  rw [show 1 - kitaevBondStabilizer N j = (1 / 2 : ℝ) •
      ((1 - kitaevBondStabilizer N j)ᴴ * (1 - kitaevBondStabilizer N j)) by
    rw [conjTranspose_sub, conjTranspose_one, (hK j).2.1.eq, sub_mul, mul_sub, mul_sub, one_mul,
      mul_one, (hK j).2.2.1]; ext σ τ; simp [Complex.real_smul]; ring]
  exact (posSemidef_conjTranspose_mul_self _).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)

/-! ### Unpaired Majorana edge modes and parity-switching ground-space isomorphisms -/

/-- Source: arXiv:cond-mat/0010440, Eqs. (14)--(15). Left edge mode \(\gamma_0\). -/
def kitaevLeftEdgeMode {N : ℕ} (hN : 1 ≤ N) : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  kitaevMajorana N ⟨0, by omega⟩
/-- Source: arXiv:cond-mat/0010440, Eqs. (14)--(15). Right edge mode \(\gamma_{2N-1}\). -/
def kitaevRightEdgeMode {N : ℕ} (hN : 1 ≤ N) : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  kitaevMajorana N ⟨2 * N - 1, by omega⟩
/-- Source: arXiv:cond-mat/0010440, Eq. (15). Nonlocal edge parity \(-i\gamma_0\gamma_{2N-1}\). -/
def kitaevEdgeParity {N : ℕ} (hN : 1 ≤ N) : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  (-Complex.I) • (kitaevLeftEdgeMode hN * kitaevRightEdgeMode hN)

/-- Explicit Pauli forms and commutation/anticommutation algebra of \(\gamma_0, \gamma_{2N-1}\). -/
theorem kitaevEdgeModes_forms_and_algebra {N : ℕ} (hN : 1 ≤ N) :
    kitaevLeftEdgeMode hN = kitaevSiteX ⟨0, by omega⟩ ∧
      kitaevRightEdgeMode hN =
        kitaevZString (univ.filter (· < ⟨N - 1, by omega⟩)) * kitaevSiteY ⟨N - 1, by omega⟩ ∧
      (∀ j : Fin (N - 1), Commute (kitaevLeftEdgeMode hN) (kitaevBondStabilizer N j)) ∧
      (∀ j : Fin (N - 1), Commute (kitaevRightEdgeMode hN) (kitaevBondStabilizer N j)) ∧
      Commute (kitaevLeftEdgeMode hN) (kitaevOpenHamiltonian N) ∧
      Commute (kitaevRightEdgeMode hN) (kitaevOpenHamiltonian N) ∧
      kitaevLeftEdgeMode hN * kitaevRightEdgeMode hN +
        kitaevRightEdgeMode hN * kitaevLeftEdgeMode hN = 0 ∧
      kitaevFermionParity N * kitaevLeftEdgeMode hN +
        kitaevLeftEdgeMode hN * kitaevFermionParity N = 0 ∧
      kitaevFermionParity N * kitaevRightEdgeMode hN +
        kitaevRightEdgeMode hN * kitaevFermionParity N = 0 := by
  have hcommK : ∀ a : Fin (2 * N), ∀ j : Fin (N - 1), a.val ≠ 2 * j.val + 1 →
      a.val ≠ 2 * j.val + 2 → Commute (kitaevMajorana N a) (kitaevBondStabilizer N j) := by
    intro a j h1 h2
    have ha := fun (b : Fin (2 * N)) (hne : a.val ≠ b.val) => eq_neg_of_add_eq_zero_left <| by
      simpa [show a ≠ b from fun e => hne (congrArg Fin.val e)] using kitaevMajorana_anticomm N a b
    change kitaevMajorana N a * kitaevBondStabilizer N j = _
    rw [kitaevBondStabilizer, Matrix.mul_smul, Matrix.smul_mul, ← mul_assoc, ha _ (by simpa),
      neg_mul, mul_assoc, ha _ (by simpa), mul_neg, neg_neg, mul_assoc]
  have hLK := fun j => hcommK ⟨0, by omega⟩ j (by dsimp; omega) (by dsimp; omega)
  have hRK := fun j => hcommK ⟨2 * N - 1, by omega⟩ j (by dsimp; omega) (by dsimp; omega)
  have hH := (kitaevOpenHamiltonian_forms_and_posSemidef N).1
  refine ⟨?_, ?_, hLK, hRK,
    by rw [hH]; exact (Commute.sum_right univ _ _ fun j _ => hLK j).neg_right,
    by rw [hH]; exact (Commute.sum_right univ _ _ fun j _ => hRK j).neg_right,
    by simpa [kitaevLeftEdgeMode, kitaevRightEdgeMode,
        show (⟨0, by omega⟩ : Fin (2 * N)) ≠ ⟨2 * N - 1, by omega⟩ from fun e => by
          have := congrArg Fin.val e; dsimp at this; omega] using
        kitaevMajorana_anticomm N ⟨0, by omega⟩ ⟨2 * N - 1, by omega⟩,
    (kitaevFermionParity_props N).2.2.2.2 _, (kitaevFermionParity_props N).2.2.2.2 _⟩
  · have h := (kitaevMajorana_even_odd N ⟨0, by omega⟩).1
    rw [show univ.filter (· < (⟨0, by omega⟩ : Fin N)) = ⊥ by ext k; simp [Fin.lt_def],
      zString_bot, one_mul] at h; exact h
  · rw [kitaevRightEdgeMode, show (⟨2 * N - 1, by omega⟩ : Fin (2 * N)) =
      ⟨2 * (N - 1) + 1, by omega⟩ from Fin.ext (by dsimp; omega)]
    exact (kitaevMajorana_even_odd N ⟨N - 1, by omega⟩).2

private lemma prod_siteX_pair {N : ℕ} : ∀ m, (hm : m < N) →
    ((List.finRange m).map fun j : Fin m =>
      kitaevSiteX (⟨j.val, by omega⟩ : Fin N) *
        kitaevSiteX (⟨j.val + 1, by omega⟩ : Fin N)).prod =
      kitaevSiteX ⟨0, by omega⟩ * kitaevSiteX ⟨m, hm⟩
  | 0, _ => by simp [siteX_sq]
  | m + 1, hm => by
    rw [List.finRange_succ_last, List.map_append, List.map_map, List.map_singleton,
      List.prod_append, List.prod_singleton,
      show (List.finRange m).map ((fun j : Fin (m + 1) =>
          kitaevSiteX (⟨j.val, by omega⟩ : Fin N) *
            kitaevSiteX (⟨j.val + 1, by omega⟩ : Fin N)) ∘ Fin.castSucc) =
        (List.finRange m).map (fun j : Fin m => kitaevSiteX (⟨j.val, by omega⟩ : Fin N) *
          kitaevSiteX (⟨j.val + 1, by omega⟩ : Fin N)) from List.map_congr_left fun _ _ => rfl,
      prod_siteX_pair m (by omega)]
    simp only [Fin.val_last]
    rw [mul_assoc, ← mul_assoc (kitaevSiteX ⟨m, by omega⟩), siteX_sq, one_mul]

/-- Source: arXiv:cond-mat/0010440, Eqs. (15)--(16). Nonlocal pairing identities and algebra of
\(-i\gamma_0\gamma_{2N-1}\). -/
theorem kitaevEdgeParity_identities_and_props {N : ℕ} (hN : 2 ≤ N) :
    kitaevEdgeParity (by omega : 1 ≤ N) = -(kitaevSiteY ⟨0, by omega⟩ *
          kitaevZString (univ.filter fun k : Fin N => 0 < k.val ∧ k.val < N - 1) *
          kitaevSiteY ⟨N - 1, by omega⟩) ∧
      kitaevEdgeParity (by omega : 1 ≤ N) =
        kitaevFermionParity N * (kitaevSiteX ⟨0, by omega⟩ * kitaevSiteX ⟨N - 1, by omega⟩) ∧
      kitaevFermionParity N = kitaevEdgeParity (by omega : 1 ≤ N) *
          ((List.finRange (N - 1)).map (kitaevBondStabilizer N)).prod ∧
      (kitaevEdgeParity (by omega : 1 ≤ N)).IsHermitian ∧
      kitaevEdgeParity (by omega : 1 ≤ N) * kitaevEdgeParity (by omega : 1 ≤ N) = 1 ∧
      Commute (kitaevEdgeParity (by omega : 1 ≤ N)) (kitaevOpenHamiltonian N) ∧
      Commute (kitaevEdgeParity (by omega : 1 ≤ N)) (kitaevFermionParity N) := by
  have hN1 : 1 ≤ N := by omega
  have halg := kitaevEdgeModes_forms_and_algebra hN1
  have hEP_eq : kitaevEdgeParity hN1 =
      kitaevFermionParity N * (kitaevSiteX ⟨0, by omega⟩ * kitaevSiteX ⟨N - 1, by omega⟩) := by
    rw [kitaevEdgeParity, halg.1, halg.2.1, kitaevSiteY, Matrix.mul_smul, Matrix.mul_smul,
      smul_smul, ← mul_assoc (kitaevZString _), ← zString_singleton, zString_mul,
      show symmDiff (univ.filter (· < (⟨N - 1, by omega⟩ : Fin N))) {⟨N - 1, by omega⟩} = univ by
        ext k; have := k.isLt; simp [Finset.mem_symmDiff, Fin.lt_def, Fin.ext_iff]; omega,
      ← mul_assoc, siteX_mul_zString, Matrix.smul_mul, smul_smul, ← kitaevFermionParity]
    simp [mul_assoc]
  have hPauli : kitaevEdgeParity hN1 = -(kitaevSiteY ⟨0, by omega⟩ *
        kitaevZString (univ.filter fun k : Fin N => 0 < k.val ∧ k.val < N - 1) *
        kitaevSiteY ⟨N - 1, by omega⟩) := by
    set Smid : Finset (Fin N) := univ.filter fun k : Fin N => 0 < k.val ∧ k.val < N - 1
    rw [hEP_eq, kitaevFermionParity, kitaevSiteY, kitaevSiteY, ← zString_singleton ⟨0, by omega⟩,
      ← zString_singleton ⟨N - 1, by omega⟩, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, mul_assoc (kitaevZString _ * kitaevSiteX _), ← mul_assoc (kitaevZString Smid),
      zString_mul, zString_siteX_mul]
    simp only [show ((⟨0, by omega⟩ : Fin N) ∉ symmDiff Smid {⟨N - 1, by omega⟩}) by
        simp [Smid, Finset.mem_symmDiff, Fin.ext_iff]; omega, ↓reduceIte,
      show symmDiff {⟨0, by omega⟩} (symmDiff Smid {⟨N - 1, by omega⟩}) = univ by
        ext k; have := k.isLt; simp [Smid, Finset.mem_symmDiff, Fin.ext_iff]; omega]; simp
  have hanti := eq_neg_of_add_eq_zero_right halg.2.2.2.2.2.2.1
  refine ⟨hPauli, hEP_eq,
    by rw [hEP_eq, List.map_congr_left fun j _ => (kitaevBondStabilizer_props N j j).1,
        prod_siteX_pair (N - 1) (by omega), mul_assoc, mul_assoc (kitaevSiteX ⟨0, by omega⟩),
        ← mul_assoc (kitaevSiteX ⟨N - 1, by omega⟩), siteX_comm, mul_assoc,
        ← mul_assoc (kitaevSiteX ⟨0, by omega⟩), siteX_sq, one_mul, siteX_sq, mul_one],
    by rw [kitaevEdgeParity, IsHermitian, conjTranspose_smul, conjTranspose_mul,
        show (kitaevLeftEdgeMode hN1)ᴴ = kitaevLeftEdgeMode hN1 from
          (kitaevMajorana_isHermitian N _).eq,
        show (kitaevRightEdgeMode hN1)ᴴ = kitaevRightEdgeMode hN1 from
          (kitaevMajorana_isHermitian N _).eq, hanti, smul_neg]; simp,
    by rw [kitaevEdgeParity, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_assoc,
        ← mul_assoc (kitaevRightEdgeMode hN1), hanti,
        neg_mul (kitaevLeftEdgeMode hN1 * kitaevRightEdgeMode hN1), mul_neg (kitaevLeftEdgeMode _),
        mul_assoc (kitaevLeftEdgeMode _) (kitaevRightEdgeMode _),
        ← mul_assoc (kitaevLeftEdgeMode _) (kitaevLeftEdgeMode _),
        show kitaevLeftEdgeMode hN1 * kitaevLeftEdgeMode hN1 = 1 from kitaevMajorana_mul_self N _,
        one_mul,
        show kitaevRightEdgeMode hN1 * kitaevRightEdgeMode hN1 = 1 from kitaevMajorana_mul_self N _]
       simp,
    (halg.2.2.2.2.1.mul_left halg.2.2.2.2.2.1).smul_left _,
    by change kitaevEdgeParity hN1 * kitaevFermionParity N = _
       rw [kitaevEdgeParity, Matrix.smul_mul, Matrix.mul_smul, mul_assoc,
         eq_neg_of_add_eq_zero_right halg.2.2.2.2.2.2.2.2, mul_neg, ← mul_assoc,
         eq_neg_of_add_eq_zero_right halg.2.2.2.2.2.2.2.1, neg_mul, neg_neg, mul_assoc]⟩

/-- Ground-state subspace of \(H_{\mathrm{open}, N}\) with fermion parity \(\varepsilon\). -/
abbrev kitaevGroundParitySector (N : ℕ) (ε : ℂ) :=
  ↥(ManyBody.groundSpace (kitaevOpenHamiltonian N) (-((N - 1 : ℕ) : ℝ)) ⊓
    Module.End.eigenspace (Matrix.toEuclideanLin (kitaevFermionParity N)) ε)

/-- An edge mode that commutes with the Hamiltonian, squares to one and is odd under parity
exchanges the two parity sectors of the ground space. -/
def edgeModeParityEquivAux {N : ℕ} (M : ChainMat N) (hsq : M * M = 1)
    (hH : Commute M (kitaevOpenHamiltonian N))
    (hP : kitaevFermionParity N * M + M * kitaevFermionParity N = 0) :
    kitaevGroundParitySector N 1 ≃ₗ[ℂ] kitaevGroundParitySector N (-1) :=
  have hmap : ∀ {ε : ℂ} (v : kitaevGroundParitySector N ε),
      toEuclideanLin M v.val ∈ ManyBody.groundSpace (kitaevOpenHamiltonian N) (-((N - 1 : ℕ) : ℝ)) ∧
      toEuclideanLin (kitaevFermionParity N) (toEuclideanLin M v.val) =
        (-ε) • toEuclideanLin M v.val := fun v =>
    ⟨by have hgs := ManyBody.mem_groundSpace_iff.mp v.property.1
        rw [ManyBody.mem_groundSpace_iff, toEucl_mul, hH.eq.symm, ← toEucl_mul, hgs, map_smul],
     by rw [toEucl_mul, eq_neg_of_add_eq_zero_left hP, map_neg, LinearMap.neg_apply, ← toEucl_mul,
          Module.End.mem_eigenspace_iff.mp v.property.2, map_smul, neg_smul]⟩
  have hinv : ∀ v : ChainVec N, toEuclideanLin M (toEuclideanLin M v) = v := fun v => by
    rw [toEucl_mul, hsq, toLpLin_one, LinearMap.id_apply]
  { toFun := fun v => ⟨_, (hmap v).1, Module.End.mem_eigenspace_iff.mpr (hmap v).2⟩
    map_add' := fun _ _ => by ext; simp
    map_smul' := fun _ _ => by ext; simp
    invFun := fun v =>
      ⟨_, (hmap v).1, Module.End.mem_eigenspace_iff.mpr (by simpa using (hmap v).2)⟩
    left_inv := fun v => Subtype.ext (hinv v.val), right_inv := fun v => Subtype.ext (hinv v.val) }

/-- Source: arXiv:cond-mat/0010440, §2. \(\gamma_0\) swaps the even and odd ground sectors. -/
def kitaevLeftEdgeModeParityEquiv {N : ℕ} (hN : 1 ≤ N) :
    kitaevGroundParitySector N 1 ≃ₗ[ℂ] kitaevGroundParitySector N (-1) :=
  edgeModeParityEquivAux (kitaevLeftEdgeMode hN) (kitaevMajorana_mul_self N _)
    (kitaevEdgeModes_forms_and_algebra hN).2.2.2.2.1
    (kitaevEdgeModes_forms_and_algebra hN).2.2.2.2.2.2.2.1
/-- Source: arXiv:cond-mat/0010440, §2. \(\gamma_{2N-1}\) swaps the even and odd ground sectors. -/
def kitaevRightEdgeModeParityEquiv {N : ℕ} (hN : 1 ≤ N) :
    kitaevGroundParitySector N 1 ≃ₗ[ℂ] kitaevGroundParitySector N (-1) :=
  edgeModeParityEquivAux (kitaevRightEdgeMode hN) (kitaevMajorana_mul_self N _)
    (kitaevEdgeModes_forms_and_algebra hN).2.2.2.2.2.1
    (kitaevEdgeModes_forms_and_algebra hN).2.2.2.2.2.2.2.2

/-! ### Hadamard diagonalization, parity-split ground space, and `kitaevTensor` bridge -/

/-- The \(N\)-qubit Hadamard matrix \(H^{\otimes N}\). -/
def kitaevHadamard (N : ℕ) : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  Matrix.of fun σ s =>
    ((Real.sqrt 2 : ℂ)⁻¹) ^ N * ∏ j : Fin N, (-1 : ℂ) ^ ((σ j).val * (s j).val)
/-- Open-chain domain walls of `s`: bonds \(0 \le j < N - 1\) with \(s_j \neq s_{j+1}\). -/
def kitaevOpenDomainWalls {N : ℕ} (s : Fin N → Fin 2) : Finset (Fin (N - 1)) :=
  univ.filter fun j : Fin (N - 1) => s ⟨j.val, by omega⟩ ≠ s ⟨j.val + 1, by omega⟩
private abbrev dwDiag (N : ℕ) : ChainMat N :=
  diagonal fun s => (2 : ℂ) * ((kitaevOpenDomainWalls s).card : ℂ)

/-- \(H^{\otimes N}\) is a real symmetric unitary involution conjugating \(X_j \mapsto Z_j\)
and diagonalizing \(H_{\mathrm{open}, N}^{\mathrm{FF}}\) and \(H_{\mathrm{open}, N}\). -/
theorem kitaevHadamard_diag (N : ℕ) :
    (kitaevHadamard N).IsHermitian ∧ kitaevHadamard N * kitaevHadamard N = 1 ∧
      kitaevHadamard N ∈ unitaryGroup (Fin N → Fin 2) ℂ ∧
      (∀ j : Fin N, kitaevHadamard N * kitaevSiteX j * kitaevHadamard N = kitaevSiteZ j) ∧
      kitaevHadamard N * kitaevOpenFFHamiltonian N * kitaevHadamard N =
        diagonal (fun s => (2 : ℂ) * ((kitaevOpenDomainWalls s).card : ℂ)) ∧
      kitaevHadamard N * kitaevOpenHamiltonian N * kitaevHadamard N =
        diagonal fun s => -((N - 1 : ℕ) : ℂ) + (2 : ℂ) * ((kitaevOpenDomainWalls s).card : ℂ) := by
  have hH : (kitaevHadamard N).IsHermitian := by
    rw [IsHermitian]; ext σ s
    simp only [conjTranspose_apply, kitaevHadamard, of_apply, star_mul', star_pow, star_inv₀,
      Complex.star_def, Complex.conj_ofReal, star_prod, star_neg, star_one, mul_comm ((s _).val)]
  have hsq : kitaevHadamard N * kitaevHadamard N = 1 := by
    ext σ τ; rw [Matrix.mul_apply]
    have h2 : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
      simpa [one_div] using Complex.ofReal_sqrt_inv_mul_self 2 (by norm_num)
    simp_rw [show ∀ s, kitaevHadamard N σ s * kitaevHadamard N s τ =
        ∏ j : Fin N, (2 : ℂ)⁻¹ * (-1 : ℂ) ^ ((σ j).val * (s j).val + (s j).val * (τ j).val)
      from fun s => by simp only [kitaevHadamard, of_apply, prod_mul_distrib, prod_const,
        card_univ, Fintype.card_fin, ← h2, pow_add]; ring]
    rw [← Fintype.prod_sum (fun (j : Fin N) (b : Fin 2) =>
        (2 : ℂ)⁻¹ * (-1 : ℂ) ^ ((σ j).val * b.val + b.val * (τ j).val))]
    simp_rw [← mul_sum, show ∀ j : Fin N, (2 : ℂ)⁻¹ * ∑ b : Fin 2,
        (-1 : ℂ) ^ ((σ j).val * b.val + b.val * (τ j).val) = if σ j = τ j then 1 else 0 from
      fun j => by rw [Fin.sum_univ_two]; generalize σ j = a; generalize τ j = b
                  fin_cases a <;> fin_cases b <;> norm_num]
    by_cases h : σ = τ
    · subst h; simp
    · rw [one_apply_ne h]; obtain ⟨j, hj⟩ := Function.ne_iff.mp h
      exact prod_eq_zero (mem_univ j) (by simp [hj])
  have hconjX : ∀ j : Fin N,
      kitaevHadamard N * kitaevSiteX j * kitaevHadamard N = kitaevSiteZ j := fun j => by
    have hcomm : kitaevSiteX j * kitaevHadamard N = kitaevHadamard N * kitaevSiteZ j := by
      ext σ s; rw [siteX_mul_apply, kitaevSiteZ, mul_diagonal]
      simp only [kitaevHadamard, of_apply]; rw [mul_assoc]; congr 1
      rw [← mul_prod_erase univ _ (mem_univ j), ← mul_prod_erase univ _ (mem_univ j),
        prod_flipBit_erase univ j σ (fun k b => (-1 : ℂ) ^ (b.val * (s k).val)), flipBit,
        Function.update_self, show (-1 : ℂ) ^ ((σ j + 1).val * (s j).val) =
          (-1 : ℂ) ^ ((σ j).val * (s j).val) * (-1 : ℂ) ^ (s j).val by
          generalize σ j = a; generalize s j = b; fin_cases a <;> fin_cases b <;> norm_num]; ring
    rw [mul_assoc, hcomm, ← mul_assoc, hsq, one_mul]
  have hFF : kitaevHadamard N * kitaevOpenFFHamiltonian N * kitaevHadamard N = dwDiag N := by
    rw [(kitaevOpenHamiltonian_forms_and_posSemidef N).2.2.2.2.1, mul_sum, sum_mul]
    simp_rw [show ∀ j : Fin (N - 1), kitaevHadamard N *
        (1 - kitaevSiteX ⟨j.val, by omega⟩ * kitaevSiteX ⟨j.val + 1, by omega⟩) *
        kitaevHadamard N = 1 - kitaevSiteZ ⟨j.val, by omega⟩ * kitaevSiteZ ⟨j.val + 1, by omega⟩
      from fun j => by
        rw [mul_sub, sub_mul, mul_one, hsq, ← hconjX ⟨j.val, by omega⟩,
          ← hconjX ⟨j.val + 1, by omega⟩]; simp only [mul_assoc]
        rw [← mul_assoc (kitaevHadamard N) (kitaevHadamard N), hsq, one_mul]]
    ext s t; by_cases hst : s = t
    · subst hst; simp only [Matrix.sum_apply, Matrix.sub_apply, one_apply_eq, kitaevSiteZ,
        diagonal_mul_diagonal, diagonal_apply_eq, kitaevOpenDomainWalls]
      rw [show (∑ j : Fin (N - 1), (1 - (-1 : ℂ) ^ (s ⟨j.val, by omega⟩).val *
          (-1 : ℂ) ^ (s ⟨j.val + 1, by omega⟩).val)) = ∑ j : Fin (N - 1),
          if s ⟨j.val, by omega⟩ ≠ s ⟨j.val + 1, by omega⟩ then (2 : ℂ) else 0 from
        sum_congr rfl fun j _ => by
          generalize s ⟨j.val, by omega⟩ = a; generalize s ⟨j.val + 1, by omega⟩ = b
          fin_cases a <;> fin_cases b <;> norm_num]
      simp [sum_ite]; ring
    · simp [Matrix.sum_apply, Matrix.sub_apply, one_apply_ne hst, kitaevSiteZ,
        diagonal_mul_diagonal, diagonal_apply_ne _ hst]
  refine ⟨hH, hsq, mem_unitaryGroup_iff.mpr (show _ * _ᴴ = 1 by rw [hH.eq, hsq]), hconjX, hFF, ?_⟩
  rw [show kitaevOpenHamiltonian N = kitaevOpenFFHamiltonian N - ((N - 1 : ℕ) : ℂ) • 1 by
      simp [kitaevOpenFFHamiltonian],
    mul_sub, sub_mul, hFF, Matrix.mul_smul, Matrix.smul_mul, mul_one, hsq]
  ext s t; by_cases hst : s = t
  · subst hst; simp [add_comm, sub_eq_add_neg]
  · simp [Matrix.sub_apply, diagonal_apply_ne _ hst, one_apply_ne hst]

private lemma hadamard_inner {N : ℕ} (u v : ChainVec N) :
    ⟪toEuclideanLin (kitaevHadamard N) u, toEuclideanLin (kitaevHadamard N) v⟫_ℂ = ⟪u, v⟫_ℂ := by
  rw [isSymmetric_toEuclideanLin_iff.mpr (kitaevHadamard_diag N).1, toEucl_mul,
    (kitaevHadamard_diag N).2.1, toLpLin_one, LinearMap.id_apply]

/-- The \(X\)-basis product ket \(\ket{s}_X = H^{\otimes N} \ket{s}\). -/
def kitaevXBasisKet {N : ℕ} (s : Fin N → Fin 2) : EuclideanSpace ℂ (Fin N → Fin 2) :=
  WithLp.toLp 2 fun σ => kitaevHadamard N σ s
/-- Even-parity ground state \(\ket{\psi_+}\). -/
def kitaevGroundEven (N : ℕ) : EuclideanSpace ℂ (Fin N → Fin 2) :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (kitaevXBasisKet (fun _ => 0) + kitaevXBasisKet (fun _ => 1))
/-- Odd-parity ground state \(\ket{\psi_-}\). -/
def kitaevGroundOdd (N : ℕ) : EuclideanSpace ℂ (Fin N → Fin 2) :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (kitaevXBasisKet (fun _ => 0) - kitaevXBasisKet (fun _ => 1))

private lemma xBasisKet_eq_hadamard_single {N : ℕ} (s : Fin N → Fin 2) :
    kitaevXBasisKet s = toEuclideanLin (kitaevHadamard N) (EuclideanSpace.single s (1 : ℂ)) := by
  ext σ; simp [kitaevXBasisKet, toLpLin_apply]
private lemma inner_xBasisKet {N : ℕ} (s t : Fin N → Fin 2) :
    ⟪kitaevXBasisKet s, kitaevXBasisKet t⟫_ℂ = if s = t then 1 else 0 := by
  rw [xBasisKet_eq_hadamard_single, xBasisKet_eq_hadamard_single, hadamard_inner,
    EuclideanSpace.inner_single_left]; simp [PiLp.single_apply]
private lemma toEuclideanLin_diag_single {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℂ)
    (s : n) : toEuclideanLin (diagonal d) (EuclideanSpace.single s (1 : ℂ)) =
      d s • EuclideanSpace.single s (1 : ℂ) := by
  ext t; by_cases h : t = s <;> simp [toLpLin_apply, h]

/-- Exact \(X\)-basis eigenrelation for \(H_{\mathrm{open}, N}^{\mathrm{FF}}\). -/
theorem kitaevOpenFFHamiltonian_xBasisKet {N : ℕ} (s : Fin N → Fin 2) :
    Matrix.toEuclideanLin (kitaevOpenFFHamiltonian N) (kitaevXBasisKet s) =
      ((2 : ℂ) * ((kitaevOpenDomainWalls s).card : ℂ)) • kitaevXBasisKet s := by
  rw [xBasisKet_eq_hadamard_single, toEucl_mul,
    show kitaevOpenFFHamiltonian N * kitaevHadamard N = kitaevHadamard N * dwDiag N by
      rw [dwDiag, ← (kitaevHadamard_diag N).2.2.2.2.1, ← mul_assoc, ← mul_assoc,
        (kitaevHadamard_diag N).2.1, one_mul],
    ← toEucl_mul, toEuclideanLin_diag_single, map_smul]

private lemma domainWalls_eq_empty_iff {N : ℕ} (hN : 2 ≤ N) (s : Fin N → Fin 2) :
    kitaevOpenDomainWalls s = ∅ ↔ s = (fun _ => 0) ∨ s = (fun _ => 1) := by
  refine ⟨fun h => ?_, by rintro (rfl | rfl) <;> ext j <;> simp [kitaevOpenDomainWalls]⟩
  have hstep : ∀ k : ℕ, (hk : k < N) → s ⟨k, hk⟩ = s ⟨0, by omega⟩ := fun k hk => by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hm : (⟨k, by omega⟩ : Fin (N - 1)) ∉ kitaevOpenDomainWalls s := by simp [h]
      simp only [kitaevOpenDomainWalls, mem_filter, mem_univ, true_and, not_not] at hm
      exact hm.symm.trans (ih (by omega))
  generalize hs0 : s ⟨0, by omega⟩ = a
  fin_cases a <;> [left; right] <;> exact funext fun ⟨k, hk⟩ => (hstep k hk).trans hs0

/-- For \(N \ge 2\), \(\ket{\psi_\pm}\) are orthonormal parity eigenstates with ground energy
\(-(N - 1)\), swapped by \(\gamma_0\) and \(\gamma_{2N-1}\). -/
theorem kitaevGroundStates_props {N : ℕ} (hN : 2 ≤ N) :
    ⟪kitaevGroundEven N, kitaevGroundEven N⟫_ℂ = 1 ∧
      ⟪kitaevGroundOdd N, kitaevGroundOdd N⟫_ℂ = 1 ∧
      ⟪kitaevGroundEven N, kitaevGroundOdd N⟫_ℂ = 0 ∧
      Matrix.toEuclideanLin (kitaevOpenHamiltonian N) (kitaevGroundEven N) =
        (-((N - 1 : ℕ) : ℂ)) • kitaevGroundEven N ∧
      Matrix.toEuclideanLin (kitaevOpenHamiltonian N) (kitaevGroundOdd N) =
        (-((N - 1 : ℕ) : ℂ)) • kitaevGroundOdd N ∧
      Matrix.toEuclideanLin (kitaevFermionParity N) (kitaevGroundEven N) = kitaevGroundEven N ∧
      Matrix.toEuclideanLin (kitaevFermionParity N) (kitaevGroundOdd N) = -kitaevGroundOdd N ∧
      Matrix.toEuclideanLin (kitaevLeftEdgeMode (by omega)) (kitaevGroundEven N) =
        kitaevGroundOdd N ∧
      Matrix.toEuclideanLin (kitaevRightEdgeMode (by omega)) (kitaevGroundEven N) =
        Complex.I • kitaevGroundOdd N := by
  have hN1 : 1 ≤ N := by omega
  have hne : (fun _ : Fin N => (0 : Fin 2)) ≠ fun _ => 1 := fun h => by
    have := congrFun h ⟨0, by omega⟩; simp at this
  have hsq2 : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    simpa [one_div] using Complex.ofReal_sqrt_inv_mul_self 2 (by norm_num)
  have hin : ∀ (u v : Fin N → Fin 2) (_ : u ≠ v) (a b : ℂ),
      ⟪((Real.sqrt 2 : ℂ)⁻¹) • (kitaevXBasisKet u + a • kitaevXBasisKet v),
        ((Real.sqrt 2 : ℂ)⁻¹) • (kitaevXBasisKet u + b • kitaevXBasisKet v)⟫_ℂ =
      (2 : ℂ)⁻¹ * (1 + conj a * b) := fun u v huv a b => by
    simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_xBasisKet,
      huv, huv.symm, ↓reduceIte, map_inv₀, Complex.conj_ofReal]
    linear_combination (1 + conj a * b) * hsq2
  have hE : ∀ v, toEuclideanLin (kitaevOpenFFHamiltonian N) v = 0 →
      toEuclideanLin (kitaevOpenHamiltonian N) v = (-((N - 1 : ℕ) : ℂ)) • v := fun v hv => by
    rw [kitaevOpenFFHamiltonian, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      toLpLin_one, LinearMap.id_apply] at hv; rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hv
  have hP0 : toEuclideanLin (kitaevFermionParity N) (kitaevXBasisKet (fun _ => 0)) =
      kitaevXBasisKet (fun _ => 1) := by
    ext σ; simp [toLpLin_apply, kitaevFermionParity, kitaevZString, mulVec_diagonal,
      kitaevXBasisKet, kitaevHadamard]; ring
  have hP1 : toEuclideanLin (kitaevFermionParity N) (kitaevXBasisKet (fun _ => 1)) =
      kitaevXBasisKet (fun _ => 0) := by
    rw [← hP0, toEucl_mul, (kitaevFermionParity_props N).2.1, toLpLin_one, LinearMap.id_apply]
  have hPeven : toEuclideanLin (kitaevFermionParity N) (kitaevGroundEven N) = kitaevGroundEven N :=
    by rw [kitaevGroundEven, map_smul, map_add, hP0, hP1, add_comm]
  have hXsite : ∀ (j : Fin N) (a : Fin 2),
      toEuclideanLin (kitaevSiteX j) (kitaevXBasisKet (fun _ => a)) =
        ((-1 : ℂ) ^ a.val) • kitaevXBasisKet (fun _ => a) := fun j a => by
    rw [xBasisKet_eq_hadamard_single, toEucl_mul,
      show kitaevSiteX j * kitaevHadamard N = kitaevHadamard N * kitaevSiteZ j by
        rw [← (kitaevHadamard_diag N).2.2.2.1 j, ← mul_assoc, ← mul_assoc,
          (kitaevHadamard_diag N).2.1, one_mul],
      ← toEucl_mul, kitaevSiteZ, toEuclideanLin_diag_single, map_smul]
  have hL0 : toEuclideanLin (kitaevLeftEdgeMode hN1) (kitaevGroundEven N) = kitaevGroundOdd N := by
    rw [(kitaevEdgeModes_forms_and_algebra hN1).1, kitaevGroundEven, kitaevGroundOdd, map_smul,
      map_add, hXsite, hXsite]; simp [sub_eq_add_neg]
  refine ⟨by have h := hin _ _ hne 1 1; rw [one_smul] at h; rw [kitaevGroundEven, h]; norm_num,
    by have h := hin _ _ hne (-1) (-1); simp only [neg_one_smul, ← sub_eq_add_neg] at h
       rw [kitaevGroundOdd, h]; norm_num,
    by have h := hin _ _ hne 1 (-1); simp only [one_smul, neg_one_smul, ← sub_eq_add_neg] at h
       rw [kitaevGroundEven, kitaevGroundOdd, h]; norm_num,
    hE _ (by simp [kitaevGroundEven, kitaevOpenFFHamiltonian_xBasisKet, kitaevOpenDomainWalls]),
    hE _ (by simp [kitaevGroundOdd, kitaevOpenFFHamiltonian_xBasisKet, kitaevOpenDomainWalls]),
    hPeven, by rw [kitaevGroundOdd, map_smul, map_sub, hP0, hP1, ← smul_neg, neg_sub], hL0, ?_⟩
  have hXX : ∀ a : Fin 2, toEuclideanLin (kitaevSiteX (⟨0, by omega⟩ : Fin N) *
      kitaevSiteX (⟨N - 1, by omega⟩ : Fin N)) (kitaevXBasisKet (fun _ => a)) =
      kitaevXBasisKet (fun _ => a) := fun a => by
    rw [← toEucl_mul, hXsite, map_smul, hXsite, smul_smul]; fin_cases a <;> simp
  rw [show kitaevRightEdgeMode hN1 = Complex.I • (kitaevLeftEdgeMode hN1 * kitaevEdgeParity hN1)
      by rw [kitaevEdgeParity, Matrix.mul_smul, smul_smul, ← mul_assoc,
        show kitaevLeftEdgeMode hN1 * kitaevLeftEdgeMode hN1 = 1 from kitaevMajorana_mul_self N _,
        one_mul]; simp,
    map_smul, LinearMap.smul_apply, ← toEucl_mul,
    show toEuclideanLin (kitaevEdgeParity hN1) (kitaevGroundEven N) = kitaevGroundEven N by
      rw [(kitaevEdgeParity_identities_and_props hN).2.1, ← toEucl_mul, kitaevGroundEven,
        map_smul, map_add, hXX 0, hXX 1]; exact hPeven, hL0]

/-- Exact twofold parity-split ground space \(\operatorname{span}_{\mathbb{C}}\{\ket{\psi_+},
\ket{\psi_-}\}\) of complex dimension \(2\) for \(N \ge 2\). -/
theorem kitaevOpenHamiltonian_groundSpace_eq_and_finrank {N : ℕ} (hN : 2 ≤ N) :
    LinearMap.ker (Matrix.toEuclideanLin (kitaevOpenFFHamiltonian N)) =
        Submodule.span ℂ ({kitaevGroundEven N, kitaevGroundOdd N} :
          Set (EuclideanSpace ℂ (Fin N → Fin 2))) ∧
      ManyBody.groundSpace (kitaevOpenHamiltonian N) (-((N - 1 : ℕ) : ℝ)) =
        Submodule.span ℂ ({kitaevGroundEven N, kitaevGroundOdd N} :
          Set (EuclideanSpace ℂ (Fin N → Fin 2))) ∧
      Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin (kitaevOpenFFHamiltonian N))) = 2 := by
  have hker : LinearMap.ker (toEuclideanLin (kitaevOpenFFHamiltonian N)) =
      Submodule.span ℂ ({kitaevGroundEven N, kitaevGroundOdd N} : Set (ChainVec N)) := by
    have hs : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
    have hinv : (Real.sqrt 2 : ℂ) / 2 * (Real.sqrt 2 : ℂ)⁻¹ = 1 / 2 := by field_simp
    have h01 : kitaevXBasisKet (fun _ : Fin N => (0 : Fin 2)) =
          ((Real.sqrt 2 : ℂ) / 2) • (kitaevGroundEven N + kitaevGroundOdd N) ∧
        kitaevXBasisKet (fun _ : Fin N => (1 : Fin 2)) =
          ((Real.sqrt 2 : ℂ) / 2) • (kitaevGroundEven N - kitaevGroundOdd N) := by
      constructor <;> (simp only [kitaevGroundEven, kitaevGroundOdd, ← smul_add, ← smul_sub,
        smul_smul, hinv]; ext; simp; ring)
    refine le_antisymm (fun v hv => ?_) (Submodule.span_le.mpr <| by
      rintro _ (rfl | rfl) <;> simp [kitaevGroundEven, kitaevGroundOdd,
        kitaevOpenFFHamiltonian_xBasisKet, kitaevOpenDomainWalls])
    set w := toEuclideanLin (kitaevHadamard N) v
    have hDw : toEuclideanLin (dwDiag N) w = 0 := by
      rw [toEucl_mul, dwDiag, ← (kitaevHadamard_diag N).2.2.2.2.1, mul_assoc,
        (kitaevHadamard_diag N).2.1, mul_one, ← toEucl_mul, LinearMap.mem_ker.mp hv, map_zero]
    have hw : w = w (fun _ => 0) • EuclideanSpace.single (fun _ : Fin N => (0 : Fin 2)) 1 +
        w (fun _ => 1) • EuclideanSpace.single (fun _ : Fin N => (1 : Fin 2)) 1 := by
      have hne : (fun _ : Fin N => (0 : Fin 2)) ≠ fun _ => 1 := fun h => by
        have := congrFun h ⟨0, by omega⟩; simp at this
      ext s; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
      by_cases h0 : s = fun _ => 0; · subst h0; simp [hne]
      by_cases h1 : s = fun _ => 1; · subst h1; simp [h0]
      have hcard : (kitaevOpenDomainWalls s).card ≠ 0 := card_ne_zero.mpr
        (ne_empty_iff_nonempty.mp fun he => ((domainWalls_eq_empty_iff hN s).mp he).elim h0 h1)
      have hws := congrArg (fun u : ChainVec N => u s) hDw
      simp only [toLpLin_apply, mulVec_diagonal, PiLp.zero_apply] at hws
      simp [h0, h1, (mul_eq_zero.mp hws).resolve_left
        (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hcard))]
    have hHw := congrArg (toEuclideanLin (kitaevHadamard N)) hw
    rw [toEucl_mul, (kitaevHadamard_diag N).2.1, toLpLin_one, LinearMap.id_apply, map_add,
      map_smul, map_smul, ← xBasisKet_eq_hadamard_single, ← xBasisKet_eq_hadamard_single,
      h01.1, h01.2] at hHw
    rw [hHw]; have hsp := fun x (hx : x ∈ ({kitaevGroundEven N, kitaevGroundOdd N} : Set _)) =>
      Submodule.subset_span (R := ℂ) hx
    exact add_mem (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (add_mem (hsp _ (by simp)) (hsp _ (by simp)))))
      (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (sub_mem (hsp _ (by simp)) (hsp _ (by simp)))))
  have hgs : ManyBody.groundSpace (kitaevOpenHamiltonian N) (-((N - 1 : ℕ) : ℝ)) =
      LinearMap.ker (toEuclideanLin (kitaevOpenFFHamiltonian N)) := by
    ext v; simp [ManyBody.mem_groundSpace_iff, kitaevOpenFFHamiltonian, neg_smul,
      add_eq_zero_iff_eq_neg]
  refine ⟨hker, hgs.trans hker, ?_⟩
  rw [hker]; have hgp := kitaevGroundStates_props hN
  have hli : LinearIndependent ℂ (fun i : Fin 2 =>
      if i = 0 then kitaevGroundEven N else kitaevGroundOdd N) := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    fin_cases i <;> [have h := congrArg (⟪kitaevGroundEven N, ·⟫_ℂ) hg;
      have h := congrArg (⟪kitaevGroundOdd N, ·⟫_ℂ) hg] <;>
    · simp only [Fin.sum_univ_two, Fin.isValue, inner_add_right, inner_smul_right, inner_zero_right,
        ↓reduceIte, show ((1 : Fin 2) = 0) ↔ False by decide, hgp.1, hgp.2.1, hgp.2.2.1,
        inner_eq_zero_symm.mp hgp.2.2.1, mul_one, mul_zero, add_zero, zero_add] at h; exact h
  rw [show ({kitaevGroundEven N, kitaevGroundOdd N} : Set _) = Set.range (fun i : Fin 2 =>
      if i = 0 then kitaevGroundEven N else kitaevGroundOdd N) by
      ext v; simp [Fin.exists_fin_two, eq_comm], finrank_span_eq_card hli, Fintype.card_fin]

/-- On-site phase unitary \(U_S = \operatorname{diag}(1, i)^{\otimes N}\). -/
def kitaevPhaseUnitary (N : ℕ) : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  diagonal fun σ => ∏ k : Fin N, if σ k = 1 then Complex.I else 1
private lemma prod_ite_one_eq_pow_count {N : ℕ} (c : ℂ) (σ : Fin N → Fin 2) :
    (∏ k : Fin N, if σ k = 1 then c else 1) = c ^ (List.ofFn σ).count 1 := by
  rw [show (List.ofFn σ).count 1 = (univ.filter fun k : Fin N => σ k = 1).card by
      rw [show List.ofFn σ = (List.finRange N).map σ from
          List.ext_getElem (by simp) fun _ _ _ => by simp,
        List.count_eq_countP, List.countP_map, List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup ((List.nodup_finRange N).filter _)]; congr 1; ext k; simp,
    prod_ite, prod_const, prod_const_one, mul_one]

/-- \(U_S = \operatorname{diag}(1, i)^{\otimes N}\) is unitary. -/
theorem kitaevPhaseUnitary_mem_unitaryGroup (N : ℕ) :
    kitaevPhaseUnitary N ∈ unitaryGroup (Fin N → Fin 2) ℂ := by
  refine mem_unitaryGroup_iff.mpr (show kitaevPhaseUnitary N * (kitaevPhaseUnitary N)ᴴ = 1 by
    rw [kitaevPhaseUnitary, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext σ; simp only [Pi.star_apply, star_prod, ← prod_mul_distrib]
    exact prod_eq_one fun k _ => by split_ifs <;> simp)

/-- Source: arXiv:1610.07849, `FermionicMPS.tex` line 286. Open-boundary MPS bridge to
`kitaevTensor` via the on-site phase unitary \(U_S = \operatorname{diag}(1, i)^{\otimes N}\). -/
theorem openState_kitaevTensor_groundSpace_bridge {N : ℕ} (hN : 2 ≤ N) :
    openState (Pi.single 0 1) (Pi.single 0 1) kitaevTensor N =
        ((Real.sqrt 2 : ℂ) ^ (N - 1)) •
          (kitaevPhaseUnitary N *ᵥ WithLp.ofLp (kitaevGroundEven N)) ∧
      openState (Pi.single 0 1) (Pi.single 1 1) kitaevTensor N =
        ((-Complex.I) * (Real.sqrt 2 : ℂ) ^ (N - 1)) •
          (kitaevPhaseUnitary N *ᵥ WithLp.ofLp (kitaevGroundOdd N)) ∧
      groundSpace kitaevTensor N =
        (LinearMap.ker (Matrix.toLin' (kitaevOpenFFHamiltonian N))).map
          (Matrix.toLin' (kitaevPhaseUnitary N)) ∧
      groundSpace kitaevTensor N = LinearMap.ker (Matrix.toLin'
          (kitaevPhaseUnitary N * kitaevOpenFFHamiltonian N * (kitaevPhaseUnitary N)ᴴ)) := by
  have hs : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
  have hsingle : ∀ (M : Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin 2),
      (Pi.single a (1 : ℂ)) ⬝ᵥ M *ᵥ (Pi.single b (1 : ℂ)) = M a b := fun M a b => by
    fin_cases a <;> fin_cases b <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  have htwist : ∀ m : ℕ, kitaevTwist ^ (2 * m) = (-1 : ℂ) ^ m • 1 := fun m => by
    rw [pow_mul, show kitaevTwist ^ 2 = (-1 : ℂ) • 1 by
      rw [sq]; ext a b; fin_cases a <;> fin_cases b <;>
        simp [kitaevTwist], smul_pow, one_pow]
  have hval : ∀ c : ℕ, (kitaevTwist ^ c) 0 0 = Complex.I ^ c * ((1 + (-1 : ℂ) ^ c) / 2) ∧
      (kitaevTwist ^ c) 0 1 = (-Complex.I) * Complex.I ^ c * ((1 - (-1 : ℂ) ^ c) / 2) := fun c => by
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' c
    · rw [htwist]; simp [pow_mul, Complex.I_sq]
    · rw [pow_succ, htwist, Matrix.smul_mul, one_mul,
        show Complex.I ^ (2 * m + 1) = (-1 : ℂ) ^ m * Complex.I by
          rw [pow_succ, pow_mul, Complex.I_sq],
        show (-1 : ℂ) ^ (2 * m + 1) = -1 by rw [pow_succ, pow_mul]; norm_num]
      exact ⟨by simp [kitaevTwist], by simp [kitaevTwist]; linear_combination ((-1 : ℂ) ^ m) *
        Complex.I_mul_I⟩
  have hcancel : (Real.sqrt 2 : ℂ) ^ (N - 1) * ((Real.sqrt 2 : ℂ)⁻¹ *
      ((Real.sqrt 2 : ℂ)⁻¹) ^ N) = 1 / 2 := by
    rw [inv_pow, show (Real.sqrt 2 : ℂ) ^ N = (Real.sqrt 2 : ℂ) ^ (N - 1) * (Real.sqrt 2 : ℂ) by
      rw [← pow_succ, show N - 1 + 1 = N by omega]]
    field_simp; exact_mod_cast (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)).symm
  have hprod : ∀ σ : Fin N → Fin 2,
      (∏ j : Fin N, (-1 : ℂ) ^ (σ j).val) = (-1 : ℂ) ^ (List.ofFn σ).count 1 := fun σ => by
    rw [← prod_ite_one_eq_pow_count (-1 : ℂ) σ]
    exact prod_congr rfl fun j _ => by generalize σ j = a; fin_cases a <;> norm_num
  have hdiag : openState (Pi.single 0 1) (Pi.single 0 1) kitaevTensor N = ((Real.sqrt 2 : ℂ) ^
      (N - 1)) • (kitaevPhaseUnitary N *ᵥ WithLp.ofLp (kitaevGroundEven N)) := by
    ext σ; simp only [openState_apply, openCoeff_def, hsingle, kitaevTensor_evalWord, Pi.smul_apply,
      smul_eq_mul, kitaevPhaseUnitary, mulVec_diagonal, prod_ite_one_eq_pow_count, (hval _).1]
    rw [show (WithLp.ofLp (kitaevGroundEven N)) σ = (Real.sqrt 2 : ℂ)⁻¹ *
      ((Real.sqrt 2 : ℂ)⁻¹) ^ N * (1 + (-1 : ℂ) ^ (List.ofFn σ).count 1) by
      simp [kitaevGroundEven, kitaevXBasisKet, kitaevHadamard, hprod σ]; ring]
    linear_combination -(Complex.I ^ (List.ofFn σ).count 1 *
      (1 + (-1 : ℂ) ^ (List.ofFn σ).count 1)) * hcancel
  have hoff : openState (Pi.single 0 1) (Pi.single 1 1) kitaevTensor N = ((-Complex.I) *
      (Real.sqrt 2 : ℂ) ^ (N - 1)) • (kitaevPhaseUnitary N *ᵥ WithLp.ofLp (kitaevGroundOdd N)) := by
    ext σ; simp only [openState_apply, openCoeff_def, hsingle, kitaevTensor_evalWord, Pi.smul_apply,
      smul_eq_mul, kitaevPhaseUnitary, mulVec_diagonal, prod_ite_one_eq_pow_count, (hval _).2]
    rw [show (WithLp.ofLp (kitaevGroundOdd N)) σ = (Real.sqrt 2 : ℂ)⁻¹ *
      ((Real.sqrt 2 : ℂ)⁻¹) ^ N * (1 - (-1 : ℂ) ^ (List.ofFn σ).count 1) by
      simp [kitaevGroundOdd, kitaevXBasisKet, kitaevHadamard, hprod σ]; ring]
    linear_combination (Complex.I * Complex.I ^ (List.ofFn σ).count 1 *
      (1 - (-1 : ℂ) ^ (List.ofFn σ).count 1)) * hcancel
  have himg : groundSpace kitaevTensor N =
      (LinearMap.ker (toLin' (kitaevOpenFFHamiltonian N))).map (toLin' (kitaevPhaseUnitary N)) := by
    have hker' : LinearMap.ker (toLin' (kitaevOpenFFHamiltonian N)) =
        Submodule.span ℂ ({WithLp.ofLp (kitaevGroundEven N), WithLp.ofLp (kitaevGroundOdd N)} :
          Set (NSiteSpace (Fin 2) N)) := by
      have h := congrArg (Submodule.map (WithLp.linearEquiv 2 ℂ ((Fin N → Fin 2) → ℂ)).toLinearMap)
        (kitaevOpenHamiltonian_groundSpace_eq_and_finrank hN).1
      rw [Submodule.map_span, Set.image_insert_eq, Set.image_singleton] at h
      exact (show LinearMap.ker (toLin' (kitaevOpenFFHamiltonian N)) = _ by
        ext v
        simp only [LinearMap.mem_ker, Submodule.mem_map, LinearEquiv.coe_toLinearMap]
        constructor
        · intro hv; exact ⟨WithLp.toLp 2 v, WithLp.ofLp_injective 2 (by simpa using hv), rfl⟩
        · rintro ⟨w, hw, rfl⟩; simpa [toLpLin_apply, toLin'_apply', mulVecLin_apply] using
            congrArg WithLp.ofLp hw
        ).trans h
    rw [hker', Submodule.map_span, Set.image_insert_eq, Set.image_singleton,
      groundSpace_eq_span_openState]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨⟨vL, vR⟩, rfl⟩; dsimp only
      rw [show openState vL vR kitaevTensor N =
          (vL 0 * vR 0 + vL 1 * vR 1) • openState (Pi.single 0 1) (Pi.single 0 1) kitaevTensor N +
          (vL 0 * vR 1 - vL 1 * vR 0) • openState (Pi.single 0 1) (Pi.single 1 1) kitaevTensor N by
        ext σ; have hent := kitaevTensor_evalWord_entries (List.ofFn σ)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, openState_apply, openCoeff_def,
          hsingle]
        simp only [mulVec, dotProduct, Fin.sum_univ_two]
        rw [hent.1, show Kraus.evalWord kitaevTensor (List.ofFn σ) 1 0 =
          -Kraus.evalWord kitaevTensor (List.ofFn σ) 0 1 by linear_combination hent.2]; ring,
        hdiag, hoff]
      exact add_mem
        (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
        (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
    · have hinv : ∀ {c : ℂ} {x y : NSiteSpace (Fin 2) N}, c ≠ 0 → y = c • x → x = c⁻¹ • y :=
        fun hc h => by rw [h, smul_smul, inv_mul_cancel₀ hc, one_smul]
      rintro _ (rfl | rfl)
      · rw [show toLin' (kitaevPhaseUnitary N) (WithLp.ofLp (kitaevGroundEven N)) = _ from
          hinv (pow_ne_zero _ hs) hdiag]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(Pi.single 0 1, Pi.single 0 1), rfl⟩)
      · rw [show toLin' (kitaevPhaseUnitary N) (WithLp.ofLp (kitaevGroundOdd N)) = _ from
          hinv (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (pow_ne_zero _ hs)) hoff]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(Pi.single 0 1, Pi.single 1 1), rfl⟩)
  refine ⟨hdiag, hoff, himg, ?_⟩
  have hU := kitaevPhaseUnitary_mem_unitaryGroup N
  have hU1 : kitaevPhaseUnitary N * (kitaevPhaseUnitary N)ᴴ = 1 := mem_unitaryGroup_iff.mp hU
  have hU2 : (kitaevPhaseUnitary N)ᴴ * kitaevPhaseUnitary N = 1 := mem_unitaryGroup_iff'.mp hU
  rw [himg]; ext v
  simp only [Submodule.mem_map, LinearMap.mem_ker, toLin'_apply', mulVecLin_apply]; constructor
  · rintro ⟨w, hw, rfl⟩
    rw [mulVec_mulVec, mul_assoc, hU2, mul_one, ← mulVec_mulVec, hw, mulVec_zero]
  · intro hv; refine ⟨(kitaevPhaseUnitary N)ᴴ *ᵥ v, ?_, by rw [mulVec_mulVec, hU1, one_mulVec]⟩
    have h := congrArg ((kitaevPhaseUnitary N)ᴴ *ᵥ ·) hv
    rwa [mulVec_zero, mulVec_mulVec, ← mul_assoc, ← mul_assoc, hU2, one_mul, ← mulVec_mulVec] at h

/-! ### Exact uniform spectral gap \(\Delta = 2\) -/

/-- Spectral gap lower bound on \((\ker H_{\mathrm{open}, N}^{\mathrm{FF}})^\perp\)
for \(N \ge 2\). -/
theorem kitaevOpenFFHamiltonian_gap_lower_bound {N : ℕ} (hN : 2 ≤ N)
    {φ : EuclideanSpace ℂ (Fin N → Fin 2)}
    (hφ : φ ∈ (LinearMap.ker (Matrix.toEuclideanLin (kitaevOpenFFHamiltonian N)))ᗮ) :
    2 * ‖φ‖ ^ 2 ≤ (⟪φ, Matrix.toEuclideanLin (kitaevOpenFFHamiltonian N) φ⟫_ℂ).re := by
  set ψ : ChainVec N := toEuclideanLin (kitaevHadamard N) φ
  have hnorm : ‖ψ‖ ^ 2 = ‖φ‖ ^ 2 := by
    simpa [ψ, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using
      congrArg Complex.re (hadamard_inner φ φ)
  have hquad : ⟪φ, toEuclideanLin (kitaevOpenFFHamiltonian N) φ⟫_ℂ =
      ∑ s, (((2 * ((kitaevOpenDomainWalls s).card : ℝ) * ‖ψ s‖ ^ 2 : ℝ) : ℂ)) := by
    rw [← hadamard_inner, show toEuclideanLin (kitaevHadamard N)
        (toEuclideanLin (kitaevOpenFFHamiltonian N) φ) = toEuclideanLin (dwDiag N) ψ by
      simp only [ψ, toEucl_mul, dwDiag, ← (kitaevHadamard_diag N).2.2.2.2.1, mul_assoc,
        (kitaevHadamard_diag N).2.1, mul_one]]
    change ⟪ψ, toEuclideanLin (dwDiag N) ψ⟫_ℂ = _
    simp only [PiLp.inner_apply, RCLike.inner_apply, toLpLin_apply, mulVec_diagonal]
    refine sum_congr rfl fun s _ => ?_
    rw [mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow]; push_cast; ring
  have hψ_const : ∀ a : Fin 2, ψ (fun _ => a) = 0 := fun a => by
    rw [show ψ (fun _ => a) = ⟪kitaevXBasisKet (fun _ : Fin N => a), φ⟫_ℂ by
        rw [xBasisKet_eq_hadamard_single,
          isSymmetric_toEuclideanLin_iff.mpr (kitaevHadamard_diag N).1]
        simpa [ψ] using (EuclideanSpace.inner_single_left (fun _ : Fin N => a) (1 : ℂ) ψ).symm]
    exact (Submodule.mem_orthogonal _ _).mp hφ _ <| by
      rw [LinearMap.mem_ker, kitaevOpenFFHamiltonian_xBasisKet]; simp [kitaevOpenDomainWalls]
  rw [← hnorm, EuclideanSpace.norm_sq_eq, hquad, Complex.re_sum, mul_sum]
  refine sum_le_sum fun s _ => ?_; rw [Complex.ofReal_re]
  by_cases hs : s = (fun _ => 0) ∨ s = (fun _ => 1)
  · rcases hs with rfl | rfl <;> simp [hψ_const]
  · have hpos : (1 : ℝ) ≤ ((kitaevOpenDomainWalls s).card : ℝ) := by
      exact_mod_cast one_le_card.mpr (ne_empty_iff_nonempty.mp fun he =>
        hs ((domainWalls_eq_empty_iff hN s).mp he))
    nlinarith only [sq_nonneg ‖ψ s‖, hpos]

/-- First excited state \(\ket{\phi_{\mathrm{exc}}} = \ket{-} \otimes \ket{+}^{\otimes (N-1)}\). -/
def kitaevFirstExcitedKet (N : ℕ) : EuclideanSpace ℂ (Fin N → Fin 2) :=
  kitaevXBasisKet fun j : Fin N => if j.val = 0 then 1 else 0

/-- \(\ket{\phi_{\mathrm{exc}}}\) is a unit orthogonal eigenvector with eigenvalue \(2\). -/
theorem kitaevFirstExcitedKet_props {N : ℕ} (hN : 2 ≤ N) :
    ‖kitaevFirstExcitedKet N‖ = 1 ∧
      kitaevFirstExcitedKet N ∈
        (LinearMap.ker (Matrix.toEuclideanLin (kitaevOpenFFHamiltonian N)))ᗮ ∧
      Matrix.toEuclideanLin (kitaevOpenFFHamiltonian N) (kitaevFirstExcitedKet N) =
        (2 : ℂ) • kitaevFirstExcitedKet N := by
  let s₁ : Fin N → Fin 2 := fun j => if j.val = 0 then 1 else 0
  have hcard : (kitaevOpenDomainWalls s₁).card = 1 := by
    rw [show kitaevOpenDomainWalls s₁ = {⟨0, by omega⟩} by
      ext j; simp only [kitaevOpenDomainWalls, s₁, mem_filter, mem_univ, true_and, mem_singleton,
        Fin.ext_iff]; by_cases hj : j.val = 0 <;> simp [hj], card_singleton]
  have hFF : toEuclideanLin (kitaevOpenFFHamiltonian N) (kitaevFirstExcitedKet N) =
      (2 : ℂ) • kitaevFirstExcitedKet N := by
    rw [kitaevFirstExcitedKet, kitaevOpenFFHamiltonian_xBasisKet, hcard]; simp
  refine ⟨?_, fun u hu => ?_, hFF⟩
  · have hsq : ‖kitaevFirstExcitedKet N‖ ^ 2 = 1 := by
      simpa [kitaevFirstExcitedKet, s₁, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using
        congrArg Complex.re (inner_xBasisKet s₁ s₁)
    nlinarith only [norm_nonneg (kitaevFirstExcitedKet N), hsq]
  · exact (mul_eq_zero.mp <| show (2 : ℂ) * ⟪u, kitaevFirstExcitedKet N⟫_ℂ = 0 by
      rw [← inner_smul_right, ← hFF, ← isSymmetric_toEuclideanLin_iff.mpr
        (kitaevOpenHamiltonian_forms_and_posSemidef N).2.2.2.2.2.isHermitian,
        LinearMap.mem_ker.mp hu, inner_zero_left]).resolve_left two_ne_zero

/-- Exact uniform spectral gap \(\Delta = 2\) for every \(N \ge 2\). -/
theorem kitaevOpenHamiltonian_isGapped_iff {N : ℕ} (hN : 2 ≤ N) {Δ : ℝ} :
    ManyBody.IsGapped (kitaevOpenHamiltonian N) (-((N - 1 : ℕ) : ℝ)) Δ ↔ Δ ≤ 2 := by
  have hgap2 : ManyBody.IsGapped (kitaevOpenHamiltonian N) (-((N - 1 : ℕ) : ℝ)) 2 := by
    rw [show kitaevOpenHamiltonian N = kitaevHadamard N *
        (diagonal fun s => -((N - 1 : ℕ) : ℂ) + (2 : ℂ) * ((kitaevOpenDomainWalls s).card : ℂ)) *
        (kitaevHadamard N)ᴴ by
        have hsq := (kitaevHadamard_diag N).2.1
        rw [(kitaevHadamard_diag N).1.eq, ← (kitaevHadamard_diag N).2.2.2.2.2, ← mul_assoc,
          ← mul_assoc, hsq, one_mul, mul_assoc, hsq, mul_one],
      ManyBody.isGapped_unitary_conj_iff (kitaevHadamard_diag N).2.2.1]
    refine ⟨fun hbot => ?_, fun μ hμ => ?_⟩
    · have hmem : EuclideanSpace.single (fun _ : Fin N => (0 : Fin 2)) (1 : ℂ) ∈
          (⊥ : Submodule ℂ (ChainVec N)) := hbot ▸ by
        rw [ManyBody.mem_groundSpace_iff, toEuclideanLin_diag_single]; simp [kitaevOpenDomainWalls]
      rw [Submodule.mem_bot] at hmem
      simpa using congrArg (fun w : ChainVec N => w (fun _ => 0)) hmem
    · obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
      obtain ⟨s, hs⟩ : ∃ s, v s ≠ 0 := by
        by_contra hall; push Not at hall; exact hv.2 (by ext s; exact hall s)
      have heq := congrArg (fun w : ChainVec N => w s) (Module.End.mem_eigenspace_iff.mp hv.1)
      simp only [toLpLin_apply, mulVec_diagonal, PiLp.smul_apply, smul_eq_mul] at heq
      have hμeq := (mul_right_cancel₀ hs heq).symm
      rcases (kitaevOpenDomainWalls s).card.eq_zero_or_pos with h0 | hpos
      · left; rw [hμeq, h0]; simp
      · right; rw [hμeq, show (-((N - 1 : ℕ) : ℂ) + (2 : ℂ) * ((kitaevOpenDomainWalls s).card : ℂ))
          = ((-((N - 1 : ℕ) : ℝ) + 2 * ((kitaevOpenDomainWalls s).card : ℝ) : ℝ) : ℂ) by
            push_cast; rfl]
        have : (1 : ℝ) ≤ (kitaevOpenDomainWalls s).card := by exact_mod_cast hpos
        exact Complex.real_le_real.mpr (by linarith only [this])
  refine ⟨fun hgap => ?_, hgap2.mono⟩
  obtain ⟨hnorm, -, hFF⟩ := kitaevFirstExcitedKet_props hN
  have heig : toEuclideanLin (kitaevOpenHamiltonian N) (kitaevFirstExcitedKet N) =
      (-((N - 1 : ℕ) : ℂ) + 2) • kitaevFirstExcitedKet N := by
    rw [kitaevOpenFFHamiltonian, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      toLpLin_one, LinearMap.id_apply] at hFF
    ext σ; have h := congrArg (fun w : ChainVec N => w σ) hFF
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h ⊢; linear_combination h
  rcases hgap.2 _ (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr
      heig, fun h0 => by rw [h0, norm_zero] at hnorm; norm_num at hnorm⟩) with heq | hle
  · norm_num at heq
  · have hre := (Complex.le_def.mp hle).1; simp at hre; linarith only [hre]

end MPSTensor

end
