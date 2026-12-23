/-
Copyright (c) 2025 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Tensor.DirectSum.BlockAssembly
import TNLean.MPS.Tensor.Overlap
import QICLean.Algebra.Combinatorics.FinSum
import QICLean.Algebra.Polynomial.ScalarPowerSumIdentity

import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Sector decompositions

This file collects the multiplicity layer that both the canonical-form
construction and the equal-case fundamental theorem use:

* `SectorWeightData`
* `SectorDecomposition`
* the basic MPV expansion formulas for `SectorDecomposition.toTensor`
* generic eventual-nonvanishing and power-sum comparison facts for sector coefficients
* the BNT linear-independence hypothesis `HasBNTSectorData`

Higher-level coefficient comparison and Newton–Girard recovery theorems live in
the `TNLean.MPS.FundamentalTheorem.SectorBNT` namespace.

## References

* [PGVWC07] Pérez-García, Verstraete, Wolf, Cirac, *Matrix Product State Representations*,
  Quantum Inf. Comput. 7 (2007), arXiv:quant-ph/0608197.
* [CPSV16] Cirac, Pérez-García, Schuch, Verstraete, *Matrix Product Density Operators:
  Renormalization Fixed Points and Boundary Theories*, arXiv:1606.00608 (2016),
  the appendix power-sum lemma, lines 1155--1163, and the equal-MPV corollary
  proof, lines 1184--1188.
* [CPSV21] Cirac, Pérez-García, Schuch, Verstraete, *Matrix product states and projected
  entangled pair states: Concepts, symmetries, theorems*, Rev. Mod. Phys. 93 (2021),
  arXiv:2011.12127.
-/

open MPTensor

open scoped Matrix BigOperators

namespace MPSTensor

variable {α : Type*}

/--
Sector multiplicity and weight data over a family of basis blocks.

`copies j` is the multiplicity `r_j` of basis block `j`, while `weight j q` is the sector
weight `μ_{j,q}` attached to the `q`-th copy.

**Local fix (nonzero coefficients):** `weight_ne_zero` requires every listed
sector weight to be nonzero. This is TNLean's retained-block convention:
zero-weight summands are omitted from `SectorWeightData` and hence from
`SectorDecomposition`, rather than retained as listed sectors. This structure
is not itself a definition from CPSV16. The convention is
recorded in the canonical QICLean note:
https://sirui-lu.com/QICLean/paper-gaps/cpsv16_bnt_uniqueness_zero_coefficient.pdf.
-/
structure SectorWeightData (g : ℕ) where
  /-- The multiplicity `r_j` of the basis block `j`. -/
  copies : Fin g → ℕ
  /-- Each basis block occurs at least once. -/
  copies_pos : ∀ j, 0 < copies j
  /-- The sector weight `μ_{j,q}` attached to the `q`-th copy of basis block `j`. -/
  weight : (j : Fin g) → Fin (copies j) → ℂ
  /-- All sector weights are nonzero. -/
  weight_ne_zero : ∀ j q, weight j q ≠ 0

namespace SectorWeightData

variable {g : ℕ}

/-- The coefficient `coeff N j = ∑_q (μ_{j,q})^N`. -/
noncomputable def coeff (S : SectorWeightData g) (N : ℕ) (j : Fin g) : ℂ :=
  ∑ q : Fin (S.copies j), (S.weight j q) ^ N

/-! ### Extrapolation of power-sum sequences

The connection between "eventually equal coefficients" (for `N > N₀`) and
"equal coefficients for every positive `k`" rests on a **telescoping induction**
on linear combinations of geometric sequences.

For a finite sum `N ↦ ∑ᵢ cᵢ · wᵢᴺ` with every `wᵢ` nonzero, vanishing for all
sufficiently large `N` forces vanishing for every exponent.  The proof subtracts
`w₀` times the equation at `N` from the equation at `N+1`, eliminating the first
base and reducing the number of terms.  The induction gives the shorter identity
for all exponents, and the original sequence then satisfies a geometric
recurrence whose value at the eventual-vanishing cutoff is zero.

Applying this to the signed union of two weight families converts eventual
equality of their power sums into equality at every positive exponent.
-/

/-- A linear combination of geometric sequences `∑ cᵢ wᵢᵏ` with all bases `wᵢ ≠ 0` that
vanishes for all `k ≥ M` vanishes identically.

See the section documentation above for the proof idea (telescoping induction). -/
lemma geom_sum_eventually_zero
    {n : ℕ} (w : Fin n → ℂ) (c : Fin n → ℂ)
    (hw : ∀ i, w i ≠ 0)
    {M : ℕ}
    (hEv : ∀ N, M ≤ N → ∑ i, c i * w i ^ N = 0) :
    ∀ k, ∑ i, c i * w i ^ k = 0 := by
  induction n with
  | zero => intro k; simp
  | succ n ih =>
    have hTailEv : ∀ N, M ≤ N →
        ∑ i : Fin n, c i.succ * (w i.succ - w 0) * w i.succ ^ N = 0 := by
      intro N hN
      have key : ∑ i : Fin (n + 1), c i * (w i - w 0) * w i ^ N = 0 := by
        have eq : ∑ i : Fin (n + 1), c i * (w i - w 0) * w i ^ N =
                  (∑ i, c i * w i ^ (N + 1)) - w 0 * (∑ i, c i * w i ^ N) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          congr 1; ext i; ring
        rw [eq, hEv (N + 1) (by omega), hEv N hN, mul_zero, sub_zero]
      rw [Fin.sum_univ_succ] at key
      simpa [sub_self] using key
    have hTailAll := ih _ _ (fun i => hw i.succ) hTailEv
    have hRec : ∀ k, (∑ i : Fin (n + 1), c i * w i ^ (k + 1)) =
                      w 0 * (∑ i : Fin (n + 1), c i * w i ^ k) := by
      intro k
      suffices h : (∑ i : Fin (n + 1), c i * w i ^ (k + 1)) -
                    w 0 * (∑ i : Fin (n + 1), c i * w i ^ k) = 0 from
        sub_eq_zero.mp h
      have eq : (∑ i : Fin (n + 1), c i * w i ^ (k + 1)) -
                 w 0 * (∑ i : Fin (n + 1), c i * w i ^ k) =
                ∑ i : Fin (n + 1), c i * (w i - w 0) * w i ^ k := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        congr 1; ext i; ring
      rw [eq, Fin.sum_univ_succ]
      simpa [sub_self] using hTailAll k
    have hGeom : ∀ k, (∑ i : Fin (n + 1), c i * w i ^ k) =
                        w 0 ^ k * (∑ i : Fin (n + 1), c i * w i ^ 0) := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk => rw [hRec, ihk, pow_succ]; ring
    have hS0 : (∑ i : Fin (n + 1), c i * w i ^ 0) = 0 := by
      have hSM := hEv M (le_refl M)
      have hGM := hGeom M
      rw [hSM] at hGM
      exact (mul_eq_zero.mp hGM.symm).resolve_left (pow_ne_zero M (hw 0))
    intro k
    rw [hGeom, hS0, mul_zero]

/-- If two nonzero finite weight families have equal power sums for all sufficiently
large exponents, then their power sums agree for every exponent.

This is the unequal-cardinality form used to recover copy counts. The proof
concatenates the two families with coefficients `+1` and `-1` and uses
`geom_sum_eventually_zero`. -/
lemma power_sums_eq_of_eventually_eq_hetero
    {m n : ℕ} (a : Fin m → ℂ) (b : Fin n → ℂ)
    (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    {M : ℕ}
    (hEv : ∀ N, M ≤ N → ∑ i, a i ^ N = ∑ i, b i ^ N) :
    ∀ k, ∑ i, a i ^ k = ∑ i, b i ^ k := by
  let w : Fin (m + n) → ℂ := Fin.append a b
  let coeffs : Fin (m + n) → ℂ := Fin.append (fun _ : Fin m => (1 : ℂ))
    (fun _ : Fin n => (-1 : ℂ))
  have hw : ∀ i, w i ≠ 0 :=
    fun i => Fin.addCases
      (fun j => by
        show w (Fin.castAdd n j) ≠ 0
        rw [show w (Fin.castAdd n j) = a j from Fin.append_left a b j]
        exact ha j)
      (fun j => by
        show w (Fin.natAdd m j) ≠ 0
        rw [show w (Fin.natAdd m j) = b j from Fin.append_right a b j]
        exact hb j)
      i
  have hDecomp : ∀ k,
      ∑ i, coeffs i * w i ^ k = (∑ i, a i ^ k) - (∑ i, b i ^ k) := by
    intro k
    simp only [coeffs, w, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
      one_mul, neg_one_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
  have hEvCombined : ∀ N, M ≤ N → ∑ i, coeffs i * w i ^ N = 0 := by
    intro N hN
    rw [hDecomp, sub_eq_zero]
    exact hEv N hN
  have hAll := geom_sum_eventually_zero w coeffs hw hEvCombined
  intro k
  have hk := hAll k
  rw [hDecomp] at hk
  exact sub_eq_zero.mp hk

end SectorWeightData

/--
A sector decomposition: a basis of normal tensors together with per-copy sector weight data.

This bundles the basis-block family `A_j` with the multiplicity and weight structure
`SectorWeightData`.
-/
structure SectorDecomposition (α : Type*) where
  /-- Number of basis blocks `A_j`. -/
  basisCount : ℕ
  /-- Bond dimension of each basis block. -/
  basisDim : Fin basisCount → ℕ
  /-- The basis-block family `A_j`. -/
  basis : (j : Fin basisCount) → MPTensor α (Fin (basisDim j))
  /-- Multiplicities and sector weights lying over the basis blocks. -/
  sectors : SectorWeightData basisCount

namespace SectorDecomposition

/-- The multiplicity `r_j` of the basis block `j`. -/
abbrev copies (P : SectorDecomposition α) : Fin P.basisCount → ℕ :=
  P.sectors.copies

/-- Positivity of the multiplicities. -/
abbrev copies_pos (P : SectorDecomposition α) : ∀ j, 0 < P.copies j :=
  P.sectors.copies_pos

/-- The sector weight `μ_{j,q}`. -/
abbrev weight (P : SectorDecomposition α) : (j : Fin P.basisCount) → Fin (P.copies j) → ℂ :=
  P.sectors.weight

/-- Nonvanishing of the sector weights. -/
abbrev weight_ne_zero (P : SectorDecomposition α) : ∀ j q, P.weight j q ≠ 0 :=
  P.sectors.weight_ne_zero

/-- The coefficient `coeff N j = ∑_q (μ_{j,q})^N`. -/
noncomputable def coeff (P : SectorDecomposition α) (N : ℕ) (j : Fin P.basisCount) : ℂ :=
  P.sectors.coeff N j

/-- A sector coefficient with nonzero copy weights cannot vanish at all
sufficiently large exponents.

This is the coefficient nonvanishing used in the CPSV16 Appendix MPV argument,
lines 1182--1188. If the coefficient vanished eventually, geometric
extrapolation would make it vanish at exponent zero, where it equals the
positive number of copies in the sector. -/
lemma coeff_not_eventually_zero (P : SectorDecomposition α)
    (j : Fin P.basisCount) :
    ¬ (∀ᶠ N in Filter.atTop, P.coeff N j = 0) := by
  classical
  intro hEv
  rw [Filter.eventually_atTop] at hEv
  obtain ⟨M, hM⟩ := hEv
  have hAll : ∀ k,
      ∑ q : Fin (P.copies j), (1 : ℂ) * (P.weight j q) ^ k = 0 := by
    refine SectorWeightData.geom_sum_eventually_zero
      (w := P.weight j) (c := fun _ ↦ 1) (P.weight_ne_zero j) (M := M) ?_
    intro N hN
    simpa [SectorDecomposition.coeff, SectorWeightData.coeff] using hM N hN
  have h0 := hAll 0
  have hcard :
      (∑ q : Fin (P.copies j), (1 : ℂ) * (P.weight j q) ^ 0) =
        (P.copies j : ℂ) := by
    simp
  rw [hcard] at h0
  exact (Nat.cast_ne_zero.mpr (P.copies_pos j).ne') h0

/-- Along every positive arithmetic subsequence, a sector coefficient cannot vanish at all
sufficiently large indices.

For a positive integer `p`, the subsequence is the geometric sum with nonzero bases
`(P.weight j q) ^ p`. Geometric extrapolation therefore reduces eventual vanishing to exponent
zero, where the sum is the positive number of copies in the sector.

This is the common-period coefficient input in the proof of arXiv:1708.00029,
theorem `thm:bd`, line 631. -/
lemma coeff_mul_not_eventually_zero (P : SectorDecomposition α)
    (p : ℕ) (hp : 0 < p) (j : Fin P.basisCount) :
    ¬ (∀ᶠ N in Filter.atTop, P.coeff (p * N) j = 0) := by
  classical
  obtain ⟨p₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  intro hEv
  rw [Filter.eventually_atTop] at hEv
  obtain ⟨M, hM⟩ := hEv
  have hAll : ∀ k,
      ∑ q : Fin (P.copies j), (1 : ℂ) * ((P.weight j q) ^ (p₀ + 1)) ^ k = 0 := by
    refine SectorWeightData.geom_sum_eventually_zero
      (w := fun q ↦ (P.weight j q) ^ (p₀ + 1)) (c := fun _ ↦ 1) (M := M) ?_ ?_
    · intro q
      exact pow_ne_zero (p₀ + 1) (P.weight_ne_zero j q)
    · intro N hN
      simpa [SectorDecomposition.coeff, SectorWeightData.coeff, pow_mul] using hM N hN
  have h0 := hAll 0
  have hcard :
      (∑ q : Fin (P.copies j), (1 : ℂ) * ((P.weight j q) ^ (p₀ + 1)) ^ 0) =
        (P.copies j : ℂ) := by
    simp
  rw [hcard] at h0
  exact (Nat.cast_ne_zero.mpr (P.copies_pos j).ne') h0

/-! ### Re-indexing the sector weights along an arithmetic progression -/

/--
The same basis blocks carrying the `m`-th powers of the original sector weights.

Raising every sector weight to a fixed power leaves the multiplicities and the
basis blocks untouched and turns the coefficient sequence read along the
arithmetic progression of multiples of `m` into a full coefficient sequence.
This is what lets a power-sum comparison available only along the multiples of a
period be fed to a comparison theorem asking for every large exponent, as in
arXiv:1708.00029, theorem `thm:bdequal`, lines 681--684.
-/
def powWeights (P : SectorDecomposition α) (m : ℕ) : SectorDecomposition α where
  basisCount := P.basisCount
  basisDim := P.basisDim
  basis := P.basis
  sectors :=
    { copies := P.copies
      copies_pos := P.copies_pos
      weight := fun j q => P.weight j q ^ m
      weight_ne_zero := fun j q => pow_ne_zero m (P.weight_ne_zero j q) }

/-- The coefficients of the `m`-th power weights read the original coefficients
along the multiples of `m`. -/
@[simp]
theorem coeff_powWeights (P : SectorDecomposition α) (m n : ℕ)
    (j : Fin P.basisCount) : (P.powWeights m).coeff n j = P.coeff (m * n) j := by
  simp only [coeff, SectorWeightData.coeff, powWeights, pow_mul]
  rfl

/-- Total number of sectors after flattening the pairs `(j, q)`. -/
def totalCopies (P : SectorDecomposition α) : ℕ :=
  ∑ j : Fin P.basisCount, P.copies j

/-- Flatten the sector index `(j, q)` to a single `Fin totalCopies` index. -/
noncomputable def flatIndexEquiv (P : SectorDecomposition α) :
    ((j : Fin P.basisCount) × Fin (P.copies j)) ≃ Fin P.totalCopies :=
  finSigmaFinEquiv

/-- Bond dimension of the flattened sector block indexed by `s`. -/
noncomputable def flatDim (P : SectorDecomposition α) : Fin P.totalCopies → ℕ :=
  fun s ↦ P.basisDim (P.flatIndexEquiv.symm s).1

/-- Weight of the flattened sector block indexed by `s`. -/
noncomputable def flatWeight (P : SectorDecomposition α) : Fin P.totalCopies → ℂ :=
  fun s ↦ P.weight (P.flatIndexEquiv.symm s).1 (P.flatIndexEquiv.symm s).2

/-- Basis tensor carried by the flattened sector block indexed by `s`. -/
noncomputable def flatBasis (P : SectorDecomposition α) :
    (s : Fin P.totalCopies) → MPTensor α (Fin (P.flatDim s)) :=
  fun s ↦ P.basis (P.flatIndexEquiv.symm s).1

/-- Flattening and then recovering a sector-copy index preserves its bond dimension. -/
@[simp] theorem flatDim_flatIndexEquiv (P : SectorDecomposition α)
    (jq : (j : Fin P.basisCount) × Fin (P.copies j)) :
    P.flatDim (P.flatIndexEquiv jq) = P.basisDim jq.1 := by
  simp [flatDim]

/-- Flattening and then recovering a sector-copy index preserves its weight. -/
@[simp] theorem flatWeight_flatIndexEquiv (P : SectorDecomposition α)
    (jq : (j : Fin P.basisCount) × Fin (P.copies j)) :
    P.flatWeight (P.flatIndexEquiv jq) = P.weight jq.1 jq.2 := by
  exact congrArg (fun x => P.weight x.1 x.2)
    (P.flatIndexEquiv.symm_apply_apply jq)

/-- Flattening and then recovering a sector-copy index preserves its basis tensor,
with heterogeneous equality recording the definitionally equal bond dimensions. -/
theorem flatBasis_flatIndexEquiv_heq (P : SectorDecomposition α)
    (jq : (j : Fin P.basisCount) × Fin (P.copies j)) :
    P.flatBasis (P.flatIndexEquiv jq) ≍ P.basis jq.1 := by
  unfold flatBasis
  exact congr_arg_heq (fun x => P.basis x.1)
    (P.flatIndexEquiv.symm_apply_apply jq)

/-- Total bond dimension of the flattened block-diagonal tensor.

Marked `@[reducible]` so that `Fin P.totalDim` and `Fin (∑ s, P.flatDim s)`
unify during type-class instance synthesis (needed for the literal
`GaugeEquiv` statement that compares matrices indexed by both forms). -/
@[reducible]
noncomputable def totalDim (P : SectorDecomposition α) : ℕ :=
  ∑ s : Fin P.totalCopies, P.flatDim s

/-- Replace the representative tensors of a sector decomposition without
changing their bond dimensions, multiplicities, or weights.

Source: arXiv:1708.00029, equation `eq:bdnr`, lines 286--305, and the
blockwise similarities at lines 313--332. -/
def replaceBasis (P : SectorDecomposition α)
    (B : (j : Fin P.basisCount) → MPTensor α (Fin (P.basisDim j))) :
    SectorDecomposition α where
  basisCount := P.basisCount
  basisDim := P.basisDim
  basis := B
  sectors := P.sectors

/-- The total bond dimension is `∑ j, r_j D_j`. -/
theorem totalDim_eq_sum (P : SectorDecomposition α) :
    P.totalDim = ∑ j, P.copies j * P.basisDim j :=
  (Equiv.sum_comp P.flatIndexEquiv.symm fun x => P.basisDim x.1).trans (by simp [Fintype.sum_sigma])

/-- Every representative bond dimension is bounded by the bond dimension of
the full flattened sector tensor. -/
theorem basisDim_le_totalDim (P : SectorDecomposition α) (j : Fin P.basisCount) :
    P.basisDim j ≤ P.totalDim := by
  rw [P.totalDim_eq_sum]
  exact (Nat.le_mul_of_pos_left _ (P.copies_pos j)).trans <|
    Finset.single_le_sum (f := fun j => P.copies j * P.basisDim j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)

/-- If every representative has positive bond dimension, then the number of
representatives is at most the total bond dimension of the flattened sector
tensor. -/
theorem basisCount_le_totalDim (P : SectorDecomposition α)
    (hDim : ∀ j : Fin P.basisCount, 0 < P.basisDim j) :
    P.basisCount ≤ P.totalDim := by
  rw [P.totalDim_eq_sum]
  simpa using Finset.card_nsmul_le_sum Finset.univ (fun j => P.copies j * P.basisDim j) 1
    fun j _ => Nat.mul_pos (P.copies_pos j) (hDim j)

/-- The total tensor, obtained by flattening `(j, q)` and applying `toTensorFromBlocks`. -/
noncomputable def toTensor (P : SectorDecomposition α) : MPTensor α (Fin P.totalDim) :=
  toTensorFromBlocks (α := α) (μ := P.flatWeight) P.flatBasis

/-- Multiply every copy weight in a sector decomposition by the same nonzero scalar.

The representative tensors and their multiplicities are unchanged.  Nonvanishing of the
new weights is the reason for the hypothesis on the scalar.

Source: arXiv:1606.00608, eq. `II_CF1`, lines 237--244. -/
noncomputable def scaleWeights (P : SectorDecomposition α) (c : ℂ) (hc : c ≠ 0) :
    SectorDecomposition α where
  basisCount := P.basisCount
  basisDim := P.basisDim
  basis := P.basis
  sectors := {
    copies := P.copies
    copies_pos := P.copies_pos
    weight := fun j q => c * P.weight j q
    weight_ne_zero := fun j q => mul_ne_zero hc (P.weight_ne_zero j q)
  }

/-- Scaling weights does not change the number of representatives.

Source: arXiv:1606.00608, eq. `II_CF1`, lines 237--244. -/
@[simp]
theorem scaleWeights_basisCount (P : SectorDecomposition α) (c : ℂ) (hc : c ≠ 0) :
    (P.scaleWeights c hc).basisCount = P.basisCount :=
  rfl

/-- Scaling weights does not change representative bond dimensions.

Source: arXiv:1606.00608, eq. `II_CF1`, lines 237--244. -/
@[simp]
theorem scaleWeights_basisDim (P : SectorDecomposition α) (c : ℂ) (hc : c ≠ 0)
    (j : Fin P.basisCount) :
    (P.scaleWeights c hc).basisDim j = P.basisDim j :=
  rfl

/-- Scaling weights does not change the representative tensors.

Source: arXiv:1606.00608, eq. `II_CF1`, lines 237--244. -/
@[simp]
theorem scaleWeights_basis (P : SectorDecomposition α) (c : ℂ) (hc : c ≠ 0)
    (j : Fin P.basisCount) :
    (P.scaleWeights c hc).basis j = P.basis j :=
  rfl

/-- Scaling weights does not change sector multiplicities.

Source: arXiv:1606.00608, eq. `II_CF1`, lines 237--244. -/
@[simp]
theorem scaleWeights_copies (P : SectorDecomposition α) (c : ℂ) (hc : c ≠ 0)
    (j : Fin P.basisCount) :
    (P.scaleWeights c hc).copies j = P.copies j :=
  rfl

/-- Each scaled copy weight is the original weight multiplied by the common scalar.

Source: arXiv:1606.00608, eq. `II_CF1`, lines 237--244. -/
@[simp]
theorem scaleWeights_weight (P : SectorDecomposition α) (c : ℂ) (hc : c ≠ 0)
    (j : Fin P.basisCount) (q : Fin (P.copies j)) :
    (P.scaleWeights c hc).weight j q = c * P.weight j q :=
  rfl

/-- Scaling all copy weights scales the assembled tensor by the same scalar.

Source: arXiv:1606.00608, eq. `II_CF1`, lines 237--244. -/
theorem scaleWeights_toTensor (P : SectorDecomposition α) (c : ℂ) (hc : c ≠ 0) :
    (P.scaleWeights c hc).toTensor = c • P.toTensor := by
  classical
  change toTensorFromBlocks (fun s => c * P.flatWeight s) P.flatBasis =
    c • toTensorFromBlocks P.flatWeight P.flatBasis
  funext i
  ext x y
  have hblocks :
      Matrix.blockDiagonal' (fun k => (c * P.flatWeight k) • P.flatBasis k i) =
        c • Matrix.blockDiagonal' (fun k => P.flatWeight k • P.flatBasis k i) := by
    rw [← Matrix.blockDiagonal'_smul]
    congr 1
    funext k
    simp only [Pi.smul_apply, smul_smul]
  exact congrFun (congrFun hblocks (finSigmaFinEquiv.symm x))
    (finSigmaFinEquiv.symm y)

/-- `toTensor` is `toTensorFromBlocks` for the flattened sector data. -/
theorem toTensor_eq_toTensorFromBlocks_flat (P : SectorDecomposition α) :
    P.toTensor = toTensorFromBlocks (α := α) (μ := P.flatWeight) P.flatBasis :=
  rfl

/-! ## Direct sums with one marked letter -/

/-- Pull a family of marked representative tensors back to the flattened copy index.

Every copy over a fixed representative carries the same marked matrix.  The copy weight is
inserted separately by `markedTensor`.

Source: arXiv:1606.00608, Appendix C.3, lines 1835--1858, and the marked chains in the
proof of Proposition 4.13, lines 1909--1919. -/
noncomputable def flatMarked {β : Type*} (P : SectorDecomposition α)
    (C : (j : Fin P.basisCount) → MPTensor β (Fin (P.basisDim j))) :
    (s : Fin P.totalCopies) → MPTensor β (Fin (P.flatDim s)) :=
  fun s ↦ C (P.flatIndexEquiv.symm s).1

/-- The weighted direct sum with one arbitrary marked letter in each representative.

If the unmarked sector tensor is
`Aᵗᵒᵗ = ⊕_(j,q) μ_(j,q) A_j`, then the marked tensor associated with a family
`C_j` is `Cᵗᵒᵗ = ⊕_(j,q) μ_(j,q) C_j`.  The alphabet indexing the marked matrices
may differ from the alphabet of the unmarked tail.

Source: arXiv:1606.00608, Appendix C.3, lines 1835--1858, and the marked chains in the
proof of Proposition 4.13, lines 1909--1919. -/
noncomputable def markedTensor {β : Type*} (P : SectorDecomposition α)
    (C : (j : Fin P.basisCount) → MPTensor β (Fin (P.basisDim j))) :
    MPTensor β (Fin P.totalDim) :=
  toTensorFromBlocks (α := β) P.flatWeight (P.flatMarked C)

/-- Trace expansion for a weighted direct sum with one marked letter.

For a tail word `w`, all copies over representative `j` combine into the coefficient
`P.coeff (w.length + 1) j`.  The additional power comes from the weight at the marked
site.

Source: arXiv:1606.00608, Appendix C.3, lines 1835--1858, and the marked chains in the
proof of Proposition 4.13, lines 1909--1919. -/
theorem trace_markedTensor_mul_evalWord {β : Type*} (P : SectorDecomposition α)
    (C : (j : Fin P.basisCount) → MPTensor β (Fin (P.basisDim j)))
    (s : β) (w : List α) :
    Matrix.trace (P.markedTensor C s * Kraus.evalWord P.toTensor w) =
      ∑ j : Fin P.basisCount, P.coeff (w.length + 1) j *
        Matrix.trace (C j s * Kraus.evalWord (P.basis j) w) := by
  classical
  rw [markedTensor, SectorDecomposition.toTensor,
    evalWord_toTensorFromBlocks_eq_reindex_blockDiagonal]
  rw [toTensorFromBlocks]
  change Matrix.trace
      ((Matrix.reindexLinearEquiv ℂ ℂ finSigmaFinEquiv finSigmaFinEquiv)
          (Matrix.blockDiagonal' fun k ↦
            P.flatWeight k • P.flatMarked C k s) *
        (Matrix.reindexLinearEquiv ℂ ℂ finSigmaFinEquiv finSigmaFinEquiv)
          (Matrix.blockDiagonal' fun k ↦
            P.flatWeight k ^ w.length • Kraus.evalWord (P.flatBasis k) w)) = _
  rw [Matrix.reindexLinearEquiv_mul ℂ ℂ finSigmaFinEquiv
    finSigmaFinEquiv finSigmaFinEquiv]
  simp only [Matrix.coe_reindexLinearEquiv]
  rw [Matrix.trace_reindex, ← Matrix.blockDiagonal'_mul,
    Matrix.trace_blockDiagonal']
  calc
    ∑ i : Fin P.totalCopies,
        Matrix.trace
          ((P.flatWeight i • P.flatMarked C i s) *
            (P.flatWeight i ^ w.length • Kraus.evalWord (P.flatBasis i) w)) =
        ∑ i : Fin P.totalCopies, P.flatWeight i ^ (w.length + 1) *
          Matrix.trace (P.flatMarked C i s * Kraus.evalWord (P.flatBasis i) w) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      rw [pow_succ']
      ring
    _ = ∑ x : ((j : Fin P.basisCount) × Fin (P.copies j)),
          P.weight x.1 x.2 ^ (w.length + 1) *
            Matrix.trace (C x.1 s * Kraus.evalWord (P.basis x.1) w) := by
      let f : ((j : Fin P.basisCount) × Fin (P.copies j)) → ℂ :=
        fun x ↦ P.weight x.1 x.2 ^ (w.length + 1) *
          Matrix.trace (C x.1 s * Kraus.evalWord (P.basis x.1) w)
      let g : Fin P.totalCopies → ℂ := fun i ↦
        P.flatWeight i ^ (w.length + 1) *
          Matrix.trace (P.flatMarked C i s * Kraus.evalWord (P.flatBasis i) w)
      exact (Fintype.sum_equiv P.flatIndexEquiv f g (fun x ↦ by
        calc
          f x = f (P.flatIndexEquiv.symm (P.flatIndexEquiv x)) :=
            congrArg f (P.flatIndexEquiv.symm_apply_apply x).symm
          _ = g (P.flatIndexEquiv x) := rfl)).symm
    _ = ∑ j : Fin P.basisCount, ∑ q : Fin (P.copies j),
          P.weight j q ^ (w.length + 1) *
            Matrix.trace (C j s * Kraus.evalWord (P.basis j) w) := by
      simpa using Fintype.sum_sigma' (fun j q ↦
        P.weight j q ^ (w.length + 1) *
          Matrix.trace (C j s * Kraus.evalWord (P.basis j) w))
    _ = ∑ j : Fin P.basisCount, P.coeff (w.length + 1) j *
          Matrix.trace (C j s * Kraus.evalWord (P.basis j) w) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_mul]
      rfl

/--
Intermediate expansion: first sum over the basis index `j`, then over its copies `q`.
-/
theorem mpv_toTensor_eq_sum_sectors (P : SectorDecomposition α) {N : ℕ}
    (σ : Fin N → α) :
    mpv P.toTensor σ =
      ∑ j : Fin P.basisCount, ∑ q : Fin (P.copies j),
        (P.weight j q) ^ N * mpv (P.basis j) σ := by
  rw [toTensor, mpv_toTensorFromBlocks_eq_sum, ← Fintype.sum_sigma'
    fun j q => P.weight j q ^ N * mpv (P.basis j) σ]
  exact Equiv.sum_comp P.flatIndexEquiv.symm fun x => P.weight x.1 x.2 ^ N • mpv (P.basis x.1) σ

/--
Decomposition formula: the MPV of the assembled tensor expands with coefficients
`coeff N j = ∑_q (μ_{j,q})^N` against the basis MPVs.
-/
lemma mpv_toTensor_eq_sum_coeff (P : SectorDecomposition α) {N : ℕ}
    (σ : Fin N → α) :
    mpv P.toTensor σ =
      ∑ j : Fin P.basisCount, P.coeff N j * mpv (P.basis j) σ := by
  calc
    mpv P.toTensor σ
      = ∑ j : Fin P.basisCount, ∑ q : Fin (P.copies j),
          (P.weight j q) ^ N * mpv (P.basis j) σ :=
        P.mpv_toTensor_eq_sum_sectors σ
    _ = ∑ j : Fin P.basisCount,
          (∑ q : Fin (P.copies j), (P.weight j q) ^ N) * mpv (P.basis j) σ := by
          refine Finset.sum_congr rfl ?_
          intro j _
          exact (Finset.sum_mul Finset.univ
            (fun q : Fin (P.copies j) ↦ (P.weight j q) ^ N)
            (mpv (P.basis j) σ)).symm
    _ = ∑ j : Fin P.basisCount, P.coeff N j * mpv (P.basis j) σ := by
          simp [SectorDecomposition.coeff, SectorWeightData.coeff]

/-- State-vector form of the sector-decomposition coefficient expansion: the MPV
state of the assembled tensor is the `coeff`-weighted combination of the
basis-block MPV states.

This is the state-vector lift of the pointwise expansion above, used in
arXiv:1606.00608, Appendix MPV proof, lines 1182--1188. -/
lemma mpvState_toTensor_eq_sum_coeff [Finite α] (P : SectorDecomposition α)
    (N : ℕ) :
    mpvState P.toTensor N =
      ∑ j : Fin P.basisCount, P.coeff N j • mpvState (P.basis j) N := by
  have : Fintype α := Fintype.ofFinite α
  refine mpvState_eq_sum_of_decomp P.toTensor P.basis
    (N := N) (fun j => P.coeff N j) ?_
  intro σ
  simpa [smul_eq_mul] using P.mpv_toTensor_eq_sum_coeff (N := N) σ

/-- **Matching by comparison of coefficients.**

Let the states of `P` be combinations of vectors `v N k`, let every basis tensor of `P` related to
`k` generate multiples of the `v N k`, and let the states of the basis tensors related to no `k`
be linearly independent, together with the `v N k`, at the large multiples of `p`. Then there is no
such basis tensor: its coefficient would vanish at all large multiples of `p`.

Sources: arXiv:1606.00608, Appendix MPV, line 1182; arXiv:1708.00029, proof of theorem `thm:bd`,
lines 630--631. -/
theorem exists_rel_of_mpvState_eq_sum [Finite α] {κ : Type*} [Fintype κ]
    (P : SectorDecomposition α) (R : Fin P.basisCount → κ → Prop) (v : ∀ N, κ → MPVSpace α N)
    (hR : ∀ j k, R j k → ∀ N, 0 < N → ∃ a : ℂ, mpvState (P.basis j) N = a • v N k)
    {p : ℕ} (hp : 0 < p)
    (hLI : ∀ᶠ N in Filter.atTop, p ∣ N → LinearIndependent ℂ
      (Sum.elim (fun j : {j // ∀ k, ¬ R j k} => mpvState (P.basis j) N) (v N)))
    (hv : ∀ᶠ N in Filter.atTop, ∃ b : κ → ℂ, mpvState P.toTensor N = ∑ k, b k • v N k)
    (j : Fin P.basisCount) : ∃ k, R j k := by
  classical
  by_contra! hj
  let T : Finset (Fin P.basisCount) := Finset.univ.filter fun j => ∀ k, ¬ R j k
  have hmul : Filter.Tendsto (p * ·) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.const_mul_atTop' hp
  refine P.coeff_mul_not_eventually_zero p hp j ?_
  filter_upwards [hmul.eventually hLI, hmul.eventually hv, Filter.eventually_gt_atTop 0]
    with N hLIN ⟨b, hb⟩ hN
  have hT : ∀ c : {j // j ∉ T}, ∃ k, ∃ a : ℂ,
      mpvState (P.basis c) (p * N) = a • v (p * N) k := fun c => by
    obtain ⟨k, hk⟩ : ∃ k, R c k := by simpa [T] using c.property
    exact ⟨k, hR _ k hk _ (Nat.mul_pos hp hN)⟩
  choose kOf a ha using hT
  refine LinearIndependent.coefficient_eq_zero_of_sum_eq_of_complement_smul (T := T)
    (a := P.coeff (p * N)) (u := fun j => mpvState (P.basis j) (p * N)) (b := b) (v := v (p * N))
    (kOf := kOf) (α := a) (hComplement := ha)
    (hSum := (P.mpvState_toTensor_eq_sum_coeff _).symm.trans hb) (hLI := ?_)
    (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩)
  convert (hLIN (dvd_mul_right p N)).comp
    (Sum.map (fun j : {j // j ∈ T} => ⟨j, (Finset.mem_filter.1 j.property).2⟩) id)
    (Sum.map_injective.2 ⟨fun _ _ h => Subtype.ext (by simpa using h),
      Function.injective_id⟩) using 1
  exact funext (Sum.rec (fun _ => rfl) fun _ => rfl)

/-- A relation in which every element on either side is related to exactly one on the other is the
graph of a bijection. -/
theorem _root_.MPSTensor.exists_equiv_of_forall_exists_rel {ι κ : Type*} {R : ι → κ → Prop}
    (hι : ∀ i, ∃ k, R i k) (hκ : ∀ k, ∃ i, R i k)
    (hinj : ∀ {i j k}, R i k → R j k → i = j) (huniq : ∀ {i k l}, R i k → R i l → k = l) :
    ∃ e : ι ≃ κ, ∀ i, R i (e i) := by
  choose f hf using hι
  exact ⟨Equiv.ofBijective f ⟨fun i j h => hinj (hf i) (h ▸ hf j),
    fun k => (hκ k).imp fun i hi => huniq (hf i) hi⟩, hf⟩

end SectorDecomposition

/-! ## BNT linear-independence hypothesis -/

/-- **BNT linear-independence hypothesis for sector bases.**

`HasBNTSectorData P` asserts that the basis of the sector decomposition `P` is
a basis of normal tensors in the sense of Definition 4.2 of arXiv:2011.12127,
lines 1846–1850: for all sufficiently large system sizes `N`, the MPV states
of the basis blocks, the coefficient vectors `σ ↦ mpv (P.basis j) σ` in the `ℓ²` space over the
configurations `Fin N → α`, are linearly independent.  On the alphabet `Fin d` these are the
states `mpvState (P.basis j) N`, by definition.  The statement records only the eventual
condition; no witness is included.

Mathematically, this is the eventual linear-independence hypothesis on the basis
sector MPV families. In comparison theorems for two sector decompositions, it
lets equality of total MPVs determine the scalar coefficients after the basis
blocks have been matched, even when the two decompositions use different bases.

It is stated here so that the canonical-form modules can prove it without
importing the coefficient comparison theorems of the fundamental theorem. -/
def HasBNTSectorData [Fintype α] (P : SectorDecomposition α) : Prop :=
  ∃ N0 : ℕ, ∀ N > N0,
    LinearIndependent ℂ (fun j : Fin P.basisCount =>
      (EuclideanSpace.equiv (ι := Fin N → α) (𝕜 := ℂ)).symm fun σ => mpv (P.basis j) σ)

end MPSTensor
