/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import Cslib.Algorithms.Lean.Query.Bounds
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.IntervalMPSBounds
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.SoftLDTreeFamily
import QICLean.Spectral.Eigenvalue.RitzCompression

/-!
# Linear-algebra query model and valid oracles for the ALVV low-density algorithm

The low-density algorithm of Arad, Landau, Vazirani, and Vidick (ALVV, arXiv:1602.08828v2, Figure
`fig:algo1`, `fig:merge-prime`, Theorem `t:aisgaplessefficient`, and Theorem 6.3 `t:alg2`)
executes a sequence of matrix-product-state and matrix-product-operator operations on subintervals
of a chain of length `L`: initializing short leaves, constructing fourth-order soft-truncated
`Generate` MPO families, tensor-merging adjacent child subspaces, Haar-sampling a merged subspace,
applying word products of an MPO family, collectively trimming an interval subspace, applying the
exact 2-local affine filter `K = 1 - A⁻¹ • H`, and extracting an orthonormal Ritz basis of the
compressed Hamiltonian.

This module fixes the CSLib `FreeM` query model for that algorithm:
- `ALVVQuery L q`: the inductive family of the eight primitives, carrying the declared dimension,
  cardinality, and MPS/MPO bond budgets.
- `ALVVQuery.honestOracle`: answers every query with the exact mathematical object used in
  `SoftLDTreeFamily`, `CanonicalWordTrim`, `FullIntervalFilterTrimming`, and `RitzCompression`.
- `ALVVQuery.queryCost`: textbook polynomial declared cost in the carried dimensions and MPS/MPO
  bond budgets, obeying `1 ≤ queryCost op`.
- `ALVVQuery.IsBondBounded`: certifies both input open-MPS vector bonds and open-MPO operator
  bonds (for `Generate` families and the Step 3 affine filter) at every query.
- `ALVVQuery.IsValidOracle`: allows any valid soft-`Generate` MPO family and any orthonormal Ritz
  eigensolver while keeping deterministic operations exact; `honestOracle` is valid.
- `ALVVQuery.ForallQueries`, `countQueries_le_cost`, and `cost_le_countQueries_mul_max`.

**Scope restriction (cost model):** The costs are declared, not derived. Arithmetic is exact, each
query is charged the textbook polynomial cost of the corresponding MPS/MPO linear-algebra
primitive on data of the declared dimensions and bond bounds, and bit complexity and
floating-point rounding are outside the model, as in ALVV. See
`docs/paper-gaps/alvv16_cost_model.tex`.
-/

open ManyBody (interval)
open Cslib Matrix
open scoped BigOperators InnerProductSpace ComplexOrder MatrixOrder

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw

section SoftGenerateBounds

/-- Canonical cardinality bound `D = Dc²` of the fourth-order soft-truncated `Generate` MPO family
(`m = 4`, `t = 3 ℓ`, `k = ℓ²`). Supporting ALVV, arXiv:1602.08828v2, Theorem
`t:aisgaplessefficient`, lines 1424–1437. -/
noncomputable def softLDGenerateCount (q : ℕ) (w etaLD : ℝ) : ℕ :=
  let ell := softLDTreeEll q w etaLD
  let k := ell ^ 2
  ((4 * k + 1) * (q * k) ^ (36 * ell + 4 * (k / ell))) ^ 2

/-- Canonical open-boundary MPO bond bound `(bond + 2)^k` of every member of the fourth-order
soft-truncated `Generate` MPO family (`m = 4`, `t = 3 ℓ`, `k = ℓ²`). Supporting ALVV,
arXiv:1602.08828v2, Theorem `t:aisgaplessefficient`, lines 1424–1437. -/
noncomputable def softLDGenerateMPOBond (L q : ℕ) (w etaLD : ℝ) : ℕ :=
  let g := min w 1
  let ell := softLDTreeEll q w etaLD
  let m : ℕ := 4
  let t := 3 * (ell : ℝ)
  let k := ell ^ 2
  let Msoft := 3 * t * (1 + Real.log (m : ℝ)) + 4 * (ell : ℝ) + 34
  let xiSoft := min 1 (g ^ 4 / (4000000 * (Msoft + 8)))
  let heatWeight := t * (2 : ℝ) ^ (m + 1)
  let clusterBase := 2 * (Real.exp (1 / 3 : ℝ) - 1)
  let order := max 1 ⌈(Real.log (max 1 (((L - 1 : ℕ) : ℝ) ^ 2)) -
    Real.log (Real.log (1 + xiSoft / heatWeight))) / (-Real.log clusterBase)⌉₊
  let bond := ((order ^ 2 * q ^ order) * 2) * (m + 1)
  (bond + 2) ^ k

end SoftGenerateBounds

section QueryType

/-- **The MPS/MPO linear-algebra queries of the ALVV low-density algorithm**, indexed by answer
type. Natural-number arguments `width`, `Dmax`, `Bop`, `d`, `d1`, `d2`, `b`, `b1`, `b2` record the
declared dimension, cardinality, and MPS/MPO bond budgets used by `queryCost` and certified by
`IsBondBounded`. ALVV, arXiv:1602.08828v2, Figure `fig:algo1`, `fig:merge-prime`, Theorem
`t:aisgaplessefficient`, and Theorem 6.3 `t:alg2`. -/
inductive ALVVQuery (L q : ℕ) : Type → Type
  /-- Initialize the full local Hilbert space on a short leaf `[p, r)` (`r - p ≤ width`). -/
  | leafSpace (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) (width : ℕ) :
      ALVVQuery L q (Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q)))
  /-- Construct a fourth-order soft-truncated `Generate` MPO word family on a long interval
  `[p, r)` with declared cardinality bound `Dmax` and open-MPO bond bound `Bop`. -/
  | generateMPOFamily (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) (hq : 2 ≤ q)
      (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (w etaLD : ℝ)
      (Dmax Bop : ℕ) :
      ALVVQuery L q (Σ n : ℕ, Fin n →
        Matrix (interval L p r → Fin q) (interval L p r → Fin q) ℂ)
  /-- Tensor-merge two adjacent interval subspaces `S1` on `[p, k)` and `S2` on `[k, r)`. -/
  | mergeSubspaces (p k r : ℕ) (hpk : p ≤ k) (hkr : k ≤ r) (hrL : r ≤ L)
      (d1 d2 b1 b2 : ℕ)
      (S1 : Submodule ℂ (EuclideanSpace ℂ (interval L p k → Fin q)))
      (S2 : Submodule ℂ (EuclideanSpace ℂ (interval L k r → Fin q))) :
      ALVVQuery L q (Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q)))
  /-- Draw the canonical `s`-dimensional Haar range sample of `W` at coordinate `u`. -/
  | sampleSubspace (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) (d b s : ℕ)
      (W : Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q)))
      (u : Matrix.rankUnitaryProduct (Fintype.card (interval L p r → Fin q))) :
      ALVVQuery L q (Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q)))
  /-- Apply all words of length `power` in an interval MPO family `W` to a subspace `S`. -/
  | applyWordFamily (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) (Nmax Bop power d b : ℕ)
      (n : ℕ) (W : Fin n → Matrix (interval L p r → Fin q) (interval L p r → Fin q) ℂ)
      (S : Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q))) :
      ALVVQuery L q (Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q)))
  /-- Collectively trim an interval subspace `V` at cutoff radius `xi`. -/
  | collectiveTrim (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) (d b : ℕ) (xi : ℝ)
      (V : Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q))) :
      ALVVQuery L q (Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q)))
  /-- Apply a full-chain MPO `Kmat` (such as `1 - A⁻¹ • H`) to a full-interval subspace `S`. -/
  | applyAffineFilter (Bop d b : ℕ)
      (Kmat : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
      (S : Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q))) :
      ALVVQuery L q (Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q)))
  /-- Extract `k` orthonormal Ritz eigenvectors of `H` compressed to `nativeFullIntervalSpace R`. -/
  | ritzExtract (d b k : ℕ) (H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
      (hH : H.IsHermitian)
      (R : Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q))) :
      ALVVQuery L q (Fin k → EuclideanSpace ℂ (Fin L → Fin q))

/-- Free-monad query programs over `ALVVQuery L q`. -/
abbrev ALVVProgram (L q : ℕ) := FreeM (ALVVQuery L q)

variable {L q : ℕ}

/-- Auxiliary honest answer for `generateMPOFamily`, choosing the fourth-order soft-truncated MPO
family from `exists_long_interval_fourthOrder_soft_ld_word_family` whenever its hypotheses hold. -/
noncomputable def honestGenerateMPOFamily (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (w etaLD : ℝ) :
    Σ n : ℕ, Fin n → Matrix (interval L p r → Fin q) (interval L p r → Fin q) ℂ := by
  classical
  by_cases hcond : 0 < w ∧ 0 ≤ etaLD ∧ 4 * softLDTreeEll q w etaLD < r - p ∧
      ∀ i, Φ.term i ≤ 1
  · have hex := (exists_long_interval_fourthOrder_soft_ld_word_family q hq w hcond.1 etaLD
      hcond.2.1 L p r hpr hrL hcond.2.2.1 Φ h0 hcond.2.2.2).2.2.2.2.2.2.2
    exact ⟨Classical.choose hex, Classical.choose (Classical.choose_spec hex)⟩
  · exact ⟨0, Fin.elim0⟩

/-- Auxiliary honest answer for `ritzExtract`, returning the `stdOrthonormalBasis` of the
compressed `k`-dimensional Ritz subspace whenever `k ≤ dim (nativeFullIntervalSpace R)`. -/
noncomputable def honestRitzExtract (k : ℕ) (H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
    (hH : H.IsHermitian) (R : Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q))) :
    Fin k → EuclideanSpace ℂ (Fin L → Fin q) := by
  classical
  by_cases hk : k ≤ Module.finrank ℂ (nativeFullIntervalSpace L q R)
  · let W := (nativeFullIntervalSpace L q R).ritzSubspace
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH) k
    have hdim : Module.finrank ℂ W = k :=
      (nativeFullIntervalSpace L q R).finrank_ritzSubspace
        (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH) k hk
    exact fun i ↦ ((stdOrthonormalBasis ℂ W) (Fin.cast hdim.symm i) :
      EuclideanSpace ℂ (Fin L → Fin q))
  · exact fun _ ↦ 0

/-- **The honest oracle** for `ALVVQuery L q`. -/
noncomputable def ALVVQuery.honestOracle : {ι : Type} → ALVVQuery L q ι → ι
  | _, .leafSpace _ _ _ _ _ => ⊤
  | _, .generateMPOFamily p r hpr hrL hq Φ h0 w etaLD _ _ =>
      honestGenerateMPOFamily p r hpr hrL hq Φ h0 w etaLD
  | _, .mergeSubspaces p k r hpk hkr _ _ _ _ _ S1 S2 =>
      adjacentIntervalMerge L q p k r hpk hkr S1 S2
  | _, .sampleSubspace p r _ _ _ _ s W u =>
      canonicalIntervalRangeSample L q p r s W u
  | _, .applyWordFamily _ _ _ _ _ _ power _ _ _ W S =>
      ⨆ i, S.map (wordFamily (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (W j)) power i).toLinearMap
  | _, .collectiveTrim p r _ _ _ _ xi V =>
      intervalTrimSubspace L q p r xi
        (fun i ↦ ((stdOrthonormalBasis ℂ V) i : EuclideanSpace ℂ (interval L p r → Fin q)))
  | _, .applyAffineFilter _ _ _ Kmat S =>
      S.map (fullIntervalFilter L q (Matrix.toEuclideanCLM (𝕜 := ℂ) Kmat)).toLinearMap
  | _, .ritzExtract _ _ k H hH R =>
      honestRitzExtract k H hH R

@[simp]
theorem ALVVQuery.honestOracle_leafSpace (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) (width : ℕ) :
    honestOracle (ALVVQuery.leafSpace (L := L) (q := q) p r hpr hrL width) = ⊤ := rfl

@[simp]
theorem ALVVQuery.honestOracle_mergeSubspaces (p k r : ℕ) (hpk : p ≤ k) (hkr : k ≤ r)
    (hrL : r ≤ L) (d1 d2 b1 b2 : ℕ)
    (S1 : Submodule ℂ (EuclideanSpace ℂ (interval L p k → Fin q)))
    (S2 : Submodule ℂ (EuclideanSpace ℂ (interval L k r → Fin q))) :
    honestOracle (ALVVQuery.mergeSubspaces p k r hpk hkr hrL d1 d2 b1 b2 S1 S2) =
      adjacentIntervalMerge L q p k r hpk hkr S1 S2 := rfl

@[simp]
theorem ALVVQuery.honestOracle_sampleSubspace (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) (d b s : ℕ)
    (W : Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q)))
    (u : Matrix.rankUnitaryProduct (Fintype.card (interval L p r → Fin q))) :
    honestOracle (ALVVQuery.sampleSubspace p r hpr hrL d b s W u) =
      canonicalIntervalRangeSample L q p r s W u := rfl

@[simp]
theorem ALVVQuery.honestOracle_applyWordFamily (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L)
    (Nmax Bop power d b n : ℕ)
    (W : Fin n → Matrix (interval L p r → Fin q) (interval L p r → Fin q) ℂ)
    (S : Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q))) :
    honestOracle (ALVVQuery.applyWordFamily p r hpr hrL Nmax Bop power d b n W S) =
      ⨆ i, S.map (wordFamily (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (W j)) power i).toLinearMap :=
  rfl

@[simp]
theorem ALVVQuery.honestOracle_collectiveTrim (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L)
    (d b : ℕ) (xi : ℝ) (V : Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q))) :
    honestOracle (ALVVQuery.collectiveTrim p r hpr hrL d b xi V) =
      intervalTrimSubspace L q p r xi
        (fun i ↦ ((stdOrthonormalBasis ℂ V) i : EuclideanSpace ℂ (interval L p r → Fin q))) := rfl

@[simp]
theorem ALVVQuery.honestOracle_applyAffineFilter (Bop d b : ℕ)
    (Kmat : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
    (S : Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q))) :
    honestOracle (ALVVQuery.applyAffineFilter Bop d b Kmat S) =
      S.map (fullIntervalFilter L q (Matrix.toEuclideanCLM (𝕜 := ℂ) Kmat)).toLinearMap := rfl

end QueryType

section DeclaredCosts

/-- Declared cost of initializing a short leaf of width at most `width` (local dimension
`≤ q ^ width`). -/
def leafSpaceCost (q width : ℕ) : ℕ := 1 + q ^ (2 * width)

/-- Declared cost of constructing up to `Dmax` fourth-order soft-`Generate` MPOs of bond at most
`Bop` on a subinterval of length at most `L`. -/
def generateMPOCost (L q Dmax Bop : ℕ) : ℕ := 1 + Dmax * L * q ^ 2 * Bop ^ 2

/-- Declared cost of tensor-merging two adjacent interval subspaces of dimensions `≤ d1, d2` and
MPS bonds `≤ b1, b2`. -/
def mergeSubspacesCost (L q d1 d2 b1 b2 : ℕ) : ℕ :=
  1 + d1 * d2 * L * q * (max 1 (max b1 b2)) ^ 2

/-- Declared cost of Haar-sampling `s` vectors from a subspace of dimension `≤ d` and MPS bond
`≤ b` (Gram orthonormalization plus `s` linear combinations). -/
def sampleSubspaceCost (L q d b s : ℕ) : ℕ :=
  1 + L * q * b ^ 2 * d ^ 3 + s * L * q * b ^ 2 * d

/-- Declared cost of applying all length-`power` words in up to `Nmax` interval MPOs of bond
`≤ Bop` to a subspace of dimension `≤ d` and MPS bond `≤ b`. -/
def applyWordFamilyCost (L q Nmax Bop power d b : ℕ) : ℕ :=
  1 + Nmax ^ power * d * L * q ^ 2 * (Bop ^ power) ^ 2 * b ^ 2

/-- Declared cost of collectively trimming a subspace of dimension `≤ d` and MPS bond `≤ b`
across at most `L` internal cuts. -/
def collectiveTrimCost (L q d b : ℕ) : ℕ := 1 + L * q * (d * b) ^ 3

/-- Declared cost of applying a full-chain MPO of bond `≤ Bop` to a subspace of dimension `≤ d`
and MPS bond `≤ b`. -/
def applyAffineFilterCost (L q Bop d b : ℕ) : ℕ := 1 + d * L * q ^ 2 * Bop ^ 2 * b ^ 2

/-- Declared cost of compressing `H` and extracting an orthonormal Ritz eigenbasis from a subspace
of dimension `≤ d` and MPS bond `≤ b`. -/
def ritzExtractCost (L q d b : ℕ) : ℕ := 1 + L * q ^ 2 * b ^ 2 * d ^ 3

/-- **The declared polynomial cost of an `ALVVQuery`.** Every query costs at least one unit plus
the textbook polynomial cost in its declared dimensions and MPS/MPO bond budgets. -/
def ALVVQuery.queryCost {L q : ℕ} : {ι : Type} → ALVVQuery L q ι → ℕ
  | _, .leafSpace _ _ _ _ width => leafSpaceCost q width
  | _, .generateMPOFamily _ _ _ _ _ _ _ _ _ Dmax Bop => generateMPOCost L q Dmax Bop
  | _, .mergeSubspaces _ _ _ _ _ _ d1 d2 b1 b2 _ _ => mergeSubspacesCost L q d1 d2 b1 b2
  | _, .sampleSubspace _ _ _ _ d b s _ _ => sampleSubspaceCost L q d b s
  | _, .applyWordFamily _ _ _ _ Nmax Bop power d b _ _ _ =>
      applyWordFamilyCost L q Nmax Bop power d b
  | _, .collectiveTrim _ _ _ _ d b _ _ => collectiveTrimCost L q d b
  | _, .applyAffineFilter Bop d b _ _ => applyAffineFilterCost L q Bop d b
  | _, .ritzExtract d b _ _ _ _ => ritzExtractCost L q d b

/-- Every ALVV query costs at least one unit. -/
theorem ALVVQuery.one_le_queryCost {L q : ℕ} {ι : Type} (op : ALVVQuery L q ι) :
    1 ≤ op.queryCost := by
  cases op <;> simp only [ALVVQuery.queryCost, leafSpaceCost, generateMPOCost, mergeSubspacesCost,
    sampleSubspaceCost, applyWordFamilyCost, collectiveTrimCost, applyAffineFilterCost,
    ritzExtractCost] <;> omega

end DeclaredCosts

section BondBoundedAndValidOracles

/-- An ALVV query is **bond-bounded** when every input interval subspace satisfies its declared
dimension and open-MPS bond budget AND every input MPO family / affine filter satisfies its
declared cardinality and open-MPO bond budget. -/
def ALVVQuery.IsBondBounded {L q : ℕ} : {ι : Type} → ALVVQuery L q ι → Prop
  | _, .leafSpace p r _ _ width => r - p ≤ width
  | _, .generateMPOFamily _ _ _ _ _ _ _ _ _ _ _ => True
  | _, .mergeSubspaces _ _ _ hpk hkr hrL d1 d2 b1 b2 S1 S2 =>
      Module.finrank ℂ S1 ≤ d1 ∧ Module.finrank ℂ S2 ≤ d2 ∧
      (∀ v ∈ S1, IsIntervalOpenMPS hpk (hkr.trans hrL) b1 v) ∧
      (∀ v ∈ S2, IsIntervalOpenMPS hkr hrL b2 v)
  | _, .sampleSubspace _ _ hpr hrL d b _ W _ =>
      Module.finrank ℂ W ≤ d ∧ (∀ v ∈ W, IsIntervalOpenMPS hpr hrL b v)
  | _, .applyWordFamily _ _ hpr hrL Nmax Bop _ d b n W S =>
      n ≤ Nmax ∧ (∀ i, IsIntervalOpenMPO hpr hrL Bop (W i)) ∧
      Module.finrank ℂ S ≤ d ∧ (∀ v ∈ S, IsIntervalOpenMPS hpr hrL b v)
  | _, .collectiveTrim _ _ hpr hrL d b xi V =>
      0 < xi ∧ Module.finrank ℂ V ≤ d ∧ (∀ v ∈ V, IsIntervalOpenMPS hpr hrL b v)
  | _, .applyAffineFilter Bop d b Kmat S =>
      IsOpenMPS L (q * q) Bop (fun w ↦ Kmat
        (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).1)
        (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).2)) ∧
      Module.finrank ℂ S ≤ d ∧ (∀ v ∈ S, IsIntervalOpenMPS (Nat.zero_le L) le_rfl b v)
  | _, .ritzExtract d b _ _ _ R =>
      Module.finrank ℂ R ≤ d ∧ (∀ v ∈ R, IsIntervalOpenMPS (Nat.zero_le L) le_rfl b v)

/-- **A valid oracle** answers the deterministic MPS/MPO primitives exactly, returns any valid
fourth-order soft-truncated `Generate` MPO family within the declared cardinality and open-MPO
bond budgets for `generateMPOFamily`, and returns any orthonormal basis of the compressed
`k`-dimensional Ritz subspace for `ritzExtract`. -/
structure ALVVQuery.IsValidOracle {L q : ℕ} (o : {ι : Type} → ALVVQuery L q ι → ι) : Prop where
  leafSpace : ∀ p r hpr hrL width,
    o (ALVVQuery.leafSpace p r hpr hrL width) = ⊤
  generateMPOFamily : ∀ p r hpr hrL hq Φ h0 w etaLD Dmax Bop,
    0 < w → 0 ≤ etaLD → 4 * softLDTreeEll q w etaLD < r - p → (∀ i, Φ.term i ≤ 1) →
    softLDGenerateCount q w etaLD ≤ Dmax → softLDGenerateMPOBond L q w etaLD ≤ Bop →
    let res := o (ALVVQuery.generateMPOFamily p r hpr hrL hq Φ h0 w etaLD Dmax Bop)
    res.1 ≤ Dmax ∧ (∀ i, IsIntervalOpenMPO hpr hrL Bop (res.2 i)) ∧
      IsSoftLDLongIntervalWordFamily hq w etaLD p r Φ h0 res.2
  mergeSubspaces : ∀ p k r hpk hkr hrL d1 d2 b1 b2 S1 S2,
    o (ALVVQuery.mergeSubspaces p k r hpk hkr hrL d1 d2 b1 b2 S1 S2) =
      adjacentIntervalMerge L q p k r hpk hkr S1 S2
  sampleSubspace : ∀ p r hpr hrL d b s W u,
    o (ALVVQuery.sampleSubspace p r hpr hrL d b s W u) =
      canonicalIntervalRangeSample L q p r s W u
  applyWordFamily : ∀ p r hpr hrL Nmax Bop power d b n W S,
    o (ALVVQuery.applyWordFamily p r hpr hrL Nmax Bop power d b n W S) =
      ⨆ i, S.map (wordFamily (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (W j)) power i).toLinearMap
  collectiveTrim : ∀ p r hpr hrL d b xi V,
    o (ALVVQuery.collectiveTrim p r hpr hrL d b xi V) =
      intervalTrimSubspace L q p r xi
        (fun i ↦ ((stdOrthonormalBasis ℂ V) i : EuclideanSpace ℂ (interval L p r → Fin q)))
  applyAffineFilter : ∀ Bop d b Kmat S,
    o (ALVVQuery.applyAffineFilter Bop d b Kmat S) =
      S.map (fullIntervalFilter L q (Matrix.toEuclideanCLM (𝕜 := ℂ) Kmat)).toLinearMap
  ritzExtract : ∀ d b k H hH R,
    k ≤ Module.finrank ℂ (nativeFullIntervalSpace L q R) →
    let ψ := o (ALVVQuery.ritzExtract d b k H hH R)
    Orthonormal ℂ ψ ∧ ∀ i, ψ i ∈ (nativeFullIntervalSpace L q R).ritzSubspace
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH) k

/-- The honest oracle is valid. -/
theorem ALVVQuery.isValidOracle_honestOracle (L q : ℕ) :
    ALVVQuery.IsValidOracle (ALVVQuery.honestOracle (L := L) (q := q)) where
  leafSpace _ _ _ _ _ := rfl
  generateMPOFamily p r hpr hrL hq Φ h0 w etaLD Dmax Bop hw heta hlong h1 hD hB := by
    have hcond : 0 < w ∧ 0 ≤ etaLD ∧ 4 * softLDTreeEll q w etaLD < r - p ∧ ∀ i, Φ.term i ≤ 1 :=
      ⟨hw, heta, hlong, h1⟩
    dsimp only [ALVVQuery.honestOracle, honestGenerateMPOFamily]
    rw [dite_eq_left_of_eq_true (eq_true hcond)]
    have hspec := Classical.choose_spec
      (Classical.choose_spec (exists_long_interval_fourthOrder_soft_ld_word_family q hq w hw
        etaLD heta L p r hpr hrL hlong Φ h0 h1).2.2.2.2.2.2.2)
    exact ⟨hspec.1.trans hD, fun i ↦ IsOpenMPS.mono (hspec.2.1 i) hB, hspec.2.2⟩
  mergeSubspaces _ _ _ _ _ _ _ _ _ _ _ _ := rfl
  sampleSubspace _ _ _ _ _ _ _ _ _ := rfl
  applyWordFamily _ _ _ _ _ _ _ _ _ _ _ _ := rfl
  collectiveTrim _ _ _ _ _ _ _ _ := rfl
  applyAffineFilter _ _ _ _ _ := rfl
  ritzExtract _ _ k H hH R hk := by
    dsimp only [ALVVQuery.honestOracle, honestRitzExtract]
    rw [dite_eq_left_of_eq_true (eq_true hk)]
    let W := (nativeFullIntervalSpace L q R).ritzSubspace
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH) k
    have hdim : Module.finrank ℂ W = k :=
      (nativeFullIntervalSpace L q R).finrank_ritzSubspace
        (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH) k hk
    let b := stdOrthonormalBasis ℂ W
    refine ⟨?_, fun i ↦ (b (Fin.cast hdim.symm i)).2⟩
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · exact b.orthonormal.1 (Fin.cast hdim.symm i)
    · exact b.orthonormal.2 (fun h ↦ hij (Fin.ext (by
        have := congrArg Fin.val h; simpa using this)))

end BondBoundedAndValidOracles

section ForallQueries

variable {Q : Type → Type} {α β : Type}

/-- Every query issued along the execution of `p` with `oracle` satisfies `P`. -/
def ALVVQuery.ForallQueries (oracle : {ι : Type} → Q ι → ι) (P : {ι : Type} → Q ι → Prop) :
    FreeM Q α → Prop
  | .pure _ => True
  | .liftBind op cont => P op ∧ ForallQueries oracle P (cont (oracle op))

@[simp]
theorem ALVVQuery.forallQueries_pure (oracle : {ι : Type} → Q ι → ι)
    (P : {ι : Type} → Q ι → Prop) (a : α) :
    ForallQueries oracle P (pure a : FreeM Q α) ↔ True := Iff.rfl

@[simp]
theorem ALVVQuery.forallQueries_liftBind (oracle : {ι : Type} → Q ι → ι)
    (P : {ι : Type} → Q ι → Prop) {ι : Type} (op : Q ι) (cont : ι → FreeM Q α) :
    ForallQueries oracle P (FreeM.lift op >>= cont) ↔
      P op ∧ ForallQueries oracle P (cont (oracle op)) := Iff.rfl

@[simp]
theorem ALVVQuery.forallQueries_lift (oracle : {ι : Type} → Q ι → ι)
    (P : {ι : Type} → Q ι → Prop) {ι : Type} (op : Q ι) :
    ForallQueries oracle P (FreeM.lift op) ↔ P op := by
  change P op ∧ True ↔ P op; simp

@[simp]
theorem ALVVQuery.forallQueries_bind (oracle : {ι : Type} → Q ι → ι)
    (P : {ι : Type} → Q ι → Prop) (t : FreeM Q α) (f : α → FreeM Q β) :
    ForallQueries oracle P (t >>= f) ↔
      ForallQueries oracle P t ∧ ForallQueries oracle P (f (FreeM.eval oracle t)) := by
  induction t with
  | pure a =>
    change ForallQueries oracle P (f a) ↔ True ∧ ForallQueries oracle P (f a); simp
  | lift_bind op cont ih =>
    rw [FreeM.bind_eq_bind, bind_assoc, forallQueries_liftBind, forallQueries_liftBind,
      FreeM.eval_liftBind, ih, and_assoc]

/-- The query count is at most the weighted cost when every query costs at least one unit. -/
theorem ALVVQuery.countQueries_le_cost (oracle : {ι : Type} → Q ι → ι)
    (weight : {ι : Type} → Q ι → ℕ) (hw : ∀ {ι : Type} (op : Q ι), 1 ≤ weight op)
    (p : FreeM Q α) :
    FreeM.countQueries oracle p ≤ FreeM.cost oracle weight p := by
  induction p with
  | pure a => simp
  | lift_bind op cont ih =>
    rw [FreeM.bind_eq_bind, FreeM.countQueries_liftBind, FreeM.cost_liftBind]
    exact Nat.add_le_add (hw op) (ih _)

/-- If every executed query has weight at most `M`, total cost is at most `countQueries * M`. -/
theorem ALVVQuery.cost_le_countQueries_mul_max (oracle : {ι : Type} → Q ι → ι)
    (weight : {ι : Type} → Q ι → ℕ) (M : ℕ) (p : FreeM Q α)
    (hM : ForallQueries oracle (fun op ↦ weight op ≤ M) p) :
    FreeM.cost oracle weight p ≤ FreeM.countQueries oracle p * M := by
  induction p with
  | pure a => simp
  | lift_bind op cont ih =>
    rw [FreeM.bind_eq_bind, FreeM.cost_liftBind, FreeM.countQueries_liftBind, Nat.add_mul, one_mul]
    rw [FreeM.bind_eq_bind, forallQueries_liftBind] at hM
    exact Nat.add_le_add hM.1 (ih _ hM.2)

end ForallQueries

end TNLean.MPS.AreaLaw.ALVV
