/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Cslib.Algorithms.Lean.Query.FreeM
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.IntervalMPSBounds
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.SoftLDIntervalFamily
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.FrustrationFree.FFHalfScaleParameters
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.EnergyEstimate.IntegerEnergyRecursion
public import QICLean.Spectral.Eigenvalue.RitzCompression
public import TNLean.Algebra.QueryProgram.ForallQueries
public import QICLean.Analysis.Order.LowEnergyPerturbation
public import QICLean.ManyBody.Hamiltonian.Models
import QICLean.Spectral.LowEnergy.RitzGroundSpaceCloseness
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.OperatorMPOFromCutRank
import TNLean.MPS.Tensor.OpenMPS.OpenMPSCutRank

/-!
# Linear-algebra query model and valid oracles for the ALVV algorithms

The merge-tree algorithms of Arad, Landau, Vazirani, and Vidick (ALVV, arXiv:1602.08828v2, Figure
`fig:algo1`, `fig:merge-prime`, Theorem `t:aisgaplessefficient`, Theorem `t:aisff`, Theorem 6.1
`t:alg1`, Theorem 6.2 `t:unique`, and Theorem 6.3 `t:alg2`) execute a sequence of
matrix-product-state and matrix-product-operator operations on subintervals of a chain of length
`L`: initializing short leaves, running `Generate`, which turns an estimate of the least
energy of an interval into a viability-improving MPO family and an energy operator, constructing
half-scale frustration-free improving MPO families, tensor-merging adjacent child subspaces,
Haar-sampling a merged subspace, applying word products of an MPO family, computing the least
energy of the energy operator on an interval subspace, collectively trimming an interval
subspace, applying the exact 2-local affine filter `K = 1 - A⁻¹ • H`, and extracting an
orthonormal Ritz basis of the compressed Hamiltonian.

This module fixes the CSLib `FreeM` query model for those algorithms:
- `ALVVQuery L q`: the inductive family of the ten primitives, carrying the declared dimension,
  cardinality, and MPS/MPO bond budgets.
- `ALVVQuery.honestOracle`: answers every query with the exact mathematical object used in
  `SoftLDTreeFamily`, `FFHalfScaleParameters`, `CanonicalWordTrim`, `FullIntervalFilterTrimming`,
  and `RitzCompression`.
- `ALVVQuery.queryCost`: textbook polynomial declared cost in the carried dimensions and MPS/MPO
  bond budgets, obeying `1 ≤ queryCost op`.
- `ALVVQuery.IsBondBounded`: certifies both input open-MPS vector bonds and open-MPO operator
  bonds (for `Generate` families and the Step 3 affine filter) at every query.
- `ALVVQuery.IsValidOracle`: allows any viability-improving `Generate` MPO family and any operator
  reading off the least energy, both only for an estimate accurate to `10`, any compressed energy
  accurate to `1 / 2` that is a Borel function of the matrix of the projection, any valid
  half-scale frustration-free improving MPO family, and any orthonormal Ritz eigensolver while
  keeping deterministic operations exact; `honestOracle` is valid.
- `ForallQueries`, `countQueries_le_cost`, and `cost_le_countQueries_mul_max`.

**Scope restriction (cost model):** The costs are declared, not derived. Arithmetic is exact, each
query is charged the textbook polynomial cost of the corresponding MPS/MPO linear-algebra
primitive on data of the declared dimensions and bond bounds, and bit complexity and
floating-point rounding are outside the model, as in ALVV. See
`docs/paper-gaps/alvv16_cost_model.tex`.
-/

@[expose] public section

open ManyBody (interval)
open Cslib
open scoped MatrixOrder ComplexOrder

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw

section FFHalfScaleBounds

/-- Universal constant `A ≥ 1` of the half-scale frustration-free improving family. Supporting
ALVV, arXiv:1602.08828v2, Theorem `t:aisff`, lines 1580–1609, and Theorem `t:unique`,
lines 1829–1855. -/
noncomputable def ffHalfScaleConst : ℝ :=
  Classical.choose exists_ff_half_scale_improving_family_regionTensorCoordinates

/-- Outer window length `ℓ = ⌈A u² / g⌉₊` of the half-scale frustration-free improving family.
Supporting ALVV, arXiv:1602.08828v2, Theorem `t:aisff` and Theorem `t:unique`. -/
noncomputable def ffHalfScaleEll (q : ℕ) (γ : ℝ) : ℕ :=
  let g := min γ 1
  let d := max q 2
  let u : ℝ := 1 + Real.log (d : ℝ) + Real.log (1 / g)
  ⌈ffHalfScaleConst * u ^ 2 / g⌉₊

/-- Canonical family-size bound `D = (d ℓ²)^{22 ℓ}` of the half-scale frustration-free improving
family (independent of chain length `L`). Supporting ALVV, arXiv:1602.08828v2, Theorem `t:aisff`
and Theorem `t:unique`. -/
noncomputable def ffHalfScaleCount (q : ℕ) (γ : ℝ) : ℕ :=
  let d := max q 2
  let ℓ := ffHalfScaleEll q γ
  (d * ℓ ^ 2) ^ (22 * ℓ)

/-- Canonical open-boundary MPO bond bound `(d² + 4)^{ℓ² + 1}` of every member of the half-scale
frustration-free improving family (independent of chain length `L`). Supporting ALVV,
arXiv:1602.08828v2, Theorem `t:aisff` and Theorem `t:unique`. -/
noncomputable def ffHalfScaleMPOBond (q : ℕ) (γ : ℝ) : ℕ :=
  let d := max q 2
  let ℓ := ffHalfScaleEll q γ
  (d ^ 2 + 4) ^ (ℓ ^ 2 + 1)

/-- Per-interval certificate for a half-scale frustration-free improving MPO word family
`W : Fin n → Matrix ...` on `[p, r)`: asserts `Δ > 0` with `D⁶ Δ ≤ 10⁻⁵` and multi-round
(`∀ k : ℕ`) ordered-word viability improvement `Δ^k / (1 - δ)²` for the zero-energy ground space
`spectralSpanLE 0` in region-first coordinates. ALVV, arXiv:1602.08828v2, Theorem `t:aisff`
(lines 1580–1609) and Theorem `t:unique` (lines 1829–1855). -/
def IsFFHalfScaleLongIntervalWordFamily {L q : ℕ} (γ : ℝ)
    (p r : ℕ) (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
    {n : ℕ} (W : Fin n → Matrix (interval L p r → Fin q) (interval L p r → Fin q) ℂ) : Prop :=
  let D := ffHalfScaleCount q γ
  let I := interval L p r
  let hH : Φ.hamiltonian.IsHermitian :=
    (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
  let G := Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues 0
  let Gmap := G.map (Entropy.regionTensorCoordinates q I).toLinearEquiv.toLinearMap
  ∃ Δ : ℝ, 0 < Δ ∧ (D : ℝ) ^ 6 * Δ ≤ 1 / 100000 ∧
    ∀ (k : ℕ) (S : Submodule ℂ (EuclideanSpace ℂ (I → Fin q))) (δ : ℝ),
      Submodule.IsViable δ S Gmap → δ < 1 →
      Submodule.IsViable (Δ ^ k / (1 - δ) ^ 2)
        (⨆ w : Fin k → Fin n, S.map ((List.ofFn fun j ↦
          Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I → Fin q) (W (w j))).prod :
            EuclideanSpace ℂ (I → Fin q) →ₗ[ℂ]
              EuclideanSpace ℂ (I → Fin q))) Gmap

/-- Translates the prefix-cut operator Schmidt rank bound of `FFHalfScaleParameters` into the
interval open-MPO certificate `IsIntervalOpenMPO`. Supporting ALVV, arXiv:1602.08828v2,
Theorem `t:aisff` and Theorem `t:unique`. -/
theorem isIntervalOpenMPO_of_ff_operatorSchmidtRank_le {L q p r B : ℕ}
    (hpr : p ≤ r) (hrL : r ≤ L)
    (M : Matrix (interval L p r → Fin q) (interval L p r → Fin q) ℂ)
    (hrank : ∀ c : ℕ,
      let cut : Finset ↥(interval L p r) :=
        Finset.univ.filter fun v : ↥(interval L p r) ↦ (v : Fin L) ∈ interval L 0 c
      Matrix.operatorSchmidtRank (M.reindex
        (ManyBody.cutEquiv (fun _ ↦ Fin q) cut)
        (ManyBody.cutEquiv (fun _ ↦ Fin q) cut)) ≤ B) :
    IsIntervalOpenMPO hpr hrL B M := by
  let eJ := intervalShiftOrderIso hpr hrL
  let M' : Matrix (Fin (r - p) → Fin q) (Fin (r - p) → Fin q) ℂ := fun x y ↦
    M (fun u ↦ x (eJ.symm u)) (fun u ↦ y (eJ.symm u))
  change IsOpenMPS (r - p) (q * q) B (fun z ↦ M'
    (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (z v)).1)
    (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (z v)).2))
  rw [MPOTensor.isOpenMPS_paired_iff_internal_operatorSchmidtRank_le]
  intro k hk0 hk
  let A1 : Finset (Fin (r - p)) := interval (r - p) 0 k
  let A2 : Finset ↥(interval L p r) :=
    Finset.univ.filter fun v : ↥(interval L p r) ↦ (v : Fin L) ∈ interval L 0 (p + k)
  have hA_iff (t : Fin (r - p)) : t ∈ A1 ↔ eJ t ∈ A2 := by
    have heJ : (eJ t).val.val = p + t.val := rfl
    simp only [A1, A2, ManyBody.mem_interval, Finset.mem_filter, Finset.mem_univ, true_and,
      Nat.zero_le, heJ]
    omega
  let eL : {t : Fin (r - p) // t ∈ A1} ≃ {u : ↥(interval L p r) // u ∈ A2} :=
    { toFun := fun t ↦ ⟨eJ t.val, (hA_iff t.val).mp t.property⟩
      invFun := fun u ↦ ⟨eJ.symm u.val, (hA_iff (eJ.symm u.val)).mpr (by simp [u.property])⟩
      left_inv := fun t ↦ Subtype.ext (eJ.symm_apply_apply t.val)
      right_inv := fun u ↦ Subtype.ext (eJ.apply_symm_apply u.val) }
  let eR : {t : Fin (r - p) // t ∉ A1} ≃ {u : ↥(interval L p r) // u ∉ A2} :=
    { toFun := fun t ↦ ⟨eJ t.val, fun h ↦ t.property ((hA_iff t.val).mpr h)⟩
      invFun := fun u ↦ ⟨eJ.symm u.val,
        fun h ↦ u.property (by simpa using (hA_iff (eJ.symm u.val)).mp h)⟩
      left_inv := fun t ↦ Subtype.ext (eJ.symm_apply_apply t.val)
      right_inv := fun u ↦ Subtype.ext (eJ.apply_symm_apply u.val) }
  let fL := Equiv.piCongrLeft' (fun _ ↦ Fin q) eL
  let fR := Equiv.piCongrLeft' (fun _ ↦ Fin q) eR
  have hmat : ManyBody.cutOperator (X := fun _ ↦ Fin q) A1 M' =
      (M.reindex (ManyBody.cutEquiv (fun _ ↦ Fin q) A2)
        (ManyBody.cutEquiv (fun _ ↦ Fin q) A2)).submatrix (Prod.map fL fR) (Prod.map fL fR) := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [ManyBody.cutOperator, Matrix.reindex_apply, Matrix.submatrix_apply, Prod.map_apply,
      M']
    refine congrArg₂ M ?_ ?_ <;> (
      funext u
      by_cases hu : u ∈ A2
      · have ht : eJ.symm u ∈ A1 := (hA_iff (eJ.symm u)).mpr (by simp [hu])
        rw [ManyBody.cutEquiv_symm_apply_mem (X := fun _ ↦ Fin q) _ _ ht,
          ManyBody.cutEquiv_symm_apply_mem (X := fun _ ↦ Fin q) _ _ hu]
        rfl
      · have ht : eJ.symm u ∉ A1 := fun h ↦ hu (by simpa using (hA_iff (eJ.symm u)).mp h)
        rw [ManyBody.cutEquiv_symm_apply_not_mem (X := fun _ ↦ Fin q) _ _ ht,
          ManyBody.cutEquiv_symm_apply_not_mem (X := fun _ ↦ Fin q) _ _ hu]
        rfl)
  rw [hmat]
  exact (Matrix.operatorSchmidtRank_submatrix_prod_le _ fL fL fR fR).trans (hrank (p + k))

end FFHalfScaleBounds

section QueryType

/-- Bond bound `⌊q ^ (30 log(L + 2) + 160)⌋` of the operators that read off the least energy of an
interval of a chain of `L` sites. ALVV, arXiv:1602.08828v2, Theorems `t:aisefficient` and
`t:aisgaplessefficient`, lines 1360–1457. -/
noncomputable def regionalEnergyMPOBond (L q : ℕ) : ℕ :=
  ⌊Real.exp ((30 * Real.log ((L : ℝ) + 2) + 160) * Real.log q)⌋₊

/-- **The MPS/MPO linear-algebra queries of the ALVV ground-state and low-density algorithms**,
indexed by answer type. Natural-number arguments `width`, `Dmax`, `Bop`, `d`, `d1`, `d2`, `b`,
`b1`, `b2` record the declared dimension, cardinality, and MPS/MPO bond budgets used by
`queryCost` and certified by `IsBondBounded`. ALVV, arXiv:1602.08828v2, Figure `fig:algo1`,
`fig:merge-prime`, Theorem `t:aisgaplessefficient`, Theorem `t:aisff`, Theorem 6.1 (`t:alg1`),
Theorem 6.2 (`t:unique`), and Theorem 6.3 (`t:alg2`). -/
inductive ALVVQuery (L q : ℕ) : Type → Type
  /-- Initialize the full local Hilbert space on a short leaf `[p, r)` (`r - p ≤ width`). -/
  | leafSpace (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) (width : ℕ) :
      ALVVQuery L q (Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q)))
  /-- The procedure `Generate` on an interval `[p, r)`: given an estimate `e` of its least energy,
  construct a viability-improving MPO word family, with declared cardinality bound `Dmax` and
  open-MPO bond bound `Bop`, and an operator on the interval, of open-MPO bond at most `BE`, from
  which the least energy can be read off. ALVV, arXiv:1602.08828v2, Figure `fig:algo1`,
  line 1628. -/
  | generateMPOFamily (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) (hq : 2 ≤ q)
      (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (w etaLD : ℝ) (e : ℤ)
      (Dmax Bop BE : ℕ) :
      ALVVQuery L q ((Σ n : ℕ, Fin n →
        Matrix (interval L p r → Fin q) (interval L p r → Fin q) ℂ) ×
        Matrix (Fin (r - p) → Fin q) (Fin (r - p) → Fin q) ℂ)
  /-- Construct a half-scale frustration-free improving MPO word family on a long interval
  `[p, r)` with declared cardinality bound `Dmax` and open-MPO bond bound `Bop`. ALVV,
  arXiv:1602.08828v2, Theorem `t:aisff` (lines 1580–1609) and Theorem `t:unique`
  (lines 1829–1855). -/
  | generateFFMPOFamily (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) (hq : 2 ≤ q)
      (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (γ : ℝ)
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
  /-- Compute the least energy of the compression of the operator `Z` of open-MPO bond at most `BE`
  to the interval subspace `V`. ALVV, arXiv:1602.08828v2, Figure `fig:algo1`, lines 1631–1632. -/
  | compressedEnergy (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) (d b BE : ℕ)
      (Z : Matrix (Fin (r - p) → Fin q) (Fin (r - p) → Fin q) ℂ)
      (V : Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q))) :
      ALVVQuery L q ℝ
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

/-- Auxiliary honest answer for `generateMPOFamily`, choosing the MPO family from
`exists_softLDGenerate_interval_family` whenever its hypotheses hold. -/
noncomputable def honestGenerateMPOFamily (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (w etaLD : ℝ) :
    Σ n : ℕ, Fin n → Matrix (interval L p r → Fin q) (interval L p r → Fin q) ℂ := by
  classical
  by_cases hcond : 0 < w ∧ 0 ≤ etaLD ∧ ∀ i, Φ.term i ≤ 1
  · have hex := exists_softLDGenerate_interval_family hq hcond.1 hcond.2.1 hpr hrL Φ h0 hcond.2.2
    exact ⟨Classical.choose hex, Classical.choose (Classical.choose_spec hex)⟩
  · exact ⟨0, Fin.elim0⟩

/-- An operator of small bond reads off the least energy of an interval from any estimate accurate
to `10`. ALVV, arXiv:1602.08828v2, Theorems `t:aisefficient` and `t:aisgaplessefficient`,
lines 1360–1457. -/
theorem exists_isRegionalEnergyOperator_bond_le [NeZero q] {p r : ℕ} (hpr : p < r) (hrL : r ≤ L)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1) (e : ℝ) :
    ∃ Z : Matrix (Fin (r - p) → Fin q) (Fin (r - p) → Fin q) ℂ,
      IsOpenMPS (r - p) (q * q) (regionalEnergyMPOBond L q) (fun z ↦ Z
        (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (z v)).1)
        (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (z v)).2)) ∧
      (|regionalEnergy hpr.le hrL h0 - e| ≤ 10 → IsRegionalEnergyOperator hpr.le hrL Φ e Z) := by
  obtain ⟨B, hB1, hB, hZ⟩ := exists_isRegionalEnergyOperator_mpo (by omega) hpr.le hrL Φ h0 h1
  have hle : B ≤ regionalEnergyMPOBond L q :=
    Nat.le_floor ((Real.log_le_iff_le_exp (by exact_mod_cast hB1)).mp hB)
  by_cases he : |regionalEnergy hpr.le hrL h0 - e| ≤ 10
  · obtain ⟨Z, h, hb⟩ := hZ e he
    exact ⟨Z, IsOpenMPS.mono hb hle, fun _ ↦ h⟩
  · obtain ⟨Z, -, hb⟩ := hZ (regionalEnergy hpr.le hrL h0) (by
      rw [regionalEnergy, sub_self, abs_zero]; norm_num)
    exact ⟨Z, IsOpenMPS.mono hb hle, fun h ↦ absurd h he⟩

/-- Auxiliary honest answer for the energy operator of `generateMPOFamily`. -/
noncomputable def honestEnergyOperator (p r : ℕ) (hrL : r ≤ L) (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (e : ℤ) :
    Matrix (Fin (r - p) → Fin q) (Fin (r - p) → Fin q) ℂ := by
  classical
  have : NeZero q := ⟨by omega⟩
  by_cases hcond : p < r ∧ ∀ i, Φ.term i ≤ 1
  · exact Classical.choose
      (exists_isRegionalEnergyOperator_bond_le hcond.1 hrL Φ h0 hcond.2 (e : ℝ))
  · exact 0

/-- Auxiliary existence lemma packaging the half-scale frustration-free improving family in the
exact `IsIntervalOpenMPO` and `IsFFHalfScaleLongIntervalWordFamily` form needed by
`honestGenerateFFMPOFamily`. -/
theorem exists_ff_half_scale_mpo_family {L q p r : ℕ} (hpr : p ≤ r) (hrL : r ≤ L)
    (hq : 2 ≤ q) (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
    (h1 : ∀ i, Φ.term i ≤ 1) {γ : ℝ} (hγ : 0 < γ)
    (hlong : 4 * ffHalfScaleEll q γ < r - p)
    (hff : ∃ Γ : EuclideanSpace ℂ (Fin L → Fin q), Γ ≠ 0 ∧
      Matrix.mulVec Φ.hamiltonian Γ.ofLp = 0 ∧
      (∀ x : EuclideanSpace ℂ (Fin L → Fin q),
        Matrix.mulVec Φ.hamiltonian x.ofLp = 0 → x ∈ ℂ ∙ Γ) ∧
      (∀ z ∈ spectrum ℝ Φ.hamiltonian, z = 0 ∨ γ ≤ z)) :
    ∃ (n : ℕ) (W : Fin n → Matrix (interval L p r → Fin q) (interval L p r → Fin q) ℂ),
      n ≤ ffHalfScaleCount q γ ∧
      (∀ i, IsIntervalOpenMPO hpr hrL (ffHalfScaleMPOBond q γ) (W i)) ∧
      IsFFHalfScaleLongIntervalWordFamily γ p r Φ h0 W := by
  obtain ⟨Γ, hΓ0, hΓ, huniq, hgap⟩ := hff
  have hbase := (Classical.choose_spec
    exists_ff_half_scale_improving_family_regionTensorCoordinates).2
    L q hq Φ h0 h1 γ hγ Γ hΓ huniq hgap
  obtain ⟨n, W, Δ, hn, hΔ, hbudget, hrank, himprove⟩ := hbase.2.2.2.2 ⟨(p, r), hpr, hrL, hlong⟩
  have hH : Φ.hamiltonian.IsHermitian :=
    (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
  have hGeq : Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues 0 = ℂ ∙ Γ :=
    hH.spectralSpanLE_zero_eq_span_singleton
      (fun z hz ↦ (hgap z hz).elim (·.ge) (hγ.le.trans ·)) Γ hΓ huniq
  refine ⟨n, W, hn, fun i ↦ isIntervalOpenMPO_of_ff_operatorSchmidtRank_le hpr hrL _ (hrank i),
    Δ, hΔ, hbudget, ?_⟩
  simpa only [hGeq] using himprove

/-- Auxiliary honest answer for `generateFFMPOFamily`, choosing the half-scale frustration-free
improving MPO family from `exists_ff_half_scale_improving_family_regionTensorCoordinates` whenever
its hypotheses hold. -/
noncomputable def honestGenerateFFMPOFamily (p r : ℕ) (hpr : p ≤ r) (hrL : r ≤ L) (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (γ : ℝ) :
    Σ n : ℕ, Fin n → Matrix (interval L p r → Fin q) (interval L p r → Fin q) ℂ := by
  classical
  by_cases hcond : 0 < γ ∧ 4 * ffHalfScaleEll q γ < r - p ∧ (∀ i, Φ.term i ≤ 1) ∧
      ∃ Γ : EuclideanSpace ℂ (Fin L → Fin q), Γ ≠ 0 ∧ Matrix.mulVec Φ.hamiltonian Γ.ofLp = 0 ∧
        (∀ x : EuclideanSpace ℂ (Fin L → Fin q),
          Matrix.mulVec Φ.hamiltonian x.ofLp = 0 → x ∈ ℂ ∙ Γ) ∧
        (∀ z ∈ spectrum ℝ Φ.hamiltonian, z = 0 ∨ γ ≤ z)
  · have hex := exists_ff_half_scale_mpo_family hpr hrL hq Φ h0 hcond.2.2.1 hcond.1 hcond.2.1
      hcond.2.2.2
    exact ⟨Classical.choose hex, Classical.choose (Classical.choose_spec hex)⟩
  · exact ⟨0, Fin.elim0⟩

/-- Auxiliary honest answer for `ritzExtract`, returning the `stdOrthonormalBasis` of the
compressed `k`-dimensional Ritz subspace whenever `k ≤ dim (nativeFullIntervalSpace R)`. -/
noncomputable def honestRitzExtract (k : ℕ) (H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
    (hH : H.IsHermitian) (R : Submodule ℂ (EuclideanSpace ℂ (interval L 0 L → Fin q))) :
    Fin k → EuclideanSpace ℂ (Fin L → Fin q) := by
  classical
  by_cases hk : k ≤ Module.finrank ℂ (nativeFullIntervalSpace L q R)
  · have hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
    have hdim := (nativeFullIntervalSpace L q R).finrank_ritzSubspace hS k hk
    exact fun i ↦ ((stdOrthonormalBasis ℂ ((nativeFullIntervalSpace L q R).ritzSubspace hS k))
      (Fin.cast hdim.symm i) : EuclideanSpace ℂ (Fin L → Fin q))
  · exact fun _ ↦ 0

/-- **The honest oracle** for `ALVVQuery L q`. -/
noncomputable def ALVVQuery.honestOracle : {ι : Type} → ALVVQuery L q ι → ι
  | _, .leafSpace _ _ _ _ _ => ⊤
  | _, .generateMPOFamily p r hpr hrL hq Φ h0 w etaLD e _ _ _ =>
      (honestGenerateMPOFamily p r hpr hrL hq Φ h0 w etaLD,
        honestEnergyOperator p r hrL hq Φ h0 e)
  | _, .generateFFMPOFamily p r hpr hrL hq Φ h0 γ _ _ =>
      honestGenerateFFMPOFamily p r hpr hrL hq Φ h0 γ
  | _, .mergeSubspaces p k r hpk hkr _ _ _ _ _ S1 S2 =>
      adjacentIntervalMerge L q p k r hpk hkr S1 S2
  | _, .sampleSubspace p r _ _ _ _ s W u =>
      canonicalIntervalRangeSample L q p r s W u
  | _, .applyWordFamily _ _ _ _ _ _ power _ _ _ W S =>
      ⨆ i, S.map (wordFamily (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (W j)) power i).toLinearMap
  | _, .compressedEnergy _ _ hpr hrL _ _ _ Z V =>
      V.leastCompressedEnergy (Matrix.toEuclideanCLM (𝕜 := ℂ) (onInterval hpr hrL Z))
  | _, .collectiveTrim p r _ _ _ _ xi V =>
      intervalTrimSubspace L q p r xi
        (fun i ↦ ((stdOrthonormalBasis ℂ V) i : EuclideanSpace ℂ (interval L p r → Fin q)))
  | _, .applyAffineFilter _ _ _ Kmat S =>
      S.map (fullIntervalFilter L q (Matrix.toEuclideanCLM (𝕜 := ℂ) Kmat)).toLinearMap
  | _, .ritzExtract _ _ k H hH R =>
      honestRitzExtract k H hH R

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

/-- Declared cost of computing the least energy of the compression of an interval MPO of bond `≤ B`
to a subspace of dimension `≤ d` and MPS bond `≤ b`. -/
def compressedEnergyCost (L q B d b : ℕ) : ℕ := 1 + L * q ^ 2 * B ^ 2 * b ^ 2 * d ^ 3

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
  | _, .generateMPOFamily _ _ _ _ _ _ _ _ _ _ Dmax Bop BE =>
      generateMPOCost L q Dmax Bop + L * q ^ 2 * BE ^ 2
  | _, .generateFFMPOFamily _ _ _ _ _ _ _ _ Dmax Bop => generateMPOCost L q Dmax Bop
  | _, .mergeSubspaces _ _ _ _ _ _ d1 d2 b1 b2 _ _ => mergeSubspacesCost L q d1 d2 b1 b2
  | _, .sampleSubspace _ _ _ _ d b s _ _ => sampleSubspaceCost L q d b s
  | _, .applyWordFamily _ _ _ _ Nmax Bop power d b _ _ _ =>
      applyWordFamilyCost L q Nmax Bop power d b
  | _, .compressedEnergy _ _ _ _ d b BE _ _ => compressedEnergyCost L q BE d b
  | _, .collectiveTrim _ _ _ _ d b _ _ => collectiveTrimCost L q d b
  | _, .applyAffineFilter Bop d b _ _ => applyAffineFilterCost L q Bop d b
  | _, .ritzExtract d b _ _ _ _ => ritzExtractCost L q d b

/-- Every ALVV query costs at least one unit. -/
theorem ALVVQuery.one_le_queryCost {L q : ℕ} {ι : Type} (op : ALVVQuery L q ι) :
    1 ≤ op.queryCost := by
  cases op <;> simp only [ALVVQuery.queryCost, leafSpaceCost, generateMPOCost, mergeSubspacesCost,
    sampleSubspaceCost, applyWordFamilyCost, compressedEnergyCost, collectiveTrimCost,
    applyAffineFilterCost, ritzExtractCost] <;> omega

end DeclaredCosts

section BondBoundedAndValidOracles

/-- An ALVV query is **bond-bounded** when every input interval subspace satisfies its declared
dimension and open-MPS bond budget AND every input MPO family / affine filter satisfies its
declared cardinality and open-MPO bond budget. -/
def ALVVQuery.IsBondBounded {L q : ℕ} : {ι : Type} → ALVVQuery L q ι → Prop
  | _, .leafSpace p r _ _ width => r - p ≤ width
  | _, .generateMPOFamily _ _ _ _ _ _ _ _ _ _ _ _ _ => True
  | _, .generateFFMPOFamily _ _ _ _ _ _ _ _ _ _ => True
  | _, .mergeSubspaces _ _ _ hpk hkr hrL d1 d2 b1 b2 S1 S2 =>
      Module.finrank ℂ S1 ≤ d1 ∧ Module.finrank ℂ S2 ≤ d2 ∧
      (∀ v ∈ S1, IsIntervalOpenMPS hpk (hkr.trans hrL) b1 v) ∧
      (∀ v ∈ S2, IsIntervalOpenMPS hkr hrL b2 v)
  | _, .sampleSubspace _ _ hpr hrL d b _ W _ =>
      Module.finrank ℂ W ≤ d ∧ (∀ v ∈ W, IsIntervalOpenMPS hpr hrL b v)
  | _, .applyWordFamily _ _ hpr hrL Nmax Bop _ d b n W S =>
      n ≤ Nmax ∧ (∀ i, IsIntervalOpenMPO hpr hrL Bop (W i)) ∧
      Module.finrank ℂ S ≤ d ∧ (∀ v ∈ S, IsIntervalOpenMPS hpr hrL b v)
  | _, .compressedEnergy p r hpr hrL d b BE Z V =>
      IsOpenMPS (r - p) (q * q) BE (fun z ↦ Z
        (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (z v)).1)
        (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (z v)).2)) ∧
      Module.finrank ℂ V ≤ d ∧ (∀ v ∈ V, IsIntervalOpenMPS hpr hrL b v)
  | _, .collectiveTrim _ _ hpr hrL d b xi V =>
      0 < xi ∧ Module.finrank ℂ V ≤ d ∧ (∀ v ∈ V, IsIntervalOpenMPS hpr hrL b v)
  | _, .applyAffineFilter Bop d b Kmat S =>
      IsOpenMPS L (q * q) Bop (fun w ↦ Kmat
        (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).1)
        (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (w v)).2)) ∧
      Module.finrank ℂ S ≤ d ∧ (∀ v ∈ S, IsIntervalOpenMPS (Nat.zero_le L) le_rfl b v)
  | _, .ritzExtract d b _ _ _ R =>
      Module.finrank ℂ R ≤ d ∧ (∀ v ∈ R, IsIntervalOpenMPS (Nat.zero_le L) le_rfl b v)

/-- **A valid oracle** answers the deterministic MPS/MPO primitives exactly. For
`generateMPOFamily` it returns, within the declared cardinality and open-MPO bond budgets, an MPO
family and an operator which improve viability and read off the least energy whenever the given
estimate is accurate to `10` (ALVV, arXiv:1602.08828v2, Theorem `t:aisgaplessefficient`). For
`compressedEnergy` it returns the least energy of the compression up to `1 / 2`, for
`generateFFMPOFamily` any valid half-scale frustration-free improving MPO family within the declared
budgets, and for `ritzExtract` any orthonormal basis of the compressed `k`-dimensional Ritz
subspace.

The answer to `compressedEnergy` is a Borel function of the matrix of the projection onto the
subspace. This is a measurability convention: the subspace is random, and the probability of
success must be defined. -/
structure ALVVQuery.IsValidOracle {L q : ℕ} (o : {ι : Type} → ALVVQuery L q ι → ι) : Prop where
  leafSpace : ∀ p r hpr hrL width,
    o (ALVVQuery.leafSpace p r hpr hrL width) = ⊤
  generateMPOFamily : ∀ p r (hpr : p < r) hrL (hq : 2 ≤ q) Φ h0 w etaLD (e : ℤ) Dmax Bop BE,
    0 < w → 0 ≤ etaLD → (∀ i, Φ.term i ≤ 1) →
    softLDGenerateCount q w etaLD ≤ Dmax → softLDGenerateMPOBond L q w etaLD ≤ Bop →
    regionalEnergyMPOBond L q ≤ BE →
    let _ : NeZero q := ⟨by omega⟩
    let res := o (ALVVQuery.generateMPOFamily p r hpr.le hrL hq Φ h0 w etaLD e Dmax Bop BE)
    res.1.1 ≤ Dmax ∧ (∀ i, IsIntervalOpenMPO hpr.le hrL Bop (res.1.2 i)) ∧
      IsOpenMPS (r - p) (q * q) BE (fun z ↦ res.2
        (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (z v)).1)
        (fun v ↦ ((finProdFinEquiv (m := q) (n := q)).symm (z v)).2)) ∧
      (|regionalEnergy hpr.le hrL h0 - (e : ℝ)| ≤ 10 →
        IsSoftLDIntervalWordFamily hq w etaLD p r Φ h0 res.1.2 ∧
          IsRegionalEnergyOperator hpr.le hrL Φ e res.2)
  generateFFMPOFamily : ∀ p r hpr hrL hq Φ h0 γ Dmax Bop,
    0 < γ → 4 * ffHalfScaleEll q γ < r - p → (∀ i, Φ.term i ≤ 1) →
    (∃ Γ : EuclideanSpace ℂ (Fin L → Fin q), Γ ≠ 0 ∧ Matrix.mulVec Φ.hamiltonian Γ.ofLp = 0 ∧
      (∀ x : EuclideanSpace ℂ (Fin L → Fin q),
        Matrix.mulVec Φ.hamiltonian x.ofLp = 0 → x ∈ ℂ ∙ Γ) ∧
      (∀ z ∈ spectrum ℝ Φ.hamiltonian, z = 0 ∨ γ ≤ z)) →
    ffHalfScaleCount q γ ≤ Dmax → ffHalfScaleMPOBond q γ ≤ Bop →
    let res := o (ALVVQuery.generateFFMPOFamily p r hpr hrL hq Φ h0 γ Dmax Bop)
    res.1 ≤ Dmax ∧ (∀ i, IsIntervalOpenMPO hpr hrL Bop (res.2 i)) ∧
      IsFFHalfScaleLongIntervalWordFamily γ p r Φ h0 res.2
  mergeSubspaces : ∀ p k r hpk hkr hrL d1 d2 b1 b2 S1 S2,
    o (ALVVQuery.mergeSubspaces p k r hpk hkr hrL d1 d2 b1 b2 S1 S2) =
      adjacentIntervalMerge L q p k r hpk hkr S1 S2
  sampleSubspace : ∀ p r hpr hrL d b s W u,
    o (ALVVQuery.sampleSubspace p r hpr hrL d b s W u) =
      canonicalIntervalRangeSample L q p r s W u
  applyWordFamily : ∀ p r hpr hrL Nmax Bop power d b n W S,
    o (ALVVQuery.applyWordFamily p r hpr hrL Nmax Bop power d b n W S) =
      ⨆ i, S.map (wordFamily (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (W j)) power i).toLinearMap
  measurable_compressedEnergy : ∀ p r hpr hrL d b BE Z,
    ∃ f : Matrix (interval L p r → Fin q) (interval L p r → Fin q) ℂ → ℝ, Measurable f ∧
      ∀ V, o (ALVVQuery.compressedEnergy p r hpr hrL d b BE Z V) =
        f ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := interval L p r → Fin q)).symm V.starProjection)
  compressedEnergy : ∀ p r hpr hrL d b BE Z V, Z.IsHermitian → V ≠ ⊥ →
    |o (ALVVQuery.compressedEnergy p r hpr hrL d b BE Z V) -
      V.leastCompressedEnergy (Matrix.toEuclideanCLM (𝕜 := ℂ) (onInterval hpr hrL Z))| ≤ 1 / 2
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
  generateMPOFamily p r hpr hrL hq Φ h0 w etaLD e Dmax Bop BE hw heta h1 hD hB hBE := by
    intro hq0
    have hcond : 0 < w ∧ 0 ≤ etaLD ∧ ∀ i, Φ.term i ≤ 1 := ⟨hw, heta, h1⟩
    dsimp only [ALVVQuery.honestOracle, honestGenerateMPOFamily]
    rw [dite_eq_left_of_eq_true (eq_true hcond)]
    have hspec := Classical.choose_spec
      (Classical.choose_spec (exists_softLDGenerate_interval_family hq hw heta hpr.le hrL Φ h0 h1))
    have hcond' : p < r ∧ ∀ i, Φ.term i ≤ 1 := ⟨hpr, h1⟩
    have hspec' := Classical.choose_spec
      (exists_isRegionalEnergyOperator_bond_le hpr hrL Φ h0 h1 (e : ℝ))
    dsimp only [honestEnergyOperator]
    rw [dite_eq_left_of_eq_true (eq_true hcond')]
    exact ⟨hspec.1.trans hD, fun i ↦ IsOpenMPS.mono (hspec.2.1 i) hB,
      IsOpenMPS.mono hspec'.1 hBE, fun he ↦ ⟨hspec.2.2.1, hspec'.2 he⟩⟩
  generateFFMPOFamily p r hpr hrL hq Φ h0 γ Dmax Bop hγ hlong h1 hff hD hB := by
    have hcond : 0 < γ ∧ 4 * ffHalfScaleEll q γ < r - p ∧ (∀ i, Φ.term i ≤ 1) ∧
        ∃ Γ : EuclideanSpace ℂ (Fin L → Fin q), Γ ≠ 0 ∧ Matrix.mulVec Φ.hamiltonian Γ.ofLp = 0 ∧
          (∀ x : EuclideanSpace ℂ (Fin L → Fin q),
            Matrix.mulVec Φ.hamiltonian x.ofLp = 0 → x ∈ ℂ ∙ Γ) ∧
          (∀ z ∈ spectrum ℝ Φ.hamiltonian, z = 0 ∨ γ ≤ z) :=
      ⟨hγ, hlong, h1, hff⟩
    dsimp only [ALVVQuery.honestOracle, honestGenerateFFMPOFamily]
    rw [dite_eq_left_of_eq_true (eq_true hcond)]
    have hspec := Classical.choose_spec (Classical.choose_spec
      (exists_ff_half_scale_mpo_family hpr hrL hq Φ h0 h1 hγ hlong hff))
    exact ⟨hspec.1.trans hD, fun i ↦ IsOpenMPS.mono (hspec.2.1 i) hB, hspec.2.2⟩
  mergeSubspaces _ _ _ _ _ _ _ _ _ _ _ _ := rfl
  sampleSubspace _ _ _ _ _ _ _ _ _ := rfl
  applyWordFamily _ _ _ _ _ _ _ _ _ _ _ _ := rfl
  measurable_compressedEnergy _ _ hpr hrL _ _ _ Z := by
    obtain ⟨f, hf, h⟩ := exists_continuous_leastCompressedEnergy (onInterval hpr hrL Z)
    exact ⟨f, hf.measurable, h⟩
  compressedEnergy _ _ _ _ _ _ _ _ _ _ _ := by
    dsimp only [ALVVQuery.honestOracle]
    rw [sub_self, abs_zero]
    norm_num
  collectiveTrim _ _ _ _ _ _ _ _ := rfl
  applyAffineFilter _ _ _ _ _ := rfl
  ritzExtract _ _ k H hH R hk := by
    dsimp only [ALVVQuery.honestOracle, honestRitzExtract]
    rw [dite_eq_left_of_eq_true (eq_true hk)]
    refine ⟨⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩, fun i ↦ by simp only [SetLike.coe_mem]⟩
    · simp only [Submodule.norm_coe, OrthonormalBasis.norm_eq_one]
    · beta_reduce
      rw [← Submodule.coe_inner]
      exact OrthonormalBasis.inner_eq_zero _ (fun h ↦ hij (Fin.ext (by
        have := congrArg Fin.val h; simpa using this)))

end BondBoundedAndValidOracles

end TNLean.MPS.AreaLaw.ALVV
