/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Algebra.Combinatorics.FinsetEnumeration
import TNLean.MPS.AreaLaw.GroundStateAlgorithm.QueryProgram.ValidOracle
import TNLean.MPS.AreaLaw.GroundStateAlgorithm.SuccessiveConstruction
import QICLean.ManyBody.Hamiltonian.GroundSpace

/-!
# The sweep as a program over the linear-algebra queries

The four steps of the algorithm of Landau, Vazirani and Vidick, extension, size trimming,
bond trimming and error reduction, are written as programs over the queries of
`LinearAlgebraQuery`, and the sweep as their iteration from the scalar singleton. Each
program is analysed once for every valid oracle (`IsValidOracle`) and specialized to the
honest oracle via `isValidOracle_honestOracle`: with the honest oracle, `extensionProgram`
computes `extend`, `sizeTrimmingProgram` computes the size-trimming selection,
`bondTrimmingProgram` computes `bondTrimSet`, `errorReductionProgram` computes
`errorReductionSet`, `sweepStepProgram` computes `lvvSweepStep` and `sweepProgram` computes
`lvvSweep`. Under every valid oracle the sweep is viable at every cut with the cardinality
and bond budgets of the sweep, and every query it issues is bond-bounded.

The programs take the bond budget of the incoming vectors as an input, the paper's polynomial
`p₂(n)`, which the queries use to declare their costs; the honest oracle ignores it. After
size trimming, every selected vector lies in the span of the extended family `S₁` and has
certified bond dimension at most `|S₁| max(1, b)`, so bond trimming declares that span bond
budget. The cost model is recorded in `docs/paper-gaps/lvv13_cost_model.tex`.

**Local fix (trimming radius):** bond trimming uses the corrected quadratic radius
`bondTrimmingRadius` recorded at
<https://sirui-lu.com/QICLean/paper-gaps/lvv13_trimming_radius.pdf>.

**Scope restriction (quantitative constants):** the size and bond budgets use the library
constant-cut bond `constantCutBond` and the corrected net exponent, not the printed quantitative
bounds; see `docs/paper-gaps/lvv13_constant_bond.tex`.

Source: LVV13, arXiv:1307.5143v1, `algo53.tex`, algorithm steps 1--4, lines 379--400,
456--487, 549--559 and 572--592, and the proof of Theorem 1, lines 652--668.
-/

open ManyBody (interval ChainInteraction ChainSupport IsGapped groundSpace)

open Matrix Cslib
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw

variable {q : ℕ}

/-- A program of the algorithm: a computation over the linear-algebra queries returning a
value of type `α`. -/
abbrev LVVProgram (q : ℕ) (α : Type) : Type 1 := FreeM (LinearAlgebraQuery q) α

open LinearAlgebraQuery

variable {o : {ι : Type} → LinearAlgebraQuery q ι → ι}

/-! ## Finite-set bookkeeping -/

/-- The left columns, in the gluing coordinates, of one vector on the left block and a bond
of dimension `m`. LVV13, `algo53.tex`, lines 477--478. -/
noncomputable def leftColumnsOf {L q k m : ℕ}
    (u : EuclideanSpace ℂ ((CutLeft L q k × CutSite L q k) × Fin m)) :
    Finset (LeftBlockVector L q k) :=
  open Classical in
  Finset.univ.image fun a : Fin m ↦ WithLp.toLp 2
    ((schmidtCoeffMatrix (WithLp.ofLp (gluingLeftCoordinates L q k m u))).col a)

/-- The family of left columns of an indexed family of vectors is the union of the columns
of its members. -/
theorem leftColumns_eq_biUnion {L q k m : ℕ} {ι : Type*} (I : Finset ι)
    (u : ι → EuclideanSpace ℂ ((CutLeft L q k × CutSite L q k) × Fin m)) :
    leftColumns I (fun x ↦ gluingLeftCoordinates L q k m (u x)) =
      I.biUnion fun x ↦ leftColumnsOf (u x) := by
  classical
  ext v
  simp only [leftColumns, leftColumnsOf, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
    and_true, true_and, Finset.mem_biUnion, Prod.exists]
  constructor
  · rintro ⟨x, a, hx, rfl⟩
    exact ⟨x, hx, a, rfl⟩
  · rintro ⟨x, hx, a, rfl⟩
    exact ⟨x, a, hx, rfl⟩

/-! ## Algorithm step 1: extension -/

/-- **Algorithm step 1.** Extend every member of the family on the first `i - 1` sites by
every one-site basis vector. LVV13, `algo53.tex`, lines 379--386. -/
noncomputable def extensionProgram (L i b : ℕ) (S : Finset (LeftBlockVector L q (i - 1))) :
    LVVProgram q (Finset (LeftBlockVector L q i)) :=
  unionOver S.toList fun v ↦ unionOver (List.finRange q) fun k ↦ do
    let w ← FreeM.lift (LinearAlgebraQuery.extendSite L i b k v)
    pure {w}

/-- Under a valid oracle, step 1 computes the extended family. -/
theorem eval_extensionProgram_of_valid (hv : IsValidOracle o) (L i b : ℕ)
    (S : Finset (LeftBlockVector L q (i - 1))) :
    FreeM.eval o (extensionProgram L i b S) = AreaLaw.extend i S := by
  classical
  ext v
  simp only [extensionProgram, eval_unionOver, Finset.toList_toFinset, List.toFinset_finRange,
    FreeM.eval_liftBind, FreeM.eval_pure, hv.extendSite, Finset.mem_biUnion, Finset.mem_univ,
    true_and, Finset.mem_singleton, AreaLaw.extend, Finset.mem_image₂]
  constructor <;> rintro ⟨s, hs, k, hv⟩ <;> exact ⟨s, hs, k, hv.symm⟩

/-- With the honest oracle, step 1 computes the extended family. -/
theorem eval_extensionProgram (L i b : ℕ) (S : Finset (LeftBlockVector L q (i - 1))) :
    FreeM.eval honestOracle (extensionProgram L i b S) = AreaLaw.extend i S :=
  eval_extensionProgram_of_valid isValidOracle_honestOracle L i b S

/-! ## Algorithm step 2: size trimming -/

/-- **Algorithm step 2.** For every bond dimension up to the uniform cut bound, enumerate
the net of boundary contractions, and at every feasible net point solve the size-trimming
convex program and keep the left columns of the leading eigenvector of its solution. The
family `S` consists of `b`-bounded matrix product states. LVV13, `algo53.tex`, lines
456--487. -/
noncomputable def sizeTrimmingProgram (L k b : ℕ) (h : ChainInteraction L q 1)
    (hq : 2 ≤ q) (Δ : ℝ) (S : Finset (LeftBlockVector L q k)) :
    LVVProgram q (Finset (LeftBlockVector L q k)) :=
  haveI : NeZero q := ⟨by omega⟩
  let c : ℝ := (Δ / 169) ^ 2
  let D := constantCutBond q 1 1 Δ c
  let η : ℝ := c / (2 * L)
  let HL := leftCutOperator k (h.partialHamiltonian
    (Finset.univ.filter fun X : ChainSupport L 1 ↦ X.val ⊆ interval L 0 k))
  unionOver (List.finRange (D + 1)) fun m ↦ do
    let N ← FreeM.lift (LinearAlgebraQuery.boundaryNet L k m.val η)
    unionOver N.toList fun X ↦ do
      let ok ← FreeM.lift (LinearAlgebraQuery.feasible L k b S m.val η X)
      if ok then do
        let u ← FreeM.lift (LinearAlgebraQuery.leadingVector L k b S HL m.val η X)
        pure (leftColumnsOf u)
      else pure ∅

/-- Under a valid oracle, the program at one net point returns the left columns of the
oracle's leading vector when the point is feasible, and nothing otherwise. -/
theorem eval_feasible_ite_of_valid (hv : IsValidOracle o) (L k b m : ℕ)
    (S : Finset (LeftBlockVector L q k))
    (HL : Matrix (CutLeft L q k × CutSite L q k) (CutLeft L q k × CutSite L q k) ℂ) (η : ℝ)
    (X : Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ) :
    FreeM.eval o
      (if o (LinearAlgebraQuery.feasible L k b S m η X) = true then do
          let u ← FreeM.lift (LinearAlgebraQuery.leadingVector L k b S HL m η X)
          pure (leftColumnsOf u)
        else pure (∅ : Finset (LeftBlockVector L q k))) =
      open Classical in
      if (feasibleBoundaryDensities (S : Set (LeftBlockVector L q k)) m η X).Nonempty then
        leftColumnsOf (o (LinearAlgebraQuery.leadingVector L k b S HL m η X))
      else ∅ := by
  classical
  rw [hv.feasible]
  by_cases hX : (feasibleBoundaryDensities (S : Set (LeftBlockVector L q k)) m η X).Nonempty
  · simp only [honestOracle_feasible, hX, decide_true, ↓reduceIte, FreeM.eval_liftBind,
      FreeM.eval_pure]
  · simp only [honestOracle_feasible, hX, decide_false, Bool.false_eq_true, ↓reduceIte,
      FreeM.eval_pure]

open Classical in
/-- With the honest oracle, the program at one net point returns the left columns of the
chosen leading vector when the point is feasible, and nothing otherwise. -/
theorem eval_feasible_ite (L k b m : ℕ) (S : Finset (LeftBlockVector L q k))
    (HL : Matrix (CutLeft L q k × CutSite L q k) (CutLeft L q k × CutSite L q k) ℂ) (η : ℝ)
    (X : Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ) :
    FreeM.eval honestOracle
      (if honestOracle (LinearAlgebraQuery.feasible L k b S m η X) = true then do
          let u ← FreeM.lift (LinearAlgebraQuery.leadingVector L k b S HL m η X)
          pure (leftColumnsOf u)
        else pure (∅ : Finset (LeftBlockVector L q k))) =
      if (feasibleBoundaryDensities (S : Set (LeftBlockVector L q k)) m η X).Nonempty then
        leftColumnsOf (boundaryLeadingVector (S : Set (LeftBlockVector L q k)) HL m η X)
      else ∅ :=
  eval_feasible_ite_of_valid isValidOracle_honestOracle L k b m S HL η X

/-- Under a valid oracle, step 2 computes the size-trimming selection of the oracle's nets
and solver. -/
theorem eval_sizeTrimmingProgram_of_valid (hv : IsValidOracle o) (L k b : ℕ)
    (h : ChainInteraction L q 1) (hq : 2 ≤ q) (Δ : ℝ) (S : Finset (LeftBlockVector L q k)) :
    FreeM.eval o (sizeTrimmingProgram L k b h hq Δ S) =
      haveI : NeZero q := ⟨by omega⟩
      h.sizeTrimmingSelectionWith hq Δ S (oracleNets o L k ((Δ / 169) ^ 2 / (2 * L)))
        (oracleSolver o L k b S (leftCutOperator k (h.partialHamiltonian
            (Finset.univ.filter fun X : ChainSupport L 1 ↦ X.val ⊆ interval L 0 k)))
          ((Δ / 169) ^ 2 / (2 * L))) := by
  classical
  let : NeZero q := ⟨by omega⟩
  simp only [sizeTrimmingProgram, ManyBody.ChainInteraction.sizeTrimmingSelectionWith,
    eval_unionOver, List.toFinset_finRange, FreeM.eval_liftBind, Finset.toList_toFinset,
    boundaryFamily, leftColumns_eq_biUnion, oracleNets, oracleSolver]
  refine Finset.biUnion_congr rfl fun m _ ↦ ?_
  ext v
  simp only [Finset.mem_biUnion, mem_feasibleBoundaryPoints]
  constructor
  · rintro ⟨X, hX, hv'⟩
    rw [eval_feasible_ite_of_valid hv] at hv'
    split_ifs at hv' with hP
    · exact ⟨X, ⟨hX, hP⟩, hv'⟩
    · exact absurd hv' (Finset.notMem_empty v)
  · rintro ⟨X, ⟨hX, hP⟩, hv'⟩
    exact ⟨X, hX, by rw [eval_feasible_ite_of_valid hv]; simpa only [hP, ↓reduceIte] using hv'⟩

/-- With the honest oracle, step 2 computes the size-trimming selection. -/
theorem eval_sizeTrimmingProgram (L k b : ℕ) (h : ChainInteraction L q 1)
    (hq : 2 ≤ q) (Δ : ℝ) (S : Finset (LeftBlockVector L q k)) :
    FreeM.eval honestOracle (sizeTrimmingProgram L k b h hq Δ S) =
      h.sizeTrimmingSelection hq Δ S :=
  eval_sizeTrimmingProgram_of_valid isValidOracle_honestOracle L k b h hq Δ S

/-! ## Algorithm step 3: bond trimming -/

/-- **Algorithm step 3.** Trim every member of the family, a `b`-bounded matrix product
state, to `m` terms at every internal bond. LVV13, `algo53.tex`, lines 549--559. -/
noncomputable def bondTrimmingProgram (L i : ℕ) (hi : i ≤ L) (b m : ℕ)
    (S : Finset (LeftBlockVector L q i)) : LVVProgram q (Finset (LeftBlockVector L q i)) :=
  unionOver S.toList fun u ↦ do
    let w ← FreeM.lift (LinearAlgebraQuery.schmidtTrim L i hi b m u)
    pure {w}

/-- Under a valid oracle, step 3 computes the trimmed family. -/
theorem eval_bondTrimmingProgram_of_valid (hv : IsValidOracle o) (L i : ℕ) (hi : i ≤ L)
    (b m : ℕ) (S : Finset (LeftBlockVector L q i)) :
    FreeM.eval o (bondTrimmingProgram L i hi b m S) = bondTrimSet hi m S := by
  classical
  ext v
  simp only [bondTrimmingProgram, eval_unionOver, Finset.toList_toFinset, FreeM.eval_liftBind,
    FreeM.eval_pure, hv.schmidtTrim, Finset.mem_biUnion, Finset.mem_singleton, bondTrimSet,
    Finset.mem_image]
  exact ⟨fun ⟨u, hu, h⟩ ↦ ⟨u, hu, h.symm⟩, fun ⟨u, hu, h⟩ ↦ ⟨u, hu, h.symm⟩⟩

/-- With the honest oracle, step 3 computes the trimmed family. -/
theorem eval_bondTrimmingProgram (L i : ℕ) (hi : i ≤ L) (b m : ℕ)
    (S : Finset (LeftBlockVector L q i)) :
    FreeM.eval honestOracle (bondTrimmingProgram L i hi b m S) = bondTrimSet hi m S :=
  eval_bondTrimmingProgram_of_valid isValidOracle_honestOracle L i hi b m S

/-! ## Algorithm step 4: error reduction -/

/-- **Algorithm step 4.** Apply every left factor of the error-reduction operator, of
operator-Schmidt rank at most `r`, to every member of the family, a `b`-bounded matrix
product state. LVV13, `algo53.tex`, lines 572--592. -/
noncomputable def errorReductionProgram (L i r b : ℕ) (F : Finset (LeftBlockMatrix L q i))
    (T : Finset (LeftBlockVector L q i)) : LVVProgram q (Finset (LeftBlockVector L q i)) :=
  unionOver F.toList fun A ↦ unionOver T.toList fun s ↦ do
    let w ← FreeM.lift (LinearAlgebraQuery.applyFactor L i r b A s)
    pure {w}

/-- Under a valid oracle, step 4 computes the error-reduced family. -/
theorem eval_errorReductionProgram_of_valid (hv : IsValidOracle o) (L i r b : ℕ)
    (F : Finset (LeftBlockMatrix L q i)) (T : Finset (LeftBlockVector L q i)) :
    FreeM.eval o (errorReductionProgram L i r b F T) = errorReductionSet F id T := by
  classical
  ext v
  simp only [errorReductionProgram, eval_unionOver, Finset.toList_toFinset, FreeM.eval_liftBind,
    FreeM.eval_pure, hv.applyFactor, Finset.mem_biUnion, Finset.mem_singleton,
    errorReductionSet, Finset.mem_image₂, id]
  exact ⟨fun ⟨A, hA, s, hs, h⟩ ↦ ⟨A, hA, s, hs, h.symm⟩,
    fun ⟨A, hA, s, hs, h⟩ ↦ ⟨A, hA, s, hs, h.symm⟩⟩

/-- With the honest oracle, step 4 computes the error-reduced family. -/
theorem eval_errorReductionProgram (L i r b : ℕ) (F : Finset (LeftBlockMatrix L q i))
    (T : Finset (LeftBlockVector L q i)) :
    FreeM.eval honestOracle (errorReductionProgram L i r b F T) =
      errorReductionSet F id T :=
  eval_errorReductionProgram_of_valid isValidOracle_honestOracle L i r b F T

/-! ## One step of the sweep and the sweep -/

/-- **One step of the sweep as a program.** Extend, size-trim, bond-trim at the corrected
radius with the span bond budget `|S₁| max(1, b_L)` of the size-trimming selection, and apply
the Gaussian filter factors, with the bond budget `b_L` of the sweep declared for the incoming
vectors. LVV13, `algo53.tex`, algorithm steps 1--4, lines 379--592, with Huang, Section 5.4,
Lemmas 18--19 for the error-reduction operator. -/
noncomputable def sweepStepProgram {L : ℕ} (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ j, 0 ≤ Φ.term j)
    (Delta : ℝ) {i : ℕ} (hi : i + 1 ≤ L) (S : Finset (LeftBlockVector L q i)) :
    LVVProgram q (Finset (LeftBlockVector L q (i + 1))) :=
  let b := lvvSuccessiveBondBound q Delta L
  let m := bondTrimmingRadius L (lvvReferenceBond q Delta L)
  let c := lvvSuccessiveError Delta
  do
    let S₁ ← extensionProgram L (i + 1) b S
    let S₂ ← sizeTrimmingProgram L (i + 1) b
      (ManyBody.BondInteraction.toChainInteraction Φ) hq Delta S₁
    let S₃ ← bondTrimmingProgram L (i + 1) hi (S₁.card * max 1 b) m S₂
    let F ← FreeM.lift
      (LinearAlgebraQuery.gaussianFilterFactors L (i + 1) (Nat.le_of_lt hq) Φ h0 c Delta)
    errorReductionProgram L (i + 1) (huangFilterRankBound q c Delta L) (max 1 m) F S₃

/-- Under a valid oracle, one step of the program is the step applied with the oracle's
filter factors to the size-trimming selection of the oracle's nets and solver. -/
theorem eval_sweepStepProgram_of_valid (hv : IsValidOracle o) {L : ℕ} (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ j, 0 ≤ Φ.term j)
    (Delta : ℝ) {i : ℕ} (hi : i + 1 ≤ L) (S : Finset (LeftBlockVector L q i)) :
    FreeM.eval o (sweepStepProgram hq Φ h0 Delta hi S) =
      haveI : NeZero q := ⟨by omega⟩
      successiveStep hi (bondTrimmingRadius L (lvvReferenceBond q Delta L))
        (o (LinearAlgebraQuery.gaussianFilterFactors L (i + 1) (Nat.le_of_lt hq) Φ h0
          (lvvSuccessiveError Delta) Delta)) id
        ((ManyBody.BondInteraction.toChainInteraction Φ).sizeTrimmingSelectionWith hq
          Delta (AreaLaw.extend (i + 1) S)
          (oracleNets o L (i + 1) ((Delta / 169) ^ 2 / (2 * L)))
          (oracleSolver o L (i + 1) (lvvSuccessiveBondBound q Delta L) (AreaLaw.extend (i + 1) S)
            (leftCutOperator (i + 1)
              ((ManyBody.BondInteraction.toChainInteraction Φ).partialHamiltonian
                (Finset.univ.filter fun X : ChainSupport L 1 ↦ X.val ⊆ interval L 0 (i + 1))))
            ((Delta / 169) ^ 2 / (2 * L)))) := by
  simp only [sweepStepProgram, FreeM.eval_bind, FreeM.eval_lift, eval_extensionProgram_of_valid hv,
    eval_sizeTrimmingProgram_of_valid hv, eval_bondTrimmingProgram_of_valid hv,
    eval_errorReductionProgram_of_valid hv, successiveStep]

/-- With the honest oracle, one step of the program computes one step of the sweep. -/
theorem eval_sweepStepProgram {L : ℕ} (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ j, 0 ≤ Φ.term j)
    (Delta : ℝ) {i : ℕ} (hi : i + 1 ≤ L) (S : Finset (LeftBlockVector L q i)) :
    FreeM.eval honestOracle (sweepStepProgram hq Φ h0 Delta hi S) =
      lvvSweepStep hq Φ h0 Delta hi S :=
  eval_sweepStepProgram_of_valid isValidOracle_honestOracle hq Φ h0 Delta hi S

/-- **The sweep as a program.** Start from the scalar singleton and apply the step at every
cut of the chain. LVV13, `algo53.tex`, proof of Theorem 1, lines 652--668. -/
noncomputable def sweepProgram {L : ℕ} (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ j, 0 ≤ Φ.term j) (h1 : ∀ j, Φ.term j ≤ 1)
    (Delta : ℝ) : (i : ℕ) → LVVProgram q (Finset (LeftBlockVector L q i))
  | 0 => pure {emptyLeftVector L q}
  | i + 1 =>
    if hi : i + 1 ≤ L then do
      let S ← sweepProgram hq Φ h0 h1 Delta i
      sweepStepProgram hq Φ h0 Delta hi S
    else pure ∅

/-- With the honest oracle, the program computes the sweep at every cut. -/
theorem eval_sweepProgram {L : ℕ} (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ j, 0 ≤ Φ.term j) (h1 : ∀ j, Φ.term j ≤ 1)
    (Delta : ℝ) (i : ℕ) :
    FreeM.eval honestOracle (sweepProgram hq Φ h0 h1 Delta i) =
      lvvSweep hq Φ h0 h1 Delta i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    by_cases hi : i + 1 ≤ L
    · simp only [sweepProgram, hi, ↓reduceDIte, FreeM.eval_bind, ih, eval_sweepStepProgram,
        lvvSweep_succ hq Φ h0 h1 Delta hi]
    · simp only [sweepProgram, hi, ↓reduceDIte, FreeM.eval_pure, lvvSweep]

/-! ## Correctness for every valid oracle -/

/-- Under every valid oracle, extending a `(Δ / 169)² / L`-viable family `S`, applying size
trimming, and bond-trimming at `m_L` produces a half-viable family of at most
`lvvSizeTrimmingCoefficient q Δ * L ^ lvvSizeTrimmingDegree q Δ` vectors of bond dimension
at most `m_L`. LVV13, `algo53.tex`, Claims `c:ext`, `c:2` and `c:trim`, lines 379--559. -/
theorem isViableMPS_bondTrimSet_sizeTrimmingProgram_of_valid (hv : IsValidOracle o) {L : ℕ}
    (hL : 0 < L) (hq : 2 ≤ q) (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ j, 0 ≤ Φ.term j) (h1 : ∀ j, Φ.term j ≤ 1) {E₀ Δ : ℝ} (hΔ : 0 < Δ)
    {Γ : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Γ‖ = 1) (hgap : IsGapped Φ.hamiltonian E₀ Δ)
    (hspan : groundSpace Φ.hamiltonian E₀ = Submodule.span ℂ {Γ})
    {i : ℕ} (hi : i + 1 ≤ L) (b : ℕ) (S : Finset (LeftBlockVector L q i))
    (hS : IsViable Γ ((Δ / 169) ^ 2 / L) (S : Set (LeftBlockVector L q i))) :
    haveI : NeZero q := ⟨by omega⟩
    let chain := ManyBody.BondInteraction.toChainInteraction Φ
    let m' := bondTrimmingRadius L (lvvReferenceBond q Δ L)
    let T₀ := chain.sizeTrimmingSelectionWith hq Δ (AreaLaw.extend (i + 1) S)
      (oracleNets o L (i + 1) ((Δ / 169) ^ 2 / (2 * L)))
      (oracleSolver o L (i + 1) b (AreaLaw.extend (i + 1) S)
        (leftCutOperator (i + 1) (chain.partialHamiltonian
          (Finset.univ.filter fun X : ChainSupport L 1 ↦ X.val ⊆ interval L 0 (i + 1))))
        ((Δ / 169) ^ 2 / (2 * L)))
    IsViableMPS Γ (lvvSizeTrimmingCoefficient q Δ * L ^ lvvSizeTrimmingDegree q Δ) m'
      (1 / 2) (bondTrimSet hi m' T₀) := by
  classical
  let : NeZero q := ⟨by omega⟩
  intro chain m' T₀
  have hpos : ∀ X, (chain.term X).PosSemidef :=
    ManyBody.Interaction.forall_extend_term (P := Matrix.PosSemidef) Matrix.PosSemidef.zero
      fun j ↦ (h0 j).posSemidef
  have hgapC : IsGapped chain.hamiltonian E₀ Δ := by
    rwa [show chain.hamiltonian = ∑ j, Φ.term j from ManyBody.Interaction.hamiltonian_extend]
  have hspanC : groundSpace chain.hamiltonian E₀ = Submodule.span ℂ {Γ} := by
    rwa [show chain.hamiltonian = ∑ j, Φ.term j from ManyBody.Interaction.hamiltonian_extend]
  have hnet := isAdmissibleNet_oracleNets hv (k := i + 1) hL chain hΔ
  have hsol := isAdmissibleSolver_oracleSolver hv chain hq Δ b (AreaLaw.extend (i + 1) S)
  exact ⟨(card_bondTrimSet_le hi m' T₀).trans
      (chain.card_sizeTrimmingSelectionWith_le_polynomial hL hq hΔ _ _
        (card_oracleNets_le hv hL hq hΔ)),
    fun _ hv' ↦ isLeftOpenMPS_of_mem_bondTrimSet hi m' T₀ hv',
    chain.isViable_bondTrimSet_sizeTrimmingSelectionWith
      (ManyBody.Interaction.isHermitian_extend_term fun j ↦
        (IsSelfAdjoint.of_nonneg (h0 j)).isHermitian)
      (ManyBody.Interaction.norm_extend_term_le zero_le_one fun j ↦
        (CStarAlgebra.norm_le_one_iff_of_nonneg _ (h0 j)).mpr (h1 j)) hpos
      hL hq hi hΔ (AreaLaw.extend (i + 1) S) hnet hsol E₀ Γ hΩ hgapC hspanC
      (hS.extend (by omega) hi)⟩

/-- **One step of the program preserves viability under every valid oracle**, with the
cardinality and bond budgets of the sweep. -/
theorem sweepStepProgram_spec_of_valid (hv : IsValidOracle o) {L : ℕ} (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ j, 0 ≤ Φ.term j) (h1 : ∀ j, Φ.term j ≤ 1)
    {Delta : ℝ} (hDelta : 0 < Delta) {i : ℕ} (hi : i + 1 ≤ L)
    (S : Finset (LeftBlockVector L q i)) :
    let T := FreeM.eval o (sweepStepProgram hq Φ h0 Delta hi S)
    T.card ≤ lvvSuccessiveCardBound q Delta L ∧
      (∀ v ∈ T, IsLeftOpenMPS (lvvSuccessiveBondBound q Delta L) v) ∧
      ∀ (E₀ : ℝ) (Γ : EuclideanSpace ℂ (Fin L → Fin q)),
        ‖Γ‖ = 1 → IsGapped Φ.hamiltonian E₀ Delta →
        groundSpace Φ.hamiltonian E₀ = Submodule.span ℂ {Γ} →
        IsViable Γ (lvvSuccessiveError Delta / L) (S : Set (LeftBlockVector L q i)) →
        IsViable Γ (lvvSuccessiveError Delta / L) (T : Set (LeftBlockVector L q (i + 1))) := by
  classical
  intro T
  let : NeZero q := ⟨by omega⟩
  have hL : 0 < L := by omega
  have hc : 0 < lvvSuccessiveError Delta := lvvSuccessiveError_pos hDelta
  let chain := ManyBody.BondInteraction.toChainInteraction Φ
  have hT := eval_sweepStepProgram_of_valid hv hq Φ h0 Delta hi S
  have hcardF := hv.gaussianFilterFactors_card L (i + 1) (Nat.le_of_lt hq) Φ h0 h1 _ _ hc hDelta
  have hrankF := hv.gaussianFilterFactors_rank L (i + 1) (Nat.le_of_lt hq) Φ h0 h1 _ _ hc hDelta hi
  refine ⟨?_, ?_, ?_⟩
  · rw [show T = _ from hT]
    calc
      _ ≤ (o (LinearAlgebraQuery.gaussianFilterFactors L (i + 1) (Nat.le_of_lt hq) Φ h0
            (lvvSuccessiveError Delta) Delta)).card *
          (chain.sizeTrimmingSelectionWith hq Delta (AreaLaw.extend (i + 1) S) _ _).card :=
          card_successiveStep_le hi _ _ id _
      _ ≤ (huangEnergyCount (lvvSuccessiveError Delta) Delta L *
            huangFilterRankBound q (lvvSuccessiveError Delta) Delta L) *
          (lvvSizeTrimmingCoefficient q Delta * L ^ lvvSizeTrimmingDegree q Delta) :=
          Nat.mul_le_mul hcardF
            (chain.card_sizeTrimmingSelectionWith_le_polynomial hL hq hDelta _ _
              (card_oracleNets_le hv hL hq hDelta))
      _ = lvvSuccessiveCardBound q Delta L := by
        dsimp only [lvvSuccessiveCardBound]
        ring
  · intro v hv'
    rw [show T = _ from hT] at hv'
    exact isLeftOpenMPS_of_mem_successiveStep hi
      (fun _ hA k _ hki ↦ hrankF _ hA k hki) _ hv'
  · intro E₀ Γ hΩ hgap hspan hviable
    rw [show T = _ from hT]
    have hEig := ManyBody.mulVec_eq_of_groundSpace_eq_span hspan
    have hgap' := hgap.posSemidef_sub_smul_one
      (Matrix.nonneg_iff_posSemidef.mp (Finset.sum_nonneg fun j _ ↦ h0 j)).isHermitian hΩ hspan
    exact isViable_errorReductionSet_of_isAdmissibleFilterFactors (Nat.le_of_lt hq) Φ h0 h1
      hc hDelta (by omega) E₀ Γ hΩ hEig hgap'
      (hv.gaussianFilterFactors_admissible L (i + 1) (Nat.le_of_lt hq) Φ h0 _ Delta) _
      (isViableMPS_bondTrimSet_sizeTrimmingProgram_of_valid hv hL hq Φ h0 h1 hDelta hΩ hgap hspan
        hi (lvvSuccessiveBondBound q Delta L) S hviable).2.2

/-- **The sweep program is correct under every valid oracle**: at every cut its output is
viable for every ground pair with the prescribed gap, with the size and bond budgets of
the sweep. LVV13, `algo53.tex`, lines 652--668. -/
theorem sweepProgram_spec_of_valid (hv : IsValidOracle o) {L : ℕ} (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ j, 0 ≤ Φ.term j) (h1 : ∀ j, Φ.term j ≤ 1)
    {Delta : ℝ} (hDelta : 0 < Delta) (i : ℕ) (hi : i ≤ L) :
    let S := FreeM.eval o (sweepProgram hq Φ h0 h1 Delta i)
    S.card ≤ (if i = 0 then 1 else lvvSuccessiveCardBound q Delta L) ∧
      (∀ v ∈ S, IsLeftOpenMPS (if i = 0 then 1 else lvvSuccessiveBondBound q Delta L) v) ∧
      ∀ (E₀ : ℝ) (Γ : EuclideanSpace ℂ (Fin L → Fin q)),
        ‖Γ‖ = 1 → IsGapped Φ.hamiltonian E₀ Delta →
        groundSpace Φ.hamiltonian E₀ = Submodule.span ℂ {Γ} →
        IsViable Γ (lvvSuccessiveError Delta / L) (S : Set (LeftBlockVector L q i)) := by
  intro S
  induction i with
  | zero =>
    obtain ⟨hcard, hmps, hviable⟩ :=
      lvvSweep_spec hq Φ h0 h1 hDelta 0 (Nat.zero_le L)
    exact ⟨hcard, hmps, hviable⟩
  | succ i ih =>
    obtain ⟨-, -, hviable⟩ := ih (by omega)
    have hstep := sweepStepProgram_spec_of_valid hv hq Φ h0 h1 hDelta hi
      (FreeM.eval o (sweepProgram hq Φ h0 h1 Delta i))
    simp only [S, sweepProgram, hi, ↓reduceDIte, FreeM.eval_bind, Nat.succ_ne_zero, ↓reduceIte]
    exact ⟨hstep.1, hstep.2.1, fun E₀ Γ hΩ hgap hspan ↦ hstep.2.2 E₀ Γ hΩ hgap hspan
        (hviable E₀ Γ hΩ hgap hspan)⟩

/-! ## Certification of declared bond budgets -/

/-- Under every valid oracle, every vector returned by step 2 on a `b`-bounded family `S₁`
lies in its span and has bond dimension at most `|S₁| max(1, b)`. LVV13, `algo53.tex`,
Claim `c:2`, lines 520--527. -/
theorem isLeftOpenMPS_of_mem_eval_sizeTrimmingProgram_of_valid (hv : IsValidOracle o)
    {L k b : ℕ} (h : ChainInteraction L q 1) (hq : 2 ≤ q) (Δ : ℝ)
    {S₁ : Finset (LeftBlockVector L q k)} (hS₁ : ∀ w ∈ S₁, IsLeftOpenMPS b w)
    {u : LeftBlockVector L q k}
    (hu : u ∈ FreeM.eval o (sizeTrimmingProgram L k b h hq Δ S₁)) :
    IsLeftOpenMPS (S₁.card * max 1 b) u := by
  classical
  let : NeZero q := ⟨by omega⟩
  rw [eval_sizeTrimmingProgram_of_valid hv] at hu
  exact isLeftOpenMPS_of_mem_span S₁ hS₁
    (h.sizeTrimmingSelectionWith_subset_span hq Δ S₁ _
      (isAdmissibleSolver_oracleSolver hv h hq Δ b S₁) hu)

/-- Every vector returned by step 2 on a `b`-bounded family `S₁` lies in its span and has
bond dimension at most `|S₁| max(1, b)`. LVV13, `algo53.tex`, Claim `c:2`, lines 520--527. -/
theorem isLeftOpenMPS_of_mem_eval_sizeTrimmingProgram {L k b : ℕ}
    (h : ChainInteraction L q 1) (hq : 2 ≤ q) (Δ : ℝ)
    {S₁ : Finset (LeftBlockVector L q k)} (hS₁ : ∀ w ∈ S₁, IsLeftOpenMPS b w)
    {u : LeftBlockVector L q k}
    (hu : u ∈ FreeM.eval honestOracle (sizeTrimmingProgram L k b h hq Δ S₁)) :
    IsLeftOpenMPS (S₁.card * max 1 b) u :=
  isLeftOpenMPS_of_mem_eval_sizeTrimmingProgram_of_valid isValidOracle_honestOracle h hq Δ hS₁ hu

/-- Step 1 issues only bond-bounded queries when every member of `S` is `b`-bounded. -/
theorem forallQueries_isBondBounded_extensionProgram (o : {ι : Type} → LinearAlgebraQuery q ι → ι)
    (L i b : ℕ) {S : Finset (LeftBlockVector L q (i - 1))} (hS : ∀ v ∈ S, IsLeftOpenMPS b v) :
    ForallQueries o IsBondBounded (extensionProgram L i b S) := by
  simp only [extensionProgram, forallQueries_unionOver, forallQueries_liftBind,
    forallQueries_pure, and_true, Finset.mem_toList]
  intro v hv _ _
  exact hS v hv

/-- Step 2 issues only bond-bounded queries when every member of `S` is `b`-bounded. -/
theorem forallQueries_isBondBounded_sizeTrimmingProgram
    (o : {ι : Type} → LinearAlgebraQuery q ι → ι) (L k b : ℕ) (h : ChainInteraction L q 1)
    (hq : 2 ≤ q) (Δ : ℝ) {S : Finset (LeftBlockVector L q k)} (hS : ∀ w ∈ S, IsLeftOpenMPS b w) :
    ForallQueries o IsBondBounded (sizeTrimmingProgram L k b h hq Δ S) := by
  simp only [sizeTrimmingProgram, forallQueries_unionOver, forallQueries_liftBind]
  intro m _
  refine ⟨trivial, fun X _ ↦ ⟨hS, ?_⟩⟩
  split_ifs
  · simp only [forallQueries_liftBind, forallQueries_pure, and_true]
    exact hS
  · exact trivial

/-- Step 3 issues only bond-bounded queries when every member of `S` is `b`-bounded. -/
theorem forallQueries_isBondBounded_bondTrimmingProgram
    (o : {ι : Type} → LinearAlgebraQuery q ι → ι) (L i : ℕ) (hi : i ≤ L) (b m : ℕ)
    {S : Finset (LeftBlockVector L q i)} (hS : ∀ u ∈ S, IsLeftOpenMPS b u) :
    ForallQueries o IsBondBounded (bondTrimmingProgram L i hi b m S) := by
  simp only [bondTrimmingProgram, forallQueries_unionOver, forallQueries_liftBind,
    forallQueries_pure, and_true, Finset.mem_toList]
  intro u hu
  exact hS u hu

/-- Step 4 issues only bond-bounded queries when every member of `T` is `b`-bounded. -/
theorem forallQueries_isBondBounded_errorReductionProgram
    (o : {ι : Type} → LinearAlgebraQuery q ι → ι) (L i r b : ℕ)
    (F : Finset (LeftBlockMatrix L q i)) {T : Finset (LeftBlockVector L q i)}
    (hT : ∀ s ∈ T, IsLeftOpenMPS b s) :
    ForallQueries o IsBondBounded (errorReductionProgram L i r b F T) := by
  simp only [errorReductionProgram, forallQueries_unionOver, forallQueries_liftBind,
    forallQueries_pure, and_true, Finset.mem_toList]
  intro _ _ s hs
  exact hT s hs

/-- Under every valid oracle, the four-step sweep composition (extension, size trimming,
bond trimming with the certified span bond budget `|S₁| max(1, b)`, factor query, and error
reduction) issues only bond-bounded queries whenever every incoming vector is `b`-bounded and
the factor query is bond-bounded. -/
theorem forallQueries_isBondBounded_sweepStep_of_valid (hv : IsValidOracle o) {L : ℕ}
    (hq : 2 ≤ q) (Φ : ManyBody.BondInteraction L q) (Δ : ℝ) {i : ℕ} (hi : i + 1 ≤ L)
    (b m D : ℕ) (qf : LinearAlgebraQuery q (Finset (LeftBlockMatrix L q (i + 1))))
    (hqf : IsBondBounded qf) {S : Finset (LeftBlockVector L q i)}
    (hS : ∀ v ∈ S, IsLeftOpenMPS b v) :
    ForallQueries o IsBondBounded (do
      let S₁ ← extensionProgram L (i + 1) b S
      let S₂ ← sizeTrimmingProgram L (i + 1) b
        (ManyBody.BondInteraction.toChainInteraction Φ) hq Δ S₁
      let S₃ ← bondTrimmingProgram L (i + 1) hi (S₁.card * max 1 b) m S₂
      let F ← FreeM.lift qf
      errorReductionProgram L (i + 1) D (max 1 m) F S₃) := by
  classical
  simp only [forallQueries_bind, forallQueries_lift, eval_extensionProgram_of_valid hv,
    eval_bondTrimmingProgram_of_valid hv]
  have hS₁ : ∀ w ∈ AreaLaw.extend (i + 1) S, IsLeftOpenMPS b w := by
    intro w hw
    obtain ⟨v, hv', k, -, rfl⟩ := Finset.mem_image₂.mp hw
    exact (hS v hv').extendSite (Nat.succ_pos i) hi k
  have hS₂ : ∀ u ∈ FreeM.eval o (sizeTrimmingProgram L (i + 1) b
      (ManyBody.BondInteraction.toChainInteraction Φ) hq Δ (AreaLaw.extend (i + 1) S)),
      IsLeftOpenMPS ((AreaLaw.extend (i + 1) S).card * max 1 b) u := fun _ hu ↦
    isLeftOpenMPS_of_mem_eval_sizeTrimmingProgram_of_valid hv _ hq Δ hS₁ hu
  have hS₃ : ∀ s ∈ bondTrimSet hi m
      (FreeM.eval o (sizeTrimmingProgram L (i + 1) b
        (ManyBody.BondInteraction.toChainInteraction Φ) hq Δ (AreaLaw.extend (i + 1) S))),
      IsLeftOpenMPS (max 1 m) s := fun _ hs ↦
    (isLeftOpenMPS_of_mem_bondTrimSet hi _ _ hs).mono (le_max_right 1 _)
  exact ⟨forallQueries_isBondBounded_extensionProgram o _ _ _ hS,
    forallQueries_isBondBounded_sizeTrimmingProgram o _ _ _ _ hq Δ hS₁,
    forallQueries_isBondBounded_bondTrimmingProgram o _ _ hi _ _ hS₂,
    hqf,
    forallQueries_isBondBounded_errorReductionProgram o _ _ _ _ _ hS₃⟩

/-- Under every valid oracle, one step of the sweep issues only bond-bounded queries whenever
every incoming vector satisfies the sweep's bond budget; in particular, every Schmidt-trimming
query carries the certified span bond budget `|S₁| max(1, b)`. -/
theorem forallQueries_isBondBounded_sweepStepProgram_of_valid (hv : IsValidOracle o) {L : ℕ}
    (hq : 2 ≤ q) (Φ : ManyBody.BondInteraction L q) (h0 : ∀ j, 0 ≤ Φ.term j) (Delta : ℝ)
    {i : ℕ} (hi : i + 1 ≤ L) {S : Finset (LeftBlockVector L q i)}
    (hS : ∀ v ∈ S, IsLeftOpenMPS (lvvSuccessiveBondBound q Delta L) v) :
    ForallQueries o IsBondBounded (sweepStepProgram hq Φ h0 Delta hi S) :=
  forallQueries_isBondBounded_sweepStep_of_valid hv hq Φ Delta hi _ _ _
    (LinearAlgebraQuery.gaussianFilterFactors L (i + 1) (Nat.le_of_lt hq) Φ h0
      (lvvSuccessiveError Delta) Delta) trivial hS

/-- With the honest oracle, one step of the sweep issues only bond-bounded queries whenever
every incoming vector satisfies the sweep's bond budget; in particular, every Schmidt-trimming
query carries the certified span bond budget `|S₁| max(1, b)`. -/
theorem forallQueries_isBondBounded_sweepStepProgram {L : ℕ} (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ j, 0 ≤ Φ.term j) (Delta : ℝ)
    {i : ℕ} (hi : i + 1 ≤ L) {S : Finset (LeftBlockVector L q i)}
    (hS : ∀ v ∈ S, IsLeftOpenMPS (lvvSuccessiveBondBound q Delta L) v) :
    ForallQueries honestOracle IsBondBounded (sweepStepProgram hq Φ h0 Delta hi S) :=
  forallQueries_isBondBounded_sweepStepProgram_of_valid isValidOracle_honestOracle hq Φ h0 Delta hi
    hS

/-- Under every valid oracle, the sweep up to cut `i ≤ L` issues only bond-bounded queries. -/
theorem forallQueries_isBondBounded_sweepProgram_of_valid (hv : IsValidOracle o) {L : ℕ}
    (hq : 2 ≤ q) (Φ : ManyBody.BondInteraction L q) (h0 : ∀ j, 0 ≤ Φ.term j)
    (h1 : ∀ j, Φ.term j ≤ 1) {Delta : ℝ} (hDelta : 0 < Delta) (i : ℕ) (hi : i ≤ L) :
    ForallQueries o IsBondBounded (sweepProgram hq Φ h0 h1 Delta i) := by
  induction i with
  | zero => exact trivial
  | succ i ih =>
    simp only [sweepProgram, hi, ↓reduceDIte, forallQueries_bind]
    refine ⟨ih (by omega),
      forallQueries_isBondBounded_sweepStepProgram_of_valid hv hq Φ h0 Delta hi ?_⟩
    intro v hv'
    have hmps := (sweepProgram_spec_of_valid hv hq Φ h0 h1 hDelta i (by omega)).2.1 v hv'
    split_ifs at hmps
    · exact hmps.mono (by simp)
    · exact hmps

/-- With the honest oracle, the sweep up to cut `i ≤ L` issues only bond-bounded queries. -/
theorem forallQueries_isBondBounded_sweepProgram {L : ℕ} (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ j, 0 ≤ Φ.term j) (h1 : ∀ j, Φ.term j ≤ 1)
    {Delta : ℝ} (hDelta : 0 < Delta) (i : ℕ) (hi : i ≤ L) :
    ForallQueries honestOracle IsBondBounded (sweepProgram hq Φ h0 h1 Delta i) :=
  forallQueries_isBondBounded_sweepProgram_of_valid isValidOracle_honestOracle hq Φ h0 h1 hDelta i
    hi

end TNLean.MPS.AreaLaw
