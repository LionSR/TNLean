/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.GroundStateAlgorithm.QueryProgram.Query
public import TNLean.MPS.AreaLaw.GroundStateAlgorithm.ViableVector.Selection
public import TNLean.MPS.AreaLaw.GroundStateAlgorithm.BoundaryState.BoundaryNet
import QICLean.Spectral.Eigenvalue.HermitianExtremalEigenvalues

/-!
# Valid oracles

The honest oracle answers every query with the object chosen by the definitions of the
sweep. A solver of the algorithm is free to return any optimal solution of a convex
program, any trace-norm net and any cut decomposition of the filters; the deterministic
operations (extension, trimming, applying a factor) it must perform exactly. A *valid*
oracle, `IsValidOracle`, is one whose answers satisfy exactly these conditions. The honest
oracle is valid (`isValidOracle_honestOracle`), and the nets and solver of any valid oracle
are admissible (`isAdmissibleNet_oracleNets`, `isAdmissibleSolver_oracleSolver`,
`card_oracleNets_le`). The program modules prove correctness, bond-boundedness and cost for
every valid oracle; the cost model is recorded in `docs/paper-gaps/lvv13_cost_model.tex`.

Source: LVV13, arXiv:1307.5143v1, `algo53.tex`, lines 219 and 484--487 (the solver is any
polynomial-time solver of the convex programs), and the proof of Theorem 1, lines 652--678.
-/

@[expose] public section

open ManyBody (interval ChainInteraction ChainSupport)

open Matrix Cslib
open scoped InnerProductSpace ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw

variable {q : ℕ}

open LinearAlgebraQuery

/-- The standard point bound of a trace-norm net of radius `η` on the boundary space of a
bond of dimension `m`. -/
noncomputable def netPointBound (q m : ℕ) (η : ℝ) : ℕ :=
  (2 * ⌈((q * m : ℕ) : ℝ) ^ 2 / η⌉₊ + 1) ^ (2 * (q * m) ^ 2)

theorem netPointBound_mono {m m' : ℕ} (hm : m ≤ m') {η : ℝ} (hη : 0 ≤ η) :
    netPointBound q m η ≤ netPointBound q m' η := by
  unfold netPointBound
  have hbase : q * m ≤ q * m' := Nat.mul_le_mul_left q hm
  have hceil : ⌈((q * m : ℕ) : ℝ) ^ 2 / η⌉₊ ≤ ⌈((q * m' : ℕ) : ℝ) ^ 2 / η⌉₊ := by
    apply Nat.ceil_mono
    apply div_le_div_of_nonneg_right _ hη
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hbase) 2
  exact (Nat.pow_le_pow_left (by omega) _).trans
    (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hbase 2)))

/-- The sampled factors contain the left factors of the decomposition of the sampled
projector into its scaled chosen word decompositions. -/
theorem isAdmissibleSampledFactors_sampledFactors {L : ℕ}
    (Φ : ManyBody.BondInteraction L q) (E₀ : ℝ) {ℓ m : ℕ}
    (I : Fin ℓ → Fin m → Fin L) (i : ℕ) :
    ∃ (ι : Type) (J : Finset ι) (A : ι → LeftBlockMatrix L q i) (B : ι → RightBlockMatrix L q i),
      ManyBody.cutOperator (X := fun _ ↦ Fin q) (interval L 0 i) (sampledProjector Φ E₀ I) =
          ∑ t ∈ J, A t ⊗ₖ B t ∧
        ∀ t ∈ J, A t ∈ AreaLaw.sampledFactors Φ E₀ I i := by
  classical
  refine ⟨(t : Fin ℓ) × Fin (operatorSchmidtRank (ManyBody.cutOperator (X := fun _ ↦ Fin q)
    (interval L 0 i) (bondComplementWord Φ (I t)))), Finset.univ,
    fun p ↦ sampledLeftFactor Φ E₀ I i p.1 p.2,
    fun p ↦ cutRightFactor (bondComplementWord Φ (I p.1)) p.2,
    cutOperator_sampledProjector_eq_sum Φ E₀ I i, fun p _ ↦ ?_⟩
  simp only [AreaLaw.sampledFactors, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image]
  exact ⟨p.1, p.2, rfl⟩

/-- **A valid oracle** answers the deterministic queries exactly, enumerates nets that cover
the boundary densities with the standard point bound, reports feasibility truthfully,
returns the leading vector of some optimal solution of every convex program, returns
admissible filter factors with the standard count and rank bounds, and returns a unit
vector of least energy for the final convex program. -/
structure LinearAlgebraQuery.IsValidOracle (o : {ι : Type} → LinearAlgebraQuery q ι → ι) :
    Prop where
  extendSite : ∀ (L i b : ℕ) (k : Fin q) (v : LeftBlockVector L q (i - 1)),
    o (LinearAlgebraQuery.extendSite L i b k v) = AreaLaw.extendSite i k v
  boundaryNet_cover : ∀ (L k m : ℕ) (η : ℝ), 0 < η →
    ∀ Y : Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ,
      traceNorm Y ≤ 1 →
      ∃ X ∈ o (LinearAlgebraQuery.boundaryNet L k m η), traceNorm (Y - X) ≤ η
  boundaryNet_card : 1 ≤ q → ∀ (L k m : ℕ) (η : ℝ), 0 < η →
    (o (LinearAlgebraQuery.boundaryNet L k m η)).card ≤ netPointBound q m η
  feasible : ∀ (L k b : ℕ) (S : Finset (LeftBlockVector L q k)) (m : ℕ) (η : ℝ)
    (X : Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ),
    o (LinearAlgebraQuery.feasible L k b S m η X) =
      honestOracle (LinearAlgebraQuery.feasible L k b S m η X)
  leadingVector : ∀ (L k b : ℕ) (S : Finset (LeftBlockVector L q k))
    (HL : Matrix (CutLeft L q k × CutSite L q k) (CutLeft L q k × CutSite L q k) ℂ)
    (m : ℕ) (η : ℝ),
    IsAdmissibleLeadingVector (S : Set (LeftBlockVector L q k)) HL m η
      (fun X ↦ o (LinearAlgebraQuery.leadingVector L k b S HL m η X))
  schmidtTrim : ∀ (L i : ℕ) (hi : i ≤ L) (b m : ℕ) (u : LeftBlockVector L q i),
    o (LinearAlgebraQuery.schmidtTrim L i hi b m u) = leftSchmidtTrim hi m u
  gaussianFilterFactors_admissible : ∀ (L i : ℕ) (hq : 1 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ j, 0 ≤ Φ.term j)
    (c Delta : ℝ),
    IsAdmissibleFilterFactors Φ h0 c Delta i
      (o (LinearAlgebraQuery.gaussianFilterFactors L i hq Φ h0 c Delta))
  gaussianFilterFactors_card : ∀ (L i : ℕ) (hq : 1 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ j, 0 ≤ Φ.term j) (_h1 : ∀ j, Φ.term j ≤ 1)
    (c Delta : ℝ), 0 < c → 0 < Delta →
    (o (LinearAlgebraQuery.gaussianFilterFactors L i hq Φ h0 c Delta)).card ≤
      huangEnergyCount c Delta L * huangFilterRankBound q c Delta L
  gaussianFilterFactors_rank : ∀ (L i : ℕ) (hq : 1 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ j, 0 ≤ Φ.term j) (_h1 : ∀ j, Φ.term j ≤ 1)
    (c Delta : ℝ), 0 < c → 0 < Delta → i ≤ L →
    ∀ A ∈ o (LinearAlgebraQuery.gaussianFilterFactors L i hq Φ h0 c Delta), ∀ k, k < i →
      operatorSchmidtRank (ManyBody.cutOperator (X := fun _ ↦ Fin q) (interval i 0 k)
        (A.submatrix leftConfigOfFin leftConfigOfFin)) ≤ huangFilterRankBound q c Delta L
  sampledFactors : ∀ (L i : ℕ) (Φ : ManyBody.BondInteraction L q)
    (E₀ : ℝ) (ℓ m D : ℕ) (I : Fin ℓ → Fin m → Fin L),
    (∀ t k, operatorSchmidtRank (ManyBody.cutOperator (X := fun _ ↦ Fin q) (interval L 0 k)
      (bondComplementWord Φ (I t))) ≤ D) →
    (∃ (ι : Type) (J : Finset ι) (A : ι → LeftBlockMatrix L q i) (B : ι → RightBlockMatrix L q i),
      ManyBody.cutOperator (X := fun _ ↦ Fin q) (interval L 0 i) (sampledProjector Φ E₀ I) =
          ∑ t ∈ J, A t ⊗ₖ B t ∧
        ∀ t ∈ J, A t ∈ o (LinearAlgebraQuery.sampledFactors L i Φ E₀ ℓ m D I)) ∧
    (o (LinearAlgebraQuery.sampledFactors L i Φ E₀ ℓ m D I)).card ≤ ℓ * D ∧
    (i ≤ L → ∀ A ∈ o (LinearAlgebraQuery.sampledFactors L i Φ E₀ ℓ m D I), ∀ k, k < i →
      operatorSchmidtRank (ManyBody.cutOperator (X := fun _ ↦ Fin q) (interval i 0 k)
        (A.submatrix leftConfigOfFin leftConfigOfFin)) ≤ D)
  applyFactor : ∀ (L i r b : ℕ) (A : LeftBlockMatrix L q i) (s : LeftBlockVector L q i),
    o (LinearAlgebraQuery.applyFactor L i r b A s) = toEuclideanLin A s
  energyMinimizer : ∀ (L b : ℕ) (H : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
    (S : Finset (EuclideanSpace ℂ (Fin L → Fin q))),
    Submodule.span ℂ (S : Set (EuclideanSpace ℂ (Fin L → Fin q))) ≠ ⊥ →
    o (LinearAlgebraQuery.energyMinimizer L b H S) ∈
        Submodule.span ℂ (S : Set (EuclideanSpace ℂ (Fin L → Fin q))) ∧
      ‖o (LinearAlgebraQuery.energyMinimizer L b H S)‖ = 1 ∧
      ∀ w ∈ Submodule.span ℂ (S : Set (EuclideanSpace ℂ (Fin L → Fin q))), ‖w‖ = 1 →
        (⟪o (LinearAlgebraQuery.energyMinimizer L b H S),
          toEuclideanLin H (o (LinearAlgebraQuery.energyMinimizer L b H S))⟫_ℂ).re ≤
          (⟪w, toEuclideanLin H w⟫_ℂ).re

/-- The honest oracle is valid. -/
theorem LinearAlgebraQuery.isValidOracle_honestOracle :
    IsValidOracle (honestOracle (q := q)) where
  extendSite _ _ _ _ _ := rfl
  boundaryNet_cover _ _ _ _ hη Y hY := exists_mem_traceNormNet hη Y hY
  boundaryNet_card hq _ _ _ _ hη := card_boundary_traceNormNet_le hq hη le_rfl
  feasible _ _ _ _ _ _ _ := rfl
  leadingVector _ _ _ _ HL m η := isAdmissibleLeadingVector_boundaryLeadingVector _ HL m η
  schmidtTrim _ _ _ _ _ _ := rfl
  gaussianFilterFactors_admissible _ i _ h h0 c Delta :=
    isAdmissibleFilterFactors_gaussianFilterFactors h h0 c Delta i
  gaussianFilterFactors_card _ _ hq h h0 h1 _ _ hc hDelta :=
    card_gaussianFilterFactors_le hq h h0 h1 hc hDelta
  gaussianFilterFactors_rank _ _ hq h h0 h1 _ _ hc hDelta hi _ hA k hki :=
    operatorSchmidtRank_of_mem_gaussianFilterFactors hq h h0 h1 hc hDelta hi hA k hki
  sampledFactors _ i h E₀ _ _ _ I hrank :=
    ⟨isAdmissibleSampledFactors_sampledFactors h E₀ I i,
      card_sampledFactors_le h E₀ I i fun t ↦ hrank t i,
      fun hi _ hA k hki ↦ operatorSchmidtRank_of_mem_sampledFactors hi h E₀ I hrank hA k hki⟩
  applyFactor _ _ _ _ _ _ := rfl
  energyMinimizer _ _ H S hU := energyMinimizer_spec H S hU

/-! ## Nets and solver extracted from an oracle -/

/-- The nets of a valid oracle at the cut after `k` sites. -/
noncomputable def oracleNets (o : {ι : Type} → LinearAlgebraQuery q ι → ι) (L k : ℕ) (η : ℝ)
    (m : ℕ) : Finset (Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ) :=
  o (LinearAlgebraQuery.boundaryNet L k m η)

/-- The leading-vector assignments of a valid oracle for the family `S`. -/
noncomputable def oracleSolver (o : {ι : Type} → LinearAlgebraQuery q ι → ι) (L k b : ℕ)
    (S : Finset (LeftBlockVector L q k))
    (HL : Matrix (CutLeft L q k × CutSite L q k) (CutLeft L q k × CutSite L q k) ℂ) (η : ℝ)
    (m : ℕ) (X : Matrix (CutSite L q k × Fin m) (CutSite L q k × Fin m) ℂ) :
    EuclideanSpace ℂ ((CutLeft L q k × CutSite L q k) × Fin m) :=
  o (LinearAlgebraQuery.leadingVector L k b S HL m η X)

variable {o : {ι : Type} → LinearAlgebraQuery q ι → ι}

/-- The nets of a valid oracle are admissible. -/
theorem isAdmissibleNet_oracleNets (hv : IsValidOracle o) {L k : ℕ} (hL : 0 < L)
    (h : ChainInteraction L q 1) {Δ : ℝ} (hΔ : 0 < Δ) :
    h.IsAdmissibleNet Δ (oracleNets o L k ((Δ / 169) ^ 2 / (2 * L))) := by
  intro m _ Y hY
  have hη : 0 < (Δ / 169) ^ 2 / (2 * L) :=
    div_pos (sq_pos_of_pos (div_pos hΔ (by norm_num))) (by positivity)
  exact hv.boundaryNet_cover L k m _ hη Y hY

/-- The solver of a valid oracle is admissible. -/
theorem isAdmissibleSolver_oracleSolver (hv : IsValidOracle o) {L k : ℕ}
    (h : ChainInteraction L q 1) (hq : 2 ≤ q) (Δ : ℝ) (b : ℕ)
    (S : Finset (LeftBlockVector L q k)) :
    haveI : NeZero q := ⟨by omega⟩
    h.IsAdmissibleSolver hq Δ S (oracleSolver o L k b S (leftCutOperator k (h.partialHamiltonian
        (Finset.univ.filter fun X : ChainSupport L 1 ↦ X.val ⊆ interval L 0 k)))
      ((Δ / 169) ^ 2 / (2 * L))) :=
  fun m ↦ hv.leadingVector L k b S _ m _

/-- The nets of a valid oracle have the standard point bound. -/
theorem card_oracleNets_le (hv : IsValidOracle o) {L k : ℕ} (hL : 0 < L) (hq : 2 ≤ q)
    {Δ : ℝ} (hΔ : 0 < Δ) :
    ∀ m ≤ constantCutBond q 1 1 Δ ((Δ / 169) ^ 2),
      (oracleNets o L k ((Δ / 169) ^ 2 / (2 * L)) m).card ≤
        (2 * ⌈((q * constantCutBond q 1 1 Δ ((Δ / 169) ^ 2) : ℕ) : ℝ) ^ 2 /
          ((Δ / 169) ^ 2 / (2 * L))⌉₊ + 1) ^
          (2 * (q * constantCutBond q 1 1 Δ ((Δ / 169) ^ 2)) ^ 2) := by
  intro m hm
  have hη : 0 < (Δ / 169) ^ 2 / (2 * L) :=
    div_pos (sq_pos_of_pos (div_pos hΔ (by norm_num))) (by positivity)
  exact (hv.boundaryNet_card (by omega) L k m _ hη).trans (netPointBound_mono hm hη.le)

end TNLean.MPS.AreaLaw
