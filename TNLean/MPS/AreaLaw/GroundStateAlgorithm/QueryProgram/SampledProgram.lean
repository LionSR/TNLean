/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.AreaLaw.GroundStateAlgorithm.QueryProgram.GroundStateProgram
import TNLean.MPS.AreaLaw.GroundStateAlgorithm.SampledSuccessiveConstruction
import QICLean.ManyBody.Hamiltonian.GroundSpace

/-!
# The sampled ground-state program and its success probability

The algorithm of Landau, Vazirani and Vidick, as printed, reduces the error with the sampled
approximate ground-state projector `K = C^m ℓ⁻¹ ∑_t P_{I_t}` of Definition `d:sagsp`, whose
words `I_1, …, I_ℓ` are drawn uniformly at random, with the ground energy `ε₀` as an input.
This module writes that route as a program over the linear-algebra queries, with one family
of sampled words per cut as an input of the program, and proves the success probability and
bond-boundedness of Theorem 1 for every valid oracle (`IsValidOracle`), specializing to the
honest oracle via `isValidOracle_honestOracle`: with probability at least `1 - 1/(2 n²)`
over the words, the output is a unit matrix product state with overlap at least
`1 - 8 n δ / Δ` with the ground state, where `δ` is the viability precision of the sweep.

The randomness is handled by conditioning: the program is deterministic in the words, the
event that every family of words is good has the stated probability (a union bound over the
cuts of the per-cut bound of Corollary `c:agsp`), and on that event the sweep is viable at
every cut under every valid oracle. The probabilistic interpretation of a sampling query is
therefore the law of the program's input, not a new kind of query.

**Scope restriction (ground-energy ratio):** the polynomial size and bond budgets of the
sampled route hold for `ε₀ / Δ ≤ B`, as recorded in
`docs/paper-gaps/lvv13_runtime_ground_energy.tex`; the cost model is recorded in
`docs/paper-gaps/lvv13_cost_model.tex`.

**Local fix (trimming and normalization):** `sampledSweepStep` trims bonds with the quadratic
radius `bondTrimmingRadius` documented at
<https://sirui-lu.com/QICLean/paper-gaps/lvv13_trimming_radius.pdf>, and the sampled
error-reduction step uses the corrected direct estimate against the ground projection
recorded in `docs/paper-gaps/lvv13_error_reduction_witness_norm.tex`.

**Scope restriction (quantitative constants):** the size and final bond budgets use
`lvvSizeTrimmingCoefficient` and `lvvSizeTrimmingDegree`, built from the library constant-cut
bond and corrected net exponent recorded in `docs/paper-gaps/lvv13_constant_bond.tex`, not the
printed quantitative bounds.

Source: LVV13, arXiv:1307.5143v1, `algo53.tex`, lines 213--216 (Theorem 1), 611
(`d:sagsp`), 626--649 (`c:agsp`), 652--678 (the induction and the success probability).
-/

open ManyBody (ChainSupport interval IsGapped groundSpace)

open Matrix Cslib MeasureTheory
open scoped InnerProductSpace ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker

namespace TNLean.MPS.AreaLaw

variable {L q : ℕ}

/-! ## Precision monotonicity -/

/-- A viable family is viable at every larger precision. -/
theorem IsViable.mono {Γ : EuclideanSpace ℂ (Fin L → Fin q)} {δ δ' : ℝ} {i : ℕ}
    {S : Set (LeftBlockVector L q i)} (h : IsViable Γ δ S) (hδ : δ ≤ δ') : IsViable Γ δ' S := by
  obtain ⟨φ, hφ, hover, hsupp⟩ := h
  exact ⟨φ, hφ, by linarith, hsupp⟩

/-! ## The sampling parameters -/

/-- The power `m = ⌈((n - ε₀)/Δ) log(8/δ)⌉` of the approximate projector at precision
`δ / 8`. LVV13, `algo53.tex`, lines 584--588. -/
noncomputable def sampledPower (L : ℕ) (E₀ Δ δ : ℝ) : ℕ :=
  ⌈((L - E₀) / Δ) * Real.log (1 / (δ / 8))⌉₊

/-- The number of sampled words at precision `δ / 8`. LVV13, `algo53.tex`, Corollary
`c:agsp`, lines 626--649. -/
noncomputable def sampledWordCount (q L : ℕ) (E₀ Δ δ : ℝ) : ℕ :=
  sampledProjectorWordCount q L E₀ (δ / 8) (sampledPower L E₀ Δ δ)

instance (q L : ℕ) (E₀ Δ δ : ℝ) : NeZero (sampledWordCount q L E₀ Δ δ) :=
  inferInstanceAs (NeZero (sampledProjectorWordCount q L E₀ (δ / 8) (sampledPower L E₀ Δ δ)))

/-- The letter-multiplicity bound of the sampled words. -/
noncomputable def sampledLetterBound (q L : ℕ) (E₀ Δ δ : ℝ) : ℕ :=
  sampledProjectorLetterBound L (sampledWordCount q L E₀ Δ δ) (sampledPower L E₀ Δ δ)

/-- The rank bound `q^{2κ}` of every word at every cut. -/
noncomputable def sampledRankBound (q L : ℕ) (E₀ Δ δ : ℝ) : ℕ :=
  q ^ (2 * sampledLetterBound q L E₀ Δ δ)

/-- **Good words**: the sampled projector of the words is within `η` of the power projector
and every letter occurs at most `κ` times in every word. This is the event of Corollary
`c:agsp`. LVV13, `algo53.tex`, lines 626--649. -/
def GoodWords (Φ : ManyBody.BondInteraction L q) (E₀ : ℝ)
    (m : ℕ) (η : ℝ) (κ : ℕ) {ℓ : ℕ} (I : Fin ℓ → Fin m → Fin L) : Prop :=
  ‖sampledProjector Φ E₀ I - powerProjector Φ.hamiltonian L E₀ m‖ < η ∧
    ∀ k j, letterCount (I k) j ≤ κ

/-- The words are good with probability at least `1 - 1/(2 n³)`. LVV13, `algo53.tex`,
Corollary `c:agsp`, lines 626--649, with the explicit constants of the formalization. -/
theorem measureReal_goodWords_ge [NeZero L]
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, (Φ.term i).PosSemidef) (h1 : ∀ i, Φ.term i ≤ 1)
    {E₀ Δ : ℝ} {Γ : EuclideanSpace ℂ (Fin L → Fin q)}
    (hΩ : ‖Γ‖ = 1) (hgap : IsGapped Φ.hamiltonian E₀ Δ)
    (hspan : groundSpace Φ.hamiltonian E₀ = Submodule.span ℂ {Γ}) (hΔ : 0 < Δ) {δ : ℝ}
    (hδ : 0 < δ) :
    1 - 1 / (2 * (L : ℝ) ^ 3) ≤
      (sampleMeasure (sampledWordCount q L E₀ Δ δ) (sampledPower L E₀ Δ δ) L).real
        {I | GoodWords Φ E₀ (sampledPower L E₀ Δ δ) (δ / 8) (sampledLetterBound q L E₀ Δ δ) I} :=
  one_sub_le_measureReal_sampledProjector Φ h0 h1 hΩ hgap hspan hΔ (sampledPower L E₀ Δ δ)
    (by positivity) (ℓ := sampledWordCount q L E₀ Δ δ) (κ := sampledLetterBound q L E₀ Δ δ)
    ((Nat.le_ceil _).trans (by simp [sampledWordCount, sampledProjectorWordCount]))
    (Nat.le_ceil _)

/-! ## The sampled step and sweep -/

/-- **One step of the sampled sweep.** Extend, size-trim, bond-trim at the corrected radius,
and apply the sampled factors of the words `I` at the cut after `i + 1` sites. LVV13,
`algo53.tex`, algorithm steps 1--4, lines 379--592. -/
noncomputable def sampledSweepStep (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q)
    (E₀ Δ : ℝ) {ℓ m : ℕ}
    (I : Fin ℓ → Fin m → Fin L) {i : ℕ} (hi : i + 1 ≤ L) (S : Finset (LeftBlockVector L q i)) :
    Finset (LeftBlockVector L q (i + 1)) :=
  successiveStep hi (bondTrimmingRadius L (lvvReferenceBond q Δ L))
    (sampledFactors Φ E₀ I (i + 1)) id
    ((ManyBody.BondInteraction.toChainInteraction Φ).sizeTrimmingSelection hq Δ
      (AreaLaw.extend (i + 1) S))

/-- **The sampled sweep** with the words `I i` at the step from cut `i` to cut `i + 1`.
LVV13, `algo53.tex`, lines 652--668. -/
noncomputable def sampledSweep (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ j, (Φ.term j).PosSemidef) (h1 : ∀ j, Φ.term j ≤ 1) (E₀ Δ : ℝ) {ℓ m : ℕ}
    (I : Fin L → Fin ℓ → Fin m → Fin L) : (i : ℕ) → Finset (LeftBlockVector L q i)
  | 0 => {emptyLeftVector L q}
  | i + 1 =>
    if hi : i + 1 ≤ L then
      sampledSweepStep hq Φ E₀ Δ (I ⟨i, by omega⟩) hi (sampledSweep hq Φ h0 h1 E₀ Δ I i)
    else ∅

theorem sampledSweep_succ (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ j, (Φ.term j).PosSemidef) (h1 : ∀ j, Φ.term j ≤ 1) (E₀ Δ : ℝ) {ℓ m : ℕ}
    (I : Fin L → Fin ℓ → Fin m → Fin L) {i : ℕ} (hi : i + 1 ≤ L) :
    sampledSweep hq Φ h0 h1 E₀ Δ I (i + 1) =
      sampledSweepStep hq Φ E₀ Δ (I ⟨i, by omega⟩) hi
        (sampledSweep hq Φ h0 h1 E₀ Δ I i) := by
  simp only [sampledSweep, hi, ↓reduceDIte]

/-! ## The programs -/

open LinearAlgebraQuery

variable {o : {ι : Type} → LinearAlgebraQuery q ι → ι}

/-- **One step of the sampled sweep as a program**, with the sampled factors of the words
`I` obtained by one query, the bond budget `b` and rank budget `D` declared for incoming
vectors and factors, and the span bond budget `|S₁| max(1, b)` declared for bond trimming
after size trimming. -/
noncomputable def sampledSweepStepProgram (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q)
    (E₀ Δ : ℝ) {ℓ m : ℕ}
    (I : Fin ℓ → Fin m → Fin L) (b D : ℕ) {i : ℕ} (hi : i + 1 ≤ L)
    (S : Finset (LeftBlockVector L q i)) : LVVProgram q (Finset (LeftBlockVector L q (i + 1))) :=
  let r := bondTrimmingRadius L (lvvReferenceBond q Δ L)
  do
    let S₁ ← extensionProgram L (i + 1) b S
    let S₂ ← sizeTrimmingProgram L (i + 1) b
      (ManyBody.BondInteraction.toChainInteraction Φ) hq Δ S₁
    let S₃ ← bondTrimmingProgram L (i + 1) hi (S₁.card * max 1 b) r S₂
    let F ← FreeM.lift (LinearAlgebraQuery.sampledFactors L (i + 1) Φ E₀ ℓ m D I)
    errorReductionProgram L (i + 1) D (max 1 r) F S₃

/-- Under a valid oracle, one sampled step is the step with the oracle's sampled factors
applied to the selection of the oracle's nets and solver. -/
theorem eval_sampledSweepStepProgram_of_valid (hv : IsValidOracle o) (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q)
    (E₀ Δ : ℝ) {ℓ m : ℕ}
    (I : Fin ℓ → Fin m → Fin L) (b D : ℕ) {i : ℕ} (hi : i + 1 ≤ L)
    (S : Finset (LeftBlockVector L q i)) :
    FreeM.eval o (sampledSweepStepProgram hq Φ E₀ Δ I b D hi S) =
      haveI : NeZero q := ⟨by omega⟩
      successiveStep hi (bondTrimmingRadius L (lvvReferenceBond q Δ L))
        (o (LinearAlgebraQuery.sampledFactors L (i + 1) Φ E₀ ℓ m D I)) id
        ((ManyBody.BondInteraction.toChainInteraction Φ).sizeTrimmingSelectionWith hq Δ
          (AreaLaw.extend (i + 1) S) (oracleNets o L (i + 1) ((Δ / 169) ^ 2 / (2 * L)))
          (oracleSolver o L (i + 1) b (AreaLaw.extend (i + 1) S)
            (leftCutOperator (i + 1)
              ((ManyBody.BondInteraction.toChainInteraction Φ).partialHamiltonian
                (Finset.univ.filter fun X : ChainSupport L 1 ↦ X.val ⊆ interval L 0 (i + 1))))
            ((Δ / 169) ^ 2 / (2 * L)))) := by
  simp only [sampledSweepStepProgram, FreeM.eval_bind, FreeM.eval_lift,
    eval_extensionProgram_of_valid hv, eval_sizeTrimmingProgram_of_valid hv,
    eval_bondTrimmingProgram_of_valid hv, eval_errorReductionProgram_of_valid hv, successiveStep]

/-- With the honest oracle, one step of the program computes one step of the sampled
sweep. -/
theorem eval_sampledSweepStepProgram (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q)
    (E₀ Δ : ℝ) {ℓ m : ℕ}
    (I : Fin ℓ → Fin m → Fin L) (b D : ℕ) {i : ℕ} (hi : i + 1 ≤ L)
    (S : Finset (LeftBlockVector L q i)) :
    FreeM.eval honestOracle (sampledSweepStepProgram hq Φ E₀ Δ I b D hi S) =
      sampledSweepStep hq Φ E₀ Δ I hi S :=
  eval_sampledSweepStepProgram_of_valid isValidOracle_honestOracle hq Φ E₀ Δ I b D hi S

/-- **The sampled sweep as a program.** -/
noncomputable def sampledSweepProgram (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ j, (Φ.term j).PosSemidef) (h1 : ∀ j, Φ.term j ≤ 1) (E₀ Δ : ℝ) {ℓ m : ℕ}
    (I : Fin L → Fin ℓ → Fin m → Fin L) (b D : ℕ) :
    (i : ℕ) → LVVProgram q (Finset (LeftBlockVector L q i))
  | 0 => pure {emptyLeftVector L q}
  | i + 1 =>
    if hi : i + 1 ≤ L then do
      let S ← sampledSweepProgram hq Φ h0 h1 E₀ Δ I b D i
      sampledSweepStepProgram hq Φ E₀ Δ (I ⟨i, by omega⟩) b D hi S
    else pure ∅

/-- With the honest oracle, the program computes the sampled sweep at every cut. -/
theorem eval_sampledSweepProgram (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ j, (Φ.term j).PosSemidef) (h1 : ∀ j, Φ.term j ≤ 1) (E₀ Δ : ℝ) {ℓ m : ℕ}
    (I : Fin L → Fin ℓ → Fin m → Fin L) (b D : ℕ) (i : ℕ) :
    FreeM.eval honestOracle (sampledSweepProgram hq Φ h0 h1 E₀ Δ I b D i) =
      sampledSweep hq Φ h0 h1 E₀ Δ I i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    by_cases hi : i + 1 ≤ L
    · simp only [sampledSweepProgram, hi, ↓reduceDIte, FreeM.eval_bind, ih,
        eval_sampledSweepStepProgram, sampledSweep_succ hq Φ h0 h1 E₀ Δ I hi]
    · simp only [sampledSweepProgram, hi, ↓reduceDIte, FreeM.eval_pure, sampledSweep]

/-- **The sampled ground-state program**: sweep the chain with the words `I` and return the
solution of the final convex program over the final family. LVV13, `algo53.tex`, lines
652--678. -/
noncomputable def sampledGroundStateProgram (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ j, (Φ.term j).PosSemidef) (h1 : ∀ j, Φ.term j ≤ 1) (E₀ Δ : ℝ) {ℓ m : ℕ}
    (I : Fin L → Fin ℓ → Fin m → Fin L) (b D : ℕ) :
    LVVProgram q (EuclideanSpace ℂ (Fin L → Fin q)) :=
  open Classical in do
    let S ← sampledSweepProgram hq Φ h0 h1 E₀ Δ I b D L
    FreeM.lift (LinearAlgebraQuery.energyMinimizer L b Φ.hamiltonian
      (S.image fun w ↦ (fullLeftEquiv L q).symm w))

theorem eval_sampledGroundStateProgram (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ j, (Φ.term j).PosSemidef) (h1 : ∀ j, Φ.term j ≤ 1) (E₀ Δ : ℝ) {ℓ m : ℕ}
    (I : Fin L → Fin ℓ → Fin m → Fin L) (b D : ℕ) :
    FreeM.eval honestOracle (sampledGroundStateProgram hq Φ h0 h1 E₀ Δ I b D) =
      open Classical in
      energyMinimizer Φ.hamiltonian
        ((sampledSweep hq Φ h0 h1 E₀ Δ I L).image fun w ↦ (fullLeftEquiv L q).symm w) := by
  simp only [sampledGroundStateProgram, FreeM.eval_bind, FreeM.eval_lift,
    eval_sampledSweepProgram, honestOracle_energyMinimizer]

/-! ## Correctness on good words under every valid oracle -/

/-- **The sampled error-reduction step with any admissible factors.** For a family `F` of
left factors containing a cut decomposition of the sampled projector, with at most `ℓ D`
members of rank at most `D` at the internal cuts, a half-viable family is taken to a
`4 η`-viable family when the sampled projector is within `η < 1/2` of the ground projection.
LVV13, `algo53.tex`, Claim `c:errorreduction`, lines 584--592. -/
theorem isViableMPS_errorReductionSet_of_admissible_sampled {i : ℕ} (hi : i ≤ L)
    (Φ : ManyBody.BondInteraction L q) (E₀ : ℝ) {ℓ m : ℕ}
    (I : Fin ℓ → Fin m → Fin L) {D : ℕ} {F : Finset (LeftBlockMatrix L q i)}
    (hdec : ∃ (ι : Type) (J : Finset ι) (A : ι → LeftBlockMatrix L q i)
      (B : ι → RightBlockMatrix L q i),
      ManyBody.cutOperator (X := fun _ ↦ Fin q) (interval L 0 i) (sampledProjector Φ E₀ I) =
          ∑ t ∈ J, A t ⊗ₖ B t ∧ ∀ t ∈ J, A t ∈ F)
    (hcard : F.card ≤ ℓ * D)
    (hrank : ∀ A ∈ F, ∀ k, k < i → operatorSchmidtRank
      (ManyBody.cutOperator (X := fun _ ↦ Fin q) (interval i 0 k)
        (A.submatrix leftConfigOfFin leftConfigOfFin)) ≤ D)
    {Γ : EuclideanSpace ℂ (Fin L → Fin q)} (hΓ : ‖Γ‖ = 1) {s b : ℕ}
    {S : Finset (LeftBlockVector L q i)} (hS : IsViableMPS Γ s b (1 / 2) S) {η : ℝ}
    (hKP : ‖sampledProjector Φ E₀ I - vecMulVec (WithLp.ofLp Γ) (star (WithLp.ofLp Γ))‖ ≤ η)
    (hη : η < 1 / 2) :
    IsViableMPS Γ (ℓ * D * s) (D * max 1 b) (4 * η) (errorReductionSet F id S) := by
  classical
  obtain ⟨ι, J, A, B, hdecomp, hAF⟩ := hdec
  have hout := hS.errorReduction_of_norm_sub_groundProjection_le hi hΓ hdecomp
    (fun t ht k _ hki ↦ hrank (A t) (hAF t ht) k hki) hKP hη
  refine ⟨?_, ?_, ?_⟩
  · exact (card_errorReductionSet_le F id S).trans (Nat.mul_le_mul hcard hS.1)
  · exact fun v hv ↦ isLeftOpenMPS_of_mem_errorReductionSet hi
      (fun _ hA k _ hki ↦ hrank _ hA k hki) (fun _ hu ↦ hS.2.1 _ hu) hv
  · obtain ⟨v, hv1, hvΓ, hvS⟩ := hout.2.2
    refine ⟨v, hv1, hvΓ, ?_⟩
    have hsubset : (errorReductionSet J A S : Set (LeftBlockVector L q i)) ⊆
        errorReductionSet F id S := by
      intro w hw
      obtain ⟨k, hk, t, ht, rfl⟩ := Finset.mem_image₂.mp hw
      exact Finset.mem_image₂.mpr ⟨_, hAF k hk, t, ht, rfl⟩
    intro z
    exact Submodule.span_mono hsubset (hvS z)

/-- **One sampled step preserves viability on good words under every valid oracle**, with
the explicit size and bond bounds of the honest step. -/
theorem sampledSweepStepProgram_spec_of_valid (hv : IsValidOracle o) (hL : 0 < L) (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ j, (Φ.term j).PosSemidef) (h1 : ∀ j, Φ.term j ≤ 1) {E₀ Δ : ℝ} (hΔ : 0 < Δ)
    {Γ : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Γ‖ = 1) (hgap : IsGapped Φ.hamiltonian E₀ Δ)
    (hspan : groundSpace Φ.hamiltonian E₀ = Submodule.span ℂ {Γ})
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hδc : δ ≤ (Δ / 169) ^ 2 / L) {ℓ m κ : ℕ}
    (I : Fin ℓ → Fin m → Fin L) (hm : ((L - E₀) / Δ) * Real.log (1 / (δ / 8)) ≤ m)
    (hgood : GoodWords Φ E₀ m (δ / 8) κ I) (b : ℕ) {i : ℕ} (hi : i + 1 ≤ L)
    (S : Finset (LeftBlockVector L q i)) (hS : IsViable Γ δ (S : Set (LeftBlockVector L q i))) :
    IsViableMPS Γ (ℓ * q ^ (2 * κ) *
        (lvvSizeTrimmingCoefficient q Δ * L ^ lvvSizeTrimmingDegree q Δ))
      (q ^ (2 * κ) * max 1 (bondTrimmingRadius L (lvvReferenceBond q Δ L))) δ
      (FreeM.eval o (sampledSweepStepProgram hq Φ E₀ Δ I b (q ^ (2 * κ)) hi S)) := by
  classical
  let : NeZero q := ⟨by omega⟩
  rw [eval_sampledSweepStepProgram_of_valid hv hq Φ E₀ Δ I b (q ^ (2 * κ)) hi S]
  have hT := isViableMPS_bondTrimSet_sizeTrimmingProgram_of_valid hv hL hq Φ
    (fun j ↦ (h0 j).nonneg) h1 hΔ hΩ hgap hspan hi b S (hS.mono hδc)
  have hrank : ∀ t k, operatorSchmidtRank (ManyBody.cutOperator (X := fun _ ↦ Fin q)
      (interval L 0 k) (bondComplementWord Φ (I t))) ≤ q ^ (2 * κ) := fun t k ↦
    operatorSchmidtRank_cutOperator_bondComplementWord_le_all (by omega) Φ (I t)
      (hgood.2 t) k
  obtain ⟨hdec, hcardF, hrankF⟩ := hv.sampledFactors L (i + 1) Φ E₀ ℓ m (q ^ (2 * κ)) I hrank
  have hKP : ‖sampledProjector Φ E₀ I - vecMulVec (WithLp.ofLp Γ) (star (WithLp.ofLp Γ))‖ ≤
      δ / 4 := by
    calc
      _ ≤ ‖sampledProjector Φ E₀ I - powerProjector Φ.hamiltonian L E₀ m‖ +
          ‖powerProjector Φ.hamiltonian L E₀ m -
            vecMulVec (WithLp.ofLp Γ) (star (WithLp.ofLp Γ))‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ δ / 8 + δ / 8 := add_le_add hgood.1.le
          (norm_powerProjector_sub_le hL Φ h0 h1 hΩ hgap hspan hΔ (by positivity) m hm)
      _ = δ / 4 := by ring
  have hout := isViableMPS_errorReductionSet_of_admissible_sampled hi Φ E₀ I hdec hcardF
    (hrankF hi) hΩ hT hKP (by linarith)
  have hδeq : 4 * (δ / 4) = δ := by ring
  rw [hδeq] at hout
  exact hout

/-- **One sampled step preserves viability on good words**, with explicit size and bond
bounds: for words good at precision `δ / 8` with letter bound `κ`, a `δ`-viable family is
taken to a `δ`-viable family of at most `ℓ q^{2κ} C L^p` members of bond dimension at most
`q^{2κ} max(1, m_L)`. LVV13, `algo53.tex`, Claims `c:ext`, `c:2`, `c:trim` and
`c:errorreduction`, lines 379--592. -/
theorem isViableMPS_sampledSweepStep (hL : 0 < L) (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ j, (Φ.term j).PosSemidef) (h1 : ∀ j, Φ.term j ≤ 1) {E₀ Δ : ℝ} (hΔ : 0 < Δ)
    {Γ : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Γ‖ = 1) (hgap : IsGapped Φ.hamiltonian E₀ Δ)
    (hspan : groundSpace Φ.hamiltonian E₀ = Submodule.span ℂ {Γ})
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hδc : δ ≤ (Δ / 169) ^ 2 / L) {ℓ m κ : ℕ}
    (I : Fin ℓ → Fin m → Fin L) (hm : ((L - E₀) / Δ) * Real.log (1 / (δ / 8)) ≤ m)
    (hgood : GoodWords Φ E₀ m (δ / 8) κ I) {i : ℕ} (hi : i + 1 ≤ L)
    (S : Finset (LeftBlockVector L q i)) (hS : IsViable Γ δ (S : Set (LeftBlockVector L q i))) :
    IsViableMPS Γ (ℓ * q ^ (2 * κ) *
        (lvvSizeTrimmingCoefficient q Δ * L ^ lvvSizeTrimmingDegree q Δ))
      (q ^ (2 * κ) * max 1 (bondTrimmingRadius L (lvvReferenceBond q Δ L))) δ
      (sampledSweepStep hq Φ E₀ Δ I hi S) := by
  rw [← eval_sampledSweepStepProgram hq Φ E₀ Δ I 0 (q ^ (2 * κ)) hi S]
  exact sampledSweepStepProgram_spec_of_valid isValidOracle_honestOracle hL hq Φ h0 h1 hΔ hΩ hgap
    hspan hδ0 hδ1 hδc I hm hgood 0 hi S hS

/-- **The sampled sweep program on good words under every valid oracle** is viable at every
cut, with the uniform size and bond bounds at every positive cut. -/
theorem sampledSweepProgram_spec_of_valid (hv : IsValidOracle o) (hL : 0 < L) (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ j, (Φ.term j).PosSemidef) (h1 : ∀ j, Φ.term j ≤ 1) {E₀ Δ : ℝ} (hΔ : 0 < Δ)
    {Γ : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Γ‖ = 1) (hgap : IsGapped Φ.hamiltonian E₀ Δ)
    (hspan : groundSpace Φ.hamiltonian E₀ = Submodule.span ℂ {Γ})
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hδc : δ ≤ (Δ / 169) ^ 2 / L) {ℓ m κ : ℕ}
    (I : Fin L → Fin ℓ → Fin m → Fin L) (hm : ((L - E₀) / Δ) * Real.log (1 / (δ / 8)) ≤ m)
    (hgood : ∀ i, GoodWords Φ E₀ m (δ / 8) κ (I i)) (b : ℕ) (i : ℕ) (hi : i ≤ L) :
    let S := FreeM.eval o (sampledSweepProgram hq Φ h0 h1 E₀ Δ I b (q ^ (2 * κ)) i)
    S.card ≤ (if i = 0 then 1 else ℓ * q ^ (2 * κ) *
        (lvvSizeTrimmingCoefficient q Δ * L ^ lvvSizeTrimmingDegree q Δ)) ∧
      (∀ v ∈ S, IsLeftOpenMPS
        (if i = 0 then 1 else q ^ (2 * κ) * max 1 (bondTrimmingRadius L (lvvReferenceBond q Δ L)))
        v) ∧
      IsViable Γ δ (S : Set (LeftBlockVector L q i)) := by
  intro S
  induction i with
  | zero =>
    obtain ⟨hcard, hmps, hviable⟩ := isViableMPS_emptyLeftVector (L := L) (q := q) hΩ
    exact ⟨by simp [S, sampledSweepProgram], by simpa [S, sampledSweepProgram] using hmps,
      by simpa [S, sampledSweepProgram] using hviable.mono hδ0.le⟩
  | succ i ih =>
    obtain ⟨-, -, hviable⟩ := ih (by omega)
    simp only [S, sampledSweepProgram, hi, ↓reduceDIte, FreeM.eval_bind, Nat.succ_ne_zero,
      ↓reduceIte]
    exact sampledSweepStepProgram_spec_of_valid hv hL hq Φ h0 h1 hΔ hΩ hgap hspan hδ0 hδ1 hδc _
      hm (hgood ⟨i, by omega⟩) b hi _ hviable

/-- **The sampled sweep on good words** is viable at every cut, with the uniform size and
bond bounds at every positive cut. LVV13, `algo53.tex`, lines 652--668. -/
theorem sampledSweep_spec (hL : 0 < L) (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ j, (Φ.term j).PosSemidef) (h1 : ∀ j, Φ.term j ≤ 1) {E₀ Δ : ℝ} (hΔ : 0 < Δ)
    {Γ : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Γ‖ = 1) (hgap : IsGapped Φ.hamiltonian E₀ Δ)
    (hspan : groundSpace Φ.hamiltonian E₀ = Submodule.span ℂ {Γ})
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hδc : δ ≤ (Δ / 169) ^ 2 / L) {ℓ m κ : ℕ}
    (I : Fin L → Fin ℓ → Fin m → Fin L) (hm : ((L - E₀) / Δ) * Real.log (1 / (δ / 8)) ≤ m)
    (hgood : ∀ i, GoodWords Φ E₀ m (δ / 8) κ (I i)) (i : ℕ) (hi : i ≤ L) :
    (sampledSweep hq Φ h0 h1 E₀ Δ I i).card ≤
        (if i = 0 then 1 else ℓ * q ^ (2 * κ) *
          (lvvSizeTrimmingCoefficient q Δ * L ^ lvvSizeTrimmingDegree q Δ)) ∧
      (∀ v ∈ sampledSweep hq Φ h0 h1 E₀ Δ I i, IsLeftOpenMPS
        (if i = 0 then 1 else q ^ (2 * κ) * max 1 (bondTrimmingRadius L (lvvReferenceBond q Δ L)))
        v) ∧
      IsViable Γ δ (sampledSweep hq Φ h0 h1 E₀ Δ I i : Set (LeftBlockVector L q i)) := by
  simpa only [eval_sampledSweepProgram] using
    sampledSweepProgram_spec_of_valid isValidOracle_honestOracle hL hq Φ h0 h1 hΔ hΩ hgap hspan
      hδ0 hδ1 hδc I hm hgood 0 i hi

/-- **On good words the sampled program finds the ground state under every valid oracle.** -/
theorem sampledGroundStateProgram_spec_of_valid (hv : IsValidOracle o) (hL : 0 < L)
    (hq : 2 ≤ q) (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ j, (Φ.term j).PosSemidef) (h1 : ∀ j, Φ.term j ≤ 1) {E₀ Δ : ℝ} (hΔ : 0 < Δ)
    {Γ : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Γ‖ = 1) (hgap : IsGapped Φ.hamiltonian E₀ Δ)
    (hspan : groundSpace Φ.hamiltonian E₀ = Submodule.span ℂ {Γ})
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hδc : δ ≤ (Δ / 169) ^ 2 / L) {ℓ m κ : ℕ}
    (I : Fin L → Fin ℓ → Fin m → Fin L) (hm : ((L - E₀) / Δ) * Real.log (1 / (δ / 8)) ≤ m)
    (hgood : ∀ i, GoodWords Φ E₀ m (δ / 8) κ (I i)) (b : ℕ) :
    let ψ := FreeM.eval o (sampledGroundStateProgram hq Φ h0 h1 E₀ Δ I b (q ^ (2 * κ)))
    ‖ψ‖ = 1 ∧ 1 - 8 * L * δ / Δ ≤ ‖⟪Γ, ψ⟫_ℂ‖ ∧
      IsOpenMPS L q ((ℓ * q ^ (2 * κ) *
          (lvvSizeTrimmingCoefficient q Δ * L ^ lvvSizeTrimmingDegree q Δ)) *
        max 1 (q ^ (2 * κ) * max 1 (bondTrimmingRadius L (lvvReferenceBond q Δ L))))
        (fun x ↦ ψ x) := by
  classical
  intro ψ
  set e := fullLeftEquiv L q with he
  set S := FreeM.eval o (sampledSweepProgram hq Φ h0 h1 E₀ Δ I b (q ^ (2 * κ)) L) with hSdef
  have hψ : ψ = o (LinearAlgebraQuery.energyMinimizer L b Φ.hamiltonian
      (S.image fun w ↦ e.symm w)) := by
    simp only [ψ, sampledGroundStateProgram, FreeM.eval_bind, FreeM.eval_lift]
    rfl
  obtain ⟨hcard, hmps, hviable⟩ :=
    sampledSweepProgram_spec_of_valid hv hL hq Φ h0 h1 hΔ hΩ hgap hspan hδ0 hδ1 hδc I hm hgood b
      L le_rfl
  simp only [show L ≠ 0 by omega, ↓reduceIte] at hcard hmps
  obtain ⟨v, hv', hvnorm, hover⟩ := hviable.exists_fullLeftVector
  have hover' : 1 - δ ≤ ‖⟪Γ, e.symm v⟫_ℂ‖ := by
    have : ⟪e.symm v, Γ⟫_ℂ = ⟪v, e Γ⟫_ℂ := by
      rw [← e.inner_map_map, e.apply_symm_apply]
    rw [← norm_inner_symm, this]
    exact hover
  rw [hψ]
  exact energyMinimizer_spec_of_valid hv le_rfl Φ (fun j ↦ (h0 j).nonneg) h1 hΔ E₀ Γ hΩ hgap hspan
    S hcard hmps hv' hvnorm hover' b

/-- **On good words the sampled program finds the ground state.** For every ground pair with
energy `E₀` and gap `Δ`, if every family of words is good at precision `δ / 8`, the output of
the program with the honest oracle is a unit vector with overlap at least `1 - 8 L δ / Δ`
with the ground state, and an open-boundary matrix product state of bond dimension at most
the size budget times the bond budget of the sampled sweep. LVV13, `algo53.tex`, lines
652--678. -/
theorem sampledGroundStateProgram_spec (hL : 0 < L) (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ j, (Φ.term j).PosSemidef) (h1 : ∀ j, Φ.term j ≤ 1) {E₀ Δ : ℝ} (hΔ : 0 < Δ)
    {Γ : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Γ‖ = 1) (hgap : IsGapped Φ.hamiltonian E₀ Δ)
    (hspan : groundSpace Φ.hamiltonian E₀ = Submodule.span ℂ {Γ})
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hδc : δ ≤ (Δ / 169) ^ 2 / L) {ℓ m κ : ℕ}
    (I : Fin L → Fin ℓ → Fin m → Fin L) (hm : ((L - E₀) / Δ) * Real.log (1 / (δ / 8)) ≤ m)
    (hgood : ∀ i, GoodWords Φ E₀ m (δ / 8) κ (I i)) (b D : ℕ) :
    let ψ := FreeM.eval honestOracle (sampledGroundStateProgram hq Φ h0 h1 E₀ Δ I b D)
    ‖ψ‖ = 1 ∧ 1 - 8 * L * δ / Δ ≤ ‖⟪Γ, ψ⟫_ℂ‖ ∧
      IsOpenMPS L q ((ℓ * q ^ (2 * κ) *
          (lvvSizeTrimmingCoefficient q Δ * L ^ lvvSizeTrimmingDegree q Δ)) *
        max 1 (q ^ (2 * κ) * max 1 (bondTrimmingRadius L (lvvReferenceBond q Δ L))))
        (fun x ↦ ψ x) := by
  dsimp only
  rw [eval_sampledGroundStateProgram, ← eval_sampledGroundStateProgram (D := q ^ (2 * κ))]
  exact sampledGroundStateProgram_spec_of_valid isValidOracle_honestOracle hL hq Φ h0 h1 hΔ hΩ hgap
    hspan hδ0 hδ1 hδc I hm hgood b

/-! ## The union bound over the cuts -/

/-- The law of one family of sampled words per cut. -/
noncomputable def stepWordsMeasure (L ℓ m : ℕ) : Measure (Fin L → Fin ℓ → Fin m → Fin L) :=
  Measure.pi fun _ ↦ sampleMeasure ℓ m L

instance (L ℓ m : ℕ) [NeZero L] : IsProbabilityMeasure (stepWordsMeasure L ℓ m) := by
  unfold stepWordsMeasure
  infer_instance

/-- **All families of words are good with probability at least `1 - 1/(2 n²)`**: the union
bound over the `n` cuts of the per-cut bound. LVV13, `algo53.tex`, lines 657 and 668. -/
theorem measureReal_forall_goodWords_ge [NeZero L]
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, (Φ.term i).PosSemidef) (h1 : ∀ i, Φ.term i ≤ 1)
    {E₀ Δ : ℝ} {Γ : EuclideanSpace ℂ (Fin L → Fin q)}
    (hΩ : ‖Γ‖ = 1) (hgap : IsGapped Φ.hamiltonian E₀ Δ)
    (hspan : groundSpace Φ.hamiltonian E₀ = Submodule.span ℂ {Γ}) (hΔ : 0 < Δ) {δ : ℝ}
    (hδ : 0 < δ) :
    1 - 1 / (2 * (L : ℝ) ^ 2) ≤
      (stepWordsMeasure L (sampledWordCount q L E₀ Δ δ) (sampledPower L E₀ Δ δ)).real
        {I | ∀ i, GoodWords Φ E₀ (sampledPower L E₀ Δ δ) (δ / 8)
          (sampledLetterBound q L E₀ Δ δ) (I i)} := by
  set ℓ := sampledWordCount q L E₀ Δ δ
  set m := sampledPower L E₀ Δ δ
  set κ := sampledLetterBound q L E₀ Δ δ
  set μ := stepWordsMeasure L ℓ m with hμ
  set G : Set (Fin ℓ → Fin m → Fin L) := {I | GoodWords Φ E₀ m (δ / 8) κ I} with hG
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_neZero L
  have huniv : (sampleMeasure ℓ m L).real Set.univ = 1 := by simp [measureReal_def]
  have hμuniv : μ.real Set.univ = 1 := by simp [measureReal_def]
  have hGbad : (sampleMeasure ℓ m L).real Gᶜ ≤ 1 / (2 * (L : ℝ) ^ 3) := by
    rw [measureReal_compl (MeasurableSet.of_discrete), huniv]
    have := measureReal_goodWords_ge Φ h0 h1 hΩ hgap hspan hΔ hδ
    linarith
  -- The complement of the event is the union over the cuts of the bad coordinates.
  have hcompl : {I : Fin L → Fin ℓ → Fin m → Fin L | ∀ i, GoodWords Φ E₀ m (δ / 8) κ (I i)}ᶜ =
      ⋃ i ∈ (Finset.univ : Finset (Fin L)), Function.eval i ⁻¹' Gᶜ := by
    ext I
    simp [G, GoodWords]
  have hmarg : ∀ i : Fin L, μ.real (Function.eval i ⁻¹' Gᶜ) =
      (sampleMeasure ℓ m L).real Gᶜ := by
    intro i
    simp only [measureReal_def, hμ, stepWordsMeasure]
    rw [(measurePreserving_eval (μ := fun _ : Fin L ↦ sampleMeasure ℓ m L) i).measure_preimage
      (MeasurableSet.of_discrete).nullMeasurableSet]
  have hbad : μ.real {I : Fin L → Fin ℓ → Fin m → Fin L |
      ∀ i, GoodWords Φ E₀ m (δ / 8) κ (I i)}ᶜ ≤ 1 / (2 * (L : ℝ) ^ 2) := by
    rw [hcompl]
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    calc
      ∑ i ∈ (Finset.univ : Finset (Fin L)), μ.real (Function.eval i ⁻¹' Gᶜ)
          ≤ ∑ _i ∈ (Finset.univ : Finset (Fin L)), 1 / (2 * (L : ℝ) ^ 3) :=
            Finset.sum_le_sum fun i _ ↦ (hmarg i).le.trans hGbad
      _ = L * (1 / (2 * (L : ℝ) ^ 3)) := by simp
      _ = 1 / (2 * (L : ℝ) ^ 2) := by field_simp
  rw [measureReal_compl (MeasurableSet.of_discrete), hμuniv] at hbad
  linarith

/-! ## The success probability of the sampled program -/

/-- **The sampled program succeeds with probability at least `1 - 1/(2 n²)` under every
valid oracle.** -/
theorem measureReal_sampledGroundStateProgram_success_of_valid [NeZero L]
    (hv : IsValidOracle o) (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ j, (Φ.term j).PosSemidef) (h1 : ∀ j, Φ.term j ≤ 1) {E₀ Δ : ℝ} (hΔ : 0 < Δ)
    {Γ : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Γ‖ = 1) (hgap : IsGapped Φ.hamiltonian E₀ Δ)
    (hspan : groundSpace Φ.hamiltonian E₀ = Submodule.span ℂ {Γ})
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hδc : δ ≤ (Δ / 169) ^ 2 / L) (b : ℕ) :
    1 - 1 / (2 * (L : ℝ) ^ 2) ≤
      (stepWordsMeasure L (sampledWordCount q L E₀ Δ δ) (sampledPower L E₀ Δ δ)).real
        {I | let ψ := FreeM.eval o (sampledGroundStateProgram hq Φ h0 h1 E₀ Δ I b
            (sampledRankBound q L E₀ Δ δ))
          ‖ψ‖ = 1 ∧ 1 - 8 * L * δ / Δ ≤ ‖⟪Γ, ψ⟫_ℂ‖ ∧
            IsOpenMPS L q ((sampledWordCount q L E₀ Δ δ * sampledRankBound q L E₀ Δ δ *
                (lvvSizeTrimmingCoefficient q Δ * L ^ lvvSizeTrimmingDegree q Δ)) *
              max 1 (sampledRankBound q L E₀ Δ δ *
                max 1 (bondTrimmingRadius L (lvvReferenceBond q Δ L))))
              (fun x ↦ ψ x)} := by
  refine (measureReal_forall_goodWords_ge Φ h0 h1 hΩ hgap hspan hΔ hδ0).trans (measureReal_mono ?_)
  intro I hI
  exact sampledGroundStateProgram_spec_of_valid hv (Nat.pos_of_neZero L) hq Φ h0 h1 hΔ hΩ hgap
    hspan hδ0 hδ1 hδc I (Nat.le_ceil _) hI b

/-- **The sampled program succeeds with probability at least `1 - 1/(2 n²)`** over the
words: on the event that every family of words is good, which has at least that probability,
the output is a unit matrix product state with overlap at least `1 - 8 L δ / Δ` with the
ground state. LVV13, `algo53.tex`, lines 213--216 and 652--678. -/
theorem measureReal_sampledGroundStateProgram_success [NeZero L] (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ j, (Φ.term j).PosSemidef) (h1 : ∀ j, Φ.term j ≤ 1) {E₀ Δ : ℝ} (hΔ : 0 < Δ)
    {Γ : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Γ‖ = 1) (hgap : IsGapped Φ.hamiltonian E₀ Δ)
    (hspan : groundSpace Φ.hamiltonian E₀ = Submodule.span ℂ {Γ})
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hδc : δ ≤ (Δ / 169) ^ 2 / L) (b D : ℕ) :
    1 - 1 / (2 * (L : ℝ) ^ 2) ≤
      (stepWordsMeasure L (sampledWordCount q L E₀ Δ δ) (sampledPower L E₀ Δ δ)).real
        {I | let ψ := FreeM.eval honestOracle (sampledGroundStateProgram hq Φ h0 h1 E₀ Δ I b D)
          ‖ψ‖ = 1 ∧ 1 - 8 * L * δ / Δ ≤ ‖⟪Γ, ψ⟫_ℂ‖ ∧
            IsOpenMPS L q ((sampledWordCount q L E₀ Δ δ * sampledRankBound q L E₀ Δ δ *
                (lvvSizeTrimmingCoefficient q Δ * L ^ lvvSizeTrimmingDegree q Δ)) *
              max 1 (sampledRankBound q L E₀ Δ δ *
                max 1 (bondTrimmingRadius L (lvvReferenceBond q Δ L))))
              (fun x ↦ ψ x)} := by
  simpa only [eval_sampledGroundStateProgram] using
    measureReal_sampledGroundStateProgram_success_of_valid isValidOracle_honestOracle hq Φ h0 h1
      hΔ hΩ hgap hspan hδ0 hδ1 hδc b

/-- The viability precision constant giving overlap `1 - η`: the smaller of the precision
constant of the sampled route and `η Δ / 8`. -/
noncomputable def sampledPrecisionConstant (Δ η : ℝ) : ℝ :=
  min (lvvViabilityPrecision Δ η) (η * Δ / 8)

theorem sampledPrecisionConstant_pos {Δ η : ℝ} (hΔ : 0 < Δ) (hη : 0 < η) :
    0 < sampledPrecisionConstant Δ η :=
  lt_min (lt_min (lt_min one_pos hη) (by positivity)) (by positivity)

theorem sampledPrecisionConstant_le_one {Δ η : ℝ} : sampledPrecisionConstant Δ η ≤ 1 :=
  (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left 1 η))

theorem sampledPrecisionConstant_le_sq {Δ η : ℝ} :
    sampledPrecisionConstant Δ η ≤ (Δ / 169) ^ 2 :=
  (min_le_left _ _).trans (min_le_right _ _)

/-- The precision `δ = c / L` of the sampled route at accuracy `η` meets the hypotheses of the
success theorems, and its overlap loss `8 L δ / Δ` is at most `η`. -/
theorem sampledPrecision_spec {Δ η : ℝ} (hΔ : 0 < Δ) (hη : 0 < η) {L : ℕ} (hL : 1 ≤ L) :
    0 < sampledPrecisionConstant Δ η / L ∧ sampledPrecisionConstant Δ η / L ≤ 1 ∧
      sampledPrecisionConstant Δ η / L ≤ (Δ / 169) ^ 2 / L ∧
      8 * L * (sampledPrecisionConstant Δ η / L) / Δ ≤ η := by
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  refine ⟨div_pos (sampledPrecisionConstant_pos hΔ hη) (by positivity),
    (div_le_one (by positivity)).mpr (sampledPrecisionConstant_le_one.trans hLr),
    div_le_div_of_nonneg_right sampledPrecisionConstant_le_sq (by positivity), ?_⟩
  have hmin : sampledPrecisionConstant Δ η ≤ η * Δ / 8 := min_le_right _ _
  have hLne : (L : ℝ) ≠ 0 := by positivity
  have : 8 * L * (sampledPrecisionConstant Δ η / L) = 8 * sampledPrecisionConstant Δ η := by
    field_simp
  rw [this, div_le_iff₀ hΔ]
  linarith

/-- **The polynomial budgets of the sampled route** at the precision giving overlap
`1 - η`, for ground energies with `ε₀ / Δ ≤ B`. LVV13, `algo53.tex`, Corollary `c:agsp`, in
the documented scope. -/
theorem exists_sampled_budgets_polynomial (hq : 2 ≤ q) {Δ B η : ℝ} (hΔ : 0 < Δ) (hη : 0 < η) :
    ∃ C p : ℕ, 1 ≤ C ∧ ∀ (L : ℕ) (E₀ : ℝ), 1 ≤ L → 0 ≤ E₀ → E₀ + 1 ≤ L → E₀ / Δ ≤ B →
      sampledWordCount q L E₀ Δ (sampledPrecisionConstant Δ η / L) *
          sampledRankBound q L E₀ Δ (sampledPrecisionConstant Δ η / L) ≤ C * L ^ p ∧
        sampledRankBound q L E₀ Δ (sampledPrecisionConstant Δ η / L) ≤ C * L ^ p := by
  have hc : 0 < sampledPrecisionConstant Δ η / 8 :=
    div_pos (sampledPrecisionConstant_pos hΔ hη) (by norm_num)
  have hc1 : sampledPrecisionConstant Δ η / 8 ≤ 1 := by
    have := sampledPrecisionConstant_le_one (Δ := Δ) (η := η)
    linarith
  obtain ⟨C, p, hC, hbud⟩ :=
    exists_sampledProjector_uniform_polynomial (show 1 ≤ q by omega) 1 hc hc1 hΔ (B := B)
  refine ⟨C, p, hC, fun L E₀ hL hE₀ hE₀L hEB ↦ ?_⟩
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hδ : sampledPrecisionConstant Δ η / L / 8 =
      sampledPrecisionConstant Δ η / 8 / (L : ℝ) ^ 1 := by
    rw [pow_one]
    ring
  have := hbud L E₀ hL hE₀ hE₀L hEB
  simp only at this
  simpa only [sampledWordCount, sampledRankBound, sampledLetterBound, sampledPower, hδ] using this

/-- **The output bond dimension of the sampled route is polynomial**: at the precision giving
overlap `1 - η`, the bond bound of the success theorem is at most `C L^p`, uniformly over
ground energies with `ε₀ / Δ ≤ B`. -/
theorem exists_sampledBond_polynomial (hq : 2 ≤ q) {Δ B η : ℝ} (hΔ : 0 < Δ) (hη : 0 < η) :
    ∃ C p : ℕ, 1 ≤ C ∧ ∀ (L : ℕ) (E₀ : ℝ), 1 ≤ L → 0 ≤ E₀ → E₀ + 1 ≤ L → E₀ / Δ ≤ B →
      sampledWordCount q L E₀ Δ (sampledPrecisionConstant Δ η / L) *
          sampledRankBound q L E₀ Δ (sampledPrecisionConstant Δ η / L) *
          (lvvSizeTrimmingCoefficient q Δ * L ^ lvvSizeTrimmingDegree q Δ) *
        max 1 (sampledRankBound q L E₀ Δ (sampledPrecisionConstant Δ η / L) *
          max 1 (bondTrimmingRadius L (lvvReferenceBond q Δ L))) ≤ C * L ^ p := by
  obtain ⟨C₁, p₁, hC₁, hbud⟩ := exists_sampled_budgets_polynomial (B := B) hq hΔ hη
  obtain ⟨M, u, -, hradius⟩ := exists_bondTrimmingRadius_lvvReferenceBond_polynomial q Δ
  set C₂ := lvvSizeTrimmingCoefficient q Δ with hC₂
  set p₂ := lvvSizeTrimmingDegree q Δ with hp₂
  set C := max 1 (C₁ * C₂ * (C₁ * max 1 ⌈M⌉₊)) with hC
  set p := p₁ + p₂ + (p₁ + u) with hp
  refine ⟨C, p, le_max_left _ _, fun L E₀ hL hE₀ hE₀L hEB ↦ ?_⟩
  set δ := sampledPrecisionConstant Δ η / L with hδ
  obtain ⟨hℓD, hD⟩ := hbud L E₀ hL hE₀ hE₀L hEB
  have hradiusNat : max 1 (bondTrimmingRadius L (lvvReferenceBond q Δ L)) ≤
      max 1 ⌈M⌉₊ * L ^ u := by
    have hreal := (hradius L hL).trans
      (mul_le_mul_of_nonneg_right (Nat.le_ceil M) (pow_nonneg (Nat.cast_nonneg L) u))
    have hnat : bondTrimmingRadius L (lvvReferenceBond q Δ L) ≤ ⌈M⌉₊ * L ^ u := by
      exact_mod_cast hreal
    exact max_le
      (by simpa only [one_mul] using Nat.mul_le_mul (le_max_left 1 ⌈M⌉₊) (one_le_pow₀ hL))
      (hnat.trans (Nat.mul_le_mul_right _ (le_max_right 1 ⌈M⌉₊)))
  have h1 : sampledWordCount q L E₀ Δ δ * sampledRankBound q L E₀ Δ δ * (C₂ * L ^ p₂) ≤
      C₁ * L ^ p₁ * (C₂ * L ^ p₂) := Nat.mul_le_mul_right _ hℓD
  have h2 : max 1 (sampledRankBound q L E₀ Δ δ *
      max 1 (bondTrimmingRadius L (lvvReferenceBond q Δ L))) ≤
      C₁ * max 1 ⌈M⌉₊ * L ^ (p₁ + u) := by
    refine max_le ?_ ?_
    · calc
        1 = 1 * 1 * 1 := by ring
        _ ≤ C₁ * max 1 ⌈M⌉₊ * L ^ (p₁ + u) :=
          Nat.mul_le_mul (Nat.mul_le_mul hC₁ (le_max_left _ _)) (one_le_pow₀ hL)
    · calc
        _ ≤ C₁ * L ^ p₁ * (max 1 ⌈M⌉₊ * L ^ u) := Nat.mul_le_mul hD hradiusNat
        _ = C₁ * max 1 ⌈M⌉₊ * L ^ (p₁ + u) := by rw [pow_add]; ring
  calc
    _ ≤ C₁ * L ^ p₁ * (C₂ * L ^ p₂) * (C₁ * max 1 ⌈M⌉₊ * L ^ (p₁ + u)) :=
        Nat.mul_le_mul h1 h2
    _ = C₁ * C₂ * (C₁ * max 1 ⌈M⌉₊) * L ^ p := by rw [hp, pow_add, pow_add]; ring
    _ ≤ C * L ^ p := Nat.mul_le_mul_right _ (le_max_right _ _)

/-- **Theorem 1 on the sampled route, with its success probability.** Fix `q ≥ 2`, `Δ > 0`, a bound
`B` on the ratio of ground energy to gap, and an accuracy `η > 0`. There are `C ≥ 1` and `p`,
chosen before the chain, such that for every chain of `L ≥ 1` sites with a ground pair `(E₀, Γ)`
of gap `Δ` and `E₀ / Δ ≤ B`, with probability at least `1 - 1/(2 L²)` over the sampled words, the
sampled ground-state program run with the honest oracle, with the bond budget `C L^p` and the
rank budget of the words declared, outputs a unit open-boundary matrix product state of bond
dimension at most `C L^p` with overlap at least `1 - η` with `Γ`. LVV13, `algo53.tex`, lines
213--216, in the documented scope of the ground-energy ratio. -/
theorem exists_sampledGroundStateProgram_success_polynomial (hq : 2 ≤ q) {Δ B η : ℝ}
    (hΔ : 0 < Δ) (hη : 0 < η) :
    ∃ C p : ℕ, 1 ≤ C ∧ ∀ (L : ℕ) [NeZero L]
      (Φ : ManyBody.BondInteraction L q)
      (h0 : ∀ j, (Φ.term j).PosSemidef) (h1 : ∀ j, Φ.term j ≤ 1) (E₀ : ℝ)
      (Γ : EuclideanSpace ℂ (Fin L → Fin q)),
      ‖Γ‖ = 1 → IsGapped Φ.hamiltonian E₀ Δ →
      groundSpace Φ.hamiltonian E₀ = Submodule.span ℂ {Γ} → E₀ / Δ ≤ B →
      let δ := sampledPrecisionConstant Δ η / L
      1 - 1 / (2 * (L : ℝ) ^ 2) ≤
        (stepWordsMeasure L (sampledWordCount q L E₀ Δ δ) (sampledPower L E₀ Δ δ)).real
          {I | let ψ := FreeM.eval honestOracle
                (sampledGroundStateProgram hq Φ h0 h1 E₀ Δ I (C * L ^ p)
                  (sampledRankBound q L E₀ Δ δ))
            ‖ψ‖ = 1 ∧ 1 - η ≤ ‖⟪Γ, ψ⟫_ℂ‖ ∧ IsOpenMPS L q (C * L ^ p) (fun x ↦ ψ x)} := by
  obtain ⟨C, p, hC, hbond⟩ := exists_sampledBond_polynomial (B := B) hq hΔ hη
  refine ⟨C, p, hC, ?_⟩
  intro L _ Φ h0 h1 E₀ Γ hΩ hgap hspan hEB δ
  have hL : 1 ≤ L := Nat.pos_of_neZero L
  obtain ⟨hE₀, hE₀L⟩ := groundEnergy_nonneg_and_le Φ h0 h1 hΩ hspan
  obtain ⟨hδ0, hδ1, hδc, hover⟩ := sampledPrecision_spec hΔ hη hL
  refine (measureReal_sampledGroundStateProgram_success hq Φ h0 h1 hΔ hΩ hgap hspan hδ0 hδ1 hδc
    (C * L ^ p) (sampledRankBound q L E₀ Δ δ)).trans (measureReal_mono fun I hI ↦ ?_)
  obtain ⟨hψ1, hψover, hψmps⟩ := hI
  exact ⟨hψ1, le_trans (by linarith) hψover, hψmps.mono (hbond L E₀ hL hE₀ hE₀L hEB)⟩

/-! ## Certification of declared bond budgets -/

/-- Under every valid oracle, one sampled step issues only bond-bounded queries whenever every
incoming vector is `b`-bounded; in particular, every Schmidt-trimming query carries the
certified span bond budget `|S₁| max(1, b)`. -/
theorem forallQueries_isBondBounded_sampledSweepStepProgram_of_valid (hv : IsValidOracle o)
    (hq : 2 ≤ q) (Φ : ManyBody.BondInteraction L q) (E₀ Δ : ℝ) {ℓ m : ℕ}
    (I : Fin ℓ → Fin m → Fin L) (b D : ℕ) {i : ℕ} (hi : i + 1 ≤ L)
    {S : Finset (LeftBlockVector L q i)} (hS : ∀ v ∈ S, IsLeftOpenMPS b v) :
    ForallQueries o IsBondBounded (sampledSweepStepProgram hq Φ E₀ Δ I b D hi S) :=
  forallQueries_isBondBounded_sweepStep_of_valid hv hq Φ Δ hi b _ D
    (LinearAlgebraQuery.sampledFactors L (i + 1) Φ E₀ ℓ m D I) trivial hS

/-- With the honest oracle, one sampled step issues only bond-bounded queries whenever every
incoming vector is `b`-bounded; in particular, every Schmidt-trimming query carries the
certified span bond budget `|S₁| max(1, b)`. -/
theorem forallQueries_isBondBounded_sampledSweepStepProgram (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (E₀ Δ : ℝ) {ℓ m : ℕ} (I : Fin ℓ → Fin m → Fin L)
    (b D : ℕ) {i : ℕ} (hi : i + 1 ≤ L) {S : Finset (LeftBlockVector L q i)}
    (hS : ∀ v ∈ S, IsLeftOpenMPS b v) :
    ForallQueries honestOracle IsBondBounded (sampledSweepStepProgram hq Φ E₀ Δ I b D hi S) :=
  forallQueries_isBondBounded_sampledSweepStepProgram_of_valid isValidOracle_honestOracle hq Φ E₀
    Δ I b D hi hS

/-- With the honest oracle, bond-boundedness of the sampled sweep does not depend on the
declared factor-rank budget `D`. -/
private theorem forallQueries_isBondBounded_sampledSweepProgram_iff_D (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ j, (Φ.term j).PosSemidef)
    (h1 : ∀ j, Φ.term j ≤ 1) (E₀ Δ : ℝ) {ℓ m : ℕ}
    (I : Fin L → Fin ℓ → Fin m → Fin L) (b D₁ D₂ i : ℕ) :
    ForallQueries honestOracle IsBondBounded (sampledSweepProgram hq Φ h0 h1 E₀ Δ I b D₁ i) ↔
      ForallQueries honestOracle IsBondBounded (sampledSweepProgram hq Φ h0 h1 E₀ Δ I b D₂ i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    by_cases hi : i + 1 ≤ L
    · simp only [sampledSweepProgram, hi, ↓reduceDIte, forallQueries_bind,
        eval_sampledSweepProgram, ih, sampledSweepStepProgram, forallQueries_lift,
        FreeM.eval_lift, honestOracle_sampledFactors, errorReductionProgram,
        forallQueries_unionOver, forallQueries_pure, IsBondBounded]
    · simp only [sampledSweepProgram, hi, ↓reduceDIte]

/-- Under every valid oracle, on good words the sampled sweep up to cut `i ≤ L` issues only
bond-bounded queries whenever the declared bond budget `b` bounds `q^{2κ} max(1, m_L)`. -/
theorem forallQueries_isBondBounded_sampledSweepProgram_of_valid (hv : IsValidOracle o)
    (hL : 0 < L) (hq : 2 ≤ q) (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ j, (Φ.term j).PosSemidef) (h1 : ∀ j, Φ.term j ≤ 1) {E₀ Δ : ℝ} (hΔ : 0 < Δ)
    {Γ : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Γ‖ = 1) (hgap : IsGapped Φ.hamiltonian E₀ Δ)
    (hspan : groundSpace Φ.hamiltonian E₀ = Submodule.span ℂ {Γ})
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hδc : δ ≤ (Δ / 169) ^ 2 / L) {ℓ m κ : ℕ}
    (I : Fin L → Fin ℓ → Fin m → Fin L) (hm : ((L - E₀) / Δ) * Real.log (1 / (δ / 8)) ≤ m)
    (hgood : ∀ i, GoodWords Φ E₀ m (δ / 8) κ (I i)) (b : ℕ)
    (hb : q ^ (2 * κ) * max 1 (bondTrimmingRadius L (lvvReferenceBond q Δ L)) ≤ b)
    (i : ℕ) (hi : i ≤ L) :
    ForallQueries o IsBondBounded
      (sampledSweepProgram hq Φ h0 h1 E₀ Δ I b (q ^ (2 * κ)) i) := by
  induction i with
  | zero => exact trivial
  | succ i ih =>
    simp only [sampledSweepProgram, hi, ↓reduceDIte, forallQueries_bind]
    refine ⟨ih (by omega),
      forallQueries_isBondBounded_sampledSweepStepProgram_of_valid hv hq Φ E₀ Δ _ b _ hi ?_⟩
    intro v hv'
    have hmps := (sampledSweepProgram_spec_of_valid hv hL hq Φ h0 h1 hΔ hΩ hgap hspan hδ0 hδ1
      hδc I hm hgood b i (by omega)).2.1 v hv'
    split_ifs at hmps
    · exact hmps.mono (by simp)
    · exact hmps.mono (max_le_max le_rfl hb)

/-- With the honest oracle, on good words the sampled sweep up to cut `i ≤ L` issues only
bond-bounded queries whenever the declared bond budget `b` bounds the step's output bond
dimension `q^{2κ} max(1, m_L)`. -/
theorem forallQueries_isBondBounded_sampledSweepProgram (hL : 0 < L) (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ j, (Φ.term j).PosSemidef) (h1 : ∀ j, Φ.term j ≤ 1)
    {E₀ Δ : ℝ} (hΔ : 0 < Δ) {Γ : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Γ‖ = 1)
    (hgap : IsGapped Φ.hamiltonian E₀ Δ)
    (hspan : groundSpace Φ.hamiltonian E₀ = Submodule.span ℂ {Γ})
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hδc : δ ≤ (Δ / 169) ^ 2 / L) {ℓ m κ : ℕ}
    (I : Fin L → Fin ℓ → Fin m → Fin L) (hm : ((L - E₀) / Δ) * Real.log (1 / (δ / 8)) ≤ m)
    (hgood : ∀ i, GoodWords Φ E₀ m (δ / 8) κ (I i)) (b D : ℕ)
    (hb : q ^ (2 * κ) * max 1 (bondTrimmingRadius L (lvvReferenceBond q Δ L)) ≤ b)
    (i : ℕ) (hi : i ≤ L) :
    ForallQueries honestOracle IsBondBounded
      (sampledSweepProgram hq Φ h0 h1 E₀ Δ I b D i) :=
  (forallQueries_isBondBounded_sampledSweepProgram_iff_D hq Φ h0 h1 E₀ Δ I b D (q ^ (2 * κ)) i).mpr
    (forallQueries_isBondBounded_sampledSweepProgram_of_valid isValidOracle_honestOracle hL hq Φ
      h0 h1 hΔ hΩ hgap hspan hδ0 hδ1 hδc I hm hgood b hb i hi)

/-- Under every valid oracle, on good words the sampled ground-state program issues only
bond-bounded queries whenever the declared bond budget `b` bounds `q^{2κ} max(1, m_L)`. -/
theorem forallQueries_isBondBounded_sampledGroundStateProgram_of_valid (hv : IsValidOracle o)
    (hL : 0 < L) (hq : 2 ≤ q) (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ j, (Φ.term j).PosSemidef) (h1 : ∀ j, Φ.term j ≤ 1) {E₀ Δ : ℝ} (hΔ : 0 < Δ)
    {Γ : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Γ‖ = 1) (hgap : IsGapped Φ.hamiltonian E₀ Δ)
    (hspan : groundSpace Φ.hamiltonian E₀ = Submodule.span ℂ {Γ})
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hδc : δ ≤ (Δ / 169) ^ 2 / L) {ℓ m κ : ℕ}
    (I : Fin L → Fin ℓ → Fin m → Fin L) (hm : ((L - E₀) / Δ) * Real.log (1 / (δ / 8)) ≤ m)
    (hgood : ∀ i, GoodWords Φ E₀ m (δ / 8) κ (I i)) (b : ℕ)
    (hb : q ^ (2 * κ) * max 1 (bondTrimmingRadius L (lvvReferenceBond q Δ L)) ≤ b) :
    ForallQueries o IsBondBounded
      (sampledGroundStateProgram hq Φ h0 h1 E₀ Δ I b (q ^ (2 * κ))) := by
  classical
  simp only [sampledGroundStateProgram, forallQueries_bind, forallQueries_lift]
  refine ⟨forallQueries_isBondBounded_sampledSweepProgram_of_valid hv hL hq Φ h0 h1 hΔ hΩ hgap
    hspan hδ0 hδ1 hδc I hm hgood b hb L le_rfl, ?_⟩
  intro w hw
  obtain ⟨v, hv', rfl⟩ := Finset.mem_image.mp hw
  have hmps := (sampledSweepProgram_spec_of_valid hv hL hq Φ h0 h1 hΔ hΩ hgap hspan hδ0 hδ1 hδc
    I hm hgood b L le_rfl).2.1 v hv'
  simp only [show L ≠ 0 by omega, ↓reduceIte] at hmps
  exact hmps.mono (max_le_max le_rfl hb)

/-- With the honest oracle, on good words the sampled ground-state program issues only
bond-bounded queries whenever the declared bond budget `b` bounds `q^{2κ} max(1, m_L)`. -/
theorem forallQueries_isBondBounded_sampledGroundStateProgram (hL : 0 < L) (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ j, (Φ.term j).PosSemidef) (h1 : ∀ j, Φ.term j ≤ 1)
    {E₀ Δ : ℝ} (hΔ : 0 < Δ) {Γ : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Γ‖ = 1)
    (hgap : IsGapped Φ.hamiltonian E₀ Δ)
    (hspan : groundSpace Φ.hamiltonian E₀ = Submodule.span ℂ {Γ})
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hδc : δ ≤ (Δ / 169) ^ 2 / L) {ℓ m κ : ℕ}
    (I : Fin L → Fin ℓ → Fin m → Fin L) (hm : ((L - E₀) / Δ) * Real.log (1 / (δ / 8)) ≤ m)
    (hgood : ∀ i, GoodWords Φ E₀ m (δ / 8) κ (I i)) (b D : ℕ)
    (hb : q ^ (2 * κ) * max 1 (bondTrimmingRadius L (lvvReferenceBond q Δ L)) ≤ b) :
    ForallQueries honestOracle IsBondBounded
      (sampledGroundStateProgram hq Φ h0 h1 E₀ Δ I b D) := by
  have h := forallQueries_isBondBounded_sampledGroundStateProgram_of_valid
    isValidOracle_honestOracle hL hq Φ h0 h1 hΔ hΩ hgap hspan hδ0 hδ1 hδc I hm hgood b hb
  simp only [sampledGroundStateProgram, forallQueries_bind, forallQueries_lift,
    eval_sampledSweepProgram] at h ⊢
  exact ⟨(forallQueries_isBondBounded_sampledSweepProgram_iff_D hq Φ h0 h1 E₀ Δ I b D
    (q ^ (2 * κ)) L).mpr h.1, h.2⟩

end TNLean.MPS.AreaLaw
