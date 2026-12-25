/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.GroundStateAlgorithm.ApproximateProjector.SampledProjectorPolynomial
public import TNLean.MPS.AreaLaw.GroundStateAlgorithm.SuccessiveStep
public import TNLean.MPS.AreaLaw.GroundStateAlgorithm.RationalTensor.RationalTensorApproximation
import TNLean.MPS.AreaLaw.GroundStateAlgorithm.ApproximateProjector.SampledCutDecomposition
import TNLean.MPS.AreaLaw.ViableSet.FinalMPS
import QICLean.Algebra.Combinatorics.IndexInduction
import TNLean.MPS.AreaLaw.GroundStateAlgorithm.OrthonormalRounding
import TNLean.MPS.AreaLaw.GroundStateAlgorithm.RationalTensor.RationalRepresentationBounds
import TNLean.MPS.AreaLaw.GroundStateAlgorithm.RationalTensor.PolynomialPrecision
import TNLean.MPS.AreaLaw.GroundStateAlgorithm.RationalTensor.ViabilityStability
import TNLean.MPS.AreaLaw.GroundStateAlgorithm.SizeBondTrimming
import TNLean.MPS.Tensor.OpenMPS.OpenMPSCutRank
import TNLean.MPS.Tensor.VaryingBond.OpenMPSRank
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# The sampled viable-set induction with fixed polynomial bounds

The four operations are extension, size trimming, independent bond trimming and
sampled error reduction. Each family is the named step `successiveStep` applied to the
size-trimming selection of the extended previous family, trimmed independently through
its bonds, then multiplied by the left factors of the cut decomposition of the sampled
projector. For each fixed target accuracy, every positive
cut has size and individual bond bounds chosen before the chain length. The degree may depend on
a fixed upper bound for the ground-energy-to-gap ratio, as required by the power
normalization. The final section replaces the exact families by families with
rational tensor data of common parameter height.

**Local fix (trimming and normalization):** The independent trimmings use the
quadratic radius documented at
<https://sirui-lu.com/QICLean/paper-gaps/lvv13_trimming_radius.pdf>.
The error-reduction and sampled normalization correction is recorded in
`docs/paper-gaps/lvv13_error_reduction_witness_norm.tex`.

**Scope restriction (quantitative constants):** The library constant-cut bond and
corrected net exponent are those recorded in `docs/paper-gaps/lvv13_constant_bond.tex`.
Ground-energy dependence is retained as in `docs/paper-gaps/lvv13_runtime_ground_energy.tex`.
These are existence statements; they assert neither a running time nor the sharper
printed dependence of the polynomial degree on the gap.

Source: Landau, Vazirani and Vidick, arXiv:1307.5143v1, `algo53.tex`,
Claims `c:ext`, `c:2`, `c:trim`, `c:errorreduction`, lines 379–592, and
induction, lines 652–678.
-/

@[expose] public section

open ManyBody (interval)
open Matrix

open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker

open ManyBody (IsGapped groundSpace)

namespace TNLean.MPS.AreaLaw

/-- The error constant for the successive construction, capped at one and the target accuracy.
LVV13, `algo53.tex`, the precision in Claim `c:2`, lines 520–527. -/
noncomputable def lvvViabilityPrecision (Δ η : ℝ) : ℝ := min (min 1 η) ((Δ / 169) ^ 2)

private theorem lvvViabilityPrecision_pos {Δ η : ℝ} (hΔ : 0 < Δ) (hη : 0 < η) :
    0 < lvvViabilityPrecision Δ η :=
  lt_min (lt_min zero_lt_one hη) (sq_pos_of_pos (div_pos hΔ (by norm_num)))

private theorem lvvViabilityPrecision_div_pow_bounds {Δ η : ℝ} (hΔ : 0 < Δ) (hη : 0 < η)
    {L a : ℕ} (hL : 1 ≤ L) (ha : 1 ≤ a) :
    0 < lvvViabilityPrecision Δ η / (L : ℝ) ^ a ∧ lvvViabilityPrecision Δ η / (L : ℝ) ^ a ≤ 1 ∧
      lvvViabilityPrecision Δ η / (L : ℝ) ^ a ≤ lvvSuccessiveError Δ / L := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hα := lvvViabilityPrecision_pos hΔ hη
  have hα1 : lvvViabilityPrecision Δ η ≤ 1 := (min_le_left _ _).trans (min_le_left 1 η)
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (hα1.trans (one_le_pow₀ hL')),
    div_le_div₀ (lvvSuccessiveError_pos hΔ).le (min_le_right _ _) (by linarith)
      (le_self_pow₀ hL' (by omega))⟩

/-- One sampled step at an output precision `β / L ^ a` that may be smaller than the input
precision. The size and bond bounds are those of
`exists_sampled_viable_successor_polynomial`. -/
private theorem exists_sampled_viable_successor_atPrecision
    {q : ℕ} (hq : 2 ≤ q) (a : ℕ) {Δ B β : ℝ} (hΔ : 0 < Δ) (hβ : 0 < β) (hβ1 : β ≤ 1) :
    ∃ C p₀ D r₀ : ℕ, 1 ≤ C ∧ 1 ≤ D ∧ ∀ (L : ℕ), 1 ≤ L →
      ∀ (Φ : ManyBody.BondInteraction L q)
      (_ : ∀ j, (Φ.term j).PosSemidef) (_ : ∀ j, Φ.term j ≤ 1)
      (E₀ : ℝ) (Γ : EuclideanSpace ℂ (Fin L → Fin q)),
      ‖Γ‖ = 1 → IsGapped Φ.hamiltonian E₀ Δ →
      groundSpace Φ.hamiltonian E₀ = Submodule.span ℂ {Γ} → E₀ / Δ ≤ B →
      ∀ (i : ℕ), 0 < i → ∀ (hiL : i ≤ L), ∀ S : Finset (LeftBlockVector L q (i - 1)),
      IsViable Γ (lvvSuccessiveError Δ / L) (S : Set (LeftBlockVector L q (i - 1))) →
      ∃ (ℓ n N : ℕ) (I : Fin ℓ → Fin n → Fin L)
        (A : Fin N → LeftBlockMatrix L q i) (B' : Fin N → RightBlockMatrix L q i),
        ‖sampledProjector Φ E₀ I - vecMulVec (WithLp.ofLp Γ) (star (WithLp.ofLp Γ))‖ <
          β / (L : ℝ) ^ a / 4 ∧
        ManyBody.cutOperator (X := fun _ ↦ Fin q) (interval L 0 i)
          (sampledProjector Φ E₀ I) = ∑ j, A j ⊗ₖ B' j ∧
        IsViableMPS Γ (C * L ^ (sampledProjectorTotalDegree q a Δ B + p₀))
          (D * L ^ (sampledProjectorTotalDegree q a Δ B + r₀)) (β / (L : ℝ) ^ a)
          (successiveStep hiL (bondTrimmingRadius L (lvvReferenceBond q Δ L)) Finset.univ A
            (ManyBody.ChainInteraction.sizeTrimmingSelection
                (ManyBody.BondInteraction.toChainInteraction Φ) hq Δ
              (AreaLaw.extend i S))) := by
  obtain ⟨P, hP, hsample⟩ := exists_sampledProjector_uniform_polynomial_explicit_degree (B := B)
    (show 1 ≤ q by omega) a (div_pos hβ (by norm_num)) (show β / 8 ≤ 1 by linarith) hΔ
  obtain ⟨M, u, hM, hradius⟩ := exists_max_one_bondTrimmingRadius_lvvReferenceBond_le q Δ
  refine ⟨max 1 (P * lvvSizeTrimmingCoefficient q Δ), lvvSizeTrimmingDegree q Δ, P * M, u,
    le_max_left _ _, Nat.mul_pos hP hM, ?_⟩
  intro L hL Φ h0 h1 E₀ Γ hΩ hgap hspan hEB i hi0 hiL S hviable
  let : NeZero L := ⟨by omega⟩
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  obtain ⟨I, hproj, hcuts⟩ := exists_sampled_errorReduction (show 1 ≤ q by omega)
    Φ h0 h1 hΩ hgap hspan hΔ (δ := β / (L : ℝ) ^ a) (by positivity)
    ((div_le_one (by positivity)).mpr (hβ1.trans (one_le_pow₀ hL')))
  obtain ⟨N, A, B', _, hdec, _, hgood⟩ := hcuts i hiL
  have hout := hgood _ _ _ (isViableMPS_bondTrimSet_sizeTrimmingSelection hq Φ
    (fun j ↦ (h0 j).nonneg) h1 hΔ hi0 hiL S E₀ Γ hΩ hgap hspan hviable)
  obtain ⟨hE₀, hE₀L⟩ := groundEnergy_nonneg_and_le Φ h0 h1 hΩ hspan
  obtain ⟨hcount, hrank⟩ := hsample L E₀ hL hE₀ hE₀L hEB
  simp only [show β / (L : ℝ) ^ a / 8 = β / 8 / (L : ℝ) ^ a by ring] at hout
  refine ⟨_, _, N, I, A, B', hproj, hdec, hout.mono ?_ ?_ le_rfl⟩
  · calc
      _ ≤ _ := Nat.mul_le_mul_right _ hcount
      _ = P * lvvSizeTrimmingCoefficient q Δ *
          L ^ (sampledProjectorTotalDegree q a Δ B + lvvSizeTrimmingDegree q Δ) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (le_max_right _ _)
  · exact (Nat.mul_le_mul hrank (hradius L hL)).trans_eq (by ring)

/-- Iterate a choice of successor that preserves an invariant along a chain of length `L`. -/
private theorem exists_run_of_next {X : ℕ → Type*} [∀ i, Nonempty (X i)] (L : ℕ)
    (P : ∀ i, X i → Prop) (next : ∀ i, i + 1 ≤ L → ∀ x : X i, P i x → X (i + 1))
    (hnext : ∀ i hi x hx, P (i + 1) (next i hi x hx)) (x₀ : X 0) (hx₀ : P 0 x₀) :
    ∃ x : ∀ i, X i, x 0 = x₀ ∧ (∀ i ≤ L, P i (x i)) ∧
      ∀ i hi, ∃ hx, x (i + 1) = next i hi (x i) hx := by
  classical
  obtain ⟨x, hx, hR⟩ := Nat.exists_dependent_sequence (X := X)
    (fun i x y ↦ ∀ (hi : i + 1 ≤ L) (hP : P i x), y = next i hi x hP) x₀ fun i x ↦
      if h : ∃ _ : i + 1 ≤ L, P i x then ⟨next i h.1 x h.2, fun _ _ ↦ rfl⟩
      else ⟨Classical.arbitrary _, fun hi hP ↦ absurd ⟨hi, hP⟩ h⟩
  have hP : ∀ i ≤ L, P i (x i) := by
    intro i
    induction i with
    | zero => exact fun _ ↦ hx ▸ hx₀
    | succ i ih => exact fun hi ↦ hR i hi (ih (by omega)) ▸ hnext i hi _ _
  exact ⟨x, hx, hP, fun i hi ↦ ⟨hP i (by omega), hR i hi _⟩⟩

/-- **One complete sampled step with its selections named.** The output is the step
`successiveStep hiL m Finset.univ A` applied to the size-trimming selection of the
extension of the input family, where `A` are the left factors of the cut decomposition of
a sampled projector within `δ / 4` of the ground projection. The output has polynomial
size and bond bounds independent of the input size and bond, with all constants preceding
the length and the ground energy. LVV13, `algo53.tex`, the four steps, lines 379–592. -/
theorem exists_sampled_viable_successor_polynomial
    {q : ℕ} (hq : 2 ≤ q) (a : ℕ) (ha : 1 ≤ a)
    {Δ B η : ℝ} (hΔ : 0 < Δ) (hη : 0 < η) :
    ∃ C p₀ D r₀ : ℕ, 1 ≤ C ∧ 1 ≤ D ∧ ∀ (L : ℕ), 1 ≤ L →
      ∀ (Φ : ManyBody.BondInteraction L q)
      (_ : ∀ j, (Φ.term j).PosSemidef) (_ : ∀ j, Φ.term j ≤ 1)
      (E₀ : ℝ) (Γ : EuclideanSpace ℂ (Fin L → Fin q)),
      ‖Γ‖ = 1 → IsGapped Φ.hamiltonian E₀ Δ →
      groundSpace Φ.hamiltonian E₀ = Submodule.span ℂ {Γ} → E₀ / Δ ≤ B →
      ∀ (i : ℕ), 0 < i → ∀ (hiL : i ≤ L), ∀ S : Finset (LeftBlockVector L q (i - 1)),
      IsViable Γ (lvvViabilityPrecision Δ η / (L : ℝ) ^ a) (S : Set (LeftBlockVector L q (i - 1))) →
      ∃ (ℓ n N : ℕ) (I : Fin ℓ → Fin n → Fin L)
        (A : Fin N → LeftBlockMatrix L q i) (B' : Fin N → RightBlockMatrix L q i),
        ‖sampledProjector Φ E₀ I - vecMulVec (WithLp.ofLp Γ) (star (WithLp.ofLp Γ))‖ <
          lvvViabilityPrecision Δ η / (L : ℝ) ^ a / 4 ∧
        ManyBody.cutOperator (X := fun _ ↦ Fin q) (interval L 0 i)
          (sampledProjector Φ E₀ I) = ∑ j, A j ⊗ₖ B' j ∧
        IsViableMPS Γ (C * L ^ (sampledProjectorTotalDegree q a Δ B + p₀))
          (D * L ^ (sampledProjectorTotalDegree q a Δ B + r₀))
          (lvvViabilityPrecision Δ η / (L : ℝ) ^ a)
          (successiveStep hiL (bondTrimmingRadius L (lvvReferenceBond q Δ L)) Finset.univ A
            (ManyBody.ChainInteraction.sizeTrimmingSelection
                (ManyBody.BondInteraction.toChainInteraction Φ) hq Δ
              (AreaLaw.extend i S))) := by
  obtain ⟨C, p₀, D, r₀, hC, hD, hstep⟩ := exists_sampled_viable_successor_atPrecision (B := B)
    hq a hΔ (lvvViabilityPrecision_pos hΔ hη) ((min_le_left _ _).trans (min_le_left 1 η))
  exact ⟨C, p₀, D, r₀, hC, hD, fun L hL Φ h0 h1 E₀ Γ hΩ hgap hspan hEB i hi0 hiL S hS ↦
    hstep L hL Φ h0 h1 E₀ Γ hΩ hgap hspan hEB i hi0 hiL S
      (hS.mono (lvvViabilityPrecision_div_pow_bounds hΔ hη hL ha).2.2)⟩

/-- **The sampled induction with each family obtained from the previous one.** Starting
from the scalar singleton, the family at the cut after `i + 1` sites is the step
`successiveStep _ m Finset.univ A` applied to the size-trimming selection of the extension
of the previous family, with `A` the left factors of the cut decomposition of a sampled
projector within `δ / 4` of the ground projection. Every family has fixed polynomial size
and bond bounds, and the total number of vectors retained at all cuts is polynomial with one
degree more. Nothing is asserted about the arithmetic cost of the convex optimization or the
spectral computations. LVV13, `algo53.tex`, induction, lines 652–678, in the documented
quantitative scope. -/
theorem exists_sampled_successive_viable_sets_polynomial
    {q : ℕ} (hq : 2 ≤ q) (a : ℕ) (ha : 1 ≤ a)
    {Δ B η : ℝ} (hΔ : 0 < Δ) (hη : 0 < η) :
    ∃ C p₀ D r₀ : ℕ, 1 ≤ C ∧ 1 ≤ D ∧ ∀ (L : ℕ), 1 ≤ L →
      ∀ (Φ : ManyBody.BondInteraction L q)
      (_ : ∀ j, (Φ.term j).PosSemidef) (_ : ∀ j, Φ.term j ≤ 1)
      (E₀ : ℝ) (Γ : EuclideanSpace ℂ (Fin L → Fin q)),
      ‖Γ‖ = 1 → IsGapped Φ.hamiltonian E₀ Δ →
      groundSpace Φ.hamiltonian E₀ = Submodule.span ℂ {Γ} → E₀ / Δ ≤ B →
      ∃ S : (i : ℕ) → Finset (LeftBlockVector L q i),
        S 0 = {emptyLeftVector L q} ∧
        (∀ i : ℕ, (hi : i + 1 ≤ L) →
          ∃ (ℓ n N : ℕ) (I : Fin ℓ → Fin n → Fin L)
            (A : Fin N → LeftBlockMatrix L q (i + 1))
            (B' : Fin N → RightBlockMatrix L q (i + 1)),
            ‖sampledProjector Φ E₀ I - vecMulVec (WithLp.ofLp Γ) (star (WithLp.ofLp Γ))‖ <
              lvvViabilityPrecision Δ η / (L : ℝ) ^ a / 4 ∧
            ManyBody.cutOperator (X := fun _ ↦ Fin q) (interval L 0 (i + 1))
              (sampledProjector Φ E₀ I) = ∑ j, A j ⊗ₖ B' j ∧
            S (i + 1) = successiveStep hi (bondTrimmingRadius L (lvvReferenceBond q Δ L))
              Finset.univ A (ManyBody.ChainInteraction.sizeTrimmingSelection
                (ManyBody.BondInteraction.toChainInteraction Φ) hq Δ
                (AreaLaw.extend (i + 1) (S i)))) ∧
        (∀ i : ℕ, i ≤ L →
          IsViableMPS Γ (C * L ^ (sampledProjectorTotalDegree q a Δ B + p₀))
            (D * L ^ (sampledProjectorTotalDegree q a Δ B + r₀))
            (lvvViabilityPrecision Δ η / (L : ℝ) ^ a) (S i)) ∧
        (∑ i ∈ Finset.range (L + 1), (S i).card) ≤
          C * L ^ (sampledProjectorTotalDegree q a Δ B + p₀ + 1) := by
  classical
  obtain ⟨C, p₀, D, r₀, hC, hD, hstep⟩ :=
    exists_sampled_viable_successor_polynomial
      (B := B) hq a ha hΔ hη
  let p := sampledProjectorTotalDegree q a Δ B + p₀
  let r := sampledProjectorTotalDegree q a Δ B + r₀
  refine ⟨2 * C, p₀, D, r₀, by omega, hD, ?_⟩
  intro L hL Φ h0 h1 E₀ Γ hΩ hgap hspan hEB
  let P := fun i (S : Finset (LeftBlockVector L q i)) ↦
    IsViableMPS Γ (C * L ^ p) (D * L ^ r) (lvvViabilityPrecision Δ η / (L : ℝ) ^ a) S
  choose ℓ n N I A B' hproj hdec hT using fun i hi S (hS : P i S) ↦
    hstep L hL Φ h0 h1 E₀ Γ hΩ hgap hspan hEB (i + 1) (by omega) hi S hS.2.2
  obtain ⟨S, hS0, hS, hrun⟩ := exists_run_of_next L P _ hT {emptyLeftVector L q}
    ((isViableMPS_emptyLeftVector hΩ).mono (Nat.mul_pos hC (one_le_pow₀ hL))
      (Nat.mul_pos hD (one_le_pow₀ hL)) (lvvViabilityPrecision_div_pow_bounds hΔ hη hL ha).1.le)
  refine ⟨S, hS0, fun i hi ↦ let ⟨h, hrun⟩ := hrun i hi
    ⟨_, _, _, _, _, _, hproj i hi _ h, hdec i hi _ h, hrun⟩,
    fun i hi ↦ (hS i hi).mono (Nat.mul_le_mul_right _ (by omega)) le_rfl le_rfl, ?_⟩
  calc
    _ ≤ ∑ _i ∈ Finset.range (L + 1), C * L ^ p := Finset.sum_le_sum fun i hi ↦
      (hS i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).1
    _ = (L + 1) * (C * L ^ p) := by simp
    _ ≤ (2 * L) * (C * L ^ p) := Nat.mul_le_mul_right _ (by omega)
    _ = (2 * C) * L ^ (p + 1) := by rw [pow_succ]; ring

/-- The final viable span contains a normalized matrix product state whose bond
degree is twice the explicit sampled-projector degree plus an
energy-independent offset. LVV13, `algo53.tex`, final induction,
lines 652–678. -/
theorem exists_sampled_groundState_openMPS_polynomial
    {q : ℕ} (hq : 2 ≤ q) (a : ℕ) (ha : 1 ≤ a)
    {Δ B η : ℝ} (hΔ : 0 < Δ) (hη : 0 < η) :
    ∃ C p₀ : ℕ, 1 ≤ C ∧ ∀ (L : ℕ), 1 ≤ L →
      ∀ (Φ : ManyBody.BondInteraction L q),
      (∀ j, (Φ.term j).PosSemidef) → (∀ j, Φ.term j ≤ 1) →
      ∀ (E₀ : ℝ) (Γ : EuclideanSpace ℂ (Fin L → Fin q)),
      ‖Γ‖ = 1 → IsGapped Φ.hamiltonian E₀ Δ →
      groundSpace Φ.hamiltonian E₀ = Submodule.span ℂ {Γ} → E₀ / Δ ≤ B →
      ∃ ψ : EuclideanSpace ℂ (Fin L → Fin q), ‖ψ‖ = 1 ∧
        1 - η / (L : ℝ) ^ a ≤ ‖⟪ψ, Γ⟫_ℂ‖ ∧
        IsOpenMPS L q
          (C * L ^ (2 * sampledProjectorTotalDegree q a Δ B + p₀))
          (fun x ↦ ψ x) := by
  obtain ⟨C, p₀, D, r₀, hC, hD, hsets⟩ :=
    exists_sampled_successive_viable_sets_polynomial
      (B := B) hq a ha hΔ hη
  let t := sampledProjectorTotalDegree q a Δ B
  let p := t + p₀
  let r := t + r₀
  refine ⟨C * D, p₀ + r₀, by simpa only [one_mul] using Nat.mul_le_mul hC hD, ?_⟩
  intro L hL Φ h0 h1 E₀ Γ hΩ hgap hspan hEB
  obtain ⟨S, _, _, hS, _⟩ := hsets L hL Φ h0 h1 E₀ Γ hΩ hgap hspan hEB
  obtain ⟨ψ, hψ, hoverlap, hMPS⟩ := (hS L le_rfl).exists_openMPS
  refine ⟨ψ, hψ, ?_, ?_⟩
  · have hprec : lvvViabilityPrecision Δ η ≤ η :=
      (min_le_left _ _).trans (min_le_right 1 η)
    have hdiv : lvvViabilityPrecision Δ η / (L : ℝ) ^ a ≤ η / (L : ℝ) ^ a :=
      div_le_div_of_nonneg_right hprec (pow_nonneg (Nat.cast_nonneg L) a)
    linarith only [hoverlap, hdiv]
  · have hbond : 1 ≤ D * L ^ r := by simpa only [one_mul] using Nat.mul_le_mul hD (one_le_pow₀ hL)
    have heq : C * L ^ p * max 1 (D * L ^ r) =
        (C * D) * L ^ (2 * t + (p₀ + r₀)) := by
      rw [max_eq_right hbond, pow_add]
      dsimp only [p, r]
      rw [pow_add, pow_add]
      ring
    rwa [heq] at hMPS

/-!
## Uniform rational data for a sampled viable-set step

Extend the input family by one site, take the Hamiltonian's size-trimming
selection, independently trim its bonds, and apply the left factors of a
sampled projector. Approximate an orthonormal basis of the resulting span
by rational open-chain tensors. The final approximation has polynomial
cardinality and bond bounds and a common parameter height whose binary
exponent is bounded by a fixed quadratic in the chain length.

The constants precede the length, Hamiltonian, cut and input family. Their
dependence on a fixed ground-energy-to-gap bound is retained explicitly.
The result is an existence theorem with finite-precision data; it asserts
no arithmetic running time.

Source: Landau, Vazirani and Vidick, arXiv:1307.5143v1, `algo53.tex`,
Claims `c:ext`, `c:2`, `c:trim`, `c:errorreduction`, lines 379–592.
-/

/-- One complete positive-cut step has uniform rational tensor data. The exact
family is the named successive step of the extended input. Its rational
replacement transfers viability for every normalized target, with loss at
most half the target error. Source: LVV13, `algo53.tex`, lines 379–592,
with the quantitative qualifications stated in the module docstring. -/
theorem exists_rational_sampled_viable_successor_polynomial
    {q : ℕ} (hq : 2 ≤ q) (a : ℕ) (ha : 1 ≤ a)
    {Δ B η : ℝ} (hΔ : 0 < Δ) (hη : 0 < η) :
    ∃ C p D r E : ℕ, 1 ≤ C ∧ 1 ≤ D ∧ ∀ L : ℕ, 1 ≤ L →
      ∀ (Φ : ManyBody.BondInteraction L q)
        (_ : ∀ j, (Φ.term j).PosSemidef) (_ : ∀ j, Φ.term j ≤ 1)
        (E₀ : ℝ) (Γ : EuclideanSpace ℂ (Fin L → Fin q)),
      ‖Γ‖ = 1 → IsGapped Φ.hamiltonian E₀ Δ →
      groundSpace Φ.hamiltonian E₀ = Submodule.span ℂ {Γ} → E₀ / Δ ≤ B →
      ∀ n : ℕ, ∀ (hi : n + 1 ≤ L) (S : Finset (LeftBlockVector L q n)),
      IsViable Γ (lvvViabilityPrecision Δ η / (L : ℝ) ^ a)
        (S : Set (LeftBlockVector L q n)) →
      ∃ (ℓ m N : ℕ) (I : Fin ℓ → Fin m → Fin L)
        (A : Fin N → LeftBlockMatrix L q (n + 1))
        (B' : Fin N → RightBlockMatrix L q (n + 1))
        (T : Finset (LeftBlockVector L q (n + 1))),
        let δ := lvvViabilityPrecision Δ η / (L : ℝ) ^ a
        let V := successiveStep hi (bondTrimmingRadius L (lvvReferenceBond q Δ L))
          Finset.univ A (ManyBody.ChainInteraction.sizeTrimmingSelection
            (ManyBody.BondInteraction.toChainInteraction Φ) hq Δ (AreaLaw.extend (n + 1) S))
        ‖sampledProjector Φ E₀ I - vecMulVec (WithLp.ofLp Γ) (star (WithLp.ofLp Γ))‖ < δ / 8 ∧
        ManyBody.cutOperator (X := fun _ ↦ Fin q) (interval L 0 (n + 1))
          (sampledProjector Φ E₀ I) = ∑ j, A j ⊗ₖ B' j ∧
        T.card ≤ V.card ∧
        (∀ v ∈ T, Nonempty (RationalLeftOpenMPSRepresentationOfHeight
          (2 ^ (E * (L + 1) ^ 2)) (D * L ^ r) v)) ∧
        (∀ (Γ' : EuclideanSpace ℂ (Fin L → Fin q)) (ε : ℝ),
          ‖Γ'‖ = 1 → IsViable Γ' ε (V : Set (LeftBlockVector L q (n + 1))) →
          IsViable Γ' (ε + δ / 2) (T : Set (LeftBlockVector L q (n + 1)))) ∧
        IsViableMPS Γ (C * L ^ p) (D * L ^ r) δ T := by
  let α := lvvViabilityPrecision Δ η
  have hα : 0 < α := lvvViabilityPrecision_pos hΔ hη
  have hα1 : α ≤ 1 := (min_le_left _ _).trans (min_le_left 1 η)
  obtain ⟨C, p₀, D, r₀, hC, hD, hstep⟩ := exists_sampled_viable_successor_atPrecision (B := B)
    hq a hΔ (half_pos hα) (by linarith)
  let p := sampledProjectorTotalDegree q a Δ B + p₀
  let r := sampledProjectorTotalDegree q a Δ B + r₀
  obtain ⟨E, hprecision⟩ := exists_tensor_dyadic_precision_quadratic_bound
    q C p (C * D) (p + r) a (half_pos hα)
  refine ⟨C, p, C * D, p + r, 2 * E + 5, hC, Nat.mul_pos hC hD, ?_⟩
  intro L hL Φ h0 h1 E₀ Γ hΩ hgap hspan hEB n hi S hviable
  obtain ⟨hδ, hδ1, hδc⟩ := lvvViabilityPrecision_div_pow_bounds hΔ hη hL ha
  obtain ⟨ℓ, m, N, I, A, B', hproj, hdec, hV⟩ := hstep L hL Φ h0 h1 E₀ Γ hΩ hgap hspan hEB
    (n + 1) n.succ_pos hi S (hviable.mono hδc)
  set V := successiveStep hi (bondTrimmingRadius L (lvvReferenceBond q Δ L)) Finset.univ A _
  set δ := lvvViabilityPrecision Δ η / (L : ℝ) ^ a with hδdef
  have hhalf : α / 2 / (L : ℝ) ^ a = δ / 2 := by ring
  rw [hhalf] at hproj hV
  have hb : V.card * max 1 (D * L ^ r) ≤ C * D * L ^ (p + r) := by
    rw [max_eq_right (Nat.mul_pos hD (one_le_pow₀ hL))]
    exact (Nat.mul_le_mul_right _ hV.1).trans_eq (by ring)
  obtain ⟨T, hcard, hdata, htransfer⟩ :=
    exists_rational_leftFamily_approximation_of_orthonormalization V hi hV.2.1
      (half_pos hδ) (by linarith)
  have hheight := (hprecision L (n + 1) V.card _ hL hi hV.1 hb).2
  rw [show α / 2 / (2 * (L : ℝ) ^ a * (V.card + 1)) = δ / 2 / (2 * (V.card + 1)) by
    rw [← hhalf]; field_simp] at hheight
  norm_num only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_assoc] at hheight
  have hrep : ∀ v ∈ T, Nonempty (RationalLeftOpenMPSRepresentationOfHeight
      (2 ^ ((2 * E + 5) * (L + 1) ^ 2)) (C * D * L ^ (p + r)) v) := fun v hv ↦
    let ⟨R⟩ := hdata v hv
    ⟨R.mono hheight hb⟩
  refine ⟨ℓ, m, N, I, A, B', T, hproj.trans_eq (by ring), hdec, hcard, hrep, htransfer,
    hcard.trans hV.1, fun v hv ↦ ?_, ?_⟩
  · obtain ⟨R⟩ := hrep v hv
    exact R.data.isLeftOpenMPS
  · simpa only [add_halves] using htransfer Γ (δ / 2) hΩ hV.2.2

/-- Starting from the scalar basis vector at the empty cut, the named sampled
steps and rational span approximations give viable families at every cut.
One polynomial bounds their cardinalities and another their individual bonds;
one quadratic exponent bounds their common rational parameter height.
Source: LVV13, `algo53.tex`, induction, lines 652–678, with the finite-precision
and quantitative qualifications stated in the module docstring. -/
theorem exists_rational_sampled_successive_viable_sets_polynomial
    {q : ℕ} (hq : 2 ≤ q) (a : ℕ) (ha : 1 ≤ a)
    {Δ B η : ℝ} (hΔ : 0 < Δ) (hη : 0 < η) :
    ∃ C p D r E : ℕ, 1 ≤ C ∧ 1 ≤ D ∧ ∀ L : ℕ, 1 ≤ L →
      ∀ (Φ : ManyBody.BondInteraction L q)
        (_ : ∀ j, (Φ.term j).PosSemidef) (_ : ∀ j, Φ.term j ≤ 1)
        (E₀ : ℝ) (Γ : EuclideanSpace ℂ (Fin L → Fin q)),
      ‖Γ‖ = 1 → IsGapped Φ.hamiltonian E₀ Δ →
      groundSpace Φ.hamiltonian E₀ = Submodule.span ℂ {Γ} → E₀ / Δ ≤ B →
      ∃ S : (i : ℕ) → Finset (LeftBlockVector L q i),
        S 0 = {emptyLeftVector L q} ∧
        (∀ i : ℕ, i ≤ L →
          IsViableMPS Γ (C * L ^ p) (D * L ^ r)
            (lvvViabilityPrecision Δ η / (L : ℝ) ^ a) (S i)) ∧
        (∀ i : ℕ, i ≤ L → ∀ v ∈ S i, Nonempty
          (RationalLeftOpenMPSRepresentationOfHeight
            (2 ^ (E * (L + 1) ^ 2)) (D * L ^ r) v)) ∧
        ∀ i : ℕ, ∀ hi : i + 1 ≤ L,
          ∃ (ℓ m N : ℕ) (I : Fin ℓ → Fin m → Fin L)
            (A : Fin N → LeftBlockMatrix L q (i + 1))
            (B' : Fin N → RightBlockMatrix L q (i + 1)),
            let δ := lvvViabilityPrecision Δ η / (L : ℝ) ^ a
            let V := successiveStep hi (bondTrimmingRadius L (lvvReferenceBond q Δ L))
              Finset.univ A (ManyBody.ChainInteraction.sizeTrimmingSelection
                (ManyBody.BondInteraction.toChainInteraction Φ) hq Δ
                (AreaLaw.extend (i + 1) (S i)))
            ‖sampledProjector Φ E₀ I - vecMulVec (WithLp.ofLp Γ) (star (WithLp.ofLp Γ))‖ < δ / 8 ∧
            ManyBody.cutOperator (X := fun _ ↦ Fin q) (interval L 0 (i + 1))
              (sampledProjector Φ E₀ I) = ∑ j, A j ⊗ₖ B' j ∧
            (S (i + 1)).card ≤ V.card ∧
            ∀ (Γ' : EuclideanSpace ℂ (Fin L → Fin q)) (ε : ℝ),
              ‖Γ'‖ = 1 → IsViable Γ' ε (V : Set (LeftBlockVector L q (i + 1))) →
              IsViable Γ' (ε + δ / 2) (S (i + 1) : Set (LeftBlockVector L q (i + 1))) := by
  classical
  obtain ⟨C, p, D, r, E, hC, hD, hstep⟩ :=
    exists_rational_sampled_viable_successor_polynomial (B := B) hq a ha hΔ hη
  refine ⟨C, p, D, r, E, hC, hD, ?_⟩
  intro L hL Φ h0 h1 E₀ Γ hΩ hgap hspan hEB
  have hbond : 1 ≤ D * L ^ r := Nat.mul_pos hD (one_le_pow₀ hL)
  let P := fun i (S : Finset (LeftBlockVector L q i)) ↦
    IsViableMPS Γ (C * L ^ p) (D * L ^ r) (lvvViabilityPrecision Δ η / (L : ℝ) ^ a) S ∧
      ∀ v ∈ S, Nonempty (RationalLeftOpenMPSRepresentationOfHeight
        (2 ^ (E * (L + 1) ^ 2)) (D * L ^ r) v)
  choose ℓ m N I A B' T hproj hdec hcard hdata htransfer hviable using fun i hi S (hS : P i S) ↦
    hstep L hL Φ h0 h1 E₀ Γ hΩ hgap hspan hEB i hi S hS.1.2.2
  obtain ⟨S, hS0, hS, hrun⟩ := exists_run_of_next L P T
    (fun i hi S hS ↦ ⟨hviable i hi S hS, hdata i hi S hS⟩) {emptyLeftVector L q}
    ⟨(isViableMPS_emptyLeftVector hΩ).mono (Nat.mul_pos hC (one_le_pow₀ hL)) hbond
      (lvvViabilityPrecision_div_pow_bounds hΔ hη hL ha).1.le, fun v hv ↦ by
        obtain rfl := Finset.mem_singleton.mp hv
        exact ⟨(RationalLeftOpenMPSRepresentationOfHeight.emptyLeftVector L q).mono
          (Nat.one_le_two_pow) hbond⟩⟩
  refine ⟨S, hS0, fun i hi ↦ (hS i hi).1, fun i hi ↦ (hS i hi).2, fun i hi ↦ ?_⟩
  obtain ⟨h, hrun⟩ := hrun i hi
  rw [hrun]
  exact ⟨_, _, _, _, _, _, hproj i hi _ h, hdec i hi _ h, hcard i hi _ h, htransfer i hi _ h⟩

end TNLean.MPS.AreaLaw
