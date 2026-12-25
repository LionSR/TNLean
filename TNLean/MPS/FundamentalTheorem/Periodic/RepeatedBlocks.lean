/-
Copyright (c) 2025 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Irreducible.Periodic
import TNLean.MPS.Transfer.Scaling
import TNLean.MPS.CanonicalForm.Periodic.Overlap.Dichotomy
import TNLean.MPS.CanonicalForm.Periodic.SectorNormalization
import QICLean.Channel.Peripheral.Spectrum.Conjugation
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorTPGauge
import TNLean.MPS.Transfer.Spectrum.GaugePhase

/-!
# Repeated periodic blocks

Two blocks are repeated when one is a unit-modulus phase times a similarity transform of the
other. This file states the relation for blocks of possibly different bond dimension and derives
its consequences for periodic blocks: proportional matrix product vectors with a power law for the
phase, equal peripheral spectra, and equal periods. Conversely, the vectors of pairwise
non-repeated periodic blocks are linearly independent at all large lengths, once the blocks whose
period does not divide the length are left out.

## Main results

* `HetRepeatedBlocks`: the repeated-block relation.
* `IsSpectrallyPeriodic.period_eq_of_hetRepeatedBlocks`: repeated blocks have equal periods.
* `eventually_linearIndependent_of_isSpectrallyPeriodic`: independence of the nonzero vectors of
  pairwise non-repeated blocks.
* `exists_forall_coeff_eq_zero_of_isSpectrallyPeriodic`: the resulting comparison of coefficients.

## Reference

* De las Cuevas, Cirac, Schuch, Perez-Garcia,
  *Irreducible forms of Matrix Product States: Theory and Applications*, arXiv:1708.00029.
-/

@[expose] public section

open MPTensor
open scoped Matrix BigOperators

namespace MPSTensor

variable {α : Type*} [Fintype α]

/-! ## Repeated blocks for different bond dimensions -/

/-- Version of `UnitGaugePhaseEquiv` for blocks with different ambient bond dimensions.

The witness includes equality of the two bond dimensions, avoiding explicit
`cast` manipulation in theorems involving families of varying-dimension blocks
(for example, `IsIrreducibleForm`). -/
def HetRepeatedBlocks {D₁ D₂ : ℕ} (A : MPTensor α (Fin D₁)) (B : MPTensor α (Fin D₂)) : Prop :=
  ∃ (h : D₁ = D₂), UnitGaugePhaseEquiv (cast (congr_arg (fun n ↦ MPTensor α (Fin n)) h) A) B

omit [Fintype α] in
theorem HetRepeatedBlocks.dim_eq {D₁ D₂ : ℕ} {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)}
    (h : HetRepeatedBlocks A B) : D₁ = D₂ :=
  h.1

omit [Fintype α] in
theorem HetRepeatedBlocks.symm {D₁ D₂ : ℕ} {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)}
    (h : HetRepeatedBlocks A B) : HetRepeatedBlocks B A := by
  obtain ⟨heq, hrep⟩ := h
  subst heq; exact ⟨rfl, hrep.symm⟩

omit [Fintype α] in
theorem HetRepeatedBlocks.trans {D₁ D₂ D₃ : ℕ}
    {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)} {C : MPTensor α (Fin D₃)}
    (h₁ : HetRepeatedBlocks A B) (h₂ : HetRepeatedBlocks B C) :
    HetRepeatedBlocks A C := by
  obtain ⟨heq₁, hrep₁⟩ := h₁
  obtain ⟨heq₂, hrep₂⟩ := h₂
  subst heq₁; subst heq₂
  exact ⟨rfl, hrep₁.trans hrep₂⟩

omit [Fintype α] in
/-- A pure bond-space similarity is a repeated-block relation with unit phase,
also in the heterogeneous-dimension formulation.

Source: arXiv:1708.00029, definition `def:repeated` and equation `eq:rep`,
lines 276--284; the pure normalization similarities used here occur at
lines 313--332. -/
theorem _root_.MPTensor.GaugeEquiv.toHetRepeatedBlocks [Finite α] {D : ℕ} {A B : MPTensor α (Fin D)}
    (h : GaugeEquiv A B) : HetRepeatedBlocks A B :=
  ⟨rfl, h.toUnitGaugePhaseEquiv⟩

/-! ## Repeated blocks with a prescribed phase -/

/-- The matrices of `A` are the scalar `ζ` times a fixed conjugate of those of `B`. The conjugation
is given by two mutually inverse rectangular matrices, so the bond dimensions are equal.

This is the repeated-block relation of arXiv:1708.00029, definition `def:repeated` and equation
`eq:rep`, lines 276--284, with the scalar named, so that one statement can use the same scalar in
the similarity and in the relation of the multiplicities, as at lines 667--671 and 681--688. -/
def ScalarGaugeEquiv {D₁ D₂ : ℕ} (ζ : ℂ) (A : MPTensor α (Fin D₁)) (B : MPTensor α (Fin D₂)) :
    Prop :=
  ∃ (X : Matrix (Fin D₁) (Fin D₂) ℂ) (X' : Matrix (Fin D₂) (Fin D₁) ℂ),
    X * X' = 1 ∧ X' * X = 1 ∧ ∀ i, A i = ζ • (X * B i * X')

/-- The matrices of `A` are the scalar `ζ` times a fixed unitary conjugate of those of `B`.

Source: arXiv:1708.00029, lines 332 and 625, where the similarity between trace-preserving blocks
is unitary. -/
def UnitaryScalarGaugeEquiv {D₁ D₂ : ℕ} (ζ : ℂ)
    (A : MPTensor α (Fin D₁)) (B : MPTensor α (Fin D₂)) : Prop :=
  ∃ U : Matrix (Fin D₁) (Fin D₂) ℂ, U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ ∀ i, A i = ζ • (U * B i * Uᴴ)

omit [Fintype α] in
/-- Repeated blocks are the blocks related by a unit phase and a similarity. -/
theorem hetRepeatedBlocks_iff_exists_scalarGaugeEquiv {D₁ D₂ : ℕ}
    {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)} :
    HetRepeatedBlocks A B ↔ ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ScalarGaugeEquiv ζ A B := by
  constructor
  · rintro ⟨rfl, h⟩
    obtain ⟨X, ζ, hζ, hX⟩ := h.symm.exists_norm_eq_one
    exact ⟨ζ, hζ, X, (X⁻¹ : GL (Fin D₁) ℂ), X.mul_inv, X.inv_mul, hX⟩
  · rintro ⟨ζ, hζ, X, X', h₁, h₂, hX⟩
    obtain rfl : D₁ = D₂ := by simpa using Matrix.square_of_invertible X X' h₁ h₂
    exact HetRepeatedBlocks.symm ⟨rfl, UnitGaugePhaseEquiv.of_norm_eq_one ⟨X, X', h₁, h₂⟩ hζ hX⟩

omit [Fintype α] in
/-- The matrix product vectors of `ζ X B^i X⁻¹` at length `N` are `ζ ^ N` times those of `B`: the
similarity drops out under the closed-chain trace, and each site contributes one factor `ζ`. -/
theorem ScalarGaugeEquiv.mpv_eq {D₁ D₂ : ℕ} {ζ : ℂ}
    {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)} (h : ScalarGaugeEquiv ζ A B)
    {N : ℕ} (σ : Fin N → α) : mpv A σ = ζ ^ N * mpv B σ := by
  obtain ⟨X, X', h₁, h₂, h⟩ := h
  obtain rfl : D₁ = D₂ := by simpa using Matrix.square_of_invertible X X' h₁ h₂
  exact mpv_eq_pow_mul_of_gaugePhase B A ⟨X, X', h₁, h₂⟩ ζ h N σ

/-! ## Repeated blocks have a common period -/

/-- Repeated blocks have the same peripheral transfer spectrum.

Multiplying every matrix of a block by a unit-modulus phase leaves its transfer
map unchanged, and the remaining bond-space similarity conjugates that map.
Neither operation moves the unit-circle eigenvalues.

Source: arXiv:1708.00029, definition `def:repeated` and equation `eq:rep`,
lines 276--284; the spectral invariance supports the last clause of proposition
`equal-or-orthogonal-generalized`, lines 602--604. -/
theorem _root_.MPTensor.UnitGaugePhaseEquiv.peripheralEigenvalues_transferMap_eq {D : ℕ}
    {A B : MPTensor α (Fin D)} (h : UnitGaugePhaseEquiv A B) :
    peripheralEigenvalues (Kraus.mapLM (ι := α) (n := Fin D) A) =
      peripheralEigenvalues (Kraus.mapLM (ι := α) (n := Fin D) B) := by
  obtain ⟨Y, ξ, hξ, hRel⟩ := h.symm.exists_norm_eq_one
  have hGauge : GaugeEquiv B (fun i =>
      (Y : Matrix (Fin D) (Fin D) ℂ) * B i *
        (((Y⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ))) :=
    ⟨Y, fun _ => rfl⟩
  have hSmul : Kraus.mapLM (ι := α) (n := Fin D) A =
      Kraus.mapLM (ι := α) (n := Fin D) (fun i =>
        (Y : Matrix (Fin D) (Fin D) ℂ) * B i *
          (((Y⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ))) := by
    have hAeq : A = fun i => ξ • ((Y : Matrix (Fin D) (Fin D) ℂ) * B i *
        (((Y⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ))) := funext hRel
    rw [hAeq]
    exact transferMap_smul_eq_of_norm_eq_one _ ξ hξ
  obtain ⟨C, hC, hMap⟩ := hGauge.transferMap_eq_similarityMap
  rw [hSmul, hMap]
  exact peripheralEigenvalues_similarityMap_eq (D := D) C hC _

/-- Repeated spectrally periodic blocks have the same period.

This is the last clause of arXiv:1708.00029, proposition
`equal-or-orthogonal-generalized`, lines 602--604: the repeated-block relation
can only hold between blocks of equal period. -/
theorem IsSpectrallyPeriodic.period_eq_of_hetRepeatedBlocks
    {D₁ D₂ m n : ℕ} {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)}
    (hA : IsSpectrallyPeriodic m A) (hB : IsSpectrallyPeriodic n B)
    (h : HetRepeatedBlocks A B) : m = n := by
  obtain ⟨hDim, hRep⟩ := h
  subst hDim
  exact hA.period_eq_of_peripheralEigenvalues_eq hB
    hRep.peripheralEigenvalues_transferMap_eq

omit [Fintype α] in
/-- Two families of pairwise non-repeated blocks, in which every block of either family is repeated
with a block of the other, are matched by a bijection. -/
theorem exists_equiv_of_forall_exists_hetRepeatedBlocks
    {ι κ : Type*} {dimA : ι → ℕ} {dimB : κ → ℕ}
    {A : (j : ι) → MPTensor α (Fin (dimA j))} {B : (k : κ) → MPTensor α (Fin (dimB k))}
    (hNonRepA : ∀ i j, i ≠ j → ¬ HetRepeatedBlocks (A i) (A j))
    (hNonRepB : ∀ k l, k ≠ l → ¬ HetRepeatedBlocks (B k) (B l))
    (hAB : ∀ j, ∃ k, HetRepeatedBlocks (A j) (B k))
    (hBA : ∀ k, ∃ j, HetRepeatedBlocks (B k) (A j)) :
    ∃ e : ι ≃ κ, ∀ j, HetRepeatedBlocks (A j) (B (e j)) :=
  exists_equiv_of_forall_exists_rel hAB (fun k => (hBA k).imp fun _ h => h.symm)
    (fun hi hj => by_contra fun hne => hNonRepA _ _ hne (hi.trans hj.symm))
    fun hk hl => by_contra fun hne => hNonRepB _ _ hne (hk.symm.trans hl)

/-- Witness for the matching conclusion of the proportional fundamental theorem for tensors in
irreducible form: a bijection between the two bases of periodic tensors for which matched tensors
have equal periods and are repeated blocks.

Source: arXiv:1708.00029, theorem `thm:bd`, lines 616--620 ("there is exactly one `k ∈ K` (with
the same period)"). -/
abbrev PeriodicBasisMatchingWitness
    {rA rB : ℕ} {dimA : Fin rA → ℕ} {dimB : Fin rB → ℕ}
    (A : (j : Fin rA) → MPTensor α (Fin (dimA j)))
    (B : (k : Fin rB) → MPTensor α (Fin (dimB k)))
    (periodA : Fin rA → ℕ) (periodB : Fin rB → ℕ) : Prop :=
  ∃ perm : Fin rA ≃ Fin rB,
    ∀ j, periodA j = periodB (perm j) ∧ HetRepeatedBlocks (A j) (B (perm j))

/-! ## Independence of the vectors of non-repeated blocks -/

/-- **Independence of the nonzero vectors of pairwise non-repeated periodic blocks.** At all large
lengths `N`, the matrix product vectors of the blocks whose period divides `N` are linearly
independent.

Source: arXiv:1708.00029, proposition `equal-or-orthogonal-generalized`, lines 604--608; the
blocks are brought to trace-preserving form by a similarity as at lines 313--332. -/
theorem eventually_linearIndependent_of_isSpectrallyPeriodic
    {ι : Type*} [Finite ι] {dim : ι → ℕ} (A : (i : ι) → MPTensor α (Fin (dim i))) {period : ι → ℕ}
    (hPer : ∀ i, IsSpectrallyPeriodic (period i) (A i))
    (hNonRep : ∀ i j, i ≠ j → ¬ HetRepeatedBlocks (A i) (A j)) :
    ∀ᶠ N in Filter.atTop,
      LinearIndependent ℂ (fun i : {i // period i ∣ N} => mpvState (A i) N) := by
  choose σ _ _ hG hB using fun i => (hPer i).exists_isPeriodic_tpGauge
  obtain ⟨N₀, h⟩ := periodicBasis_nonzero_subfamily_eventuallyLinearlyIndependent _ period hB
    fun i j hij hd hr => hNonRep i j hij <| (hG i).toHetRepeatedBlocks.trans <|
      HetRepeatedBlocks.trans ⟨hd, hr⟩ (hG j).toHetRepeatedBlocks.symm
  refine Filter.eventually_atTop.2 ⟨N₀, fun N hN => ?_⟩
  convert h N hN using 2 with i
  exact PiLp.ext fun τ => by simpa using GaugeEquiv.sameMPV (hG i) N τ

/-- **Comparison of coefficients.** For pairwise non-repeated periodic blocks and all large lengths
`N`, a vanishing combination of the matrix product vectors has zero coefficient at every block
whose period divides `N`.

Source: arXiv:1708.00029, proof of theorem `thm:bdequal`, lines 660--661 and 677--679. -/
theorem exists_forall_coeff_eq_zero_of_isSpectrallyPeriodic
    {ι : Type*} [Fintype ι] {dim : ι → ℕ} (A : (i : ι) → MPTensor α (Fin (dim i))) {period : ι → ℕ}
    (hPer : ∀ i, IsSpectrallyPeriodic (period i) (A i))
    (hNonRep : ∀ i j, i ≠ j → ¬ HetRepeatedBlocks (A i) (A j)) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ a : ι → ℂ, (∀ σ : Fin N → α, ∑ i, a i * mpv (A i) σ = 0) →
      ∀ i, period i ∣ N → a i = 0 := by
  classical
  refine (Filter.eventually_atTop.1
    (eventually_linearIndependent_of_isSpectrallyPeriodic A hPer hNonRep)).imp
    fun N₀ h N hN a ha i hi => ?_
  refine Fintype.linearIndependent_iff.1 (h N hN) (fun i => a i) (PiLp.ext fun σ => ?_) ⟨i, hi⟩
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, mpvState_apply,
    smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply]
  rw [← ha σ, ← Fintype.sum_subtype_add_sum_subtype (period · ∣ N) fun i => a i * mpv (A i) σ,
    left_eq_add]
  exact Finset.sum_eq_zero fun i _ => by
    rw [(hPer i).mpv_eq_zero_of_not_dvd i.property σ, mul_zero]

end MPSTensor
