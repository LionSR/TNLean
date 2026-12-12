/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.GroundPath.HermitianGroundLineLimit
import TNLean.MPS.Symmetry.GroundPath.ExactGroundPathTransferClass
import TNLean.MPS.Symmetry.SPTClassification.ExactMPSPhaseCohomologyObstruction
import TNLean.MPS.Symmetry.GappedPath.CanonicalInjectiveGappedPath
import QICLean.ManyBody.Hamiltonian.LocalTermTranslates

/-!
# Pointwise exact MPS SPT classification without continuous tensor realization

This file removes the continuous ambient-tensor realization hypothesis from the
Schuch–Pérez-García–Cirac SPT classification (arXiv:1010.3732, Sections II.C and
II.F.2, and Appendix C), resolving
`docs/paper-gaps/spc11_spt_classification_continuous_realization.tex`.

Given a symmetric, uniformly gapped nearest-neighbour Hamiltonian path
`P : SymmetricGappedInteractionPath U h₀ h₁` whose unique least-energy
eigenspace at every parameter `γ ∈ [0, 1]` and every ring length `N ≥ 2` is
spanned by a pointwise one-site injective MPS tensor of bounded positive bond
dimension (with **no** continuity assumed on the tensors and **no** ambient
tensor family):

1. Zero-padding the pointwise representatives into the common bond bound yields
   a `GappedMPSGroundLinePath`, so Hastings–Koma exponential clustering produces
   a single uniform spectral bound `r < 1` on the nonunit transfer spectrum of
   every unital injective representative.
2. Finite-dimensional ground-line compactness
   (`HermitianGroundLineLimit.exists_constant_character_of_continuous_unique_groundLine`)
   yields a single constant unitary physical character `χ : G →* ℂ` along `[0, 1]`
   without assuming continuous ground vectors.
3. Closedness of Hermitian ground spaces
   (`HermitianGroundLineLimit.span_eq_of_tendsto_groundSpace`) replaces ambient
   tensor continuity in the compact subsequence limit, giving local constancy
   and hence global constancy of the virtual cohomology class in `H²(G, ℂˣ)`.
4. Since the forward construction already yields a continuous `ExactMPSGroundPath`,
   which forgets to a `PointwiseExactMPSGroundPath`, the pointwise phase relation
   `IsSamePointwiseExactMPSGappedPhase` is equivalent to equality of virtual
   cohomology classes in `H²(G, ℂˣ)`.

## Main definitions

* `MPSTensor.PointwiseExactMPSGroundPath`: pointwise bounded-bond one-site
  injective MPS realization of the unique ground lines of a
  `SymmetricGappedInteractionPath`, with no continuity assumption on tensors.
* `MPSTensor.IsSamePointwiseExactMPSGappedPhase`: source-faithful physical SPT
  phase relation of arXiv:1010.3732, Sections II.C and II.F.2.

## Main results

* `MPSTensor.IsSamePointwiseExactMPSGappedPhase.cohomologousTo`: converse
  cohomology obstruction without continuous tensor realization.
* `MPSTensor.isSamePointwiseExactMPSGappedPhase_iff_cohomologous` and
  `MPSTensor.isSamePointwiseExactMPSGappedPhase_iff_cohomologous_of_character`:
  complete SPT classification matching arXiv:1010.3732, Section II.F.2.
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

noncomputable section

open Filter ManyBody MPTensor TNLean.Algebra TNLean.MPS.HermitianGroundLineLimit
open scoped BigOperators Matrix MatrixOrder ComplexOrder Topology ScalarCohomology

namespace MPSTensor

/-! ### Pointwise exact MPS ground-path structures -/

/-- A pointwise bounded-bond one-site injective MPS realization of the unique
ground lines of a symmetric gapped interaction path. Unlike
`ExactMPSGroundPath`, no ambient tensor family and no continuity of the tensors
in the path parameter are assumed; continuity of the ground lines is derived
from continuity of `P.interaction`.
Source: arXiv:1010.3732, Section II.F.2, lines 923–991, and Appendix C,
lines 2653–2717. -/
structure PointwiseExactMPSGroundPath {G : Type} [Group G] {d : ℕ}
    {U : G →* Matrix.unitaryGroup (Fin d) ℂ}
    {h₀ h₁ : MPOTensor.ChainOperator d 2}
    (P : SymmetricGappedInteractionPath U h₀ h₁) where
  /-- Common finite upper bound on the pointwise injective bond dimensions. -/
  bondDimension : ℕ
  /-- The bond-dimension bound is positive. -/
  bondDimension_pos : 0 < bondDimension
  /-- At every parameter `γ ∈ [0, 1]`, there exists a one-site injective MPS
  tensor of positive bond dimension at most `bondDimension` whose periodic
  vectors span the unique least-energy eigenspace on every ring `N ≥ 2`. -/
  injective_ground_line : ∀ γ ∈ Set.Icc (0 : ℝ) 1,
    ∃ D : ℕ, 0 < D ∧ D ≤ bondDimension ∧ ∃ A : MPSTensor d D,
      Kraus.IsInjective A ∧
      ∀ (N : ℕ) (_hN : 2 ≤ N),
        haveI : NeZero N := ⟨by omega⟩; ∃ E : ℝ,
          (E : ℂ) ∈ spectrum ℂ
              (Interaction.translationInvariant N (P.interaction γ)).hamiltonian ∧
          (∀ z ∈ spectrum ℂ
              (Interaction.translationInvariant N (P.interaction γ)).hamiltonian,
            E ≤ z.re) ∧
          LinearMap.ker (Matrix.toEuclideanLin
            ((Interaction.translationInvariant N (P.interaction γ)).hamiltonian -
              (E : ℂ) • 1)) =
            Submodule.span ℂ
              {(WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)).symm (mpv A)}

/-- Parameter reversal preserves a pointwise exact MPS ground path. -/
def PointwiseExactMPSGroundPath.reverse {G : Type} [Group G] {d : ℕ}
    {U : G →* Matrix.unitaryGroup (Fin d) ℂ}
    {h₀ h₁ : MPOTensor.ChainOperator d 2}
    {P : SymmetricGappedInteractionPath U h₀ h₁}
    (Q : PointwiseExactMPSGroundPath P) : PointwiseExactMPSGroundPath P.reverse where
  bondDimension := Q.bondDimension
  bondDimension_pos := Q.bondDimension_pos
  injective_ground_line _γ hγ := Q.injective_ground_line _ (Set.Icc.one_sub_mem hγ)

/-- Every continuous `ExactMPSGroundPath` forgets to a `PointwiseExactMPSGroundPath`. -/
def ExactMPSGroundPath.toPointwise {G : Type} [Group G] {d : ℕ}
    {U : G →* Matrix.unitaryGroup (Fin d) ℂ}
    {h₀ h₁ : MPOTensor.ChainOperator d 2}
    {P : SymmetricGappedInteractionPath U h₀ h₁}
    (Q : ExactMPSGroundPath P) : PointwiseExactMPSGroundPath P where
  bondDimension := Q.bondDimension
  bondDimension_pos := Q.bondDimension_pos
  injective_ground_line γ hγ := by
    obtain ⟨D, hD, hBound, A, hInj, hRay⟩ := Q.injective_representative γ hγ
    refine ⟨D, hD, hBound, A, hInj, fun N hN ↦ ?_⟩
    have : NeZero N := ⟨by omega⟩
    obtain ⟨E, hEmem, hEmin, hline⟩ := Q.ground_line γ hγ N hN
    refine ⟨E, hEmem, hEmin, hline.trans ?_⟩
    have hmap := congrArg
      (Submodule.map (WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)).symm.toLinearMap)
      (hRay N (by omega))
    simpa only [Submodule.map_span, Set.image_singleton, LinearEquiv.coe_toLinearMap] using hmap

/-- Source-faithful symmetric phase equivalence in the exact MPS regime of
arXiv:1010.3732, Sections II.C.1–2 (lines 404–466) and Section II.F.2
(lines 923–991): common finite blocking, endpoint unit-modulus characters,
orthogonal isometric inclusions of the blocked physical spaces, a symmetric
uniformly gapped nearest-neighbour interaction path between the canonical
two-site parent interactions, and a pointwise bounded-bond one-site injective
MPS realization of its unique ground lines (with no continuity assumed on the
path tensors). -/
def IsSamePointwiseExactMPSGappedPhase {G : Type} [Group G] {d₀ d₁ D₀ D₁ : ℕ}
    (A₀ : MPSTensor d₀ D₀) (A₁ : MPSTensor d₁ D₁)
    (U₀ : G →* Matrix.unitaryGroup (Fin d₀) ℂ)
    (U₁ : G →* Matrix.unitaryGroup (Fin d₁) ℂ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∃ m : ℕ,
    ∃ U : G →* Matrix.unitaryGroup (Fin m) ℂ,
    ∃ χ₀ χ₁ : G →* ℂ,
    (∀ g, ‖χ₀ g‖ = 1) ∧ (∀ g, ‖χ₁ g‖ = 1) ∧
    ∃ E₀ : Matrix (Fin m) (Fin k → Fin d₀) ℂ,
    ∃ E₁ : Matrix (Fin m) (Fin k → Fin d₁) ℂ,
    E₀ᴴ * E₀ = 1 ∧ E₁ᴴ * E₁ = 1 ∧ E₀ᴴ * E₁ = 0 ∧
    (∀ g, (U g : Matrix (Fin m) (Fin m) ℂ) * E₀ =
      E₀ * (χ₀ g • blockKron k (U₀ g : Matrix (Fin d₀) (Fin d₀) ℂ))) ∧
    (∀ g, (U g : Matrix (Fin m) (Fin m) ℂ) * E₁ =
      E₁ * (χ₁ g • blockKron k (U₁ g : Matrix (Fin d₁) (Fin d₁) ℂ))) ∧
    ∃ P : SymmetricGappedInteractionPath U
      (LinearMap.toMatrix' (parentInteraction (rotatePhysical E₀ (Kraus.block A₀ k)) 2))
      (LinearMap.toMatrix' (parentInteraction (rotatePhysical E₁ (Kraus.block A₁ k)) 2)),
      Nonempty (PointwiseExactMPSGroundPath P)

/-- Continuous exact MPS phase equivalence implies pointwise exact MPS phase equivalence. -/
theorem IsSameExactMPSGappedPhase.toPointwise {G : Type} [Group G] {d₀ d₁ D₀ D₁ : ℕ}
    {A₀ : MPSTensor d₀ D₀} {A₁ : MPSTensor d₁ D₁}
    {U₀ : G →* Matrix.unitaryGroup (Fin d₀) ℂ}
    {U₁ : G →* Matrix.unitaryGroup (Fin d₁) ℂ}
    (h : IsSameExactMPSGappedPhase A₀ A₁ U₀ U₁) :
    IsSamePointwiseExactMPSGappedPhase A₀ A₁ U₀ U₁ := by
  rcases h with ⟨k, hk, m, U, χ₀, χ₁, hχ₀, hχ₁, E₀, E₁,
    hE₀, hE₁, hEorth, hCov₀, hCov₁, P, Q, _, _⟩
  exact ⟨k, hk, m, U, χ₀, χ₁, hχ₀, hχ₁, E₀, E₁,
    hE₀, hE₁, hEorth, hCov₀, hCov₁, P, ⟨Q.toPointwise⟩⟩

/-- Symmetry of `IsSamePointwiseExactMPSGappedPhase`. -/
theorem IsSamePointwiseExactMPSGappedPhase.symm {G : Type} [Group G] {d₀ d₁ D₀ D₁ : ℕ}
    {A₀ : MPSTensor d₀ D₀} {A₁ : MPSTensor d₁ D₁}
    {U₀ : G →* Matrix.unitaryGroup (Fin d₀) ℂ}
    {U₁ : G →* Matrix.unitaryGroup (Fin d₁) ℂ}
    (h : IsSamePointwiseExactMPSGappedPhase A₀ A₁ U₀ U₁) :
    IsSamePointwiseExactMPSGappedPhase A₁ A₀ U₁ U₀ := by
  rcases h with ⟨k, hk, m, U, χ₀, χ₁, hχ₀, hχ₁, E₀, E₁,
    hE₀, hE₁, hEorth, hCov₀, hCov₁, P, ⟨Q⟩⟩
  have hEorth' : E₁ᴴ * E₀ = 0 := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_zero] using congrArg Matrix.conjTranspose hEorth
  exact ⟨k, hk, m, U, χ₁, χ₀, hχ₁, hχ₀, E₁, E₀,
    hE₁, hE₀, hEorth', hCov₁, hCov₀, P.reverse, ⟨Q.reverse⟩⟩

/-- Multiplying the first endpoint physical action by a unit-modulus character
preserves `IsSamePointwiseExactMPSGappedPhase`. -/
theorem IsSamePointwiseExactMPSGappedPhase.of_smul_left {G : Type} [Group G] {d₀ d₁ D₀ D₁ : ℕ}
    {A₀ : MPSTensor d₀ D₀} {A₁ : MPSTensor d₁ D₁}
    {U₀ U₀' : G →* Matrix.unitaryGroup (Fin d₀) ℂ}
    {U₁ : G →* Matrix.unitaryGroup (Fin d₁) ℂ}
    (χ : G →* ℂ) (hχ : ∀ g, ‖χ g‖ = 1)
    (hU : ∀ g, (U₀' g : Matrix (Fin d₀) (Fin d₀) ℂ) = χ g • (U₀ g : Matrix (Fin d₀) (Fin d₀) ℂ))
    (h : IsSamePointwiseExactMPSGappedPhase A₀ A₁ U₀ U₁) :
    IsSamePointwiseExactMPSGappedPhase A₀ A₁ U₀' U₁ := by
  rcases h with ⟨k, hk, m, U, χ₀, χ₁, hχ₀, hχ₁, E₀, E₁,
    hE₀, hE₁, hEorth, hCov₀, hCov₁, P, hQ⟩
  refine ⟨k, hk, m, U, χ₀ * (invMonoidHom.comp χ) ^ k, χ₁, fun g ↦ ?_, hχ₁, E₀, E₁,
    hE₀, hE₁, hEorth, fun g ↦ ?_, hCov₁, P, hQ⟩
  · simp [hχ₀, hχ]
  · have hχne : χ g ≠ 0 := Complex.ne_zero_of_norm_eq_one (hχ g)
    rw [hCov₀ g, hU g, blockKron_smul, smul_smul]
    congr 2
    simp only [MonoidHom.mul_apply, MonoidHom.pow_apply, MonoidHom.comp_apply,
      invMonoidHom_apply, inv_pow]
    rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero k hχne), mul_one]

/-! ### Auxiliary lemmas for pointwise ground paths -/

private theorem samePositiveMpvRay_of_forall_ge_two_isInjective {d D E : ℕ} [NeZero D] [NeZero E]
    {A : MPSTensor d D} {B : MPSTensor d E} (hA : Kraus.IsInjective A) (hB : Kraus.IsInjective B)
    (hSpan : ∀ N : ℕ, 2 ≤ N →
      Submodule.span ℂ {(mpv A : (Fin N → Fin d) → ℂ)} =
        Submodule.span ℂ {(mpv B : (Fin N → Fin d) → ℂ)}) :
    SamePositiveMpvRay A B := by
  have hScalar : ∀ N : ℕ, 2 ≤ N → ∃ c : ℂ, c ≠ 0 ∧ ∀ σ : Fin N → Fin d, mpv B σ = c * mpv A σ := by
    intro N hN
    obtain ⟨σ, hσ⟩ := exists_mpv_ne_zero_of_isInjective hA (by omega : 0 < N)
    have hmemA : (mpv A : (Fin N → Fin d) → ℂ) ∈
        Submodule.span ℂ {(mpv B : (Fin N → Fin d) → ℂ)} :=
      hSpan N hN ▸ Submodule.mem_span_singleton_self _
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmemA
    have hmemB : (mpv B : (Fin N → Fin d) → ℂ) ∈
        Submodule.span ℂ {(mpv A : (Fin N → Fin d) → ℂ)} :=
      (hSpan N hN).symm ▸ Submodule.mem_span_singleton_self _
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmemB
    refine ⟨c, ?_, fun τ ↦ (congrFun hc τ).symm⟩
    intro hzero
    have hBzero : (mpv B : (Fin N → Fin d) → ℂ) = 0 := by
      simpa only [hzero, zero_smul] using hc.symm
    exact hσ (by simpa only [hBzero, smul_zero, Pi.zero_apply] using congrFun ha.symm σ)
  obtain ⟨a₂, ha₂, h₂⟩ := hScalar 2 le_rfl
  obtain ⟨a₃, ha₃, h₃⟩ := hScalar 3 (by decide)
  have hpair : ∀ i j, Matrix.trace (B i * B j) = a₂ * Matrix.trace (A i * A j) := fun i j ↦ by
    simpa [mpv, coeff, Kraus.evalWord_cons, Kraus.evalWord_nil] using h₂ ![i, j]
  have htriple : ∀ i j k, Matrix.trace (B i * B j * B k) =
      a₃ * Matrix.trace (A i * A j * A k) := fun i j k ↦ by
    simpa [mpv, coeff, Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_assoc] using
      h₃ ![i, j, k]
  have hDE : D = E := bondDimension_eq_of_twoSite_trace_eq hA hB a₂ ha₂ hpair
  subst E
  have hGauge := gaugeEquiv_smul_of_two_three_trace_eq hA hB a₂ a₃ ha₂ ha₃ hpair htriple
  exact samePositiveMpvRay_of_smul_gaugeEquiv (a₃ / a₂) (div_ne_zero ha₃ ha₂) hGauge

private theorem ground_line_span_eq_of_same_min {α : Type*} [Fintype α] [DecidableEq α]
    {H : Matrix α α ℂ} {E E' : ℝ}
    (hEmem : (E : ℂ) ∈ spectrum ℂ H) (hEmin : ∀ z ∈ spectrum ℂ H, E ≤ z.re)
    (hE'mem : (E' : ℂ) ∈ spectrum ℂ H) (hE'min : ∀ z ∈ spectrum ℂ H, E' ≤ z.re)
    {v w : EuclideanSpace ℂ α}
    (hv : LinearMap.ker (Matrix.toEuclideanLin (H - (E : ℂ) • 1)) = Submodule.span ℂ {v})
    (hw : LinearMap.ker (Matrix.toEuclideanLin (H - (E' : ℂ) • 1)) = Submodule.span ℂ {w}) :
    Submodule.span ℂ {v} = Submodule.span ℂ {w} := by
  have hEE' : E = E' := le_antisymm
    (by simpa only [Complex.ofReal_re] using hEmin _ hE'mem)
    (by simpa only [Complex.ofReal_re] using hE'min _ hEmem)
  subst hEE'
  exact hv.symm.trans hw

private theorem span_mpv_eq_of_span_euclidean_eq {d N : ℕ} {u v : (Fin N → Fin d) → ℂ}
    (h : Submodule.span ℂ {(WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)).symm u} =
      Submodule.span ℂ {(WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)).symm v}) :
    Submodule.span ℂ {u} = Submodule.span ℂ {v} := by
  have hmap := congrArg (Submodule.map (WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)).toLinearMap) h
  simpa only [Submodule.map_span, Set.image_singleton, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply] using hmap

private theorem parent_ground_line_spec {d D N : ℕ} [NeZero D]
    (A : MPSTensor d D) (hA : Kraus.IsInjective A) (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    (0 : ℂ) ∈ spectrum ℂ (Interaction.translationInvariant N
        (LinearMap.toMatrix' (parentInteraction A 2))).hamiltonian ∧
      (∀ z ∈ spectrum ℂ (Interaction.translationInvariant N
        (LinearMap.toMatrix' (parentInteraction A 2))).hamiltonian, (0 : ℝ) ≤ z.re) ∧
      LinearMap.ker (Matrix.toEuclideanLin ((Interaction.translationInvariant N
        (LinearMap.toMatrix' (parentInteraction A 2))).hamiltonian - (0 : ℂ) • 1)) =
        Submodule.span ℂ {(WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)).symm (mpv A)} := by
  have : NeZero N := ⟨by omega⟩
  have hpos : (Interaction.translationInvariant N
      (LinearMap.toMatrix' (parentInteraction A 2))).hamiltonian.PosSemidef :=
    posSemidef_hamiltonian_parentRingInteraction A 2 N
  have hker := hamiltonian_translationInvariant_parent_groundSpace_eq_span_mpv A hA hN
  obtain ⟨σ, hσ⟩ := exists_mpv_ne_zero_of_isInjective hA (by omega : 0 < N)
  have hne : (WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)).symm (mpv A) ≠ 0 := by
    intro hz
    have h0 := congrArg (WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)) hz
    simp only [map_zero, LinearEquiv.apply_symm_apply] at h0
    exact hσ (congrFun h0 σ)
  have h0mem : (0 : ℂ) ∈ spectrum ℂ (Interaction.translationInvariant N
      (LinearMap.toMatrix' (parentInteraction A 2))).hamiltonian := by
    rw [← Matrix.hasEigenvalue_toEuclideanLin_iff_mem_spectrum]
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hne⟩
    rw [Module.End.mem_eigenspace_iff, zero_smul]
    apply LinearMap.mem_ker.mp
    rw [hker]
    exact Submodule.mem_span_singleton_self _
  refine ⟨h0mem, fun z hz ↦ ?_, by simpa only [zero_smul, sub_zero] using hker⟩
  have hznn : (0 : ℂ) ≤ z := (Matrix.posSemidef_iff_isHermitian_and_spectrum_nonneg.mp hpos).2 hz
  simpa only [RCLike.re_eq_complex_re] using (RCLike.nonneg_iff.mp hznn).1

/-! ### Uniform transfer bound, character, and constant virtual class -/

section PointwiseTransferL2

open scoped Matrix.Norms.L2Operator

private theorem exists_uniform_unital_transfer_bound_pointwise {G : Type} [Group G] {d : ℕ}
    {U : G →* Matrix.unitaryGroup (Fin d) ℂ}
    {h₀ h₁ : MPOTensor.ChainOperator d 2}
    {P : SymmetricGappedInteractionPath U h₀ h₁}
    (Q : PointwiseExactMPSGroundPath P)
    (Dγ : unitInterval → ℕ) (hDγ : ∀ t, 0 < Dγ t) (hBoundγ : ∀ t, Dγ t ≤ Q.bondDimension)
    (Bγ : ∀ t, MPSTensor d (Dγ t))
    (hBγInj : ∀ t, Kraus.IsInjective (Bγ t)) (hBγU : ∀ t, Kraus.IsUnital (Bγ t))
    (hBγGL : ∀ (t : unitInterval) (N : ℕ) (_hN : 2 ≤ N),
      haveI : NeZero N := ⟨by omega⟩; ∃ E : ℝ,
        (E : ℂ) ∈ spectrum ℂ
            (Interaction.translationInvariant N (P.interaction t)).hamiltonian ∧
        (∀ z ∈ spectrum ℂ
            (Interaction.translationInvariant N (P.interaction t)).hamiltonian,
          E ≤ z.re) ∧
        LinearMap.ker (Matrix.toEuclideanLin
          ((Interaction.translationInvariant N (P.interaction t)).hamiltonian -
            (E : ℂ) • 1)) =
          Submodule.span ℂ
            {(WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)).symm (mpv (Bγ t))}) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
      ∀ t : unitInterval, ∀ z ∈ spectrum ℂ (Kraus.transferMap (Bγ t)), z ≠ 1 → ‖z‖ ≤ q := by
  classical
  let Qgapped : GappedMPSGroundLinePath d :=
    { interaction := P.interaction
      hermitian := P.hermitian
      norm_le_one := P.norm_le_one
      gap := P.gap
      bondDimension := Q.bondDimension
      tensor := fun γ ↦ if hγ : γ ∈ Set.Icc (0 : ℝ) 1 then
        padZeroTensor (M := Q.bondDimension) (Bγ ⟨γ, hγ⟩) else 0
      nonzero := fun γ hγ N hN ↦ by
        simp only [dite_eq_left hγ]
        rw [mpv_padZeroTensor (hBoundγ ⟨γ, hγ⟩) (Bγ ⟨γ, hγ⟩) (by omega)]
        let : NeZero (Dγ ⟨γ, hγ⟩) := ⟨(hDγ ⟨γ, hγ⟩).ne'⟩
        obtain ⟨σ, hσ⟩ := exists_mpv_ne_zero_of_isInjective (hBγInj ⟨γ, hγ⟩) (by omega : 0 < N)
        exact fun hz ↦ hσ (congrFun hz σ)
      ground_line := fun γ hγ N hN ↦ by
        simp only [dite_eq_left hγ]
        rw [mpv_padZeroTensor (hBoundγ ⟨γ, hγ⟩) (Bγ ⟨γ, hγ⟩) (by omega)]
        exact hBγGL ⟨γ, hγ⟩ N hN }
  obtain ⟨K, κ, _, hκ, hEst⟩ := Qgapped.exists_uniform_ray_window_correlation_bound
  refine ⟨Real.exp (-κ), (Real.exp_pos _).le, Real.exp_lt_one_iff.mpr (neg_neg_of_pos hκ), ?_⟩
  intro t z hz hzne
  let : NeZero (Dγ t) := ⟨(hDγ t).ne'⟩
  obtain ⟨Btp, ρtp, _, hBtp, hTP, hρtp, hfix, htr, hRaytp, hSpecEq⟩ :=
    exists_tpGauge_of_isInjective_unital (hBγInj t) (hBγU t)
  rw [hSpecEq] at hz
  have hRayQ : SamePositiveMpvRay (Qgapped.tensor t) Btp := by
    have hQt : Qgapped.tensor t = padZeroTensor (M := Q.bondDimension) (Bγ t) := by
      dsimp only [Qgapped]
      exact dite_eq_left t.property
    rw [hQt]
    exact (samePositiveMpvRay_padZeroTensor (hBoundγ t) (Bγ t)).trans hRaytp
  apply norm_transfer_spectrum_le_of_finite_mpvConnectedCorrelator_bound
    zero_lt_one (Kraus.isNBlkInjective_one_of_isInjective hBtp) hTP hρtp hfix htr
    (Real.exp_pos _) ?_ hz hzne
  intro X Y
  refine ⟨K * ((1 : ℝ) + 1) * ‖X‖ * ‖Y‖, 1, fun s hs ↦ ?_⟩
  filter_upwards [eventually_ge_atTop s] with n hn
  have h := hEst t t.property (Dγ t) Btp hRayQ 1 zero_lt_one X Y s hs n hn
  simpa only [Nat.cast_one, ← Real.exp_natCast_mul, mul_comm (s : ℝ) (-κ)] using h

end PointwiseTransferL2

section PointwiseAnalysis

open scoped Matrix.Norms.Frobenius

private theorem exists_reindexed_injective_symmetry_tensor {G : Type} [Group G] {d D k : ℕ}
    (hDim : D = k) (A : MPSTensor d D) (hA : Kraus.IsInjective A) (hAU : Kraus.IsUnital A)
    (q : ℝ) (hSpec : ∀ z ∈ spectrum ℂ (Kraus.transferMap A), z ≠ 1 → ‖z‖ ≤ q)
    (U : G →* Matrix.unitaryGroup (Fin d) ℂ) {ω : ScalarCocycle G}
    (ρ : ProjectiveRepresentation (D := D) ω)
    (hρ : ∀ g, (ρ.X g : Matrix (Fin D) (Fin D) ℂ) ∈ Matrix.unitaryGroup _ ℂ)
    (hCov : ∀ g, rotatePhysical (U g) A = fun i ↦
      (ρ.X (g⁻¹) : Matrix (Fin D) (Fin D) ℂ) * A i *
        (ρ.X (g⁻¹) : Matrix (Fin D) (Fin D) ℂ)ᴴ) :
    ∃ (B : MPSTensor d k) (V : ProjectiveRepresentation (D := k) ω),
      Kraus.IsInjective B ∧ Kraus.IsUnital B ∧
      (∀ N : ℕ, 2 ≤ N → Submodule.span ℂ {(mpv B : (Fin N → Fin d) → ℂ)} =
        Submodule.span ℂ {(mpv A : (Fin N → Fin d) → ℂ)}) ∧
      (∀ z ∈ spectrum ℂ (Kraus.transferMap B), z ≠ 1 → ‖z‖ ≤ q) ∧
      (∀ g, (V.X g : Matrix (Fin k) (Fin k) ℂ) ∈ Matrix.unitaryGroup _ ℂ) ∧
      (∀ g, rotatePhysical (U g) B = fun i ↦
        (V.X (g⁻¹) : Matrix (Fin k) (Fin k) ℂ) * B i *
          (V.X (g⁻¹) : Matrix (Fin k) (Fin k) ℂ)ᴴ) := by
  subst hDim
  exact ⟨A, ρ, hA, hAU, fun _ _ ↦ rfl, hSpec, hρ, hCov⟩

/-- At each parameter, the unique ground lines are spanned by the periodic vectors of a
unital one-site injective tensor of bounded positive bond dimension. -/
private theorem exists_unital_ground_line_pointwise {G : Type} [Group G] {d : ℕ}
    {U : G →* Matrix.unitaryGroup (Fin d) ℂ}
    {h₀ h₁ : MPOTensor.ChainOperator d 2}
    {P : SymmetricGappedInteractionPath U h₀ h₁}
    (Q : PointwiseExactMPSGroundPath P) (γ : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ D : ℕ, 0 < D ∧ D ≤ Q.bondDimension ∧ ∃ B : MPSTensor d D,
      Kraus.IsInjective B ∧ Kraus.IsUnital B ∧
      ∀ (N : ℕ) (_hN : 2 ≤ N),
        haveI : NeZero N := ⟨by omega⟩; ∃ E : ℝ,
          (E : ℂ) ∈ spectrum ℂ
              (Interaction.translationInvariant N (P.interaction γ)).hamiltonian ∧
          (∀ z ∈ spectrum ℂ
              (Interaction.translationInvariant N (P.interaction γ)).hamiltonian,
            E ≤ z.re) ∧
          LinearMap.ker (Matrix.toEuclideanLin
            ((Interaction.translationInvariant N (P.interaction γ)).hamiltonian -
              (E : ℂ) • 1)) =
            Submodule.span ℂ
              {(WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)).symm (mpv B)} := by
  obtain ⟨D, hD, hBound, A, hA, hGL⟩ := Q.injective_ground_line γ hγ
  let : NeZero D := ⟨hD.ne'⟩
  obtain ⟨B, c, hc, hGauge, hB, hBU, _⟩ :=
    exists_unital_parent_representative_of_isInjective A hA
  have hRay := samePositiveMpvRay_of_smul_gaugeEquiv c hc hGauge
  have hBUnital : Kraus.IsUnital B := by
    change ∑ i, B i * (B i)ᴴ = 1
    simpa only [Kraus.transferMap_apply, Matrix.mul_one] using hBU
  refine ⟨D, hD, hBound, B, hB, hBUnital, fun N hN ↦ ?_⟩
  have : NeZero N := ⟨by omega⟩
  obtain ⟨E, hEmem, hEmin, hline⟩ := hGL N hN
  refine ⟨E, hEmem, hEmin, hline.trans ?_⟩
  have hmap := congrArg
    (Submodule.map (WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)).symm.toLinearMap)
    (hRay N (by omega))
  simpa only [Submodule.map_span, Set.image_singleton, LinearEquiv.coe_toLinearMap] using hmap

/-- On each ring of length at least two, the physical symmetry acts on the ground vectors
along the whole path by one common unit-modulus character. -/
private theorem exists_chain_character_pointwise {G : Type} [Group G] {d : ℕ}
    {U : G →* Matrix.unitaryGroup (Fin d) ℂ}
    {h₀ h₁ : MPOTensor.ChainOperator d 2}
    {P : SymmetricGappedInteractionPath U h₀ h₁}
    (Dγ : unitInterval → ℕ) (Bγ : ∀ t, MPSTensor d (Dγ t))
    (hBγGL : ∀ (t : unitInterval) (N : ℕ) (_hN : 2 ≤ N),
      haveI : NeZero N := ⟨by omega⟩; ∃ E : ℝ,
        (E : ℂ) ∈ spectrum ℂ
            (Interaction.translationInvariant N (P.interaction t)).hamiltonian ∧
        (∀ z ∈ spectrum ℂ
            (Interaction.translationInvariant N (P.interaction t)).hamiltonian,
          E ≤ z.re) ∧
        LinearMap.ker (Matrix.toEuclideanLin
          ((Interaction.translationInvariant N (P.interaction t)).hamiltonian -
            (E : ℂ) • 1)) =
          Submodule.span ℂ
            {(WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)).symm (mpv (Bγ t))})
    (N : ℕ) (hN : 2 ≤ N) :
    ∃ c : G →* ℂ, (∀ g, ‖c g‖ = 1) ∧
      ∀ t : unitInterval, ∀ g : G, ∀ σ : Fin N → Fin d,
        mpv (twistedTensor (Bγ t) ((Matrix.unitaryGroup (Fin d) ℂ).subtype.comp U) g) σ =
          c g * mpv (Bγ t) σ := by
  let : NeZero N := ⟨by omega⟩
  let Hpath : unitInterval → Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ :=
    fun t ↦ (Interaction.translationInvariant N (P.interaction t)).hamiltonian
  have hHcont : Continuous Hpath :=
    (Interaction.continuous_hamiltonian_translationInvariant 2 N).comp P.continuous.domRestrict
  have hHerm : ∀ t, (Hpath t).IsHermitian := fun t ↦
    Interaction.isHermitian_hamiltonian
      (Interaction.isHermitian_translationInvariant_term (P.hermitian t t.property))
  choose E hEmem hEmin hline using fun t ↦ hBγGL t N hN
  let V : G →* Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ :=
    { toFun := fun g ↦ Matrix.piKronecker fun _ : Fin N ↦ (U g : Matrix (Fin d) (Fin d) ℂ)
      map_one' := by simp
      map_mul' := fun g h ↦ by simp only [map_mul, Submonoid.coe_mul, ← Matrix.piKronecker_mul] }
  have hV : ∀ g, V g ∈ Matrix.unitaryGroup (Fin N → Fin d) ℂ := fun g ↦
    Matrix.mem_unitaryGroup_iff'.mpr
      (Matrix.IsIsometry.piKronecker fun _ ↦
        Matrix.mem_unitaryGroup_iff'.mp (SetLike.coe_mem (U g)))
  obtain ⟨c, hcNorm, hcEig⟩ := exists_constant_character_of_continuous_unique_groundLine
    Hpath hHcont hHerm E hEmem hEmin
    (fun t ↦ (WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)).symm (mpv (Bγ t))) hline
    V hV (fun t g ↦ P.symmetric t t.property g N hN)
  refine ⟨c, hcNorm, fun t g σ ↦ ?_⟩
  have h := congrArg (fun x : EuclideanSpace ℂ (Fin N → Fin d) ↦ x σ) (hcEig t g)
  change ((Matrix.piKronecker fun _ : Fin N ↦
    (U g : Matrix (Fin d) (Fin d) ℂ)) *ᵥ mpv (Bγ t)) σ = c g * mpv (Bγ t) σ at h
  rw [mpv_twistedTensor_eq_piKronecker_mulVec]
  exact h

/-- A one-site injective unital tensor has a positive definite fixed point of trace one
of its adjoint transfer map. -/
private theorem exists_posDef_trace_one_adjoint_fixedPoint {d k : ℕ} [NeZero k]
    {C : MPSTensor d k} (hC : Kraus.IsInjective C) (hCU : Kraus.IsUnital C) :
    ∃ σ : Matrix (Fin k) (Fin k) ℂ,
      σ.PosDef ∧ σ.trace = 1 ∧ Kraus.adjointMap C σ = σ := by
  obtain ⟨Λ, hΛ, hΛfix⟩ := exists_posDef_adjoint_fixedPoint_of_isInjective_unital
    hC (Kraus.map_one_of_isUnital _ hCU)
  have hfix : Kraus.adjointMap C Λ = Λ := by
    simpa only [Kraus.transferMap, Kraus.mapLM_apply, Kraus.map_apply,
      Matrix.conjTranspose_conjTranspose, Kraus.adjointMap_apply] using hΛfix
  have htr : 0 < Λ.trace := hΛ.trace_pos
  refine ⟨Λ.trace⁻¹ • Λ, hΛ.smul (inv_pos.mpr htr), ?_, ?_⟩
  · rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ htr.ne']
  · rw [Kraus.adjointMap_smul, hfix]

/-- The transfer map depends continuously on the tensor. -/
private theorem continuous_transferMap_toContinuousLinearMap {d k : ℕ} :
    Continuous (fun A : MPSTensor d k ↦ (Kraus.transferMap A).toContinuousLinearMap) := by
  refine continuous_clm_apply.mpr fun X ↦ ?_
  change Continuous (fun A : MPSTensor d k ↦ ∑ i : Fin d, A i * X * (A i)ᴴ)
  fun_prop

/-- A `PointwiseExactMPSGroundPath` has a single constant virtual cohomology
class along `[0, 1]`, without assuming continuous ambient tensors.
Source: arXiv:1010.3732, Section II.F.2, lines 923–991, and Appendix C,
lines 2653–2717. -/
theorem PointwiseExactMPSGroundPath.exists_constant_virtual_class
    {G : Type} [Group G] {d : ℕ}
    {U : G →* Matrix.unitaryGroup (Fin d) ℂ}
    {h₀ h₁ : MPOTensor.ChainOperator d 2}
    {P : SymmetricGappedInteractionPath U h₀ h₁}
    (Q : PointwiseExactMPSGroundPath P) :
    ∃ χ : G →* ℂ, ∃ hχ : ∀ g, ‖χ g‖ = 1,
    ∃ D : unitInterval → ℕ, ∃ A : ∀ t, MPSTensor d (D t),
    ∃ ω : unitInterval → ScalarCocycle G,
    ∃ ρ : ∀ t, ProjectiveRepresentation (D := D t) (ω t),
    ∃ hω : ∀ t, groupCohomology.IsMulCocycle₂ (ω t),
      (∀ t, 0 < D t ∧ D t ≤ Q.bondDimension) ∧
      (∀ t, Kraus.IsInjective (A t) ∧ Kraus.IsUnital (A t)) ∧
      (∀ (t : unitInterval) (N : ℕ) (_hN : 2 ≤ N),
        haveI : NeZero N := ⟨by omega⟩; ∃ E : ℝ,
          (E : ℂ) ∈ spectrum ℂ
              (Interaction.translationInvariant N (P.interaction t)).hamiltonian ∧
          (∀ z ∈ spectrum ℂ
              (Interaction.translationInvariant N (P.interaction t)).hamiltonian,
            E ≤ z.re) ∧
          LinearMap.ker (Matrix.toEuclideanLin
            ((Interaction.translationInvariant N (P.interaction t)).hamiltonian -
              (E : ℂ) • 1)) =
            Submodule.span ℂ
              {(WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)).symm (mpv (A t))}) ∧
      (∀ t g, ((ρ t).X g : Matrix (Fin (D t)) (Fin (D t)) ℂ) ∈
        Matrix.unitaryGroup _ ℂ) ∧
      (∀ t g, rotatePhysical (physicalCharacterUntwist χ hχ U g) (A t) = fun i ↦
        ((ρ t).X (g⁻¹) : Matrix (Fin (D t)) (Fin (D t)) ℂ) * A t i *
          ((ρ t).X (g⁻¹) : Matrix (Fin (D t)) (Fin (D t)) ℂ)ᴴ) ∧
      ∀ s t, groupCohomology.H2π (Rep.ofMulDistribMulAction G ℂˣ)
          (groupCohomology.cocyclesOfIsMulCocycle₂ (hω t)) =
        groupCohomology.H2π (Rep.ofMulDistribMulAction G ℂˣ)
          (groupCohomology.cocyclesOfIsMulCocycle₂ (hω s)) := by
  classical
  -- Step 1: Choose pointwise unital one-site injective ground-line representatives.
  choose Dγ hDγ hBoundγ Bγ hBγInj hBγU hBγGL using fun t : unitInterval ↦
    exists_unital_ground_line_pointwise Q t t.property
  -- Step 2: Uniform transfer bound `q < 1` via zero-padded `GappedMPSGroundLinePath`.
  obtain ⟨q, hq, hqOne, hSpecB⟩ := exists_uniform_unital_transfer_bound_pointwise
    Q Dγ hDγ hBoundγ Bγ hBγInj hBγU hBγGL
  -- Step 3: Common unitary physical character without continuous tensors.
  let Umat : G →* Matrix (Fin d) (Fin d) ℂ := (Matrix.unitaryGroup (Fin d) ℂ).subtype.comp U
  choose! c hcNorm hC using exists_chain_character_pointwise Dγ Bγ hBγGL
  let : NeZero (Dγ 0) := ⟨(hDγ 0).ne'⟩
  obtain ⟨χ, hχnorm, hχ, _⟩ := exists_character_sameMPV_smul_of_mpv_eq_smul_from_two
    (fun g ↦ twistedTensor (Bγ 0) Umat g) (hBγInj 0) c (fun g N hN ↦ hC N hN 0 g) hcNorm
  let V := physicalCharacterUntwist χ hχnorm U
  have hSym : ∀ t : unitInterval,
      IsOnSiteSymmetric (Bγ t) ((Matrix.unitaryGroup (Fin d) ℂ).subtype.comp V) := by
    intro t
    let : NeZero (Dγ t) := ⟨(hDγ t).ne'⟩
    obtain ⟨χt, _, hχt, hSame⟩ := exists_character_sameMPV_smul_of_mpv_eq_smul_from_two
      (fun g ↦ twistedTensor (Bγ t) Umat g) (hBγInj t) c (fun g N hN ↦ hC N hN t g) hcNorm
    have heq : χt = χ := MonoidHom.ext fun g ↦ (hχt g).trans (hχ g).symm
    simp only [heq] at hSame
    exact isOnSiteSymmetric_physicalCharacterUntwist χ hχnorm U (Bγ t) hSame
  -- Step 4: Unitary virtual projective representations at every parameter.
  have hVirtual : ∀ t : unitInterval, ∃ ω : ScalarCocycle G,
      ∃ ρ : ProjectiveRepresentation (D := Dγ t) ω,
        (∀ g, (ρ.X g : Matrix (Fin (Dγ t)) (Fin (Dγ t)) ℂ) ∈ Matrix.unitaryGroup _ ℂ) ∧
        ∀ g, rotatePhysical (V g) (Bγ t) = fun i ↦
          (ρ.X (g⁻¹) : Matrix (Fin (Dγ t)) (Fin (Dγ t)) ℂ) * Bγ t i *
            (ρ.X (g⁻¹) : Matrix (Fin (Dγ t)) (Fin (Dγ t)) ℂ)ᴴ := by
    intro t
    let : NeZero (Dγ t) := ⟨(hDγ t).ne'⟩
    obtain ⟨ω, ρ, hρ, hCov⟩ := exists_unitary_virtualRep_polarDeformation
      (Bγ t) (hBγInj t) (Kraus.map_one_of_isUnital _ (hBγU t)) V (hSym t)
    refine ⟨ω, ρ, hρ, fun g ↦ funext fun i ↦ ?_⟩
    have h := hCov 1 g i
    simp only [polarDeformation_one] at h
    rw [Matrix.coe_gl_inv_eq_conjTranspose_of_mem_unitaryGroup _ (hρ _)] at h
    exact h
  choose ω ρ hρ hCov using hVirtual
  let hω : ∀ t, groupCohomology.IsMulCocycle₂ (ω t) :=
    fun t ↦ ScalarCocycle.isMulCocycle₂_of_projRep (ρ t) (hDγ t)
  refine ⟨χ, hχnorm, Dγ, Bγ, ω, ρ, hω, fun t ↦ ⟨hDγ t, hBoundγ t⟩,
    fun t ↦ ⟨hBγInj t, hBγU t⟩, hBγGL, hρ, hCov, ?_⟩
  -- Step 5: Local constancy of `[ω t]` via compactness + `span_eq_of_tendsto_groundSpace`.
  intro s_pt t_pt
  apply (ScalarCohomology.H2π_eq_iff_isMulCoboundary₂_div (hω t_pt) (hω s_pt)).mpr
  refine TNLean.Algebra.isMulCoboundary₂_div_of_eventually_at_all_points ω ?_ t_pt s_pt
  intro t₀
  by_contra hNot
  obtain ⟨x, hx, hBad⟩ := exists_seq_forall_of_frequently
    (show ∃ᶠ t in 𝓝 t₀, ¬ groupCohomology.IsMulCoboundary₂ (ω t / ω t₀) from
      not_eventually.mp hNot)
  let dim : ℕ → Fin (Q.bondDimension + 1) :=
    fun n ↦ ⟨Dγ (x n), Nat.lt_succ_of_le (hBoundγ (x n))⟩
  obtain ⟨⟨k, hkBound⟩, hInfinite⟩ := Finite.exists_infinite_fiber dim
  have hInfinite' : {n | dim n = ⟨k, hkBound⟩}.Infinite := Set.infinite_coe_iff.mp hInfinite
  let φ : ℕ → ℕ := Nat.nth (fun n ↦ dim n = ⟨k, hkBound⟩)
  have hφ : StrictMono φ := Nat.nth_strictMono hInfinite'
  let s := x ∘ φ
  have hs : Tendsto s atTop (𝓝 t₀) := hx.comp hφ.tendsto_atTop
  have hDim : ∀ n, Dγ (s n) = k := fun n ↦
    congrArg Fin.val (Nat.nth_mem_of_infinite hInfinite' n)
  have hkPos : 0 < k := by rw [← hDim 0]; exact hDγ (s 0)
  let : NeZero k := ⟨hkPos.ne'⟩
  let : NeZero (Dγ t₀) := ⟨(hDγ t₀).ne'⟩
  have hReidx : ∀ n, ∃ (C : MPSTensor d k) (ρC : ProjectiveRepresentation (D := k) (ω (s n))),
      Kraus.IsInjective C ∧ Kraus.IsUnital C ∧
      (∀ N : ℕ, 2 ≤ N → Submodule.span ℂ {(mpv C : (Fin N → Fin d) → ℂ)} =
        Submodule.span ℂ {(mpv (Bγ (s n)) : (Fin N → Fin d) → ℂ)}) ∧
      (∀ z ∈ spectrum ℂ (Kraus.transferMap C), z ≠ 1 → ‖z‖ ≤ q) ∧
      (∀ g, (ρC.X g : Matrix (Fin k) (Fin k) ℂ) ∈ Matrix.unitaryGroup _ ℂ) ∧
      (∀ g, rotatePhysical (V g) C = fun i ↦
        (ρC.X (g⁻¹) : Matrix (Fin k) (Fin k) ℂ) * C i *
          (ρC.X (g⁻¹) : Matrix (Fin k) (Fin k) ℂ)ᴴ) := fun n ↦
    exists_reindexed_injective_symmetry_tensor (hDim n) (Bγ (s n)) (hBγInj (s n)) (hBγU (s n))
      q (hSpecB (s n)) V (ρ (s n)) (hρ (s n)) (hCov (s n))
  choose C ρC hCInj hCU hCRay hCSpec hρC hCCov using hReidx
  choose σ hσ hσTrace hσFix using fun n ↦
    exists_posDef_trace_one_adjoint_fixedPoint (hCInj n) (hCU n)
  obtain ⟨b, τ, hbU, hτ, hτFix, ψ, hψ, hConv, _⟩ :=
    exists_subsequence_unital_stationary_limit C σ hCU
      (fun n ↦ ⟨(hσ n).posSemidef, hσTrace n⟩) hσFix
  let f : ℕ → Matrix (Fin k) (Fin k) ℂ →L[ℂ] Matrix (Fin k) (Fin k) ℂ :=
    fun n ↦ (Kraus.transferMap (C (ψ n))).toContinuousLinearMap
  let f₀ : Matrix (Fin k) (Fin k) ℂ →L[ℂ] Matrix (Fin k) (Fin k) ℂ :=
    (Kraus.transferMap b).toContinuousLinearMap
  have hf : Tendsto f atTop (𝓝 f₀) :=
    continuous_transferMap_toContinuousLinearMap.continuousAt.tendsto.comp hConv
  have hFix : ∀ n, f n 1 = 1 := fun n ↦ Kraus.map_one_of_isUnital _ (hCU (ψ n))
  have hSimple : ∀ n, (f n : Module.End ℂ (Matrix (Fin k) (Fin k) ℂ)).charpoly.rootMultiplicity
      1 = 1 := fun n ↦
    simple_fixedEigenvalue_of_unital_positive _ (Kraus.isPositiveMap_mapLM _)
      (Kraus.map_one_of_isUnital _ (hCU (ψ n)))
      (finrank_eigenspace_eq_one_of_irreducible_positive (Kraus.mapLM _)
        (Kraus.isPositiveMap_mapLM _) (Kraus.injective_implies_irreducibleCP _ (hCInj (ψ n)))
        zero_le_one Matrix.PosDef.one (by
          simpa only [Kraus.mapLM_apply, Complex.ofReal_one, one_smul] using
            Kraus.map_one_of_isUnital _ (hCU (ψ n))))
  have hbDim : Module.finrank ℂ (Module.End.eigenspace (Kraus.transferMap b) 1) = 1 := by
    have hEq := ContinuousLinearMap.eigenspace_one_limit_eq_span_of_uniform_spectrum_bound
      f f₀ hf (1 : Matrix (Fin k) (Fin k) ℂ) one_ne_zero hFix hSimple q hqOne
      (fun n ↦ hCSpec (ψ n))
    change Module.End.eigenspace (Kraus.transferMap b) 1 =
      Submodule.span ℂ {(1 : Matrix (Fin k) (Fin k) ℂ)} at hEq
    rw [hEq]
    exact finrank_span_singleton one_ne_zero
  have hbSpec := ContinuousLinearMap.spectrum_limit_norm_le_of_uniform_nontrivial_bound
    f f₀ hf 1 one_ne_zero hFix hSimple q (fun n ↦ hCSpec (ψ n))
  obtain ⟨E, Kiso, hKiso, hSupport⟩ := hτ.1.isOrthogonalProjection_supportProj.exists_range_isometry
  let Csupp : MPSTensor d E := fun i ↦ Kisoᴴ * b i * Kiso
  have hbnorm := norm_mpvState_tendsto_one_of_transfer_spectrum b hbU hbDim q hq hqOne hbSpec
  have hbnz : ∀ᶠ N in atTop, (mpv b : (Fin N → Fin d) → ℂ) ≠ 0 := by
    filter_upwards [(tendsto_order.mp hbnorm).1 0 zero_lt_one] with N hN hzero
    have hs0 : mpvState b N = 0 := by
      ext σ0; simp only [mpvState_apply, hzero, Pi.zero_apply, PiLp.zero_apply]
    simp only [hs0, norm_zero, lt_self_iff_false] at hN
  have hSpan : ∀ᶠ N in atTop, Submodule.span ℂ {(mpv (Bγ t₀) : (Fin N → Fin d) → ℂ)} =
      Submodule.span ℂ {(mpv b : (Fin N → Fin d) → ℂ)} := by
    filter_upwards [hbnz, eventually_ge_atTop 2] with N hbN hN
    let : NeZero N := ⟨by omega⟩
    have hHtend : Tendsto (fun n ↦
        (Interaction.translationInvariant N (P.interaction (s (ψ n)))).hamiltonian)
        atTop (𝓝 (Interaction.translationInvariant N (P.interaction t₀)).hamiltonian) :=
      ((Interaction.continuous_hamiltonian_translationInvariant 2 N).comp
        P.continuous.domRestrict).continuousAt.tendsto.comp (hs.comp hψ.tendsto_atTop)
    have hMpvTend : Tendsto (fun n ↦
        (WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)).symm (mpv (C (ψ n))))
        atTop (𝓝 ((WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)).symm (mpv b))) :=
      (continuous_mpvES_family (id : MPSTensor d k → MPSTensor d k)
        continuous_id N).continuousAt.tendsto.comp hConv
    choose En hEnMem hEnMin hEnLine using fun n ↦ hBγGL (s (ψ n)) N hN
    obtain ⟨E₀, hE₀Mem, hE₀Min, hE₀Line⟩ := hBγGL t₀ N hN
    have huKer : ∀ n, (WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)).symm (mpv (C (ψ n))) ∈
        LinearMap.ker (Matrix.toEuclideanLin
          ((Interaction.translationInvariant N (P.interaction (s (ψ n)))).hamiltonian -
            (En n : ℂ) • 1)) := by
      intro n
      rw [hEnLine n]
      have hmap := congrArg
        (Submodule.map (WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)).symm.toLinearMap)
        (hCRay (ψ n) N hN)
      simp only [Submodule.map_span, Set.image_singleton, LinearEquiv.coe_toLinearMap] at hmap
      rw [← hmap]
      exact Submodule.mem_span_singleton_self _
    have hbESne : (WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)).symm (mpv b) ≠ 0 := by
      intro hz
      have h0 := congrArg (WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)) hz
      simp only [map_zero, LinearEquiv.apply_symm_apply] at h0
      exact hbN h0
    have hSpanES := span_eq_of_tendsto_groundSpace hHtend
      (fun n ↦ Interaction.isHermitian_hamiltonian
        (Interaction.isHermitian_translationInvariant_term (P.hermitian _ (s (ψ n)).property)))
      (Interaction.isHermitian_hamiltonian
        (Interaction.isHermitian_translationInvariant_term (P.hermitian _ t₀.property)))
      hEnMin hE₀Mem hE₀Min hMpvTend hbESne huKer hE₀Line
    exact span_mpv_eq_of_span_euclidean_eq hSpanES
  have hGood := eventually_cohomologousTo_of_tendsto_unital_periodic_lines
    (Bγ t₀) (hBγInj t₀) (hBγU t₀) (C ∘ ψ) b hConv (fun n ↦ hCU (ψ n)) hbU hbDim
    (σ ∘ ψ) (fun n ↦ hσ (ψ n)) (fun n ↦ hσTrace (ψ n)) (fun n ↦ hσFix (ψ n))
    τ hτ.1 hτ.2 hτFix Kiso hKiso hSupport Csupp (fun _ ↦ rfl) q hq hqOne
    (hSpecB t₀) hbSpec hSpan V (fun n ↦ ω (s (ψ n))) (ω t₀) (fun n ↦ ρC (ψ n)) (ρ t₀)
    (fun n ↦ hρC (ψ n)) (hρ t₀) (fun n ↦ hCCov (ψ n)) (hCov t₀)
  obtain ⟨n, hn⟩ := hGood.exists
  exact hBad (φ (ψ n)) ((ScalarCohomology.H2π_eq_iff_isMulCoboundary₂_div _ _).mp hn)

end PointwiseAnalysis

/-! ### Complete SPT classification without continuous tensor realization -/

/-- **Source-faithful converse obstruction (arXiv:1010.3732, Section II.F.2):**
any `IsSamePointwiseExactMPSGappedPhase` between one-site injective endpoints
forces equality of their virtual cohomology classes in `H²(G, ℂˣ)`, with no
continuous ambient tensor realization hypothesis. -/
theorem IsSamePointwiseExactMPSGappedPhase.cohomologousTo
    {G : Type} [Group G] {d₀ d₁ D₀ D₁ : ℕ} [NeZero D₀] [NeZero D₁]
    {A₀ : MPSTensor d₀ D₀} {A₁ : MPSTensor d₁ D₁}
    {U₀ : G →* Matrix.unitaryGroup (Fin d₀) ℂ}
    {U₁ : G →* Matrix.unitaryGroup (Fin d₁) ℂ}
    (hPhase : IsSamePointwiseExactMPSGappedPhase A₀ A₁ U₀ U₁)
    (hA₀ : Kraus.IsInjective A₀) (hA₁ : Kraus.IsInjective A₁)
    {ω₀ ω₁ : ScalarCocycle G}
    (ρ₀ : ProjectiveRepresentation (D := D₀) ω₀)
    (ρ₁ : ProjectiveRepresentation (D := D₁) ω₁)
    (hρ₀ : ∀ g i, twistedTensor A₀ ((Matrix.unitaryGroup (Fin d₀) ℂ).subtype.comp U₀) g i =
      (ρ₀.X (g⁻¹) : Matrix (Fin D₀) (Fin D₀) ℂ) * A₀ i *
        (((ρ₀.X (g⁻¹))⁻¹ : GL (Fin D₀) ℂ) : Matrix (Fin D₀) (Fin D₀) ℂ))
    (hρ₁ : ∀ g i, twistedTensor A₁ ((Matrix.unitaryGroup (Fin d₁) ℂ).subtype.comp U₁) g i =
      (ρ₁.X (g⁻¹) : Matrix (Fin D₁) (Fin D₁) ℂ) * A₁ i *
        (((ρ₁.X (g⁻¹))⁻¹ : GL (Fin D₁) ℂ) : Matrix (Fin D₁) (Fin D₁) ℂ)) :
    groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
      (ScalarCocycle.isMulCocycle₂_of_projRep ρ₁ (NeZero.pos D₁))) =
    groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
      (ScalarCocycle.isMulCocycle₂_of_projRep ρ₀ (NeZero.pos D₀))) := by
  obtain ⟨k, hk, m, U, χ₀, χ₁, hχ₀, hχ₁, E₀, E₁,
    hE₀, hE₁, _, hCov₀, hCov₁, P, ⟨Q⟩⟩ := hPhase
  let B₀ := rotatePhysical E₀ (Kraus.block A₀ k)
  let B₁ := rotatePhysical E₁ (Kraus.block A₁ k)
  have hB₀Inj : Kraus.IsInjective B₀ := isInjective_kraus_isometry _ E₀ hE₀
    ((Kraus.isNBlkInjective_iff_isInjective_block A₀ k).mp
      (Kraus.isNBlkInjective_of_le zero_lt_one (Kraus.isNBlkInjective_one_of_isInjective hA₀) hk))
  have hB₁Inj : Kraus.IsInjective B₁ := isInjective_kraus_isometry _ E₁ hE₁
    ((Kraus.isNBlkInjective_iff_isInjective_block A₁ k).mp
      (Kraus.isNBlkInjective_of_le zero_lt_one (Kraus.isNBlkInjective_one_of_isInjective hA₁) hk))
  obtain ⟨χ, hχ, D, A, ω, ρ, hω, hD, hA, hGL, hUnitary, hCov, hClass⟩ :=
    Q.exists_constant_virtual_class
  have : NeZero (D 0) := ⟨(hD 0).1.ne'⟩
  have : NeZero (D 1) := ⟨(hD 1).1.ne'⟩
  have hRay₀ : SamePositiveMpvRay B₀ (A 0) := by
    refine samePositiveMpvRay_of_forall_ge_two_isInjective hB₀Inj (hA 0).1 fun N hN ↦ ?_
    have : NeZero N := ⟨by omega⟩
    obtain ⟨E, hEmem, hEmin, hline⟩ := hGL 0 N hN
    have hPar := parent_ground_line_spec B₀ hB₀Inj hN
    have hP0 : P.interaction (0 : unitInterval) = LinearMap.toMatrix' (parentInteraction B₀ 2) :=
      P.interaction_zero
    rw [hP0] at hEmem hEmin hline
    exact span_mpv_eq_of_span_euclidean_eq
      (ground_line_span_eq_of_same_min hPar.1 hPar.2.1 hEmem hEmin hPar.2.2 hline)
  have hRay₁ : SamePositiveMpvRay B₁ (A 1) := by
    refine samePositiveMpvRay_of_forall_ge_two_isInjective hB₁Inj (hA 1).1 fun N hN ↦ ?_
    have : NeZero N := ⟨by omega⟩
    obtain ⟨E, hEmem, hEmin, hline⟩ := hGL 1 N hN
    have hPar := parent_ground_line_spec B₁ hB₁Inj hN
    have hP1 : P.interaction (1 : unitInterval) = LinearMap.toMatrix' (parentInteraction B₁ 2) :=
      P.interaction_one
    rw [hP1] at hEmem hEmin hline
    exact span_mpv_eq_of_span_euclidean_eq
      (ground_line_span_eq_of_same_min hPar.1 hPar.2.1 hEmem hEmin hPar.2.2 hline)
  have hInvCov : ∀ (t : unitInterval) g i,
      twistedTensor (A t) ((Matrix.unitaryGroup (Fin m) ℂ).subtype.comp
        (physicalCharacterUntwist χ hχ U)) g i =
      ((ρ t).X (g⁻¹) : Matrix (Fin (D t)) (Fin (D t)) ℂ) * A t i *
        ((((ρ t).X (g⁻¹))⁻¹ : GL (Fin (D t)) ℂ) : Matrix (Fin (D t)) (Fin (D t)) ℂ) := by
    intro t g i
    rw [Matrix.coe_gl_inv_eq_conjTranspose_of_mem_unitaryGroup _ (hUnitary t g⁻¹)]
    exact congrFun (hCov t g) i
  have hB₀Cov : ∀ g i, twistedTensor B₀ ((Matrix.unitaryGroup (Fin m) ℂ).subtype.comp
      (physicalCharacterUntwist χ₀ hχ₀ U)) g i =
      (ρ₀.X (g⁻¹) : Matrix (Fin D₀) (Fin D₀) ℂ) * B₀ i *
        (((ρ₀.X (g⁻¹))⁻¹ : GL (Fin D₀) ℂ) : Matrix (Fin D₀) (Fin D₀) ℂ) := by
    intro g i
    have hχne : χ₀ g ≠ 0 := norm_ne_zero_iff.mp (by rw [hχ₀]; exact one_ne_zero)
    have hMatrix : ((χ₀ g)⁻¹ • (U g : Matrix (Fin m) (Fin m) ℂ)) * E₀ =
        E₀ * blockKron k (U₀ g : Matrix (Fin d₀) (Fin d₀) ℂ) := by
      rw [Matrix.smul_mul, hCov₀ g, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hχne, one_smul]
    have hBlocked := twistedTensor_block_eq_gauge
      (U := (Matrix.unitaryGroup (Fin d₀) ℂ).subtype.comp U₀) (g := g) (R := ρ₀.X (g⁻¹)) (hρ₀ g) k
    change rotatePhysical ((χ₀ g)⁻¹ • (U g : Matrix (Fin m) (Fin m) ℂ)) B₀ i = _
    dsimp only [B₀]
    rw [rotatePhysical_rotatePhysical, hMatrix, ← rotatePhysical_rotatePhysical]
    change (∑ j, E₀ i j • twistedTensor (Kraus.block A₀ k)
      (blockKronAction k ((Matrix.unitaryGroup (Fin d₀) ℂ).subtype.comp U₀)) g j) = _
    simp only [hBlocked, rotatePhysical, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  have hB₁Cov : ∀ g i, twistedTensor B₁ ((Matrix.unitaryGroup (Fin m) ℂ).subtype.comp
      (physicalCharacterUntwist χ₁ hχ₁ U)) g i =
      (ρ₁.X (g⁻¹) : Matrix (Fin D₁) (Fin D₁) ℂ) * B₁ i *
        (((ρ₁.X (g⁻¹))⁻¹ : GL (Fin D₁) ℂ) : Matrix (Fin D₁) (Fin D₁) ℂ) := by
    intro g i
    have hχne : χ₁ g ≠ 0 := norm_ne_zero_iff.mp (by rw [hχ₁]; exact one_ne_zero)
    have hMatrix : ((χ₁ g)⁻¹ • (U g : Matrix (Fin m) (Fin m) ℂ)) * E₁ =
        E₁ * blockKron k (U₁ g : Matrix (Fin d₁) (Fin d₁) ℂ) := by
      rw [Matrix.smul_mul, hCov₁ g, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hχne, one_smul]
    have hBlocked := twistedTensor_block_eq_gauge
      (U := (Matrix.unitaryGroup (Fin d₁) ℂ).subtype.comp U₁) (g := g) (R := ρ₁.X (g⁻¹)) (hρ₁ g) k
    change rotatePhysical ((χ₁ g)⁻¹ • (U g : Matrix (Fin m) (Fin m) ℂ)) B₁ i = _
    dsimp only [B₁]
    rw [rotatePhysical_rotatePhysical, hMatrix, ← rotatePhysical_rotatePhysical]
    change (∑ j, E₁ i j • twistedTensor (Kraus.block A₁ k)
      (blockKronAction k ((Matrix.unitaryGroup (Fin d₁) ℂ).subtype.comp U₁)) g j) = _
    simp only [hBlocked, rotatePhysical, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  have hEnd₀ := cohomologousTo_of_samePositiveMpvRay_character_covariance
    hB₀Inj (hA 0).1 hRay₀ U χ₀ χ hχ₀ hχ ρ₀ (ρ 0) hB₀Cov (hInvCov 0)
  have hEnd₁ := cohomologousTo_of_samePositiveMpvRay_character_covariance
    hB₁Inj (hA 1).1 hRay₁ U χ₁ χ hχ₁ hχ ρ₁ (ρ 1) hB₁Cov (hInvCov 1)
  exact hEnd₁.symm.trans ((hClass 0 1).trans hEnd₀)

/-- **SPT classification along symmetric MPS parent-Hamiltonian paths (arXiv:1010.3732,
Sections II.C and II.F.2):** two one-site injective MPS tensors of positive bond dimension
with prescribed exact virtual covariance lie in the same symmetric gapped MPS phase
(`IsSamePointwiseExactMPSGappedPhase`, with no continuous tensor realization assumed) if and
only if their virtual projective representations have equal cohomology class in `H²(G, ℂˣ)`. -/
theorem isSamePointwiseExactMPSGappedPhase_iff_cohomologous
    {G : Type} [Group G] {d₀ d₁ D₀ D₁ : ℕ} [NeZero D₀] [NeZero D₁]
    {A₀ : MPSTensor d₀ D₀} {A₁ : MPSTensor d₁ D₁}
    {U₀ : G →* Matrix.unitaryGroup (Fin d₀) ℂ}
    {U₁ : G →* Matrix.unitaryGroup (Fin d₁) ℂ}
    (hA₀ : Kraus.IsInjective A₀) (hA₁ : Kraus.IsInjective A₁)
    {ω₀ ω₁ : ScalarCocycle G}
    (ρ₀ : ProjectiveRepresentation (D := D₀) ω₀)
    (ρ₁ : ProjectiveRepresentation (D := D₁) ω₁)
    (hρ₀ : ∀ g i, twistedTensor A₀ ((Matrix.unitaryGroup (Fin d₀) ℂ).subtype.comp U₀) g i =
      (ρ₀.X (g⁻¹) : Matrix (Fin D₀) (Fin D₀) ℂ) * A₀ i *
        (((ρ₀.X (g⁻¹))⁻¹ : GL (Fin D₀) ℂ) : Matrix (Fin D₀) (Fin D₀) ℂ))
    (hρ₁ : ∀ g i, twistedTensor A₁ ((Matrix.unitaryGroup (Fin d₁) ℂ).subtype.comp U₁) g i =
      (ρ₁.X (g⁻¹) : Matrix (Fin D₁) (Fin D₁) ℂ) * A₁ i *
        (((ρ₁.X (g⁻¹))⁻¹ : GL (Fin D₁) ℂ) : Matrix (Fin D₁) (Fin D₁) ℂ)) :
    IsSamePointwiseExactMPSGappedPhase A₀ A₁ U₀ U₁ ↔
    groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
      (ScalarCocycle.isMulCocycle₂_of_projRep ρ₁ (NeZero.pos D₁))) =
    groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
      (ScalarCocycle.isMulCocycle₂_of_projRep ρ₀ (NeZero.pos D₀))) :=
  ⟨fun hPhase ↦ hPhase.cohomologousTo hA₀ hA₁ ρ₀ ρ₁ hρ₀ hρ₁,
    fun hClass ↦ (isSameExactMPSGappedPhase_of_isInjective_cohomologous
      ρ₀ ρ₁ U₀ U₁ A₀ hA₀ A₁ hA₁ hρ₀ hρ₁ hClass).toPointwise⟩

/-- **SPT classification with endpoint characters (arXiv:1010.3732, Section II.F.2 and
Appendix B, lines 2596–2632):** two one-site injective MPS tensors whose virtual actions
implement the on-site symmetry up to unit-modulus characters lie in the same symmetric gapped
MPS phase (`IsSamePointwiseExactMPSGappedPhase`) if and only if their virtual cohomology
classes in `H²(G, ℂˣ)` agree. -/
theorem isSamePointwiseExactMPSGappedPhase_iff_cohomologous_of_character
    {G : Type} [Group G] {d₀ d₁ D₀ D₁ : ℕ} [NeZero D₀] [NeZero D₁]
    {A₀ : MPSTensor d₀ D₀} {A₁ : MPSTensor d₁ D₁}
    {U₀ : G →* Matrix.unitaryGroup (Fin d₀) ℂ}
    {U₁ : G →* Matrix.unitaryGroup (Fin d₁) ℂ}
    (hA₀ : Kraus.IsInjective A₀) (hA₁ : Kraus.IsInjective A₁)
    {ω₀ ω₁ : ScalarCocycle G}
    (ρ₀ : ProjectiveRepresentation (D := D₀) ω₀)
    (ρ₁ : ProjectiveRepresentation (D := D₁) ω₁)
    (χ₀ χ₁ : G →* ℂ) (hχ₀ : ∀ g, ‖χ₀ g‖ = 1) (hχ₁ : ∀ g, ‖χ₁ g‖ = 1)
    (hρ₀ : ∀ g i, twistedTensor A₀ ((Matrix.unitaryGroup (Fin d₀) ℂ).subtype.comp U₀) g i =
      χ₀ g • ((ρ₀.X (g⁻¹) : Matrix (Fin D₀) (Fin D₀) ℂ) * A₀ i *
        (((ρ₀.X (g⁻¹))⁻¹ : GL (Fin D₀) ℂ) : Matrix (Fin D₀) (Fin D₀) ℂ)))
    (hρ₁ : ∀ g i, twistedTensor A₁ ((Matrix.unitaryGroup (Fin d₁) ℂ).subtype.comp U₁) g i =
      χ₁ g • ((ρ₁.X (g⁻¹) : Matrix (Fin D₁) (Fin D₁) ℂ) * A₁ i *
        (((ρ₁.X (g⁻¹))⁻¹ : GL (Fin D₁) ℂ) : Matrix (Fin D₁) (Fin D₁) ℂ))) :
    IsSamePointwiseExactMPSGappedPhase A₀ A₁ U₀ U₁ ↔
    groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
      (ScalarCocycle.isMulCocycle₂_of_projRep ρ₁ (NeZero.pos D₁))) =
    groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
      (ScalarCocycle.isMulCocycle₂_of_projRep ρ₀ (NeZero.pos D₀))) := by
  have hInvNorm : ∀ (χ : G →* ℂ), (∀ g, ‖χ g‖ = 1) → ∀ g, ‖(invMonoidHom.comp χ) g‖ = 1 :=
    fun χ hχ g ↦ by simp [hχ]
  rw [← isSamePointwiseExactMPSGappedPhase_iff_cohomologous hA₀ hA₁ ρ₀ ρ₁
    (U₀ := physicalCharacterUntwist χ₀ hχ₀ U₀) (U₁ := physicalCharacterUntwist χ₁ hχ₁ U₁)
    (fun g i ↦ by rw [twistedTensor_physicalCharacterUntwist, Pi.smul_apply, hρ₀,
      inv_smul_smul₀ (Complex.ne_zero_of_norm_eq_one (hχ₀ g))])
    (fun g i ↦ by rw [twistedTensor_physicalCharacterUntwist, Pi.smul_apply, hρ₁,
      inv_smul_smul₀ (Complex.ne_zero_of_norm_eq_one (hχ₁ g))])]
  constructor
  · intro h
    exact ((h.of_smul_left _ (hInvNorm χ₀ hχ₀) fun _ ↦ rfl).symm.of_smul_left _
      (hInvNorm χ₁ hχ₁) fun _ ↦ rfl).symm
  · intro h
    refine ((h.of_smul_left χ₀ hχ₀ fun g ↦ ?_).symm.of_smul_left χ₁ hχ₁ fun g ↦ ?_).symm
    · simp [smul_smul, mul_inv_cancel₀ (Complex.ne_zero_of_norm_eq_one (hχ₀ g))]
    · simp [smul_smul, mul_inv_cancel₀ (Complex.ne_zero_of_norm_eq_one (hχ₁ g))]

end MPSTensor
