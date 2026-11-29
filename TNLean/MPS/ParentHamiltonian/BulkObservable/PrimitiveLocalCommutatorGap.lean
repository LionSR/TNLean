/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.ParentHamiltonian.BulkObservable.BulkObservableCommutator
import TNLean.MPS.ParentHamiltonian.Continuity.NormalOpenGapAtWielandtRange
import TNLean.MPS.Transfer.Primitivity.Definitions
import TNLean.MPS.ParentHamiltonian.ParentInteraction.Transport
import TNLean.MPS.ParentHamiltonian.BulkObservable.BoundaryObservableCompression
import TNLean.MPS.ParentHamiltonian.BulkObservable.BulkObservableAlgebra
import QICLean.ManyBody.Hamiltonian.Martingale.GroundExpectationGap

/-!
# A local commutator inequality in one primitive sector

A finite-range commutator of a fixed interior observable is supported on a
fixed interval. Primitive transfer convergence therefore determines its
limiting expectation. Combined with the finite-volume gap and the vanishing
full ground-space projection, this gives the local commutator inequality.

Source: Nachtergaele, arXiv:cond-mat/9410110, Theorem 1.2, lines 933--947,
and Section 6, lines 2649--2675.

**Scope restriction (finite-interval primitive-sector state):** The results
concern the consistent finite-interval expectations of one normalized
primitive tensor. Their quasi-local formulation and construction of the GNS
Hamiltonian are not treated here; see
docs/paper-gaps/nachtergaele96_infinite_volume_ground_projection.tex.

It also contains the following results.

* `Kraus.HasComplementaryFixedPointGap.bulkObservable_groundState_norm_sq_tendsto`,
  `Kraus.HasComplementaryFixedPointGap.commutator_gap_of_bulkObservable_energy_limit`: commutator
  gap reduction for a primitive boundary state.
-/

open Filter
open scoped Matrix Topology ComplexOrder InnerProductSpace

section PrimitiveBoundaryCommutatorGap

/-!
## Commutator gap reduction for a primitive boundary state

For one normalized primitive tensor, interior observable expectations have a
boundary-independent limit. A centered observable has vanishing projection
onto the full finite-chain MPS space. A uniform positive finite-volume gap
therefore bounds the limiting commutator energy by the limiting excitation
norm, without assuming finite-volume uniqueness.

Source: Nachtergaele, arXiv:cond-mat/9410110, Theorem 1.2, lines 933--947,
and Section 6, lines 2649--2675.

**Scope restriction (one primitive sector and explicit energy limit):**
The commutator limit is supplied explicitly. Identification with the
infinite-volume state and stabilization of the local commutator remain
separate steps; see
docs/paper-gaps/nachtergaele96_infinite_volume_ground_projection.tex.
-/

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-- The squared norm of an interior excitation converges to the expectation
of the squared observable, for every varying unit boundary ground vector.
Source: Nachtergaele, arXiv:cond-mat/9410110, Section 6, lines 2649--2675. -/
theorem _root_.Kraus.HasComplementaryFixedPointGap.bulkObservable_groundState_norm_sq_tendsto
    [NeZero D] {A : MPTensor α (Fin D)} {ρ : Matrix (Fin D) (Fin D) ℂ}
    (hP : Kraus.HasComplementaryFixedPointGap A ρ) (hρ : ρ.PosDef) {k : ℕ}
    (X : Matrix (Fin k → α) (Fin k → α) ℂ)
    {ι : Type*} {f : Filter ι} {ℓ r : ι → ℕ}
    (hℓ : Tendsto ℓ f atTop) (hr : Tendsto r f atTop)
    (ψ : (n : ι) → EuclideanSpace ℂ (Fin ((ℓ n + k) + r n) → α))
    (hψ : ∀ᶠ n in f, ψ n ∈ ((groundSpace A ((ℓ n + k) + r n)).map (WithLp.linearEquiv 2 ℂ
        _).symm.toLinearMap))
    (hunit : ∀ᶠ n in f, ‖ψ n‖ = 1) :
    Tendsto (fun n =>
      ‖((Matrix.toEuclideanCLM (n := (Fin ((ℓ n + k) + r n) → α)) (𝕜 := ℂ))
        (bulkObservable X (ℓ n) (r n))) (ψ n)‖ ^ 2) f
      (nhds (observableInsertionExpectation A ρ (Xᴴ * X)).re) := by
  have heq (n : ι) :
      Matrix.toEuclideanCLM (n := (Fin ((ℓ n + k) + r n) → α)) (𝕜 := ℂ)
        (bulkObservable (Xᴴ * X) (ℓ n) (r n)) =
      (Matrix.toEuclideanCLM (n := (Fin ((ℓ n + k) + r n) → α)) (𝕜 := ℂ)
        (bulkObservable X (ℓ n) (r n))).adjoint *
      Matrix.toEuclideanCLM (n := (Fin ((ℓ n + k) + r n) → α)) (𝕜 := ℂ)
        (bulkObservable X (ℓ n) (r n)) := by
    rw [bulkObservable_mul, bulkObservable_conjTranspose, map_mul,
      ← Matrix.star_eq_conjTranspose, map_star, ContinuousLinearMap.star_eq_adjoint]
  have h := (Complex.continuous_re.tendsto _).comp
    (hP.bulkObservable_groundState_expectation_tendsto hρ (Xᴴ * X)
      hℓ hr ψ hψ hunit)
  simpa only [Function.comp_def, heq, mul_apply_eq_comp,
    ContinuousLinearMap.adjoint_inner_right, ← RCLike.re_eq_complex_re,
    inner_self_eq_norm_sq] using h

/-- A uniform finite-volume gap gives the limiting commutator bound in one
primitive sector. Both the excitation norm limit and the vanishing full
ground-space projection are derived from the tensor, rather than assumed.
Source: Nachtergaele, arXiv:cond-mat/9410110, Section 6, lines 2649--2675. -/
theorem _root_.Kraus.HasComplementaryFixedPointGap.commutator_gap_of_bulkObservable_energy_limit
    [NeZero D] {A : MPTensor α (Fin D)} {ρ : Matrix (Fin D) (Fin D) ℂ}
    (hP : Kraus.HasComplementaryFixedPointGap A ρ) (hρ : ρ.PosDef) {k : ℕ}
    (X : Matrix (Fin k → α) (Fin k → α) ℂ)
    (hcenter : observableInsertionExpectation A ρ X = 0)
    {ℓ r : ℕ → ℕ} (hℓ : Tendsto ℓ atTop atTop) (hr : Tendsto r atTop atTop)
    (H : (n : ℕ) → EuclideanSpace ℂ (Fin ((ℓ n + k) + r n) → α) →ₗ[ℂ]
      EuclideanSpace ℂ (Fin ((ℓ n + k) + r n) → α))
    (ψ : (n : ℕ) → EuclideanSpace ℂ (Fin ((ℓ n + k) + r n) → α))
    {γ e : ℝ} (hγ : 0 ≤ γ)
    (hPos : ∀ᶠ n in atTop, (H n).IsPositive)
    (hGap : ∀ᶠ n in atTop, ∀ μ : ℂ, Module.End.HasEigenvalue (H n) μ →
      μ = 0 ∨ (γ : ℂ) ≤ μ)
    (hKernel : ∀ᶠ n in atTop,
      LinearMap.ker (H n) = ((groundSpace A ((ℓ n + k) + r n)).map (WithLp.linearEquiv 2 ℂ
          _).symm.toLinearMap))
    (hGround : ∀ᶠ n in atTop, ψ n ∈ ((groundSpace A ((ℓ n + k) + r n)).map (WithLp.linearEquiv 2 ℂ
        _).symm.toLinearMap))
    (hUnit : ∀ᶠ n in atTop, ‖ψ n‖ = 1)
    (hEnergy :
      let B (n : ℕ) := ((Matrix.toEuclideanCLM
        (n := (Fin ((ℓ n + k) + r n) → α)) (𝕜 := ℂ))
          (bulkObservable X (ℓ n) (r n))).toLinearMap
      Tendsto (fun n =>
        (⟪((B n).adjoint.comp ((H n).comp (B n) - (B n).comp (H n))) (ψ n),
          ψ n⟫_ℂ).re) atTop (nhds e)) :
    γ * (observableInsertionExpectation A ρ (Xᴴ * X)).re ≤ e := by
  let B (n : ℕ) := ((Matrix.toEuclideanCLM
    (n := (Fin ((ℓ n + k) + r n) → α)) (𝕜 := ℂ))
      (bulkObservable X (ℓ n) (r n))).toLinearMap
  have hGround' : ∀ᶠ n in atTop, ψ n ∈ LinearMap.ker (H n) := by
    filter_upwards [hKernel, hGround] with n hk hg
    simpa only [hk] using hg
  have hNorm : Tendsto (fun n => ‖B n (ψ n)‖ ^ 2) atTop
      (nhds (observableInsertionExpectation A ρ (Xᴴ * X)).re) :=
    hP.bulkObservable_groundState_norm_sq_tendsto hρ X hℓ hr ψ hGround hUnit
  have hProjection : Tendsto (fun n =>
      ‖(LinearMap.ker (H n)).starProjection (B n (ψ n))‖ ^ 2) atTop (nhds 0) := by
    apply (hP.bulkObservable_groundSpace_projection_norm_sq_tendsto_zero hρ X
      hcenter hℓ hr ψ hGround (hUnit.mono fun _ hn => hn.le)).congr'
    filter_upwards [hKernel] with n hn
    simp only [hn, B, ContinuousLinearMap.coe_coe]
  exact FrustrationFree.commutator_gap_of_tendsto_ground_projection_zero
    H B ψ hγ hPos hGap hGround' hNorm hProjection hEnergy

end MPSTensor

end PrimitiveBoundaryCommutatorGap

section PrimitiveLocalCommutatorGap

open ManyBody (placeAlong chainWindow)

open ManyBody.Interaction (chainTranslates)

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D R k : ℕ}

private noncomputable def reindexChainVector {N M : ℕ} (h : N = M)
    (v : EuclideanSpace ℂ (Fin N → α)) : EuclideanSpace ℂ (Fin M → α) :=
  h ▸ v

omit [DecidableEq α] in
private theorem reindexChainVector_norm {N M : ℕ} (h : N = M)
    (v : EuclideanSpace ℂ (Fin N → α)) : ‖reindexChainVector h v‖ = ‖v‖ := by
  subst M
  rfl

omit [DecidableEq α] [Fintype α] in
private theorem reindexChainVector_mem {N M : ℕ} (h : N = M)
    (A : MPTensor α (Fin D)) (v : EuclideanSpace ℂ (Fin N → α)) :
    reindexChainVector h v ∈ ((groundSpace A M).map (WithLp.linearEquiv 2 ℂ
        _).symm.toLinearMap) ↔ v ∈ ((groundSpace A N).map
            (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) := by
  subst M
  rfl

private theorem reindexChainVector_inner_window {N M : ℕ} (h : N = M)
    (v : EuclideanSpace ℂ (Fin N → α)) (a : ℕ) (ha : a + k ≤ N)
    (Y : Matrix (Fin k → α) (Fin k → α) ℂ) :
    inner ℂ (reindexChainVector h v)
      ((Matrix.toEuclideanCLM (n := (Fin M → α)) (𝕜 := ℂ))
        (placeAlong (X := fun _ ↦ α) (chainWindow a (h ▸ ha : a + k ≤ M)) Y)
          (reindexChainVector h v)) =
      inner ℂ v ((Matrix.toEuclideanCLM (n := (Fin N → α)) (𝕜 := ℂ))
        (placeAlong (X := fun _ ↦ α) (chainWindow a ha) Y) v) := by
  subst M
  rfl

/-- The finite-volume commutator energy converges to the expectation of its
fixed local patch. No energy-limit assumption is needed.
Source: Nachtergaele, arXiv:cond-mat/9410110, Section 6, lines 2649--2675. -/
theorem _root_.Kraus.HasComplementaryFixedPointGap.localCommutatorObservable_expectation_tendsto
    [NeZero D] {A : MPTensor α (Fin D)} {ρ : Matrix (Fin D) (Fin D) ℂ}
    (hP : Kraus.HasComplementaryFixedPointGap A ρ) (hρ : ρ.PosDef)
    (h : Matrix (Fin R → α) (Fin R → α) ℂ) (X : Matrix (Fin k → α) (Fin k → α) ℂ)
    (hR : 0 < R)
    (N : ℕ → ℕ) (hN : ∀ n, N n = (n + ((R - 1 + k) + (R - 1))) + n)
    (ψ : (n : ℕ) → EuclideanSpace ℂ (Fin (N n) → α))
    (hGround : ∀ᶠ n in atTop, ψ n ∈ ((groundSpace A (N n)).map (WithLp.linearEquiv 2 ℂ
        _).symm.toLinearMap))
    (hUnit : ∀ᶠ n in atTop, ‖ψ n‖ = 1) :
    Tendsto (fun n =>
      let B : Matrix (Fin (N n) → α) (Fin (N n) → α) ℂ := placeAlong (X := fun _ ↦ α)
        (chainWindow (n + (R - 1)) (by rw [hN n]; omega)) X
      (inner ℂ (((Matrix.toEuclideanCLM (n := (Fin (N n) → α)) (𝕜 := ℂ))
        (Bᴴ * ((chainTranslates R (N n) h).hamiltonian * B -
          B * (chainTranslates R (N n) h).hamiltonian)))
          (ψ n)) (ψ n)).re) atTop
      (nhds (observableInsertionExpectation A ρ (localCommutatorObservable h X)).re) := by
  let ψ' (n : ℕ) := reindexChainVector (hN n) (ψ n)
  have hg : ∀ᶠ n in atTop,
      ψ' n ∈ ((groundSpace A ((n + ((R - 1 + k) + (R - 1))) + n)).map (WithLp.linearEquiv 2 ℂ
          _).symm.toLinearMap) := by
    filter_upwards [hGround] with n hn
    exact (reindexChainVector_mem (hN n) A (ψ n)).mpr hn
  have hu : ∀ᶠ n in atTop, ‖ψ' n‖ = 1 := by
    filter_upwards [hUnit] with n hn
    exact (reindexChainVector_norm (hN n) (ψ n)).trans hn
  have hlim := (Complex.continuous_re.tendsto _).comp
    (hP.bulkObservable_groundState_expectation_tendsto hρ
      (localCommutatorObservable h X) tendsto_id tendsto_id ψ' hg hu)
  apply hlim.congr'
  filter_upwards [] with n
  dsimp only [Function.comp_def, id_eq]
  have hwin : n + ((R - 1 + k) + (R - 1)) ≤ N n := by
    rw [hN n]
    omega
  rw [placeAlong_chainWindow_adjoint_mul_hamiltonian_chainTranslates_commutator h X hR hwin,
    bulkObservable_eq_placeAlong_chainWindow]
  calc
    _ = (inner ℂ (ψ n) ((Matrix.toEuclideanCLM (n := (Fin (N n) → α)) (𝕜 := ℂ))
        (placeAlong (X := fun _ ↦ α) (chainWindow n hwin) (localCommutatorObservable h X))
          (ψ n))).re :=
      congrArg Complex.re (reindexChainVector_inner_window (hN n) (ψ n) n hwin _)
    _ = _ := by
      simpa only [← RCLike.re_eq_complex_re] using inner_re_symm (ψ n)
        ((Matrix.toEuclideanCLM (n := (Fin (N n) → α)) (𝕜 := ℂ))
          (placeAlong (X := fun _ ↦ α) (chainWindow n hwin) (localCommutatorObservable h X))
            (ψ n))

omit [DecidableEq α] in
/-- Expanding primitive MPS spaces have normalized boundary vectors without
assuming finite-volume uniqueness. At short lengths the chosen vectors may
vanish, but their norms are eventually one. Source: Nachtergaele,
arXiv:cond-mat/9410110, Section 6, the finite-volume boundary approximation. -/
theorem _root_.Kraus.HasComplementaryFixedPointGap.exists_eventually_unit_map_groundSpace
    [NeZero D] {A : MPTensor α (Fin D)} {ρ : Matrix (Fin D) (Fin D) ℂ}
    (hP : Kraus.HasComplementaryFixedPointGap A ρ) (hρ : ρ.PosDef)
    {ι : Type*} {f : Filter ι} (N : ι → ℕ) (hN : Tendsto N f atTop) :
    ∃ ψ : (n : ι) → EuclideanSpace ℂ (Fin (N n) → α),
      (∀ n, ψ n ∈ ((groundSpace A (N n)).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap)) ∧ (∀ᶠ n
          in f, ‖ψ n‖ = 1) := by
  let u := (EuclideanSpace.basisFun (Fin D × Fin D) ℂ) (0, 0)
  have hu : u ≠ 0 := (EuclideanSpace.basisFun (Fin D × Fin D) ℂ).toBasis.ne_zero (0, 0)
  let ψ (n : ι) := (‖groundSpaceMapES A (N n) u‖⁻¹ : ℂ) •
    groundSpaceMapES A (N n) u
  refine ⟨ψ, ?_, ?_⟩
  · intro n
    apply ((groundSpace A (N n)).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap).smul_mem
    rw [← range_groundSpaceMapES]
    exact ⟨u, rfl⟩
  · filter_upwards [hN.eventually
      (hP.eventually_groundSpaceMapES_injective_and_inverseGram_bound hρ
        (a := 1 / 2) (by norm_num) (by norm_num))] with n hn
    obtain ⟨hInj, _, _⟩ := hn
    have hv : groundSpaceMapES A (N n) u ≠ 0 := by
      intro hzero
      apply hu
      exact hInj (by simpa only [map_zero] using hzero)
    exact norm_smul_inv_norm hv

/-- The local commutator inequality for the canonical open interaction follows
from its eventual ground-space identity and uniform gap above the kernel. The commutator
energy limit is derived from locality and primitive transfer convergence.
Source: Nachtergaele, arXiv:cond-mat/9410110, Section 6, lines 2649--2675. -/
theorem _root_.Kraus.HasComplementaryFixedPointGap.localCommutator_gap_of_open_gap
    [NeZero D] {A : MPTensor α (Fin D)} {ρ : Matrix (Fin D) (Fin D) ℂ}
    (hP : Kraus.HasComplementaryFixedPointGap A ρ) (hρ : ρ.PosDef)
    (X : Matrix (Fin k → α) (Fin k → α) ℂ) (hR : 0 < R)
    (hcenter : observableInsertionExpectation A ρ X = 0)
    (ψ : (n : ℕ) → EuclideanSpace ℂ ((Fin ((n + (R - 1) + k) + (R - 1 + n)) → α)))
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hKernel : ∀ᶠ n in atTop,
      LinearMap.ker
          (Matrix.toEuclideanLin
              (parentChainInteraction A R ((n + (R - 1) + k) + (R - 1 + n))).hamiltonian) =
        ((groundSpace A ((n + (R - 1) + k) + (R - 1 + n))).map (WithLp.linearEquiv 2 ℂ
            _).symm.toLinearMap))
    (hGap : ∀ᶠ n in atTop, ∀ μ : ℂ, Module.End.HasEigenvalue
      (Matrix.toEuclideanLin
        (parentChainInteraction A R ((n + (R - 1) + k) + (R - 1 + n))).hamiltonian) μ →
        μ = 0 ∨ (γ : ℂ) ≤ μ)
    (hGround : ∀ᶠ n in atTop,
      ψ n ∈ ((groundSpace A ((n + (R - 1) + k) + (R - 1 + n))).map (WithLp.linearEquiv 2 ℂ
          _).symm.toLinearMap))
    (hUnit : ∀ᶠ n in atTop, ‖ψ n‖ = 1) :
    γ * (observableInsertionExpectation A ρ (Xᴴ * X)).re ≤
      (observableInsertionExpectation A ρ (localCommutatorObservable
        ((Matrix.toEuclideanCLM (n := (Fin R → α)) (𝕜 := ℂ)).symm
          ((groundSpace A R).map (WithLp.linearEquiv 2 ℂ
              _).symm.toLinearMap)ᗮ.starProjection) X)).re := by
  let N (n : ℕ) := (n + (R - 1) + k) + (R - 1 + n)
  let h := LinearMap.toMatrix' (parentInteraction A R)
  have hEnergy :
      let B (n : ℕ) := ((Matrix.toEuclideanCLM (n := (Fin (N n) → α)) (𝕜 := ℂ))
        (bulkObservable X (n + (R - 1)) (R - 1 + n))).toLinearMap
      Tendsto (fun n =>
        (inner ℂ (((B n).adjoint.comp
          ((Matrix.toEuclideanLin (parentChainInteraction A R (N n)).hamiltonian).comp (B n) -
            (B n).comp (Matrix.toEuclideanLin (parentChainInteraction A R (N n)).hamiltonian)))
                (ψ n)) (ψ n)).re)
        atTop (nhds (observableInsertionExpectation A ρ (localCommutatorObservable h X)).re) := by
    apply (hP.localCommutatorObservable_expectation_tendsto hρ h X hR
      N (fun n => by dsimp [N]; omega) ψ hGround hUnit).congr'
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hH : Matrix.toEuclideanCLM (n := (Fin (N n) → α)) (𝕜 := ℂ)
        ((chainTranslates R (N n) h).hamiltonian) =
            (Matrix.toEuclideanLin
                (parentChainInteraction A R (N n)).hamiltonian).toContinuousLinearMap :=
      congrArg LinearMap.toContinuousLinearMap
        (toEuclideanCLM_hamiltonian_chainTranslates_parentInteraction A R (N n))
    dsimp only
    rw [map_mul, map_sub, map_mul, map_mul, ← Matrix.star_eq_conjTranspose,
      map_star, ContinuousLinearMap.star_eq_adjoint, hH,
      ← bulkObservable_eq_placeAlong_chainWindow X (n + (R - 1)) (R - 1 + n)]
    rfl
  exact hP.commutator_gap_of_bulkObservable_energy_limit hρ X hcenter
    (ℓ := fun n : ℕ => n + (R - 1)) (r := fun n => (R - 1) + n)
    (tendsto_add_atTop_nat (R - 1))
    (tendsto_atTop_mono (fun n => Nat.le_add_left n (R - 1)) tendsto_id)
    (fun n => Matrix.toEuclideanLin (parentChainInteraction A R (N n)).hamiltonian) ψ hγ
    (Eventually.of_forall fun n =>
        (Matrix.isPositive_toEuclideanLin_iff.mpr
            (posSemidef_hamiltonian_parentChainInteraction A R (N n))))
    hGap
    hKernel hGround hUnit hEnergy

/-- At every range at least \(D^4+1\), a normalized primitive sector obeys
one positive local commutator bound for all centered local observables.
The finite-volume kernel, gap, and unit boundary approximants are derived
internally. Source: Nachtergaele, arXiv:cond-mat/9410110, Theorem 1.2 and
Section 6; arXiv:0909.5347, the quantum Wielandt injectivity bound. -/
theorem _root_.Kraus.HasComplementaryFixedPointGap.exists_pos_localCommutator_gap_of_wielandt_range
    [NeZero D] {A : MPTensor α (Fin D)} {ρ : Matrix (Fin D) (Fin D) ℂ}
    (hP : Kraus.HasComplementaryFixedPointGap A ρ) (hρ : ρ.PosDef) (hR : D ^ 4 + 1 ≤ R) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ {k : ℕ} (X : Matrix (Fin k → α) (Fin k → α) ℂ),
      0 < k → observableInsertionExpectation A ρ X = 0 →
        γ * (observableInsertionExpectation A ρ (Xᴴ * X)).re ≤
          (observableInsertionExpectation A ρ (localCommutatorObservable
            ((Matrix.toEuclideanCLM (n := (Fin R → α)) (𝕜 := ℂ)).symm
              ((groundSpace A R).map (WithLp.linearEquiv 2 ℂ
                  _).symm.toLinearMap)ᗮ.starProjection) X)).re := by
  have hNormal := isNormal_of_hasComplementaryFixedPointGap_with_posDef hP hρ
  obtain ⟨γ, hγ, hgap⟩ :=
    exists_hamiltonian_parentChainInteraction_uniform_gap_of_isNormal_of_le A hNormal hR
  refine ⟨γ, hγ, ?_⟩
  intro k X _ hcenter
  have hD : 0 < D ^ 4 := pow_pos (NeZero.pos D) 4
  have hRpos : 0 < R := by omega
  let N (n : ℕ) := (n + (R - 1) + k) + (R - 1 + n)
  have hN : Tendsto N atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with n hn
    dsimp [N]
    omega
  obtain ⟨ψ, hg, hu⟩ := hP.exists_eventually_unit_map_groundSpace hρ N hN
  have hInj : Kraus.IsNBlkInjective A (R - 1) :=
    Kraus.isNBlkInjective_of_le hD (isNBlkInjective_pow_four_of_isNormal A hNormal) (by omega)
  have hRange : R - 1 + 1 = R := by omega
  apply hP.localCommutator_gap_of_open_gap hρ X hRpos hcenter ψ hγ.le
  · exact Eventually.of_forall fun n => by
      have h := ker_hamiltonian_parentChainInteraction_eq_map_groundSpace_of_isNBlkInjective
        hInj (by omega : 0 < R - 1) (by dsimp [N]; omega : R - 1 + 1 ≤ N n)
      rwa [hRange] at h
  · exact Eventually.of_forall fun n => hgap (N n) (by dsimp [N]; omega)
  · exact Eventually.of_forall hg
  · exact hu

end MPSTensor

end PrimitiveLocalCommutatorGap
