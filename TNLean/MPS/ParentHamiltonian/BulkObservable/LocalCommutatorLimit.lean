/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.ParentHamiltonian.BulkObservable.BoundaryObservableCompression
import TNLean.MPS.ParentHamiltonian.BulkObservable.BulkObservableCommutator
import TNLean.MPS.ParentHamiltonian.LocalExpectation.LocalParentExpectation

/-!
# Limits of local commutator energies in one primitive sector

The commutator of a finite-range Hamiltonian with a fixed interior observable is supported on a
fixed interval. For a primitive tensor, convergence of the transfer map therefore determines the
limits of the commutator energy and of the squared norm of the excitation, along every sequence of
unit ground vectors, without uniqueness in finite volume. If a positive Hamiltonian annihilates the
local space of the tensor, the expectation of `B* [H, B]` equals that of `B* H B` and is
nonnegative.

Source: Nachtergaele, arXiv:cond-mat/9410110, Theorem 1.2, lines 933--947, and Section 6, lines
2649--2675.
-/

open Filter
open scoped Matrix Topology ComplexOrder InnerProductSpace

open ManyBody (placeAlong chainWindow)
open ManyBody.Interaction (chainTranslates)

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D R k : ℕ}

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

/-- Along unit ground vectors, the commutator energies of an open interaction
with a bulk observable converge to the insertion expectation of the local
commutator observable. Source: Nachtergaele, arXiv:cond-mat/9410110,
Section 6, lines 2649--2675. -/
theorem _root_.Kraus.HasComplementaryFixedPointGap.openInteraction_commutator_energy_tendsto
    [NeZero D] {A : MPTensor α (Fin D)} {ρ : Matrix (Fin D) (Fin D) ℂ}
    (hP : Kraus.HasComplementaryFixedPointGap A ρ) (hρ : ρ.PosDef)
    (h : Matrix (Fin R → α) (Fin R → α) ℂ)
    (X : Matrix (Fin k → α) (Fin k → α) ℂ) (hR : 0 < R)
    (ψ : (n : ℕ) → EuclideanSpace ℂ ((Fin ((n + (R - 1) + k) + (R - 1 + n)) → α)))
    (hGround : ∀ᶠ n in atTop,
      ψ n ∈ ((groundSpace A ((n + (R - 1) + k) + (R - 1 + n))).map (WithLp.linearEquiv 2 ℂ
          _).symm.toLinearMap))
    (hUnit : ∀ᶠ n in atTop, ‖ψ n‖ = 1) :
    let N (n : ℕ) := (n + (R - 1) + k) + (R - 1 + n)
    let H (n : ℕ) := Matrix.toEuclideanLin (chainTranslates R (N n) h).hamiltonian
    let B (n : ℕ) := ((Matrix.toEuclideanCLM (n := (Fin (N n) → α)) (𝕜 := ℂ))
      (bulkObservable X (n + (R - 1)) (R - 1 + n))).toLinearMap
    Tendsto (fun n =>
      (inner ℂ (((B n).adjoint.comp ((H n).comp (B n) - (B n).comp (H n)))
        (ψ n)) (ψ n)).re) atTop
      (nhds (observableInsertionExpectation A ρ (localCommutatorObservable h X)).re) := by
  intro N H B
  apply (hP.localCommutatorObservable_expectation_tendsto hρ h X hR
    N (fun n => by dsimp [N]; omega) ψ hGround hUnit).congr'
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hH : Matrix.toEuclideanCLM (n := (Fin (N n) → α)) (𝕜 := ℂ)
      ((chainTranslates R (N n) h).hamiltonian) = (H n).toContinuousLinearMap := rfl
  dsimp only
  rw [map_mul, map_sub, map_mul, map_mul, ← Matrix.star_eq_conjTranspose,
    map_star, ContinuousLinearMap.star_eq_adjoint, hH,
    ← bulkObservable_eq_placeAlong_chainWindow X (n + (R - 1)) (R - 1 + n)]
  rfl

/-- Positivity and local ground-space support make the commutator expectation
real and nonnegative. Source: Nachtergaele, arXiv:cond-mat/9410110,
lines 2649--2675, the finite-volume commutator energy. -/
theorem observableInsertionExpectation_adjoint_commutator_nonneg
    (A : MPTensor α (Fin D)) {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosSemidef)
    {N : ℕ} (H B : Matrix (Fin N → α) (Fin N → α) ℂ) (hH : H.PosSemidef)
    (hker : ((groundSpace A N).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) ≤ LinearMap.ker
        (Matrix.toEuclideanLin H)) :
    0 ≤ observableInsertionExpectation A ρ (Bᴴ * (H * B - B * H)) := by
  have hsecond : ((groundSpace A N).map (WithLp.linearEquiv 2 ℂ
      _).symm.toLinearMap) ≤ LinearMap.ker (Matrix.toEuclideanLin ((Bᴴ * B) * H)) := by
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    exact hker.trans (LinearMap.ker_le_ker_comp _ _)
  have hzero := observableInsertionExpectation_eq_zero_of_map_groundSpace_le_ker
    A ρ ((Bᴴ * B) * H) hsecond
  change 0 ≤ observableInsertionExpectationₗ A ρ N (Bᴴ * (H * B - B * H))
  rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, map_sub]
  change 0 ≤ observableInsertionExpectation A ρ (Bᴴ * H * B) -
    observableInsertionExpectation A ρ (Bᴴ * B * H)
  simpa only [hzero, sub_zero] using
    observableInsertionExpectation_nonneg A hρ (hH.conjTranspose_mul_mul_same B)

end MPSTensor
