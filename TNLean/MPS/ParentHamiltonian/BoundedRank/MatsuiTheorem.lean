/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.Definitions
public import TNLean.MPS.ParentHamiltonian.BoundedRank.PureStateTensor
public import TNLean.MPS.ParentHamiltonian.QuasiLocalState.QuasiLocalParentGroundStateFace
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.ManyBody.Hamiltonian.LocalTermTranslates
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorGauge
import TNLean.MPS.ParentHamiltonian.LocalExpectation.LocalFaithfulSupport
import TNLean.MPS.ParentHamiltonian.QuasiLocalState.QuasiLocalOpenInteractionExpectation
import TNLean.MPS.ParentHamiltonian.Stationary.GVBSMinimalGenerators
import TNLean.MPS.Tensor.GroundSpace.IntersectionProperty
import TNLean.MPS.Transfer.Primitivity.Definitions

/-!
# Matsui's theorem: frustration-free ground states are matrix product states

Let \(h\ge0\) act on \(R\) consecutive sites of the infinite chain, and suppose that the kernels of
the open-boundary Hamiltonians \(\sum_i h_i\) have dimension at most \(C\), uniformly in the
length. Then every pure translation-invariant state in which each \(h_i\) has expectation zero is
the state of a normal matrix product tensor, of bond dimension \(D\) with \(D^2\le C\).

The Hamiltonian enters only through the ranks of the local density matrices, and the main step is
stated without it: a pure translation-invariant state whose density matrices on \(n\) sites have
rank at most \(C\) for infinitely many \(n\) is the state of a normal tensor with \(D^2\le C\).

**Local fix (purity of the ground state):** arXiv:2011.12127, lines 2146--2153, states the theorem
for every translation-invariant frustration-free ground state. An equal mixture of two product
states satisfies the printed hypotheses and is not the state of a normal tensor, so the state is
taken to be pure. See `docs/paper-gaps/cpgsv21_matsui_pure_ground_state.tex`.
-/

@[expose] public section

open MPSTensor MPTensor SpinChain Filter Topology
open ManyBody.Interaction (chainTranslates)
open SpinSystem (quasiLocalTranslation)
open scoped Matrix BigOperators ComplexOrder

namespace TNLean.MPS.ParentHamiltonian

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- The ground space of a normal tensor has dimension \(D^2\) on every long enough interval. -/
lemma eventually_finrank_groundSpace_eq_sq {D : ℕ} {A : MPSTensor d D} (hA : Kraus.IsNormal A) :
    ∀ᶠ n in atTop, Module.finrank ℂ (groundSpace A n) = D ^ 2 := by
  obtain ⟨L, hL, hInj⟩ := hA
  filter_upwards [eventually_ge_atTop L] with n hn
  have h := groundSpaceMap_injective_of_isNBlkInjective (Kraus.isNBlkInjective_of_le hL hInj hn)
  rw [groundSpace, LinearMap.finrank_range_of_inj h, Module.finrank_matrix]
  simp [sq]

/-- **Pure translation-invariant states with local densities of bounded rank are normal matrix
product states.** Let \(\omega\) be a pure state of the infinite chain, invariant under
translations, whose density matrix on \(n\) sites has rank at most \(C\) for infinitely many \(n\).
Then \(\omega\) is the state of a normal tensor \(A\) of bond dimension \(D\) with \(D^2\le C\), in
the gauge \(\sum_s A_s^\dagger A_s=1\), and its stationary density matrix is positive definite.

This is the part of Matsui's theorem, arXiv:2011.12127, lines 2146--2153, that does not refer to
a Hamiltonian. -/
theorem exists_normal_generators_of_isPure {ω : QuasiLocalAlgebra (Fin d) →L[ℂ] ℂ}
    (hω : IsPureQuasiLocalState (Fin d) ω)
    (hinv : ∀ (b : ℤ) (X : QuasiLocalAlgebra (Fin d)),
      ω (quasiLocalTranslation ℤ (Fin d) b X) = ω X) {C : ℕ}
    (hrank : ∃ᶠ n in atTop, ∃ σ : Matrix (Cfg d n) (Cfg d n) ℂ, σ.rank ≤ C ∧
      ∀ X, ω (quasiLocalIntervalObservable (Fin d) 0 n X) = (σ * X).trace) :
    ∃ (D : ℕ) (_ : 0 < D) (A : MPSTensor d D) (ρ : Matrix (Fin D) (Fin D) ℂ)
      (hTP : ∑ s, (A s)ᴴ * A s = 1) (hρ : ρ.PosDef) (hTr : ρ.trace = 1)
      (hFix : Kraus.mapLM A ρ = ρ), D ^ 2 ≤ C ∧ IsNormalTensor A ∧
      quasiLocalExpectation A hTP hρ.posSemidef hFix (by rw [hTr]; exact one_ne_zero) = ω := by
  obtain ⟨k, hk, A₀, ρ₀, hTP₀, hρ₀, hTr₀, hFix₀, h₀⟩ :=
    exists_leftCanonical_generators_of_isPure hω hinv hrank
  have : NeZero k := ⟨hk.ne'⟩
  obtain ⟨g, hg, edim, hedim, -, E, per, -, -, hMin, ρ, hTP, hρ, hTr, hFix, hEq⟩ :=
    exists_minimal_faithful_stationary_generators_of_leftCanonical A₀ hTP₀ hρ₀ hFix₀
      (by rw [hTr₀]; exact one_ne_zero)
  have hD : 0 < ∑ j, edim j :=
    (hedim ⟨0, hg⟩).trans_le (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _))
  have : NeZero (∑ j, edim j) := ⟨hD.ne'⟩
  let A : MPSTensor d (∑ j, edim j) := toTensorFromBlocks (μ := fun _ ↦ 1) E
  have hstate := hEq.trans h₀
  have hgap := (isPureQuasiLocalState_iff_hasComplementaryFixedPointGap_of_isMinimalAuxiliaryDim A
    hTP hρ hTr hFix hMin).mp (by rw [hstate]; exact hω)
  have hnormal : Kraus.IsNormal A := isNormal_of_hasComplementaryFixedPointGap_with_posDef hgap hρ
  refine ⟨_, hD, A, ρ, hTP, hρ, hTr, hFix, ?_, isNormalTensor_of_isNormal_leftCanonical A hnormal
    hTP, hstate⟩
  obtain ⟨n, ⟨σ, hσ, hrep⟩, hdim⟩ :=
    (hrank.and_eventually (eventually_finrank_groundSpace_eq_sq hnormal)).exists
  obtain ⟨σ', -, -, hrep', hrange⟩ :=
    exists_quasiLocalExpectation_density_range_eq_map_groundSpace A hTP hρ hFix n
  have hσσ' : σ' = σ := Matrix.ext_iff_trace_mul_right.mpr fun X ↦ by
    rw [← hrep' 0, ← hrep, ← hstate]
  rw [← hdim, ← LinearEquiv.finrank_map_eq (WithLp.linearEquiv 2 ℂ _).symm]
  refine (le_of_eq ?_).trans hσ
  rw [← hσσ', Matrix.rank_eq_finrank_range_toLin σ' (PiLp.basisFun 2 ℂ _) (PiLp.basisFun 2 ℂ _)]
  exact congrArg (fun S : Submodule ℂ _ ↦ Module.finrank ℂ S) hrange.symm

/-- The density matrix of a zero-energy state has rank at most the dimension of the kernel of the
Hamiltonian. -/
lemma rank_le_finrank_ker_of_trace_mul_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {σ H : Matrix n n ℂ} (hσ : σ.PosSemidef) (hH : H.PosSemidef) (h : (σ * H).trace = 0) :
    σ.rank ≤ Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin H)) := by
  have hz : H * σ = 0 := hH.mul_eq_zero_of_trace_mul_eq_zero hσ (by rwa [Matrix.trace_mul_comm])
  rw [Matrix.rank_eq_finrank_range_toLin σ (PiLp.basisFun 2 ℂ _) (PiLp.basisFun 2 ℂ _)]
  refine Submodule.finrank_mono ?_
  rintro _ ⟨v, rfl⟩
  change Matrix.toEuclideanLin H (Matrix.toEuclideanLin σ v) = 0
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hz]

/-- **Matsui's theorem.** Let \(h\ge0\) act on \(R\) consecutive sites, and let the kernel of the
open-boundary Hamiltonian with interaction \(h\) on \(N\) sites have dimension at most \(C\) for
every \(N\ge R\). Then every pure translation-invariant state in which all translates of \(h\) have
expectation zero is the state of a normal tensor \(A\) of bond dimension \(D\) with \(D^2\le C\).

Source: arXiv:2011.12127, lines 2146--2153. The bound \(D^2\le C\) is not in the source. The
purity of the state is the correction recorded in the module documentation. -/
theorem exists_normal_generators_of_frustrationFree {R : ℕ}
    {h : Matrix (Cfg d R) (Cfg d R) ℂ} (hh : h.PosSemidef) {C : ℕ}
    (hker : ∀ N, R ≤ N → Module.finrank ℂ
      (LinearMap.ker (Matrix.toEuclideanLin (chainTranslates R N h).hamiltonian)) ≤ C)
    {ω : QuasiLocalAlgebra (Fin d) →L[ℂ] ℂ} (hω : IsPureQuasiLocalState (Fin d) ω)
    (hinv : ∀ (b : ℤ) (X : QuasiLocalAlgebra (Fin d)),
      ω (quasiLocalTranslation ℤ (Fin d) b X) = ω X)
    (hground : ω ∈ parentGroundStateFace h) :
    ∃ (D : ℕ) (_ : 0 < D) (A : MPSTensor d D) (ρ : Matrix (Fin D) (Fin D) ℂ)
      (hTP : ∑ s, (A s)ᴴ * A s = 1) (hρ : ρ.PosDef) (hTr : ρ.trace = 1)
      (hFix : Kraus.mapLM A ρ = ρ), D ^ 2 ≤ C ∧ IsNormalTensor A ∧
      quasiLocalExpectation A hTP hρ.posSemidef hFix (by rw [hTr]; exact one_ne_zero) = ω := by
  refine exists_normal_generators_of_isPure hω hinv
    ((eventually_ge_atTop R).mono fun N hN ↦ ?_).frequently
  obtain ⟨σ, hσ, -, hrep⟩ := exists_density_leftObservable hω.1 N
  refine ⟨σ, (rank_le_finrank_ker_of_trace_mul_eq_zero hσ
    (ManyBody.Interaction.posSemidef_hamiltonian_chainTranslates hh N) ?_).trans (hker N hN),
    fun X ↦ ?_⟩
  · rw [← hrep]
    exact apply_quasiLocalIntervalObservable_hamiltonian_chainTranslates_eq_zero ω.toLinearMap h
      hground.2 _ N
  · rw [← hrep, ← hinv (-(N : ℤ)) (quasiLocalIntervalObservable _ _ _ _),
      quasiLocalTranslation_quasiLocalIntervalObservable_eq, zero_add, leftObservable]

end TNLean.MPS.ParentHamiltonian
