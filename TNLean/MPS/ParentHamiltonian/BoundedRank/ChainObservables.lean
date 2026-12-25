/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.QuasiLocalState.QuasiLocalCommutatorLocality
public import TNLean.MPS.ParentHamiltonian.Stationary.UpperTriangularSupport
public import TNLean.QCA.State.StateSpace
import QICLean.Channel.Entanglement.ChoiCertificate

/-!
# Local observables of a half chain and supports of local densities

The observables of the sites \([-n, 0)\), for all \(n\), form the local algebra of the left half
chain. This file records how these observables are embedded into each other, how observables on
adjacent intervals multiply, that they generate a dense subspace together with those of the right
half chain, and the order of the supports of the local densities of a state.

Context: Matsui's theorem as quoted in arXiv:2011.12127, lines 2146--2153.
-/

@[expose] public section

open MPSTensor SpinChain
open SpinSystem (localObservable localInclusion algebraicToQuasiLocal quasiLocalObservable
  quasiLocalObservable_localInclusion quasiLocalTranslation)
open scoped Matrix BigOperators ComplexOrder

namespace TNLean.MPS.ParentHamiltonian

variable {d : ℕ}

lemma placeAlong_chainWindow_eq_appendObservable_one {m n : ℕ}
    (X : Matrix (Cfg d m) (Cfg d m) ℂ) :
    ManyBody.placeAlong (X := fun _ ↦ Fin d)
      (ManyBody.chainWindow 0 (by omega : 0 + m ≤ m + n)) X = appendObservable X 1 := by
  ext τ σ
  rw [placeAlong_chainWindow_apply, appendObservable_apply, Matrix.one_apply]
  have hiff : (∀ k : Fin (m + n), ¬ (0 ≤ k.val ∧ k.val < 0 + m) → τ k = σ k) ↔
      ((fun i ↦ τ (Fin.natAdd m i)) = fun i ↦ σ (Fin.natAdd m i)) := by
    refine ⟨fun h ↦ funext fun i ↦ h _ (by simp), fun h k hk ↦ ?_⟩
    obtain ⟨i, rfl⟩ : ∃ i : Fin n, k = Fin.natAdd m i :=
      ⟨⟨k.val - m, by omega⟩, Fin.ext (by simp only [Fin.val_natAdd]; omega)⟩
    exact congrFun h i
  have h0 (ρ : Cfg d (m + n)) : (fun j : Fin m ↦ ρ ⟨0 + j.val, by omega⟩) =
      fun i ↦ ρ (Fin.castAdd n i) := funext fun j ↦ congrArg ρ (Fin.ext (by simp))
  simp only [hiff, h0, mul_ite, mul_one, mul_zero]

lemma placeAlong_chainWindow_eq_one_appendObservable {m n : ℕ}
    (Y : Matrix (Cfg d n) (Cfg d n) ℂ) :
    ManyBody.placeAlong (X := fun _ ↦ Fin d)
      (ManyBody.chainWindow m (le_refl (m + n))) Y = appendObservable 1 Y := by
  ext τ σ
  rw [placeAlong_chainWindow_apply, appendObservable_apply, Matrix.one_apply]
  have hiff : (∀ k : Fin (m + n), ¬ (m ≤ k.val ∧ k.val < m + n) → τ k = σ k) ↔
      ((fun i ↦ τ (Fin.castAdd n i)) = fun i ↦ σ (Fin.castAdd n i)) := by
    refine ⟨fun h ↦ funext fun i ↦ h _ (by simp), fun h k hk ↦ ?_⟩
    exact congrFun h ⟨k.val, by omega⟩
  simp only [hiff, ite_mul, one_mul, zero_mul]
  rfl

variable [NeZero d]

lemma intervalObservable_appendObservable_one (a : ℤ) {m n : ℕ}
    (X : Matrix (Cfg d m) (Cfg d m) ℂ) :
    quasiLocalIntervalObservable (Fin d) a (m + n) (appendObservable X 1) =
      quasiLocalIntervalObservable (Fin d) a m X := by
  rw [← placeAlong_chainWindow_eq_appendObservable_one,
    quasiLocalIntervalObservable_placeAlong_chainWindow, Nat.cast_zero, add_zero]

lemma intervalObservable_one_appendObservable (a : ℤ) {m n : ℕ}
    (Y : Matrix (Cfg d n) (Cfg d n) ℂ) :
    quasiLocalIntervalObservable (Fin d) a (m + n) (appendObservable 1 Y) =
      quasiLocalIntervalObservable (Fin d) (a + m) n Y := by
  rw [← placeAlong_chainWindow_eq_one_appendObservable,
    quasiLocalIntervalObservable_placeAlong_chainWindow]

/-- A product observable on two adjacent intervals is the product of its factors. -/
lemma intervalObservable_appendObservable (a : ℤ) {m n : ℕ}
    (X : Matrix (Cfg d m) (Cfg d m) ℂ) (Y : Matrix (Cfg d n) (Cfg d n) ℂ) :
    quasiLocalIntervalObservable (Fin d) a (m + n) (appendObservable X Y) =
      quasiLocalIntervalObservable (Fin d) a m X *
        quasiLocalIntervalObservable (Fin d) (a + m) n Y := by
  rw [← intervalObservable_appendObservable_one (n := n) a X,
    ← intervalObservable_one_appendObservable (m := m) a Y, ← map_mul, appendObservable_mul,
    mul_one, one_mul]

/-- Observables on adjacent intervals commute. -/
lemma intervalObservable_mul_comm (a : ℤ) {m n : ℕ}
    (X : Matrix (Cfg d m) (Cfg d m) ℂ) (Y : Matrix (Cfg d n) (Cfg d n) ℂ) :
    quasiLocalIntervalObservable (Fin d) (a + m) n Y *
        quasiLocalIntervalObservable (Fin d) a m X =
      quasiLocalIntervalObservable (Fin d) a m X *
        quasiLocalIntervalObservable (Fin d) (a + m) n Y := by
  rw [← intervalObservable_appendObservable, ← intervalObservable_appendObservable_one (n := n) a X,
    ← intervalObservable_one_appendObservable (m := m) a Y, ← map_mul, appendObservable_mul,
    mul_one, one_mul]

omit [NeZero d] in
/-- A product of projections on two adjacent blocks of sites is a projection. -/
lemma isStarProjection_appendObservable {m n : ℕ} {P : Matrix (Cfg d m) (Cfg d m) ℂ}
    {Q : Matrix (Cfg d n) (Cfg d n) ℂ} (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    IsStarProjection (appendObservable P Q) := by
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem, appendObservable_mul, hP.isIdempotentElem.eq, hQ.isIdempotentElem.eq]
  · ext τ σ
    have h1 := congrFun (congrFun hP.isSelfAdjoint.star_eq fun i ↦ τ (Fin.castAdd n i))
      fun i ↦ σ (Fin.castAdd n i)
    have h2 := congrFun (congrFun hQ.isSelfAdjoint.star_eq fun i ↦ τ (Fin.natAdd m i))
      fun i ↦ σ (Fin.natAdd m i)
    rw [Matrix.star_apply] at h1 h2 ⊢
    rw [appendObservable_apply, appendObservable_apply, star_mul', h1, h2]

omit [NeZero d] in
/-- Matrix units on two adjacent blocks of sites. -/
lemma appendObservable_single {m n : ℕ} (σ τ : Cfg d m) (σ' τ' : Cfg d n) :
    appendObservable (Matrix.single σ τ (1 : ℂ)) (Matrix.single σ' τ' 1) =
      Matrix.single (Fin.append σ σ') (Fin.append τ τ') 1 := by
  rw [appendObservable, Matrix.single_kronecker_single, one_mul, Matrix.reindex_apply,
    Matrix.submatrix_single_equiv]
  rfl

omit [NeZero d] in
/-- Every observable on \(m+n\) sites is a combination of products. -/
lemma mem_of_forall_appendObservable_mem {M : Type*} [AddCommGroup M] [Module ℂ M] {m n : ℕ}
    (f : Matrix (Cfg d (m + n)) (Cfg d (m + n)) ℂ →ₗ[ℂ] M) (S : Submodule ℂ M)
    (h : ∀ X Y, f (appendObservable X Y) ∈ S) (Z : Matrix (Cfg d (m + n)) (Cfg d (m + n)) ℂ) :
    f Z ∈ S := by
  rw [Matrix.matrix_eq_sum_single Z, map_sum]
  refine sum_mem fun σ _ ↦ ?_
  rw [map_sum]
  refine sum_mem fun τ _ ↦ ?_
  rw [← mul_one (Z σ τ), ← smul_eq_mul, ← Matrix.smul_single, map_smul]
  refine S.smul_mem _ ?_
  have := h (Matrix.single (fun i ↦ σ (Fin.castAdd n i)) (fun i ↦ τ (Fin.castAdd n i)) 1)
    (Matrix.single (fun i ↦ σ (Fin.natAdd m i)) (fun i ↦ τ (Fin.natAdd m i)) 1)
  rwa [appendObservable_single, Fin.append_castAdd_natAdd, Fin.append_castAdd_natAdd] at this

/-- The observables of the sites \([-n, 0)\). -/
noncomputable def leftObservable (d : ℕ) [NeZero d] (n : ℕ) :
    Matrix (Cfg d n) (Cfg d n) ℂ →⋆ₐ[ℂ] QuasiLocalAlgebra (Fin d) :=
  quasiLocalIntervalObservable (Fin d) (-(n : ℤ)) n

/-- The sites \([-n, 0)\) are the last \(n\) of the sites \([-(m+n), 0)\). -/
lemma leftObservable_one_appendObservable (m n : ℕ) (Y : Matrix (Cfg d n) (Cfg d n) ℂ) :
    leftObservable d (m + n) (appendObservable 1 Y) = leftObservable d n Y := by
  rw [leftObservable, intervalObservable_one_appendObservable, leftObservable]
  congr 2
  push_cast; ring

/-- Translation by one site to the left, in the coordinates of the left half chain. -/
lemma translation_leftObservable (n : ℕ) (Y : Matrix (Cfg d n) (Cfg d n) ℂ) :
    quasiLocalTranslation ℤ (Fin d) (-1) (leftObservable d n Y) =
      leftObservable d (n + 1) (appendObservable Y 1) := by
  rw [leftObservable, quasiLocalTranslation_quasiLocalIntervalObservable_eq, leftObservable,
    intervalObservable_appendObservable_one]
  congr 2
  push_cast; ring

/-- A property that defines a closed set and holds for the observables of all intervals
\([-m, n)\) holds for all quasi-local observables. -/
lemma quasiLocal_induction {p : QuasiLocalAlgebra (Fin d) → Prop} (hp : IsClosed {X | p X})
    (h : ∀ (m n : ℕ) (Z : Matrix (Cfg d (m + n)) (Cfg d (m + n)) ℂ),
      p (quasiLocalIntervalObservable (Fin d) (-(m : ℤ)) (m + n) Z))
    (X : QuasiLocalAlgebra (Fin d)) : p X := by
  refine UniformSpace.Completion.induction_on X hp fun Y ↦ ?_
  induction Y using DirectLimit.induction with
  | _ Λ Z =>
    obtain ⟨a, N, hΛ⟩ := exists_subset_finiteChainRegion Λ
    have hΛ' : Λ ⊆ finiteChainRegion (-(a.natAbs : ℤ)) (a.natAbs + (a + N).natAbs) :=
      hΛ.trans fun x hx ↦ by
        simp only [finiteChainRegion, Finset.mem_Ico] at *
        omega
    have hObs : algebraicToQuasiLocal (Fin d) (localObservable (Fin d) Λ Z) =
        quasiLocalIntervalObservable (Fin d) (-(a.natAbs : ℤ)) (a.natAbs + (a + N).natAbs)
          (intervalCoordinates (Fin d) _ _ (localInclusion hΛ' Z)) := by
      change quasiLocalObservable (Fin d) Λ Z = _
      rw [← quasiLocalObservable_localInclusion (fun _ ↦ Fin d) hΛ' Z,
        quasiLocalIntervalObservable_apply, StarAlgEquiv.symm_apply_apply]
    change p (algebraicToQuasiLocal (Fin d) (localObservable (Fin d) Λ Z))
    rw [hObs]
    exact h _ _ _

/-- A density of expectation one on a projection has its support below that projection. -/
lemma mul_supportProj_eq_of_trace_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {σ f : Matrix n n ℂ} (hσ : σ.PosSemidef) (htr : σ.trace = 1) (hf : IsStarProjection f)
    (h : (σ * f).trace = 1) : f * hσ.supportProj = hσ.supportProj := by
  have hg : IsStarProjection (1 - f) := hf.one_sub
  have hg1 : (1 - f)ᴴ = 1 - f := hg.isSelfAdjoint
  have h0 : ((1 - f)ᴴ * σ * (1 - f)).trace = 0 := by
    rw [hg1, Matrix.trace_mul_cycle, hg.isIdempotentElem.eq, Matrix.trace_mul_comm, mul_sub,
      mul_one, Matrix.trace_sub, htr, h, sub_self]
  have h1 : (1 - f)ᴴ * σ * (1 - f) = 0 :=
    (hσ.conjTranspose_mul_mul_same (1 - f)).trace_eq_zero_iff.mp h0
  have h2 : σ * (1 - f) = 0 := (hσ.mul_eq_zero_iff_conjTranspose_mul_mul_eq_zero _).mpr h1
  have h3 : (1 - f) * σ = 0 := by
    have := congrArg Matrix.conjTranspose h2
    rwa [Matrix.conjTranspose_mul, hσ.isHermitian.eq, hg1, Matrix.conjTranspose_zero] at this
  obtain ⟨W, hW⟩ := hσ.exists_supportProj_eq_mul
  have h4 : (1 - f) * hσ.supportProj = 0 := by rw [hW, ← mul_assoc, h3, zero_mul]
  rwa [sub_mul, one_mul, sub_eq_zero, eq_comm] at h4

end TNLean.MPS.ParentHamiltonian
