/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.GroundSpace.IntersectionProperty
import TNLean.MPS.Tensor.Words.Basic
import QICLean.Kraus.Blocking
import QICLean.Kraus.NormalCommutant

/-!
# Suffix-window restrictions for parent-Hamiltonian ground spaces

This file introduces restriction maps obtained by fixing a prefix and reading the
last \(L\) sites of a state on \(K + L\) sites. It states the resulting matrix
identities needed for the open-chain range-reduction argument in
[Cirac--Perez-Garcia--Schuch--Verstraete 2021, arXiv:2011.12127,
Section IV.C, lines 2049--2094].

## Main results

- `MPSTensor.tailRestrictₗ` — fix a prefix and restrict to the suffix window
- `MPSTensor.tailRestrictₗ_groundSpaceMap` — suffix restriction preserves the
  ground-space form
- `MPSTensor.groundSpace_inTailGround` — a ground-space state restricts to
  ground-space states on every suffix slice
- `MPSTensor.exists_left_tail_compatibility` — extract matrices satisfying
  \(Z_j A^u = A_j Y_u\)
* `MPSTensor.exists_right_factor_of_evalWord_compatibility`,
  `MPSTensor.groundSpace_extend_right_of_isNBlkInjective`: growing back for block-injective
  parent-Hamiltonian ground spaces.

## References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2021] arXiv:2011.12127,
  Section IV.C, lines 2049--2078
-/

@[expose] public section

open scoped Matrix

section SuffixWindow

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-- Suffix restriction: fixing a prefix \(u\) and keeping the last
\(L\) sites of a state on \(K + L\) sites. -/
def tailRestrictₗ {K L : ℕ} (u : Fin K → α) :
    NSiteSpace α (K + L) →ₗ[ℂ] NSiteSpace α L where
  toFun ψ := fun σ => ψ (Fin.append u σ)
  map_add' ψ₁ ψ₂ := by
    ext σ
    simp
  map_smul' c ψ := by
    ext σ
    simp

omit [DecidableEq α] [Fintype α] in
@[simp] theorem tailRestrictₗ_apply {K L : ℕ} (u : Fin K → α)
    (ψ : NSiteSpace α (K + L)) (σ : Fin L → α) :
    tailRestrictₗ u ψ σ = ψ (Fin.append u σ) :=
  rfl

omit [DecidableEq α] [Fintype α] in
/-- Restricting the last site after fixing a prefix is the same as first
restricting the last site and then fixing the prefix. -/
@[simp] theorem tailRestrictₗ_restrictLast {K L : ℕ} (u : Fin K → α)
    (ψ : NSiteSpace α (K + L + 1)) (j : α) :
    restrictLast (tailRestrictₗ u ψ) j = tailRestrictₗ u (restrictLast ψ j) := by
  ext σ
  simp only [restrictLast_apply, tailRestrictₗ_apply]
  rw [Fin.append_snoc]

omit [DecidableEq α] [Fintype α] in
/-- Restricting a ground-space vector of length \(L + 1\) by fixing the last site
produces the expected boundary matrix \(A_j X\). -/
@[simp] theorem restrictLast_groundSpaceMap [Finite α] (A : MPTensor α (Fin D)) {L : ℕ}
    (j : α) (X : Matrix (Fin D) (Fin D) ℂ) :
    restrictLast (groundSpaceMap A (L + 1) X) j = groundSpaceMap A L (A j * X) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  ext σ
  simp only [restrictLast_apply, groundSpaceMap_apply]
  rw [evalWord_ofFn_snoc]
  simp [Matrix.mul_assoc]

omit [DecidableEq α] [Fintype α] in
/-- Restricting a ground-space vector of length \(L + 1\) by fixing the first site
produces the expected boundary matrix \(X A_i\). -/
@[simp] theorem restrictFirst_groundSpaceMap [Finite α] (A : MPTensor α (Fin D)) {L : ℕ}
    (i : α) (X : Matrix (Fin D) (Fin D) ℂ) :
    restrictFirst (groundSpaceMap A (L + 1) X) i = groundSpaceMap A L (X * A i) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  ext σ
  simp only [restrictFirst_apply, groundSpaceMap_apply, evalWord_ofFn_cons]
  calc
    Matrix.trace ((A i * Kraus.evalWord A (List.ofFn σ)) * X)
        = Matrix.trace (X * (A i * Kraus.evalWord A (List.ofFn σ))) := by
            rw [Matrix.trace_mul_comm]
    _ = Matrix.trace ((X * A i) * Kraus.evalWord A (List.ofFn σ)) := by
          rw [Matrix.mul_assoc]
    _ = Matrix.trace (Kraus.evalWord A (List.ofFn σ) * (X * A i)) := by
          rw [Matrix.trace_mul_comm]

omit [DecidableEq α] [Fintype α] in
/-- Restricting a ground-space vector to a suffix slice preserves the ground-space
form, with the prefix word moved to the right boundary matrix by trace cyclicity. -/
@[simp] theorem tailRestrictₗ_groundSpaceMap (A : MPTensor α (Fin D)) {K L : ℕ}
    (u : Fin K → α) (X : Matrix (Fin D) (Fin D) ℂ) :
    tailRestrictₗ u (groundSpaceMap A (K + L) X) =
      groundSpaceMap A L (X * Kraus.evalWord A (List.ofFn u)) := by
  ext σ
  calc
    tailRestrictₗ u (groundSpaceMap A (K + L) X) σ
        = Matrix.trace (Kraus.evalWord A (List.ofFn (Fin.append u σ)) * X) := by
            simp [groundSpaceMap_apply]
    _ = Matrix.trace (Kraus.evalWord A (List.ofFn σ) * (X * Kraus.evalWord A (List.ofFn u))) := by
          rw [List.ofFn_fin_append, Kraus.evalWord_append]
          symm
          simpa [Matrix.mul_assoc] using
            (Matrix.trace_mul_cycle'
              (Kraus.evalWord A (List.ofFn σ))
              X
              (Kraus.evalWord A (List.ofFn u)))
    _ = groundSpaceMap A L (X * Kraus.evalWord A (List.ofFn u)) σ := by
          simp [groundSpaceMap_apply]

/-- A state on \(K + L\) sites lies in the tail ground condition if every fixed
prefix gives an \(L\)-site ground-space vector. -/
def InTailGround (A : MPTensor α (Fin D)) (K L : ℕ) (ψ : NSiteSpace α (K + L)) : Prop :=
  ∀ u : Fin K → α, tailRestrictₗ u ψ ∈ groundSpace A L

omit [DecidableEq α] [Fintype α] in
/-- A ground-space vector restricts to a ground-space vector on every suffix
slice. -/
theorem groundSpace_inTailGround [Finite α] (A : MPTensor α (Fin D)) (K L : ℕ)
    {ψ : NSiteSpace α (K + L)} (hψ : ψ ∈ groundSpace A (K + L)) :
    InTailGround A K L ψ := by
  classical
  have : Fintype α := Fintype.ofFinite α
  intro u
  rw [groundSpace, LinearMap.mem_range] at hψ ⊢
  obtain ⟨X, rfl⟩ := hψ
  refine ⟨X * Kraus.evalWord A (List.ofFn u), ?_⟩
  exact (tailRestrictₗ_groundSpaceMap (A := A) u X).symm

omit [DecidableEq α] [Fintype α] in
/-- From the long left-window condition and the suffix-window condition, extract
boundary matrices satisfying the common overlap identity
\(Z_j A^u = A_j Y_u\). -/
theorem exists_left_tail_compatibility [Finite α] {A : MPTensor α (Fin D)} {K L₀ : ℕ}
    (hInj : Kraus.IsNBlkInjective A L₀) {ψ : NSiteSpace α (K + L₀ + 1)}
    (hLeft : InLeftGround A (K + L₀) ψ)
    (hTail : InTailGround A K (L₀ + 1) ψ) :
    ∃ Z : α → Matrix (Fin D) (Fin D) ℂ,
      ∃ Y : (Fin K → α) → Matrix (Fin D) (Fin D) ℂ,
        (∀ j : α, restrictLast ψ j = groundSpaceMap A (K + L₀) (Z j)) ∧
        (∀ u : Fin K → α, tailRestrictₗ u ψ = groundSpaceMap A (L₀ + 1) (Y u)) ∧
        (∀ (j : α) (u : Fin K → α),
          Z j * Kraus.evalWord A (List.ofFn u) = A j * Y u) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have hLeft' :
      ∀ j : α, ∃ Z : Matrix (Fin D) (Fin D) ℂ,
        restrictLast ψ j = groundSpaceMap A (K + L₀) Z := by
    intro j
    have hj := hLeft j
    rw [groundSpace, LinearMap.mem_range] at hj
    rcases hj with ⟨Z, hZ⟩
    exact ⟨Z, hZ.symm⟩
  choose Z hZ using hLeft'
  have hTail' :
      ∀ u : Fin K → α, ∃ Y : Matrix (Fin D) (Fin D) ℂ,
        tailRestrictₗ u ψ = groundSpaceMap A (L₀ + 1) Y := by
    intro u
    have hu := hTail u
    rw [groundSpace, LinearMap.mem_range] at hu
    rcases hu with ⟨Y, hY⟩
    exact ⟨Y, hY.symm⟩
  choose Y hY using hTail'
  have hCompat : ∀ (j : α) (u : Fin K → α),
      Z j * Kraus.evalWord A (List.ofFn u) = A j * Y u := by
    intro j u
    apply groundSpaceMap_injective_of_isNBlkInjective hInj
    have hLeftSlice :
        tailRestrictₗ u (restrictLast ψ j) =
          groundSpaceMap A L₀ (Z j * Kraus.evalWord A (List.ofFn u)) := by
      rw [hZ j]
      exact tailRestrictₗ_groundSpaceMap (A := A) u (Z j)
    have hTailSlice :
        tailRestrictₗ u (restrictLast ψ j) = groundSpaceMap A L₀ (A j * Y u) := by
      calc
        tailRestrictₗ u (restrictLast ψ j)
            = restrictLast (tailRestrictₗ u ψ) j := by
                exact (tailRestrictₗ_restrictLast (u := u) (ψ := ψ) (j := j)).symm
        _ = restrictLast (groundSpaceMap A (L₀ + 1) (Y u)) j := by
              rw [hY u]
        _ = groundSpaceMap A L₀ (A j * Y u) := by
              exact restrictLast_groundSpaceMap (A := A) (j := j) (X := Y u)
    exact hLeftSlice.symm.trans hTailSlice
  exact ⟨Z, Y, hZ, hY, hCompat⟩

end MPSTensor

end SuffixWindow

section ExtendRight

/-!
## Growing back for block-injective parent-Hamiltonian ground spaces

This file proves the open-chain grow-back step from
[Cirac--Perez-Garcia--Schuch--Verstraete 2021, arXiv:2011.12127,
Section IV.C, lines 2049--2094].
Starting from the compatibility family extracted by
`MPSTensor.exists_left_tail_compatibility`, we show that block injectivity forces
all boundary matrices `Z j` to share a common right factor. This yields the
open-chain extension theorem `groundSpace_extend_right_of_isNBlkInjective`.

### Main results

- `MPSTensor.exists_right_factor_of_evalWord_compatibility` — common right-factor
  extraction from universal word compatibility
- `MPSTensor.groundSpace_extend_right_of_isNBlkInjective` — if the long left
  window and the suffix window both lie in the ground space, then the whole
  state lies in the ground space

### References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2021] arXiv:2011.12127,
  Section IV.C, lines 2049--2078
-/

namespace MPSTensor

variable {α : Type*} {D : ℕ}

/-- Inverting step: if a family of boundary matrices satisfies the compatibility
identity \(Z_j A^σ = A_j Y_σ\) for every length-\(K\) word \(σ\), then all \(Z_j\)
share a common right factor.

The matrices \(M\) with \(Z_jM=A_jY\) for one \(Y\) and all \(j\) form a subspace. It contains every
word of length \(K+L₀\), so it contains the identity. -/
theorem exists_right_factor_of_evalWord_compatibility [Finite α]
    {A : MPTensor α (Fin D)} {K L₀ : ℕ}
    (hInj : Kraus.IsNBlkInjective A L₀) (hL₀ : 0 < L₀)
    {Z : α → Matrix (Fin D) (Fin D) ℂ}
    (hCompat : ∀ σ : Fin K → α, ∃ Yσ : Matrix (Fin D) (Fin D) ℂ,
      ∀ j : α, Z j * Kraus.evalWord A (List.ofFn σ) = A j * Yσ) :
    ∃ X : Matrix (Fin D) (Fin D) ℂ, ∀ j : α, Z j = A j * X := by
  have : Fintype α := Fintype.ofFinite α
  let S : Submodule ℂ (Matrix (Fin D) (Fin D) ℂ) :=
    { carrier := {M | ∃ Y, ∀ j, Z j * M = A j * Y}
      zero_mem' := ⟨0, fun j ↦ by simp⟩
      add_mem' := fun ⟨Y, hY⟩ ⟨Y', hY'⟩ ↦
        ⟨Y + Y', fun j ↦ by rw [Matrix.mul_add, Matrix.mul_add, hY, hY']⟩
      smul_mem' := fun c _ ⟨Y, hY⟩ ↦
        ⟨c • Y, fun j ↦ by rw [Matrix.mul_smul, Matrix.mul_smul, hY]⟩ }
  have hS : S = ⊤ := by
    rw [← top_le_iff, ← (Kraus.isNBlkInjective_of_le hL₀ hInj (Nat.le_add_left L₀ K) :
      Kraus.wordSpan A (K + L₀) = ⊤)]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨σ, rfl⟩
    obtain ⟨Y, hY⟩ := hCompat fun k ↦ σ (Fin.castAdd L₀ k)
    refine ⟨Y * Kraus.evalWord A (List.ofFn fun k ↦ σ (Fin.natAdd K k)), fun j ↦ ?_⟩
    rw [← Matrix.mul_assoc, ← hY, Matrix.mul_assoc, ← Kraus.evalWord_append,
      ← List.ofFn_fin_append, Fin.append_castAdd_natAdd]
  obtain ⟨X, hX⟩ := hS.ge (Submodule.mem_top (x := 1))
  exact ⟨X, fun j ↦ by rw [← hX j, Matrix.mul_one]⟩

/-- If two adjacent open-chain windows satisfy the ground-space condition at the
injectivity length \(L₀ + 1\), then the full \((K + L₀ + 1)\)-site state is itself
in the open-chain ground space. -/
theorem groundSpace_extend_right_of_isNBlkInjective [Finite α]
    [NeZero D] {A : MPTensor α (Fin D)} {K L₀ : ℕ} (hInj : Kraus.IsNBlkInjective A L₀)
    (hL₀ : 0 < L₀) {ψ : NSiteSpace α (K + L₀ + 1)}
    (hLeft : InLeftGround A (K + L₀) ψ)
    (hTail : InTailGround A K (L₀ + 1) ψ) :
    ψ ∈ groundSpace A (K + L₀ + 1) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨Z, Y, hZ, _hY, hCompat⟩ :=
    exists_left_tail_compatibility (A := A) hInj hLeft hTail
  obtain ⟨X, hX⟩ :=
    exists_right_factor_of_evalWord_compatibility (A := A) hInj hL₀
      (Z := Z) (fun σ => ⟨Y σ, fun j => hCompat j σ⟩)
  have hSlices : ∀ j : α,
      restrictLast ψ j = restrictLast (groundSpaceMap A (K + L₀ + 1) X) j := by
    intro j
    rw [hZ j, hX j]
    exact (restrictLast_groundSpaceMap (A := A) (L := K + L₀) (j := j) (X := X)).symm
  have hψ : ψ = groundSpaceMap A (K + L₀ + 1) X := by
    ext τ
    have hτ := congrArg (fun ξ => ξ (Fin.init τ)) (hSlices (τ (Fin.last _)))
    simpa [restrictLast_apply, Fin.snoc_init_self] using hτ
  rw [groundSpace, LinearMap.mem_range]
  exact ⟨X, hψ.symm⟩

end MPSTensor

end ExtendRight
