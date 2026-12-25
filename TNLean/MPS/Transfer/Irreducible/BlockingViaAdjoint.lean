/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.Peripheral.Spectrum.Spectrum
public import QICLean.Algebra.Hermitian.CornerCompression
public import QICLean.Channel.Irreducible.InvariantProjection
public import QICLean.Kraus.Blocking
public import TNLean.MPS.Tensor
import QICLean.Channel.Peripheral.Irreducible.AbstractEigenvectors
import QICLean.Channel.Peripheral.Irreducible.LetterShift
import QICLean.Channel.Peripheral.Spectrum.AdjointSpectrum
import QICLean.Channel.Irreducible.AdjointFamily
import QICLean.Channel.KrausMap.KrausMap
import QICLean.Channel.Schwarz.Basic
import QICLean.Channel.Irreducible.Ergodicity
import QICLean.Kraus.Transfer
import Mathlib.RingTheory.RootsOfUnity.Complex
import QICLean.Algebra.Combinatorics.ZModCyclicSums

/-!
# Periodicity removal by blocking

The peripheral spectrum of an irreducible left-canonical tensor is a group of roots of unity
(`exists_peripheralEigenvalues_mapLM_eq_setOf_pow_eq_one`), so blocking by its order makes the
transfer map primitive (`exists_block_isPrimitive_of_TP_of_isIrreducibleFamily`). The file also
records the word-level cyclic projection shift (`evalWord_mul_cyclicProj`).
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder BigOperators

namespace MPSTensor

open Matrix Finset Complex

section CyclicProjShift

open scoped Fin.NatCast

/-- **Word-level cyclic shift**: a word $A^w=K_{w_1}\cdots K_{w_\ell}$ of
length $\ell$ moves each cyclic projection back by $\ell$ steps,
$A^wP_k=P_{k-\ell}A^w$.  In particular a word of length $m$ commutes with
every cyclic projection. -/
theorem evalWord_mul_cyclicProj {r n m : ℕ} [NeZero m]
    (K : Fin r → MatrixAlg n) (P : Fin m → MatrixAlg n)
    (hproj : ∀ k, IsOrthogonalProjection (P k))
    (hsum : ∑ k : Fin m, P k = 1)
    (hcyclic : ∀ k : Fin m, Kraus.mapLM (ι := Fin r) (n := Fin n) K (P (k + 1)) = P k) :
    ∀ (w : List (Fin r)) (k : Fin m),
      Kraus.evalWord K w * P k = P (k - (w.length : Fin m)) * Kraus.evalWord K w := by
  have hcyclicLM : ∀ k : Fin m, Kraus.mapLM K (P (k + 1)) = P k := fun k => hcyclic k
  intro w
  induction w with
  | nil =>
    intro k
    simp
  | cons v w ih =>
    intro k
    have hstep : K v * P (k - (w.length : Fin m)) =
        P (k - (w.length : Fin m) - 1) * K v := by
      have := Kraus.kraus_mul_cyclicProj K P hproj hsum hcyclicLM v
        (k - (w.length : Fin m) - 1)
      rwa [sub_add_cancel] at this
    calc Kraus.evalWord K (v :: w) * P k
        = K v * (Kraus.evalWord K w * P k) := by rw [Kraus.evalWord_cons, Matrix.mul_assoc]
      _ = K v * (P (k - (w.length : Fin m)) * Kraus.evalWord K w) := by rw [ih k]
      _ = (K v * P (k - (w.length : Fin m))) * Kraus.evalWord K w := by
          rw [Matrix.mul_assoc]
      _ = P (k - (w.length : Fin m) - 1) * (K v * Kraus.evalWord K w) := by
          rw [hstep, Matrix.mul_assoc]
      _ = P (k - ((v :: w).length : Fin m)) * Kraus.evalWord K (v :: w) := by
          rw [Kraus.evalWord_cons]
          congr 2
          rw [List.length_cons, Nat.cast_add, Nat.cast_one, sub_sub]

end CyclicProjShift

/-!
## Main theorem: periodicity removal by blocking

The peripheral spectrum of an irreducible trace-preserving transfer map is the group of `m`-th
roots of unity, by the cyclic structure of the adjoint, which is a unital Schwarz map.  Blocking
`m` sites therefore removes the period.
-/

/-- The peripheral eigenvalues of the transfer map of a left-canonical irreducible tensor are the
`m`-th roots of unity for some positive `m`.

Source: Wolf, *Quantum Channels & Operations*, Theorem 6.6(1), applied to the adjoint map. -/
theorem exists_peripheralEigenvalues_mapLM_eq_setOf_pow_eq_one
    {α : Type*} [Fintype α] {D : ℕ} [NeZero D] {A : MPTensor α (Fin D)}
    (hTP : Kraus.IsTP A) (hIrr : Kraus.IsIrreducibleFamily A) :
    ∃ m : ℕ, 0 < m ∧ peripheralEigenvalues (Kraus.mapLM A) = {μ : ℂ | μ ^ m = 1} := by
  have hUnital : Kraus.IsUnital (fun i => (A i)ᴴ) := Kraus.isUnital_conjTranspose hTP
  obtain ⟨m, hm, -, hrange, -⟩ := SchwarzMap.wolf_theorem_6_6
    (Kraus.mapLM (fun i => (A i)ᴴ)) (Kraus.isPositiveMap_mapLM _)
    (by simpa only [Kraus.mapLM_apply] using Kraus.map_one_of_isUnital _ hUnital)
    (Kraus.mapLM_isSchwarzMap _ hUnital)
    (Kraus.isIrreducibleMap_mapLM_conjTranspose A
      (Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily A hIrr))
  have : NeZero m := ⟨hm.ne'⟩
  have hroots : Set.range (fun j : Fin m => exp (2 * ↑Real.pi * I / ↑m) ^ (j : ℕ)) =
      {μ : ℂ | μ ^ m = 1} := by
    rw [← (isPrimitiveRoot_exp m hm.ne').powRange_eq_setOf_pow_eq_one]
    ext z
    simp [eq_comm]
  refine ⟨m, hm, Set.ext fun μ => ?_⟩
  rw [← star_injective.mem_set_image, ← Kraus.peripheralEigenvalues_mapLM_conjTranspose A,
    hrange, hroots, Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← star_pow, star_eq_iff_star_eq,
    star_one, eq_comm]

/-- Blocking the period of an irreducible left-canonical tensor gives a tensor whose transfer map is
primitive. -/
theorem exists_block_isPrimitive_of_TP_of_isIrreducibleFamily
    {α : Type*} [Fintype α] {D : ℕ} [NeZero D]
    (A : MPTensor α (Fin D))
    (hTP : ∑ i : α, (A i)ᴴ * A i = 1)
    (hIrrT : Kraus.IsIrreducibleFamily (ι := α) (n := Fin D) A) :
    ∃ p : ℕ, 0 < p ∧
      _root_.IsPrimitive
        (Kraus.mapLM (ι := (Fin p → α)) (n := Fin D)
          (Kraus.block A p)) := by
  obtain ⟨m, hm, hper⟩ := exists_peripheralEigenvalues_mapLM_eq_setOf_pow_eq_one hTP hIrrT
  obtain ⟨ρ, -, hρ, hfix, -⟩ := IsPositiveMap.exists_unique_density_fixedPoint_of_irreducible _
    (Kraus.isPositiveMap_mapLM A) (Kraus.isTracePreservingMap_mapLM_of_isTP A hTP)
    (Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily A hIrrT)
  refine ⟨m, hm, ?_⟩
  rw [Kraus.transferMap_block, _root_.isPrimitive_iff]
  exact peripheralEigenvalues_pow_eq_singleton _ hm (fun μ hμ => by rwa [hper] at hμ) ρ hfix
    (Matrix.PosDef.isUnit hρ).ne_zero

end MPSTensor
