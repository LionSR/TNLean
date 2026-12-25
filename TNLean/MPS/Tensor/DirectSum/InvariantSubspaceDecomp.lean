/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Kraus.ProjectionTriangularTrace
public import TNLean.MPS.Tensor.DirectSum.BlockAssembly
import Mathlib.Analysis.Matrix.PosDef

/-!
# Projection-triangular trace bridge

This file connects the generic projection-triangular word-trace theorem to
`MPTensor.SameMPV`.

## Basic lemmas for invariant subspace decompositions

This module provides the explicit two-block tensor constructor and the elementary
matrix-evaluation lemmas used in the invariant-subspace decomposition theorem.

## Invariant subspace decomposition for MPS tensors

This module formalizes the standard Wolf/Cirac/Verstraete canonical-form reduction step

> invariant projection $P$  $\Rightarrow$ block upper-triangular form  $\Rightarrow$
> drop strict off-diagonal blocks  $\Rightarrow$ explicit 2-block direct sum.

Concretely, if an MPS tensor `A : MPTensor α (Fin D)` admits an invariant orthogonal projection `P`
(in the sense that `(1 - P) * A i * P = 0` for every physical index `i`), then `A` is MPV-
equivalent to a block-diagonal tensor with two smaller bond dimensions.

This is the "invariant subspace ⇒ direct sum decomposition" step used in canonical-form existence
arguments before blocking/normalization.

### External input — canonical-form recursion of Pérez-García, Verstraete, Wolf, and Cirac

This file formalizes the direct-sum decomposition step once an invariant
projection has already been obtained.  In Pérez-García, Verstraete, Wolf, and
Cirac this is deliberately the trace-splitting part of the singular positive
fixed-point argument, not a replacement for the preceding singular positive
fixed-point step that produces the projection:

> **Pérez-García, Verstraete, Wolf, and Cirac, Theorem Th:TIcanonical,
> proof lines 771–815.**
> The source first derives the invariant support projection from a singular
> positive fixed point in lines 771–783.  The results below take such an
> invariant projection as an input and formalize the finite-ring trace split of
> lines 785–815, where the tensor is replaced by a direct sum of smaller blocks.
> The strict dimension decrease
> (`exists_twoBlock_decomp_of_lowerZero_strict`) guarantees termination of the
> canonical-form recursion.

> **Cirac, Pérez-García, Schuch, and Verstraete, arXiv:1606.00608,
> lines 201–217.**
> The same step in the "canonical forms" reduction: invariant projection ⇒
> block upper-triangular ⇒ drop strict off-diagonal blocks ⇒ explicit 2-block
> direct sum.  This is the Wolf/Cirac/Verstraete canonical-form reduction.

The formal statements:

* `exists_twoBlock_decomp_of_lowerZero` — invariant projection ⇒ two-block direct sum
  with MPV equivalence (`SameMPV`)
* `exists_twoBlock_decomp_of_lowerZero_strict` — the strict dimension decrease variant
  (both block dimensions strictly smaller than `D`), which is the key ingredient for
  proving termination of the canonical-form recursion
-/

@[expose] public section

open MPTensor

section

open scoped Matrix

namespace MPSTensor

variable {α : Type*} {D : ℕ}

/-- If the lower-left blocks vanish with respect to a projection `P`, then dropping the
off-diagonal blocks does not change the MPV family. -/
theorem sameMPV_diagPart_of_lowerZero [Finite α]
    (A : MPTensor α (Fin D)) (P : Matrix (Fin D) (Fin D) ℂ)
    (hP : IsOrthogonalProjection P)
    (hLower : ∀ i : α, (1 - P) * A i * P = 0) :
    SameMPV A (Kraus.diagPart A P) := by
  have : Fintype α := Fintype.ofFinite α
  intro N σ
  simp only [mpv, coeff]
  exact Kraus.trace_evalWord_diagPart_eq A P hP hLower (List.ofFn σ)

end MPSTensor

end

section

open scoped Matrix BigOperators

namespace MPSTensor

variable {α : Type*} [Fintype α] {D : ℕ}

/-! ## Two-block block-diagonal constructor

We state the `r = 2` special case of `toTensorFromBlocks` with weights `μ ≡ 1` in a dedicated
constructor. This keeps statements readable and avoids elaboration timeouts from large dependent
`Fin.cases` terms.
-/

section TwoBlock

variable {n m : ℕ}

/-- The `Fin 2`-indexed family of blocks used to build a 2-block tensor.

This is just `A₁` on `0` and `A₂` on `1`.
-/
noncomputable def twoBlockBlocks (A₁ : MPTensor α (Fin n)) (A₂ : MPTensor α (Fin m)) :
    (k : Fin 2) → MPTensor α (Fin (![n, m] k)) :=
  fun k =>
    Fin.cases (motive := fun k => MPTensor α (Fin (![n, m] k)))
      (by
        -- At `k = 0`, the dimension is definitionally `n`.
        exact A₁)
      (fun j => by
        -- Here `j : Fin 1`, so we split into the (only) case `j = 0`.
        refine
          Fin.cases (motive := fun j => MPTensor α (Fin (![n, m] (Fin.succ j))))
            (by
              -- At `j = 0`, the dimension is definitionally `m`.
              exact A₂)
            (fun j0 => by
              -- `j0 : Fin 0` is impossible.
              exact (Fin.elim0 j0))
            j)
      k

/-- Assemble two blocks into a block-diagonal tensor via `toTensorFromBlocks` with weights
`μ ≡ 1`.

This is the explicit 2-block direct sum tensor used throughout canonical-form arguments.
-/
noncomputable def twoBlockTensor (A₁ : MPTensor α (Fin n)) (A₂ : MPTensor α (Fin m)) :
    MPTensor α (Fin (n + m)) :=
  toTensorFromBlocks (α := α) (r := 2) (dim := ![n, m])
    (μ := fun _ => (1 : ℂ)) (A := twoBlockBlocks (α := α) (n := n) (m := m) A₁ A₂)

end TwoBlock

/-! ## Block-diagonal evaluation / trace lemmas -/

section BlockDiagAux

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

/-- Trace of a block-diagonal `2×2` matrix is the sum of its diagonal-block traces. -/
lemma trace_fromBlocks_diag (X : Matrix ι₁ ι₁ ℂ) (Z : Matrix ι₂ ι₂ ℂ) :
    Matrix.trace (Matrix.fromBlocks X 0 0 Z) = Matrix.trace X + Matrix.trace Z := by
  classical
  simp [Matrix.trace, Fintype.sum_sum_type]

end BlockDiagAux

/-! ## Unitary conjugation preserves MPVs -/

/-- Conjugating all letters by a unitary matrix does not change the MPV family. -/
theorem sameMPV_conj_unitary {α : Type*} (A : MPTensor α (Fin D))
    (U : ↥(Matrix.unitaryGroup (Fin D) ℂ)) :
    SameMPV A (fun i => (star (U : Matrix (Fin D) (Fin D) ℂ)) * A i * (U : Matrix _ _ ℂ)) := by
  intro N σ
  have hU : (U : Matrix (Fin D) (Fin D) ℂ) * star (U : Matrix _ _ ℂ) = 1 :=
    Unitary.mul_star_self_of_mem U.property
  have h := Kraus.evalWord_intertwine A
    (fun i => star (U : Matrix (Fin D) (Fin D) ℂ) * A i * (U : Matrix _ _ ℂ)) U
    (fun i ↦ by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul]) (List.ofFn σ)
  simp only [mpv, coeff]
  rw [← Matrix.mul_one (Kraus.evalWord A _), ← hU, ← Matrix.mul_assoc, h, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, Unitary.star_mul_self_of_mem U.property, Matrix.one_mul]

end MPSTensor

end

section

open scoped Matrix BigOperators

namespace MPSTensor

variable {α : Type*} {D : ℕ}

/-! ## Two-block MPV evaluation -/

/-- The MPV of a two-block tensor is the sum of the MPVs of its two blocks. -/
lemma mpv_twoBlockTensor_eq {n m N : ℕ}
    (A₁ : MPTensor α (Fin n)) (A₂ : MPTensor α (Fin m)) (σ : Fin N → α) :
    mpv (twoBlockTensor (α := α) (n := n) (m := m) A₁ A₂) σ =
      mpv A₁ σ + mpv A₂ σ := by
  refine (mpv_toTensorFromBlocks_eq_sum _ _ σ).trans ?_
  rw [Fin.sum_univ_two, one_pow, one_smul, one_smul]
  rfl

/-! ## Invariant projection ⇒ two-block block diagonal tensor

### Spectral splitting and block extraction
-/

/-- Two-block decomposition from isometries `V`, `W` with `V * Vᴴ = P` and `W * Wᴴ = 1 - P`: the
blocks are the compressions `Vᴴ * A i * V` and `Wᴴ * A i * W`. Invariance gives
`A i * V = V * A₁ i` and `Wᴴ * A i = A₂ i * Wᴴ`, so the trace of every word splits. The trace
identity records the first block dimension, from which the strict theorem derives both positivity
bounds. -/
private theorem exists_twoBlock_decomp_of_lowerZero_aux
    (A : MPTensor α (Fin D))
    (P : Matrix (Fin D) (Fin D) ℂ)
    (hP : IsOrthogonalProjection P)
    (hLower : ∀ i : α, (1 - P) * A i * P = 0) :
    ∃ (n m : ℕ) (_ : n + m = D)
      (A₁ : MPTensor α (Fin n)) (A₂ : MPTensor α (Fin m)),
      SameMPV A (twoBlockTensor (α := α) (n := n) (m := m) A₁ A₂) ∧
        (n : ℂ) = Matrix.trace P := by
  obtain ⟨n, V, hn, hV, hVP⟩ := hP.exists_support_isometry
  obtain ⟨m, W, hm, hW, hWP⟩ := hP.one_sub.exists_support_isometry
  have hAV (i : α) : A i * V = V * (Vᴴ * A i * V) := by
    have h := congrArg (· * V) (hLower i)
    simp only [← hVP, Matrix.sub_mul, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_assoc, hV,
      Matrix.mul_one] at h
    simpa only [Matrix.mul_assoc] using sub_eq_zero.mp h
  have hWA (i : α) : Wᴴ * A i * W * Wᴴ = Wᴴ * A i := by
    have h := congrArg (Wᴴ * ·) (hLower i)
    rw [← sub_sub_cancel 1 P, ← hWP] at h
    simp only [sub_sub_cancel, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_zero,
      ← Matrix.mul_assoc, hW, Matrix.one_mul] at h
    exact (sub_eq_zero.mp h).symm
  refine ⟨n, m, ?_, fun i ↦ Vᴴ * A i * V, fun i ↦ Wᴴ * A i * W, fun N σ ↦ ?_, hn⟩
  · have h : (n : ℂ) + m = D := by simp [hn, hm]
    exact_mod_cast h
  rw [mpv_twoBlockTensor_eq]
  simp only [mpv, coeff]
  set w := List.ofFn σ
  calc
    Matrix.trace (Kraus.evalWord A w)
        = Matrix.trace (Vᴴ * (Kraus.evalWord A w * V)) +
            Matrix.trace (Wᴴ * Kraus.evalWord A w * W) := by
          rw [Matrix.trace_mul_comm Vᴴ, Matrix.mul_assoc, hVP, Matrix.trace_mul_cycle, hWP,
            Matrix.trace_mul_comm, ← Matrix.trace_add, ← Matrix.add_mul, add_sub_cancel,
            Matrix.one_mul]
    _ = _ := by
          rw [Kraus.evalWord_intertwine A _ V hAV, ← Matrix.mul_assoc, hV, Matrix.one_mul,
            ← Kraus.evalWord_intertwine _ A Wᴴ hWA, Matrix.mul_assoc, hW, Matrix.mul_one]

/-! ### General decomposition theorem -/

/-- Canonical-form reduction step (Wolf/Cirac/Verstraete):

If `A` admits an invariant orthogonal projection `P` (i.e. `(1-P) * A i * P = 0` for all `i`),
then `A` is MPV-equivalent to an explicit `2`-block block-diagonal tensor.

We return the two smaller tensors `A₁ : MPTensor α (Fin n)` and `A₂ : MPTensor α (Fin m)` together
with the
dimension split `n + m = D`.

The MPV equivalence is stated using `SameMPV` to avoid type-cast overhead.
-/
theorem exists_twoBlock_decomp_of_lowerZero [Finite α]
    (A : MPTensor α (Fin D))
    (P : Matrix (Fin D) (Fin D) ℂ)
    (hP : IsOrthogonalProjection P)
    (hLower : ∀ i : α, (1 - P) * A i * P = 0) :
    ∃ (n m : ℕ) (_ : n + m = D)
      (A₁ : MPTensor α (Fin n)) (A₂ : MPTensor α (Fin m)),
      SameMPV A (twoBlockTensor (α := α) (n := n) (m := m) A₁ A₂) := by
  have : Fintype α := Fintype.ofFinite α
  rcases exists_twoBlock_decomp_of_lowerZero_aux A P hP hLower with
    ⟨n, m, hnm, A₁, A₂, hSame, -⟩
  exact ⟨n, m, hnm, A₁, A₂, hSame⟩

/-! ### Strict dimension decrease variant

The following theorem strengthens `exists_twoBlock_decomp_of_lowerZero` by showing that
both returned block dimensions are *strictly smaller* than `D`. This is the key
ingredient for proving termination of the canonical-form recursion.

References:
* Pérez-García, Verstraete, Wolf, and Cirac, Theorem Th:TIcanonical,
  proof lines 771–815: invariant support and finite-ring trace split.
* Cirac, Pérez-García, Schuch, and Verstraete, arXiv:1606.00608,
  lines 201–217: the corresponding
  invariant-subspace step in the "canonical forms" reduction.
-/

/-- **Strict dimension decrease** for the invariant-projection splitting step.

If `A` admits an invariant orthogonal projection `P` with `P ≠ 0` and `P ≠ 1`, then
`A` is MPV-equivalent to a two-block tensor whose block dimensions `n` and `m` are both
*strictly smaller* than `D`.

This is the strict version of `exists_twoBlock_decomp_of_lowerZero`. The additional
bounds `n < D` and `m < D` come from the `1`- and `0`-eigenspaces of `P` both being
nonempty (which follows from `P ≠ 0` and `P ≠ 1`).
-/
theorem exists_twoBlock_decomp_of_lowerZero_strict [Finite α]
    (A : MPTensor α (Fin D))
    (P : Matrix (Fin D) (Fin D) ℂ)
    (hP : IsOrthogonalProjection P)
    (hLower : ∀ i : α, (1 - P) * A i * P = 0)
    (hP0 : P ≠ 0) (hP1 : P ≠ 1) :
    ∃ n m : ℕ, ∃ _ : n + m = D, n < D ∧ m < D ∧
      ∃ (A₁ : MPTensor α (Fin n)) (A₂ : MPTensor α (Fin m)),
        SameMPV A (twoBlockTensor (α := α) (n := n) (m := m) A₁ A₂) := by
  have : Fintype α := Fintype.ofFinite α
  rcases exists_twoBlock_decomp_of_lowerZero_aux A P hP hLower with
    ⟨n, m, hnm, A₁, A₂, hSame, htrace⟩
  have hn_pos : 0 < n := by
    rw [Nat.pos_iff_ne_zero]
    intro hn
    apply hP0
    apply (isOrthogonalProjection_posSemidef hP).trace_eq_zero_iff.mp
    rw [← htrace, hn]
    norm_num
  have hm_pos : 0 < m := by
    rw [Nat.pos_iff_ne_zero]
    intro hm
    apply hP1
    symm
    apply sub_eq_zero.mp
    apply (isOrthogonalProjection_posSemidef hP.one_sub).trace_eq_zero_iff.mp
    rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, ← htrace]
    have hn_eq_D : D = n := by
      omega
    have hn_eq_D' : (D : ℂ) = (n : ℂ) := by exact_mod_cast hn_eq_D
    rw [hn_eq_D', sub_self]
  have hn_lt : n < D := by omega
  have hm_lt : m < D := by omega
  exact ⟨n, m, hnm, hn_lt, hm_lt, A₁, A₂, hSame⟩

end MPSTensor

end
