/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Unitary.MatrixUnitaryBetween
import TNLean.MPS.Tensor

/-!
# Binary trees of isometries with unequal physical leaves

A tree of coarse depth `h` has `2^h` physical leaves. Each leaf is an isometry from a
fixed virtual space `ℂ^χ` to at most `R` consecutive physical sites. Each binary vertex
has its own isometry `ℂ^χ → ℂ^χ ⊗ ℂ^χ`; the two descendants may contain different
numbers of physical sites. Its matrix is the tensor product of its descendants followed
by this vertex isometry. Every such tree is an isometry.

The fixed bound `R` is part of the type, so enlarging the chain cannot silently enlarge
a leaf. This is the unequal-block version of the isometry layers in arXiv:2307.01696,
eq. (16) and the paragraph "Connection to MERA". There is one finest layer in addition
to the coarse depth; a top disentangler contributes one further layer.
-/

@[expose] public section

open Matrix
open scoped BigOperators Kronecker

namespace MPSPreparation

/-- A binary tree with `h` coarse layers, fixed virtual dimension `χ`, and physical leaves
of positive lengths at most `R`. Vertex isometries may depend on the vertex.

Source: arXiv:2307.01696, eq. (16) and the paragraph "Connection to MERA". -/
inductive IsometryTree (d χ R : ℕ) : ℕ → ℕ → Type
  | leaf {n : ℕ} (V : Matrix (Fin n → Fin d) (Fin χ) ℂ) (hV : V.IsIsometry)
      (hn : 0 < n) (hR : n ≤ R) : IsometryTree d χ R 0 n
  | fork {h n₁ n₂ : ℕ} (left : IsometryTree d χ R h n₁)
      (right : IsometryTree d χ R h n₂)
      (W : Matrix (Fin 2 → Fin χ) (Fin χ) ℂ) (hW : W.IsIsometry) :
      IsometryTree d χ R (h + 1) (n₁ + n₂)

namespace IsometryTree

variable {d χ R h n n₁ n₂ : ℕ}

/-- The tensor product of the physical maps of two descendants, in chain order. -/
noncomputable def joinMatrix (L : Matrix (Fin n₁ → Fin d) (Fin χ) ℂ)
    (R : Matrix (Fin n₂ → Fin d) (Fin χ) ℂ) :
    Matrix (Fin (n₁ + n₂) → Fin d) (Fin 2 → Fin χ) ℂ :=
  Matrix.reindex (Fin.appendEquiv n₁ n₂) (piFinTwoEquiv fun _ => Fin χ).symm (L ⊗ₖ R)

/-- Entries of the tensor product are products of the two descendant amplitudes. -/
theorem joinMatrix_apply (L : Matrix (Fin n₁ → Fin d) (Fin χ) ℂ)
    (R : Matrix (Fin n₂ → Fin d) (Fin χ) ℂ) (τ : Fin (n₁ + n₂) → Fin d)
    (t : Fin 2 → Fin χ) :
    joinMatrix L R τ t =
      L (fun i => τ (Fin.castAdd n₂ i)) (t 0) *
        R (fun i => τ (Fin.natAdd n₁ i)) (t 1) := rfl

/-- Tensoring the maps of two isometric descendants preserves isometry. -/
theorem isIsometry_joinMatrix {L : Matrix (Fin n₁ → Fin d) (Fin χ) ℂ}
    {R : Matrix (Fin n₂ → Fin d) (Fin χ) ℂ} (hL : L.IsIsometry) (hR : R.IsIsometry) :
    (joinMatrix L R).IsIsometry :=
  Matrix.IsIsometry.reindex _ (Matrix.IsIsometry.kronecker L R hL hR)
    (Fin.appendEquiv n₁ n₂) (piFinTwoEquiv fun _ => Fin χ).symm

/-- The contraction of the tree, from its root virtual space to its physical sites. -/
noncomputable def matrix : {h n : ℕ} → IsometryTree d χ R h n →
    Matrix (Fin n → Fin d) (Fin χ) ℂ
  | _, _, .leaf V _ _ _ => V
  | _, _, .fork left right W _ => joinMatrix left.matrix right.matrix * W

/-- Contracting a tree of isometries gives an isometry. -/
theorem isIsometry_matrix (T : IsometryTree d χ R h n) : T.matrix.IsIsometry := by
  induction T with
  | leaf V hV _ _ => exact hV
  | fork left right W hW ih₁ ih₂ =>
    exact Matrix.IsIsometry.mul _ W (isIsometry_joinMatrix ih₁ ih₂) hW

/-- At a binary vertex, sum over its two virtual outputs and multiply the two
physical descendant amplitudes. -/
theorem matrix_fork_apply (left : IsometryTree d χ R h n₁)
    (right : IsometryTree d χ R h n₂)
    (W : Matrix (Fin 2 → Fin χ) (Fin χ) ℂ) (hW : W.IsIsometry)
    (τ : Fin (n₁ + n₂) → Fin d) (x : Fin χ) :
    (fork left right W hW).matrix τ x =
      ∑ e, left.matrix (fun i => τ (Fin.castAdd n₂ i)) (e 0) *
        right.matrix (fun i => τ (Fin.natAdd n₁ i)) (e 1) * W e x := by
  rfl

/-- Relabel the physical length by an equality, leaving all vertex tensors unchanged. -/
def cast {n' : ℕ} (hn : n = n') (T : IsometryTree d χ R h n) :
    IsometryTree d χ R h n' := hn ▸ T

@[simp] theorem matrix_cast {n' : ℕ} (hn : n = n') (T : IsometryTree d χ R h n)
    (τ : Fin n' → Fin d) (x : Fin χ) :
    (T.cast hn).matrix τ x = T.matrix (fun i => τ (Fin.cast hn i)) x := by
  subst n'
  rfl

/-- **Halving a chain down to bounded leaves.** Let `V n` be isometries for `n ≥ s > 0` such
that joining two chains of at least `s` sites multiplies the tensor product of their isometries
by an isometry. If `2^h s ≤ n ≤ 2^h c`, then `V n` is the contraction of a tree with `h` coarse
layers whose leaves have at most `c` sites.

Source: arXiv:2307.01696, eq. (16), for halves of unequal lengths. -/
theorem exists_matrix_eq {s c : ℕ} (V : ∀ n, Matrix (Fin n → Fin d) (Fin χ) ℂ) (hs : 0 < s)
    (hV : ∀ m, s ≤ m → (V m).IsIsometry)
    (hsplit : ∀ {n₁ n₂ n : ℕ} (hn : n₁ + n₂ = n), s ≤ n₁ → s ≤ n₂ →
      ∃ W : Matrix (Fin 2 → Fin χ) (Fin χ) ℂ, W.IsIsometry ∧ ∀ τ x, V n τ x =
        ∑ t, V n₁ (fun i => τ ⟨i.val, by omega⟩) (t 0) *
          V n₂ (fun i => τ ⟨n₁ + i.val, by omega⟩) (t 1) * W t x)
    (h n : ℕ) (hlower : 2 ^ h * s ≤ n) (hupper : n ≤ 2 ^ h * c) :
    ∃ T : IsometryTree d χ c h n, T.matrix = V n := by
  induction h generalizing n with
  | zero =>
    have hsn : s ≤ n := by simpa using hlower
    exact ⟨.leaf _ (hV n hsn) (hs.trans_le hsn) (by simpa using hupper), rfl⟩
  | succ h ih =>
    rw [pow_succ', Nat.mul_assoc] at hlower hupper
    have hpow : s ≤ 2 ^ h * s := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos h)
    have hsum : n / 2 + (n - n / 2) = n := by omega
    obtain ⟨T₁, hT₁⟩ := ih (n / 2) (by omega) (by omega)
    obtain ⟨T₂, hT₂⟩ := ih (n - n / 2) (by omega) (by omega)
    obtain ⟨W, hW, hVW⟩ := hsplit hsum (by omega) (by omega)
    refine ⟨(fork T₁ T₂ W hW).cast hsum, ?_⟩
    ext τ x
    rw [matrix_cast, matrix_fork_apply, hT₁, hT₂]
    exact (hVW τ x).symm

end IsometryTree
end MPSPreparation
