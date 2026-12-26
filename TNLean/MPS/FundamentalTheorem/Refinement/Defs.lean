/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Kraus.Blocking
public import TNLean.MPS.Tensor.Defs
public import QICLean.Channel.Basic

/-!
# Theorem 4.1 definitions

This module contains the \(p\)-divisibility and \(p\)-refinement definitions used in
arXiv:1708.00029, Theorem 4.1, lines 717--731.
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators

namespace MPSTensor

/-! ## Theorem 4.1 — `p`-refinement and `p`-divisibility (definitions only) -/

section Theorem41

variable {d D : ℕ}

/-- **\(p\)-divisibility of a transfer map.**

A linear endomorphism \(E\) of \(M_D(\mathbb C)\) is \(p\)-divisible if it equals the
\(p\)-fold composition of some trace-preserving completely positive map \(E'\). This is
the definition in arXiv:1708.00029, lines 717--718. -/
def IsPDivisibleChannel
    (E : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ) (p : ℕ) : Prop :=
  ∃ E' : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ,
    IsChannel E' ∧ E = E' ^ p

/-- **\(p\)-refinement of an MPS family.**

The matrix product vector family of \(B\) can be \(p\)-refined if there exist
another tensor \(A\), of any bond dimension, and an isometry
\(W : \mathbb C^d \to (\mathbb C^d)^{\otimes p}\) (encoded as a
matrix with \(W^\dagger W = 1\)) such that the \(p\)-blocked tensor \(A^{[p]}\)
matches the \(W^{\otimes N}\)-image of \(B\) at the level of MPV coefficients:
`coeff (Kraus.block A p) (List.ofFn τ) = ∑_σ (∏_k W (τ k) (σ k)) · coeff B (List.ofFn σ)`
for every positive length `N` and every `τ : Fin N → Fin p → Fin d`.

In the paper notation of arXiv:1708.00029, lines 719--724, this encodes
\(|V_{pN}(A)\rangle = W^{\otimes N}|V_N(B)\rangle\) for every \(N\), where \(N\) is
the length of a chain. The length zero is excluded: there both sides are traces of identity
matrices, so including it would force \(A\) to have the bond dimension of \(B\). For example,
adjoining to \(A\) a block whose letters are strictly upper triangular changes no coefficient
of positive length, so the enlarged tensor refines \(B\) whenever \(A\) does. -/
def IsPRefinable (B : MPSTensor d D) (p : ℕ) : Prop :=
  ∃ (D' : ℕ) (A : MPSTensor d D')
    (W : Matrix (Fin p → Fin d) (Fin d) ℂ),
    Wᴴ * W = 1 ∧
    ∀ (N : ℕ), 0 < N → ∀ (τ : Fin N → Fin p → Fin d),
      coeff (Kraus.block A p) (List.ofFn τ) =
        ∑ σ : Fin N → Fin d,
          (∏ k : Fin N, W (τ k) (σ k)) * coeff B (List.ofFn σ)

end Theorem41

/-! ## The one-site boundary of periodic refinement -/

/-- Every tensor is one-refinable: the one-site blocking is a permutation of
physical labels. Source: arXiv:1708.00029, lines 719--724. -/
theorem isPRefinable_one {d D : ℕ} (B : MPSTensor d D) : IsPRefinable B 1 := by
  have hE : Function.Bijective fun v : Fin 1 → Fin d => v 0 :=
    (Equiv.funUnique (Fin 1) (Fin d)).bijective
  refine ⟨D, B, (1 : Matrix (Fin d) (Fin d) ℂ).submatrix (fun v => v 0) id, ?_, fun N _ τ => ?_⟩
  · rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one,
      ← Matrix.submatrix_mul _ _ _ _ _ hE, Matrix.one_mul, Matrix.submatrix_id_id]
  · have hτ : Kraus.evalWord (Kraus.block B 1) (List.ofFn τ) =
        Kraus.evalWord B (List.ofFn fun k => τ k 0) := by
      rw [Kraus.evalWord_block]
      congr 1
      exact (List.flatMap_pure_eq_map _ _).trans List.map_ofFn
    simp [coeff, hτ, Matrix.one_apply, Finset.prod_ite_zero, ← funext_iff]

/-- One-divisibility is precisely the channel condition. In particular,
one-refinability alone cannot imply one-divisibility unless the transfer map is
trace preserving. Source: arXiv:1708.00029, lines 717--731; the missing
hypothesis is recorded in
`docs/paper-gaps/dccsp17_thm41_forward_trace_preservation.tex`. -/
theorem isPDivisibleChannel_one_iff {D : ℕ}
    (E : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ) :
    IsPDivisibleChannel E 1 ↔ IsChannel E := by
  constructor
  · rintro ⟨E', hE', hpow⟩
    simpa using hpow ▸ hE'
  · intro hE
    exact ⟨E, hE, by simp⟩

end MPSTensor
