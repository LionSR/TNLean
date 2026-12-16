/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Channel.Basic
import QICLean.Channel.KrausMap.KrausRepresentation
import QICLean.Channel.KrausMap.KrausUnitaryFreedom
import QICLean.Kraus.Transfer
import TNLean.MPS.Tensor.Physical.Blocking
import TNLean.MPS.Tensor.Physical.BlockingTransfer
import TNLean.MPS.Transfer.Irreducible.PeriodicRotation
import TNLean.MPS.FundamentalTheorem.Periodic.EqualCaseGlobal
import TNLean.MPS.FundamentalTheorem.Periodic.RepeatedBlocks
import TNLean.MPS.Tensor.Gauge.OnSiteSymmetry

/-!
# Theorem 4.1 definitions

This module contains the \(p\)-divisibility and \(p\)-refinement definitions used in
arXiv:1708.00029, Theorem 4.1, lines 717--731.
-/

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

The matrix product vector family of \(B\) can be \(p\)-refined, in this same-bond
version, if there exists another tensor \(A\) with the same bond dimension as \(B\)
and an isometry \(W : \mathbb C^d \to (\mathbb C^d)^{\otimes p}\) (encoded as a
matrix with \(W^\dagger W = 1\)) such that the \(p\)-blocked tensor \(A^{[p]}\)
matches the \(W^{\otimes N}\)-image of \(B\) at the level of MPV coefficients:
`coeff (Kraus.block A p) (List.ofFn τ) = ∑_σ (∏_k W (τ k) (σ k)) · coeff B (List.ofFn σ)`
for every length `N` and every `τ : Fin N → Fin p → Fin d`.

In the paper notation of arXiv:1708.00029, lines 719--724, this encodes
\(|V_{pN}(A)\rangle = W^{\otimes N}|V_N(B)\rangle\) for every \(N\). -/
def IsPRefinable (B : MPSTensor d D) (p : ℕ) : Prop :=
  ∃ (A : MPSTensor d D)
    (W : Matrix (Fin p → Fin d) (Fin d) ℂ),
    Wᴴ * W = 1 ∧
    ∀ (N : ℕ) (τ : Fin N → Fin p → Fin d),
      coeff (Kraus.block A p) (List.ofFn τ) =
        ∑ σ : Fin N → Fin d,
          (∏ k : Fin N, W (τ k) (σ k)) * coeff B (List.ofFn σ)

end Theorem41

/-! ## The one-site boundary of periodic refinement -/

/-- Every tensor is one-refinable: the one-site blocking is a permutation of
physical labels. Source: arXiv:1708.00029, lines 719--724. -/
theorem isPRefinable_one {d D : ℕ} (B : MPSTensor d D) : IsPRefinable B 1 := by
  classical
  let E : Fin d ≃ (Fin 1 → Fin d) := (Equiv.funUnique (Fin 1) (Fin d)).symm
  let W : Matrix (Fin 1 → Fin d) (Fin d) ℂ := permMatrixOfEquiv E
  refine ⟨B, W, ?_, ?_⟩
  · have h : Wᴴ = Wᵀ := by
      ext i j
      simp [W, permMatrixOfEquiv, Matrix.conjTranspose_apply, Matrix.transpose_apply]
    rw [h]
    exact permMatrixOfEquiv_transpose_mul E
  · intro N τ
    change mpv (Kraus.block B 1) τ =
      ∑ σ : Fin N → Fin d, (∏ k : Fin N, W (τ k) (σ k)) * mpv B σ
    have hτ : mpv (Kraus.block B 1) τ = mpv B (fun x => E.symm (τ x)) := by
      have h1 : (List.ofFn : (Fin 1 → Fin d) → List (Fin d)) = fun v => [E.symm v] :=
        funext fun v => by simp [E, List.ofFn_succ]
      have h2 : List.flatMap (fun v => [E.symm v]) (List.ofFn τ) =
          List.ofFn fun x => E.symm (τ x) := by
        exact (List.flatMap_pure_eq_map E.symm _).trans List.map_ofFn
      simp only [mpv, coeff, Kraus.evalWord_block, h1, h2]
    rw [hτ]
    rw [Finset.sum_eq_single (fun x => E.symm (τ x))]
    · simp [W, permMatrixOfEquiv, E, funext_iff, Unique.forall_iff]
    · intro σ _ hσ
      have hcoord : ∃ k : Fin N, σ k ≠ E.symm (τ k) := by
        by_contra h
        simp only [not_exists, not_ne_iff] at h
        exact hσ (funext h)
      obtain ⟨k, hk⟩ := hcoord
      have hne : τ k ≠ E (σ k) := by
        intro he
        exact hk ((E.symm_apply_apply (σ k)).symm.trans (congrArg E.symm he.symm))
      have hz : W (τ k) (σ k) = 0 := by simp [W, permMatrixOfEquiv, hne]
      have hp : (∏ x : Fin N, W (τ x) (σ x)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) hz
      simp [hp]
    · intro h
      exact absurd (Finset.mem_univ _) h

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
