/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.KrausMap.KrausCPTP
public import QICLean.Channel.KrausMap.KrausRank
public import QICLean.Kraus.BlockingTransfer
public import TNLean.MPS.FundamentalTheorem.Refinement.Defs
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Channel.KrausMap.KrausFreedom
import QICLean.Channel.KrausMap.KrausRepresentation
import QICLean.Kraus.Transfer
import TNLean.MPS.FundamentalTheorem.Refinement.IsometryTensor
import TNLean.MPS.FundamentalTheorem.Refinement.TransientCompression

/-!
# Discarding transient inputs on a ring

Suppose that all transfer outputs lie on one corner. Then every Kraus
matrix has image in that corner. Compressing both bond indices to the
corner preserves every nonempty cyclic trace. A local isometry obtained
on the smaller bond therefore acts on the original physical indices.
The empty chain is excluded as in arXiv:1708.00029, lines 719--724.
-/

@[expose] public section

open MPTensor Matrix

namespace MPSTensor

variable {s D h : ℕ} {U : Matrix (Fin D) (Fin h) ℂ}

private theorem output_of_mapLM (B : MPSTensor s D) {R : Matrix (Fin D) (Fin D) ℂ}
    (hout : R * Kraus.mapLM B 1 = Kraus.mapLM B 1) : ∀ i, R * B i = B i := by
  let Q := 1 - R
  have hzero : Q * Kraus.mapLM B 1 = 0 := by
    rw [show Q = 1 - R from rfl, Matrix.sub_mul, Matrix.one_mul, hout, sub_self]
  have hsum : ∑ i, (Q * B i) * (Q * B i)ᴴ = 0 := by
    rw [← Matrix.zero_mul Qᴴ, ← hzero]
    simp only [Kraus.transferMap_apply, Matrix.mul_one, Finset.mul_sum, Finset.sum_mul,
      conjTranspose_mul, Matrix.mul_assoc]
  intro i
  have hh := Matrix.eq_zero_of_sum_mul_conjTranspose_eq_zero (fun j ↦ Q * B j) hsum i
  symm
  simpa only [Q, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] using hh

/-- Restricting the virtual space to a corner containing all the outputs
leaves the periodic matrix product vectors unchanged at positive lengths. -/
theorem sameMPV₂Pos_of_output_compression (B : MPSTensor s D) (hu : Uᴴ * U = 1)
    (hout : U * Uᴴ * Kraus.mapLM B 1 = Kraus.mapLM B 1) :
    SameMPV₂Pos (fun i ↦ Uᴴ * B i * U) B := by
  have hb := output_of_mapLM B hout
  let A (i) := Uᴴ * B i * U
  have ha (i) : B i * U = U * A i := by
    rw [show A i = Uᴴ * B i * U from rfl, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hb]
  intro N hn σ
  let w := List.ofFn σ
  have hw : U * Uᴴ * Kraus.evalWord B w = Kraus.evalWord B w := by
    have hne : w ≠ [] := by simpa [w] using hn.ne'
    cases he : w with
    | nil => exact (hne he).elim
    | cons i v => rw [Kraus.evalWord_cons, ← Matrix.mul_assoc, hb]
  change (Kraus.evalWord A w).trace = (Kraus.evalWord B w).trace
  conv_rhs => rw [← hw]
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, Kraus.evalWord_intertwine B A U ha,
      ← Matrix.mul_assoc, hu, Matrix.one_mul]

private theorem compress_mapLM (B : MPSTensor s D) (U : Matrix (Fin D) (Fin h) ℂ) :
    Kraus.mapLM (fun i ↦ Uᴴ * B i * U) =
      (singleKrausMap Uᴴ).comp ((Kraus.mapLM B).comp (singleKrausMap U)) := by
  apply LinearMap.ext
  intro Y
  simp only [LinearMap.comp_apply, singleKrausMap_apply, Kraus.transferMap_apply,
    conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_assoc]

/-- The local isometry for a compressed transfer map refines the original
matrix product vectors. The fine and coarse alphabets may differ. -/
theorem exists_isometry_of_output_compression {α : Type} [Fintype α]
    (A : MPTensor α (Fin h)) (B : MPSTensor s D) (hu : Uᴴ * U = 1)
    (hout : U * Uᴴ * Kraus.mapLM B 1 = Kraus.mapLM B 1)
    (he : Kraus.mapLM A = (singleKrausMap Uᴴ).comp ((Kraus.mapLM B).comp (singleKrausMap U)))
    (hs : s ≤ Fintype.card α) :
    ∃ V : Matrix α (Fin s) ℂ, Vᴴ * V = 1 ∧
      ∀ N, 0 < N → ∀ τ : Fin N → α, coeff A (List.ofFn τ) =
        ∑ σ : Fin N → Fin s, (∏ k, V (τ k) (σ k)) * coeff B (List.ofFn σ) := by
  classical
  let C (i) := Uᴴ * B i * U
  have heq : Kraus.mapLM A = Kraus.mapLM C := he.trans (compress_mapLM B U).symm
  obtain ⟨V, hv, hs'⟩ := kraus_rectangular_freedom' A C (fun Y ↦ by
    rw [← Kraus.transferMap_apply, ← Kraus.transferMap_apply, heq]) (by simpa using hs)
  refine ⟨V, hv, fun N hn τ ↦ ?_⟩
  rw [show A = fun a ↦ ∑ i, V a i • C i from funext hs', coeff_eq,
    evalWord_sum_smul_ofFn C V N τ, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Matrix.trace_smul]
  exact congrArg (fun z ↦ (∏ k, V (τ k) (σ k)) * z)
    (sameMPV₂Pos_of_output_compression B hu hout N hn σ)

end MPSTensor

/-!
## One tensor for all powers after output compression

The physical dimension of a fine tensor need only accommodate the
compressed channel and have enough words for the isometry on each
coarse alphabet. The same tensor works at every admissible length.
-/

open MPTensor Matrix

namespace MPSTensor

variable {D h r : ℕ} {U : Matrix (Fin D) (Fin h) ℂ}
  {G : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)}

private theorem pow_compress (hg : IsChannel G) (hu : Uᴴ * U = 1)
    (hout : ∀ Y, U * Uᴴ * G Y = G Y) (n : ℕ) :
    ((singleKrausMap Uᴴ).comp (G.comp (singleKrausMap U))) ^ n =
      (singleKrausMap Uᴴ).comp ((G ^ n).comp (singleKrausMap U)) := by
  let C := (singleKrausMap Uᴴ).comp (G.comp (singleKrausMap U))
  apply LinearMap.ext
  intro Y
  have he : U * (C ^ n) Y * Uᴴ = (G ^ n) (U * Y * Uᴴ) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ' G, mul_apply_eq_comp, mul_apply_eq_comp, ← ih]
      exact Transient.recover_output hg hout _
  rw [LinearMap.comp_apply, LinearMap.comp_apply, singleKrausMap_apply, singleKrausMap_apply,
    conjTranspose_conjTranspose, ← he, ← Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc Uᴴ, hu,
    Matrix.one_mul, Matrix.mul_assoc, hu, Matrix.mul_one]

/-- Any alphabet supporting the compressed channel works at all positive
lengths for which its words can contain the coarse alphabet. The isometry
depends on the coarse representation, the fine tensor does not. -/
theorem exists_tensor_for_compressed_powers (hg : IsChannel G) (hu : Uᴴ * U = 1)
    (hout : ∀ Y, U * Uᴴ * G Y = G Y)
    (hr : Channel.choiRank (G * singleKrausMap (U * Uᴴ)) ≤ r) :
    ∃ A : MPSTensor r h, IsLeftCanonical A ∧
      ∀ n, 0 < n → ∀ {s : ℕ} (B : MPSTensor s D), Kraus.mapLM B = G ^ n → s ≤ r ^ n →
        ∃ V : Matrix (Fin n → Fin r) (Fin s) ℂ, Vᴴ * V = 1 ∧
          ∀ N, 0 < N → ∀ τ : Fin N → Fin n → Fin r,
            coeff (Kraus.block A n) (List.ofFn τ) =
              ∑ σ : Fin N → Fin s, (∏ k, V (τ k) (σ k)) * coeff B (List.ofFn σ) := by
  let C := (singleKrausMap Uᴴ).comp (G.comp (singleKrausMap U))
  have hc : IsChannel C := Transient.compress_channel hg hu hout
  have hr' := (Transient.choiRank_compression_le hg hu).trans hr
  obtain ⟨A, ha⟩ := Channel.hasKrausCard_mono (Channel.hasKrausCard_choiRank_of_cp hc.cp) hr'
  have he : C = Kraus.mapLM A := LinearMap.ext ha
  refine ⟨A, kraus_sum_conjTranspose_mul_of_tp A C ha hc.tp,
    fun n hn {s} B hb hs ↦ exists_isometry_of_output_compression _ _ hu ?_ ?_ ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [hb, pow_succ', mul_apply_eq_comp, hout]
  · rw [Kraus.transferMap_block, ← he, hb]
    exact pow_compress hg hu hout n
  · simpa using hs

end MPSTensor
