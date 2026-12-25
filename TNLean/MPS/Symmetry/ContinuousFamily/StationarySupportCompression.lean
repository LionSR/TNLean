/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.KrausMap.KrausAction
public import TNLean.MPS.Tensor
public import QICLean.Analysis.Projection.PosSemidefSupport
public import QICLean.Algebra.Unitary.MatrixUnitaryBetween
public import QICLean.Channel.Irreducible.Basic
import QICLean.Channel.KrausMap.KrausCornerCompression
import QICLean.Channel.FixedPoint.Stationary.SupportInvariance
import QICLean.Channel.Irreducible.PositiveMapSpectralCharacterization
import QICLean.Analysis.Support.Compression
import QICLean.Channel.Irreducible.AdjointFamily
import QICLean.Channel.KrausMap.KrausMap

/-!
# Compression to the support of a stationary density

Stationary support invariance makes the adjoint transfer map intertwine the lift along a frame of
the support. If the trace-one stationary matrix of the ambient tensor is unique, so is that of the
compressed tensor, and the compressed density is positive definite. When the compressed tensor is
unital, its transfer map is irreducible: the criterion of a unique faithful fixed point applies to
the adjoint channel, and irreducibility passes to the primal map.

The fixed-point criterion and the invariance of the stationary support follow Wolf, Theorem 6.3 and
Lemma 6.4. The setting is that of arXiv:1010.3732, Appendix C, lines 2653–2717.
-/

@[expose] public section

section

open scoped Matrix ComplexOrder

namespace MPSTensor

/-- Stationary support invariance makes the adjoint transfer map intertwine
expansion from support coordinates. Source: Wolf, Lemma 6.4. -/
theorem adjointMap_compression_lift
    {α : Type*} [Fintype α] {k D : ℕ} (B : MPTensor α (Fin k)) (A : MPTensor α (Fin D))
    (K : Matrix (Fin k) (Fin D) ℂ) (hK : K.IsIsometry)
    (hA : ∀ i, A i = Kᴴ * B i * K)
    (σ : Matrix (Fin k) (Fin k) ℂ) (hσ : σ.PosSemidef)
    (hsupport : K * Kᴴ = hσ.supportProj)
    (hfix : Kraus.adjointMap B σ = σ)
    (Z : Matrix (Fin D) (Fin D) ℂ) :
    Kraus.adjointMap B (K * Z * Kᴴ) = K * Kraus.adjointMap A Z * Kᴴ := by
  have hfix' : Kraus.map (fun i => (B i)ᴴ) σ = σ := by
    simpa only [Kraus.map_apply, Matrix.conjTranspose_conjTranspose,
      Kraus.adjointMap_apply] using hfix
  have hInv := Kraus.lowerZero_of_posSemidef_fixedPoint
    (fun i => (B i)ᴴ) σ hσ hfix'
  have hP : IsOrthogonalProjection (K * Kᴴ) := by
    simpa only [← hsupport] using hInv.1
  have hLower : ∀ i, (1 - K * Kᴴ) * (B i)ᴴ * (K * Kᴴ) = 0 := by
    simpa only [← hsupport] using hInv.2
  have hCorner := Kraus.lowerZero_implies_invariance
    (fun i => (B i)ᴴ) (K * Kᴴ) hP hLower (K * Z * Kᴴ)
  have hC : Kraus.adjointMap A Z = Kᴴ * Kraus.adjointMap B (K * Z * Kᴴ) * K := by
    simpa only [Kraus.map_apply, Matrix.conjTranspose_conjTranspose,
      Kraus.adjointMap_apply] using
        Kraus.map_compressed_eq_conj (fun i => (B i)ᴴ) (fun i => (A i)ᴴ) K
          (fun i => by simp only [hA i, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]) Z
  have hCorner' :
      (K * Kᴴ) * Kraus.adjointMap B (K * Z * Kᴴ) * (K * Kᴴ) =
        Kraus.adjointMap B (K * Z * Kᴴ) := by
    simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc Kᴴ K,
      show Kᴴ * K = 1 from hK, Matrix.one_mul, Matrix.mul_one,
      Kraus.map_apply, Matrix.conjTranspose_conjTranspose, Kraus.adjointMap_apply]
      using hCorner
  rw [hC]
  simpa only [Matrix.mul_assoc] using hCorner'.symm

/-- Compression to the support of a unique stationary density preserves
trace-one stationarity and its uniqueness. Unitality is not required for
this algebraic implication. Source context: arXiv:1010.3732, Appendix C,
lines 2653–2717; stationary support invariance is Wolf, Lemma 6.4. -/
theorem stationaryMatrix_compression_unique
    {α : Type*} [Fintype α] {k D : ℕ} (B : MPTensor α (Fin k)) (A : MPTensor α (Fin D))
    (K : Matrix (Fin k) (Fin D) ℂ) (hK : K.IsIsometry)
    (hA : ∀ i, A i = Kᴴ * B i * K)
    (σ : Matrix (Fin k) (Fin k) ℂ) (hσ : σ.PosSemidef)
    (hsupport : K * Kᴴ = hσ.supportProj)
    (hfix : Kraus.adjointMap B σ = σ) (htrace : σ.trace = 1)
    (huniq : ∀ Z : Matrix (Fin k) (Fin k) ℂ,
      Kraus.adjointMap B Z = Z → Z.trace = 1 → Z = σ) :
    Kraus.adjointMap A (Kᴴ * σ * K) = Kᴴ * σ * K ∧
      (Kᴴ * σ * K).trace = 1 ∧
      ∀ Z : Matrix (Fin D) (Fin D) ℂ,
        Kraus.adjointMap A Z = Z → Z.trace = 1 → Z = Kᴴ * σ * K := by
  have hfix' : Kraus.adjointMap A (Kᴴ * σ * K) = Kᴴ * σ * K := by
    simpa only [Kraus.map_apply, Matrix.conjTranspose_conjTranspose,
      Kraus.adjointMap_apply] using
        Kraus.map_compressed_fixedPoint (fun i => (B i)ᴴ) (fun i => (A i)ᴴ)
          K (hσ.supportProj) σ
          (fun i => by simp only [hA i, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]) hsupport
          (by rw [hσ.supportProj_mul_self, hσ.mul_supportProj_self])
          (by simpa only [Kraus.map_apply, Matrix.conjTranspose_conjTranspose,
            Kraus.adjointMap_apply] using hfix)
  refine ⟨hfix', ?_, ?_⟩
  · rw [Matrix.trace_mul_cycle, hsupport,
      hσ.supportProj_mul_self, htrace]
  · intro Z hZ hZtrace
    have hlift : K * Z * Kᴴ = σ := huniq _
      (by rw [adjointMap_compression_lift B A K hK hA σ hσ hsupport hfix, hZ])
      (by rw [Matrix.trace_mul_cycle, show Kᴴ * K = 1 from hK,
        Matrix.one_mul, hZtrace])
    have h := congrArg (fun X => Kᴴ * X * K) hlift
    simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc Kᴴ K,
      show Kᴴ * K = 1 from hK, Matrix.one_mul, Matrix.mul_one] using h

end MPSTensor

end

section

open scoped Matrix ComplexOrder
open Matrix

/-- A unital support compression of a uniquely stationary ambient tensor is
irreducible. Its compressed stationary density is faithful because the
compression uses the entire support. -/
theorem MPSTensor.isIrreducibleMap_of_unital_support_compression
    {α : Type*} [Fintype α] {k D : ℕ} [NeZero D] (B : MPTensor α (Fin k)) (A : MPTensor α (Fin D))
    (K : Matrix (Fin k) (Fin D) ℂ) (hK : K.IsIsometry)
    (hA : ∀ i, A i = Kᴴ * B i * K) (hUnital : Kraus.IsUnital A)
    (σ : Matrix (Fin k) (Fin k) ℂ) (hσ : σ.PosSemidef)
    (hsupport : K * Kᴴ = hσ.supportProj)
    (hfix : Kraus.adjointMap B σ = σ) (htrace : σ.trace = 1)
    (huniq : ∀ Z : Matrix (Fin k) (Fin k) ℂ,
      Kraus.adjointMap B Z = Z → Z.trace = 1 → Z = σ) :
    IsIrreducibleMap (Kraus.mapLM A) := by
  let ρ := Kᴴ * σ * K
  obtain ⟨hρfix, hρtr, hρunique⟩ :=
    MPSTensor.stationaryMatrix_compression_unique B A K hK hA σ hσ hsupport
      hfix htrace huniq
  have hρpd : ρ.PosDef := by
    simpa only [Matrix.conjTranspose_conjTranspose, ρ] using
      hσ.compression_on_support_posDef
        (V := Kᴴ) (by
          simpa only [Matrix.conjTranspose_conjTranspose] using
            (show Kᴴ * K = 1 from hK))
        (by simpa only [Matrix.conjTranspose_conjTranspose] using hsupport)
  have hTP : Kraus.IsTP (fun i => (A i)ᴴ) := by
    simpa only [Kraus.IsTP, Kraus.IsUnital, Matrix.conjTranspose_conjTranspose] using hUnital
  have hAdj : Kraus.mapLM (fun i => (A i)ᴴ) = Kraus.adjointMapLM A := by
    ext X
    simp only [Kraus.mapLM_apply, Kraus.map_apply,
      Matrix.conjTranspose_conjTranspose, Kraus.adjointMapLM_apply, Kraus.adjointMap_apply]
  have hIrr : IsIrreducibleMap (Kraus.adjointMapLM A) := by
    rw [← hAdj]
    have hChAdj := Kraus.isChannel_mapLM _ hTP
    apply isIrreducibleMap_of_positive_tracePreserving_posDef_fixedPoint_unique _
      hChAdj.pos hChAdj.tp ρ hρpd (by rw [hAdj]; exact hρfix)
    intro Z _ hZ
    have hNorm : Kraus.adjointMap A (Z + (1 - Z.trace) • ρ) =
        Z + (1 - Z.trace) • ρ := by
      change Kraus.adjointMapLM A (Z + (1 - Z.trace) • ρ) = _
      rw [map_add, map_smul]
      change Kraus.adjointMap A Z + (1 - Z.trace) • Kraus.adjointMap A ρ = _
      rw [hρfix]
      simpa only [Kraus.mapLM_apply, Matrix.conjTranspose_conjTranspose,
        Kraus.map_apply, Kraus.adjointMap_apply] using congrArg
          (fun X => X + (1 - Z.trace) • ρ) hZ
    have hTr : (Z + (1 - Z.trace) • ρ).trace = 1 := by
      rw [Matrix.trace_add, Matrix.trace_smul, hρtr]
      ring
    have h := hρunique _ hNorm hTr
    refine ⟨Z.trace, ?_⟩
    calc Z = (Z + (1 - Z.trace) • ρ) - (1 - Z.trace) • ρ :=
          (add_sub_cancel_right _ _).symm
      _ = ρ - (1 - Z.trace) • ρ := congrArg (fun X => X - (1 - Z.trace) • ρ) h
      _ = Z.trace • ρ := by rw [sub_smul, one_smul]; abel
  apply (isIrreducibleMap_traceAdjointMap_iff (Kraus.isPositiveMap_mapLM A)).mp
  simpa only [Kraus.traceAdjointMap_mapLM] using hIrr

end
