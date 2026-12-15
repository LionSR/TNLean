/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Analysis.Order.ComplexPhasePositivity
import QICLean.Algebra.Unitary.MatrixIsometryEntries
import QICLean.Analysis.FunctionalCalculus.MatrixSqrt
import TNLean.MPS.Transfer.Correlation.StringOrderDefs
import TNLean.MPS.Tensor.Gauge.TPGauge
import TNLean.MPS.Transfer.Spectrum.TransferOperatorGapNT
import QICLean.Kraus.Transfer
import TNLean.MPS.Transfer.Irreducible.DiagonalFixedPoint
import TNLean.MPS.Transfer.Scaling
import QICLean.Channel.FixedPoint.Weighted.CanonicalGauge
import QICLean.Channel.Irreducible.Ergodicity
import QICLean.Channel.Irreducible.PerronFrobenius
import QICLean.Channel.Irreducible.KrausGauge
import QICLean.Channel.Irreducible.SpectralRadius
import QICLean.Channel.KrausMap.KrausRepresentation

/-!
# String order: trace-preserving gauge reduction and auxiliary proofs

The trace-preserving gauge setup and auxiliary proofs in this module
support the main string-order equivalence theorems:
reduction of the twisted transfer map to a similarity transform,
normalization of gauge-phase intertwiners to unitary form, and
boundary-state invariance `V† Λ V = Λ`.

## Contents

* `TwistedTPGaugeSetup` — bundled TP-gauge data for the spectral radius bound
* `twistedTransfer_eigenvalue_norm_le_one_of_irreducible` — the twisted eigenvalue bound
* `twistedTransfer_modulus_one_implies_gaugePhase_of_irreducible` — peripheral rigidity
* `Kraus.mapLM_tpGauge_eq_similarityMap` — similarity transform of the transfer map
* `Kraus.isPrimitive_mapLM_tpGauge_iff` — invariance of primitivity under the
  Perron gauge
* `virtualUnitary_of_gaugePhaseEquiv_twisted` — normalization of a gauge-phase
  intertwiner to a unitary
* `boundaryState_invariant_of_virtualUnitary` — boundary-state invariance `V† Λ V = Λ`

## References

* Pérez-García, Wolf, Sanz, Verstraete, Cirac, arXiv:0802.0447 (PRL 2008)
-/

open MPTensor

open scoped Matrix BigOperators ComplexOrder MatrixOrder TNOperatorSpace

namespace MPSTensor

variable {d D : ℕ}

/-- Bundled TP-gauge data for a twisted MPS tensor, used to reduce the spectral radius
bound to the TP-normalized setting in the string-order proofs. -/
structure TwistedTPGaugeSetup [NeZero D]
    (A : MPSTensor d D) (u : Matrix (Fin d) (Fin d) ℂ) where
  B : MPSTensor d D
  hB_def : B = twistedMixedCompanion A u
  hB_eq : ∀ X : Matrix (Fin D) (Fin D) ℂ, Kraus.transferMap B X = Kraus.transferMap A X
  σ : Matrix (Fin D) (Fin D) ℂ
  hσ_pd : σ.PosDef
  hσ_fixB : Kraus.transferMap (ι := Fin d) (n := Fin D) (fun i => (B i)ᴴ) σ = σ
  S : Matrix (Fin D) (Fin D) ℂ
  hS_def : S = CFC.sqrt σ
  hS_herm : Sᴴ = S
  hS_mul_inv : S * S⁻¹ = 1
  hS_inv_mul : S⁻¹ * S = 1
  hS_hMul_inv : Sᴴ * (Sᴴ)⁻¹ = 1
  hS_inv_herm : (S⁻¹)ᴴ = S⁻¹
  A' : MPSTensor d D
  hA'_def : A' = Kraus.tpGauge (ι := Fin d) (D := D) A σ
  B' : MPSTensor d D
  hB'_def : B' = Kraus.tpGauge (ι := Fin d) (D := D) B σ
  hA'TP : ∑ i : Fin d, (A' i)ᴴ * A' i = 1
  hB'TP : ∑ i : Fin d, (B' i)ᴴ * B' i = 1
  hIrrA' : Kraus.IsIrreducibleFamily (ι := Fin d) (n := Fin D) A'
  hIrrB' : Kraus.IsIrreducibleFamily (ι := Fin d) (n := Fin D) B'

/-- Constructs a `TwistedTPGaugeSetup` from an irreducible, normalized MPS tensor and
a unitary twist matrix `u`. This is the Perron gauge reduction used for
arXiv:0802.0447, Lemma 1. -/
noncomputable def twistedTPGaugeSetup_of_irreducible [NeZero D]
    (A : MPSTensor d D)
    (hIrrA : IsIrreducibleMap (Kraus.transferMap A))
    (u : Matrix (Fin d) (Fin d) ℂ)
    (hu : u * uᴴ = 1)
    (hNorm : Kraus.transferMap A 1 = 1) :
    TwistedTPGaugeSetup (d := d) (D := D) A u := by
  classical
  let B : MPSTensor d D := twistedMixedCompanion A u
  have hB_eq : ∀ X : Matrix (Fin D) (Fin D) ℂ,
      Kraus.transferMap B X = Kraus.transferMap A X := by
    intro X
    simpa [B] using transferMap_twistedMixedCompanion_eq (A := A) (u := u) hu X
  have hEqBA : Kraus.transferMap B = Kraus.transferMap A := LinearMap.ext hB_eq
  have hIrrB : IsIrreducibleMap (Kraus.transferMap (ι := Fin d) (n := Fin D) B) := by
    simpa [hEqBA] using hIrrA
  have hIrrTensor : Kraus.IsIrreducibleFamily (ι := Fin d) (n := Fin D) A :=
    Kraus.isIrreducibleFamily_of_isIrreducibleMap_mapLM A hIrrA
  have hIrrAdj : IsIrreducibleMap (Kraus.transferMap (ι := Fin d) (n := Fin D) fun i => (A i)ᴴ) :=
    Kraus.isIrreducibleMap_mapLM_conjTranspose A
      (Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily A hIrrTensor)
  have hAadjNorm : ∑ i : Fin d, (((fun i => (A i)ᴴ) i)ᴴ) * ((fun i => (A i)ᴴ) i) = 1 := by
    simpa using
      kraus_sum_mul_conjTranspose_of_unital A (Kraus.transferMap A)
        (fun X => by simp) hNorm
  have hChAdj : IsChannel (Kraus.transferMap (ι := Fin d) (n := Fin D) fun i => (A i)ᴴ) :=
    Kraus.isChannel_mapLM (fun i => (A i)ᴴ) hAadjNorm
  let hσ_exists :=
    IsChannel.exists_unique_density_fixedPoint_of_irreducible
      (E := Kraus.transferMap (ι := Fin d) (n := Fin D) fun i => (A i)ᴴ) hChAdj hIrrAdj
      (NeZero.pos D)
  let σ := Classical.choose hσ_exists
  have hσ_spec := Classical.choose_spec hσ_exists
  have hσ_pd : σ.PosDef := hσ_spec.2.1
  have hσ_fixA : Kraus.transferMap (ι := Fin d) (n := Fin D) (fun i => (A i)ᴴ) σ = σ :=
    hσ_spec.2.2.1
  have hσ_fixB : Kraus.transferMap (ι := Fin d) (n := Fin D) (fun i => (B i)ᴴ) σ = σ := by
    calc
      Kraus.transferMap (ι := Fin d) (n := Fin D) (fun i => (B i)ᴴ) σ
          = Kraus.transferMap (ι := Fin d) (n := Fin D) (fun i => (A i)ᴴ) σ := by
              simpa [B, Kraus.transferMap_apply, Matrix.mul_assoc] using
                kraus_dual_eq_of_map_eq B A
                  (fun X => by simpa [Kraus.transferMap_apply] using hB_eq X) σ
      _ = σ := hσ_fixA
  let S : Matrix (Fin D) (Fin D) ℂ := CFC.sqrt σ
  have hS_herm : Sᴴ = S := by
    simpa [S] using Matrix.conjTranspose_cfc_sqrt σ
  have hS_det : IsUnit (Matrix.det S) := by
    simpa [S] using Matrix.PosDef.isUnit_det_cfc_sqrt hσ_pd
  have hS_mul_inv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS_det
  have hS_inv_mul : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS_det
  have hS_detT : IsUnit (Matrix.det Sᴴ) := by
    simpa [Matrix.det_conjTranspose] using IsUnit.star hS_det
  have hS_hMul_inv : Sᴴ * (Sᴴ)⁻¹ = 1 := Matrix.mul_nonsing_inv Sᴴ hS_detT
  have hS_inv_herm : (S⁻¹)ᴴ = S⁻¹ := by
    simpa [hS_herm] using Matrix.conjTranspose_nonsing_inv S
  let A' := Kraus.tpGauge (ι := Fin d) (D := D) A σ
  let B' := Kraus.tpGauge (ι := Fin d) (D := D) B σ
  have hA'TP : ∑ i : Fin d, (A' i)ᴴ * A' i = 1 := by
    simpa [A', Kraus.IsTP] using
      Kraus.tpGauge_isTP_of_map_conjTranspose_fixedPoint (K := A) (ρ := σ) hσ_pd hσ_fixA
  have hB'TP : ∑ i : Fin d, (B' i)ᴴ * B' i = 1 := by
    simpa [B', Kraus.IsTP] using
      Kraus.tpGauge_isTP_of_map_conjTranspose_fixedPoint (K := B) (ρ := σ) hσ_pd hσ_fixB
  have hIrrA' : Kraus.IsIrreducibleFamily (ι := Fin d) (n := Fin D) A' := by
    simpa [A'] using Kraus.isIrreducibleFamily_tpGauge_of_isIrreducibleMap
      (K := A) (σ := σ) hσ_pd hIrrA
  have hIrrB' : Kraus.IsIrreducibleFamily (ι := Fin d) (n := Fin D) B' := by
    simpa [B'] using Kraus.isIrreducibleFamily_tpGauge_of_isIrreducibleMap
      (K := B) (σ := σ) hσ_pd hIrrB
  exact
    { B := B
      hB_def := rfl
      hB_eq := hB_eq
      σ := σ
      hσ_pd := hσ_pd
      hσ_fixB := hσ_fixB
      S := S
      hS_def := rfl
      hS_herm := hS_herm
      hS_mul_inv := hS_mul_inv
      hS_inv_mul := hS_inv_mul
      hS_hMul_inv := hS_hMul_inv
      hS_inv_herm := hS_inv_herm
      A' := A'
      hA'_def := rfl
      B' := B'
      hB'_def := rfl
      hA'TP := hA'TP
      hB'TP := hB'TP
      hIrrA' := hIrrA'
      hIrrB' := hIrrB' }

/-- The trace-preserving gauge setup specialized to an injective normalized tensor.
Source: arXiv:0802.0447, Lemma 1, lines 189–239. -/
noncomputable def twistedTPGaugeSetup [NeZero D]
    (A : MPSTensor d D)
    (hA : Kraus.IsInjective A)
    (u : Matrix (Fin d) (Fin d) ℂ)
    (hu : u * uᴴ = 1)
    (hNorm : Kraus.transferMap A 1 = 1) :
    TwistedTPGaugeSetup (d := d) (D := D) A u :=
  twistedTPGaugeSetup_of_irreducible
    A (Kraus.injective_implies_irreducibleCP A hA) u hu hNorm

/-- An eigenvalue of the twisted transfer map is also an eigenvalue of the mixed
transfer map in the TP-gauge picture. -/
theorem twistedTPGaugeSetup_hasEigenvalue [NeZero D]
    (A : MPSTensor d D)
    (u : Matrix (Fin d) (Fin d) ℂ)
    (setup : TwistedTPGaugeSetup (d := d) (D := D) A u)
    (ev : ℂ) (V : Matrix (Fin D) (Fin D) ℂ)
    (hV : V ≠ 0)
    (hEig : twistedTransferMap A u V = ev • V) :
    Module.End.HasEigenvalue (Kraus.mixedMapLM setup.A' setup.B') ev := by
  have hEigMixed : Kraus.mixedMapLM A setup.B V = ev • V := by
    simpa [setup.hB_def, twistedTransferMap_eq_mixedTransfer] using hEig
  have hEigGauge :
      Kraus.mixedMapLM setup.A' setup.B' (setup.S * V * setup.Sᴴ) =
        ev • (setup.S * V * setup.Sᴴ) := by
    have hTerm :
        ∀ i : Fin d,
          setup.A' i * (setup.S * V * setup.Sᴴ) * (setup.B' i)ᴴ =
            setup.S * (A i * V * (setup.B i)ᴴ) * setup.Sᴴ := by
      intro i
      have hAeq : setup.A' i = setup.S * A i * setup.S⁻¹ := by
        rw [setup.hA'_def, Kraus.tpGauge, setup.hS_def]
      have hBstar : (setup.B' i)ᴴ = setup.S⁻¹ * (setup.B i)ᴴ * setup.S := by
        have hB'eq : setup.B' i = setup.S * setup.B i * setup.S⁻¹ := by
          rw [setup.hB'_def, Kraus.tpGauge, setup.hS_def]
        calc (setup.B' i)ᴴ
            = (setup.S⁻¹)ᴴ * (setup.B i)ᴴ * setup.Sᴴ := by
                  rw [hB'eq]; simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = setup.S⁻¹ * (setup.B i)ᴴ * setup.S := by
                rw [setup.hS_inv_herm, setup.hS_herm]
      -- Extract the two inner cancellations as auxiliary lemmas.
      have hSV : setup.S⁻¹ * (setup.S * V * setup.S) = V * setup.S :=
        calc setup.S⁻¹ * (setup.S * V * setup.S)
            = (setup.S⁻¹ * setup.S) * V * setup.S := by simp [Matrix.mul_assoc]
          _ = V * setup.S := by rw [setup.hS_inv_mul, Matrix.one_mul]
      have hVSB : (V * setup.S) * (setup.S⁻¹ * (setup.B i)ᴴ * setup.S) =
                  V * (setup.B i)ᴴ * setup.S :=
        calc V * setup.S * (setup.S⁻¹ * (setup.B i)ᴴ * setup.S)
            = V * (setup.S * setup.S⁻¹) * (setup.B i)ᴴ * setup.S := by simp [Matrix.mul_assoc]
          _ = V * (setup.B i)ᴴ * setup.S := by rw [setup.hS_mul_inv, Matrix.mul_one]
      calc setup.A' i * (setup.S * V * setup.Sᴴ) * (setup.B' i)ᴴ
          = (setup.S * A i * setup.S⁻¹) * (setup.S * V * setup.S) *
              (setup.S⁻¹ * (setup.B i)ᴴ * setup.S) := by rw [hAeq, hBstar, setup.hS_herm]
        _ = setup.S * A i * (setup.S⁻¹ * (setup.S * V * setup.S)) *
              (setup.S⁻¹ * (setup.B i)ᴴ * setup.S) := by simp [Matrix.mul_assoc]
        _ = setup.S * A i * (V * setup.S) *
              (setup.S⁻¹ * (setup.B i)ᴴ * setup.S) := by rw [hSV]
        _ = setup.S * A i * ((V * setup.S) *
              (setup.S⁻¹ * (setup.B i)ᴴ * setup.S)) := by simp [Matrix.mul_assoc]
        _ = setup.S * A i * (V * (setup.B i)ᴴ * setup.S) := by rw [hVSB]
        _ = setup.S * (A i * V * (setup.B i)ᴴ) * setup.Sᴴ := by
              simp [Matrix.mul_assoc, setup.hS_herm]
    calc
      Kraus.mixedMapLM setup.A' setup.B' (setup.S * V * setup.Sᴴ)
          = ∑ i : Fin d,
              setup.A' i * (setup.S * V * setup.Sᴴ) * (setup.B' i)ᴴ := by
                  simp only [Kraus.mixedMapLM_apply]
      _ = ∑ i : Fin d, setup.S * (A i * V * (setup.B i)ᴴ) * setup.Sᴴ := by
            simp only [hTerm]
      _ = setup.S * (∑ i : Fin d, A i * V * (setup.B i)ᴴ) * setup.Sᴴ := by
            simp only [← Matrix.sum_mul, ← Matrix.mul_sum]
      _ = ev • (setup.S * V * setup.Sᴴ) := by
            simpa [Kraus.mixedMapLM_apply, Matrix.mul_assoc] using
              congrArg (fun M => setup.S * M * setup.Sᴴ) hEigMixed
  have hGauge_ne : setup.S * V * setup.Sᴴ ≠ 0 := by
    intro hZero
    apply hV
    have h : setup.S⁻¹ * (setup.S * V * setup.Sᴴ) * (setup.Sᴴ)⁻¹ = 0 := by
      simp [hZero]
    have h1 : setup.S⁻¹ * (setup.S * V) = 0 := by
      simpa [Matrix.mul_assoc, setup.hS_hMul_inv] using h
    rw [← Matrix.mul_assoc, setup.hS_inv_mul, Matrix.one_mul] at h1
    exact h1
  rw [Module.End.hasEigenvalue_iff]
  intro hBot
  have hMem :
      setup.S * V * setup.Sᴴ ∈ Module.End.eigenspace
        (Kraus.mixedMapLM setup.A' setup.B') ev :=
    Module.End.mem_eigenspace_iff.mpr hEigGauge
  have : setup.S * V * setup.Sᴴ ∈ (⊥ : Submodule ℂ (Matrix (Fin D) (Fin D) ℂ)) := by
    simpa [hBot] using hMem
  exact hGauge_ne (Submodule.mem_bot ℂ |>.mp this)

/-- Unitary physical mixing can be inverted by conjugating its coefficients. -/
lemma unitary_mix_inverse
    (A : MPSTensor d D)
    (u : Matrix (Fin d) (Fin d) ℂ)
    (hu : uᴴ * u = 1)
    (k : Fin d) :
    ∑ i : Fin d, (starRingEnd ℂ) (u i k) • (∑ j : Fin d, u i j • A j) = A k := by
  have hcoeff :
      ∀ j : Fin d,
        ∑ i : Fin d, (starRingEnd ℂ) (u i k) * u i j = if k = j then 1 else 0 := by
    intro j
    exact Matrix.sum_star_mul_eq_ite_of_conjTranspose_mul_eq_one u hu k j
  calc
    ∑ i : Fin d, (starRingEnd ℂ) (u i k) • (∑ j : Fin d, u i j • A j)
        = ∑ i : Fin d, ∑ j : Fin d,
            ((starRingEnd ℂ) (u i k) * u i j) • A j := by
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.smul_sum]
              apply Finset.sum_congr rfl
              intro j _
              simp [smul_smul]
    _ = ∑ j : Fin d, ∑ i : Fin d,
          ((starRingEnd ℂ) (u i k) * u i j) • A j := by
            rw [Finset.sum_comm]
    _ = ∑ j : Fin d,
          (∑ i : Fin d, (starRingEnd ℂ) (u i k) * u i j) • A j := by
            apply Finset.sum_congr rfl
            intro j _
            rw [Finset.sum_smul]
    _ = ∑ j : Fin d, (if k = j then (1 : ℂ) else 0) • A j := by
          apply Finset.sum_congr rfl
          intro j _
          rw [hcoeff j]
    _ = A k := by simp

/-- Inverting a unitary physical action transports a virtual symmetry relation
for the twisted companion back to the original tensor. -/
private theorem inverse_physical_action_of_twisted_companion
    (A : MPSTensor d D)
    (u : Matrix (Fin d) (Fin d) ℂ)
    (hu : u * uᴴ = 1)
    (U : Matrix (Fin D) (Fin D) ℂ)
    (hU : Uᴴ * U = 1)
    (ζ : ℂ)
    (hζ : ζ ≠ 0)
    (hBi : ∀ j : Fin d,
      twistedMixedCompanion A u j = ζ • (U * A j * Uᴴ))
    (i : Fin d) :
    ∑ j : Fin d, u i j • A j = ζ⁻¹ • (Uᴴ * A i * Uᴴᴴ) := by
  let B : MPSTensor d D := twistedMixedCompanion A u
  have hsum :
      ∑ j : Fin d, u i j • B j = A i := by
    simpa only [B, twistedMixedCompanion, Matrix.conjTranspose_apply,
      starRingEnd_apply, star_star] using
      unitary_mix_inverse A uᴴ (by simpa using hu) i
  have hsum_virtual : A i = ζ • (U * (∑ j : Fin d, u i j • A j) * Uᴴ) := by
    calc
      A i = ∑ j : Fin d, u i j • B j := hsum.symm
      _ = ∑ j : Fin d, u i j • (ζ • (U * A j * Uᴴ)) := by
            simp [B, hBi]
      _ = ζ • (U * (∑ j : Fin d, u i j • A j) * Uᴴ) := by
            simp [Finset.smul_sum, Finset.mul_sum, Finset.sum_mul, mul_comm,
              smul_smul, Matrix.mul_assoc]
  have hconj := congrArg (fun M => Uᴴ * M * U) hsum_virtual
  have htransport : Uᴴ * A i * U = ζ • (∑ j : Fin d, u i j • A j) := by
    calc
      Uᴴ * A i * U = Uᴴ * (ζ • (U * (∑ j : Fin d, u i j • A j) * Uᴴ)) * U := by
            simpa [Matrix.mul_assoc] using hconj
      _ = ζ • (∑ j : Fin d, u i j • A j) := by
            calc
              Uᴴ * (ζ • (U * (∑ j : Fin d, u i j • A j) * Uᴴ)) * U
                  = ζ • (Uᴴ * ((U * (∑ j : Fin d, u i j • A j) * Uᴴ) * U)) := by
                      simp [Matrix.mul_assoc]
              _ = ζ • ((Uᴴ * U) * (∑ j : Fin d, u i j • A j) * (Uᴴ * U)) := by
                      simp [Matrix.mul_assoc]
              _ = ζ • (∑ j : Fin d, u i j • A j) := by
                      simp [hU]
  calc
    ∑ j : Fin d, u i j • A j = ζ⁻¹ • (ζ • (∑ j : Fin d, u i j • A j)) := by
          simp [hζ, smul_smul]
    _ = ζ⁻¹ • (Uᴴ * A i * U) := by
          rw [htransport]
    _ = ζ⁻¹ • (Uᴴ * A i * Uᴴᴴ) := by
          simp

/-- If the twisted companion family is gauge-phase equivalent to a tensor with
irreducible transfer map, its gauge can be normalized to a unitary. This gives
the phased virtual symmetry relation of arXiv:0802.0447, Lemma 1. -/
theorem virtualUnitary_of_gaugePhaseEquiv_twisted_of_irreducible
    (A : MPSTensor d D)
    (hIrrA : IsIrreducibleMap (Kraus.transferMap A))
    (u : Matrix (Fin d) (Fin d) ℂ)
    (hu : u * uᴴ = 1)
    (hNorm : Kraus.transferMap A 1 = 1)
    (hGauge : GaugePhaseEquiv A (twistedMixedCompanion A u)) :
    ∃ V : Matrix (Fin D) (Fin D) ℂ, ∃ μ : ℂ,
      V * Vᴴ = 1 ∧ Vᴴ * V = 1 ∧ ‖μ‖ = 1 ∧
      ∀ i : Fin d,
        ∑ j : Fin d, u i j • A j = μ • (V * A i * Vᴴ) := by
  classical
  rcases eq_or_ne D 0 with hD | hD
  · subst hD
    refine ⟨1, 1, by simp, by simp, by simp, ?_⟩
    intro i
    ext a
    exact Fin.elim0 a
  have : NeZero D := ⟨hD⟩
  let B : MPSTensor d D := twistedMixedCompanion A u
  obtain ⟨Xgl, ζ, hζ, hX⟩ := hGauge
  let X : Matrix (Fin D) (Fin D) ℂ := (Xgl : Matrix (Fin D) (Fin D) ℂ)
  let Xin : Matrix (Fin D) (Fin D) ℂ := ((Xgl⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)
  have hX_mul_inv : X * Xin = 1 := by
    simp [X, Xin]
  have hX_inv_mul : Xin * X = 1 := by
    simp [X, Xin]
  have hB_eq : ∀ Y : Matrix (Fin D) (Fin D) ℂ, Kraus.transferMap B Y = Kraus.transferMap A Y := by
    intro Y
    simpa [B] using transferMap_twistedMixedCompanion_eq (A := A) (u := u) hu Y
  let Q : Matrix (Fin D) (Fin D) ℂ := X * Xᴴ
  have hQ_psd : Q.PosSemidef := by
    simpa [Q] using Matrix.posSemidef_self_mul_conjTranspose X
  let C : MPSTensor d D := fun i => X * A i * Xin
  have hB_C : B = fun i => ζ • C i := by
    funext i
    simpa [B, C, X, Xin] using hX i
  have hXinQ : Xin * Q * Xinᴴ = 1 := by
    have hXhXinh : Xᴴ * Xinᴴ = 1 :=
      calc Xᴴ * Xinᴴ = (Xin * X)ᴴ := (Matrix.conjTranspose_mul Xin X).symm
        _ = 1 := by rw [hX_inv_mul, Matrix.conjTranspose_one]
    calc Xin * Q * Xinᴴ
        = Xin * X * (Xᴴ * Xinᴴ) := by simp [Q, Matrix.mul_assoc]
      _ = 1 := by rw [hX_inv_mul, Matrix.one_mul, hXhXinh]
  have hQ_eigC : Kraus.transferMap C Q = Q := by
    calc
      Kraus.transferMap C Q = X * Kraus.transferMap A (Xin * Q * Xinᴴ) * Xᴴ := by
        simpa only [C, X, Xin, Matrix.GeneralLinearGroup.coe_inv] using
          Kraus.transferMap_gauge_conj A Xgl Q
      _ = X * Kraus.transferMap A 1 * Xᴴ := by rw [hXinQ]
      _ = Q := by rw [hNorm, Matrix.mul_one]
  have hQ_eigB : Kraus.transferMap B Q = (Complex.normSq ζ : ℂ) • Q := by
    rw [hB_C, transferMap_smul, hQ_eigC]
    congr 1
    simpa [Complex.normSq_eq_conj_mul_self] using mul_comm ζ (starRingEnd ℂ ζ)
  have hQ_eigA : Kraus.transferMap A Q = (Complex.normSq ζ : ℂ) • Q := by
    rw [← hB_eq Q]
    exact hQ_eigB
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    have hXh_inv_mul : Xᴴ * Xinᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hX_inv_mul, Matrix.conjTranspose_one]
    have hX_zero : X = 0 := by
      have hQXin : (X * Xᴴ) * Xinᴴ = 0 := by simp [Q, hQ0]
      calc X = X * (Xᴴ * Xinᴴ) := by rw [hXh_inv_mul, Matrix.mul_one]
           _ = (X * Xᴴ) * Xinᴴ := (Matrix.mul_assoc X Xᴴ Xinᴴ).symm
           _ = 0 := hQXin
    simp [X, Xin, hX_zero] at hX_mul_inv
  have hCPA : IsCPMap (Kraus.transferMap (ι := Fin d) (n := Fin D) A) :=
    Kraus.isCPMap_mapLM A
  have hone_psd : (1 : Matrix (Fin D) (Fin D) ℂ).PosSemidef := Matrix.PosSemidef.one
  have hζ_sq_eq_one : Complex.normSq ζ = 1 := by
    have hone_eig : Kraus.transferMap A 1 = ((1 : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) := by
      simpa using hNorm
    exact
      eigenvalue_unique_of_irreducible_cp
        (E := Kraus.transferMap (ι := Fin d) (n := Fin D) A) hCPA hIrrA
        (1 : Matrix (Fin D) (Fin D) ℂ) Q 1 (Complex.normSq ζ)
        hone_psd one_ne_zero (by norm_num) hQ_psd hQ_ne
        (Complex.normSq_pos.2 hζ) hone_eig hQ_eigA |>.symm
  have hQ_fix : Kraus.transferMap A Q = Q := by
    simpa [hζ_sq_eq_one] using hQ_eigA
  rcases Kraus.posSemidef_fixedPoint_unique_of_irreducible (A := A) hIrrA
      (1 : Matrix (Fin D) (Fin D) ℂ) Q hone_psd one_ne_zero hQ_psd hNorm hQ_fix with
    ⟨c, hQ_scalar⟩
  have hc_ne0 : c ≠ 0 := by
    intro hc0
    apply hQ_ne
    simp [hQ_scalar, hc0]
  have hc_nonneg : 0 ≤ c := by
    have hscalar_psd : (c • (1 : Matrix (Fin D) (Fin D) ℂ)).PosSemidef := by
      simpa [hQ_scalar] using hQ_psd
    have hdiag_psd : (Matrix.diagonal (fun _ : Fin D => c)).PosSemidef := by
      simpa [Matrix.smul_one_eq_diagonal] using hscalar_psd
    have hdiag_nonneg := (Matrix.posSemidef_diagonal_iff).1 hdiag_psd
    exact hdiag_nonneg ⟨0, NeZero.pos D⟩
  have hc_eq_real : c = (c.re : ℂ) :=
    Complex.ext rfl (RCLike.nonneg_iff.mp hc_nonneg).2
  have hcre_nonneg : 0 ≤ c.re := (RCLike.nonneg_iff.mp hc_nonneg).1
  have hcre_ne0 : c.re ≠ 0 := by
    intro h0
    apply hc_ne0
    calc
      c = (c.re : ℂ) := hc_eq_real
      _ = 0 := by simp [h0]
  have hcre_pos : 0 < c.re := lt_of_le_of_ne hcre_nonneg (Ne.symm hcre_ne0)
  set a : ℂ := (Real.sqrt c.re : ℂ)
  have ha_ne0 : a ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.mpr hcre_pos)
  have hc_eq_sq : c = a * a := by
    calc
      c = (c.re : ℂ) := hc_eq_real
      _ = (((Real.sqrt c.re) ^ 2 : ℝ) : ℂ) := by
            simp [Real.sq_sqrt hcre_nonneg]
      _ = a * a := by
            rw [pow_two]
            simp [a]
  have hstar_a : star a = a := by
    simp [a]
  have hstar_a_inv : star a⁻¹ = a⁻¹ := by
    simp [a]
  let U : Matrix (Fin D) (Fin D) ℂ := a⁻¹ • X
  have hU_unitary_left : U * Uᴴ = 1 := by
    calc
      U * Uᴴ = (star a⁻¹ * a⁻¹) • (X * Xᴴ) := by
            simp [U, Matrix.conjTranspose_smul, smul_smul]
      _ = (a⁻¹ * a⁻¹) • Q := by
            rw [hstar_a_inv]
      _ = ((a⁻¹ * a⁻¹) * c) • (1 : Matrix (Fin D) (Fin D) ℂ) := by
            rw [hQ_scalar]
            simp [smul_smul, mul_comm]
      _ = 1 := by
            have hscalar : ((a⁻¹ * a⁻¹) * c : ℂ) = 1 := by
              calc
                (a⁻¹ * a⁻¹) * c = (a⁻¹ * a⁻¹) * (a * a) := by rw [hc_eq_sq]
                _ = 1 := by field_simp [ha_ne0]
            simp [hscalar]
  have hU_unitary_right : Uᴴ * U = 1 := mul_eq_one_comm.mp hU_unitary_left
  have hX_eq : X = a • U := by
    simp [U, ha_ne0]
  have hXinv_eq : Xin = a⁻¹ • Uᴴ := by
    have hXin' : X⁻¹ = a⁻¹ • Uᴴ := by
      apply Matrix.inv_eq_right_inv
      calc
        X * (a⁻¹ • Uᴴ) = (a • U) * (a⁻¹ • Uᴴ) := by rw [hX_eq]
        _ = (a * a⁻¹) • (U * Uᴴ) := by
              simpa only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_comm] using
                smul_mul_smul_comm a U a⁻¹ Uᴴ
        _ = 1 := by simp [ha_ne0, hU_unitary_left]
    simpa [X, Xin] using hXin'
  refine ⟨Uᴴ, ζ⁻¹, ?_, ?_, ?_, ?_⟩
  · simpa using hU_unitary_right
  · simpa using hU_unitary_left
  · have hζ_norm : ‖ζ‖ = 1 := by
      have hs : ‖ζ‖ ^ 2 = 1 :=
        (Complex.normSq_eq_norm_sq ζ).symm.trans hζ_sq_eq_one
      rcases sq_eq_one_iff.mp hs with h | h
      · exact h
      · have hn := norm_nonneg ζ
        rw [h] at hn
        norm_num at hn
    simp [norm_inv, hζ_norm]
  · intro i
    have hBi : ∀ j : Fin d, B j = ζ • (U * A j * Uᴴ) := by
      intro j
      calc
        B j = ζ • (X * A j * Xin) := hX j
        _ = ζ • ((a • U) * A j * (a⁻¹ • Uᴴ)) := by rw [hX_eq, hXinv_eq]
        _ = ζ • (U * A j * Uᴴ) := by
              apply congrArg (ζ • ·)
              calc
                (a • U) * A j * (a⁻¹ • Uᴴ)
                    = (a • (U * A j)) * (a⁻¹ • Uᴴ) := by rw [smul_mul_assoc]
                _ = (a * a⁻¹) • ((U * A j) * Uᴴ) :=
                      smul_mul_smul_comm a (U * A j) a⁻¹ Uᴴ
                _ = U * A j * Uᴴ := by rw [mul_inv_cancel₀ ha_ne0, one_smul]
    exact inverse_physical_action_of_twisted_companion A u hu U hU_unitary_right ζ hζ
      (fun j => by simpa [B] using hBi j) i

/-- An injective tensor admits a unitary representative of a twisted gauge-phase
equivalence.
Source: arXiv:0802.0447, Lemma 1, lines 189–239. -/
theorem virtualUnitary_of_gaugePhaseEquiv_twisted
    (A : MPSTensor d D)
    (hA : Kraus.IsInjective A)
    (u : Matrix (Fin d) (Fin d) ℂ)
    (hu : u * uᴴ = 1)
    (hNorm : Kraus.transferMap A 1 = 1)
    (hGauge : GaugePhaseEquiv A (twistedMixedCompanion A u)) :
    ∃ V : Matrix (Fin D) (Fin D) ℂ, ∃ μ : ℂ,
      V * Vᴴ = 1 ∧ Vᴴ * V = 1 ∧ ‖μ‖ = 1 ∧
      ∀ i : Fin d,
        ∑ j : Fin d, u i j • A j = μ • (V * A i * Vᴴ) :=
  virtualUnitary_of_gaugePhaseEquiv_twisted_of_irreducible
    A (Kraus.injective_implies_irreducibleCP A hA) u hu hNorm hGauge

/-- A phased virtual symmetry immediately produces a peripheral eigenvector of the
twisted transfer map. -/
theorem twistedTransfer_eigen_of_virtualUnitary
    (A : MPSTensor d D)
    (u : Matrix (Fin d) (Fin d) ℂ)
    (V : Matrix (Fin D) (Fin D) ℂ)
    (μ : ℂ)
    (hNorm : Kraus.transferMap A 1 = 1)
    (hV : V * Vᴴ = 1)
    (hC1μ : ∀ i : Fin d,
      ∑ j : Fin d, u i j • A j = μ • (V * A i * Vᴴ)) :
    twistedTransferMap A u V = μ • V := by
  have hV' : Vᴴ * V = 1 := mul_eq_one_comm.mp hV
  calc
    twistedTransferMap A u V
        = ∑ i : Fin d, (∑ j : Fin d, u i j • A j) * V * (A i)ᴴ := by
            rw [twistedTransferMap_apply, Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro i _
            simp [Finset.sum_mul, Matrix.mul_assoc]
    _ = ∑ i : Fin d, (μ • (V * A i * Vᴴ)) * V * (A i)ᴴ := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hC1μ i]
    _ = μ • ∑ i : Fin d, V * A i * (A i)ᴴ := by
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro i _
          simp [Matrix.mul_assoc, hV']
    _ = μ • (V * ∑ i : Fin d, A i * (A i)ᴴ) := by
          simp [Matrix.mul_assoc, Matrix.mul_sum]
    _ = μ • (V * Kraus.transferMap A 1) := by
          simp
    _ = μ • V := by
          simp [hNorm]

/-- A phased virtual symmetry of a tensor with irreducible transfer map preserves
its stationary boundary state. This is the conclusion `V† Λ V = Λ` of
arXiv:0802.0447, Lemma 1. -/
theorem boundaryState_invariant_of_virtualUnitary_of_irreducible
    (A : MPSTensor d D)
    (hIrrA : IsIrreducibleMap (Kraus.transferMap A))
    (u : Matrix (Fin d) (Fin d) ℂ)
    (hu : u * uᴴ = 1)
    (Λ : Matrix (Fin D) (Fin D) ℂ)
    (hΛpos : Λ.PosDef) (hΛtr : Matrix.trace Λ = 1)
    (hΛfix : Kraus.transferMap (fun i => (A i)ᴴ) Λ = Λ)
    (V : Matrix (Fin D) (Fin D) ℂ)
    (μ : ℂ)
    (hV : V * Vᴴ = 1) (hV' : Vᴴ * V = 1) (hμ : ‖μ‖ = 1)
    (hC1μ : ∀ i : Fin d,
      ∑ j : Fin d, u i j • A j = μ • (V * A i * Vᴴ)) :
    Vᴴ * Λ * V = Λ := by
  rcases eq_or_ne D 0 with hD | hD
  · subst hD
    simp at hΛtr
  have : NeZero D := ⟨hD⟩
  let B : MPSTensor d D := twistedMixedCompanion A u
  have hμ_ne : μ ≠ 0 := Complex.ne_zero_of_norm_eq_one hμ
  have hμ_sq : star μ * μ = 1 := by
    rw [← starRingEnd_apply, Complex.conj_mul', hμ]; simp
  have huc : uᴴ * u = 1 := mul_eq_one_comm.mp hu
  have hA_from_B :
      ∀ k : Fin d, A k = μ • (V * B k * Vᴴ) := by
    intro k
    calc
      A k = ∑ i : Fin d, (starRingEnd ℂ) (u i k) •
          (∑ j : Fin d, u i j • A j) := (unitary_mix_inverse A u huc k).symm
      _ = ∑ i : Fin d, (starRingEnd ℂ) (u i k) • (μ • (V * A i * Vᴴ)) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [hC1μ i]
      _ = μ • (V * B k * Vᴴ) := by
            simp only [mul_assoc, smul_smul, mul_comm, twistedMixedCompanion,
              Finset.mul_sum, Algebra.mul_smul_comm, Finset.sum_mul,
              Algebra.smul_mul_assoc, Finset.smul_sum, B]
  have hB_eq :
      ∀ X : Matrix (Fin D) (Fin D) ℂ, Kraus.transferMap B X = Kraus.transferMap A X := by
    intro X
    simpa [B] using transferMap_twistedMixedCompanion_eq (A := A) (u := u) hu X
  have hBfix : Kraus.transferMap (fun i => (B i)ᴴ) Λ = Λ := by
    calc
      Kraus.transferMap (fun i => (B i)ᴴ) Λ
          = Kraus.transferMap (fun i => (A i)ᴴ) Λ := by
              simpa [Matrix.mul_assoc] using
                kraus_dual_eq_of_map_eq B A
                  (fun X => by simpa using hB_eq X) Λ
      _ = Λ := hΛfix
  let ρ : Matrix (Fin D) (Fin D) ℂ := V * Λ * Vᴴ
  have hρ_psd : ρ.PosSemidef := by
    simpa [ρ, Matrix.mul_assoc] using hΛpos.posSemidef.mul_mul_conjTranspose_same (B := V)
  have hρ_fix : Kraus.transferMap (fun i => (A i)ᴴ) ρ = ρ := by
    calc
      Kraus.transferMap (fun i => (A i)ᴴ) ρ
          = ∑ i : Fin d, (A i)ᴴ * ρ * A i := by
              simp
      _ = ∑ i : Fin d, V * ((B i)ᴴ * Λ * B i) * Vᴴ := by
            apply Finset.sum_congr rfl
            intro i _
            calc
              (A i)ᴴ * ρ * A i
                  = ((μ • (V * B i * Vᴴ))ᴴ) * ρ * (μ • (V * B i * Vᴴ)) := by
                      rw [hA_from_B i]
              _ = (star μ * μ) • (((V * B i * Vᴴ)ᴴ) * ρ * (V * B i * Vᴴ)) := by
                    simp [Matrix.conjTranspose_smul, smul_smul, Matrix.mul_assoc, mul_comm]
              _ = (star μ * μ) • (V * ((B i)ᴴ * Λ * B i) * Vᴴ) := by
                    refine congrArg ((star μ * μ) • ·) ?_
                    calc
                      ((V * B i * Vᴴ)ᴴ) * ρ * (V * B i * Vᴴ)
                          = (V * (B i)ᴴ * Vᴴ) * (V * Λ * Vᴴ) * (V * B i * Vᴴ) := by
                              simp [ρ, Matrix.conjTranspose_mul, Matrix.mul_assoc]
                      _ = V * (B i)ᴴ * (Vᴴ * V) * Λ * (Vᴴ * V) * B i * Vᴴ := by
                            simp [Matrix.mul_assoc]
                      _ = V * (B i)ᴴ * Λ * B i * Vᴴ := by simp [hV', Matrix.mul_assoc]
                      _ = V * ((B i)ᴴ * Λ * B i) * Vᴴ := by simp [Matrix.mul_assoc]
              _ = V * ((B i)ᴴ * Λ * B i) * Vᴴ := by
                    rw [hμ_sq, one_smul]
      _ = V * (∑ i : Fin d, (B i)ᴴ * Λ * B i) * Vᴴ := by
            simp only [← Matrix.sum_mul, ← Matrix.mul_sum]
      _ = V * Kraus.transferMap (fun i => (B i)ᴴ) Λ * Vᴴ := by
            simp
      _ = ρ := by simp [ρ, hBfix, Matrix.mul_assoc]
  have hρ_tr : Matrix.trace ρ = 1 := by
    have hρ_unf : ρ = V * Λ * Vᴴ := rfl
    rw [hρ_unf, Matrix.trace_mul_cycle, hV', Matrix.one_mul, hΛtr]
  have hρ_ne : ρ ≠ 0 := by
    intro hρ0
    simp [hρ0] at hρ_tr
  have hIrrTensor : Kraus.IsIrreducibleFamily (ι := Fin d) (n := Fin D) A :=
    Kraus.isIrreducibleFamily_of_isIrreducibleMap_mapLM A hIrrA
  have hIrrAdj :
      IsIrreducibleMap (Kraus.transferMap (ι := Fin d) (n := Fin D) fun i => (A i)ᴴ) :=
    Kraus.isIrreducibleMap_mapLM_conjTranspose A
      (Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily A hIrrTensor)
  have hΛ_ne : Λ ≠ 0 := by
    intro hΛ0
    simp [hΛ0] at hΛtr
  rcases Kraus.posSemidef_fixedPoint_unique_of_irreducible (A := fun i => (A i)ᴴ) hIrrAdj
      Λ ρ hΛpos.posSemidef hΛ_ne hρ_psd hΛfix hρ_fix with ⟨c, hρ_scalar⟩
  have hc : c = 1 := by
    rw [hρ_scalar, Matrix.trace_smul, hΛtr] at hρ_tr
    simpa using hρ_tr
  have hρ_eq : ρ = Λ := by simpa [hc] using hρ_scalar
  calc Vᴴ * Λ * V
      = Vᴴ * ρ * V := by rw [← hρ_eq]
    _ = (Vᴴ * V) * Λ * (Vᴴ * V) := by
          simp [show ρ = V * Λ * Vᴴ from rfl, Matrix.mul_assoc]
    _ = Λ := by simp [hV']

/-- A phased virtual symmetry of an injective tensor preserves its stationary
boundary state.
Source: arXiv:0802.0447, Lemma 1, lines 189–239. -/
theorem boundaryState_invariant_of_virtualUnitary
    (A : MPSTensor d D)
    (hA : Kraus.IsInjective A)
    (u : Matrix (Fin d) (Fin d) ℂ)
    (hu : u * uᴴ = 1)
    (Λ : Matrix (Fin D) (Fin D) ℂ)
    (hΛpos : Λ.PosDef) (hΛtr : Matrix.trace Λ = 1)
    (hΛfix : Kraus.transferMap (fun i => (A i)ᴴ) Λ = Λ)
    (V : Matrix (Fin D) (Fin D) ℂ)
    (μ : ℂ)
    (hV : V * Vᴴ = 1) (hV' : Vᴴ * V = 1) (hμ : ‖μ‖ = 1)
    (hC1μ : ∀ i : Fin d,
      ∑ j : Fin d, u i j • A j = μ • (V * A i * Vᴴ)) :
    Vᴴ * Λ * V = Λ :=
  boundaryState_invariant_of_virtualUnitary_of_irreducible
    A (Kraus.injective_implies_irreducibleCP A hA) u hu Λ hΛpos hΛtr hΛfix
    V μ hV hV' hμ hC1μ

/-! ### Irreducible twisted-transfer bounds and rigidity -/

/-- Every eigenvalue of a unital irreducible tensor's twisted transfer map has
modulus at most one (arXiv:0802.0447, Lemma 1). The proof passes the two Kraus
families to a common trace-preserving gauge and applies the mixed-transfer
eigenvalue bound. -/
theorem twistedTransfer_eigenvalue_norm_le_one_of_irreducible
    (A : MPSTensor d D)
    (hIrrA : IsIrreducibleMap (Kraus.transferMap A))
    (u : Matrix (Fin d) (Fin d) ℂ)
    (hu : u * uᴴ = 1)
    (hNorm : Kraus.transferMap A 1 = 1)
    (ev : ℂ) (V : Matrix (Fin D) (Fin D) ℂ)
    (hV : V ≠ 0)
    (hEig : twistedTransferMap A u V = ev • V) :
    ‖ev‖ ≤ 1 := by
  have hDpos : 0 < D := by
    by_contra hD
    have hD0 : D = 0 := Nat.eq_zero_of_not_pos hD
    subst hD0
    apply hV
    ext i j
    exact Fin.elim0 i
  have : NeZero D := ⟨Nat.ne_of_gt hDpos⟩
  let setup := twistedTPGaugeSetup_of_irreducible (A := A) hIrrA u hu hNorm
  have hHas : Module.End.HasEigenvalue
      (Kraus.mixedMapLM setup.A' setup.B') ev :=
    twistedTPGaugeSetup_hasEigenvalue
      (A := A) (u := u) (setup := setup) ev V hV hEig
  exact Kraus.eigenvalue_norm_le_one_mixedMapLM_of_isTP
    (A := setup.A') (B := setup.B') setup.hA'TP setup.hB'TP ev hHas

open scoped Kraus in
/-- For a unital irreducible tensor, a modulus-one twisted-transfer eigenvalue
forces the twisted companion tensor to be gauge-phase equivalent to the original
tensor (arXiv:0802.0447, Lemma 1). The proof passes to a common trace-preserving
gauge and applies irreducible mixed-transfer rigidity. -/
theorem twistedTransfer_modulus_one_implies_gaugePhase_of_irreducible
    (A : MPSTensor d D)
    (hIrrA : IsIrreducibleMap (Kraus.transferMap A))
    (u : Matrix (Fin d) (Fin d) ℂ)
    (hu : u * uᴴ = 1)
    (hNorm : Kraus.transferMap A 1 = 1)
    (ev : ℂ) (V : Matrix (Fin D) (Fin D) ℂ)
    (hV : V ≠ 0)
    (hEig : twistedTransferMap A u V = ev • V)
    (hev : ‖ev‖ = 1) :
    GaugePhaseEquiv A (twistedMixedCompanion A u) := by
  have hDpos : 0 < D := by
    by_contra hD
    have hD0 : D = 0 := Nat.eq_zero_of_not_pos hD
    subst hD0
    apply hV
    ext i j
    exact Fin.elim0 i
  have : NeZero D := ⟨Nat.ne_of_gt hDpos⟩
  let setup := twistedTPGaugeSetup_of_irreducible (A := A) hIrrA u hu hNorm
  have hHas : Module.End.HasEigenvalue (Kraus.mixedMapLM setup.A' setup.B') ev :=
    twistedTPGaugeSetup_hasEigenvalue
      (A := A) (u := u) (setup := setup) ev V hV hEig
  let Φ : (Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ) ≃ₐ[ℂ]
      (Matrix (Fin D) (Fin D) ℂ →L[ℂ] Matrix (Fin D) (Fin D) ℂ) :=
    Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ)
  have hspec : ev ∈ spectrum ℂ (Φ (Kraus.mixedMapLM setup.A' setup.B')) := by
    rw [AlgEquiv.spectrum_eq Φ]
    exact hHas.mem_spectrum
  have hRadGe : Kraus.mixedMapSpectralRadius setup.A' setup.B' ≥ 1 := by
    have hnorm_ev_nn : (1 : NNReal) = ‖ev‖₊ := by
      apply Subtype.ext
      simpa using hev.symm
    have hnorm_ev : (1 : ENNReal) = ‖ev‖₊ := by
      exact congrArg (fun r : NNReal => (r : ENNReal)) hnorm_ev_nn
    dsimp only [Kraus.mixedMapSpectralRadius]
    rw [ge_iff_le, hnorm_ev, spectralRadius_eq_of_unital]
    exact @le_iSup₂ ENNReal ℂ (· ∈ spectrum ℂ (Φ (Kraus.mixedMapLM setup.A' setup.B'))) _
      (fun k _ => (‖k‖₊ : ENNReal)) ev hspec
  have hGauge' : GaugePhaseEquiv setup.A' setup.B' :=
    modulus_one_eigenvalue_implies_gauge_of_irreducible_TP
      setup.A' setup.B' setup.hIrrA' setup.hIrrB' setup.hA'TP setup.hB'TP hRadGe
  simpa [setup.hA'_def, setup.hB'_def, setup.hB_def] using
    gaugePhaseEquiv_of_gaugeEquiv_left_right
    (gaugeEquiv_tpGauge (A := A) (ρ := setup.σ) setup.hσ_pd)
    hGauge'
    (gaugeEquiv_tpGauge (A := setup.B) (ρ := setup.σ) setup.hσ_pd)

end MPSTensor
