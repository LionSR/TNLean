/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Correlation.StringOrderDefs
public import QICLean.Channel.Irreducible.Ergodicity
public import QICLean.Channel.Irreducible.InvariantProjection
public import QICLean.Channel.KrausMap.KrausGauge
public import TNLean.MPS.Tensor.Defs
public import QICLean.Channel.Irreducible.KrausGauge
public import QICLean.Channel.KrausMap.KrausFreedom
public import QICLean.Kraus.Transfer
public import QICLean.Channel.Irreducible.AdjointFamily
public import QICLean.Channel.KrausMap.KrausMap
public import QICLean.Channel.KrausMap.KrausRepresentation
import TNLean.MPS.Tensor.Gauge.TPGauge
import TNLean.MPS.Transfer.Irreducible.UnitaryGauge
import TNLean.MPS.Transfer.Spectrum.TransferOperatorGapNT
import QICLean.Algebra.Unitary.MatrixIsometryEntries
import QICLean.Channel.Irreducible.CollatzWielandt
import QICLean.Channel.Schwarz.RussoDye

/-!
# String order: trace-preserving gauge reduction and auxiliary proofs

The trace-preserving gauge setup and auxiliary proofs in this module
support the main string-order equivalence theorems:
reduction of the twisted transfer map to a similarity transform,
normalization of gauge-phase intertwiners to unitary form, and
boundary-state invariance `V† Λ V = Λ`.

## Contents

* `TwistedTPGaugeSetup` — bundled TP-gauge data for the spectral radius bound
* `twistedTransfer_eigenvalue_norm_le_one` — the twisted eigenvalue bound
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

@[expose] public section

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
  hB_eq : ∀ X : Matrix (Fin D) (Fin D) ℂ, Kraus.mapLM B X = Kraus.mapLM A X
  σ : Matrix (Fin D) (Fin D) ℂ
  hσ_pd : σ.PosDef
  hσ_fixB : Kraus.mapLM (ι := Fin d) (n := Fin D) (fun i => (B i)ᴴ) σ = σ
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
    (hIrrA : IsIrreducibleMap (Kraus.mapLM A))
    (u : Matrix (Fin d) (Fin d) ℂ)
    (hu : u * uᴴ = 1)
    (hNorm : Kraus.mapLM A 1 = 1) :
    TwistedTPGaugeSetup (d := d) (D := D) A u := by
  classical
  let B : MPSTensor d D := twistedMixedCompanion A u
  have hB_eq : ∀ X : Matrix (Fin D) (Fin D) ℂ,
      Kraus.mapLM B X = Kraus.mapLM A X := by
    intro X
    simpa [B] using transferMap_twistedMixedCompanion_eq (A := A) (u := u) hu X
  have hEqBA : Kraus.mapLM B = Kraus.mapLM A := LinearMap.ext hB_eq
  have hIrrB : IsIrreducibleMap (Kraus.mapLM (ι := Fin d) (n := Fin D) B) := by
    simpa [hEqBA] using hIrrA
  have hIrrTensor : Kraus.IsIrreducibleFamily (ι := Fin d) (n := Fin D) A :=
    Kraus.isIrreducibleFamily_of_isIrreducibleMap_mapLM A hIrrA
  have hIrrAdj : IsIrreducibleMap (Kraus.mapLM (ι := Fin d) (n := Fin D) fun i => (A i)ᴴ) :=
    Kraus.isIrreducibleMap_mapLM_conjTranspose A
      (Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily A hIrrTensor)
  have hAadjNorm : ∑ i : Fin d, (((fun i => (A i)ᴴ) i)ᴴ) * ((fun i => (A i)ᴴ) i) = 1 := by
    simpa using
      kraus_sum_mul_conjTranspose_of_unital A (Kraus.mapLM A)
        (fun X => by simp) hNorm
  have hChAdj : IsChannel (Kraus.mapLM (ι := Fin d) (n := Fin D) fun i => (A i)ᴴ) :=
    Kraus.isChannel_mapLM (fun i => (A i)ᴴ) hAadjNorm
  let hσ_exists :=
    IsPositiveMap.exists_unique_density_fixedPoint_of_irreducible
      (E := Kraus.mapLM (ι := Fin d) (n := Fin D) fun i => (A i)ᴴ)
      hChAdj.pos hChAdj.tp hIrrAdj
  let σ := Classical.choose hσ_exists
  have hσ_spec := Classical.choose_spec hσ_exists
  have hσ_pd : σ.PosDef := hσ_spec.2.1
  have hσ_fixA : Kraus.mapLM (ι := Fin d) (n := Fin D) (fun i => (A i)ᴴ) σ = σ :=
    hσ_spec.2.2.1
  have hσ_fixB : Kraus.mapLM (ι := Fin d) (n := Fin D) (fun i => (B i)ᴴ) σ = σ := by
    calc
      Kraus.mapLM (ι := Fin d) (n := Fin D) (fun i => (B i)ᴴ) σ
          = Kraus.mapLM (ι := Fin d) (n := Fin D) (fun i => (A i)ᴴ) σ := by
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
    (hNorm : Kraus.mapLM A 1 = 1) :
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

/-- If the twisted companion family is gauge-phase equivalent to a tensor with
irreducible transfer map, its gauge can be normalized to a unitary. This gives
the phased virtual symmetry relation of arXiv:0802.0447, Lemma 1. -/
theorem virtualUnitary_of_gaugePhaseEquiv_twisted_of_irreducible
    (A : MPSTensor d D)
    (hIrrA : IsIrreducibleMap (Kraus.mapLM A))
    (u : Matrix (Fin d) (Fin d) ℂ)
    (hu : u * uᴴ = 1)
    (hNorm : Kraus.mapLM A 1 = 1)
    (hGauge : GaugePhaseEquiv A (twistedMixedCompanion A u)) :
    ∃ V : Matrix (Fin D) (Fin D) ℂ, ∃ μ : ℂ,
      V * Vᴴ = 1 ∧ Vᴴ * V = 1 ∧ ‖μ‖ = 1 ∧
      ∀ i : Fin d,
        ∑ j : Fin d, u i j • A j = μ • (V * A i * Vᴴ) := by
  obtain rfl | hD := eq_or_ne D 0
  · exact ⟨1, 1, by simp, by simp, by simp, fun _ ↦ Subsingleton.elim _ _⟩
  have : NeZero D := ⟨hD⟩
  obtain ⟨X, ζ, hζ, hX⟩ := hGauge
  have hB : Kraus.mapLM (twistedMixedCompanion A u) = Kraus.mapLM A :=
    LinearMap.ext (transferMap_twistedMixedCompanion_eq A u hu)
  obtain ⟨U, -, -, -, hζ1, hU⟩ := exists_unitaryConj_of_gaugePhase_data_of_unital_irreducible
    X ζ hζ hX hNorm (hB ▸ hNorm) (hB ▸ hIrrA)
  have hUU : (U : Matrix (Fin D) (Fin D) ℂ)ᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  refine ⟨(U : Matrix (Fin D) (Fin D) ℂ)ᴴ, ζ⁻¹, by simpa using hUU,
    by simpa using mul_eq_one_comm.mp hUU, by simp [hζ1], fun i ↦ ?_⟩
  -- Undo the unitary physical action, then the virtual conjugation.
  have hA : A i = ζ • ((U : Matrix (Fin D) (Fin D) ℂ) * (∑ j, u i j • A j) *
      (U : Matrix (Fin D) (Fin D) ℂ)ᴴ) := by
    rw [← unitary_mix_inverse A uᴴ (by simpa using hu) i]
    simp only [Matrix.conjTranspose_apply, starRingEnd_apply, star_star]
    change ∑ j, u i j • twistedMixedCompanion A u j = _
    simp [hU, Finset.smul_sum, Finset.mul_sum, Finset.sum_mul, smul_comm ζ]
  rw [hA]
  simp only [Matrix.conjTranspose_conjTranspose, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    inv_mul_cancel₀ hζ, one_smul]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, hUU, Matrix.mul_one,
    ← Matrix.mul_assoc, hUU, Matrix.one_mul]

/-- An injective tensor admits a unitary representative of a twisted gauge-phase
equivalence.
Source: arXiv:0802.0447, Lemma 1, lines 189–239. -/
theorem virtualUnitary_of_gaugePhaseEquiv_twisted
    (A : MPSTensor d D)
    (hA : Kraus.IsInjective A)
    (u : Matrix (Fin d) (Fin d) ℂ)
    (hu : u * uᴴ = 1)
    (hNorm : Kraus.mapLM A 1 = 1)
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
    (hNorm : Kraus.mapLM A 1 = 1)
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
    _ = μ • (V * Kraus.mapLM A 1) := by
          simp
    _ = μ • V := by
          simp [hNorm]

/-- A phased virtual symmetry of a tensor with irreducible transfer map preserves
its stationary boundary state. This is the conclusion `V† Λ V = Λ` of
arXiv:0802.0447, Lemma 1. -/
theorem boundaryState_invariant_of_virtualUnitary_of_irreducible
    (A : MPSTensor d D)
    (hIrrA : IsIrreducibleMap (Kraus.mapLM A))
    (u : Matrix (Fin d) (Fin d) ℂ)
    (hu : u * uᴴ = 1)
    (Λ : Matrix (Fin D) (Fin D) ℂ)
    (hΛpos : Λ.PosDef) (hΛtr : Matrix.trace Λ = 1)
    (hΛfix : Kraus.mapLM (fun i => (A i)ᴴ) Λ = Λ)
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
      ∀ X : Matrix (Fin D) (Fin D) ℂ, Kraus.mapLM B X = Kraus.mapLM A X := by
    intro X
    simpa [B] using transferMap_twistedMixedCompanion_eq (A := A) (u := u) hu X
  have hBfix : Kraus.mapLM (fun i => (B i)ᴴ) Λ = Λ := by
    calc
      Kraus.mapLM (fun i => (B i)ᴴ) Λ
          = Kraus.mapLM (fun i => (A i)ᴴ) Λ := by
              simpa [Matrix.mul_assoc] using
                kraus_dual_eq_of_map_eq B A
                  (fun X => by simpa using hB_eq X) Λ
      _ = Λ := hΛfix
  let ρ : Matrix (Fin D) (Fin D) ℂ := V * Λ * Vᴴ
  have hρ_fix : Kraus.mapLM (fun i => (A i)ᴴ) ρ = ρ := by
    calc
      Kraus.mapLM (fun i => (A i)ᴴ) ρ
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
      _ = V * Kraus.mapLM (fun i => (B i)ᴴ) Λ * Vᴴ := by
            simp
      _ = ρ := by simp [ρ, hBfix, Matrix.mul_assoc]
  have hρ_tr : Matrix.trace ρ = 1 := by
    have hρ_unf : ρ = V * Λ * Vᴴ := rfl
    rw [hρ_unf, Matrix.trace_mul_cycle, hV', Matrix.one_mul, hΛtr]
  have hIrrTensor : Kraus.IsIrreducibleFamily (ι := Fin d) (n := Fin D) A :=
    Kraus.isIrreducibleFamily_of_isIrreducibleMap_mapLM A hIrrA
  have hIrrAdj :
      IsIrreducibleMap (Kraus.mapLM (ι := Fin d) (n := Fin D) fun i => (A i)ᴴ) :=
    Kraus.isIrreducibleMap_mapLM_conjTranspose A
      (Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily A hIrrTensor)
  rcases eigenvector_eq_smul_of_irreducible_positive
      (Kraus.mapLM (ι := Fin d) (n := Fin D) fun i => (A i)ᴴ)
      (Kraus.isPositiveMap_mapLM (fun i => (A i)ᴴ)) hIrrAdj
      (r := 1) zero_le_one hΛpos (by simpa using hΛfix) (by simpa using hρ_fix) with
    ⟨c, hρ_scalar⟩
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
    (hΛfix : Kraus.mapLM (fun i => (A i)ᴴ) Λ = Λ)
    (V : Matrix (Fin D) (Fin D) ℂ)
    (μ : ℂ)
    (hV : V * Vᴴ = 1) (hV' : Vᴴ * V = 1) (hμ : ‖μ‖ = 1)
    (hC1μ : ∀ i : Fin d,
      ∑ j : Fin d, u i j • A j = μ • (V * A i * Vᴴ)) :
    Vᴴ * Λ * V = Λ :=
  boundaryState_invariant_of_virtualUnitary_of_irreducible
    A (Kraus.injective_implies_irreducibleCP A hA) u hu Λ hΛpos hΛtr hΛfix
    V μ hV hV' hμ hC1μ

/-! ### Twisted-transfer eigenvalue bound and irreducible rigidity -/

open scoped Matrix.Norms.L2Operator in
/-- Every eigenvalue of a unital tensor's twisted transfer map has modulus at most one
(arXiv:0802.0447, Lemma 1; neither injectivity nor irreducibility is needed). The twisted
companion is unital as well, so the block-diagonal sum of the two Kraus families defines a unital
completely positive map, a contraction for the operator norm, and its off-diagonal corner is the
twisted transfer map. -/
theorem twistedTransfer_eigenvalue_norm_le_one
    (A : MPSTensor d D)
    (u : Matrix (Fin d) (Fin d) ℂ)
    (hu : u * uᴴ = 1)
    (hNorm : Kraus.mapLM A 1 = 1)
    (ev : ℂ) (V : Matrix (Fin D) (Fin D) ℂ)
    (hV : V ≠ 0)
    (hEig : twistedTransferMap A u V = ev • V) :
    ‖ev‖ ≤ 1 := by
  let B := twistedMixedCompanion A u
  let C : Fin d → Matrix (Fin D ⊕ Fin D) (Fin D ⊕ Fin D) ℂ := fun i ↦
    Matrix.fromBlocks (A i) 0 0 (B i)
  let W : Matrix (Fin D ⊕ Fin D) (Fin D ⊕ Fin D) ℂ := Matrix.fromBlocks 0 V 0 0
  have hB : Kraus.mapLM B 1 = 1 := (transferMap_twistedMixedCompanion_eq A u hu 1).trans hNorm
  have hC (P Q R S : Matrix (Fin D) (Fin D) ℂ) :
      Kraus.mapLM C (Matrix.fromBlocks P Q R S) =
        Matrix.fromBlocks (Kraus.mapLM A P) (Kraus.mixedMapLM A B Q)
          (Kraus.mixedMapLM B A R) (Kraus.mapLM B S) := by
    simp only [Kraus.mapLM_apply, Kraus.map_apply, Kraus.mixedMapLM_apply, C,
      Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    ext (i | i) (j | j) <;> simp [Matrix.sum_apply]
  have hC1 : Kraus.mapLM C 1 = 1 := by
    rw [← Matrix.fromBlocks_one, hC, hNorm, hB, map_zero, map_zero]
  have hW : Kraus.mapLM C W = ev • W := by
    rw [hC, ← twistedTransferMap_eq_mixedTransfer, hEig, Matrix.fromBlocks_smul]
    simp
  have hW0 : 0 < ‖W‖ := norm_pos_iff.mpr fun h ↦ hV (Matrix.fromBlocks_inj.mp
    (h.trans Matrix.fromBlocks_zero.symm)).2.1
  have h := (Kraus.isCPMap_mapLM C).norm_apply_le_of_map_one_eq_one hC1 W
  rw [hW, norm_smul] at h
  exact le_of_mul_le_mul_right (h.trans_eq (one_mul _).symm) hW0

open scoped Kraus in
/-- For a unital irreducible tensor, a modulus-one twisted-transfer eigenvalue
forces the twisted companion tensor to be gauge-phase equivalent to the original
tensor (arXiv:0802.0447, Lemma 1). The proof passes to a common trace-preserving
gauge and applies irreducible mixed-transfer rigidity. -/
theorem twistedTransfer_modulus_one_implies_gaugePhase_of_irreducible
    (A : MPSTensor d D)
    (hIrrA : IsIrreducibleMap (Kraus.mapLM A))
    (u : Matrix (Fin d) (Fin d) ℂ)
    (hu : u * uᴴ = 1)
    (hNorm : Kraus.mapLM A 1 = 1)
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
  have hB : GaugePhaseEquiv setup.B' setup.B := by
    simpa [setup.hB'_def] using
      (gaugeEquiv_tpGauge (A := setup.B) (ρ := setup.σ) setup.hσ_pd).symm.toGaugePhaseEquiv
  simpa [setup.hA'_def, setup.hB_def] using
    (gaugeEquiv_tpGauge (A := A) (ρ := setup.σ) setup.hσ_pd).toGaugePhaseEquiv.trans
      ((by simpa [setup.hA'_def] using hGauge' : GaugePhaseEquiv _ _).trans hB)

end MPSTensor
