/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Preparation.Correlations.PhysicalObservableGauge
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import TNLean.Algebra.InstanceShortcuts
import TNLean.MPS.CanonicalForm.Correlation.PhysicalCorrelationJordan
import TNLean.MPS.CanonicalForm.Correlation.WindowCorrelator
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorGauge
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import QICLean.Channel.Irreducible.AdjointFamily
import QICLean.Spectral.Radius.PowerDecay

/-!
# Correlations for a unique algebraically simple dominant transfer eigenvalue

Treats the spectral class of arXiv:2011.12127, Section II.B.3, lines 433–440: a transfer
map `E := Kraus.mapLM A` with `Module.finrank ℂ (Module.End.maxGenEigenspace E 1) = 1`
and all other eigenvalues strictly inside the unit disk (no normality, irreducibility,
positivity, or invertibility assumptions), and formalizes the explicit 3×3 Hermitian,
one-site-injective, positivity-improving counterexample with correlator `n * (4 : ℂ)⁻¹ ^ n`.

**Local fix (Jordan factors and nilpotent transients):** The printed pure-exponential
formula omits polynomial Jordan factors and nilpotent transients; the exact binomial and
polynomial-plus-transient expansions here replace it. See
`docs/paper-gaps/cpgsv21_correlator_diagonalizable_expansion.tex`.
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators Polynomial NNReal ENNReal ComplexOrder Matrix.Norms.Operator

namespace MPSTensor

section SimpleDominantCorrelationExpansion

variable {d D : ℕ}

private abbrev CMat (D : ℕ) := Matrix (Fin D) (Fin D) ℂ
private abbrev EndMat (D : ℕ) := Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)

/-- The left–right rank-one projection `Z ↦ tr(ℓ * Z) • ρ`.
Source: arXiv:2011.12127, Section II.B.3, lines 433–440. -/
noncomputable def leftRightFixedPointProj (ℓ ρ : Matrix (Fin D) (Fin D) ℂ) :
    Module.End ℂ (Matrix (Fin D) (Fin D) ℂ) where
  toFun Z := Matrix.trace (ℓ * Z) • ρ
  map_add' _ _ := by simp [Matrix.mul_add, Matrix.trace_add, add_smul]
  map_smul' _ _ := by simp [Matrix.trace_smul, smul_smul]

private abbrev subdominantGenSpace (E : EndMat D) : Submodule ℂ (CMat D) :=
  ⨆ μ : {μ : ℂ // μ ≠ 1}, E.maxGenEigenspace μ.val

private lemma traceAdjointMap_eq_self {A : MPSTensor d D} {ℓ : CMat D}
    (hLeft : Kraus.mapLM (fun i => (A i)ᴴ) ℓ = ℓ) :
    Matrix.traceAdjointMap (Kraus.mapLM A) ℓ = ℓ := by
  rw [Kraus.traceAdjointMap_mapLM_eq_mapLM_conjTranspose]; exact hLeft

private theorem isCompl_maxGenEigenspace_one_subdominant (E : EndMat D) :
    IsCompl (E.maxGenEigenspace 1) (subdominantGenSpace E) := by
  refine ⟨by simpa only [subdominantGenSpace, ne_eq,
    iSup_subtype'] using E.independent_maxGenEigenspace 1, ?_⟩
  rw [codisjoint_iff, eq_top_iff, ← E.iSup_maxGenEigenspace_eq_top]
  exact iSup_le fun μ => if hμ : μ = 1 then hμ ▸ le_sup_left else
    le_sup_of_le_right (le_iSup (fun ν : {μ : ℂ // μ ≠ 1} => E.maxGenEigenspace ν.val) ⟨μ, hμ⟩)

private theorem subdominantGenSpace_invariant (E : EndMat D) :
    ∀ w ∈ subdominantGenSpace E, E w ∈ subdominantGenSpace E := fun w hw => by
  have hle : (subdominantGenSpace E).map E ≤ subdominantGenSpace E := by
    rw [subdominantGenSpace, Submodule.map_iSup]
    refine iSup_le fun μ => le_trans ?_
      (le_iSup (fun ν : {μ : ℂ // μ ≠ 1} => E.maxGenEigenspace ν.val) μ)
    rintro _ ⟨x, hx, rfl⟩; exact E.mapsTo_maxGenEigenspace_of_comm (Commute.refl E) μ.val hx
  exact hle (Submodule.mem_map_of_mem hw)

private theorem maxGenEigenspace_one_eq_span (E : EndMat D)
    (hSimple : Module.finrank ℂ (E.maxGenEigenspace 1) = 1) {ρ : CMat D} (hρ0 : ρ ≠ 0)
    (hEρ : E ρ = ρ) : E.maxGenEigenspace 1 = Submodule.span ℂ {ρ} :=
  (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem ρ _).mpr
    (E.eigenspace_le_maxGenEigenspace (by simp [hEρ])))
    (by rw [finrank_span_singleton hρ0, hSimple])).symm

private theorem trace_mul_subdominant_eq_zero (E : EndMat D) {ℓ : CMat D}
    (hLeft : Matrix.traceAdjointMap E ℓ = ℓ) {w : CMat D} (hw : w ∈ subdominantGenSpace E) :
    Matrix.trace (ℓ * w) = 0 := by
  let φ : CMat D →ₗ[ℂ] ℂ := (Matrix.traceLinearMap (Fin D) ℂ ℂ).comp (LinearMap.mulLeft ℂ ℓ)
  have hpow (μ : ℂ) (k : ℕ) (Z : CMat D) : φ (((E - μ • 1) ^ k) Z) = (1 - μ) ^ k * φ Z := by
    induction k generalizing Z with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_assoc, ← ih]
      change Matrix.trace (ℓ * (E _ - μ • _)) = (1 - μ) * Matrix.trace (ℓ * _)
      rw [one_apply_eq_self, Matrix.mul_sub, Matrix.trace_sub,
        ← Matrix.trace_traceAdjointMap_mul, hLeft, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul]; ring
  exact LinearMap.mem_ker.mp ((iSup_le fun μ x hx => by
    rw [E.maxGenEigenspace_eq, Module.End.mem_genEigenspace_nat] at hx
    have h0 := hpow μ.val (E.maxGenEigenspaceIndex μ.val) x; rw [hx, map_zero] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr μ.property.symm)) :
      subdominantGenSpace E ≤ LinearMap.ker φ) hw)

private theorem leftRightFixedPointProj_eq_spectralProj (A : MPSTensor d D)
    (hSimple : Module.finrank ℂ (Module.End.maxGenEigenspace (Kraus.mapLM A) 1) = 1)
    {ℓ ρ : CMat D} (hLeft : Kraus.mapLM (fun i => (A i)ᴴ) ℓ = ℓ)
    (hRight : Kraus.mapLM A ρ = ρ) (hPair : Matrix.trace (ℓ * ρ) = 1) :
    leftRightFixedPointProj ℓ ρ =
      (Module.End.maxGenEigenspace (Kraus.mapLM A) 1).projection
        (subdominantGenSpace (Kraus.mapLM A))
        (isCompl_maxGenEigenspace_one_subdominant (Kraus.mapLM A)) := by
  let E : EndMat D := Kraus.mapLM A; let U₁ := E.maxGenEigenspace 1
  have hCompl := isCompl_maxGenEigenspace_one_subdominant E
  have hUspan := maxGenEigenspace_one_eq_span E hSimple (fun h => by simp [h] at hPair) hRight
  ext Z i j
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp (hCompl.sup_eq_top ▸ Submodule.mem_top : Z ∈ _)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hUspan ▸ hu)
  have hL : leftRightFixedPointProj ℓ ρ (c • ρ + w) = c • ρ := by
    simp [leftRightFixedPointProj, Matrix.mul_add, Matrix.trace_add, Matrix.trace_smul, hPair,
      trace_mul_subdominant_eq_zero E (traceAdjointMap_eq_self hLeft) hw]
  have hR : U₁.projection (subdominantGenSpace E) hCompl (c • ρ + w) = c • ρ := by
    rw [map_add, U₁.projection_apply_left hCompl ⟨c • ρ, hu⟩,
      U₁.projection_apply_right hCompl ⟨w, hw⟩, add_zero]
  exact congrFun (congrFun (hL.trans hR.symm) i) j

/-- If eigenvalue `1` of `Kraus.mapLM A` is algebraically simple, then there exists a
normalized left–right fixed pair `(ℓ, ρ)` with `tr(ℓ * ρ) = 1`, unique up to rescaling
`(c⁻¹ • ℓ, c • ρ)` by a nonzero scalar `c`.
Source: arXiv:2011.12127, Section II.B.3, lines 433–440. -/
theorem exists_unique_leftRightFixedPair_of_simple_dominant (A : MPSTensor d D)
    (hSimple : Module.finrank ℂ (Module.End.maxGenEigenspace (Kraus.mapLM A) 1) = 1) :
    ∃ ℓ ρ : Matrix (Fin D) (Fin D) ℂ,
      Kraus.mapLM (fun i => (A i)ᴴ) ℓ = ℓ ∧ Kraus.mapLM A ρ = ρ ∧
      Matrix.trace (ℓ * ρ) = 1 ∧
      ∀ ℓ' ρ' : Matrix (Fin D) (Fin D) ℂ,
        Kraus.mapLM (fun i => (A i)ᴴ) ℓ' = ℓ' → Kraus.mapLM A ρ' = ρ' →
        Matrix.trace (ℓ' * ρ') = 1 → ∃ c : ℂ, c ≠ 0 ∧ ℓ' = c⁻¹ • ℓ ∧ ρ' = c • ρ := by
  classical
  let E : EndMat D := Kraus.mapLM A; let U₁ := E.maxGenEigenspace 1
  have hCompl := isCompl_maxGenEigenspace_one_subdominant E
  obtain ⟨ρ, hρmem, hρ0⟩ := (E.hasEigenvalue_of_hasGenEigenvalue (k := E.maxGenEigenspaceIndex 1)
    (by rw [Module.End.hasGenEigenvalue_iff, ← E.maxGenEigenspace_eq]
        intro hbot; rw [hbot, finrank_bot] at hSimple; exact Nat.zero_ne_one hSimple)
    ).exists_hasEigenvector
  have hEρ : E ρ = ρ := by simpa using hρmem
  have hUspan := maxGenEigenspace_one_eq_span E hSimple hρ0 hEρ
  let P := U₁.projection (subdominantGenSpace E) hCompl
  obtain ⟨i₀, j₀, hρij⟩ : ∃ i j, ρ i j ≠ 0 := by
    by_contra h; push Not at h; exact hρ0 (Matrix.ext h)
  let ψ : CMat D →ₗ[ℂ] ℂ := ⟨⟨fun Z => Z i₀ j₀ / ρ i₀ j₀, fun _ _ => by simp [add_div]⟩,
    fun _ _ => by simp [mul_div_assoc]⟩
  let π : CMat D →ₗ[ℂ] ℂ := ψ.comp P
  have hPeq (Z : CMat D) : P Z = π Z • ρ := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (hUspan ▸ U₁.projection_apply_mem hCompl Z : P Z ∈ Submodule.span ℂ {ρ})
    rw [show π Z = c by change ψ (P Z) = c; rw [← hc]; simp [ψ, hρij], hc]
  let ℓ : CMat D := Matrix.of fun i j => π (Matrix.single j i (1 : ℂ))
  have hℓtr (Z : CMat D) : Matrix.trace (ℓ * Z) = π Z := by
    conv_rhs => rw [Matrix.matrix_eq_sum_single Z]
    simp only [map_sum, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ℓ, Matrix.of_apply]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [show Matrix.single j i (Z j i) = Z j i • Matrix.single j i (1 : ℂ) by simp,
      map_smul, smul_eq_mul, mul_comm]
  have hWsub (Z : CMat D) : Z - P Z ∈ subdominantGenSpace E := by
    rw [← U₁.ker_projection hCompl, LinearMap.mem_ker, map_sub,
      U₁.projection_apply_left hCompl ⟨P Z, U₁.projection_apply_mem hCompl Z⟩, sub_self]
  have hPair : Matrix.trace (ℓ * ρ) = 1 := by
    rw [hℓtr]; change ψ (P ρ) = 1
    rw [U₁.projection_apply_left hCompl ⟨ρ, E.eigenspace_le_maxGenEigenspace hρmem⟩]; simp [ψ, hρij]
  have hLeft : Kraus.mapLM (fun i => (A i)ᴴ) ℓ = ℓ := by
    rw [← Kraus.traceAdjointMap_mapLM_eq_mapLM_conjTranspose A]
    refine Matrix.ext_iff_trace_mul_right.mpr fun Z => ?_
    rw [Matrix.trace_traceAdjointMap_mul, hℓtr, hℓtr]
    have hPE : P (E Z) = P Z := by
      conv_lhs => rw [show Z = P Z + (Z - P Z) by abel]
      rw [map_add, show E (P Z) = P Z by rw [hPeq Z, map_smul, hEρ], map_add,
        U₁.projection_apply_left hCompl ⟨P Z, U₁.projection_apply_mem hCompl Z⟩,
        U₁.projection_apply_right hCompl ⟨_, subdominantGenSpace_invariant E _ (hWsub Z)⟩, add_zero]
    rw [hPeq (E Z), hPeq Z] at hPE; exact smul_left_injective ℂ hρ0 hPE
  refine ⟨ℓ, ρ, hLeft, hEρ, hPair, fun ℓ' ρ' hLeft' hRight' hPair' => ?_⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hUspan ▸ E.eigenspace_le_maxGenEigenspace
    (by simp only [Module.End.mem_eigenspace_iff, one_smul]; exact hRight' : ρ' ∈ E.eigenspace 1))
  have hc_tr : c * Matrix.trace (ℓ' * ρ) = 1 := by
    simpa [← hc, Matrix.mul_smul, Matrix.trace_smul] using hPair'
  refine ⟨c, fun h => by simp [h] at hc_tr, Matrix.ext_iff_trace_mul_right.mpr fun Z => ?_, hc.symm⟩
  conv_lhs => rw [show Z = π Z • ρ + (Z - P Z) by rw [← hPeq Z]; abel]
  rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    trace_mul_subdominant_eq_zero E (traceAdjointMap_eq_self hLeft') (hWsub Z), add_zero,
    eq_inv_of_mul_eq_one_right hc_tr, ← hℓtr Z, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul, mul_comm]

/-- For any normalized left–right fixed pair `(ℓ, ρ)`, the physical connected left–right
correlator at every separation `n : ℕ` equals the centered contraction through `(E - P) ^ n`.
Source: arXiv:2011.12127, Section II.B.3, lines 433–440. -/
theorem physicalLeftRightConnectedCorrelator_eq_sub_leftRightFixedPointProj_pow
    (A : MPSTensor d D) (ℓ ρ : Matrix (Fin D) (Fin D) ℂ)
    (hLeft : Kraus.mapLM (fun i => (A i)ᴴ) ℓ = ℓ) (hRight : Kraus.mapLM A ρ = ρ)
    (hPair : Matrix.trace (ℓ * ρ) = 1) (L₁ L₂ : ℕ)
    (X : Matrix (Cfg d L₁) (Cfg d L₁) ℂ) (Y : Matrix (Cfg d L₂) (Cfg d L₂) ℂ) (n : ℕ) :
    physicalLeftRightConnectedCorrelator A ℓ ρ L₁ L₂ X Y n =
      Matrix.trace (ℓ * physicalObservableTransfer A L₁ X
        (((Kraus.mapLM A - leftRightFixedPointProj ℓ ρ) ^ n)
          (physicalObservableTransfer A L₂ Y ρ -
            leftRightFixedPointProj ℓ ρ (physicalObservableTransfer A L₂ Y ρ)))) := by
  let E : EndMat D := Kraus.mapLM A; let P := leftRightFixedPointProj ℓ ρ
  have hEP (Z : CMat D) : E (P Z) = P Z := by
    change E (Matrix.trace (ℓ * Z) • ρ) = Matrix.trace (ℓ * Z) • ρ; rw [map_smul, hRight]
  have hPE (Z : CMat D) : P (E Z) = P Z := by
    simp [P, leftRightFixedPointProj, ← Matrix.trace_traceAdjointMap_mul,
      show Matrix.traceAdjointMap E ℓ = ℓ from traceAdjointMap_eq_self hLeft]
  have hpow (k : ℕ) (Z : CMat D) : ((E - P) ^ k) (Z - P Z) = (E ^ k) Z - P Z := by
    have hPEpow (m : ℕ) : P ((E ^ m) Z) = P Z := by
      induction m with | zero => rfl | succ m ih => rw [pow_succ', mul_apply_eq_comp, hPE, ih]
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, LinearMap.sub_apply, map_sub, map_sub,
        hEP, hPEpow k, show P (P Z) = P Z by simp [P, leftRightFixedPointProj, hPair],
        sub_self, sub_zero, pow_succ', mul_apply_eq_comp]
  change _ = Matrix.trace (ℓ * physicalObservableTransfer A L₁ X
    (((E - P) ^ n) (physicalObservableTransfer A L₂ Y ρ - P (physicalObservableTransfer A L₂ Y ρ))))
  rw [hpow]
  simp only [physicalLeftRightConnectedCorrelator, P, leftRightFixedPointProj, LinearMap.coe_mk,
    AddHom.coe_mk, map_sub, map_smul, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub,
    Matrix.trace_smul, smul_eq_mul, mul_comm]; rfl

private theorem sub_leftRightFixedPointProj_pow_eq_of_mem_subdominant
    (A : MPSTensor d D)
    (hSimple : Module.finrank ℂ (Module.End.maxGenEigenspace (Kraus.mapLM A) 1) = 1)
    {ℓ ρ : CMat D} (hLeft : Kraus.mapLM (fun i => (A i)ᴴ) ℓ = ℓ)
    (hRight : Kraus.mapLM A ρ = ρ) (hPair : Matrix.trace (ℓ * ρ) = 1)
    (μ : ℂ) (m : ℕ) {w : CMat D} (hw : w ∈ subdominantGenSpace (Kraus.mapLM A)) :
    (((Kraus.mapLM A - leftRightFixedPointProj ℓ ρ) - μ • 1) ^ m) w =
      ((Kraus.mapLM A - μ • 1) ^ m) w ∧
      ((Kraus.mapLM A - μ • 1) ^ m) w ∈ subdominantGenSpace (Kraus.mapLM A) := by
  let E : EndMat D := Kraus.mapLM A; let P := leftRightFixedPointProj ℓ ρ
  let W := subdominantGenSpace E; let U₁ := E.maxGenEigenspace 1
  have hCompl := isCompl_maxGenEigenspace_one_subdominant E
  have hPeq : P = U₁.projection W hCompl :=
    leftRightFixedPointProj_eq_spectralProj A hSimple hLeft hRight hPair
  induction m with
  | zero => exact ⟨rfl, hw⟩
  | succ m ih =>
    obtain ⟨heq, hmem⟩ := ih
    have hPw : P (((E - μ • 1) ^ m) w) = 0 := hPeq ▸ U₁.projection_apply_right hCompl ⟨_, hmem⟩
    exact ⟨by rw [pow_succ', mul_apply_eq_comp, heq, pow_succ', mul_apply_eq_comp]
              change E _ - P _ - μ • _ = E _ - μ • _; rw [hPw, sub_zero],
      by rw [pow_succ', mul_apply_eq_comp]
         exact W.sub_mem (subdominantGenSpace_invariant E _ hmem) (W.smul_mem μ hmem)⟩

private theorem sub_leftRightFixedPointProj_genEigenspace_eq (A : MPSTensor d D)
    (hSimple : Module.finrank ℂ (Module.End.maxGenEigenspace (Kraus.mapLM A) 1) = 1)
    {ℓ ρ : CMat D} (hLeft : Kraus.mapLM (fun i => (A i)ᴴ) ℓ = ℓ)
    (hRight : Kraus.mapLM A ρ = ρ) (hPair : Matrix.trace (ℓ * ρ) = 1)
    {μ : ℂ} (hμ0 : μ ≠ 0) (k : ℕ) :
    Module.End.genEigenspace (Kraus.mapLM A - leftRightFixedPointProj ℓ ρ) μ k =
      subdominantGenSpace (Kraus.mapLM A) ⊓
        Module.End.genEigenspace (Kraus.mapLM A) μ k := by
  let E : EndMat D := Kraus.mapLM A; let P := leftRightFixedPointProj ℓ ρ
  let T : EndMat D := E - P; let U₁ := E.maxGenEigenspace 1; let W := subdominantGenSpace E
  have hCompl := isCompl_maxGenEigenspace_one_subdominant E
  have hPeq : P = U₁.projection W hCompl :=
    leftRightFixedPointProj_eq_spectralProj A hSimple hLeft hRight hPair
  have hTU (m : ℕ) {u : CMat D} (hu : u ∈ U₁) : ((T - μ • 1) ^ m) u = (-μ) ^ m • u := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hPu : P u = u := hPeq ▸ U₁.projection_apply_left hCompl ⟨u, hu⟩
      have hEu : E u = u := by
        rw [← hPu]; change E (Matrix.trace (ℓ * u) • ρ) = Matrix.trace (ℓ * u) • ρ
        rw [map_smul, hRight]
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul]; change (-μ) ^ m • (E u - P u - μ • u) = _
      rw [hEu, hPu, sub_self, zero_sub, smul_neg, smul_smul, pow_succ', neg_mul, neg_smul, mul_comm]
  ext Z
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp (hCompl.sup_eq_top ▸ Submodule.mem_top : Z ∈ _)
  change (u + w) ∈ T.genEigenspace μ k ↔ (u + w) ∈ W ⊓ E.genEigenspace μ k
  rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker, Submodule.mem_inf,
    Module.End.mem_genEigenspace_nat, LinearMap.mem_ker]
  obtain ⟨hTw, hEwW⟩ :=
    sub_leftRightFixedPointProj_pow_eq_of_mem_subdominant A hSimple hLeft hRight hPair μ k hw
  rw [map_add, hTU k hu, hTw]
  refine ⟨fun hsum => ?_, fun ⟨huwW, hE0⟩ => ?_⟩
  · have hu0 : u = 0 := (smul_eq_zero.mp ((Submodule.disjoint_def.mp hCompl.disjoint) _
      (U₁.smul_mem _ hu) (eq_neg_of_add_eq_zero_left hsum ▸ W.neg_mem hEwW))).resolve_left
      (pow_ne_zero _ (neg_ne_zero.mpr hμ0))
    subst hu0; exact ⟨by simpa only [
      zero_add] using hw, by simpa only [zero_add, smul_zero] using hsum⟩
  · have hu0 := (Submodule.disjoint_def.mp hCompl.disjoint) _ hu (by simpa using W.sub_mem huwW hw)
    subst hu0; simpa only [smul_zero, zero_add] using hE0

/-- Every nonzero eigenvalue `μ` of `E - P` is a subleading eigenvalue of `E` with `‖μ‖ < 1`,
and its generalized-eigenspace stabilization index on `E - P` equals that directly on `E`.
Source: arXiv:2011.12127, Section II.B.3, lines 433–440. -/
theorem hasEigenvalue_and_maxGenEigenspaceIndex_sub_leftRightFixedPointProj (A : MPSTensor d D)
    (hSimple : Module.finrank ℂ (Module.End.maxGenEigenspace (Kraus.mapLM A) 1) = 1)
    (hDom : ∀ μ : ℂ, Module.End.HasEigenvalue (Kraus.mapLM A) μ → μ = 1 ∨ ‖μ‖ < 1)
    {ℓ ρ : Matrix (Fin D) (Fin D) ℂ} (hLeft : Kraus.mapLM (fun i => (A i)ᴴ) ℓ = ℓ)
    (hRight : Kraus.mapLM A ρ = ρ) (hPair : Matrix.trace (ℓ * ρ) = 1) {μ : ℂ} (hμ0 : μ ≠ 0)
    (hEig : Module.End.HasEigenvalue (Kraus.mapLM A - leftRightFixedPointProj ℓ ρ) μ) :
    Module.End.HasEigenvalue (Kraus.mapLM A) μ ∧ ‖μ‖ < 1 ∧
      Module.End.maxGenEigenspaceIndex (Kraus.mapLM A - leftRightFixedPointProj ℓ ρ) μ =
        Module.End.maxGenEigenspaceIndex (Kraus.mapLM A) μ := by
  let E : EndMat D := Kraus.mapLM A; let T : EndMat D := E - leftRightFixedPointProj ℓ ρ
  have hT1 := sub_leftRightFixedPointProj_genEigenspace_eq A hSimple hLeft hRight hPair hμ0 1
  have hμ_ne_one : μ ≠ 1 := fun h1 => hEig <| by
    subst h1; change T.genEigenspace 1 (1 : ℕ) = ⊥; rw [hT1, eq_bot_iff]
    exact fun Z ⟨hZW, hZ1⟩ => (Submodule.disjoint_def.mp
      (isCompl_maxGenEigenspace_one_subdominant E).disjoint) _
      (E.maxGenEigenspace_eq 1 ▸
        E.genEigenspace_le_genEigenspace_maxUnifEigenspaceIndex 1 (1 : ℕ) hZ1) hZW
  have hEμ : E.HasEigenvalue μ := fun hbot => hEig <| by
    change T.genEigenspace μ (1 : ℕ) = ⊥; rw [hT1, show E.genEigenspace μ (1 : ℕ) = ⊥ from hbot]
    exact inf_bot_eq _
  have hEq (k : ℕ) : T.genEigenspace μ k = E.genEigenspace μ k := by
    rw [sub_leftRightFixedPointProj_genEigenspace_eq A hSimple hLeft hRight hPair hμ0 k,
      inf_eq_right]
    exact le_trans (E.maxGenEigenspace_eq μ ▸
        E.genEigenspace_le_genEigenspace_maxUnifEigenspaceIndex μ k)
      (le_iSup (fun ν : {ν : ℂ // ν ≠ 1} => E.maxGenEigenspace ν.val) ⟨μ, hμ_ne_one⟩)
  exact ⟨hEμ, (hDom μ hEμ).resolve_left hμ_ne_one,
    congrArg monotonicSequenceLimitIndex (OrderHom.ext _ _ (funext hEq))⟩

/-- Under a unique algebraically simple dominant eigenvalue `1`, the complementary transfer
map `Kraus.mapLM A - leftRightFixedPointProj ℓ ρ` has spectral radius strictly below `1`.
Source: arXiv:2011.12127, Section II.B.3, lines 433–440. -/
theorem spectralRadius_sub_leftRightFixedPointProj_lt_one (A : MPSTensor d D)
    (hSimple : Module.finrank ℂ (Module.End.maxGenEigenspace (Kraus.mapLM A) 1) = 1)
    (hDom : ∀ μ : ℂ, Module.End.HasEigenvalue (Kraus.mapLM A) μ → μ = 1 ∨ ‖μ‖ < 1)
    {ℓ ρ : Matrix (Fin D) (Fin D) ℂ} (hLeft : Kraus.mapLM (fun i => (A i)ᴴ) ℓ = ℓ)
    (hRight : Kraus.mapLM A ρ = ρ) (hPair : Matrix.trace (ℓ * ρ) = 1) :
    spectralRadius ℂ ((Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ))
      (Kraus.mapLM A - leftRightFixedPointProj ℓ ρ)) < 1 := by
  have : Nontrivial (CMat D) := ⟨⟨ρ, 0, fun h => by simp [h] at hPair⟩⟩
  refine spectralRadius_lt_one_of_eigenvalues_lt_one _ fun μ hμ =>
    if hμ0 : μ = 0 then by simp [hμ0] else
      (hasEigenvalue_and_maxGenEigenspaceIndex_sub_leftRightFixedPointProj
        A hSimple hDom hLeft hRight hPair hμ0 hμ).2.1

/-- Under a unique algebraically simple dominant eigenvalue `1`, every finite-support
physical connected correlator admits an exact all-separation binomial expansion directly
over subleading eigenvalues of `Kraus.mapLM A`, with cutoffs `maxGenEigenspaceIndex E μ`.
Source: arXiv:2011.12127, Section II.B.3, lines 433–440. -/
theorem physicalLeftRightConnectedCorrelator_exists_binomial_expansion_of_simple_dominant
    (A : MPSTensor d D)
    (hSimple : Module.finrank ℂ (Module.End.maxGenEigenspace (Kraus.mapLM A) 1) = 1)
    (hDom : ∀ μ : ℂ, Module.End.HasEigenvalue (Kraus.mapLM A) μ → μ = 1 ∨ ‖μ‖ < 1)
    {ℓ ρ : Matrix (Fin D) (Fin D) ℂ} (hLeft : Kraus.mapLM (fun i => (A i)ᴴ) ℓ = ℓ)
    (hRight : Kraus.mapLM A ρ = ρ) (hPair : Matrix.trace (ℓ * ρ) = 1) (L₁ L₂ : ℕ)
    (X : Matrix (Cfg d L₁) (Cfg d L₁) ℂ) (Y : Matrix (Cfg d L₂) (Cfg d L₂) ℂ) :
    ∃ s : Finset ℂ, ∃ c : ℂ → ℕ → ℂ,
      (∀ μ ∈ s, Module.End.HasEigenvalue (Kraus.mapLM A) μ ∧ ‖μ‖ < 1) ∧
      ∀ n : ℕ, physicalLeftRightConnectedCorrelator A ℓ ρ L₁ L₂ X Y n =
        ∑ μ ∈ s, ∑ j ∈ Finset.range (Module.End.maxGenEigenspaceIndex (Kraus.mapLM A) μ),
          (n.choose j : ℂ) * μ ^ (n - j) * c μ j := by
  classical
  let E : EndMat D := Kraus.mapLM A; let P := leftRightFixedPointProj ℓ ρ
  let T : EndMat D := E - P; let W := subdominantGenSpace E
  let F : CMat D →ₗ[ℂ] ℂ := (Matrix.traceLinearMap (Fin D) ℂ ℂ).comp
    ((LinearMap.mulLeft ℂ ℓ).comp (physicalObservableTransfer A L₁ X))
  let Z := physicalObservableTransfer A L₂ Y ρ - P (physicalObservableTransfer A L₂ Y ρ)
  have hCompl := isCompl_maxGenEigenspace_one_subdominant E
  have hPeq : P = (E.maxGenEigenspace 1).projection W hCompl :=
    leftRightFixedPointProj_eq_spectralProj A hSimple hLeft hRight hPair
  have hZW : Z ∈ subdominantGenSpace E := by
    rw [← (E.maxGenEigenspace 1).ker_projection hCompl, LinearMap.mem_ker, ← hPeq, map_sub]
    simp [P, leftRightFixedPointProj, hPair]
  obtain ⟨v, hv, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hZW
  refine ⟨v.support.image Subtype.val,
    fun μ j => if hμ : μ ≠ 1 then F (((E - μ • 1) ^ j) (v ⟨μ, hμ⟩)) else 0, ?_, fun n => ?_⟩
  · intro μ hμ; obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.mp hμ
    have hEν : E.HasEigenvalue ν.val := E.hasEigenvalue_of_hasGenEigenvalue
      (k := E.maxGenEigenspaceIndex ν.val) fun hbot => (Finsupp.mem_support_iff.mp hν) <| by
        have h := hv ν; rwa [E.maxGenEigenspace_eq, hbot, Submodule.mem_bot] at h
    exact ⟨hEν, (hDom ν.val hEν).resolve_left ν.property⟩
  · rw [physicalLeftRightConnectedCorrelator_eq_sub_leftRightFixedPointProj_pow
      A ℓ ρ hLeft hRight hPair]
    change F ((T ^ n) Z) = _
    rw [← hsum, map_finsuppSum, map_finsuppSum, Finsupp.sum,
      Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
    refine Finset.sum_congr rfl fun ν _ => ?_
    have hTpow : (T ^ n) (v ν) = (E ^ n) (v ν) := by
      simpa only [zero_smul, sub_zero] using
        (sub_leftRightFixedPointProj_pow_eq_of_mem_subdominant A hSimple hLeft hRight hPair 0 n
          (le_iSup (fun μ : {μ : ℂ // μ ≠ 1} => E.maxGenEigenspace μ.val) ν (hv ν))).1
    rw [hTpow, transfer_pairing_pow_binomial E F (by
        have h := hv ν; rwa [E.maxGenEigenspace_eq, Module.End.mem_genEigenspace_nat] at h)]
    exact Finset.sum_congr rfl fun j _ => by simp only [dite_eq_left_of_eq_true
      (eq_true ν.property)]

/-- Under a unique algebraically simple dominant eigenvalue `1`, every finite-support
physical connected correlator is an exact finite sum of polynomial-weighted nonzero
subleading exponentials plus a finite zero-eigenvalue transient vanishing for
`n ≥ maxGenEigenspaceIndex E 0` (and hence `n ≥ D ^ 2`).
Source: arXiv:2011.12127, Section II.B.3, lines 433–440. -/
theorem physicalLeftRightConnectedCorrelator_exists_jordan_expansion_of_simple_dominant
    (A : MPSTensor d D)
    (hSimple : Module.finrank ℂ (Module.End.maxGenEigenspace (Kraus.mapLM A) 1) = 1)
    (hDom : ∀ μ : ℂ, Module.End.HasEigenvalue (Kraus.mapLM A) μ → μ = 1 ∨ ‖μ‖ < 1)
    {ℓ ρ : Matrix (Fin D) (Fin D) ℂ} (hLeft : Kraus.mapLM (fun i => (A i)ᴴ) ℓ = ℓ)
    (hRight : Kraus.mapLM A ρ = ρ) (hPair : Matrix.trace (ℓ * ρ) = 1) (L₁ L₂ : ℕ)
    (X : Matrix (Cfg d L₁) (Cfg d L₁) ℂ) (Y : Matrix (Cfg d L₂) (Cfg d L₂) ℂ) :
    ∃ s : Finset ℂ, ∃ p : ℂ → Polynomial ℂ, ∃ t : ℕ → ℂ,
      0 ∉ s ∧ (∀ μ ∈ s, Module.End.HasEigenvalue (Kraus.mapLM A) μ ∧ ‖μ‖ < 1) ∧
      (∀ μ ∈ s, (p μ).degree <
        (Module.End.maxGenEigenspaceIndex (Kraus.mapLM A) μ : WithBot ℕ)) ∧
      (∀ n : ℕ, Module.End.maxGenEigenspaceIndex (Kraus.mapLM A) 0 ≤ n → t n = 0) ∧
      (∀ n : ℕ, D ^ 2 ≤ n → t n = 0) ∧
      ∀ n : ℕ, physicalLeftRightConnectedCorrelator A ℓ ρ L₁ L₂ X Y n =
        t n + ∑ μ ∈ s, (p μ).eval (n : ℂ) * μ ^ n := by
  classical
  let E : EndMat D := Kraus.mapLM A
  obtain ⟨s, c, hs, hsum⟩ :=
    physicalLeftRightConnectedCorrelator_exists_binomial_expansion_of_simple_dominant
      A hSimple hDom hLeft hRight hPair L₁ L₂ X Y
  obtain ⟨p, t, hdeg, ht0, hpoly⟩ :=
    correlation_binomial_to_polynomial s c (fun μ => E.maxGenEigenspaceIndex μ)
  exact ⟨s.erase 0, p, t, Finset.notMem_erase _ _,
    fun μ hμ => hs μ (Finset.mem_of_mem_erase hμ), hdeg, ht0,
    fun n hn => ht0 n (le_trans (by
      simpa [Module.finrank_matrix, pow_two] using E.maxUnifEigenspaceIndex_le_finrank 0) hn),
    fun n => (hsum n).trans (hpoly n)⟩

/-- For any normalized left–right fixed pair `(ℓ, ρ)` and any rate strictly above
`spectralRadius (E - P)`, every finite-support physical connected correlator decays
geometrically at all separations `n : ℕ`.
Source: arXiv:2011.12127, Section II.B.3, lines 433–440. -/
theorem exists_physicalLeftRightConnectedCorrelator_le_geometric (A : MPSTensor d D)
    {ℓ ρ : Matrix (Fin D) (Fin D) ℂ} (hLeft : Kraus.mapLM (fun i => (A i)ᴴ) ℓ = ℓ)
    (hRight : Kraus.mapLM A ρ = ρ) (hPair : Matrix.trace (ℓ * ρ) = 1) (L₁ L₂ : ℕ)
    (X : Matrix (Cfg d L₁) (Cfg d L₁) ℂ) (Y : Matrix (Cfg d L₂) (Cfg d L₂) ℂ) (rate : ℝ≥0)
    (hRate : spectralRadius ℂ ((Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ))
      (Kraus.mapLM A - leftRightFixedPointProj ℓ ρ)) < (rate : ℝ≥0∞)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      ‖physicalLeftRightConnectedCorrelator A ℓ ρ L₁ L₂ X Y n‖ ≤ C * (rate : ℝ) ^ n := by
  let T : EndMat D := Kraus.mapLM A - leftRightFixedPointProj ℓ ρ
  obtain ⟨C, hC, hpow⟩ := geometric_apply_bound_of_spectralRadius_lt
    ((Module.End.toContinuousLinearMap (CMat D)) T) rate hRate
  let φ : CMat D →L[ℂ] ℂ := ((Matrix.traceLinearMap (Fin D) ℂ ℂ).comp
    ((LinearMap.mulLeft ℂ ℓ).comp (physicalObservableTransfer A L₁ X))).toContinuousLinearMap
  let Z := physicalObservableTransfer A L₂ Y ρ -
    leftRightFixedPointProj ℓ ρ (physicalObservableTransfer A L₂ Y ρ)
  obtain ⟨M, hM, hφ⟩ := φ.bound; refine ⟨M * C * ‖Z‖ + 1, by positivity, fun n => ?_⟩
  rw [physicalLeftRightConnectedCorrelator_eq_sub_leftRightFixedPointProj_pow
    A ℓ ρ hLeft hRight hPair]
  have hp : ‖(T ^ n) Z‖ ≤ C * (rate : ℝ) ^ n * ‖Z‖ := by
    have h := hpow n Z; rw [← map_pow] at h; exact h
  refine ((hφ ((T ^ n) Z)).trans (mul_le_mul_of_nonneg_left hp hM.le)).trans ?_
  linarith only [pow_nonneg rate.coe_nonneg n]

/-- Under a unique algebraically simple dominant eigenvalue `1`, there exists a normalized
left–right fixed pair `(ℓ, ρ)` whose complementary spectral radius is strictly below `1`,
and every rate strictly above that spectral radius bounds all finite-support physical
connected correlators exponentially at all separations.
Source: arXiv:2011.12127, Section II.B.3, lines 433–440. -/
theorem exists_physicalLeftRightCorrelation_decay_of_simple_dominant (A : MPSTensor d D)
    (hSimple : Module.finrank ℂ (Module.End.maxGenEigenspace (Kraus.mapLM A) 1) = 1)
    (hDom : ∀ μ : ℂ, Module.End.HasEigenvalue (Kraus.mapLM A) μ → μ = 1 ∨ ‖μ‖ < 1) :
    ∃ ℓ ρ : Matrix (Fin D) (Fin D) ℂ,
      let r₀ := spectralRadius ℂ ((Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ))
        (Kraus.mapLM A - leftRightFixedPointProj ℓ ρ))
      Kraus.mapLM (fun i => (A i)ᴴ) ℓ = ℓ ∧ Kraus.mapLM A ρ = ρ ∧
      Matrix.trace (ℓ * ρ) = 1 ∧ r₀ < 1 ∧
      (∃ rate : ℝ≥0, 0 < rate ∧ rate < 1 ∧ r₀ < (rate : ℝ≥0∞)) ∧
      ∀ rate : ℝ≥0, r₀ < (rate : ℝ≥0∞) →
        ∀ (L₁ L₂ : ℕ) (X : Matrix (Cfg d L₁) (Cfg d L₁) ℂ) (Y : Matrix (Cfg d L₂) (Cfg d L₂) ℂ),
          ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
            ‖physicalLeftRightConnectedCorrelator A ℓ ρ L₁ L₂ X Y n‖ ≤ C * (rate : ℝ) ^ n := by
  obtain ⟨ℓ, ρ, hLeft, hRight, hPair, -⟩ :=
    exists_unique_leftRightFixedPair_of_simple_dominant A hSimple
  have hGap := spectralRadius_sub_leftRightFixedPointProj_lt_one A hSimple hDom hLeft hRight hPair
  obtain ⟨rate, hRate, hRate1⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hGap
  exact ⟨ℓ, ρ, hLeft, hRight, hPair, hGap,
    ⟨rate, ENNReal.coe_pos.mp (lt_of_le_of_lt bot_le hRate), by exact_mod_cast hRate1, hRate⟩,
    fun r hr L₁ L₂ X Y =>
      exists_physicalLeftRightConnectedCorrelator_le_geometric A hLeft hRight hPair L₁ L₂ X Y r hr⟩

end SimpleDominantCorrelationExpansion

section JordanBlockCorrelatorCounterexample

/-- A pair of labels in `Fin 3` as a label in `Fin 9`. -/
abbrev pairEquiv3 : Fin 3 × Fin 3 ≃ Fin 9 := finProdFinEquiv

/-- The strictly positive 3×3 bistochastic matrix `(1/16) !![9,5,2; 3,7,6; 4,4,8]`.
Source: `docs/paper-gaps/cpgsv21_correlator_diagonalizable_expansion.tex`, Section 2. -/
noncomputable def jordanCounterexampleMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  ((16 : ℝ)⁻¹) • !![9, 5, 2; 3, 7, 6; 4, 4, 8]

/-- The 9-letter, bond-dimension-3 MPS tensor with Kraus operators `√(P a b) |a⟩⟨b|`.
Source: `docs/paper-gaps/cpgsv21_correlator_diagonalizable_expansion.tex`, Section 2. -/
noncomputable def jordanCounterexampleTensor : MPSTensor 9 3 := fun k =>
  let ab := pairEquiv3.symm k
  ((Real.sqrt (jordanCounterexampleMatrix ab.1 ab.2) : ℝ) : ℂ) • Matrix.single ab.1 ab.2 (1 : ℂ)

/-- The left vector of the Jordan block of the example. -/
def jordanVecU : Fin 3 → ℂ := ![1, -1, 0]

/-- The right vector of the Jordan block of the example. -/
def jordanVecV : Fin 3 → ℂ := ![1, 1, -2]

/-- The Hermitian one-site observable `X_{(a,b),(a,b)} = u_b` with `u = (1, -1, 0)`.
Source: `docs/paper-gaps/cpgsv21_correlator_diagonalizable_expansion.tex`, Section 2. -/
def jordanCounterexampleObsX : Matrix (Cfg 9 1) (Cfg 9 1) ℂ :=
  Matrix.diagonal fun σ => jordanVecU (pairEquiv3.symm (σ 0)).2

/-- The Hermitian one-site observable `Y_{(a,b),(a,b)} = v_a` with `v = (1, 1, -2)`.
Source: `docs/paper-gaps/cpgsv21_correlator_diagonalizable_expansion.tex`, Section 2. -/
def jordanCounterexampleObsY : Matrix (Cfg 9 1) (Cfg 9 1) ℂ :=
  Matrix.diagonal fun σ => jordanVecV (pairEquiv3.symm (σ 0)).1

private noncomputable def jordanMatC : CMat 3 := jordanCounterexampleMatrix.map Complex.ofReal

private lemma jordanMat_pos (a b : Fin 3) : 0 < jordanCounterexampleMatrix a b := by
  fin_cases a <;> fin_cases b <;> simp [jordanCounterexampleMatrix]

private lemma jordanSqrt_sq (a b : Fin 3) :
    ((Real.sqrt (jordanCounterexampleMatrix a b) : ℝ) : ℂ) *
      ((Real.sqrt (jordanCounterexampleMatrix a b) : ℝ) : ℂ) = jordanMatC a b := by
  simpa [jordanMatC] using congrArg Complex.ofReal (Real.mul_self_sqrt (jordanMat_pos a b).le)

private lemma jordanMatC_mulVec_u : jordanMatC *ᵥ jordanVecU = (4 : ℂ)⁻¹ • jordanVecU := by
  ext a; fin_cases a <;> simp only [Matrix.mulVec, dotProduct, jordanMatC,
    jordanCounterexampleMatrix, Matrix.smul_of, Matrix.smul_cons, smul_eq_mul, Matrix.smul_empty,
    Fin.zero_eta, Fin.isValue, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_fin_one, Matrix.cons_val_zero, jordanVecU, Fin.sum_univ_three,
    Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat, mul_one, Matrix.cons_val_one,
    mul_neg, Matrix.cons_val, mul_zero, add_zero, Pi.smul_apply, Fin.mk_one, Fin.reduceFinMk,
    add_neg_cancel] <;> norm_num

private lemma jordanMatC_mulVec_v :
    jordanMatC *ᵥ jordanVecV = (4 : ℂ)⁻¹ • jordanVecV + (3 / 8 : ℂ) • jordanVecU := by
  ext a; fin_cases a <;> simp only [Matrix.mulVec, dotProduct, jordanMatC,
    jordanCounterexampleMatrix, Matrix.smul_of, Matrix.smul_cons, smul_eq_mul, Matrix.smul_empty,
    Fin.zero_eta, Fin.isValue, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_fin_one, Matrix.cons_val_zero, jordanVecV, Fin.sum_univ_three,
    Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat, mul_one, Matrix.cons_val_one,
    Matrix.cons_val, mul_neg, jordanVecU, mul_zero, Pi.add_apply, Fin.mk_one, Fin.reduceFinMk,
    add_zero] <;> norm_num

private lemma jordanCounterexample_obsTransfer_diagonal (d : Fin 3 × Fin 3 → ℂ) (Z : CMat 3) :
    physicalObservableTransfer jordanCounterexampleTensor 1
        (Matrix.diagonal fun σ => d (pairEquiv3.symm (σ 0))) Z =
      Matrix.diagonal fun a => ∑ b : Fin 3, d (a, b) * jordanMatC a b * Z b b := by
  rw [physicalObservableTransfer_apply]
  let e : Fin 3 × Fin 3 ≃ (Fin 1 → Fin 9) := pairEquiv3.trans (Equiv.funUnique (Fin 1) (Fin 9)).symm
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hdiag (a b : Fin 3) :
      (∑ τ, (Matrix.diagonal fun σ => d (pairEquiv3.symm (σ 0))) τ (e (a, b)) •
        (Kraus.evalWord jordanCounterexampleTensor (List.ofFn (e (a, b))) * Z *
          (Kraus.evalWord jordanCounterexampleTensor (List.ofFn τ))ᴴ)) =
      (d (a, b) * jordanMatC a b * Z b b) • Matrix.single a a (1 : ℂ) := by
    rw [Finset.sum_eq_single (e (a, b)) (fun _ _ hτ => by simp [Matrix.diagonal_apply_ne _ hτ])
      (fun h => absurd (Finset.mem_univ _) h),
      show e (a, b) = fun _ => pairEquiv3 (a, b) from funext fun x => by fin_cases x; rfl]
    simp only [Matrix.diagonal_apply_eq, Equiv.symm_apply_apply, List.ofFn_succ, Fin.isValue,
      List.ofFn_zero, Kraus.evalWord, jordanCounterexampleTensor, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_single, star_one, Complex.star_def,
      Complex.conj_ofReal, Matrix.single_mul_mul_single, smul_smul, mul_one, one_mul]
    rw [show Matrix.single a a (Z b b) = Z b b • Matrix.single a a (1 : ℂ) by simp, smul_smul]
    congr 1; rw [← jordanSqrt_sq a b]
  simp_rw [hdiag]; ext i j
  fin_cases i <;> fin_cases j <;> simp only [Matrix.single, Matrix.smul_of, Fin.sum_univ_three,
    Fin.isValue, Matrix.of_add_of, Fin.zero_eta, Matrix.sum_apply, Matrix.of_apply, Pi.add_apply,
    Pi.smul_apply, and_self, smul_eq_mul, mul_ite, mul_one, mul_zero, ↓reduceIte, one_ne_zero,
    add_zero, Fin.reduceEq, Matrix.diagonal_apply_eq, Fin.mk_one, zero_ne_one, and_false, and_true,
    ne_eq, not_false_eq_true, Matrix.diagonal_apply_ne, Fin.reduceFinMk, zero_add]

private lemma jordanCounterexample_transferMap_apply (Z : CMat 3) :
    Kraus.mapLM jordanCounterexampleTensor Z = Matrix.diagonal (jordanMatC *ᵥ Z.diag) := by
  have h := jordanCounterexample_obsTransfer_diagonal (fun _ => (1 : ℂ)) Z
  rw [show (Matrix.diagonal fun _ : Cfg 9 1 => (1 : ℂ)) = 1 from Matrix.diagonal_one,
    physicalObservableTransfer_one, pow_one] at h
  rw [h]; congr 1; ext a; simp [Matrix.mulVec, dotProduct]

/-- The 3×3 counterexample tensor is one-site injective, left-canonical, unital, normal,
and positivity improving in one step, and both observables are Hermitian.
Source: `docs/paper-gaps/cpgsv21_correlator_diagonalizable_expansion.tex`, Section 2. -/
theorem jordanCounterexampleTensor_isInjective_and_isNormalTensor :
    Kraus.IsInjective jordanCounterexampleTensor ∧ IsLeftCanonical jordanCounterexampleTensor ∧
      Kraus.mapLM jordanCounterexampleTensor 1 = 1 ∧
      IsNormalTensor jordanCounterexampleTensor ∧
      (∀ Z : Matrix (Fin 3) (Fin 3) ℂ, Z.PosSemidef → Z ≠ 0 →
        (Kraus.mapLM jordanCounterexampleTensor Z).PosDef) ∧
      jordanCounterexampleObsX.IsHermitian ∧ jordanCounterexampleObsY.IsHermitian := by
  have hInj : Kraus.IsInjective jordanCounterexampleTensor := by
    rw [Kraus.IsInjective, Submodule.eq_top_iff_forall_basis_mem (Matrix.stdBasis ℂ _ _)]
    rintro ⟨a, b⟩; rw [Matrix.stdBasis_eq_single]
    have hne : ((Real.sqrt (jordanCounterexampleMatrix a b) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (jordanMat_pos a b)).ne'
    simpa [jordanCounterexampleTensor, hne] using
      (Submodule.span ℂ (Set.range jordanCounterexampleTensor)).smul_mem
        (((Real.sqrt (jordanCounterexampleMatrix a b) : ℝ) : ℂ)⁻¹)
        (Submodule.subset_span ⟨pairEquiv3 (a, b), rfl⟩)
  have hLC : IsLeftCanonical jordanCounterexampleTensor := by
    change ∑ k : Fin 9, (jordanCounterexampleTensor k)ᴴ * jordanCounterexampleTensor k = 1
    rw [← Equiv.sum_comp pairEquiv3, Fintype.sum_prod_type]; ext i j
    simp only [jordanCounterexampleTensor, Equiv.symm_apply_apply, Matrix.sum_apply,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_single, star_one, Complex.star_def,
      Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, Matrix.single_mul_single_same,
      smul_smul, jordanSqrt_sq]
    fin_cases i <;> fin_cases j <;>
      simp only [jordanMatC, jordanCounterexampleMatrix, Matrix.smul_of, Matrix.smul_cons,
        smul_eq_mul, Matrix.smul_empty, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_fin_one, Matrix.single, mul_one, Fin.zero_eta, Fin.isValue,
        Matrix.smul_apply, and_self, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, Matrix.cons_val_zero, Fin.sum_univ_three, Complex.ofReal_mul,
        Complex.ofReal_inv, Complex.ofReal_ofNat, Matrix.cons_val_one, Matrix.cons_val,
        Matrix.one_apply_eq, Fin.mk_one, zero_ne_one, and_false, one_ne_zero, and_true, add_zero,
        Fin.reduceEq, Finset.sum_const_zero, ne_eq, not_false_eq_true, Matrix.one_apply_ne,
        Fin.reduceFinMk] <;> norm_num
  have hUnital : Kraus.mapLM jordanCounterexampleTensor 1 = 1 := by
    rw [jordanCounterexample_transferMap_apply]; ext i j
    fin_cases i <;> fin_cases j <;> simp [jordanMatC, jordanCounterexampleMatrix, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three] <;> norm_num
  refine ⟨hInj, hLC, hUnital,
    isNormalTensor_of_isNormal_leftCanonical jordanCounterexampleTensor
      ⟨1, Nat.zero_lt_one, Kraus.isNBlkInjective_one_of_isInjective hInj⟩ hLC,
    fun Z hZ hZ0 => ?_,
    Matrix.isHermitian_diagonal_iff.mpr fun σ => by
      generalize (pairEquiv3.symm (σ 0)).2 = b; fin_cases b <;> simp [jordanVecU, IsSelfAdjoint],
    Matrix.isHermitian_diagonal_iff.mpr fun σ => by
      generalize (pairEquiv3.symm (σ 0)).1 = a; fin_cases a <;> simp [jordanVecV, IsSelfAdjoint]⟩
  rw [jordanCounterexample_transferMap_apply, Matrix.posDef_diagonal_iff]
  have hnn (b : Fin 3) := Complex.nonneg_iff.mp (hZ.diag_nonneg (i := b))
  have ⟨b₀, hb₀⟩ : ∃ b : Fin 3, 0 < (Z b b).re := by
    by_contra h; push Not at h
    exact hZ0 (hZ.trace_eq_zero_iff.mp (Finset.sum_eq_zero fun b _ =>
      Complex.ext (le_antisymm (h b) (hnn b).1) (hnn b).2.symm))
  intro a
  rw [show (jordanMatC *ᵥ Z.diag) a =
      ((∑ b : Fin 3, jordanCounterexampleMatrix a b * (Z b b).re : ℝ) : ℂ) by
    rw [Matrix.mulVec, dotProduct]; push_cast
    exact Finset.sum_congr rfl fun b _ => by
      simp [jordanMatC, ← (Complex.ext rfl (hnn b).2.symm : Z b b = ((Z b b).re : ℂ))],
    Complex.zero_lt_real]
  exact Finset.sum_pos' (fun b _ => mul_nonneg (jordanMat_pos a b).le (hnn b).1)
    ⟨b₀, Finset.mem_univ b₀, mul_pos (jordanMat_pos a b₀) hb₀⟩

/-- The transfer map of `jordanCounterexampleTensor` has algebraically simple dominant
eigenvalue `1`, exact eigenvalue set `{1, 1/4, 0}`, and a size-two Jordan block at `1/4`.
Source: `docs/paper-gaps/cpgsv21_correlator_diagonalizable_expansion.tex`, Section 2. -/
theorem jordanCounterexampleTensor_spectrum :
    let E : Module.End ℂ (Matrix (Fin 3) (Fin 3) ℂ) := Kraus.mapLM jordanCounterexampleTensor
    Module.finrank ℂ (E.maxGenEigenspace 1) = 1 ∧
      (∀ μ : ℂ, E.HasEigenvalue μ ↔ μ = 1 ∨ μ = (4 : ℂ)⁻¹ ∨ μ = 0) ∧
      E.maxGenEigenspaceIndex (4 : ℂ)⁻¹ = 2 := by
  dsimp only; let E : EndMat 3 := Kraus.mapLM jordanCounterexampleTensor
  have hE1 : E 1 = 1 := jordanCounterexampleTensor_isInjective_and_isNormalTensor.2.2.1
  have hEu : E (Matrix.diagonal jordanVecU) = (4 : ℂ)⁻¹ • Matrix.diagonal jordanVecU := by
    rw [jordanCounterexample_transferMap_apply, Matrix.diag_diagonal, jordanMatC_mulVec_u,
      Matrix.diagonal_smul]
  have hEv : (E - (4 : ℂ)⁻¹ • (1 : EndMat 3)) (Matrix.diagonal jordanVecV) =
      (3 / 8 : ℂ) • Matrix.diagonal jordanVecU := by
    rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
      jordanCounterexample_transferMap_apply, Matrix.diag_diagonal, jordanMatC_mulVec_v]
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hmem1 : (1 : CMat 3) ∈ E.maxGenEigenspace 1 :=
    E.eigenspace_le_maxGenEigenspace (by simp [hE1])
  have hmem4 (X : CMat 3) (h : ((E - (4 : ℂ)⁻¹ • (1 : EndMat 3)) ^ 2) X = 0) :
      X ∈ E.genEigenspace (4 : ℂ)⁻¹ (2 : ℕ) := by
    rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker]; exact h
  have hmemU : Matrix.diagonal jordanVecU ∈ E.genEigenspace (4 : ℂ)⁻¹ (2 : ℕ) :=
    hmem4 _ (by rw [pow_two, mul_apply_eq_comp]; simp [hEu])
  have hmemV : Matrix.diagonal jordanVecV ∈ E.genEigenspace (4 : ℂ)⁻¹ (2 : ℕ) :=
    hmem4 _ (by rw [pow_two, mul_apply_eq_comp, hEv, map_smul]; simp [hEu])
  have hdecomp (Z : CMat 3) : ∃ (a : ℂ) (Z4 Z0 : CMat 3), Z = a • 1 + Z4 + Z0 ∧
      Z4 ∈ E.genEigenspace (4 : ℂ)⁻¹ (2 : ℕ) ∧ Z0 ∈ E.maxGenEigenspace 0 := by
    refine ⟨(Z 0 0 + Z 1 1 + Z 2 2) / 3,
      ((Z 0 0 - Z 1 1) / 2) • Matrix.diagonal jordanVecU +
        ((Z 0 0 + Z 1 1 - 2 * Z 2 2) / 6) • Matrix.diagonal jordanVecV,
      Z - Matrix.diagonal Z.diag, ?_, Submodule.add_mem _ (Submodule.smul_mem _ _ hmemU)
        (Submodule.smul_mem _ _ hmemV), E.eigenspace_le_maxGenEigenspace (by
        rw [Module.End.mem_eigenspace_iff, zero_smul, jordanCounterexample_transferMap_apply,
          show (Z - Matrix.diagonal Z.diag).diag = 0 by ext i; simp, Matrix.mulVec_zero]
        ext i j; simp)⟩
    ext i j; by_cases hij : i = j
    · subst hij; fin_cases i <;> simp [jordanVecU, jordanVecV] <;> ring
    · simp [hij]
  have hto4 {X : CMat 3} (hX : X ∈ E.genEigenspace (4 : ℂ)⁻¹ (2 : ℕ)) :
      X ∈ E.maxGenEigenspace (4 : ℂ)⁻¹ :=
    E.maxGenEigenspace_eq _ ▸ E.genEigenspace_le_genEigenspace_maxUnifEigenspaceIndex _ (2 : ℕ) hX
  have hin (s : Set ℂ) {X : CMat 3} {μ : ℂ} (hμ : μ ∈ s) (hX : X ∈ E.maxGenEigenspace μ) :
      X ∈ ⨆ ν ∈ s, E.maxGenEigenspace ν := le_iSup₂ (f := fun ν _ => E.maxGenEigenspace ν) μ hμ hX
  have hkill {μ : ℂ} (s : Set ℂ) {X : CMat 3} (hμs : μ ∉ s) (hX : X ∈ E.maxGenEigenspace μ)
      (hXs : X ∈ ⨆ ν ∈ s, E.maxGenEigenspace ν) : X = 0 :=
    (Submodule.disjoint_def.mp (E.independent_maxGenEigenspace.disjoint_biSup hμs)) _ hX hXs
  have hadd2 {s : Set ℂ} {μ ν : ℂ} {X Y : CMat 3} (hμ : μ ∈ s) (hν : ν ∈ s)
      (hX : X ∈ E.maxGenEigenspace μ) (hY : Y ∈ E.maxGenEigenspace ν) :
      X + Y ∈ ⨆ η ∈ s, E.maxGenEigenspace η := Submodule.add_mem _ (hin s hμ hX) (hin s hν hY)
  have hspan1 : E.maxGenEigenspace 1 = Submodule.span ℂ {(1 : CMat 3)} := by
    refine le_antisymm (fun Z hZ => ?_) ((Submodule.span_singleton_le_iff_mem _ _).mpr hmem1)
    obtain ⟨a, Z4, Z0, hZeq, hZ4, hZ0⟩ := hdecomp Z
    have h0 := hkill {(4 : ℂ)⁻¹, (0 : ℂ)} (by norm_num)
      ((E.maxGenEigenspace 1).sub_mem hZ ((E.maxGenEigenspace 1).smul_mem a hmem1))
      (by rw [hZeq, add_assoc, add_sub_cancel_left]; exact hadd2 (by simp) (by simp) (hto4 hZ4) hZ0)
    rw [sub_eq_zero.mp h0]; exact Submodule.smul_mem _ a (Submodule.subset_span rfl)
  refine ⟨by rw [hspan1, finrank_span_singleton one_ne_zero], fun μ => ⟨?_, ?_⟩, le_antisymm ?_ ?_⟩
  · intro hμ; by_contra hnot; push Not at hnot; obtain ⟨h1, h4, h0⟩ := hnot
    obtain ⟨Z, hZ, hZne⟩ := hμ.exists_hasEigenvector
    obtain ⟨a, Z4, Z0, hZeq, hZ4, hZ0⟩ := hdecomp Z
    exact hZne (hkill {(1 : ℂ), (4 : ℂ)⁻¹, (0 : ℂ)} (by simp [h1, h4, h0])
      (E.eigenspace_le_maxGenEigenspace hZ) (by
        rw [hZeq]; exact Submodule.add_mem _ (hadd2 (by simp) (by simp)
          ((E.maxGenEigenspace 1).smul_mem a hmem1) (hto4 hZ4)) (hin _ (by simp) hZ0)))
  · rintro (rfl | rfl | rfl)
    · exact hasEigenvalue_of_eigenvector_eq E 1 1 (by simpa using hE1) one_ne_zero
    · exact hasEigenvalue_of_eigenvector_eq E (4 : ℂ)⁻¹ (Matrix.diagonal jordanVecU) hEu
        (fun h => by simpa [jordanVecU] using congrFun (congrFun h 0) 0)
    · refine hasEigenvalue_of_eigenvector_eq E 0 (Matrix.single 0 1 (1 : ℂ)) ?_
        (fun h => by simpa [Matrix.single] using congrFun (congrFun h 0) 1)
      rw [jordanCounterexample_transferMap_apply,
        show (Matrix.single (0 : Fin 3) (1 : Fin 3) (1 : ℂ)).diag = 0 by
          ext i; fin_cases i <;> simp [Matrix.single], Matrix.mulVec_zero]; ext i j; simp
  · refine Nat.sInf_le fun m hm => le_antisymm
      ((E.genEigenspace (4 : ℂ)⁻¹).monotone (WithTop.coe_le_coe.mpr hm)) fun Z hZ => ?_
    obtain ⟨a, Z4, Z0, hZeq, hZ4, hZ0⟩ := hdecomp Z
    have h0 := hkill {(1 : ℂ), (0 : ℂ)} (by norm_num)
      ((E.maxGenEigenspace (4 : ℂ)⁻¹).sub_mem (E.maxGenEigenspace_eq _ ▸
        E.genEigenspace_le_genEigenspace_maxUnifEigenspaceIndex _ (m : ℕ) hZ) (hto4 hZ4))
      (by rw [show Z - Z4 = a • 1 + Z0 by rw [hZeq]; abel]
          exact hadd2 (by simp) (by simp) ((E.maxGenEigenspace 1).smul_mem a hmem1) hZ0)
    rw [sub_eq_zero.mp h0]; exact hZ4
  · change 2 ≤ E.maxGenEigenspaceIndex (4 : ℂ)⁻¹; by_contra hlt
    have h1 : Matrix.diagonal jordanVecV ∈ E.genEigenspace (4 : ℂ)⁻¹ (1 : ℕ) :=
      ((E.genEigenspace _).monotone
        (WithTop.coe_le_coe.mpr (by omega : E.maxGenEigenspaceIndex (4 : ℂ)⁻¹ ≤ 1)))
        (E.genEigenspace_le_genEigenspace_maxUnifEigenspaceIndex _ (2 : ℕ) hmemV)
    rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker, pow_one, hEv] at h1
    simpa [jordanVecU] using congrFun (congrFun h1 0) 0

/-- The exact fixed-point infinite-chain connected correlator of the 3×3 Hermitian
counterexample at every separation `n : ℕ` is `n * (4 : ℂ)⁻¹ ^ n`.
Source: `docs/paper-gaps/cpgsv21_correlator_diagonalizable_expansion.tex`, Section 2. -/
theorem jordanCounterexample_correlator_eq (n : ℕ) :
    physicalLeftRightConnectedCorrelator jordanCounterexampleTensor
        1 ((3 : ℂ)⁻¹ • 1) 1 1 jordanCounterexampleObsX jordanCounterexampleObsY n =
      (n : ℂ) * (4 : ℂ)⁻¹ ^ n := by
  have hpowV (k : ℕ) : ((Kraus.mapLM jordanCounterexampleTensor) ^ k)
      (Matrix.diagonal jordanVecV) =
      Matrix.diagonal (((4 : ℂ)⁻¹ ^ k) • (jordanVecV + ((3 / 2 : ℂ) * (k : ℂ)) • jordanVecU)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, jordanCounterexample_transferMap_apply,
        Matrix.diag_diagonal, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
        jordanMatC_mulVec_v, jordanMatC_mulVec_u]; congr 1; ext a
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one, pow_succ']
      ring
  have hYρ : physicalObservableTransfer jordanCounterexampleTensor 1
      jordanCounterexampleObsY ((3 : ℂ)⁻¹ • 1) = (3 : ℂ)⁻¹ • Matrix.diagonal jordanVecV := by
    rw [jordanCounterexampleObsY,
      jordanCounterexample_obsTransfer_diagonal (fun ab => jordanVecV ab.1)]
    ext i j; fin_cases i <;> fin_cases j <;> simp only [jordanVecV, jordanMatC,
      jordanCounterexampleMatrix, Matrix.smul_of, Matrix.smul_cons, smul_eq_mul, Matrix.smul_empty,
      Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
      Matrix.smul_apply, Matrix.one_apply_eq, mul_one, Fin.sum_univ_three, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta,
      Matrix.diagonal_apply_eq, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat,
      one_mul, Fin.mk_one, ne_eq, zero_ne_one, not_false_eq_true, Matrix.diagonal_apply_ne,
      mul_zero, Fin.reduceFinMk, Fin.reduceEq, one_ne_zero, OfNat.ofNat_ne_zero,
      mul_inv_cancel_right₀, neg_mul, mul_neg] <;> norm_num
  have hXtr (Z : CMat 3) : Matrix.trace (physicalObservableTransfer jordanCounterexampleTensor 1
      jordanCounterexampleObsX Z) = jordanVecU ⬝ᵥ Z.diag := by
    rw [jordanCounterexampleObsX,
      jordanCounterexample_obsTransfer_diagonal (fun ab => jordanVecU ab.2), Matrix.trace_diagonal]
    simp only [jordanVecU, jordanMatC, jordanCounterexampleMatrix, Matrix.smul_of, Matrix.smul_cons,
      smul_eq_mul, Matrix.smul_empty, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, one_mul,
      Matrix.cons_val_one, neg_mul, Matrix.cons_val, zero_mul, add_zero, Complex.ofReal_mul,
      Complex.ofReal_inv, Complex.ofReal_ofNat, dotProduct, Matrix.diag_apply]; ring
  rw [physicalLeftRightConnectedCorrelator, Matrix.one_mul, Matrix.one_mul, Matrix.one_mul, hYρ,
    show Matrix.trace ((3 : ℂ)⁻¹ • Matrix.diagonal jordanVecV) = 0 by
      simp [jordanVecV, Fin.sum_univ_three]; norm_num, mul_zero, sub_zero, map_smul, hpowV,
    map_smul, Matrix.trace_smul, hXtr, Matrix.diag_diagonal]
  simp only [dotProduct, jordanVecU, inv_pow, jordanVecV, Matrix.smul_cons, smul_eq_mul, mul_one,
    mul_neg, mul_zero, Matrix.smul_empty, Matrix.add_cons, Matrix.head_cons, Matrix.tail_cons,
    add_zero, Matrix.empty_add_empty, Pi.smul_apply, Fin.sum_univ_three, Fin.isValue,
    Matrix.cons_val_zero, one_mul, Matrix.cons_val_one, neg_mul, Matrix.cons_val, zero_mul,
    neg_zero]; ring

/-- The connected correlator of the 3×3 Hermitian counterexample cannot be written as any
finite linear combination of pure exponentials (in particular, not over transfer eigenvalues),
even for all sufficiently large separations `n ≥ n₀`.
Source: `docs/paper-gaps/cpgsv21_correlator_diagonalizable_expansion.tex`, Section 2. -/
theorem jordanCounterexample_not_pure_exponential_sum (m : ℕ) (c lam : Fin m → ℂ) (n₀ : ℕ) :
    ¬ ∀ n : ℕ, n₀ ≤ n →
      physicalLeftRightConnectedCorrelator jordanCounterexampleTensor
        1 ((3 : ℂ)⁻¹ • 1) 1 1 jordanCounterexampleObsX jordanCounterexampleObsY n =
        ∑ i : Fin m, c i * (lam i) ^ n := by
  classical
  let r : ℂ := (4 : ℂ)⁻¹; have hr : r ≠ 0 := by norm_num [r]
  have hStep : ∀ {s : Finset ℂ} {ν a b : ℂ} {d : ℂ → ℂ} {k₀ : ℕ}, ν ∈ s →
      (∀ n : ℕ, k₀ ≤ n → (a * (n : ℂ) + b) * r ^ n = ∑ μ ∈ s, d μ * μ ^ n) →
      ∀ n : ℕ, k₀ ≤ n → (a * (r - ν) * (n : ℂ) + (a * r + b * (r - ν))) * r ^ n =
        ∑ μ ∈ s.erase ν, (d μ * (μ - ν)) * μ ^ n := fun {s ν a b d k₀} hν heq n hn => by
    rw [show (a * (r - ν) * (n : ℂ) + (a * r + b * (r - ν))) * r ^ n =
        (a * ((n + 1 : ℕ) : ℂ) + b) * r ^ (n + 1) - ν * ((a * (n : ℂ) + b) * r ^ n) by
      simp only [Nat.cast_add, Nat.cast_one, pow_succ']; ring,
      heq (n + 1) (Nat.le_succ_of_le hn), heq n hn,
      ← Finset.add_sum_erase s _ hν, ← Finset.add_sum_erase s _ hν]
    have hrest : (∑ x ∈ s.erase ν, d x * x ^ (n + 1)) - ν * ∑ x ∈ s.erase ν, d x * x ^ n =
        ∑ x ∈ s.erase ν, d x * (x - ν) * x ^ n := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by rw [pow_succ']; ring
    linear_combination
      (by rw [pow_succ']; ring : d ν * ν ^ (n + 1) - ν * (d ν * ν ^ n) = 0) + hrest
  have hAnn : ∀ (t : Finset ℂ) (a b : ℂ) (d : ℂ → ℂ) (k₀ : ℕ), (a ≠ 0 ∨ b ≠ 0) → r ∉ t →
      ¬ ∀ n : ℕ, k₀ ≤ n → (a * (n : ℂ) + b) * r ^ n = ∑ μ ∈ t, d μ * μ ^ n := by
    intro t; induction t using Finset.induction_on with
    | empty =>
      intro a b d k₀ hab _ heq
      have h0' := (mul_eq_zero.mp (by simpa only [Finset.sum_empty] using heq k₀ le_rfl)
        ).resolve_right (pow_ne_zero _ hr)
      have h1' : a * ((k₀ + 1 : ℕ) : ℂ) + b = 0 := (mul_eq_zero.mp
        (by simpa only [Finset.sum_empty] using heq (k₀ + 1) (Nat.le_succ k₀))).resolve_right
        (pow_ne_zero _ hr)
      push_cast at h1'; have ha0 : a = 0 := by linear_combination h1' - h0'
      exact hab.elim (· ha0) (· (by linear_combination h0' - (k₀ : ℂ) * ha0))
    | @insert ν t hνt ih =>
      intro a b d k₀ hab hr_not heq
      have hr_ne : r - ν ≠ 0 := sub_ne_zero.mpr (fun h => hr_not (h ▸ Finset.mem_insert_self ν t))
      have hab' : a * (r - ν) ≠ 0 ∨ a * r + b * (r - ν) ≠ 0 :=
        if ha : a = 0 then
          Or.inr (by simpa [ha] using mul_ne_zero (hab.resolve_left (not_not.mpr ha)) hr_ne)
        else Or.inl (mul_ne_zero ha hr_ne)
      exact ih _ _ _ k₀ hab' (fun h => hr_not (Finset.mem_insert_of_mem h))
        (by simpa [Finset.erase_insert hνt] using hStep (Finset.mem_insert_self ν t) heq)
  intro heq; let s : Finset ℂ := Finset.univ.image lam
  let d : ℂ → ℂ := fun μ => ∑ i ∈ Finset.univ.filter (fun i => lam i = μ), c i
  have heq' : ∀ n : ℕ, n₀ ≤ n → (1 * (n : ℂ) + 0) * r ^ n = ∑ μ ∈ s, d μ * μ ^ n := fun n hn => by
    rw [one_mul, add_zero, ← jordanCounterexample_correlator_eq n, heq n hn,
      ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := s) (g := lam)
        (fun i _ => Finset.mem_image_of_mem lam (Finset.mem_univ i))]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
  by_cases hrs : r ∈ s
  · exact hAnn (s.erase r) 0 r (fun μ => d μ * (μ - r)) n₀ (Or.inr hr) (Finset.notMem_erase r s)
      (by simpa [sub_self, mul_zero, zero_add] using hStep hrs heq')
  · exact hAnn s 1 0 d n₀ (Or.inl one_ne_zero) hrs heq'

/-- The connected correlator of the 3×3 Hermitian counterexample cannot satisfy any uniform
geometric bound `‖C(X, Y; n)‖ ≤ C * (1 / 4) ^ n` at the subleading eigenvalue modulus
`|λ₂| = 1 / 4`, even for all sufficiently large `n ≥ n₀`.
Source: `docs/paper-gaps/cpgsv21_correlator_diagonalizable_expansion.tex`, Section 2. -/
theorem jordanCounterexample_not_subleading_spectral_radius_bound (C : ℝ) (n₀ : ℕ) :
    ¬ ∀ n : ℕ, n₀ ≤ n →
      ‖physicalLeftRightConnectedCorrelator jordanCounterexampleTensor
        1 ((3 : ℂ)⁻¹ • 1) 1 1 jordanCounterexampleObsX jordanCounterexampleObsY n‖ ≤
        C * ((4 : ℝ)⁻¹) ^ n := by
  intro hbound; obtain ⟨n, hn⟩ := exists_nat_gt (max C (n₀ : ℝ))
  have h := hbound n (by exact_mod_cast (le_trans (le_max_right C (n₀ : ℝ)) hn.le))
  rw [jordanCounterexample_correlator_eq n, norm_mul, norm_pow, Complex.norm_natCast,
    norm_inv, Complex.norm_ofNat] at h
  linarith [le_of_mul_le_mul_right h (by positivity : (0 : ℝ) < ((4 : ℝ)⁻¹) ^ n),
    lt_of_le_of_lt (le_max_left C (n₀ : ℝ)) hn]

end JordanBlockCorrelatorCounterexample

end MPSTensor
