/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.Interaction.GappedInteractionPath
public import TNLean.MPS.Symmetry.MPOSymmetry.Anomaly.LSymbolPathInvariance
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import TNLean.MPS.Symmetry.GroundPath.HermitianGroundLineLimit
import TNLean.MPS.Symmetry.GroundPath.ExactGroundPathTransferClass
import TNLean.MPS.Symmetry.GappedPath.ExactMPSPhaseGaugeInvariance
import TNLean.MPS.Symmetry.ContinuousFamily.SupportPeriodicDecomposition
import TNLean.MPS.Symmetry.MPOSymmetry.Anomaly.LSymbolSequenceStability
import QICLean.ManyBody.Hamiltonian.LocalTermTranslates
import QICLean.Analysis.Topology.ContinuousEigenline
import QICLean.Channel.Irreducible.CollatzWielandt
import QICLean.Channel.Peripheral.Projection.JordanBlocks
import QICLean.Spectral.Eigenvalue.EigenspaceMap
import TNLean.Algebra.InstanceShortcuts
import TNLean.MPS.CanonicalForm.Periodic.Overlap.PeriodicRayUnitOverlap
import TNLean.MPS.ParentHamiltonian.Continuity.PeriodicShortGapContinuity
import TNLean.MPS.Symmetry.ContinuousFamily.CompactMinimalClassStability
import TNLean.MPS.Symmetry.ContinuousFamily.StationarySupportedDensityPhaseInvariance
import TNLean.MPS.Symmetry.GroundPath.InjectiveTracePreservingGauge
import TNLean.MPS.Symmetry.MPOSymmetry.Anomaly.LSymbolComputation
import TNLean.MPS.Symmetry.MPOSymmetry.Anomaly.LSymbolSpectralReduction
import TNLean.MPS.Symmetry.MPOSymmetry.Anomaly.MixedTransferSpectrum
import TNLean.MPS.Symmetry.MPOSymmetry.Anomaly.SingleBlockLSymbolGauge
import TNLean.MPS.Tensor.Words.ScaledNormality
import TNLean.MPS.Transfer.Irreducible.PerronGauge
import TNLean.MPS.Transfer.Primitivity.ImpliesStronglyIrreducible
import TNLean.Tactic.MatrixReciprocalSmul
import Mathlib.Data.Nat.Nth
import QICLean.Channel.KrausMap.KrausMap

/-!
# Relative `L`-symbol path invariance along pointwise normal MPO-symmetric ground paths

Along any uniformly gapped MPO-symmetric nearest-neighbour interaction path
`P : MPOSymmetricGappedInteractionPath F h₀ h₁` whose unique least-energy
eigenspace at every parameter `γ ∈ [0, 1]` and every ring length `N ≥ 2` is
spanned by a pointwise normal MPS tensor of bounded positive bond dimension
(with no continuity assumed on the tensors and no ambient tensor family), the
relative action `L`-symbol cohomology class in `H²(G, ℂˣ)` of the normal
endpoint tensors vanishes.

The proof has three ingredients:
1. Zero-padding the pointwise normal representatives into the bond bound gives
   a `GappedMPSGroundLinePath`, so Hastings–Koma exponential clustering yields a
   uniform spectral bound `r < 1` on the nonunit transfer spectrum of every
   unital normal representative.
2. Finite-dimensional ground-line compactness
   (`HermitianGroundLineLimit.eigenvalue_constant_of_continuous_unique_groundLine`)
   propagates `FixesMPV (F.tensor g)` along `[0, 1]` from `γ = 0` without any
   continuity hypothesis on the ground vectors.
3. Closedness of Hermitian ground spaces
   (`HermitianGroundLineLimit.span_eq_of_tendsto_groundSpace`) identifies the
   limiting periodic lines along compact unital subsequences without any
   continuous ambient tensor family.

**Scope restriction (interior exact MPS ground lines):** The path is assumed to
have pointwise normal MPS ground lines of bounded bond dimension along `[0, 1]`,
without assuming continuity of the tensors or length-one nonvanishing. Removing
the interior MPS hypothesis altogether remains open; see
`docs/paper-gaps/fbc25_controlled_z_split_index_class_scope.tex`.

## References

* Schuch–Pérez-García–Cirac, arXiv:1010.3732, Section II.F.2, lines 929–991.
* Garre-Rubio–Lootens–Molnár, arXiv:2203.12563, Section 4, lines 1361–1390.
* Fechisin–Bultinck–Cirac, arXiv:2502.20257, Section `sec:CZ`, line 3970.
-/

@[expose] public section

noncomputable section

open Filter ManyBody MPOTensor MPOTensor.GroupFamily MPSTensor MPTensor ScalarCohomology
open TNLean.MPS.HermitianGroundLineLimit
open scoped BigOperators Matrix ComplexOrder MatrixOrder Topology ScalarCohomology

namespace TNLean.MPS.MPOPointwiseGroundPathClass

/-! ### Pointwise normal MPO-symmetric ground-path structure -/

/-- A pointwise bounded-bond normal MPS realization of the unique ground lines
of an MPO-symmetric gapped interaction path for ring lengths `N ≥ 2`. No
ambient tensor family, no continuity of tensors in `γ`, and no length-one
nonvanishing or ray condition are assumed.
Source context: arXiv:1010.3732, Section II.F.2; arXiv:2502.20257, line 3970. -/
structure MPOPointwiseNormalMPSGroundPath {ι : Type*} {d : ℕ} {χ : ι → ℕ}
    {O : ∀ a : ι, MPOTensor d (χ a)} {h₀ h₁ : MPOTensor.ChainOperator d 2}
    (P : MPOSymmetricGappedPath O h₀ h₁) where
  /-- Common finite upper bound on the pointwise normal bond dimensions. -/
  bondDimension : ℕ
  /-- The bond-dimension bound is positive. -/
  bondDimension_pos : 0 < bondDimension
  /-- At every parameter `γ ∈ [0, 1]`, there exists a normal MPS tensor of
  positive bond dimension at most `bondDimension` whose periodic vectors span
  the unique least-energy eigenspace on every ring of length `N ≥ 2`. -/
  normal_ground_line : ∀ γ ∈ Set.Icc (0 : ℝ) 1,
    ∃ D : ℕ, 0 < D ∧ D ≤ bondDimension ∧ ∃ A : MPSTensor d D,
      Kraus.IsNormal A ∧ IsUniqueGroundLine (P.interaction γ) A

/-! ### Private spectral and gauge lemmas -/

theorem normal_unital_simple_fixed {d D : ℕ} [NeZero D]
    {A : MPSTensor d D} (hA : Kraus.IsNormal A) (hAU : Kraus.IsUnital A) :
    Module.finrank ℂ (Module.End.eigenspace (Kraus.mapLM A) 1) = 1 ∧
      (Kraus.mapLM A).charpoly.rootMultiplicity 1 = 1 := by
  have hdim : Module.finrank ℂ (Module.End.eigenspace (Kraus.mapLM A) 1) = 1 :=
    finrank_eigenspace_eq_one_of_irreducible_positive
      (Kraus.mapLM A) (Kraus.isPositiveMap_mapLM A)
      (Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily A (isIrreducibleFamily_of_isNormal A hA))
      (r := 1) zero_le_one Matrix.PosDef.one
      (by simpa only [Kraus.mapLM_apply, Complex.ofReal_one, one_smul]
        using Kraus.map_one_of_isUnital A hAU)
  exact ⟨hdim, simple_fixedEigenvalue_of_unital_positive _
    (Kraus.isPositiveMap_mapLM _) (Kraus.map_one_of_isUnital _ hAU) hdim⟩

private theorem fixesMPV_of_smul {d D K : ℕ} (M : MPOTensor d K) {A : MPSTensor d D}
    (c : ℂ) (hinv : FixesMPV M A) : FixesMPV M (fun i ↦ c • A i) := by
  intro N hN
  have hmpv : (mpv (fun i ↦ c • A i) : (Fin N → Fin d) → ℂ) = (c ^ N) • mpv A := by
    funext s
    change (Kraus.evalWord (fun i ↦ c • A i) (List.ofFn s)).trace =
      c ^ N * (Kraus.evalWord A (List.ofFn s)).trace
    rw [Kraus.evalWord_smul, List.length_ofFn, Matrix.trace_smul, smul_eq_mul]
  rw [hmpv, Matrix.mulVec_smul, hinv N hN]

private theorem exists_actionData_lSymbol_eq_of_smul {G : Type} [Group G] {d D : ℕ}
    {F : GroupFamily G (Fin d)} (fd : FusionData F)
    {A : MPSTensor d D} (hA : Kraus.IsNormal A) (hD : 0 < D)
    (hinv : ∀ g, FixesMPV (F.tensor g) A) (ad : ActionData F A)
    {c : ℂ} (hc : c ≠ 0) :
    ∃ ad' : ActionData F (fun i ↦ c • A i), ∀ g h : G,
      PermutationCochains.twoCochainEquiv.symm (ad'.lSymbol fd) () g h =
        PermutationCochains.twoCochainEquiv.symm (ad.lSymbol fd) () g h := by
  let A' : MPSTensor d D := fun i ↦ c • A i
  have hA' : Kraus.IsNormal A' := (isNormal_smul_iff hc A).2 hA
  have hinv' : ∀ g, FixesMPV (F.tensor g) A' := fun g ↦ fixesMPV_of_smul (F.tensor g) c (hinv g)
  have hact_smul : ∀ (K : ℕ) (M : MPOTensor d K) (w : List (Fin d)),
      Kraus.evalWord (actTensor M A') w = c ^ w.length • Kraus.evalWord (actTensor M A) w := by
    intro K M w
    have hact_letter : actTensor M A' = fun i ↦ c • actTensor M A i := by
      funext i; ext p q
      simp only [actTensor_apply, A', Matrix.submatrix_apply, Matrix.sum_apply,
        Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]
    rw [hact_letter, Kraus.evalWord_smul]
  let ad' : ActionData F A' :=
    { V := ad.V
      W := ad.W
      isReduction := fun g ↦ by
        refine MPTensor.IsReduction.iff_forall_evalWord.mpr fun w ↦ ?_
        have hAw : Kraus.evalWord A' w = c ^ w.length • Kraus.evalWord A w := by
          simpa only [A', ← Pi.smul_def] using Kraus.evalWord_smul c A w
        rw [hact_smul _ (F.tensor g) w, hAw, Matrix.mul_smul, Matrix.smul_mul,
          (ad.isReduction g).evalWord w] }
  refine ⟨ad', fun g h ↦ Units.ext ?_⟩
  symm
  apply ActionData.eq_lSymbol_of_isDressedProportional fd ad' hA' hD hinv' g h
  obtain ⟨N₀, hN₀⟩ := ad.isDressedProportional_lSymbol (fd := fd) hA hinv () g h
  refine ⟨N₀, fun w hw ↦ ?_⟩
  have hactV : ad'.actV g h = ad.actV g h := rfl
  have hfuseV : ad'.fuseV fd g h = ad.fuseV fd g h := rfl
  rw [hactV, hfuseV, hact_smul _ (mulTensor (F.tensor g) (F.tensor h)) w,
    Matrix.mul_smul, Matrix.mul_smul, smul_comm, hN₀ w hw]

private theorem exists_unital_normal_representative
    {G : Type} [Group G] {d D : ℕ} [NeZero D]
    {F : GroupFamily G (Fin d)} (fd : FusionData F)
    (A : MPSTensor d D) (hA : Kraus.IsNormal A)
    (hinv : ∀ g, FixesMPV (F.tensor g) A) (ad : ActionData F A) :
    ∃ (B : MPSTensor d D) (bd : ActionData F B),
      Kraus.IsNormal B ∧ Kraus.IsUnital B ∧ SamePositiveMpvRay A B ∧
      (∀ g, FixesMPV (F.tensor g) B) ∧ ∀ g h : G,
        PermutationCochains.twoCochainEquiv.symm (bd.lSymbol fd) () g h =
          PermutationCochains.twoCochainEquiv.symm (ad.lSymbol fd) () g h := by
  have hIrr : Kraus.IsIrreducibleFamily A := isIrreducibleFamily_of_isNormal A hA
  have hLetter : ∃ i, A i ≠ 0 := by
    by_contra! hZero
    obtain ⟨L, hL, hInj⟩ : ∃ L, 0 < L ∧ Kraus.IsNBlkInjective A L := by
      obtain ⟨N₀, hN₀⟩ :=
        Filter.eventually_atTop.mp ((Kraus.isNormal_iff_eventually_isNBlkInjective A).mp hA)
      exact ⟨N₀ + 1, Nat.succ_pos N₀, hN₀ (N₀ + 1) (Nat.le_succ N₀)⟩
    have h1 : (1 : Matrix (Fin D) (Fin D) ℂ) ∈
        Submodule.span ℂ (Set.range (Kraus.evalWord A ∘ List.ofFn : (Fin L → Fin d) → _)) := by
      rw [show Submodule.span ℂ (Set.range (Kraus.evalWord A ∘ List.ofFn : (Fin L → Fin d) → _)) = ⊤
        from hInj]
      trivial
    have hrange_zero : Set.range (Kraus.evalWord A ∘ List.ofFn : (Fin L → Fin d) → _) ⊆ {0} := by
      rintro _ ⟨s, rfl⟩
      simp only [Set.mem_singleton_iff, Function.comp_apply]
      obtain ⟨k, hk⟩ : ∃ k, L = k + 1 := Nat.exists_eq_succ_of_ne_zero hL.ne'
      subst hk
      simp [List.ofFn_succ, Kraus.evalWord_cons, hZero]
    have hbot : Submodule.span ℂ (Set.range (Kraus.evalWord A ∘ List.ofFn : (Fin L → Fin d) → _)) =
        ⊥ := by
      rw [eq_bot_iff, Submodule.span_le]
      exact hrange_zero.trans (by simp)
    rw [hbot, Submodule.mem_bot] at h1
    exact one_ne_zero h1
  obtain ⟨B, r, _, _, hr, _, hBU, hGauge⟩ := exists_unital_data_of_irreducible A hIrr hLetter
  let c : ℂ := ((Real.sqrt r)⁻¹ : ℝ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr hr).ne')
  let A' : MPSTensor d D := fun i ↦ c • A i
  have hA' : Kraus.IsNormal A' := (isNormal_smul_iff hc A).2 hA
  have hB : Kraus.IsNormal B := isNormal_of_gaugeEquiv hA' hGauge
  have hRay : SamePositiveMpvRay A B := samePositiveMpvRay_of_smul_gaugeEquiv c hc hGauge
  obtain ⟨ad', had'⟩ := exists_actionData_lSymbol_eq_of_smul fd hA (NeZero.pos D) hinv ad hc
  obtain ⟨X, hX⟩ := hGauge
  have hGP : GaugePhaseEquiv A' B :=
    ⟨X, 1, by simp, fun i ↦ by
      simpa only [A', c, one_smul, Matrix.mul_smul, Matrix.smul_mul] using hX i⟩
  have hinv' : ∀ g, FixesMPV (F.tensor g) A' := fun g ↦ fixesMPV_of_smul (F.tensor g) c (hinv g)
  have hinvB : ∀ g, FixesMPV (F.tensor g) B := fun g ↦
    TNLean.MPS.LSymbolSpectralReduction.fixesMPV_of_gaugePhaseEquiv (F.tensor g) hGP (hinv' g)
  obtain ⟨bd, hbd⟩ :=
    TNLean.MPS.LSymbolSpectralReduction.exists_actionData_lSymbol_eq_of_gaugePhaseEquiv
      hA' (NeZero.pos D) hinv' hGP fd ad'
  refine ⟨B, bd, hB, hBU, hRay, hinvB, fun g h ↦ (hbd g h).trans (had' g h)⟩

private theorem relative_lSymbol_isMulCoboundary₂_of_eventual_span_unital_normal
    {G : Type} [Group G] {d D₀ D₁ : ℕ} [NeZero D₀] [NeZero D₁]
    {F : GroupFamily G (Fin d)} (hF : F.IsNormalRepresentation) (fd : FusionData F)
    {A₀ : MPSTensor d D₀} {A₁ : MPSTensor d D₁}
    (hA₀ : Kraus.IsNormal A₀) (hA₁ : Kraus.IsNormal A₁)
    (hA₀U : Kraus.IsUnital A₀) (hA₁U : Kraus.IsUnital A₁)
    (hSpan : ∀ᶠ N in atTop, Submodule.span ℂ {(mpv A₀ : (Fin N → Fin d) → ℂ)} =
      Submodule.span ℂ {(mpv A₁ : (Fin N → Fin d) → ℂ)})
    (hinv₀ : ∀ g, FixesMPV (F.tensor g) A₀) (hinv₁ : ∀ g, FixesMPV (F.tensor g) A₁)
    (ad₀ : ActionData F A₀) (ad₁ : ActionData F A₁)
    (q : ℝ) (hq : 0 ≤ q) (hqOne : q < 1)
    (hSpec₀ : ∀ z ∈ spectrum ℂ (Kraus.mapLM A₀), z ≠ 1 → ‖z‖ ≤ q)
    (hSpec₁ : ∀ z ∈ spectrum ℂ (Kraus.mapLM A₁), z ≠ 1 → ‖z‖ ≤ q) :
    groupCohomology.IsMulCoboundary₂
      ((fun p : G × G ↦
          PermutationCochains.twoCochainEquiv.symm (ad₀.lSymbol fd) () p.1 p.2) /
        (fun p : G × G ↦
          PermutationCochains.twoCochainEquiv.symm (ad₁.lSymbol fd) () p.1 p.2)) := by
  have hDim₀ := (normal_unital_simple_fixed hA₀ hA₀U).1
  have hDim₁ := (normal_unital_simple_fixed hA₁ hA₁U).1
  have hNorm₀ := norm_mpvState_tendsto_one_of_transfer_spectrum A₀ hA₀U hDim₀ q hq hqOne hSpec₀
  have hNorm₁ := norm_mpvState_tendsto_one_of_transfer_spectrum A₁ hA₁U hDim₁ q hq hqOne hSpec₁
  have hBound : ∀ᶠ N in atTop, ‖mpvState A₀ N‖ ≤ (2 : ℝ) :=
    ((tendsto_order.mp hNorm₀).2 2 (by norm_num)).mono fun _ h ↦ h.le
  have hOverlap := norm_mpvOverlap_tendsto_one_of_eventual_span_eq A₀ A₁ hSpan hNorm₀ hNorm₁
  obtain ⟨τ₀, hτ₀, _, hτ₀fix⟩ := exists_faithful_adjoint_density_of_isNormal_unital hA₀ hA₀U
  obtain ⟨τ₁, hτ₁, hτ₁tr, hτ₁fix⟩ := exists_faithful_adjoint_density_of_isNormal_unital hA₁ hA₁U
  have hSupp1 : (1 : Matrix (Fin D₁) (Fin D₁) ℂ) * (1 : Matrix (Fin D₁) (Fin D₁) ℂ)ᴴ =
      hτ₁.posSemidef.supportProj := by
    rw [Matrix.conjTranspose_one, Matrix.mul_one, hτ₁.supportProj_eq_one]
  obtain ⟨_, hDE, hGauge⟩ := exists_dim_eq_gaugePhase_of_unital_stationary_support_overlap
    A₀ A₁ A₁ (isIrreducibleFamily_of_isNormal A₀ hA₀)
    τ₀ hτ₀ hτ₀fix hA₁U hDim₁ τ₁ hτ₁.posSemidef hτ₁fix hτ₁tr
    (1 : Matrix (Fin D₁) (Fin D₁) ℂ) (by simp [Matrix.IsIsometry]) hSupp1
    (fun i ↦ by simp) q hq hqOne hSpec₁ 2 hBound hOverlap
  subst hDE
  have hGP : GaugePhaseEquiv A₀ A₁ := by simpa using hGauge
  obtain ⟨ad₁', had₁'⟩ :=
    TNLean.MPS.LSymbolSpectralReduction.exists_actionData_lSymbol_eq_of_gaugePhaseEquiv
      hA₀ (NeZero.pos D₀) hinv₀ hGP fd ad₀
  have hcob := ActionData.relative_lSymbol_isMulCoboundary₂_div hF hA₁ hA₁
    (NeZero.pos D₀) (NeZero.pos D₀) hinv₁ hinv₁ fd fd ad₁ ad₁' ad₁ ad₁
  have hEq :
      ((fun p : G × G ↦
          PermutationCochains.twoCochainEquiv.symm (ad₁'.lSymbol fd) () p.1 p.2 /
            PermutationCochains.twoCochainEquiv.symm (ad₁.lSymbol fd) () p.1 p.2) /
        (fun p : G × G ↦
          PermutationCochains.twoCochainEquiv.symm (ad₁.lSymbol fd) () p.1 p.2 /
            PermutationCochains.twoCochainEquiv.symm (ad₁.lSymbol fd) () p.1 p.2)) =
      ((fun p : G × G ↦ PermutationCochains.twoCochainEquiv.symm (ad₀.lSymbol fd) () p.1 p.2) /
        (fun p : G × G ↦
          PermutationCochains.twoCochainEquiv.symm (ad₁.lSymbol fd) () p.1 p.2)) := by
    funext p
    simp only [Pi.div_apply, had₁' p.1 p.2, div_self', div_one]
  rwa [hEq] at hcob

/-! ### Uniform transfer bound and invariance propagation -/

section FrobeniusTransferLimit

open scoped Matrix.Norms.Frobenius

private theorem transfer_limit_eigenspace_and_spectrum {d k : ℕ} [NeZero k]
    (B : ℕ → MPSTensor d k) (b : MPSTensor d k)
    (hB : Tendsto B atTop (𝓝 b))
    (hBnorm : ∀ n, Kraus.IsNormal (B n)) (hBU : ∀ n, Kraus.IsUnital (B n))
    (q : ℝ) (hqOne : q < 1)
    (hSpecB : ∀ n, ∀ z ∈ spectrum ℂ (Kraus.mapLM (B n)), z ≠ 1 → ‖z‖ ≤ q) :
    Module.finrank ℂ (Module.End.eigenspace (Kraus.mapLM b) 1) = 1 ∧
      ∀ z ∈ spectrum ℂ (Kraus.mapLM b), z ≠ 1 → ‖z‖ ≤ q := by
  let f : ℕ → Matrix (Fin k) (Fin k) ℂ →L[ℂ] Matrix (Fin k) (Fin k) ℂ :=
    fun n ↦ (Kraus.mapLM (B n)).toContinuousLinearMap
  let f₀ : Matrix (Fin k) (Fin k) ℂ →L[ℂ] Matrix (Fin k) (Fin k) ℂ :=
    (Kraus.mapLM b).toContinuousLinearMap
  have hcont : Continuous (fun A : MPSTensor d k ↦
      (Kraus.mapLM A).toContinuousLinearMap) := by
    refine continuous_clm_apply.mpr fun X ↦ ?_
    change Continuous (fun A : MPSTensor d k ↦ ∑ i : Fin d, A i * X * (A i)ᴴ)
    fun_prop
  have hf : Tendsto f atTop (𝓝 f₀) := hcont.continuousAt.tendsto.comp hB
  have hFix : ∀ n, f n 1 = 1 := fun n ↦ Kraus.map_one_of_isUnital _ (hBU n)
  have hSimple : ∀ n, (f n : Module.End ℂ (Matrix (Fin k) (Fin k) ℂ)).charpoly.rootMultiplicity
      1 = 1 := fun n ↦ (normal_unital_simple_fixed (hBnorm n) (hBU n)).2
  have hDim : Module.finrank ℂ (Module.End.eigenspace (Kraus.mapLM b) 1) = 1 := by
    have hEq := ContinuousLinearMap.eigenspace_one_limit_eq_span_of_uniform_spectrum_bound
      f f₀ hf (1 : Matrix (Fin k) (Fin k) ℂ) one_ne_zero hFix hSimple q hqOne hSpecB
    change Module.End.eigenspace (Kraus.mapLM b) 1 =
      Submodule.span ℂ {(1 : Matrix (Fin k) (Fin k) ℂ)} at hEq
    rw [hEq]
    exact finrank_span_singleton one_ne_zero
  have hSpecb := ContinuousLinearMap.spectrum_limit_norm_le_of_uniform_nontrivial_bound
    f f₀ hf 1 one_ne_zero hFix hSimple q hSpecB
  exact ⟨hDim, hSpecb⟩

end FrobeniusTransferLimit

section TransferBoundL2

open scoped Matrix.Norms.L2Operator

/-- The uniform physical Hamiltonian gap along an `MPOPointwiseNormalMPSGroundPath` yields a
single bound `r < 1` on the nonunit transfer spectrum of every unital normal tensor spanning its
ground lines for `N ≥ 2`. -/
theorem MPOPointwiseNormalMPSGroundPath.exists_uniform_unital_normal_transfer_bound
    {ι : Type*} {d : ℕ} {χ : ι → ℕ}
    {O : ∀ a : ι, MPOTensor d (χ a)} {h₀ h₁ : MPOTensor.ChainOperator d 2}
    {P : MPOSymmetricGappedPath O h₀ h₁} (Q : MPOPointwiseNormalMPSGroundPath P) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ D : ℕ, 0 < D →
      ∀ A : MPSTensor d D, Kraus.IsNormal A → Kraus.IsUnital A →
      IsUniqueGroundLine (P.interaction γ) A →
      ∀ z ∈ spectrum ℂ (Kraus.mapLM A), z ≠ 1 → ‖z‖ ≤ r :=
  P.toGappedInteractionPath.exists_uniform_unital_normal_transfer_bound Q.bondDimension
    fun γ hγ ↦ by
      obtain ⟨D, _, hBound, A, _, hAGL⟩ := Q.normal_ground_line γ hγ
      exact ⟨D, hBound, A, hAGL⟩

end TransferBoundL2

/-- If the initial endpoint ground-line representative `A₀` of an `MPOPointwiseNormalMPSGroundPath`
is fixed by the MPO symmetry family `O`, then every ground-line representative at every parameter
`t ∈ [0, 1]` is fixed by `O` at all positive ring lengths, with no continuity assumed on the
ground vectors. -/
theorem MPOPointwiseNormalMPSGroundPath.fixesMPV_of_zero
    {ι : Type*} {d D₀ : ℕ} {χ : ι → ℕ}
    {O : ∀ a : ι, MPOTensor d (χ a)} {h₀ h₁ : MPOTensor.ChainOperator d 2}
    {P : MPOSymmetricGappedPath O h₀ h₁} (Q : MPOPointwiseNormalMPSGroundPath P)
    {A₀ : MPSTensor d D₀} (hEnd₀ : IsUniqueGroundLine h₀ A₀)
    (hinv₀ : ∀ a, FixesMPV (O a) A₀)
    (t : unitInterval) {D : ℕ} {A : MPSTensor d D}
    (hGLt : IsUniqueGroundLine (P.interaction t) A) (a : ι) :
    FixesMPV (O a) A := by
  classical
  apply TNLean.MPS.MixedTransferSpectrum.fixesMPV_of_forall_ge_two (O a) A
  intro N hN
  let : NeZero N := ⟨by omega⟩
  let W : MPOTensor.ChainOperator d N := mpo (O a) N
  let Hpath : unitInterval → Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ :=
    fun s ↦ (Interaction.translationInvariant N (P.interaction s)).hamiltonian
  have hHcont : Continuous Hpath :=
    (Interaction.continuous_hamiltonian_translationInvariant 2 N).comp P.continuous.domRestrict
  have hHerm : ∀ s, (Hpath s).IsHermitian := fun s ↦
    Interaction.isHermitian_hamiltonian
      (Interaction.isHermitian_translationInvariant_term (P.hermitian s s.property))
  choose Dγ _ _ Aγ _ hAγGL using fun s : unitInterval ↦ Q.normal_ground_line s s.property
  choose E hEmem hEmin hline using fun s : unitInterval ↦ hAγGL s N hN
  let v : unitInterval → EuclideanSpace ℂ (Fin N → Fin d) :=
    fun s ↦ (WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)).symm (mpv (Aγ s))
  obtain ⟨lam, _, hlam⟩ := eigenvalue_constant_of_continuous_unique_groundLine
    Hpath hHcont hHerm E hEmem hEmin v hline W (fun s ↦ P.symmetric s s.property a N hN)
  have hSpan0 : Submodule.span ℂ {(mpv A₀ : (Fin N → Fin d) → ℂ)} =
      Submodule.span ℂ {(mpv (Aγ 0) : (Fin N → Fin d) → ℂ)} := by
    have hEnd₀' : IsUniqueGroundLine (P.interaction 0) A₀ := by
      simpa only [show (0 : unitInterval).val = 0 from rfl, P.interaction_zero] using hEnd₀
    exact hEnd₀'.span_mpv_eq hN (hAγGL 0)
  have hW0_Aγ : W *ᵥ (mpv (Aγ 0) : (Fin N → Fin d) → ℂ) = mpv (Aγ 0) := by
    have hA0 : Matrix.toLin' W (mpv A₀ : (Fin N → Fin d) → ℂ) = (1 : ℂ) • mpv A₀ := by
      simpa only [one_smul, Matrix.toLin'_apply', Matrix.mulVecLin_apply] using hinv₀ a N (by omega)
    simpa only [one_smul, Matrix.toLin'_apply', Matrix.mulVecLin_apply] using
      LinearMap.map_eq_smul_of_span_singleton_eq (Matrix.toLin' W)
        (mpv A₀) (mpv (Aγ 0)) 1 hSpan0 hA0
  have hv0ne : v 0 ≠ 0 := by
    have hne := (hAγGL 0).mpv_ne_zero hN
    intro hz
    have h0 := congrArg (WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)) hz
    simp only [v, map_zero, LinearEquiv.apply_symm_apply] at h0
    exact hne h0
  have hv0_fix : Matrix.toEuclideanLin W (v 0) = v 0 := by
    apply (WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)).injective
    exact hW0_Aγ
  have hlam1 : lam = 1 := by
    apply smul_left_injective ℂ hv0ne
    dsimp only
    rw [← hlam 0, hv0_fix, one_smul]
  have hWt_Aγ : Matrix.toLin' W (mpv (Aγ t) : (Fin N → Fin d) → ℂ) = (1 : ℂ) • mpv (Aγ t) := by
    have hvt := hlam t
    rw [hlam1, one_smul] at hvt
    have h' : W *ᵥ (mpv (Aγ t) : (Fin N → Fin d) → ℂ) = mpv (Aγ t) :=
      congrArg (WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)) hvt
    simpa only [one_smul, Matrix.toLin'_apply', Matrix.mulVecLin_apply] using h'
  have hSpant : Submodule.span ℂ {(mpv (Aγ t) : (Fin N → Fin d) → ℂ)} =
      Submodule.span ℂ {(mpv A : (Fin N → Fin d) → ℂ)} :=
    (hAγGL t).span_mpv_eq hN hGLt
  simpa only [one_smul, Matrix.toLin'_apply', Matrix.mulVecLin_apply] using
    LinearMap.map_eq_smul_of_span_singleton_eq (Matrix.toLin' W)
      (mpv (Aγ t)) (mpv A) 1 hSpant hWt_Aγ

section PointwiseMPOTheorems

open scoped Matrix.Norms.Frobenius

private theorem exists_reindexed_pointwise_mpo_tensor {G : Type} [Group G] {d D E : ℕ}
    {F : GroupFamily G (Fin d)} (fd : FusionData F)
    (hDim : D = E) (A : MPSTensor d D) (hA : Kraus.IsNormal A) (hAU : Kraus.IsUnital A)
    (q : ℝ) (hSpec : ∀ z ∈ spectrum ℂ (Kraus.mapLM A), z ≠ 1 → ‖z‖ ≤ q)
    (hinv : ∀ g, FixesMPV (F.tensor g) A) (ad : ActionData F A) :
    ∃ (B : MPSTensor d E) (bd : ActionData F B),
      Kraus.IsNormal B ∧ Kraus.IsUnital B ∧
      (∀ N : ℕ, 2 ≤ N → Submodule.span ℂ {(mpv B : (Fin N → Fin d) → ℂ)} =
        Submodule.span ℂ {(mpv A : (Fin N → Fin d) → ℂ)}) ∧
      (∀ z ∈ spectrum ℂ (Kraus.mapLM B), z ≠ 1 → ‖z‖ ≤ q) ∧
      (∀ g, FixesMPV (F.tensor g) B) ∧
      (fun p : G × G ↦ PermutationCochains.twoCochainEquiv.symm (bd.lSymbol fd) () p.1 p.2) =
        (fun p : G × G ↦ PermutationCochains.twoCochainEquiv.symm (ad.lSymbol fd) () p.1 p.2) := by
  subst hDim
  exact ⟨A, ad, hA, hAU, fun _ _ ↦ rfl, hSpec, hinv, rfl⟩

/-- If tensors spanning the ground lines at parameters `u n → t₀` converge to `b`, then the
periodic vector of `b` spans the ground line at `t₀` at every large length where it is nonzero. -/
private theorem eventually_span_mpv_eq_of_tendsto_groundLine {ι : Type*} {d k D : ℕ} {χ : ι → ℕ}
    {O : ∀ a : ι, MPOTensor d (χ a)} {h₀ h₁ : MPOTensor.ChainOperator d 2}
    (P : MPOSymmetricGappedPath O h₀ h₁) {u : ℕ → unitInterval} {t₀ : unitInterval}
    (hu : Tendsto u atTop (𝓝 t₀)) {C : ℕ → MPSTensor d k} {b : MPSTensor d k}
    (hConv : Tendsto C atTop (𝓝 b)) (hC : ∀ n, IsUniqueGroundLine (P.interaction (u n)) (C n))
    {A : MPSTensor d D} (hA : IsUniqueGroundLine (P.interaction t₀) A)
    (hbnz : ∀ᶠ N in atTop, (mpv b : (Fin N → Fin d) → ℂ) ≠ 0) :
    ∀ᶠ N in atTop, Submodule.span ℂ {(mpv A : (Fin N → Fin d) → ℂ)} =
      Submodule.span ℂ {(mpv b : (Fin N → Fin d) → ℂ)} := by
  filter_upwards [hbnz, eventually_ge_atTop 2] with N hbN hN
  let : NeZero N := ⟨by omega⟩
  have hHtend : Tendsto (fun n ↦
      (Interaction.translationInvariant N (P.interaction (u n))).hamiltonian)
      atTop (𝓝 (Interaction.translationInvariant N (P.interaction t₀)).hamiltonian) :=
    ((Interaction.continuous_hamiltonian_translationInvariant 2 N).comp
      P.continuous.domRestrict).continuousAt.tendsto.comp hu
  have hMpvTend : Tendsto (fun n ↦
      (WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)).symm (mpv (C n)))
      atTop (𝓝 ((WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)).symm (mpv b))) :=
    (continuous_mpvES_family (id : MPSTensor d k → MPSTensor d k)
      continuous_id N).continuousAt.tendsto.comp hConv
  choose En hEnMem hEnMin hEnLine using fun n ↦ hC n N hN
  obtain ⟨E₀, hE₀Mem, hE₀Min, hE₀Line⟩ := hA N hN
  have hbESne : (WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)).symm (mpv b) ≠ 0 := by
    intro hz
    have h0 := congrArg (WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)) hz
    simp only [map_zero, LinearEquiv.apply_symm_apply] at h0
    exact hbN h0
  have hSpanES := span_eq_of_tendsto_groundSpace hHtend
    (fun n ↦ Interaction.isHermitian_hamiltonian
      (Interaction.isHermitian_translationInvariant_term (P.hermitian _ (u n).property)))
    (Interaction.isHermitian_hamiltonian
      (Interaction.isHermitian_translationInvariant_term (P.hermitian _ t₀.property)))
    hEnMin hE₀Mem hE₀Min hMpvTend hbESne
    (fun n ↦ by rw [hEnLine n]; exact Submodule.mem_span_singleton_self _) hE₀Line
  have hmap := congrArg
    (Submodule.map (WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)).toLinearMap) hSpanES
  simpa only [Submodule.map_span, Set.image_singleton, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply] using hmap

/-- **Path invariance of relative action `L`-symbols along an `MPOPointwiseNormalMPSGroundPath`:**
without any continuous ambient tensor family or length-one hypothesis, if a finite-group normal
MPO representation `F` commutes with every finite-ring Hamiltonian of a gapped nearest-neighbour
interaction path admitting pointwise bounded-bond normal MPS ground lines for `N ≥ 2`, and the
initial normal endpoint `A₀` is `F`-invariant, then the final normal endpoint `A₁` is
automatically `F`-invariant and their relative action `L`-symbol is a two-coboundary.
Source context: arXiv:1010.3732, Section II.F.2; arXiv:2203.12563, Section 4;
arXiv:2502.20257, Section `sec:CZ`, line 3970. -/
theorem MPOPointwiseNormalMPSGroundPath.relative_lSymbol_endpoints_isMulCoboundary₂
    {G : Type} [Group G] [Finite G] {d D₀ D₁ : ℕ} [NeZero D₀] [NeZero D₁]
    {F : GroupFamily G (Fin d)} (hF : F.IsNormalRepresentation) (fd : FusionData F)
    {h₀ h₁ : MPOTensor.ChainOperator d 2}
    {P : MPOSymmetricGappedPath F.tensor h₀ h₁} (Q : MPOPointwiseNormalMPSGroundPath P)
    {A₀ : MPSTensor d D₀} {A₁ : MPSTensor d D₁}
    (hA₀ : Kraus.IsNormal A₀) (hA₁ : Kraus.IsNormal A₁)
    (hEnd₀ : IsUniqueGroundLine h₀ A₀) (hEnd₁ : IsUniqueGroundLine h₁ A₁)
    (hinv₀ : ∀ g, FixesMPV (F.tensor g) A₀)
    (ad₀ : ActionData F A₀) (ad₁ : ActionData F A₁) :
    groupCohomology.IsMulCoboundary₂
      ((fun p : G × G ↦
          PermutationCochains.twoCochainEquiv.symm (ad₀.lSymbol fd) () p.1 p.2) /
        (fun p : G × G ↦
          PermutationCochains.twoCochainEquiv.symm (ad₁.lSymbol fd) () p.1 p.2)) := by
  classical
  obtain ⟨r, hr, hrOne, hTransfer⟩ := Q.exists_uniform_unital_normal_transfer_bound
  have hPointData : ∀ t : unitInterval, ∃ D : ℕ, 0 < D ∧ D ≤ Q.bondDimension ∧
      ∃ (B : MPSTensor d D) (bd : ActionData F B),
        Kraus.IsNormal B ∧ Kraus.IsUnital B ∧ IsUniqueGroundLine (P.interaction t) B ∧
        (∀ g, FixesMPV (F.tensor g) B) := by
    intro t
    obtain ⟨D, hD, hBound, A, hA, hAGL⟩ := Q.normal_ground_line t t.property
    let : NeZero D := ⟨hD.ne'⟩
    have hinvA : ∀ g, FixesMPV (F.tensor g) A := Q.fixesMPV_of_zero hEnd₀ hinv₀ t hAGL
    obtain ⟨adA⟩ := GroupFamily.nonempty_actionData hA hD hinvA
    obtain ⟨B, bd, hB, hBU, hAB, hinvB, _⟩ := exists_unital_normal_representative fd A hA hinvA adA
    exact ⟨D, hD, hBound, B, bd, hB, hBU, hAGL.of_samePositiveMpvRay hAB, hinvB⟩
  choose D hD hBound B bd hBnorm hBU hBGL hBinv using hPointData
  let ω : unitInterval → ScalarCocycle G :=
    fun t p ↦ PermutationCochains.twoCochainEquiv.symm ((bd t).lSymbol fd) () p.1 p.2
  have hLocal : ∀ t₀ : unitInterval, ∀ᶠ t in 𝓝 t₀,
      groupCohomology.IsMulCoboundary₂ (ω t / ω t₀) := by
    intro t₀
    by_contra hNot
    obtain ⟨x, hx, hBad⟩ := exists_seq_forall_of_frequently
      (show ∃ᶠ t in 𝓝 t₀, ¬ groupCohomology.IsMulCoboundary₂ (ω t / ω t₀) from
        not_eventually.mp hNot)
    let dim : ℕ → Fin (Q.bondDimension + 1) :=
      fun n ↦ ⟨D (x n), Nat.lt_succ_of_le (hBound (x n))⟩
    obtain ⟨⟨k, hkBound⟩, hInfinite⟩ := Finite.exists_infinite_fiber dim
    have hInfinite' : {n | dim n = ⟨k, hkBound⟩}.Infinite := Set.infinite_coe_iff.mp hInfinite
    let φ : ℕ → ℕ := Nat.nth (fun n ↦ dim n = ⟨k, hkBound⟩)
    have hφ : StrictMono φ := Nat.nth_strictMono hInfinite'
    let s := x ∘ φ
    have hs : Tendsto s atTop (𝓝 t₀) := hx.comp hφ.tendsto_atTop
    have hDim : ∀ n, D (s n) = k := fun n ↦
      congrArg Fin.val (Nat.nth_mem_of_infinite hInfinite' n)
    have hkPos : 0 < k := by rw [← hDim 0]; exact hD (s 0)
    let : NeZero k := ⟨hkPos.ne'⟩
    let : NeZero (D t₀) := ⟨(hD t₀).ne'⟩
    have hReidx : ∀ n, ∃ (C : MPSTensor d k) (cd : ActionData F C),
        Kraus.IsNormal C ∧ Kraus.IsUnital C ∧
        (∀ N : ℕ, 2 ≤ N → Submodule.span ℂ {(mpv C : (Fin N → Fin d) → ℂ)} =
          Submodule.span ℂ {(mpv (B (s n)) : (Fin N → Fin d) → ℂ)}) ∧
        (∀ z ∈ spectrum ℂ (Kraus.mapLM C), z ≠ 1 → ‖z‖ ≤ r) ∧
        (∀ g, FixesMPV (F.tensor g) C) ∧
        (fun p : G × G ↦ PermutationCochains.twoCochainEquiv.symm (cd.lSymbol fd) () p.1 p.2) =
          ω (s n) := fun n ↦
      exists_reindexed_pointwise_mpo_tensor fd (hDim n) (B (s n)) (hBnorm (s n)) (hBU (s n)) r
        (hTransfer (s n) (s n).property (D (s n)) (hD (s n)) (B (s n))
          (hBnorm (s n)) (hBU (s n)) (hBGL (s n)))
        (hBinv (s n)) (bd (s n))
    choose C cd hCnorm hCU hCRay hCSpec hCinv hClSym using hReidx
    choose σ hσ hσTrace hσFix using
      fun n ↦ exists_faithful_adjoint_density_of_isNormal_unital (hCnorm n) (hCU n)
    obtain ⟨b, τ, hbU, hτ, hτFix, ψ, hψ, hConv, hσConv⟩ :=
      exists_subsequence_unital_stationary_limit C σ hCU
        (fun n ↦ ⟨(hσ n).posSemidef, hσTrace n⟩) hσFix
    obtain ⟨hbDim, hbSpec⟩ := transfer_limit_eigenspace_and_spectrum
      (C ∘ ψ) b hConv (fun n ↦ hCnorm (ψ n)) (fun n ↦ hCU (ψ n)) r hrOne (fun n ↦ hCSpec (ψ n))
    obtain ⟨E, Kiso, hKiso, hSupport⟩ :=
      hτ.1.isOrthogonalProjection_supportProj.exists_range_isometry
    let Csupp : MPSTensor d E := fun i ↦ Kisoᴴ * b i * Kiso
    have hAdim := (normal_unital_simple_fixed (hBnorm t₀) (hBU t₀)).1
    have hSpecA := hTransfer t₀ t₀.property (D t₀) (hD t₀) (B t₀) (hBnorm t₀) (hBU t₀) (hBGL t₀)
    have hAnorm := norm_mpvState_tendsto_one_of_transfer_spectrum
      (B t₀) (hBU t₀) hAdim r hr.le hrOne hSpecA
    have hbnorm := norm_mpvState_tendsto_one_of_transfer_spectrum b hbU hbDim r hr.le hrOne hbSpec
    have hbnz : ∀ᶠ N in atTop, (mpv b : (Fin N → Fin d) → ℂ) ≠ 0 := by
      filter_upwards [(tendsto_order.mp hbnorm).1 0 zero_lt_one] with N hN hzero
      have hs0 : mpvState b N = 0 := by
        ext σ0; simp only [mpvState_apply, hzero, Pi.zero_apply, PiLp.zero_apply]
      simp only [hs0, norm_zero, lt_self_iff_false] at hN
    have hSpan := eventually_span_mpv_eq_of_tendsto_groundLine P (hs.comp hψ.tendsto_atTop)
      hConv (fun n ↦ (hBGL (s (ψ n))).of_span_eq
        fun N hN ↦ (hCRay (ψ n) N hN).symm) (hBGL t₀) hbnz
    have hBoundA : ∀ᶠ N in atTop, ‖mpvState (B t₀) N‖ ≤ (2 : ℝ) :=
      ((tendsto_order.mp hAnorm).2 2 (by norm_num)).mono fun _ h ↦ h.le
    have hOverlap := norm_mpvOverlap_tendsto_one_of_eventual_span_eq (B t₀) b hSpan hAnorm hbnorm
    obtain ⟨Λ, hΛ, _, hΛfix⟩ := exists_faithful_adjoint_density_of_isNormal_unital
      (hBnorm t₀) (hBU t₀)
    obtain ⟨_, hDE, hGauge⟩ := exists_dim_eq_gaugePhase_of_unital_stationary_support_overlap
      (B t₀) b Csupp (isIrreducibleFamily_of_isNormal (B t₀) (hBnorm t₀))
      Λ hΛ hΛfix hbU hbDim τ hτ.1 hτFix hτ.2 Kiso hKiso hSupport (fun _ ↦ rfl)
      r hr.le hrOne hbSpec 2 hBoundA hOverlap
    have hGauge' : GaugePhaseEquiv (B t₀) (hDE ▸ Csupp) := by
      subst hDE; simpa using hGauge
    have hGood :=
      LSymbolSequenceStability.eventually_relative_lSymbol_isMulCoboundary₂_of_tendsto_unital
        hF fd (B t₀) (hBnorm t₀) (hBinv t₀) (bd t₀) (C ∘ ψ) b hConv
        (fun n ↦ hCnorm (ψ n)) (fun n ↦ hCU (ψ n))
        (fun n ↦ (normal_unital_simple_fixed (hCnorm (ψ n)) (hCU (ψ n))).2)
        (fun n z hz h1 ↦ lt_of_le_of_lt (hCSpec (ψ n) z hz h1) hrOne)
        (fun n ↦ hCinv (ψ n)) (fun n ↦ cd (ψ n))
        hbU hbDim (fun z hz h1 ↦ lt_of_le_of_lt (hbSpec z hz h1) hrOne)
        (σ ∘ ψ) (fun n ↦ hσ (ψ n)) (fun n ↦ hσTrace (ψ n)) (fun n ↦ hσFix (ψ n))
        τ hτ.1 hτ.2 hτFix hσConv Kiso hKiso hSupport Csupp (fun _ ↦ rfl) hDE hGauge'
    obtain ⟨n, hn⟩ := hGood.exists
    have hCln : (fun p : G × G ↦
        PermutationCochains.twoCochainEquiv.symm ((cd (ψ n)).lSymbol fd) () p.1 p.2 /
          PermutationCochains.twoCochainEquiv.symm ((bd t₀).lSymbol fd) () p.1 p.2) =
        ω (s (ψ n)) / ω t₀ := by
      funext p
      have hp := congrFun (hClSym (ψ n)) p
      simpa only [Pi.div_apply, ω] using congrArg (· / ω t₀ p) hp
    rw [hCln] at hn
    exact hBad (φ (ψ n)) hn
  have hPath : groupCohomology.IsMulCoboundary₂ (ω 0 / ω 1) :=
    TNLean.Algebra.isMulCoboundary₂_div_of_eventually_at_all_points ω hLocal 0 1
  have hEnd₁' : IsUniqueGroundLine (P.interaction 1) A₁ := fun N hN ↦ by
    simpa only [show (1 : unitInterval).val = 1 from rfl, P.interaction_one] using hEnd₁ N hN
  have hinv₁ : ∀ g, FixesMPV (F.tensor g) A₁ := Q.fixesMPV_of_zero hEnd₀ hinv₀ 1 hEnd₁'
  obtain ⟨B₀, bd₀, hB₀norm, hB₀U, hB₀Ray, hB₀inv, hB₀l⟩ :=
    exists_unital_normal_representative fd A₀ hA₀ hinv₀ ad₀
  obtain ⟨B₁, bd₁, hB₁norm, hB₁U, hB₁Ray, hB₁inv, hB₁l⟩ :=
    exists_unital_normal_representative fd A₁ hA₁ hinv₁ ad₁
  let : NeZero (D 0) := ⟨(hD 0).ne'⟩
  let : NeZero (D 1) := ⟨(hD 1).ne'⟩
  have hB₀GL : IsUniqueGroundLine (P.interaction 0) B₀ :=
    (show IsUniqueGroundLine (P.interaction 0) A₀ from by
      simpa only [show (0 : unitInterval).val = 0 from rfl, P.interaction_zero] using hEnd₀
    ).of_samePositiveMpvRay hB₀Ray
  have hB₁GL : IsUniqueGroundLine (P.interaction 1) B₁ := hEnd₁'.of_samePositiveMpvRay hB₁Ray
  have hSpan0 : ∀ᶠ N in atTop, Submodule.span ℂ {(mpv B₀ : (Fin N → Fin d) → ℂ)} =
      Submodule.span ℂ {(mpv (B 0) : (Fin N → Fin d) → ℂ)} := by
    filter_upwards [eventually_ge_atTop 2] with N hN
    exact hB₀GL.span_mpv_eq hN (hBGL 0)
  have hSpan1 : ∀ᶠ N in atTop, Submodule.span ℂ {(mpv (B 1) : (Fin N → Fin d) → ℂ)} =
      Submodule.span ℂ {(mpv B₁ : (Fin N → Fin d) → ℂ)} := by
    filter_upwards [eventually_ge_atTop 2] with N hN
    exact (hBGL 1).span_mpv_eq hN hB₁GL
  have hEndCob₀ : groupCohomology.IsMulCoboundary₂
      ((fun p : G × G ↦ PermutationCochains.twoCochainEquiv.symm (bd₀.lSymbol fd) () p.1 p.2) /
        ω 0) :=
    relative_lSymbol_isMulCoboundary₂_of_eventual_span_unital_normal hF fd
      hB₀norm (hBnorm 0) hB₀U (hBU 0) hSpan0 hB₀inv (hBinv 0) bd₀ (bd 0) r hr.le hrOne
      (hTransfer 0 (by simp) D₀ (NeZero.pos D₀) B₀ hB₀norm hB₀U hB₀GL)
      (hTransfer 0 (by simp) (D 0) (hD 0) (B 0) (hBnorm 0) (hBU 0) (hBGL 0))
  have hEndCob₁ : groupCohomology.IsMulCoboundary₂
      (ω 1 /
        (fun p : G × G ↦ PermutationCochains.twoCochainEquiv.symm (bd₁.lSymbol fd) () p.1 p.2)) :=
    relative_lSymbol_isMulCoboundary₂_of_eventual_span_unital_normal hF fd
      (hBnorm 1) hB₁norm (hBU 1) hB₁U hSpan1 (hBinv 1) hB₁inv (bd 1) bd₁ r hr.le hrOne
      (hTransfer 1 (by simp) (D 1) (hD 1) (B 1) (hBnorm 1) (hBU 1) (hBGL 1))
      (hTransfer 1 (by simp) D₁ (NeZero.pos D₁) B₁ hB₁norm hB₁U hB₁GL)
  rw [funext fun p : G × G ↦ hB₀l p.1 p.2] at hEndCob₀
  rw [funext fun p : G × G ↦ hB₁l p.1 p.2] at hEndCob₁
  exact isMulCoboundary₂_div_trans (isMulCoboundary₂_div_trans hEndCob₀ hPath) hEndCob₁

/-- Cohomological form of
`MPOPointwiseNormalMPSGroundPath.relative_lSymbol_endpoints_isMulCoboundary₂`:
the relative action `L`-symbol cohomology class in `H²(G, ℂˣ)` of the two normal endpoints
vanishes. -/
theorem MPOPointwiseNormalMPSGroundPath.relative_lSymbol_endpoints_H2π_eq_zero
    {G : Type} [Group G] [Finite G] {d D₀ D₁ : ℕ} [NeZero D₀] [NeZero D₁]
    {F : GroupFamily G (Fin d)} (hF : F.IsNormalRepresentation) (fd : FusionData F)
    {h₀ h₁ : MPOTensor.ChainOperator d 2}
    {P : MPOSymmetricGappedPath F.tensor h₀ h₁} (Q : MPOPointwiseNormalMPSGroundPath P)
    {A₀ : MPSTensor d D₀} {A₁ : MPSTensor d D₁}
    (hA₀ : Kraus.IsNormal A₀) (hA₁ : Kraus.IsNormal A₁)
    (hEnd₀ : IsUniqueGroundLine h₀ A₀) (hEnd₁ : IsUniqueGroundLine h₁ A₁)
    (hinv₀ : ∀ g, FixesMPV (F.tensor g) A₀)
    (ad₀ : ActionData F A₀) (ad₁ : ActionData F A₁) :
    groupCohomology.H2π (Rep.ofMulDistribMulAction G ℂˣ)
      (groupCohomology.cocyclesOfIsMulCocycle₂
        (ActionData.relative_lSymbol_isMulCocycle₂ hF hA₀ hA₁ (NeZero.pos D₀) (NeZero.pos D₁)
          hinv₀ (Q.fixesMPV_of_zero hEnd₀ hinv₀ 1 fun N hN ↦ by
            simpa only [show (1 : unitInterval).val = 1 from rfl, P.interaction_one]
              using hEnd₁ N hN) fd ad₀ ad₁)) = 0 := by
  have hcob := Q.relative_lSymbol_endpoints_isMulCoboundary₂ hF fd hA₀ hA₁ hEnd₀ hEnd₁ hinv₀ ad₀ ad₁
  have h1 : groupCohomology.IsMulCocycle₂ (1 : ScalarCocycle G) :=
    (isMulCocycle₂_iff (1 : ScalarCocycle G)).2 fun _ _ _ ↦ by simp
  have hzero : groupCohomology.H2π (Rep.ofMulDistribMulAction G ℂˣ)
      (groupCohomology.cocyclesOfIsMulCocycle₂ h1) = 0 := by
    have : groupCohomology.cocyclesOfIsMulCocycle₂ h1 = 0 := by ext p; rfl
    rw [this, map_zero]
  rw [← hzero]
  apply (H2π_eq_iff_isMulCoboundary₂_div _ h1).2
  have hEq :
      (fun p : G × G ↦
        PermutationCochains.twoCochainEquiv.symm (ad₀.lSymbol fd) () p.1 p.2 /
          PermutationCochains.twoCochainEquiv.symm (ad₁.lSymbol fd) () p.1 p.2) / 1 =
      (fun p : G × G ↦ PermutationCochains.twoCochainEquiv.symm (ad₀.lSymbol fd) () p.1 p.2) /
        (fun p : G × G ↦ PermutationCochains.twoCochainEquiv.symm (ad₁.lSymbol fd) () p.1 p.2) := by
    funext p; simp [Pi.div_apply]
  rw [hEq]
  exact hcob

end PointwiseMPOTheorems

end TNLean.MPS.MPOPointwiseGroundPathClass
