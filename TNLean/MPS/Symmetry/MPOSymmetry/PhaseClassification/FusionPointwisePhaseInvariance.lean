/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.Anomaly.MPOPointwiseGroundPathClass
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.GroupMPOEndpointEmbedding
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.MultiBlockPointwisePhaseInvariance

/-!
# Varying-bond pointwise-normal phase invariance for general fusion-category MPO symmetries

Specializes multi-block varying-bond pointwise-normal exact-MPS phase invariance
(`MultiBlockPointwisePhaseInvariance`) to single-block (`s = 1`) ground lines for general finite
fusion-category MPO symmetries with arbitrary fusion multiplicities `Nf a b c : ℕ` and arbitrary
single-block action multiplicities `m a : ℕ`:

1. **General fusion pointwise-normal ground paths:** `FusionPointwiseNormalMPSGroundPath`
   formulates uniformly gapped MPO-symmetric nearest-neighbour paths whose periodic ground lines
   (`N ≥ 2`) are spanned at every `γ ∈ [0, 1]` by normal MPS tensors of uniformly bounded bond
   dimension carrying exact biorthogonal action decompositions (with no unitality assumption on the
   ground-line witnesses, no constancy of bond dimension or action multiplicities, no continuity or
   differentiability of tensors or action maps, and no length-one assumptions).
   `isUniqueGroundLine_iff_isMultiBlockGroundSpace_one` and
   `FusionPointwiseNormalMPSGroundPath.toMultiBlock` lift any `FusionPointwiseNormalMPSGroundPath`
   faithfully to a single-block `MultiBlockFusionPointwiseNormalMPSGroundPath 1 P` by unitalizing
   each interior normal witness via `exists_unital_normal_of_normal`.
2. **Uniform transfer bound and multiplicity invariance:**
   `exists_uniform_unital_normal_transfer_bound`, `mpo_eigenvalue_const`,
   `actionMultiplicity_eq_of_zero`, and `exists_nat_multiplicity_const_of_scalar_eigenvalue` derive
   a uniform non-unit transfer spectral bound `q < 1`, propagate periodic MPO eigenvalues to all
   `γ ∈ [0, 1]` and all `N ≥ 1`, and force constancy of the action multiplicities `m a`.
3. **Unconditional orbit-space path continuity and local-rigidity invariance:**
   `exists_regauged_subsequence_path` delegates directly to
   `MultiBlockFusionPointwiseNormalMPSGroundPath.exists_subseq_perm_regauged_tendsto` at `s = 1`,
   and `exists_continuous_orbit_path`, `singleBlockLSymbolGaugeEquiv_endpoints_of_locallyRigid`,
   and `actionLMatrixGaugeEquiv_endpoints_of_locallyRigid` deduce quotient-orbit continuity and
   exact endpoint `ActionLMatrixGaugeEquiv` under `LocallyRigidSingleBlockLSymbols`.

**Scope restriction (interior exact MPS ground lines and local Ocneanu rigidity):** Necessity
assumes pointwise bounded-bond normal MPS ground lines with exact single-block action
decompositions along `[0, 1]`; exact endpoint `ActionLMatrixGaugeEquiv` additionally assumes local
openness of gauge orbits in a gauge-invariant set containing the realized `L`-symbols (local
Ocneanu rigidity). General fusion-category Ocneanu rigidity and beyond-MPS gapped paths remain
open; see `docs/paper-gaps/glm23_mpo_symmetric_mps_scope.tex`.

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, §5 (`defphase`, lines 1240–1331,
1551); Schuch–Pérez-García–Cirac, `arXiv:1010.3732`, §II.F.2.
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

noncomputable section

open Filter Topology ManyBody MPOTensor MPSTensor MPTensor
open TNLean.MPS.HermitianGroundLineLimit TNLean.MPS.MixedTransferSpectrum
open TNLean.MPS.MPOPointwiseGroundPathClass
open scoped BigOperators Matrix ComplexOrder MatrixOrder Kronecker

namespace MPSTensor.MPOSymmetry

/-! ### General fusion-category pointwise-normal exact-MPS ground paths -/

section FusionGroundPathDefs

/-- A pointwise bounded-bond normal exact-MPS realization of the unique ground lines of an
`MPOSymmetricGappedPath` for ring lengths `N ≥ 2`, with exact biorthogonal single-block
action decompositions at each parameter `γ ∈ [0, 1]`. Neither constancy of the bond dimension or
action multiplicities nor continuity or differentiability of tensors or action maps is assumed.
Source: GLM23, `arXiv:2203.12563v3`, §5 (lines 1269–1273 and 1551); SPC11, §II.F.2. -/
structure FusionPointwiseNormalMPSGroundPath {r d : ℕ} {χ : Fin r → ℕ}
    {O : ∀ a : Fin r, MPOTensor d (χ a)} {h₀ h₁ : MPOTensor.ChainOperator d 2}
    (P : MPOSymmetricGappedPath O h₀ h₁) where
  bondDimension : ℕ
  bondDimension_pos : 0 < bondDimension
  normal_ground_line : ∀ γ ∈ Set.Icc (0 : ℝ) 1,
    ∃ D : ℕ, 0 < D ∧ D ≤ bondDimension ∧
      ∃ (A : MPSTensor d D) (m : Fin r → ℕ)
        (VA : ∀ a, Fin (m a) → Matrix (Fin D) (Fin (χ a * D)) ℂ)
        (WA : ∀ a, Fin (m a) → Matrix (Fin (χ a * D)) (Fin D) ℂ),
        Kraus.IsNormal A ∧ IsUniqueGroundLine (P.interaction γ) A ∧
        (∀ a, IsBiorthogonalDecomposition (actTensor (O a) A) (fun _ : Fin (m a) ↦ A)
          (VA a) (WA a))

/-- Forget the interior action decompositions of a `FusionPointwiseNormalMPSGroundPath` to obtain
an `MPOPointwiseNormalMPSGroundPath`. -/
def FusionPointwiseNormalMPSGroundPath.toPointwise {r d : ℕ} {χ : Fin r → ℕ}
    {O : ∀ a : Fin r, MPOTensor d (χ a)} {h₀ h₁ : MPOTensor.ChainOperator d 2}
    {P : MPOSymmetricGappedPath O h₀ h₁} (Q : FusionPointwiseNormalMPSGroundPath P) :
    MPOPointwiseNormalMPSGroundPath P where
  bondDimension := Q.bondDimension
  bondDimension_pos := Q.bondDimension_pos
  normal_ground_line γ hγ := by
    obtain ⟨D, hD, hB, A, _, _, _, hN, hGL, _⟩ := Q.normal_ground_line γ hγ
    exact ⟨D, hD, hB, A, hN, hGL⟩

/-- A single MPS tensor `A` spans the unique periodic ground line of a nearest-neighbour
interaction `h` (`N ≥ 2`) if and only if the one-block family `fun _ : Fin 1 ↦ A` spans the
multi-block periodic ground space of `h`. -/
theorem isUniqueGroundLine_iff_isMultiBlockGroundSpace_one {d D : ℕ}
    (h : MPOTensor.ChainOperator d 2) (A : MPSTensor d D) :
    IsUniqueGroundLine h A ↔ IsMultiBlockGroundSpace h (fun _ : Fin 1 ↦ A) := by
  have hKer : ∀ (N : ℕ) [NeZero N] (E : ℝ),
      LinearMap.ker (Matrix.toEuclideanLin
        ((Interaction.translationInvariant N h).hamiltonian - (E : ℂ) • 1)) =
      ManyBody.groundSpace (Interaction.translationInvariant N h).hamiltonian E := fun N _ E ↦ by
    ext ψ; rw [LinearMap.mem_ker, ManyBody.mem_groundSpace_iff, map_sub, map_smul,
      LinearMap.sub_apply, LinearMap.smul_apply, Matrix.toLpLin_one, LinearMap.id_apply,
      sub_eq_zero]
  have hRange : ∀ N : ℕ, (MPSTensor.blockPeriodicMpvMapES (fun _ : Fin 1 ↦ A) N).range =
      Submodule.span ℂ
        {(WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)).symm (MPTensor.mpv A)} := fun N ↦ by
    ext ψ; rw [LinearMap.mem_range, Submodule.mem_span_singleton]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨c 0, by rw [← hc]; ext σ; simp [MPSTensor.blockPeriodicMpvMapES_apply]⟩,
      fun ⟨a, ha⟩ ↦ ⟨(WithLp.linearEquiv 2 ℂ (Fin 1 → ℂ)).symm (fun _ ↦ a), by
        rw [← ha]; ext σ; simp [MPSTensor.blockPeriodicMpvMapES_apply]⟩⟩
  exact ⟨fun hGL N hN ↦ by
      have : NeZero N := ⟨by omega⟩; obtain ⟨E, hEm, hEn, hl⟩ := hGL N hN
      exact ⟨E, hEm, hEn, (hKer N E).symm.trans (hl.trans (hRange N).symm)⟩,
    fun hMB N hN ↦ by
      have : NeZero N := ⟨by omega⟩; obtain ⟨E, hEm, hEn, hg⟩ := hMB N hN
      exact ⟨E, hEm, hEn, (hKer N E).trans (hg.trans (hRange N))⟩⟩

end FusionGroundPathDefs

/-! ### Uniform transfer bound and automatic multiplicity invariance -/

section TransferAndMultiplicity

private theorem mpo_mulVec_mpv_of_isBiorthogonal {d D χ m : ℕ} {T : MPOTensor d χ}
    {A : MPSTensor d D} {V : Fin m → Matrix (Fin D) (Fin (χ * D)) ℂ}
    {W : Fin m → Matrix (Fin (χ * D)) (Fin D) ℂ}
    (hAct : IsBiorthogonalDecomposition (actTensor T A) (fun _ : Fin m ↦ A) V W)
    {N : ℕ} (hN : 0 < N) :
    mpo T N *ᵥ (fun s : Fin N → Fin d ↦ mpv A s) = (m : ℂ) • fun s ↦ mpv A s := by
  ext s; rw [congrFun (mpo_mulVec_mpv T A N) s]
  have hne : List.ofFn s ≠ [] := by rw [Ne, List.ofFn_eq_nil_iff]; omega
  simp only [mpv, coeff, hAct.evalWord _ hne, Matrix.trace_sum, Pi.smul_apply, smul_eq_mul]
  calc ∑ μ : Fin m, Matrix.trace (W μ * Kraus.evalWord A (List.ofFn s) * V μ)
      = ∑ μ : Fin m, Matrix.trace (Kraus.evalWord A (List.ofFn s)) :=
        Finset.sum_congr rfl fun μ _ ↦ by
          rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hAct.retract μ, Matrix.one_mul]
    _ = (m : ℂ) * Matrix.trace (Kraus.evalWord A (List.ofFn s)) := by simp

/-- The uniform Hamiltonian gap along a `FusionPointwiseNormalMPSGroundPath` yields a single bound
`q < 1` on the non-unit transfer spectrum of every unital normal tensor spanning its ground lines
for `N ≥ 2`. Source: SPC11, `arXiv:1010.3732`, §II.F.2. -/
theorem FusionPointwiseNormalMPSGroundPath.exists_uniform_unital_normal_transfer_bound
    {r d : ℕ} {χ : Fin r → ℕ} {O : ∀ a : Fin r, MPOTensor d (χ a)}
    {h₀ h₁ : MPOTensor.ChainOperator d 2} {P : MPOSymmetricGappedPath O h₀ h₁}
    (Q : FusionPointwiseNormalMPSGroundPath P) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧
      ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ D : ℕ, 0 < D →
      ∀ A : MPSTensor d D, Kraus.IsNormal A → Kraus.IsUnital A →
      IsUniqueGroundLine (P.interaction γ) A →
      ∀ z ∈ spectrum ℂ (Kraus.mapLM A), z ≠ 1 → ‖z‖ ≤ q :=
  Q.toPointwise.exists_uniform_unital_normal_transfer_bound

/-- If the initial endpoint ground-line representative `A₀` of a
`FusionPointwiseNormalMPSGroundPath` is an eigenvector of `mpo (O a) N` with eigenvalue `(m : ℂ)`
for all `N ≥ 2`, then every ground-line representative at every `t ∈ [0, 1]` has the same
eigenvalue `(m : ℂ)` at all positive ring lengths `N ≥ 1`.
Source: GLM23, `arXiv:2203.12563v3`, lines 567–568 and §5. -/
theorem FusionPointwiseNormalMPSGroundPath.mpo_eigenvalue_const
    {r d D₀ : ℕ} {χ : Fin r → ℕ} {O : ∀ a : Fin r, MPOTensor d (χ a)}
    {h₀ h₁ : MPOTensor.ChainOperator d 2} {P : MPOSymmetricGappedPath O h₀ h₁}
    (Q : FusionPointwiseNormalMPSGroundPath P) {A₀ : MPSTensor d D₀}
    (hEnd₀ : IsUniqueGroundLine h₀ A₀) (a : Fin r) (m : ℕ)
    (hEig₀ : ∀ N : ℕ, 2 ≤ N →
      mpo (O a) N *ᵥ (fun s : Fin N → Fin d ↦ mpv A₀ s) =
        (m : ℂ) • fun s ↦ mpv A₀ s)
    (t : unitInterval) {D : ℕ} {A : MPSTensor d D}
    (hGLt : IsUniqueGroundLine (P.interaction t) A) :
    ∀ N : ℕ, 0 < N →
      mpo (O a) N *ᵥ (fun s : Fin N → Fin d ↦ mpv A s) = (m : ℂ) • fun s ↦ mpv A s := by
  classical
  apply mpo_mulVec_mpv_eq_nat_smul_of_forall_ge_two (O a) A m
  intro N hN; let : NeZero N := ⟨by omega⟩
  let W : MPOTensor.ChainOperator d N := mpo (O a) N
  let Hpath : unitInterval → Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ :=
    fun s ↦ (Interaction.translationInvariant N (P.interaction s)).hamiltonian
  have hHcont : Continuous Hpath :=
    (Interaction.continuous_hamiltonian_translationInvariant 2 N).comp P.continuous.domRestrict
  have hHerm : ∀ s, (Hpath s).IsHermitian := fun s ↦
    Interaction.isHermitian_hamiltonian
      (Interaction.isHermitian_translationInvariant_term (P.hermitian s s.property))
  choose Dγ _ _ Aγ _ _ _ _ hAγGL _ using fun s : unitInterval ↦
    Q.normal_ground_line s s.property
  choose E hEmem hEmin hline using fun s : unitInterval ↦ hAγGL s N hN
  let v : unitInterval → EuclideanSpace ℂ (Fin N → Fin d) :=
    fun s ↦ (WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)).symm (mpv (Aγ s))
  obtain ⟨lam, _, hlam⟩ := eigenvalue_constant_of_continuous_unique_groundLine
    Hpath hHcont hHerm E hEmem hEmin v hline W (fun s ↦ P.symmetric s s.property a N hN)
  have hEnd₀' : IsUniqueGroundLine (P.interaction (0 : unitInterval)) A₀ := by
    change IsUniqueGroundLine (P.interaction 0) A₀; rw [P.interaction_zero]; exact hEnd₀
  have hW0 : W *ᵥ (mpv (Aγ 0) : (Fin N → Fin d) → ℂ) = (m : ℂ) • mpv (Aγ 0) :=
    LinearMap.map_eq_smul_of_span_singleton_eq (Matrix.toLin' W) (mpv A₀) (mpv (Aγ 0)) (m : ℂ)
      (hEnd₀'.span_mpv_eq hN (hAγGL 0)) (hEig₀ N hN)
  have hv0ne : v 0 ≠ 0 := fun hz ↦ (hAγGL 0).mpv_ne_zero hN (by
    simpa [v] using congrArg (WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)) hz)
  have hv0 : Matrix.toEuclideanLin W (v 0) = (m : ℂ) • v 0 :=
    (WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)).injective (by simpa [v] using hW0)
  have hlam_eq : lam = (m : ℂ) :=
    smul_left_injective ℂ hv0ne (by dsimp only; rw [← hlam 0, hv0])
  have hWt : W *ᵥ (mpv (Aγ t) : (Fin N → Fin d) → ℂ) = (m : ℂ) • mpv (Aγ t) := by
    have hvt := hlam t; rw [hlam_eq] at hvt
    simpa [v] using congrArg (WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)) hvt
  exact LinearMap.map_eq_smul_of_span_singleton_eq (Matrix.toLin' W) (mpv (Aγ t)) (mpv A) (m : ℂ)
    ((hAγGL t).span_mpv_eq hN hGLt) hWt

/-- **Automatic constancy of single-block action multiplicities along a
`FusionPointwiseNormalMPSGroundPath`:** if the initial endpoint `A₀` has exact biorthogonal action
multiplicity `m : Fin r → ℕ`, then every ground-line representative along `[0, 1]` with an exact
biorthogonal action decomposition of multiplicity `m'` satisfies `m' = m`.
Source: GLM23, `arXiv:2203.12563v3`, §5. -/
theorem FusionPointwiseNormalMPSGroundPath.actionMultiplicity_eq_of_zero
    {r d D₀ : ℕ} {χ : Fin r → ℕ} {O : ∀ a : Fin r, MPOTensor d (χ a)}
    {h₀ h₁ : MPOTensor.ChainOperator d 2} {P : MPOSymmetricGappedPath O h₀ h₁}
    (Q : FusionPointwiseNormalMPSGroundPath P) {A₀ : MPSTensor d D₀}
    (hEnd₀ : IsUniqueGroundLine h₀ A₀) {m : Fin r → ℕ}
    {VA₀ : ∀ a, Fin (m a) → Matrix (Fin D₀) (Fin (χ a * D₀)) ℂ}
    {WA₀ : ∀ a, Fin (m a) → Matrix (Fin (χ a * D₀)) (Fin D₀) ℂ}
    (hAct₀ : ∀ a,
      IsBiorthogonalDecomposition (actTensor (O a) A₀) (fun _ : Fin (m a) ↦ A₀)
        (VA₀ a) (WA₀ a))
    (t : unitInterval) {D : ℕ} {A : MPSTensor d D}
    (hGLt : IsUniqueGroundLine (P.interaction t) A) {m' : Fin r → ℕ}
    {VA : ∀ a, Fin (m' a) → Matrix (Fin D) (Fin (χ a * D)) ℂ}
    {WA : ∀ a, Fin (m' a) → Matrix (Fin (χ a * D)) (Fin D) ℂ}
    (hAct : ∀ a,
      IsBiorthogonalDecomposition (actTensor (O a) A) (fun _ : Fin (m' a) ↦ A)
        (VA a) (WA a)) : m' = m := by
  funext a
  have h1 := Q.mpo_eigenvalue_const hEnd₀ a (m a)
    (fun N hN ↦ mpo_mulVec_mpv_of_isBiorthogonal (hAct₀ a) (by omega)) t hGLt 2 (by norm_num)
  have h2 := mpo_mulVec_mpv_of_isBiorthogonal (hAct a) (by norm_num : 0 < 2)
  have hcast : (m' a : ℂ) = (m a : ℂ) :=
    smul_left_injective ℂ
      (hGLt.mpv_ne_zero (by norm_num)) (h2.symm.trans h1)
  exact_mod_cast hcast

private theorem exists_unital_normal_of_normal {d D : ℕ} [NeZero D] {A : MPSTensor d D}
    (hA : Kraus.IsNormal A) :
    ∃ B : MPSTensor d D, Kraus.IsNormal B ∧ Kraus.IsUnital B ∧
      GaugePhaseEquiv A B ∧ SamePositiveMpvRay A B := by
  have hIrr : Kraus.IsIrreducibleFamily A := isIrreducibleFamily_of_isNormal A hA
  have hLetter : ∃ i, A i ≠ 0 := by
    by_contra! hZero; rcases hA with ⟨L, hL, hInj⟩
    have h1 : (1 : Matrix (Fin D) (Fin D) ℂ) ∈ Submodule.span ℂ
        (Set.range fun σ : Fin L → Fin d ↦ Kraus.evalWord A (List.ofFn σ)) := by
      rw [show Submodule.span ℂ _ = ⊤ from hInj]; trivial
    have hbot : Submodule.span ℂ
        (Set.range fun σ : Fin L → Fin d ↦ Kraus.evalWord A (List.ofFn σ)) = ⊥ := by
      rw [eq_bot_iff, Submodule.span_le]; rintro _ ⟨s, rfl⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
      simp [List.ofFn_succ, Kraus.evalWord_cons, hZero]
    rw [hbot, Submodule.mem_bot] at h1; exact one_ne_zero h1
  obtain ⟨B, r, _, _, hr, _, hBU, hGauge⟩ := exists_unital_data_of_irreducible A hIrr hLetter
  let c : ℂ := ((Real.sqrt r)⁻¹ : ℝ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr hr).ne')
  obtain ⟨X, hX⟩ := hGauge
  exact ⟨B, isNormal_of_gaugeEquiv ((isNormal_smul_iff hc A).2 hA) ⟨X, hX⟩, hBU,
    ⟨X, c, hc, fun i ↦ by simpa only [c, Matrix.mul_smul, Matrix.smul_mul] using hX i⟩,
    samePositiveMpvRay_of_smul_gaugeEquiv c hc ⟨X, hX⟩⟩

/-- Lift a `FusionPointwiseNormalMPSGroundPath` faithfully to a single-block (`s = 1`)
`MultiBlockFusionPointwiseNormalMPSGroundPath` by unitalizing each interior normal witness via
`exists_unital_normal_of_normal` and transporting its exact action maps across
`GaugePhaseEquiv`. -/
def FusionPointwiseNormalMPSGroundPath.toMultiBlock {r d : ℕ} {χ : Fin r → ℕ}
    {O : ∀ a : Fin r, MPOTensor d (χ a)} {h₀ h₁ : MPOTensor.ChainOperator d 2}
    {P : MPOSymmetricGappedPath O h₀ h₁} (Q : FusionPointwiseNormalMPSGroundPath P) :
    MultiBlockFusionPointwiseNormalMPSGroundPath 1 P where
  bondDimension := Q.bondDimension
  bondDimension_pos := Q.bondDimension_pos
  normal_ground_space γ hγ := by
    obtain ⟨D, hD, hB, A, m, VA, WA, hN, hGL, hAct⟩ := Q.normal_ground_line γ hγ
    have : NeZero D := ⟨hD.ne'⟩
    obtain ⟨B, hBN, hBU, hGP, hRay⟩ := exists_unital_normal_of_normal hN
    obtain ⟨VB, WB, hBAct, _⟩ := exists_exact_action_lMatrix_eq_of_gaugePhaseEquiv
      (Nf := fun _ _ _ ↦ 0) (fun _ _ _ x ↦ Fin.elim0 x) hAct hGP
    refine ⟨fun _ ↦ D, fun _ ↦ hD, fun _ ↦ hB, fun _ ↦ B, fun a _ _ ↦ m a,
      fun a _ _ ↦ VB a, fun a _ _ ↦ WB a, fun _ ↦ hBN, fun _ ↦ hBU,
      fun x y hxy ↦ absurd (Subsingleton.elim x y) hxy,
      (isUniqueGroundLine_iff_isMultiBlockGroundSpace_one _ _).mp
        (hGL.of_samePositiveMpvRay hRay),
      fun a _ ↦ singleBlockBiorthogonal (hBAct a)⟩

private theorem normal_unital_simple_fixed' {d D : ℕ} [NeZero D] {A : MPSTensor d D}
    (hA : Kraus.IsNormal A) (hAU : Kraus.IsUnital A) :
    Module.finrank ℂ (Module.End.eigenspace (Kraus.mapLM A) 1) = 1 ∧
      (Kraus.mapLM A).charpoly.rootMultiplicity 1 = 1 := by
  have hdim : Module.finrank ℂ (Module.End.eigenspace (Kraus.mapLM A) 1) = 1 :=
    finrank_eigenspace_eq_one_of_irreducible_positive (Kraus.mapLM A) (Kraus.isPositiveMap_mapLM A)
      (Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily A (isIrreducibleFamily_of_isNormal A hA))
      (r := 1) zero_le_one Matrix.PosDef.one (by simpa using Kraus.map_one_of_isUnital A hAU)
  exact ⟨hdim, simple_fixedEigenvalue_of_unital_positive _ (Kraus.isPositiveMap_mapLM _)
    (Kraus.map_one_of_isUnital _ hAU) hdim⟩

/-- If the initial normal endpoint `A₀` (`D₀ > 0`) of a `FusionPointwiseNormalMPSGroundPath` is
an eigenvector of `mpo (O a) N` with scalar eigenvalue `c a : ℂ` for all `N ≥ 2` (`χ a > 0`),
then `c a` is automatically a nonnegative integer `m a : ℕ` and every ground-line representative
along `[0, 1]` has the same integer eigenvalue `m a` at all positive lengths `N ≥ 1`. -/
theorem FusionPointwiseNormalMPSGroundPath.exists_nat_multiplicity_const_of_scalar_eigenvalue
    {r d D₀ : ℕ} [NeZero D₀] {χ : Fin r → ℕ} (hχ : ∀ a, 0 < χ a)
    {O : ∀ a : Fin r, MPOTensor d (χ a)} {h₀ h₁ : MPOTensor.ChainOperator d 2}
    {P : MPOSymmetricGappedPath O h₀ h₁} (Q : FusionPointwiseNormalMPSGroundPath P)
    {A₀ : MPSTensor d D₀} (hA₀ : Kraus.IsNormal A₀) (hEnd₀ : IsUniqueGroundLine h₀ A₀)
    (c : Fin r → ℂ)
    (hEig₀ : ∀ a (N : ℕ), 2 ≤ N →
      mpo (O a) N *ᵥ (fun s : Fin N → Fin d ↦ mpv A₀ s) = c a • fun s ↦ mpv A₀ s) :
    ∃ m : Fin r → ℕ, (∀ a, c a = (m a : ℂ)) ∧
      ∀ (t : unitInterval) {D : ℕ} {A : MPSTensor d D},
        IsUniqueGroundLine (P.interaction t) A →
        ∀ a (N : ℕ), 0 < N →
          mpo (O a) N *ᵥ (fun s : Fin N → Fin d ↦ mpv A s) =
            (m a : ℂ) • fun s ↦ mpv A s := by
  obtain ⟨B₀, hB₀, hB₀U, _, hRay⟩ := exists_unital_normal_of_normal hA₀
  obtain ⟨_, hSimple⟩ := normal_unital_simple_fixed' hB₀ hB₀U
  have hm_ex : ∀ a, ∃ m : ℕ, c a = (m : ℂ) := fun a ↦ by
    have : NeZero (χ a) := ⟨(hχ a).ne'⟩
    exact exists_nat_eq_of_mpo_mulVec_mpv_eq_smul_ge_two (O a) B₀ hSimple (c a) fun N hN ↦
      LinearMap.map_eq_smul_of_span_singleton_eq (Matrix.toLin' (mpo (O a) N))
        (mpv A₀) (mpv B₀) (c a) (hRay N (by omega)) (hEig₀ a N hN)
  choose m hm using hm_ex
  exact ⟨m, hm, fun t _ _ hGLt a N hN ↦ Q.mpo_eigenvalue_const hEnd₀ a (m a) (fun k hk ↦ by
    rw [← hm a]; exact hEig₀ a k hk) t hGLt N hN⟩

end TransferAndMultiplicity

/-! ### Orbit-space path continuity and local-rigidity gauge invariance -/

section OrbitPathInvariance

/-- Setoid of single-block action-multiplicity gauge equivalence on `SingleBlockLSymbols Nf m`. -/
def SingleBlockLSymbolGaugeEquiv.setoid {r : ℕ} (Nf : Fin r → Fin r → Fin r → ℕ)
    (m : Fin r → ℕ) : Setoid (SingleBlockLSymbols Nf m) where
  r := SingleBlockLSymbolGaugeEquiv
  iseqv := ⟨SingleBlockLSymbolGaugeEquiv.refl, SingleBlockLSymbolGaugeEquiv.symm,
    SingleBlockLSymbolGaugeEquiv.trans⟩

/-- The quotient orbit space `SingleBlockLSymbols Nf m / ∏_a GL(m a, ℂ)` equipped with the
quotient topology induced by entrywise convergence on `SingleBlockLSymbols Nf m`. -/
abbrev SingleBlockLSymbolOrbit {r : ℕ}
    (Nf : Fin r → Fin r → Fin r → ℕ) (m : Fin r → ℕ) :=
  Quotient (SingleBlockLSymbolGaugeEquiv.setoid Nf m)

/-- **Local orbit openness (local Ocneanu rigidity):** a gauge-invariant subset
`S ⊆ SingleBlockLSymbols Nf m` is locally rigid if every `GL`-orbit in `S` is open in the subspace
topology on `S` (equivalently, every `L ∈ S` has an open neighbourhood `U` in
`SingleBlockLSymbols Nf m` such that all `L' ∈ S ∩ U` are gauge-equivalent to `L`).
Source: GLM23, `arXiv:2203.12563v3`, §5; Etingof–Nikshych–Ostrik 2005, Thm. 2.28. -/
def LocallyRigidSingleBlockLSymbols {r : ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    (S : Set (SingleBlockLSymbols Nf m)) : Prop :=
  (∀ (G : ∀ a : Fin r, GL (Fin (m a)) ℂ) (L : SingleBlockLSymbols Nf m),
    L ∈ S → regaugeSingleBlockLSymbols G L ∈ S) ∧
  ∀ L ∈ S, ∃ U : Set (SingleBlockLSymbols Nf m), IsOpen U ∧ L ∈ U ∧
    ∀ L' ∈ S ∩ U, SingleBlockLSymbolGaugeEquiv L' L

/-- Any `GL`-invariant subset `S ⊆ SingleBlockLSymbols Nf m` covered by finitely many gauge orbits
that are each closed in `S` satisfies `LocallyRigidSingleBlockLSymbols S`. -/
theorem locallyRigidSingleBlockLSymbols_of_finite_closed_orbits
    {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    {S : Set (SingleBlockLSymbols Nf m)}
    (hInv : ∀ (G : ∀ a : Fin r, GL (Fin (m a)) ℂ) (L : SingleBlockLSymbols Nf m),
      L ∈ S → regaugeSingleBlockLSymbols G L ∈ S)
    {k : ℕ} (reps : Fin k → SingleBlockLSymbols Nf m)
    (hCover : ∀ L ∈ S, ∃ i : Fin k, SingleBlockLSymbolGaugeEquiv L (reps i))
    (hClosed : ∀ i : Fin k, ∃ F : Set (SingleBlockLSymbols Nf m), IsClosed F ∧
      { L ∈ S | SingleBlockLSymbolGaugeEquiv L (reps i) } = S ∩ F) :
    LocallyRigidSingleBlockLSymbols S := by
  classical
  refine ⟨hInv, fun L hL ↦ ?_⟩
  choose F hFcl hFeq using hClosed
  let bad : Finset (Fin k) :=
    Finset.univ.filter fun i ↦ ¬ SingleBlockLSymbolGaugeEquiv L (reps i)
  let K : Set (SingleBlockLSymbols Nf m) := ⋃ i ∈ bad, F i
  have hKcl : IsClosed K := (Finset.finite_toSet bad).isClosed_biUnion fun i _ ↦ hFcl i
  refine ⟨Kᶜ, hKcl.isOpen_compl, ?_, fun L' ⟨hL'S, hL'U⟩ ↦ ?_⟩
  · intro hLK
    simp only [K, Set.mem_iUnion, bad, Finset.mem_filter, Finset.mem_univ, true_and] at hLK
    obtain ⟨i, hnot, hLF⟩ := hLK
    exact hnot ((hFeq i).symm.subset ⟨hL, hLF⟩).right
  · obtain ⟨i, hi⟩ := hCover L' hL'S
    by_cases hEq : SingleBlockLSymbolGaugeEquiv L (reps i)
    · exact hi.trans hEq.symm
    · exfalso; apply hL'U
      simp only [K, Set.mem_iUnion, bad, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨i, hEq, ((hFeq i).subset ⟨hL'S, hi⟩).right⟩

section PathInvarianceTheorems

private def mbToSingle {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    (L : MultiBlockLSymbols Nf (fun a (_ _ : Fin 1) ↦ m a)) : SingleBlockLSymbols Nf m :=
  fun a b ↦ L a b 0 0

private theorem continuous_mbToSingle {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ} :
    Continuous (mbToSingle (Nf := Nf) (m := m)) :=
  continuous_pi fun a ↦ continuous_pi fun b ↦
    (continuous_apply (0 : Fin 1)).comp
      ((continuous_apply (0 : Fin 1)).comp
        ((continuous_apply b).comp (continuous_apply a)))

private theorem mbToSingle_regauge {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    (G : ∀ a : Fin r, ∀ (_ _ : Fin 1), GL (Fin (m a)) ℂ)
    (L : MultiBlockLSymbols Nf (fun a (_ _ : Fin 1) ↦ m a)) :
    mbToSingle (regaugeMultiBlockLSymbols G L) =
      regaugeSingleBlockLSymbols (fun a ↦ G a 0 0) (mbToSingle L) := by
  funext a b; ext ⟨z, i, j⟩ ⟨c, k, μ⟩
  obtain rfl : z = 0 := Fin.eq_zero z
  rfl

private theorem continuous_regaugeMultiBlockLSymbols {r s : ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}
    (G : ∀ a x y, GL (Fin (M a x y)) ℂ) :
    Continuous (regaugeMultiBlockLSymbols (Nf := Nf) G) := by
  refine continuous_pi fun a ↦ continuous_pi fun b ↦ continuous_pi fun x ↦
    continuous_pi fun y ↦ continuous_pi fun p ↦ continuous_pi fun q ↦ ?_
  unfold regaugeMultiBlockLSymbols
  fun_prop

private theorem regaugeSingleBlock_mem_realized {r d : ℕ} {χ : Fin r → ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    {O : ∀ a : Fin r, MPOTensor d (χ a)}
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (G : ∀ a : Fin r, GL (Fin (m a)) ℂ) {L : SingleBlockLSymbols Nf m}
    (hL : L ∈ RealizedSingleBlockLSymbols O WF m) :
    regaugeSingleBlockLSymbols G L ∈ RealizedSingleBlockLSymbols O WF m := by
  obtain ⟨D, hD, A, VA, WA, hA, hAct, rfl⟩ := hL
  refine ⟨D, hD, A,
    fun a i ↦ ∑ i', (G a : Matrix _ _ ℂ) i i' • VA a i',
    fun a k ↦ ∑ k', (((G a)⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) k' k • WA a k',
    hA, fun a ↦ ?_, (singleBlockActionLMatrix_regauge WF VA WA G).symm⟩
  have h := IsBiorthogonalDecomposition.blockMultGauge (D := fun _ : Fin 1 ↦ D)
    (M := fun c _ _ ↦ m c) (O := O) (A := fun _ ↦ A)
    (VA := fun c _ _ ↦ VA c) (WA := fun c _ _ ↦ WA c)
    (fun c _ ↦ singleBlockBiorthogonal (hAct c)) (fun c _ _ ↦ G c) a 0
  exact ⟨fun i ↦ h.retract ⟨0, i⟩,
    fun i j hij ↦ h.orthogonal ⟨0, i⟩ ⟨0, j⟩ (fun h' ↦ hij (by simpa using h')),
    fun p ↦ by rw [h.letter p, Fintype.sum_sigma, Fin.sum_univ_one]; rfl⟩

private theorem mbPermGaugeEquiv_one_eq {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    {M₁ : Fin r → Fin 1 → Fin 1 → ℕ} {m : Fin r → ℕ}
    {L₁ : MultiBlockLSymbols Nf M₁}
    {L₂ : MultiBlockLSymbols Nf (fun a (_ _ : Fin 1) ↦ m a)}
    (h : MultiBlockLSymbolPermGaugeEquiv L₁ L₂) :
    ∃ (hM : M₁ = fun a (_ _ : Fin 1) ↦ m a)
      (G : ∀ a (_ _ : Fin 1), GL (Fin (m a)) ℂ),
      hM ▸ L₁ = regaugeMultiBlockLSymbols G L₂ := by
  obtain ⟨σ, hM, G, hG⟩ := h
  have hσ : σ = Equiv.refl (Fin 1) := Equiv.ext fun x ↦ Subsingleton.elim _ _
  subst hσ
  have hPermM : permuteMultiplicity (Equiv.refl (Fin 1)) (fun a (_ _ : Fin 1) ↦ m a) =
      fun a (_ _ : Fin 1) ↦ m a := rfl
  have hPermL : permuteMultiBlockLSymbols (Equiv.refl (Fin 1)) L₂ = L₂ := by
    funext a b x y p q; rfl
  exact ⟨hM.trans hPermM, G, by simpa [hPermL] using hG⟩

variable {r d D₀ D₁ : ℕ} [NeZero D₀] [NeZero D₁] {χ : Fin r → ℕ}
  {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
  {O : ∀ a : Fin r, MPOTensor d (χ a)} (hχ : ∀ a, 0 < χ a)
  (VF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
  (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
  (hF : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
    (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O q.1)
    (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2))
  {h₀ h₁ : MPOTensor.ChainOperator d 2} {P : MPOSymmetricGappedPath O h₀ h₁}
  (Q : FusionPointwiseNormalMPSGroundPath P)
  {A₀ : MPSTensor d D₀} {A₁ : MPSTensor d D₁}
  (hA₀ : Kraus.IsNormal A₀) (hA₁ : Kraus.IsNormal A₁)
  (hEnd₀ : IsUniqueGroundLine h₀ A₀) (hEnd₁ : IsUniqueGroundLine h₁ A₁)
  {VA₀ : ∀ a, Fin (m a) → Matrix (Fin D₀) (Fin (χ a * D₀)) ℂ}
  {WA₀ : ∀ a, Fin (m a) → Matrix (Fin (χ a * D₀)) (Fin D₀) ℂ}
  {VA₁ : ∀ a, Fin (m a) → Matrix (Fin D₁) (Fin (χ a * D₁)) ℂ}
  {WA₁ : ∀ a, Fin (m a) → Matrix (Fin (χ a * D₁)) (Fin D₁) ℂ}
  (hAct₀ : ∀ a, IsBiorthogonalDecomposition (actTensor (O a) A₀) (fun _ : Fin (m a) ↦ A₀)
    (VA₀ a) (WA₀ a))
  (hAct₁ : ∀ a, IsBiorthogonalDecomposition (actTensor (O a) A₁) (fun _ : Fin (m a) ↦ A₁)
    (VA₁ a) (WA₁ a))

include hχ VF hF Q hA₀ hA₁ hEnd₀ hEnd₁ hAct₀ hAct₁

/-- **Unconditional varying-bond pointwise-normal regauged-subsequence convergence along `[0, 1]`:**
every `FusionPointwiseNormalMPSGroundPath` admits a path `Lpath : unitInterval →
SingleBlockLSymbols Nf m` in `RealizedSingleBlockLSymbols O WF m` matching both endpoints such
that every convergent sequence `x n → t₀` has a regauged subsequence converging to `Lpath t₀`.
Source: GLM23, `arXiv:2203.12563v3`, §5 (line 1551); SPC11, §II.F.2. -/
theorem FusionPointwiseNormalMPSGroundPath.exists_regauged_subsequence_path :
    ∃ Lpath : unitInterval → SingleBlockLSymbols Nf m,
      Lpath 0 = singleBlockActionLMatrix WF VA₀ WA₀ ∧
      Lpath 1 = singleBlockActionLMatrix WF VA₁ WA₁ ∧
      (∀ t : unitInterval, Lpath t ∈ RealizedSingleBlockLSymbols O WF m) ∧
      (∀ (t₀ : unitInterval) (x : ℕ → unitInterval), Tendsto x atTop (𝓝 t₀) →
        ∃ (ρ : ℕ → ℕ) (G : ℕ → ∀ a : Fin r, GL (Fin (m a)) ℂ),
          StrictMono ρ ∧
          Tendsto (fun n ↦ regaugeSingleBlockLSymbols (G n) (Lpath (x (ρ n))))
            atTop (𝓝 (Lpath t₀))) := by
  classical
  obtain ⟨M, Lmb, _, hEqv, hSub⟩ :=
    Q.toMultiBlock.exists_subseq_perm_regauged_tendsto hχ VF WF hF
  have hMatch : ∀ (t : unitInterval) {De : ℕ} (hDe : 0 < De) {Ae : MPSTensor d De}
      (hAe : Kraus.IsNormal Ae) (hGLe : IsUniqueGroundLine (P.interaction t) Ae)
      {VAe : ∀ a, Fin (m a) → Matrix (Fin De) (Fin (χ a * De)) ℂ}
      {WAe : ∀ a, Fin (m a) → Matrix (Fin (χ a * De)) (Fin De) ℂ}
      (hActe : ∀ a, IsBiorthogonalDecomposition (actTensor (O a) Ae) (fun _ : Fin (m a) ↦ Ae)
        (VAe a) (WAe a)),
      ∃ (hMt : M t = fun a (_ _ : Fin 1) ↦ m a) (Ge : ∀ a (_ _ : Fin 1), GL (Fin (m a)) ℂ),
        hMt ▸ Lmb t = regaugeMultiBlockLSymbols Ge
          (actionLMatrix (D := fun _ : Fin 1 ↦ De) (M := fun a (_ _ : Fin 1) ↦ m a) WF
            (fun a _ _ ↦ VAe a) (fun a _ _ ↦ WAe a)) :=
    fun t _ hDe _ hAe hGLe VAe WAe hActe ↦ mbPermGaugeEquiv_one_eq <|
      hEqv t (fun _ ↦ hDe) (fun _ ↦ hAe) (fun x y h ↦ absurd (Subsingleton.elim x y) h)
        ((isUniqueGroundLine_iff_isMultiBlockGroundSpace_one _ _).mp hGLe)
        (MA := fun a _ _ ↦ m a) (VA := fun a _ _ ↦ VAe a) (WA := fun a _ _ ↦ WAe a)
        (fun a _ ↦ singleBlockBiorthogonal (hActe a))
  have hPoint : ∀ t : unitInterval,
      ∃ (hMt : M t = fun a (_ _ : Fin 1) ↦ m a),
        mbToSingle (hMt ▸ Lmb t) ∈ RealizedSingleBlockLSymbols O WF m := fun t ↦ by
    obtain ⟨Dt, hDt, _, At, mt, VAt, WAt, hNAt, hGLt, hActt⟩ := Q.normal_ground_line t t.property
    have hmt : mt = m := Q.actionMultiplicity_eq_of_zero hEnd₀ hAct₀ t hGLt hActt
    subst mt
    obtain ⟨hMt, Gt, hGt⟩ := hMatch t hDt hNAt hGLt hActt
    refine ⟨hMt, ?_⟩
    rw [hGt, mbToSingle_regauge]
    exact regaugeSingleBlock_mem_realized WF (fun a ↦ Gt a 0 0)
      ⟨Dt, hDt, At, VAt, WAt, hNAt, hActt, rfl⟩
  choose hM hRealRaw using hPoint
  let Lraw : unitInterval → MultiBlockLSymbols Nf (fun a (_ _ : Fin 1) ↦ m a) :=
    fun t ↦ hM t ▸ Lmb t
  have hInvert : ∀ {L₁ L₂ : MultiBlockLSymbols Nf (fun a (_ _ : Fin 1) ↦ m a)}
      {Ge : ∀ a (_ _ : Fin 1), GL (Fin (m a)) ℂ},
      L₁ = regaugeMultiBlockLSymbols Ge L₂ →
      regaugeMultiBlockLSymbols (fun a x y ↦ (Ge a x y)⁻¹) L₁ = L₂ := fun {_ _ Ge} h ↦ by
    rw [h, regaugeMultiBlockLSymbols_mul,
      show (fun a x y ↦ (Ge a x y)⁻¹ * Ge a x y) = fun _ _ _ ↦ 1 from
        funext fun a ↦ funext fun x ↦ funext fun y ↦ inv_mul_cancel _,
      regaugeMultiBlockLSymbols_one]
  obtain ⟨_, H₀, hH₀⟩ := hMatch 0 (NeZero.pos D₀) hA₀
    (by change IsUniqueGroundLine (P.interaction 0) A₀; rw [P.interaction_zero]; exact hEnd₀) hAct₀
  obtain ⟨_, H₁, hH₁⟩ := hMatch 1 (NeZero.pos D₁) hA₁
    (by change IsUniqueGroundLine (P.interaction 1) A₁; rw [P.interaction_one]; exact hEnd₁) hAct₁
  let gAdj : unitInterval → ∀ a (_ _ : Fin 1), GL (Fin (m a)) ℂ := fun t ↦
    if t = 0 then (fun a x y ↦ (H₀ a x y)⁻¹)
    else if t = 1 then (fun a x y ↦ (H₁ a x y)⁻¹) else fun _ _ _ ↦ 1
  let Lpath : unitInterval → SingleBlockLSymbols Nf m :=
    fun t ↦ mbToSingle (regaugeMultiBlockLSymbols (gAdj t) (Lraw t))
  have h0 : Lpath 0 = singleBlockActionLMatrix WF VA₀ WA₀ := by
    simp only [Lpath, gAdj, ↓reduceIte]; exact congrArg mbToSingle (hInvert hH₀)
  have h1 : Lpath 1 = singleBlockActionLMatrix WF VA₁ WA₁ := by
    have h10 : (1 : unitInterval) ≠ 0 := fun h ↦ one_ne_zero (congrArg Subtype.val h)
    simp only [Lpath, gAdj, h10, ↓reduceIte]; exact congrArg mbToSingle (hInvert hH₁)
  refine ⟨Lpath, h0, h1, fun t ↦ by
      rw [show Lpath t = regaugeSingleBlockLSymbols (fun a ↦ gAdj t a 0 0) (mbToSingle (Lraw t))
        from mbToSingle_regauge _ _]
      exact regaugeSingleBlock_mem_realized WF (fun a ↦ gAdj t a 0 0) (hRealRaw t),
    fun t₀ x hx ↦ ?_⟩
  obtain ⟨ρ, σ, hM', G', hρ, hTend⟩ := hSub t₀ x hx
  have hσ : σ = Equiv.refl (Fin 1) := Equiv.ext fun u ↦ Subsingleton.elim _ _
  subst hσ
  have hCastTend : ∀ {M₀ : Fin r → Fin 1 → Fin 1 → ℕ}
      (hM₀ : M₀ = fun a (_ _ : Fin 1) ↦ m a)
      (L₀ : MultiBlockLSymbols Nf M₀) (f : ℕ → MultiBlockLSymbols Nf M₀),
      Tendsto f atTop (𝓝 L₀) → Tendsto (fun n ↦ hM₀ ▸ f n) atTop (𝓝 (hM₀ ▸ L₀)) := by
    rintro _ rfl _ _ hf; exact hf
  have hPermId : permuteMultiBlockLSymbols (Equiv.refl (Fin 1)) (Lmb t₀) = Lmb t₀ := by
    funext a b u v p q; rfl
  rw [hPermId] at hTend
  have hTend₃ := continuous_mbToSingle.continuousAt.tendsto.comp
    ((continuous_regaugeMultiBlockLSymbols (Nf := Nf) (gAdj t₀)).continuousAt.tendsto.comp
      (hCastTend (hM t₀) (Lmb t₀) _ hTend))
  let H : ℕ → ∀ a (_ _ : Fin 1), GL (Fin (m a)) ℂ := fun n a u v ↦
    cast (congrArg (fun N' ↦ GL (Fin (N' a u v)) ℂ) (hM (x (ρ n)))) (G' n a u v)
  let G : ℕ → ∀ a : Fin r, GL (Fin (m a)) ℂ :=
    fun n a ↦ gAdj t₀ a 0 0 * H n a 0 0 * (gAdj (x (ρ n)) a 0 0)⁻¹
  refine ⟨ρ, G, hρ, hTend₃.congr fun n ↦ ?_⟩
  have hReCast : ∀ {Ma Mb : Fin r → Fin 1 → Fin 1 → ℕ}
      (hab : Ma = Mb) (hb1 : Mb = fun a (_ _ : Fin 1) ↦ m a)
      (ha1 : Ma = fun a (_ _ : Fin 1) ↦ m a)
      (La : MultiBlockLSymbols Nf Ma) (Ga : ∀ a u v, GL (Fin (Ma a u v)) ℂ),
      hb1 ▸ (hab ▸ regaugeMultiBlockLSymbols Ga La) =
        regaugeMultiBlockLSymbols
          (fun a u v ↦ cast (congrArg (fun N' ↦ GL (Fin (N' a u v)) ℂ) ha1) (Ga a u v))
          (ha1 ▸ La) := by
    rintro _ _ rfl rfl _ _ _; rfl
  have hM'' : ∀ n, M (x (ρ n)) = M t₀ := fun n ↦ hM' n
  change mbToSingle (regaugeMultiBlockLSymbols (gAdj t₀)
      (hM t₀ ▸ (hM'' n ▸ regaugeMultiBlockLSymbols (G' n) (Lmb (x (ρ n)))))) =
    regaugeSingleBlockLSymbols (G n) (Lpath (x (ρ n)))
  rw [hReCast (hM'' n) (hM t₀) (hM (x (ρ n))) (Lmb (x (ρ n))) (G' n)]
  change mbToSingle (regaugeMultiBlockLSymbols (gAdj t₀)
      (regaugeMultiBlockLSymbols (H n) (Lraw (x (ρ n))))) =
    regaugeSingleBlockLSymbols (G n)
      (mbToSingle (regaugeMultiBlockLSymbols (gAdj (x (ρ n))) (Lraw (x (ρ n)))))
  rw [regaugeMultiBlockLSymbols_mul,
    ← mbToSingle_regauge (fun a _ _ ↦ G n a), regaugeMultiBlockLSymbols_mul]
  have hGeq : (fun a u v ↦ gAdj t₀ a u v * H n a u v) =
      fun a u v ↦ G n a * gAdj (x (ρ n)) a u v := by
    funext a u v; obtain rfl : u = 0 := Fin.eq_zero u; obtain rfl : v = 0 := Fin.eq_zero v
    simp only [G, mul_assoc, inv_mul_cancel, mul_one]
  rw [hGeq]

/-- **Unconditional orbit-space path continuity:** every `FusionPointwiseNormalMPSGroundPath`
induces a continuous path in the quotient orbit space `SingleBlockLSymbolOrbit Nf m` connecting
the endpoint gauge classes `⟦singleBlockActionLMatrix WF VA₀ WA₀⟧` and
`⟦singleBlockActionLMatrix WF VA₁ WA₁⟧`.
Source: GLM23, `arXiv:2203.12563v3`, §5; SPC11, §II.F.2. -/
theorem FusionPointwiseNormalMPSGroundPath.exists_continuous_orbit_path :
    ∃ Lpath : unitInterval → SingleBlockLSymbols Nf m,
      Lpath 0 = singleBlockActionLMatrix WF VA₀ WA₀ ∧
      Lpath 1 = singleBlockActionLMatrix WF VA₁ WA₁ ∧
      (∀ t : unitInterval, Lpath t ∈ RealizedSingleBlockLSymbols O WF m) ∧
      Continuous (fun t ↦ Quotient.mk (SingleBlockLSymbolGaugeEquiv.setoid Nf m) (Lpath t)) := by
  obtain ⟨Lpath, h0, h1, hReal, hSub⟩ :=
    Q.exists_regauged_subsequence_path hχ VF WF hF hA₀ hA₁ hEnd₀ hEnd₁ hAct₀ hAct₁
  refine ⟨Lpath, h0, h1, hReal, continuous_iff_continuousAt.mpr fun t₀ ↦ ?_⟩
  rw [ContinuousAt, tendsto_nhds]; intro U hU ht₀
  have hUpre : IsOpen (Quotient.mk (SingleBlockLSymbolGaugeEquiv.setoid Nf m) ⁻¹' U) :=
    isOpen_coinduced.mp hU
  by_contra hNot
  obtain ⟨x, hx, hBad⟩ := exists_seq_forall_of_frequently (not_eventually.mp hNot)
  obtain ⟨ρ, G, _, hTend⟩ := hSub t₀ x hx
  obtain ⟨n, hn⟩ := (hTend.eventually (hUpre.mem_nhds ht₀)).exists
  have hEq : Quotient.mk (SingleBlockLSymbolGaugeEquiv.setoid Nf m)
        (regaugeSingleBlockLSymbols (G n) (Lpath (x (ρ n)))) =
      Quotient.mk (SingleBlockLSymbolGaugeEquiv.setoid Nf m) (Lpath (x (ρ n))) :=
    Quotient.sound ⟨G n, rfl⟩
  have hn' : Quotient.mk (SingleBlockLSymbolGaugeEquiv.setoid Nf m)
      (regaugeSingleBlockLSymbols (G n) (Lpath (x (ρ n)))) ∈ U := hn
  rw [hEq] at hn'
  exact hBad (ρ n) hn'

/-- **Varying-bond pointwise-normal gauge-class invariance under local orbit openness (local
Ocneanu rigidity):** whenever a gauge-invariant set `S ⊆ SingleBlockLSymbols Nf m` containing
`RealizedSingleBlockLSymbols O WF m` satisfies `LocallyRigidSingleBlockLSymbols S`, the endpoints
of any `FusionPointwiseNormalMPSGroundPath` have gauge-equivalent single-block action `L`-matrices.
Source: GLM23, `arXiv:2203.12563v3`, §5 (line 1551); SPC11, §II.F.2. -/
theorem FusionPointwiseNormalMPSGroundPath.singleBlockLSymbolGaugeEquiv_endpoints_of_locallyRigid
    {S : Set (SingleBlockLSymbols Nf m)} (hSub : RealizedSingleBlockLSymbols O WF m ⊆ S)
    (hRigid : LocallyRigidSingleBlockLSymbols S) :
    SingleBlockLSymbolGaugeEquiv
      (singleBlockActionLMatrix WF VA₀ WA₀) (singleBlockActionLMatrix WF VA₁ WA₁) := by
  obtain ⟨Lpath, h0, h1, hReal, hSeq⟩ :=
    Q.exists_regauged_subsequence_path hχ VF WF hF hA₀ hA₁ hEnd₀ hEnd₁ hAct₀ hAct₁
  obtain ⟨hInv, hOpen⟩ := hRigid
  have hLocal : ∀ t₀ : unitInterval, ∀ᶠ t in 𝓝 t₀,
      SingleBlockLSymbolGaugeEquiv (Lpath t) (Lpath t₀) := by
    intro t₀; obtain ⟨U, hUopen, hLt₀, hUorb⟩ := hOpen (Lpath t₀) (hSub (hReal t₀))
    by_contra hNot
    obtain ⟨x, hx, hBad⟩ := exists_seq_forall_of_frequently (not_eventually.mp hNot)
    obtain ⟨ρ, G, _, hTend⟩ := hSeq t₀ x hx
    obtain ⟨n, hn⟩ := (hTend.eventually (hUopen.mem_nhds hLt₀)).exists
    have hEq := hUorb _ ⟨hInv (G n) _ (hSub (hReal (x (ρ n)))), hn⟩
    have hReg : SingleBlockLSymbolGaugeEquiv
        (regaugeSingleBlockLSymbols (G n) (Lpath (x (ρ n)))) (Lpath (x (ρ n))) := ⟨G n, rfl⟩
    exact hBad (ρ n) (hReg.symm.trans hEq)
  let C : Set unitInterval := { t | SingleBlockLSymbolGaugeEquiv (Lpath t) (Lpath 0) }
  have hCopen : IsOpen C := isOpen_iff_mem_nhds.mpr fun t₀ ht₀ ↦
    (hLocal t₀).mono fun t ht ↦ ht.trans ht₀
  have hCclosed : IsClosed C := isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun t₀ ht₀ ↦
    (hLocal t₀).mono fun t ht htC ↦ ht₀ (ht.symm.trans htC))
  have h10 : SingleBlockLSymbolGaugeEquiv (Lpath 1) (Lpath 0) := by
    have hCuniv :=
      IsClopen.eq_univ ⟨hCclosed, hCopen⟩ ⟨0, SingleBlockLSymbolGaugeEquiv.refl _⟩
    change (1 : unitInterval) ∈ C; rw [hCuniv]; trivial
  rw [h0, h1] at h10; exact h10.symm

/-- `MPOTensor.ActionLMatrixGaugeEquiv` form of
`FusionPointwiseNormalMPSGroundPath.singleBlockLSymbolGaugeEquiv_endpoints_of_locallyRigid`. -/
theorem FusionPointwiseNormalMPSGroundPath.actionLMatrixGaugeEquiv_endpoints_of_locallyRigid
    {S : Set (SingleBlockLSymbols Nf m)} (hSub : RealizedSingleBlockLSymbols O WF m ⊆ S)
    (hRigid : LocallyRigidSingleBlockLSymbols S) :
    ActionLMatrixGaugeEquiv (D₀ := fun _ : Fin 1 ↦ D₀) (D₁ := fun _ : Fin 1 ↦ D₁)
      (M := fun a _ _ ↦ m a) WF (fun a _ _ ↦ VA₀ a) (fun a _ _ ↦ WA₀ a)
      WF (fun a _ _ ↦ VA₁ a) (fun a _ _ ↦ WA₁ a) :=
  (singleBlockLSymbolGaugeEquiv_iff_actionLMatrixGaugeEquiv WF VA₀ WA₀ WF VA₁ WA₁).mp
    (Q.singleBlockLSymbolGaugeEquiv_endpoints_of_locallyRigid hχ VF WF hF hA₀ hA₁
      hEnd₀ hEnd₁ hAct₀ hAct₁ hSub hRigid)

end PathInvarianceTheorems

end OrbitPathInvariance

end MPSTensor.MPOSymmetry
