/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.Anomaly.MPOPointwiseGroundPathClass
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionPointwiseSequenceStability

/-!
# Varying-bond pointwise-normal phase invariance for general fusion-category MPO symmetries

Extends varying-bond, non-differentiable, non-continuous-tensor pointwise-normal exact-MPS phase
invariance from multiplicity-one finite groups to general finite fusion-category MPO symmetries
with arbitrary fusion multiplicities `Nf a b c : ℕ` and arbitrary single-block action
multiplicities `m a : ℕ`:

1. **General fusion pointwise-normal ground paths:** `FusionMPOSymmetricGappedPath` and
   `FusionPointwiseNormalMPSGroundPath` formulate uniformly gapped MPO-symmetric nearest-neighbour
   paths whose periodic ground lines (`N ≥ 2`) are spanned at every `γ ∈ [0, 1]` by normal MPS
   tensors of uniformly bounded bond dimension carrying exact biorthogonal action decompositions
   (with no constancy of bond dimension or action multiplicities, no continuity or differentiability
   of tensors or action maps, and no length-one assumptions).
2. **Uniform transfer bound and multiplicity invariance:**
   `exists_uniform_unital_normal_transfer_bound`, `mpo_eigenvalue_const`,
   `actionMultiplicity_eq_of_zero`, and `exists_nat_multiplicity_const_of_scalar_eigenvalue` derive
   a uniform non-unit transfer spectral bound `q < 1`, propagate periodic MPO eigenvalues to all
   `γ ∈ [0, 1]` and all `N ≥ 1`, and force constancy of the action multiplicities `m a`.
3. **Unconditional orbit-space path continuity and local-rigidity invariance:**
   `exists_regauged_subsequence_path` and `exists_continuous_orbit_path` show unconditionally that
   every `FusionPointwiseNormalMPSGroundPath` induces a continuous path in the quotient orbit space
   `SingleBlockLSymbolOrbit Nf m` connecting the endpoint `L`-symbol gauge classes. Under local
   orbit openness (`LocallyRigidSingleBlockLSymbols`, encoding local Ocneanu rigidity — in
   particular whenever a gauge-invariant solution set has finitely many closed orbits),
   `singleBlockLSymbolGaugeEquiv_endpoints_of_locallyRigid` and
   `actionLMatrixGaugeEquiv_endpoints_of_locallyRigid` conclude exact `ActionLMatrixGaugeEquiv`.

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

open scoped Matrix.Norms.L2Operator

/-- A nearest-neighbour translation-invariant uniformly gapped interaction path on `Fin d`
commuting with a finite MPO symmetry family `O : ∀ a : Fin r, MPOTensor d (χ a)` on every
periodic ring of length `N ≥ 2`.
Source: GLM23, `arXiv:2203.12563v3`, §5 (`defphase`, lines 1240–1273); SPC11, §II.C.2. -/
structure FusionMPOSymmetricGappedPath {r d : ℕ} {χ : Fin r → ℕ}
    (O : ∀ a : Fin r, MPOTensor d (χ a)) (h₀ h₁ : MPOTensor.ChainOperator d 2) where
  interaction : ℝ → MPOTensor.ChainOperator d 2
  interaction_zero : interaction 0 = h₀
  interaction_one : interaction 1 = h₁
  hermitian : ∀ γ ∈ Set.Icc (0 : ℝ) 1, (interaction γ).IsHermitian
  norm_le_one : ∀ γ ∈ Set.Icc (0 : ℝ) 1, ‖interaction γ‖ ≤ 1
  continuous : ContinuousOn interaction (Set.Icc (0 : ℝ) 1)
  gap : ∃ δ : ℝ, 0 < δ ∧ ∀ γ ∈ Set.Icc (0 : ℝ) 1,
    ∀ (N : ℕ) (_hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩; ∃ E : ℝ,
      IsGapped (Interaction.translationInvariant N (interaction γ)).hamiltonian E δ
  symmetric : ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ a : Fin r,
    ∀ (N : ℕ) (_hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      Commute (Interaction.translationInvariant N (interaction γ)).hamiltonian (mpo (O a) N)

/-- Forget the zero-energy ground-state normalization of `MPOSymmetricGappedInteractionPath` to
obtain a `FusionMPOSymmetricGappedPath`. -/
def MPOSymmetricGappedInteractionPath.toFusionGappedPath {r d : ℕ} {χ : Fin r → ℕ}
    {O : ∀ a : Fin r, MPOTensor d (χ a)} {h₀ h₁ : MPOTensor.ChainOperator d 2}
    (P : MPOSymmetricGappedInteractionPath O h₀ h₁) :
    FusionMPOSymmetricGappedPath O h₀ h₁ :=
  ⟨P.interaction, P.interaction_zero, P.interaction_one, P.hermitian, P.norm_le_one, P.continuous,
    let ⟨δ, hδ, h⟩ := P.gap
    ⟨δ, hδ, fun γ hγ N hN ↦ ⟨0, h γ hγ N hN⟩⟩, P.symmetric⟩

/-- A pointwise bounded-bond normal exact-MPS realization of the unique ground lines of a
`FusionMPOSymmetricGappedPath` for ring lengths `N ≥ 2`, with exact biorthogonal single-block
action decompositions at each parameter `γ ∈ [0, 1]`. Neither constancy of the bond dimension or
action multiplicities nor continuity or differentiability of tensors or action maps is assumed.
Source: GLM23, `arXiv:2203.12563v3`, §5 (lines 1269–1273 and 1551); SPC11, §II.F.2. -/
structure FusionPointwiseNormalMPSGroundPath {r d : ℕ} {χ : Fin r → ℕ}
    {O : ∀ a : Fin r, MPOTensor d (χ a)} {h₀ h₁ : MPOTensor.ChainOperator d 2}
    (P : FusionMPOSymmetricGappedPath O h₀ h₁) where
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

end FusionGroundPathDefs

/-! ### Uniform transfer bound and automatic multiplicity invariance -/

section TransferAndMultiplicity

private def trivialUnitGroupFamily (d : ℕ) : MPOTensor.GroupFamily Unit (Fin d) where
  bondDim _ := 1
  bondDim_pos _ := Nat.one_pos
  tensor _ p := if p.1 = p.2 then 1 else 0

private theorem mpo_trivialUnitGroupFamily_eq_one (d N : ℕ) :
    mpo ((trivialUnitGroupFamily d).tensor ()) N = 1 := by
  let T : MPOTensor d 1 := (trivialUnitGroupFamily d).tensor ()
  have hprod : ∀ (u v : List (Fin d)), u.length = v.length →
      MPOTensor.evalWord T u v = if u = v then 1 else 0 := by
    intro u v huv; induction u generalizing v with
    | nil => cases v <;> simp [MPOTensor.evalWord] at huv ⊢
    | cons a u ih =>
      cases v with
      | nil => simp at huv
      | cons b v =>
        simp only [MPOTensor.evalWord, List.cons.injEq]
        rw [ih v (Nat.succ.inj huv)]
        change (if a = b then (1 : Matrix (Fin 1) (Fin 1) ℂ) else 0) *
            (if u = v then (1 : Matrix (Fin 1) (Fin 1) ℂ) else 0) =
          if a = b ∧ u = v then (1 : Matrix (Fin 1) (Fin 1) ℂ) else 0
        by_cases hab : a = b <;> by_cases huv' : u = v <;> simp [hab, huv']
  ext σ τ
  change Matrix.trace (MPOTensor.evalWord T (List.ofFn σ) (List.ofFn τ)) =
    (1 : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ) σ τ
  rw [hprod (List.ofFn σ) (List.ofFn τ) (by simp), Matrix.one_apply]
  by_cases hst : σ = τ
  · subst hst; simp
  · have hne : List.ofFn σ ≠ List.ofFn τ := fun h ↦
      hst (funext fun i ↦ by simpa using congrArg (fun l ↦ l[i.val]?) h)
    rw [ite_eq_right hne, ite_eq_right hst, Matrix.trace_zero]

private theorem mpv_ne_zero_of_isUniqueGroundLine {d D N : ℕ} (hN : 2 ≤ N)
    {h : MPOTensor.ChainOperator d 2} {A : MPSTensor d D} (hGL : IsUniqueGroundLine h A) :
    (mpv A : (Fin N → Fin d) → ℂ) ≠ 0 := by
  have : NeZero N := ⟨by omega⟩; obtain ⟨E, hEmem, _, hline⟩ := hGL N hN; intro hzero
  obtain ⟨x, hxmem, hxne⟩ :=
    (Matrix.hasEigenvalue_toEuclideanLin_iff_mem_spectrum.mpr hEmem).exists_hasEigenvector
  have hxker : x ∈ LinearMap.ker (Matrix.toEuclideanLin
      ((Interaction.translationInvariant N h).hamiltonian - (E : ℂ) • 1)) := by
    rw [LinearMap.mem_ker, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      Matrix.toLpLin_one, LinearMap.id_apply, sub_eq_zero]
    exact Module.End.mem_eigenspace_iff.mp hxmem
  rw [hline, hzero, map_zero] at hxker; exact hxne (by simpa using hxker)

private theorem span_mpv_eq_of_isUniqueGroundLine {d D₀ D₁ N : ℕ} (hN : 2 ≤ N)
    {h : MPOTensor.ChainOperator d 2} {A₀ : MPSTensor d D₀} {A₁ : MPSTensor d D₁}
    (h₀ : IsUniqueGroundLine h A₀) (h₁ : IsUniqueGroundLine h A₁) :
    Submodule.span ℂ {(mpv A₀ : (Fin N → Fin d) → ℂ)} =
      Submodule.span ℂ {(mpv A₁ : (Fin N → Fin d) → ℂ)} := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨E₀, hE₀mem, hE₀min, hline₀⟩ := h₀ N hN
  obtain ⟨E₁, hE₁mem, hE₁min, hline₁⟩ := h₁ N hN
  have hEq : E₀ = E₁ := le_antisymm
    (by simpa only [Complex.ofReal_re] using hE₀min _ hE₁mem)
    (by simpa only [Complex.ofReal_re] using hE₁min _ hE₀mem)
  subst hEq
  have hmap := congrArg
    (Submodule.map (WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)).toLinearMap)
    (hline₀.symm.trans hline₁)
  simpa only [Submodule.map_span, Set.image_singleton, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply] using hmap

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
    {h₀ h₁ : MPOTensor.ChainOperator d 2} {P : FusionMPOSymmetricGappedPath O h₀ h₁}
    (Q : FusionPointwiseNormalMPSGroundPath P) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧
      ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ D : ℕ, 0 < D →
      ∀ A : MPSTensor d D, Kraus.IsNormal A → Kraus.IsUnital A →
      IsUniqueGroundLine (P.interaction γ) A →
      ∀ z ∈ spectrum ℂ (Kraus.transferMap A), z ≠ 1 → ‖z‖ ≤ q := by
  let Ptriv : TNLean.MPS.MPOExactGroundPathClass.MPOSymmetricGappedInteractionPath
      (trivialUnitGroupFamily d) h₀ h₁ :=
    ⟨P.interaction, P.interaction_zero, P.interaction_one, P.hermitian, P.norm_le_one,
      P.continuous, P.gap, fun _ _ g N _ ↦ by
        obtain rfl : g = () := rfl
        rw [mpo_trivialUnitGroupFamily_eq_one]; exact Commute.one_right _⟩
  let Qtriv : MPOPointwiseNormalMPSGroundPath Ptriv :=
    ⟨Q.bondDimension, Q.bondDimension_pos, fun γ hγ ↦ by
      obtain ⟨D, hD, hB, A, _, _, _, hN, hGL, _⟩ := Q.normal_ground_line γ hγ
      exact ⟨D, hD, hB, A, hN, hGL⟩⟩
  exact Qtriv.exists_uniform_unital_normal_transfer_bound

/-- If the initial endpoint ground-line representative `A₀` of a
`FusionPointwiseNormalMPSGroundPath` is an eigenvector of `mpo (O a) N` with eigenvalue `(m : ℂ)`
for all `N ≥ 2`, then every ground-line representative at every `t ∈ [0, 1]` has the same
eigenvalue `(m : ℂ)` at all positive ring lengths `N ≥ 1`.
Source: GLM23, `arXiv:2203.12563v3`, lines 567–568 and §5. -/
theorem FusionPointwiseNormalMPSGroundPath.mpo_eigenvalue_const
    {r d D₀ : ℕ} {χ : Fin r → ℕ} {O : ∀ a : Fin r, MPOTensor d (χ a)}
    {h₀ h₁ : MPOTensor.ChainOperator d 2} {P : FusionMPOSymmetricGappedPath O h₀ h₁}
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
      (span_mpv_eq_of_isUniqueGroundLine hN hEnd₀' (hAγGL 0)) (hEig₀ N hN)
  have hv0ne : v 0 ≠ 0 := fun hz ↦ mpv_ne_zero_of_isUniqueGroundLine hN (hAγGL 0) (by
    simpa [v] using congrArg (WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)) hz)
  have hv0 : Matrix.toEuclideanLin W (v 0) = (m : ℂ) • v 0 :=
    (WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)).injective (by simpa [v] using hW0)
  have hlam_eq : lam = (m : ℂ) :=
    smul_left_injective ℂ hv0ne (by dsimp only; rw [← hlam 0, hv0])
  have hWt : W *ᵥ (mpv (Aγ t) : (Fin N → Fin d) → ℂ) = (m : ℂ) • mpv (Aγ t) := by
    have hvt := hlam t; rw [hlam_eq] at hvt
    simpa [v] using congrArg (WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)) hvt
  exact LinearMap.map_eq_smul_of_span_singleton_eq (Matrix.toLin' W) (mpv (Aγ t)) (mpv A) (m : ℂ)
    (span_mpv_eq_of_isUniqueGroundLine hN (hAγGL t) hGLt) hWt

/-- **Automatic constancy of single-block action multiplicities along a
`FusionPointwiseNormalMPSGroundPath`:** if the initial endpoint `A₀` has exact biorthogonal action
multiplicity `m : Fin r → ℕ`, then every ground-line representative along `[0, 1]` with an exact
biorthogonal action decomposition of multiplicity `m'` satisfies `m' = m`.
Source: GLM23, `arXiv:2203.12563v3`, §5. -/
theorem FusionPointwiseNormalMPSGroundPath.actionMultiplicity_eq_of_zero
    {r d D₀ : ℕ} {χ : Fin r → ℕ} {O : ∀ a : Fin r, MPOTensor d (χ a)}
    {h₀ h₁ : MPOTensor.ChainOperator d 2} {P : FusionMPOSymmetricGappedPath O h₀ h₁}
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
      (mpv_ne_zero_of_isUniqueGroundLine (by norm_num) hGLt) (h2.symm.trans h1)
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

private theorem normal_unital_simple_fixed' {d D : ℕ} [NeZero D] {A : MPSTensor d D}
    (hA : Kraus.IsNormal A) (hAU : Kraus.IsUnital A) :
    Module.finrank ℂ (Module.End.eigenspace (Kraus.transferMap A) 1) = 1 ∧
      (Kraus.transferMap A).charpoly.rootMultiplicity 1 = 1 := by
  have hdim : Module.finrank ℂ (Module.End.eigenspace (Kraus.transferMap A) 1) = 1 :=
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
    {P : FusionMPOSymmetricGappedPath O h₀ h₁} (Q : FusionPointwiseNormalMPSGroundPath P)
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
  have hSimple := (normal_unital_simple_fixed' hB₀ hB₀U).2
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

/-- The `GL`-invariant set of single-block action `L`-symbols realized by positive-dimensional
normal MPS tensors carrying exact biorthogonal action decompositions under `O` of multiplicity `m`.
Source: GLM23, `arXiv:2203.12563v3`, §§3 and 5. -/
def RealizedSingleBlockLSymbols {r d : ℕ} {χ : Fin r → ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ}
    (O : ∀ a : Fin r, MPOTensor d (χ a))
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (m : Fin r → ℕ) : Set (SingleBlockLSymbols Nf m) :=
  { L | ∃ (D : ℕ) (_ : 0 < D) (A : MPSTensor d D)
      (VA : ∀ a, Fin (m a) → Matrix (Fin D) (Fin (χ a * D)) ℂ)
      (WA : ∀ a, Fin (m a) → Matrix (Fin (χ a * D)) (Fin D) ℂ),
      Kraus.IsNormal A ∧
      (∀ a, IsBiorthogonalDecomposition (actTensor (O a) A) (fun _ : Fin (m a) ↦ A)
        (VA a) (WA a)) ∧
      L = singleBlockActionLMatrix WF VA WA }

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
    exact hnot ((hFeq i).symm.subset ⟨hL, hLF⟩).2
  · obtain ⟨i, hi⟩ := hCover L' hL'S
    by_cases hEq : SingleBlockLSymbolGaugeEquiv L (reps i)
    · exact hi.trans hEq.symm
    · exfalso; apply hL'U
      simp only [K, Set.mem_iUnion, bad, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨i, hEq, ((hFeq i).subset ⟨hL'S, hi⟩).2⟩

private theorem exists_faithful_adjoint_density' {d D : ℕ} [NeZero D] {A : MPSTensor d D}
    (hA : Kraus.IsNormal A) (hAU : Kraus.IsUnital A) :
    ∃ σ : Matrix (Fin D) (Fin D) ℂ,
      σ.PosDef ∧ σ.trace = 1 ∧ Kraus.adjointMap A σ = σ := by
  have hIrr : Kraus.IsIrreducibleFamily A := isIrreducibleFamily_of_isNormal A hA
  have hLetter : ∃ i, A i ≠ 0 := by
    by_contra! hZero; have hOne := Kraus.map_one_of_isUnital A hAU
    simp only [Kraus.map_apply, hZero, Matrix.zero_mul, Finset.sum_const_zero] at hOne
    exact one_ne_zero hOne.symm
  obtain ⟨Λ, r, hΛ, _, hEig⟩ := Kraus.exists_posDef_adjoint_eigenvector A
    (Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily A hIrr) hLetter
  have hTrace := Kraus.trace_mul_mapLM_adjoint A rfl Λ 1
  have hNorm : Kraus.transferMap A 1 = 1 := Kraus.map_one_of_isUnital A hAU
  have hPos : 0 < Λ.trace := hΛ.trace_pos
  have hr : (r : ℂ) = 1 := mul_right_cancel₀ hPos.ne' (by
    simpa [hNorm, hEig, Matrix.trace_smul, smul_eq_mul] using hTrace.symm)
  have hFix : Kraus.adjointMap A Λ = Λ := by
    simpa only [Kraus.mapLM_apply, Kraus.map_apply, Kraus.adjointMap_apply,
      Matrix.conjTranspose_conjTranspose, hr, one_smul] using hEig
  exact ⟨(Λ.trace)⁻¹ • Λ, hΛ.smul (inv_pos.mpr hPos),
    by rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ hPos.ne'],
    by rw [Kraus.adjointMap_smul, hFix]⟩

private theorem dim_eq_of_same_ground_line_unital_normal {d D₀ D₁ : ℕ}
    [NeZero D₀] [NeZero D₁]
    {h : MPOTensor.ChainOperator d 2} {B₀ : MPSTensor d D₀} {B₁ : MPSTensor d D₁}
    (hB₀ : Kraus.IsNormal B₀) (hB₁ : Kraus.IsNormal B₁)
    (hB₀U : Kraus.IsUnital B₀) (hB₁U : Kraus.IsUnital B₁)
    (hGL₀ : IsUniqueGroundLine h B₀) (hGL₁ : IsUniqueGroundLine h B₁)
    (q : ℝ) (hq : 0 ≤ q) (hqOne : q < 1)
    (hSpec₀ : ∀ z ∈ spectrum ℂ (Kraus.transferMap B₀), z ≠ 1 → ‖z‖ ≤ q)
    (hSpec₁ : ∀ z ∈ spectrum ℂ (Kraus.transferMap B₁), z ≠ 1 → ‖z‖ ≤ q) :
    D₀ = D₁ := by
  have hDim₀ := (normal_unital_simple_fixed' hB₀ hB₀U).1
  have hDim₁ := (normal_unital_simple_fixed' hB₁ hB₁U).1
  have hNorm₀ :=
    norm_mpvState_tendsto_one_of_transfer_spectrum B₀ hB₀U hDim₀ q hq hqOne hSpec₀
  have hNorm₁ :=
    norm_mpvState_tendsto_one_of_transfer_spectrum B₁ hB₁U hDim₁ q hq hqOne hSpec₁
  have hBound : ∀ᶠ N in atTop, ‖mpvState B₀ N‖ ≤ (2 : ℝ) :=
    ((tendsto_order.mp hNorm₀).2 2 (by norm_num)).mono fun _ h ↦ h.le
  have hSpan : ∀ᶠ N in atTop, Submodule.span ℂ {(mpv B₀ : (Fin N → Fin d) → ℂ)} =
      Submodule.span ℂ {(mpv B₁ : (Fin N → Fin d) → ℂ)} :=
    (eventually_ge_atTop 2).mono fun N hN ↦ span_mpv_eq_of_isUniqueGroundLine hN hGL₀ hGL₁
  have hOverlap := norm_mpvOverlap_tendsto_one_of_eventual_span_eq B₀ B₁ hSpan hNorm₀ hNorm₁
  obtain ⟨τ₀, hτ₀, _, hτ₀fix⟩ := exists_faithful_adjoint_density' hB₀ hB₀U
  obtain ⟨τ₁, hτ₁, hτ₁tr, hτ₁fix⟩ := exists_faithful_adjoint_density' hB₁ hB₁U
  have hSupp1 : (1 : Matrix (Fin D₁) (Fin D₁) ℂ) * (1 : Matrix (Fin D₁) (Fin D₁) ℂ)ᴴ =
      hτ₁.posSemidef.supportProj := by
    rw [Matrix.conjTranspose_one, Matrix.mul_one, hτ₁.supportProj_eq_one]
  exact (exists_dim_eq_gaugePhase_of_unital_stationary_support_overlap B₀ B₁ B₁
    (isIrreducibleFamily_of_isNormal B₀ hB₀) τ₀ hτ₀ hτ₀fix hB₁U hDim₁
    τ₁ hτ₁.posSemidef hτ₁fix
    hτ₁tr (1 : Matrix (Fin D₁) (Fin D₁) ℂ) (by simp [Matrix.IsIsometry]) hSupp1
    (fun _ ↦ by simp) q hq hqOne hSpec₁ 2 hBound hOverlap).2.1

private theorem isUniqueGroundLine_of_samePositiveMpvRay {d D₀ D₁ : ℕ}
    {h : MPOTensor.ChainOperator d 2} {A : MPSTensor d D₀} {B : MPSTensor d D₁}
    (hGL : IsUniqueGroundLine h A) (hRay : SamePositiveMpvRay A B) :
    IsUniqueGroundLine h B := fun N hN ↦ by
  have : NeZero N := ⟨by omega⟩; obtain ⟨E, hEmem, hEmin, hline⟩ := hGL N hN
  refine ⟨E, hEmem, hEmin, hline.trans ?_⟩
  have hmap := congrArg
    (Submodule.map (WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)).symm.toLinearMap)
    (hRay N (by omega))
  simpa only [Submodule.map_span, Set.image_singleton, LinearEquiv.coe_toLinearMap] using hmap

section PathInvarianceTheorems

open scoped Matrix.Norms.Frobenius

private theorem transfer_limit_eigenspace_and_spectrum' {d k : ℕ} [NeZero k]
    (B : ℕ → MPSTensor d k) (b : MPSTensor d k) (hB : Tendsto B atTop (𝓝 b))
    (hBnorm : ∀ n, Kraus.IsNormal (B n)) (hBU : ∀ n, Kraus.IsUnital (B n))
    (q : ℝ) (hqOne : q < 1)
    (hSpecB : ∀ n, ∀ z ∈ spectrum ℂ (Kraus.transferMap (B n)), z ≠ 1 → ‖z‖ ≤ q) :
    Module.finrank ℂ (Module.End.eigenspace (Kraus.transferMap b) 1) = 1 ∧
      ∀ z ∈ spectrum ℂ (Kraus.transferMap b), z ≠ 1 → ‖z‖ ≤ q := by
  let f : ℕ → Matrix (Fin k) (Fin k) ℂ →L[ℂ] Matrix (Fin k) (Fin k) ℂ :=
    fun n ↦ (Kraus.transferMap (B n)).toContinuousLinearMap
  let f₀ : Matrix (Fin k) (Fin k) ℂ →L[ℂ] Matrix (Fin k) (Fin k) ℂ :=
    (Kraus.transferMap b).toContinuousLinearMap
  have hcont : Continuous
      (fun A : MPSTensor d k ↦ (Kraus.transferMap A).toContinuousLinearMap) := by
    refine continuous_clm_apply.mpr fun X ↦ ?_
    change Continuous (fun A : MPSTensor d k ↦ ∑ i : Fin d, A i * X * (A i)ᴴ)
    fun_prop
  have hf : Tendsto f atTop (𝓝 f₀) := hcont.continuousAt.tendsto.comp hB
  have hFix : ∀ n, f n 1 = 1 := fun n ↦ Kraus.map_one_of_isUnital _ (hBU n)
  have hSimple : ∀ n, (Kraus.transferMap (B n)).charpoly.rootMultiplicity 1 = 1 :=
    fun n ↦ (normal_unital_simple_fixed' (hBnorm n) (hBU n)).2
  have hDim : Module.finrank ℂ (Module.End.eigenspace (Kraus.transferMap b) 1) = 1 := by
    have hEq := ContinuousLinearMap.eigenspace_one_limit_eq_span_of_uniform_spectrum_bound
      f f₀ hf (1 : Matrix (Fin k) (Fin k) ℂ) one_ne_zero hFix hSimple q hqOne hSpecB
    change Module.End.eigenspace (Kraus.transferMap b) 1 =
      Submodule.span ℂ {(1 : Matrix (Fin k) (Fin k) ℂ)} at hEq
    rw [hEq]; exact finrank_span_singleton one_ne_zero
  exact ⟨hDim, ContinuousLinearMap.spectrum_limit_norm_le_of_uniform_nontrivial_bound
    f f₀ hf 1 one_ne_zero hFix hSimple q hSpecB⟩

private theorem exists_reindexed_exact_action {r d D E : ℕ} {χ : Fin r → ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    {O : ∀ a : Fin r, MPOTensor d (χ a)}
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (hDim : D = E) (A : MPSTensor d D) (hA : Kraus.IsNormal A) (hAU : Kraus.IsUnital A)
    (q : ℝ) (hSpec : ∀ z ∈ spectrum ℂ (Kraus.transferMap A), z ≠ 1 → ‖z‖ ≤ q)
    {VA : ∀ a, Fin (m a) → Matrix (Fin D) (Fin (χ a * D)) ℂ}
    {WA : ∀ a, Fin (m a) → Matrix (Fin (χ a * D)) (Fin D) ℂ}
    (hAct : ∀ a, IsBiorthogonalDecomposition (actTensor (O a) A) (fun _ : Fin (m a) ↦ A)
      (VA a) (WA a)) :
    ∃ (B : MPSTensor d E)
      (VB : ∀ a, Fin (m a) → Matrix (Fin E) (Fin (χ a * E)) ℂ)
      (WB : ∀ a, Fin (m a) → Matrix (Fin (χ a * E)) (Fin E) ℂ),
      Kraus.IsNormal B ∧ Kraus.IsUnital B ∧
      (∀ N : ℕ, 2 ≤ N → Submodule.span ℂ {(mpv B : (Fin N → Fin d) → ℂ)} =
        Submodule.span ℂ {(mpv A : (Fin N → Fin d) → ℂ)}) ∧
      (∀ z ∈ spectrum ℂ (Kraus.transferMap B), z ≠ 1 → ‖z‖ ≤ q) ∧
      (∀ a, IsBiorthogonalDecomposition (actTensor (O a) B) (fun _ : Fin (m a) ↦ B)
        (VB a) (WB a)) ∧
      singleBlockActionLMatrix WF VB WB = singleBlockActionLMatrix WF VA WA := by
  subst hDim; exact ⟨A, VA, WA, hA, hAU, fun _ _ ↦ rfl, hSpec, hAct, rfl⟩

variable {r d D₀ D₁ : ℕ} [NeZero D₀] [NeZero D₁] {χ : Fin r → ℕ}
  {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
  {O : ∀ a : Fin r, MPOTensor d (χ a)} (hχ : ∀ a, 0 < χ a)
  (VF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
  (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
  (hF : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
    (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O q.1)
    (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2))
  {h₀ h₁ : MPOTensor.ChainOperator d 2} {P : FusionMPOSymmetricGappedPath O h₀ h₁}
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
  obtain ⟨q, hq, hqOne, hTransfer⟩ := Q.exists_uniform_unital_normal_transfer_bound
  have hUnitalEnd : ∀ {De : ℕ} [NeZero De] {Ae : MPSTensor d De} (hAe : Kraus.IsNormal Ae)
      {te : unitInterval} (hGLe : IsUniqueGroundLine (P.interaction te) Ae)
      {VAe : ∀ a, Fin (m a) → Matrix (Fin De) (Fin (χ a * De)) ℂ}
      {WAe : ∀ a, Fin (m a) → Matrix (Fin (χ a * De)) (Fin De) ℂ}
      (_hActe : ∀ a, IsBiorthogonalDecomposition (actTensor (O a) Ae) (fun _ : Fin (m a) ↦ Ae)
        (VAe a) (WAe a)),
      De ≤ Q.bondDimension ∧ ∃ (Be : MPSTensor d De)
        (VBe : ∀ a, Fin (m a) → Matrix (Fin De) (Fin (χ a * De)) ℂ)
        (WBe : ∀ a, Fin (m a) → Matrix (Fin (χ a * De)) (Fin De) ℂ),
        Kraus.IsNormal Be ∧ Kraus.IsUnital Be ∧ IsUniqueGroundLine (P.interaction te) Be ∧
        (∀ a, IsBiorthogonalDecomposition (actTensor (O a) Be) (fun _ : Fin (m a) ↦ Be)
          (VBe a) (WBe a)) ∧
        singleBlockActionLMatrix WF VBe WBe = singleBlockActionLMatrix WF VAe WAe := by
    intro De _ Ae hAe te hGLe VAe WAe hActe
    obtain ⟨Be, hBe, hBeU, hGPe, hRaye⟩ := exists_unital_normal_of_normal hAe
    obtain ⟨VBe, WBe, hActBe, hLBe⟩ :=
      exists_exact_action_lMatrix_eq_of_gaugePhaseEquiv WF hActe hGPe
    have hGLBe := isUniqueGroundLine_of_samePositiveMpvRay hGLe hRaye
    obtain ⟨Dt, hDt, hBoundt, At, _, _, _, hAt, hGLt, _⟩ := Q.normal_ground_line te te.property
    let : NeZero Dt := ⟨hDt.ne'⟩
    obtain ⟨Bt, hBt, hBtU, _, hRayt⟩ := exists_unital_normal_of_normal hAt
    have hGLBt := isUniqueGroundLine_of_samePositiveMpvRay hGLt hRayt
    have hDeq : De = Dt := dim_eq_of_same_ground_line_unital_normal hBe hBt hBeU hBtU hGLBe hGLBt
      q hq.le hqOne (hTransfer te te.property De (NeZero.pos De) Be hBe hBeU hGLBe)
      (hTransfer te te.property Dt hDt Bt hBt hBtU hGLBt)
    exact ⟨hDeq ▸ hBoundt, Be, VBe, WBe, hBe, hBeU, hGLBe, hActBe, hLBe⟩
  have hEnd₀' : IsUniqueGroundLine (P.interaction (0 : unitInterval)) A₀ := by
    change IsUniqueGroundLine (P.interaction 0) A₀; rw [P.interaction_zero]; exact hEnd₀
  have hEnd₁' : IsUniqueGroundLine (P.interaction (1 : unitInterval)) A₁ := by
    change IsUniqueGroundLine (P.interaction 1) A₁; rw [P.interaction_one]; exact hEnd₁
  obtain ⟨hBnd₀, B₀, VB₀, WB₀, hB₀n, hB₀U, hB₀GL, hB₀Act, hL₀⟩ :=
    hUnitalEnd hA₀ hEnd₀' hAct₀
  obtain ⟨hBnd₁, B₁, VB₁, WB₁, hB₁n, hB₁U, hB₁GL, hB₁Act, hL₁⟩ :=
    hUnitalEnd hA₁ hEnd₁' hAct₁
  have hPointData : ∀ t : unitInterval, ∃ D : ℕ, 0 < D ∧ D ≤ Q.bondDimension ∧
      ∃ (B : MPSTensor d D)
        (VB : ∀ a, Fin (m a) → Matrix (Fin D) (Fin (χ a * D)) ℂ)
        (WB : ∀ a, Fin (m a) → Matrix (Fin (χ a * D)) (Fin D) ℂ),
        Kraus.IsNormal B ∧ Kraus.IsUnital B ∧ IsUniqueGroundLine (P.interaction t) B ∧
        (∀ a, IsBiorthogonalDecomposition (actTensor (O a) B) (fun _ : Fin (m a) ↦ B)
          (VB a) (WB a)) ∧
        (t = 0 →
          singleBlockActionLMatrix WF VB WB = singleBlockActionLMatrix WF VA₀ WA₀) ∧
        (t = 1 →
          singleBlockActionLMatrix WF VB WB = singleBlockActionLMatrix WF VA₁ WA₁) := by
    intro t; by_cases ht0 : t = 0
    · subst ht0
      exact ⟨D₀, NeZero.pos D₀, hBnd₀, B₀, VB₀, WB₀, hB₀n, hB₀U, hB₀GL,
        hB₀Act, fun _ ↦ hL₀, fun h01 ↦ absurd (congrArg Subtype.val h01) zero_ne_one⟩
    · by_cases ht1 : t = 1
      · subst ht1
        exact ⟨D₁, NeZero.pos D₁, hBnd₁, B₁, VB₁, WB₁, hB₁n, hB₁U, hB₁GL,
          hB₁Act, fun h10 ↦ absurd (congrArg Subtype.val h10) one_ne_zero, fun _ ↦ hL₁⟩
      · obtain ⟨D, hD, hBound, A, mt, VA, WA, hAn, hAGL, hAAct⟩ :=
          Q.normal_ground_line t t.property
        have hmt : mt = m := Q.actionMultiplicity_eq_of_zero hEnd₀ hAct₀ t hAGL hAAct
        subst hmt; let : NeZero D := ⟨hD.ne'⟩
        obtain ⟨B, hBn, hBU, hGP, hRay⟩ := exists_unital_normal_of_normal hAn
        obtain ⟨VB, WB, hBAct, _⟩ :=
          exists_exact_action_lMatrix_eq_of_gaugePhaseEquiv WF hAAct hGP
        exact ⟨D, hD, hBound, B, VB, WB, hBn, hBU,
          isUniqueGroundLine_of_samePositiveMpvRay hAGL hRay, hBAct,
          fun h ↦ absurd h ht0, fun h ↦ absurd h ht1⟩
  choose D hD hBound B VB WB hBnorm hBU hBGL hBAct hEq0 hEq1 using hPointData
  let Lpath : unitInterval → SingleBlockLSymbols Nf m :=
    fun t ↦ singleBlockActionLMatrix WF (VB t) (WB t)
  refine ⟨Lpath, hEq0 0 rfl, hEq1 1 rfl,
    fun t ↦ ⟨D t, hD t, B t, VB t, WB t, hBnorm t, hBAct t, rfl⟩, fun t₀ x hx ↦ ?_⟩
  let dim : ℕ → Fin (Q.bondDimension + 1) :=
    fun n ↦ ⟨D (x n), Nat.lt_succ_of_le (hBound (x n))⟩
  obtain ⟨⟨k, hkBound⟩, hInfinite⟩ := Finite.exists_infinite_fiber dim
  have hInfinite' : {n | dim n = ⟨k, hkBound⟩}.Infinite := Set.infinite_coe_iff.mp hInfinite
  let φ : ℕ → ℕ := Nat.nth (fun n ↦ dim n = ⟨k, hkBound⟩)
  have hφ : StrictMono φ := Nat.nth_strictMono hInfinite'
  let s := x ∘ φ
  have hs : Tendsto s atTop (𝓝 t₀) := hx.comp hφ.tendsto_atTop
  have hDim : ∀ n, D (s n) = k :=
    fun n ↦ congrArg Fin.val (Nat.nth_mem_of_infinite hInfinite' n)
  have hkPos : 0 < k := by rw [← hDim 0]; exact hD (s 0)
  let : NeZero k := ⟨hkPos.ne'⟩; let : NeZero (D t₀) := ⟨(hD t₀).ne'⟩
  have hReidx := fun n ↦ exists_reindexed_exact_action WF (hDim n) (B (s n)) (hBnorm (s n))
    (hBU (s n)) q (hTransfer (s n) (s n).property (D (s n)) (hD (s n)) (B (s n)) (hBnorm (s n))
      (hBU (s n)) (hBGL (s n))) (hBAct (s n))
  choose C VC WC hCnorm hCU hCRay hCSpec hCAct hCL using hReidx
  choose σ hσ hσTr hσFix using fun n ↦ exists_faithful_adjoint_density' (hCnorm n) (hCU n)
  obtain ⟨b, τ, hbU, hτ, hτFix, ψ, hψ, hConv, hσConv⟩ :=
    exists_subsequence_unital_stationary_limit C σ hCU
      (fun n ↦ ⟨(hσ n).posSemidef, hσTr n⟩) hσFix
  obtain ⟨hbDim, hbSpec⟩ := transfer_limit_eigenspace_and_spectrum' (C ∘ ψ) b hConv
    (fun n ↦ hCnorm (ψ n)) (fun n ↦ hCU (ψ n)) q hqOne (fun n ↦ hCSpec (ψ n))
  obtain ⟨E, Kiso, hKiso, hSupport⟩ :=
    hτ.1.isOrthogonalProjection_supportProj.exists_range_isometry
  let Csupp : MPSTensor d E := fun i ↦ Kisoᴴ * b i * Kiso
  have hAdim := (normal_unital_simple_fixed' (hBnorm t₀) (hBU t₀)).1
  have hSpecA :=
    hTransfer t₀ t₀.property (D t₀) (hD t₀) (B t₀) (hBnorm t₀) (hBU t₀) (hBGL t₀)
  have hAnorm :=
    norm_mpvState_tendsto_one_of_transfer_spectrum (B t₀) (hBU t₀) hAdim q hq.le hqOne hSpecA
  have hbnorm :=
    norm_mpvState_tendsto_one_of_transfer_spectrum b hbU hbDim q hq.le hqOne hbSpec
  have hbnz : ∀ᶠ N in atTop, (mpv b : (Fin N → Fin d) → ℂ) ≠ 0 := by
    filter_upwards [(tendsto_order.mp hbnorm).1 0 zero_lt_one] with N hN hzero
    have hs0 : mpvState b N = 0 := by
      ext σ0; simp only [mpvState_apply, hzero, Pi.zero_apply, PiLp.zero_apply]
    simp only [hs0, norm_zero, lt_self_iff_false] at hN
  have hSpan : ∀ᶠ N in atTop, Submodule.span ℂ {(mpv (B t₀) : (Fin N → Fin d) → ℂ)} =
      Submodule.span ℂ {(mpv b : (Fin N → Fin d) → ℂ)} := by
    filter_upwards [hbnz, eventually_ge_atTop 2] with N hbN hN
    let : NeZero N := ⟨by omega⟩
    have hHtend : Tendsto (fun n ↦
        (Interaction.translationInvariant N (P.interaction (s (ψ n)))).hamiltonian)
        atTop (𝓝 (Interaction.translationInvariant N (P.interaction t₀)).hamiltonian) :=
      ((Interaction.continuous_hamiltonian_translationInvariant 2 N).comp
        P.continuous.domRestrict).continuousAt.tendsto.comp (hs.comp hψ.tendsto_atTop)
    have hMpvTend : Tendsto (fun n ↦
        (WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)).symm (mpv (C (ψ n))))
        atTop (𝓝 ((WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)).symm (mpv b))) :=
      (continuous_mpvES_family (id : MPSTensor d k → MPSTensor d k)
        continuous_id N).continuousAt.tendsto.comp hConv
    choose En hEnMem hEnMin hEnLine using fun n ↦ hBGL (s (ψ n)) N hN
    obtain ⟨E₀, hE₀Mem, hE₀Min, hE₀Line⟩ := hBGL t₀ N hN
    have huKer : ∀ n,
        (WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)).symm (mpv (C (ψ n))) ∈
        LinearMap.ker (Matrix.toEuclideanLin
          ((Interaction.translationInvariant N (P.interaction (s (ψ n)))).hamiltonian -
            (En n : ℂ) • 1)) := fun n ↦ by
      rw [hEnLine n]
      have hmap := congrArg
        (Submodule.map (WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)).symm.toLinearMap)
        (hCRay (ψ n) N hN)
      simp only [Submodule.map_span, Set.image_singleton, LinearEquiv.coe_toLinearMap] at hmap
      rw [← hmap]; exact Submodule.mem_span_singleton_self _
    have hbESne :
        (WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)).symm (mpv b) ≠ 0 := fun hz ↦
      hbN (by simpa using congrArg (WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)) hz)
    have hSpanES := span_eq_of_tendsto_groundSpace hHtend
      (fun n ↦ Interaction.isHermitian_hamiltonian
        (Interaction.isHermitian_translationInvariant_term (P.hermitian _ (s (ψ n)).property)))
      (Interaction.isHermitian_hamiltonian
        (Interaction.isHermitian_translationInvariant_term (P.hermitian _ t₀.property)))
      hEnMin hE₀Mem hE₀Min hMpvTend hbESne huKer hE₀Line
    have hmap := congrArg
      (Submodule.map (WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)).toLinearMap) hSpanES
    simpa only [Submodule.map_span, Set.image_singleton, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply] using hmap
  have hBoundA : ∀ᶠ N in atTop, ‖mpvState (B t₀) N‖ ≤ (2 : ℝ) :=
    ((tendsto_order.mp hAnorm).2 2 (by norm_num)).mono fun _ h ↦ h.le
  have hOverlap := norm_mpvOverlap_tendsto_one_of_eventual_span_eq (B t₀) b hSpan hAnorm hbnorm
  obtain ⟨Λ, hΛ, _, hΛfix⟩ := exists_faithful_adjoint_density' (hBnorm t₀) (hBU t₀)
  obtain ⟨_, hDE, hGauge⟩ := exists_dim_eq_gaugePhase_of_unital_stationary_support_overlap
    (B t₀) b Csupp (isIrreducibleFamily_of_isNormal (B t₀) (hBnorm t₀))
    Λ hΛ hΛfix hbU hbDim τ hτ.1 hτFix hτ.2 Kiso hKiso hSupport (fun _ ↦ rfl)
    q hq.le hqOne hbSpec 2 hBoundA hOverlap
  have hGauge' : GaugePhaseEquiv (B t₀) (hDE ▸ Csupp) := by subst hDE; simpa using hGauge
  obtain ⟨G, hG⟩ := eventually_exists_regauged_actionLMatrix_tendsto_of_tendsto_unital
    hχ VF WF hF (B t₀) (hBnorm t₀) (VB t₀) (WB t₀) (hBAct t₀) (C ∘ ψ) b hConv
    (fun n ↦ hCnorm (ψ n)) (fun n ↦ hCU (ψ n)) (fun n ↦ VC (ψ n)) (fun n ↦ WC (ψ n))
    (fun n ↦ hCAct (ψ n)) hbU hbDim (fun z hz h1 ↦ lt_of_le_of_lt (hbSpec z hz h1) hqOne)
    (σ ∘ ψ) (fun n ↦ hσTr (ψ n)) (fun n ↦ hσFix (ψ n)) τ hτ.1 hτ.2 hτFix hσConv
    Kiso hKiso hSupport Csupp (fun _ ↦ rfl) hDE hGauge'
  exact ⟨φ ∘ ψ, G, hφ.comp hψ,
    by simpa only [Function.comp_apply, Lpath, s, hCL] using hG⟩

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
  have hLocal : ∀ t₀ : unitInterval, ∀ᶠ t in 𝓝 t₀,
      SingleBlockLSymbolGaugeEquiv (Lpath t) (Lpath t₀) := by
    intro t₀; obtain ⟨U, hUopen, hLt₀, hUorb⟩ := hRigid.2 (Lpath t₀) (hSub (hReal t₀))
    by_contra hNot
    obtain ⟨x, hx, hBad⟩ := exists_seq_forall_of_frequently (not_eventually.mp hNot)
    obtain ⟨ρ, G, _, hTend⟩ := hSeq t₀ x hx
    obtain ⟨n, hn⟩ := (hTend.eventually (hUopen.mem_nhds hLt₀)).exists
    have hEq := hUorb _ ⟨hRigid.1 (G n) _ (hSub (hReal (x (ρ n)))), hn⟩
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
