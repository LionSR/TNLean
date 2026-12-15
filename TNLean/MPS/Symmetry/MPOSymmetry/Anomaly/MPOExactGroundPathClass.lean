/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.Anomaly.MPOPointwiseGroundPathClass

/-!
# Path invariance of relative action `L`-symbols along exact MPO-symmetric ground paths

For a finite-group normal MPO representation `F` on `Fin d`, a continuous path of bounded
nearest-neighbor translation-invariant Hamiltonians commuting with `mpo (F.tensor g) N` on every
ring of length `N ≥ 2` and having a uniform spectral gap above a unique exact periodic MPS ground
line preserves the relative action `L`-symbol cohomology class in `H²(G, ℂˣ)` of its pointwise
normal minimal representatives.

Every continuous `MPOExactMPSGroundPath` forgets via `MPOExactMPSGroundPath.toPointwise` to an
`MPOPointwiseNormalMPSGroundPath`, so the uniform transfer spectral bound, `FixesMPV` propagation,
and relative action `L`-symbol cohomology invariance all follow directly from
`TNLean.MPS.MPOPointwiseGroundPathClass`.

**Scope restriction (interior exact MPS ground lines):** The path is assumed to have an exact
ambient MPS realization with pointwise normal representatives along `[0, 1]`. Removing the
interior exact-MPS hypothesis altogether remains open; see
`docs/paper-gaps/fbc25_controlled_z_split_index_class_scope.tex`.

## References

* Schuch–Pérez-García–Cirac, arXiv:1010.3732, Section II.F and Appendix C.
* Garre-Rubio–Lootens–Molnár, arXiv:2203.12563, Section 4, lines 1361–1390.
* Fechisin–Bultinck–Cirac, arXiv:2502.20257, Section `sec:CZ`, line 3970.
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

noncomputable section

open ManyBody MPOTensor MPOTensor.GroupFamily MPSTensor MPTensor ScalarCohomology
open TNLean.MPS.MPOPointwiseGroundPathClass
open scoped BigOperators Matrix ComplexOrder MatrixOrder Topology ScalarCohomology

namespace TNLean.MPS.MPOExactGroundPathClass

section PathDefs

open scoped Matrix.Norms.L2Operator

/-- A continuous exact MPS realization of the unique ground lines of an MPO-symmetric gapped
interaction path, admitting a pointwise normal representative of bounded bond dimension at every
parameter. Unlike `ExactMPSGroundPath`, the pointwise minimal representatives need only be normal
rather than one-site injective, and their bond dimensions may vary along `[0, 1]`.
Source context: arXiv:1010.3732, Section II.F.2 and Appendix C; arXiv:2502.20257, line 3970. -/
structure MPOExactMPSGroundPath {ι : Type*} {d : ℕ} {χ : ι → ℕ}
    {O : ∀ a : ι, MPOTensor d (χ a)} {h₀ h₁ : MPOTensor.ChainOperator d 2}
    (P : MPOSymmetricGappedPath O h₀ h₁) where
  /-- Common finite ambient bond dimension along the path. -/
  bondDimension : ℕ
  /-- The ambient bond dimension is positive. -/
  bondDimension_pos : 0 < bondDimension
  /-- Ambient MPS tensors representing the ground-state rays. -/
  tensor : ℝ → MPSTensor d bondDimension
  /-- Continuity of the ambient MPS tensor family on `[0, 1]`. -/
  continuous : ContinuousOn tensor (Set.Icc (0 : ℝ) 1)
  /-- Pointwise normal representative of each periodic ray with bond dimension at most the ambient
  bound. -/
  normal_representative : ∀ γ ∈ Set.Icc (0 : ℝ) 1,
    ∃ D : ℕ, 0 < D ∧ D ≤ bondDimension ∧ ∃ A : MPSTensor d D,
      Kraus.IsNormal A ∧ SamePositiveMpvRay (tensor γ) A
  /-- Nonvanishing of the periodic MPS vectors at every positive ring length. -/
  nonzero : ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ N : ℕ, 0 < N →
    (mpv (tensor γ) : (Fin N → Fin d) → ℂ) ≠ 0
  /-- At every ring length `N ≥ 2`, the least-energy eigenspace is spanned by `mpv (tensor γ)`. -/
  ground_line : ∀ γ ∈ Set.Icc (0 : ℝ) 1, IsUniqueGroundLine (P.interaction γ) (tensor γ)

/-- Forget the MPO symmetry, continuity, and normality data of an `MPOExactMPSGroundPath` to
obtain a `GappedMPSGroundLinePath` for Hastings–Koma exponential clustering. -/
def MPOExactMPSGroundPath.toGappedMPSGroundLinePath {ι : Type*} {d : ℕ} {χ : ι → ℕ}
    {O : ∀ a : ι, MPOTensor d (χ a)} {h₀ h₁ : MPOTensor.ChainOperator d 2}
    {P : MPOSymmetricGappedPath O h₀ h₁}
    (Q : MPOExactMPSGroundPath P) : GappedMPSGroundLinePath d where
  interaction := P.interaction
  hermitian := P.hermitian
  norm_le_one := P.norm_le_one
  gap := P.gap
  bondDimension := Q.bondDimension
  tensor := Q.tensor
  nonzero γ hγ N hN := Q.nonzero γ hγ N (by omega)
  ground_line := Q.ground_line

/-- Every continuous `MPOExactMPSGroundPath` forgets to an `MPOPointwiseNormalMPSGroundPath`. -/
def MPOExactMPSGroundPath.toPointwise {ι : Type*} {d : ℕ} {χ : ι → ℕ}
    {O : ∀ a : ι, MPOTensor d (χ a)} {h₀ h₁ : MPOTensor.ChainOperator d 2}
    {P : MPOSymmetricGappedPath O h₀ h₁}
    (Q : MPOExactMPSGroundPath P) : MPOPointwiseNormalMPSGroundPath P where
  bondDimension := Q.bondDimension
  bondDimension_pos := Q.bondDimension_pos
  normal_ground_line γ hγ := by
    obtain ⟨D, hD, hBound, A, hNorm, hRay⟩ := Q.normal_representative γ hγ
    exact ⟨D, hD, hBound, A, hNorm, (Q.ground_line γ hγ).of_samePositiveMpvRay hRay⟩

end PathDefs

/-- The uniform physical Hamiltonian gap along an `MPOExactMPSGroundPath` yields a single bound
`r < 1` on the non-unit transfer spectrum of every unital normal representative of its periodic
rays. Source context: Hastings–Koma, arXiv:math-ph/0507008, Section 3;
SPC11, arXiv:1010.3732, Section II.F, lines 929–953. -/
theorem MPOExactMPSGroundPath.exists_uniform_unital_normal_transfer_bound
    {ι : Type*} {d : ℕ} {χ : ι → ℕ}
    {O : ∀ a : ι, MPOTensor d (χ a)} {h₀ h₁ : MPOTensor.ChainOperator d 2}
    {P : MPOSymmetricGappedPath O h₀ h₁} (Q : MPOExactMPSGroundPath P) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ D : ℕ, 0 < D →
      ∀ A : MPSTensor d D, Kraus.IsNormal A → Kraus.IsUnital A →
      SamePositiveMpvRay (Q.tensor γ) A →
      ∀ z ∈ spectrum ℂ (Kraus.mapLM A), z ≠ 1 → ‖z‖ ≤ r := by
  obtain ⟨r, hr, hr1, hBound⟩ := Q.toPointwise.exists_uniform_unital_normal_transfer_bound
  exact ⟨r, hr, hr1, fun γ hγ D hD A hA hAU hRay ↦
    hBound γ hγ D hD A hA hAU ((Q.ground_line γ hγ).of_samePositiveMpvRay hRay)⟩

/-- If the initial endpoint ray of an `MPOExactMPSGroundPath` is fixed by the MPO symmetry family
`O`, then every representative of every ground-state ray along `[0, 1]` is fixed by `O` at all
positive ring lengths.
Source context: arXiv:1010.3732, Section II.F.2, lines 930–954;
arXiv:2502.20257, Section `sec:CZ`. -/
theorem MPOExactMPSGroundPath.fixesMPV_of_zero
    {ι : Type*} {d D₀ : ℕ} {χ : ι → ℕ}
    {O : ∀ a : ι, MPOTensor d (χ a)} {h₀ h₁ : MPOTensor.ChainOperator d 2}
    {P : MPOSymmetricGappedPath O h₀ h₁} (Q : MPOExactMPSGroundPath P)
    {A₀ : MPSTensor d D₀} (hRay₀ : SamePositiveMpvRay (Q.tensor 0) A₀)
    (hinv₀ : ∀ a, FixesMPV (O a) A₀)
    (t : unitInterval) {D : ℕ} {A : MPSTensor d D}
    (hRay : SamePositiveMpvRay (Q.tensor t) A) (a : ι) :
    FixesMPV (O a) A :=
  Q.toPointwise.fixesMPV_of_zero
    (P.interaction_zero ▸
      (Q.ground_line 0 (Set.left_mem_Icc.mpr zero_le_one)).of_samePositiveMpvRay hRay₀)
    hinv₀ t ((Q.ground_line t t.property).of_samePositiveMpvRay hRay) a

/-- **Path invariance of relative action `L`-symbols along an `MPOExactMPSGroundPath`:**
if a finite-group normal MPO representation `F` commutes with every finite-ring Hamiltonian of a
gapped nearest-neighbor interaction path whose unique periodic ground line admits a continuous
ambient MPS family with pointwise normal representatives, and the initial normal endpoint `A₀` is
`F`-invariant, then the final normal endpoint `A₁` is automatically `F`-invariant and the relative
action `L`-symbol of `A₀` and `A₁` is a two-coboundary.
Source context: arXiv:1010.3732, Section II.F and Appendix C; arXiv:2203.12563, Section 4;
arXiv:2502.20257, Section `sec:CZ`, line 3970. -/
theorem MPOExactMPSGroundPath.relative_lSymbol_endpoints_isMulCoboundary₂
    {G : Type} [Group G] [Finite G] {d D₀ D₁ : ℕ} [NeZero D₀] [NeZero D₁]
    {F : GroupFamily G (Fin d)} (hF : F.IsNormalRepresentation) (fd : FusionData F)
    {h₀ h₁ : MPOTensor.ChainOperator d 2}
    {P : MPOSymmetricGappedPath F.tensor h₀ h₁} (Q : MPOExactMPSGroundPath P)
    {A₀ : MPSTensor d D₀} {A₁ : MPSTensor d D₁}
    (hA₀ : Kraus.IsNormal A₀) (hA₁ : Kraus.IsNormal A₁)
    (hRay₀ : SamePositiveMpvRay (Q.tensor 0) A₀)
    (hRay₁ : SamePositiveMpvRay (Q.tensor 1) A₁)
    (hinv₀ : ∀ g, FixesMPV (F.tensor g) A₀)
    (ad₀ : ActionData F A₀) (ad₁ : ActionData F A₁) :
    groupCohomology.IsMulCoboundary₂
      ((fun p : G × G ↦
          PermutationCochains.twoCochainEquiv.symm (ad₀.lSymbol fd) () p.1 p.2) /
        (fun p : G × G ↦
          PermutationCochains.twoCochainEquiv.symm (ad₁.lSymbol fd) () p.1 p.2)) :=
  Q.toPointwise.relative_lSymbol_endpoints_isMulCoboundary₂ hF fd hA₀ hA₁
    (P.interaction_zero ▸
      (Q.ground_line 0 (Set.left_mem_Icc.mpr zero_le_one)).of_samePositiveMpvRay hRay₀)
    (P.interaction_one ▸
      (Q.ground_line 1 (Set.right_mem_Icc.mpr zero_le_one)).of_samePositiveMpvRay hRay₁)
    hinv₀ ad₀ ad₁

/-- Cohomological form of `MPOExactMPSGroundPath.relative_lSymbol_endpoints_isMulCoboundary₂`:
the relative action `L`-symbol cohomology class in `H²(G, ℂˣ)` of the two normal endpoints
vanishes.
Source context: arXiv:1010.3732, Section II.F and Appendix C; arXiv:2203.12563, Section 4;
arXiv:2502.20257, Section `sec:CZ`, line 3970. -/
theorem MPOExactMPSGroundPath.relative_lSymbol_endpoints_H2π_eq_zero
    {G : Type} [Group G] [Finite G] {d D₀ D₁ : ℕ} [NeZero D₀] [NeZero D₁]
    {F : GroupFamily G (Fin d)} (hF : F.IsNormalRepresentation) (fd : FusionData F)
    {h₀ h₁ : MPOTensor.ChainOperator d 2}
    {P : MPOSymmetricGappedPath F.tensor h₀ h₁} (Q : MPOExactMPSGroundPath P)
    {A₀ : MPSTensor d D₀} {A₁ : MPSTensor d D₁}
    (hA₀ : Kraus.IsNormal A₀) (hA₁ : Kraus.IsNormal A₁)
    (hRay₀ : SamePositiveMpvRay (Q.tensor 0) A₀)
    (hRay₁ : SamePositiveMpvRay (Q.tensor 1) A₁)
    (hinv₀ : ∀ g, FixesMPV (F.tensor g) A₀)
    (ad₀ : ActionData F A₀) (ad₁ : ActionData F A₁) :
    groupCohomology.H2π (Rep.ofMulDistribMulAction G ℂˣ)
      (groupCohomology.cocyclesOfIsMulCocycle₂
        (ActionData.relative_lSymbol_isMulCocycle₂ hF hA₀ hA₁ (NeZero.pos D₀) (NeZero.pos D₁)
          hinv₀ (Q.fixesMPV_of_zero hRay₀ hinv₀ 1 hRay₁) fd ad₀ ad₁)) = 0 :=
  Q.toPointwise.relative_lSymbol_endpoints_H2π_eq_zero hF fd hA₀ hA₁
    (P.interaction_zero ▸
      (Q.ground_line 0 (Set.left_mem_Icc.mpr zero_le_one)).of_samePositiveMpvRay hRay₀)
    (P.interaction_one ▸
      (Q.ground_line 1 (Set.right_mem_Icc.mpr zero_le_one)).of_samePositiveMpvRay hRay₁)
    hinv₀ ad₀ ad₁

end TNLean.MPS.MPOExactGroundPathClass
