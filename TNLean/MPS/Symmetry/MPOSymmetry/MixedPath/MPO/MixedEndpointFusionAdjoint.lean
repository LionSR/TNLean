/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.MPO.MixedEndpointSliceAdjointDerivation
public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.MPO.MixedEndpointGaugeAdjoint
import TNLean.MPS.Operator.BoundaryActionTreeEntries

/-!
# Deriving mixed-endpoint adjoint closure from periodic duality and fusion L-symbols

Building on the constructive single-endpoint matrices `sliceAdjointM` and `sliceAdjointN`
of `MixedEndpointSliceAdjointDerivation`, this file constructs `DualEndpointGaugeData`
and deduces periodic mixed-path parent commutation on `[0, 1]` directly from endpoint
duality and fusion/action L-symbols, without supplying the slice-adjoint identities as
separate hypotheses:

1. **Proportionality criterion and automatic multiplicity-one closure:**
   whenever `sliceAdjointM₁ = c • sliceAdjointM₀` (`c ≠ 0`), both coupling identities
   `M₀ᵀ * N₁ = c⁻¹ • 1` and `M₁ᵀ * N₀ = c • 1` follow automatically. When `m a = 1`,
   proportionality is automatic for arbitrary non-on-site bond dimensions `χ₀ a, χ₁ a`,
   yielding periodic mixed-path parent commutation for any involutive normal periodic
   adjoint family (including arbitrary group actions with `dual g = g⁻¹`) acting on
   injective scalar-Gram endpoints.
2. **Arbitrary multiplicity `m a ≥ 1` via unit-channel `actionLMatrix`:**
   when the action analysis maps are proportional to adjoints of the synthesis maps
   (`VA = ρ • WAᴴ`) and the unit-channel fusion cap `WF a (dual a) e` matches the adjoint
   bond gauge `H` up to a nonzero scalar (`WF a (dual a) e (β, β') 0 = κ * H β' β`), the
   unit-channel `MPOTensor.actionLMatrix` equals `(ρ * κ) • sliceAdjointM H W V'`. Equal
   (or proportional) unit-channel `actionLMatrix` between the two endpoints therefore
   forces `M₁ = c • M₀` and gives periodic mixed-path parent commutation for arbitrary
   bond dimensions and arbitrary multiplicities.

**Scope restriction (scalar physical Gram and isometric/fusion-cap alignment):** the
scalar physical Gram condition `(physicalMatrix A)ᴴ * physicalMatrix A = λ • 1` is
load-bearing (refuted without it by
`MixedEndpointAdjointObstruction.not_arbitraryMixedMPO_adjoint_closed`); for `m a > 1`,
the L-matrix identification additionally assumes proportional-to-adjoint action maps and
unit-channel fusion-cap compatibility with the adjoint bond gauge. Documented in
`docs/paper-gaps/glm23_mixed_endpoint_adjoint.tex` and
`docs/paper-gaps/glm23_mixed_path_parent_commutation.tex`.

Source context: Garre-Rubio–Lootens–Molnár, arXiv:2203.12563v3, Section 5,
`REsubmission.tex`, lines 1600–1631 and 1687–1692; `eq:F_symbol2` and `1Fsymbol`,
lines 517–552.
-/

@[expose] public section

open scoped Matrix BigOperators

open ManyBody

namespace MPSTensor.MPOSymmetry

open MPOTensor

/-! ### Multiplicity-one automatic closure for arbitrary non-on-site bond dimensions -/

section MultiplicityOneDerivation

/-- The entries of `U⁻¹ U = 1`, as sums over the bond coordinate. -/
theorem _root_.MPOTensor.gl_inv_mul_apply {n : ℕ} (U : GL (Fin n) ℂ) (p q : Fin n) :
    (∑ t : Fin n, (((U⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) p t * (U : Matrix _ _ ℂ) t q)) =
      if p = q then 1 else 0 := by
  have h1 : (U⁻¹.val * U.val : Matrix (Fin n) (Fin n) ℂ) = 1 := by
    simp
  simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun h1 p) q

variable {d₀ d₁ D₀ D₁ χ₀ χ₀' χ₁ χ₁' m m' : ℕ}

/-- **Proportionality criterion for `DualEndpointGaugeData`.**
When both endpoints satisfy the scalar physical Gram condition and their constructive
multiplicity matrices satisfy `sliceAdjointM₁ = c • sliceAdjointM₀` (`c ≠ 0`), both
coupling identities `M₀ᵀ * N₁ = c⁻¹ • 1` and `M₁ᵀ * N₀ = c • 1` follow automatically,
producing full `DualEndpointGaugeData` with no explicit slice-adjoint hypotheses. -/
noncomputable def dualEndpointGaugeData_of_scalarGram_of_sliceAdjointM_smul
    (hD₀ : 0 < D₀) (hD₁ : 0 < D₁)
    {A₀ : MPSTensor d₀ D₀} {A₁ : MPSTensor d₁ D₁}
    {lam₀ lam₁ : ℂ} (hlam₀ : lam₀ ≠ 0) (hlam₁ : lam₁ ≠ 0)
    (hGram₀ : (physicalMatrix A₀)ᴴ * physicalMatrix A₀ = lam₀ • 1)
    (hGram₁ : (physicalMatrix A₁)ᴴ * physicalMatrix A₁ = lam₁ • 1)
    {T₀ : MPOTensor d₀ χ₀} {T₀' : MPOTensor d₀ χ₀'}
    {T₁ : MPOTensor d₁ χ₁} {T₁' : MPOTensor d₁ χ₁'}
    {V₀ : Fin m → Matrix (Fin D₀) (Fin (χ₀ * D₀)) ℂ}
    {V₀' : Fin m' → Matrix (Fin D₀) (Fin (χ₀' * D₀)) ℂ}
    {V₁ : Fin m → Matrix (Fin D₁) (Fin (χ₁ * D₁)) ℂ}
    {V₁' : Fin m' → Matrix (Fin D₁) (Fin (χ₁' * D₁)) ℂ}
    {W₀ : Fin m → Matrix (Fin (χ₀ * D₀)) (Fin D₀) ℂ}
    {W₀' : Fin m' → Matrix (Fin (χ₀' * D₀)) (Fin D₀) ℂ}
    {W₁ : Fin m → Matrix (Fin (χ₁ * D₁)) (Fin D₁) ℂ}
    {W₁' : Fin m' → Matrix (Fin (χ₁' * D₁)) (Fin D₁) ℂ}
    (h₀ : IsBiorthogonalDecomposition (actTensor T₀ A₀) (fun _ : Fin m => A₀) V₀ W₀)
    (h₀' : IsBiorthogonalDecomposition (actTensor T₀' A₀)
      (fun _ : Fin m' => A₀) V₀' W₀')
    (h₁ : IsBiorthogonalDecomposition (actTensor T₁ A₁) (fun _ : Fin m => A₁) V₁ W₁)
    (h₁' : IsBiorthogonalDecomposition (actTensor T₁' A₁)
      (fun _ : Fin m' => A₁) V₁' W₁')
    {G₀ : Matrix (Fin χ₀) (Fin χ₀') ℂ} {H₀ : Matrix (Fin χ₀') (Fin χ₀) ℂ}
    {G₁ : Matrix (Fin χ₁) (Fin χ₁') ℂ} {H₁ : Matrix (Fin χ₁') (Fin χ₁) ℂ}
    (hGH₀ : G₀ * H₀ = 1) (hHG₀ : H₀ * G₀ = 1)
    (hGH₁ : G₁ * H₁ = 1) (hHG₁ : H₁ * G₁ = 1)
    (hT₀ : ∀ i j, physicalAdjointTensor T₀ (i, j) = G₀ * T₀' (i, j) * H₀)
    (hT₁ : ∀ i j, physicalAdjointTensor T₁ (i, j) = G₁ * T₁' (i, j) * H₁)
    {c : ℂ} (hc : c ≠ 0)
    (hMprop : sliceAdjointM H₁ W₁ V₁' = c • sliceAdjointM H₀ W₀ V₀') :
    DualEndpointGaugeData T₀ T₀' T₁ T₁' V₀ V₀' V₁ V₁' W₀ W₀' W₁ W₁' where
  G₀ := G₀
  H₀ := H₀
  G₁ := G₁
  H₁ := H₁
  M₀ := sliceAdjointM H₀ W₀ V₀'
  N₀ := sliceAdjointN G₀ V₀ W₀'
  M₁ := sliceAdjointM H₁ W₁ V₁'
  N₁ := sliceAdjointN G₁ V₁ W₁'
  c := c
  hc := hc
  hGH₀ := hGH₀
  hHG₀ := hHG₀
  hGH₁ := hGH₁
  hHG₁ := hHG₁
  hT₀ := hT₀
  hT₁ := hT₁
  hW₀ := star_actionSynthesis_eq_sliceAdjointM hD₀ hlam₀ hGram₀ hT₀ h₀ h₀'
  hW₁ := star_actionSynthesis_eq_sliceAdjointM hD₁ hlam₁ hGram₁ hT₁ h₁ h₁'
  hV₀ := star_actionAnalysis_eq_sliceAdjointN hD₀ hlam₀ hGram₀ hT₀ h₀ h₀'
  hV₁ := star_actionAnalysis_eq_sliceAdjointN hD₁ hlam₁ hGram₁ hT₁ h₁ h₁'
  hMN₀₁ := by
    have h11 :=
      sliceAdjointM_transpose_mul_sliceAdjointN hD₁ hlam₁ hGram₁ hHG₁ hT₁ h₁ h₁'
    rw [hMprop, Matrix.transpose_smul, Matrix.smul_mul] at h11
    have hscaled := congrArg (fun X => c⁻¹ • X) h11
    simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using hscaled
  hMN₁₀ := by
    have h00 :=
      sliceAdjointM_transpose_mul_sliceAdjointN hD₀ hlam₀ hGram₀ hHG₀ hT₀ h₀ h₀'
    rw [hMprop, Matrix.transpose_smul, Matrix.smul_mul, h00]

/-- **Automatic gauge-covariant slice-adjoint derivation for multiplicity one (`m = m' = 1`).**
For arbitrary endpoint MPO bond dimensions `χ₀, χ₀', χ₁, χ₁'`, scalar-Gram endpoint MPS
tensors and invertible bond similarities `(G_p, H_p)` automatically yield
`DualEndpointGaugeData` with zero extra action-map hypotheses. -/
noncomputable def dualEndpointGaugeData_of_scalarGram_multOne
    (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) (hm : m = 1) (hm' : m' = 1)
    {A₀ : MPSTensor d₀ D₀} {A₁ : MPSTensor d₁ D₁}
    {lam₀ lam₁ : ℂ} (hlam₀ : lam₀ ≠ 0) (hlam₁ : lam₁ ≠ 0)
    (hGram₀ : (physicalMatrix A₀)ᴴ * physicalMatrix A₀ = lam₀ • 1)
    (hGram₁ : (physicalMatrix A₁)ᴴ * physicalMatrix A₁ = lam₁ • 1)
    {T₀ : MPOTensor d₀ χ₀} {T₀' : MPOTensor d₀ χ₀'}
    {T₁ : MPOTensor d₁ χ₁} {T₁' : MPOTensor d₁ χ₁'}
    {V₀ : Fin m → Matrix (Fin D₀) (Fin (χ₀ * D₀)) ℂ}
    {V₀' : Fin m' → Matrix (Fin D₀) (Fin (χ₀' * D₀)) ℂ}
    {V₁ : Fin m → Matrix (Fin D₁) (Fin (χ₁ * D₁)) ℂ}
    {V₁' : Fin m' → Matrix (Fin D₁) (Fin (χ₁' * D₁)) ℂ}
    {W₀ : Fin m → Matrix (Fin (χ₀ * D₀)) (Fin D₀) ℂ}
    {W₀' : Fin m' → Matrix (Fin (χ₀' * D₀)) (Fin D₀) ℂ}
    {W₁ : Fin m → Matrix (Fin (χ₁ * D₁)) (Fin D₁) ℂ}
    {W₁' : Fin m' → Matrix (Fin (χ₁' * D₁)) (Fin D₁) ℂ}
    (h₀ : IsBiorthogonalDecomposition (actTensor T₀ A₀) (fun _ : Fin m => A₀) V₀ W₀)
    (h₀' : IsBiorthogonalDecomposition (actTensor T₀' A₀)
      (fun _ : Fin m' => A₀) V₀' W₀')
    (h₁ : IsBiorthogonalDecomposition (actTensor T₁ A₁) (fun _ : Fin m => A₁) V₁ W₁)
    (h₁' : IsBiorthogonalDecomposition (actTensor T₁' A₁)
      (fun _ : Fin m' => A₁) V₁' W₁')
    {G₀ : Matrix (Fin χ₀) (Fin χ₀') ℂ} {H₀ : Matrix (Fin χ₀') (Fin χ₀) ℂ}
    {G₁ : Matrix (Fin χ₁) (Fin χ₁') ℂ} {H₁ : Matrix (Fin χ₁') (Fin χ₁) ℂ}
    (hGH₀ : G₀ * H₀ = 1) (hHG₀ : H₀ * G₀ = 1)
    (hGH₁ : G₁ * H₁ = 1) (hHG₁ : H₁ * G₁ = 1)
    (hT₀ : ∀ i j, physicalAdjointTensor T₀ (i, j) = G₀ * T₀' (i, j) * H₀)
    (hT₁ : ∀ i j, physicalAdjointTensor T₁ (i, j) = G₁ * T₁' (i, j) * H₁) :
    DualEndpointGaugeData T₀ T₀' T₁ T₁' V₀ V₀' V₁ V₁' W₀ W₀' W₁ W₁' := by
  let i₀ : Fin m := ⟨0, by omega⟩
  let j₀ : Fin m' := ⟨0, by omega⟩
  have huniq_m : ∀ μ : Fin m, μ = i₀ := fun μ => Fin.ext (by omega)
  have huniq_m' : ∀ ν : Fin m', ν = j₀ := fun ν => Fin.ext (by omega)
  have hM₀ne : sliceAdjointM H₀ W₀ V₀' i₀ j₀ ≠ 0 := by
    have h00 :=
      sliceAdjointM_transpose_mul_sliceAdjointN hD₀ hlam₀ hGram₀ hHG₀ hT₀ h₀ h₀'
    have hdiag := congrFun (congrFun h00 j₀) j₀
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single i₀] at hdiag
    · intro hzero; simp [Matrix.transpose_apply, hzero] at hdiag
    · intro μ _ hμ; exact (hμ (huniq_m μ)).elim
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hM₁ne : sliceAdjointM H₁ W₁ V₁' i₀ j₀ ≠ 0 := by
    have h11 :=
      sliceAdjointM_transpose_mul_sliceAdjointN hD₁ hlam₁ hGram₁ hHG₁ hT₁ h₁ h₁'
    have hdiag := congrFun (congrFun h11 j₀) j₀
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single i₀] at hdiag
    · intro hzero; simp [Matrix.transpose_apply, hzero] at hdiag
    · intro μ _ hμ; exact (hμ (huniq_m μ)).elim
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  refine dualEndpointGaugeData_of_scalarGram_of_sliceAdjointM_smul hD₀ hD₁ hlam₀ hlam₁
    hGram₀ hGram₁ h₀ h₀' h₁ h₁' hGH₀ hHG₀ hGH₁ hHG₁ hT₀ hT₁
    (c := sliceAdjointM H₁ W₁ V₁' i₀ j₀ * (sliceAdjointM H₀ W₀ V₀' i₀ j₀)⁻¹)
    (mul_ne_zero hM₁ne (inv_ne_zero hM₀ne)) ?_
  ext μ ν
  rw [huniq_m μ, huniq_m' ν, Matrix.smul_apply, smul_eq_mul, mul_assoc,
    inv_mul_cancel₀ hM₀ne, mul_one]

/-- **Automatic periodic mixed-path parent commutation for non-on-site periodic-adjoint
families (`m a = 1`).**
For any involutive dual-indexed family of normal positive-dimensional periodic adjoint
MPOs acting with multiplicity one on injective scalar-Gram endpoints (e.g.
`polarIsometricTensor` of arbitrary injective endpoints), the periodic mixed-path parent
Hamiltonian commutes with every periodic common MPO on `[0, 1]`, with no explicit
bond-gauge or action-map slice-adjoint hypotheses.
Source: GLM23, arXiv:2203.12563v3, Section 5, `REsubmission.tex`, lines 1600–1631 and
1687–1692. -/
theorem hamiltonian_arbitraryPhysicalMixedInteraction_commute_mpo_of_scalarGram
    {ι : Type*} {d₀ d₁ D₀ D₁ N : ℕ} {χ₀ χ₁ m : ι → ℕ}
    (A₀ : MPSTensor d₀ D₀) (A₁ : MPSTensor d₁ D₁)
    (T₀ : ∀ a, MPOTensor d₀ (χ₀ a)) (T₁ : ∀ a, MPOTensor d₁ (χ₁ a))
    (V₀ : ∀ a, Fin (m a) → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ)
    (V₁ : ∀ a, Fin (m a) → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ)
    (W₀ : ∀ a, Fin (m a) → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ)
    (W₁ : ∀ a, Fin (m a) → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ)
    [NeZero D₀] [NeZero D₁]
    (hInj₀ : Kraus.IsInjective A₀) (hInj₁ : Kraus.IsInjective A₁)
    {lam₀ lam₁ : ℂ} (hlam₀ : lam₀ ≠ 0) (hlam₁ : lam₁ ≠ 0)
    (hGram₀ : (physicalMatrix A₀)ᴴ * physicalMatrix A₀ = lam₀ • 1)
    (hGram₁ : (physicalMatrix A₁)ᴴ * physicalMatrix A₁ = lam₁ • 1)
    (hm : ∀ a, m a = 1)
    (h₀ : ∀ a, IsBiorthogonalDecomposition (actTensor (T₀ a) A₀)
      (fun _ : Fin (m a) => A₀) (V₀ a) (W₀ a))
    (h₁ : ∀ a, IsBiorthogonalDecomposition (actTensor (T₁ a) A₁)
      (fun _ : Fin (m a) => A₁) (V₁ a) (W₁ a))
    {dual : ι → ι} (hdual : Function.Involutive dual)
    (hAdj₀ : IsPeriodicAdjointFamily T₀ dual) (hAdj₁ : IsPeriodicAdjointFamily T₁ dual)
    (hNorm₀ : ∀ a, Kraus.IsNormal (T₀ a)) (hNorm₁ : ∀ a, Kraus.IsNormal (T₁ a))
    (hDim₀ : ∀ a, 0 < χ₀ a) (hDim₁ : ∀ a, 0 < χ₁ a)
    {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (hN : 2 ≤ N) (a : ι) :
    haveI : NeZero N := ⟨by omega⟩; Commute (Interaction.translationInvariant N
        (arbitraryPhysicalMixedInteraction A₀ A₁ γ)).hamiltonian
      (mpo (arbitraryPhysicalMixedMPO A₀ A₁ (T₀ a) (T₁ a)
        (V₀ a) (V₁ a) (W₀ a) (W₁ a)) N) := by
  have hD₀ : 0 < D₀ := Nat.pos_of_ne_zero (NeZero.ne D₀)
  have hD₁ : 0 < D₁ := Nat.pos_of_ne_zero (NeZero.ne D₁)
  refine hamiltonian_arbitraryPhysicalMixedInteraction_commute_mpo_of_periodicAdjoint_gauge
    A₀ A₁ T₀ T₁ V₀ V₁ W₀ W₁ hInj₀ hInj₁ h₀ h₁ hdual hAdj₀ hAdj₁
    hNorm₀ hNorm₁ hDim₀ hDim₁
    (fun b G₀ H₀ G₁ H₁ hGH₀ hHG₀ hT₀ hGH₁ hHG₁ hT₁ => ?_) hγ hN a
  let d := dualEndpointGaugeData_of_scalarGram_multOne hD₀ hD₁ (hm b) (hm (dual b))
    hlam₀ hlam₁ hGram₀ hGram₁ (h₀ b) (h₀ (dual b)) (h₁ b) (h₁ (dual b))
    hGH₀ hHG₀ hGH₁ hHG₁ hT₀ hT₁
  exact ⟨d.M₀, d.N₀, d.M₁, d.N₁, d.c, d.hc,
    d.hW₀, d.hW₁, d.hV₀, d.hV₁, d.hMN₀₁, d.hMN₁₀⟩

/-- **Automatic group periodic mixed-path parent commutation for non-on-site group MPOs
(`m g = 1`).**
For any group `G` with dual `g ↦ g⁻¹` acting via normal positive-dimensional periodic
adjoint MPOs with arbitrary bond dimensions `χ₀ g, χ₁ g` and multiplicity one on
injective scalar-Gram endpoints, the periodic mixed-path parent Hamiltonian commutes with
every periodic common group MPO on `[0, 1]`. -/
theorem hamiltonian_arbitraryPhysicalMixedInteraction_commute_mpo_of_group_scalarGram
    {G : Type*} [Group G] {d₀ d₁ D₀ D₁ N : ℕ} {χ₀ χ₁ m : G → ℕ}
    (A₀ : MPSTensor d₀ D₀) (A₁ : MPSTensor d₁ D₁)
    (T₀ : ∀ g, MPOTensor d₀ (χ₀ g)) (T₁ : ∀ g, MPOTensor d₁ (χ₁ g))
    (V₀ : ∀ g, Fin (m g) → Matrix (Fin D₀) (Fin (χ₀ g * D₀)) ℂ)
    (V₁ : ∀ g, Fin (m g) → Matrix (Fin D₁) (Fin (χ₁ g * D₁)) ℂ)
    (W₀ : ∀ g, Fin (m g) → Matrix (Fin (χ₀ g * D₀)) (Fin D₀) ℂ)
    (W₁ : ∀ g, Fin (m g) → Matrix (Fin (χ₁ g * D₁)) (Fin D₁) ℂ)
    [NeZero D₀] [NeZero D₁]
    (hInj₀ : Kraus.IsInjective A₀) (hInj₁ : Kraus.IsInjective A₁)
    {lam₀ lam₁ : ℂ} (hlam₀ : lam₀ ≠ 0) (hlam₁ : lam₁ ≠ 0)
    (hGram₀ : (physicalMatrix A₀)ᴴ * physicalMatrix A₀ = lam₀ • 1)
    (hGram₁ : (physicalMatrix A₁)ᴴ * physicalMatrix A₁ = lam₁ • 1)
    (hm : ∀ g, m g = 1)
    (h₀ : ∀ g, IsBiorthogonalDecomposition (actTensor (T₀ g) A₀)
      (fun _ : Fin (m g) => A₀) (V₀ g) (W₀ g))
    (h₁ : ∀ g, IsBiorthogonalDecomposition (actTensor (T₁ g) A₁)
      (fun _ : Fin (m g) => A₁) (V₁ g) (W₁ g))
    (hAdj₀ : IsPeriodicAdjointFamily T₀ (fun g => g⁻¹))
    (hAdj₁ : IsPeriodicAdjointFamily T₁ (fun g => g⁻¹))
    (hNorm₀ : ∀ g, Kraus.IsNormal (T₀ g)) (hNorm₁ : ∀ g, Kraus.IsNormal (T₁ g))
    (hDim₀ : ∀ g, 0 < χ₀ g) (hDim₁ : ∀ g, 0 < χ₁ g)
    {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (hN : 2 ≤ N) (g : G) :
    haveI : NeZero N := ⟨by omega⟩; Commute (Interaction.translationInvariant N
        (arbitraryPhysicalMixedInteraction A₀ A₁ γ)).hamiltonian
      (mpo (arbitraryPhysicalMixedMPO A₀ A₁ (T₀ g) (T₁ g)
        (V₀ g) (V₁ g) (W₀ g) (W₁ g)) N) :=
  hamiltonian_arbitraryPhysicalMixedInteraction_commute_mpo_of_scalarGram
    A₀ A₁ T₀ T₁ V₀ V₁ W₀ W₁ hInj₀ hInj₁ hlam₀ hlam₁ hGram₀ hGram₁
    hm h₀ h₁ inv_involutive hAdj₀ hAdj₁ hNorm₀ hNorm₁ hDim₀ hDim₁ hγ hN g

end MultiplicityOneDerivation

/-! ### Arbitrary multiplicity via unit-channel `actionLMatrix` -/

section FusionLMatrixDerivation

/-- **Matrix-Gram unit-channel `actionLMatrix` factorization.**
If the action analysis maps of label `a` satisfy the multiplicity-matrix relation
`VA a y x μ = ∑ μ', R μ μ' • (WA a y x μ')ᴴ` for any matrix `R`, then under unit-channel identity
action and fusion-cap alignment `WF a b e k_e (β, β') u = κ * H β' β`, the raw unit-channel
`actionLMatrix` equals `κ * (R * blockSliceAdjointM H (WA a) (VA b) y x)`.
Source: GLM23, `arXiv:2203.12563v3`, lines 517--552 and 1600--1631. -/
theorem blockActionLMatrix_eq_mul_blockSliceAdjointM
    {r s : ℕ} {χ : Fin r → ℕ} {D : Fin s → ℕ}
    {N : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}
    (WF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (VA : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ)
    (WA : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ)
    (a b e : Fin r) (he : χ e = 1) (x y : Fin s)
    (m_e : Fin (M e x x)) (k_e : Fin (N a b e))
    {H : Matrix (Fin (χ b)) (Fin (χ a)) ℂ} {κ : ℂ}
    (R : Matrix (Fin (M a y x)) (Fin (M a y x)) ℂ)
    (hGramRel : ∀ μ r' β l,
      VA a y x μ r' (finProdFinEquiv (β, l)) =
        ∑ μ' : Fin (M a y x), R μ μ' * star (WA a y x μ' (finProdFinEquiv (β, l)) r'))
    (hUnit : ∀ (u : Fin (χ e)) (k r' : Fin (D x)),
      WA e x x m_e (finProdFinEquiv (u, k)) r' = if k = r' then 1 else 0)
    (hCap : ∀ (β : Fin (χ a)) (β' : Fin (χ b)) (u : Fin (χ e)),
      WF a b e k_e (finProdFinEquiv (β, β')) u = κ * H β' β)
    (μ : Fin (M a y x)) (ν : Fin (M b x y)) :
    MPOTensor.actionLMatrix WF VA WA a b x x ⟨y, μ, ν⟩ ⟨e, m_e, k_e⟩ =
      κ * (R * blockSliceAdjointM H (WA a) (VA b) y x) μ ν := by
  have huniq : ∀ u : Fin (χ e), u = ⟨0, by omega⟩ := fun u ↦ Fin.ext (by omega)
  rw [MPOTensor.actionLMatrix, Matrix.mul_apply]
  change (D x : ℂ)⁻¹ * ∑ r' : Fin (D x), ∑ p : Fin (χ a * χ b * D x),
      MPOTensor.sequentialActionAnalysis VA a b x ⟨⟨y, ν⟩, x, μ⟩ r' p *
      MPOTensor.fusionThenActionSynthesis WF WA a b x ⟨⟨e, k_e⟩, x, m_e⟩ p r' = _
  have hreindex (r' : Fin (D x)) :
      ∑ p : Fin (χ a * χ b * D x),
          MPOTensor.sequentialActionAnalysis VA a b x ⟨⟨y, ν⟩, x, μ⟩ r' p *
          MPOTensor.fusionThenActionSynthesis WF WA a b x ⟨⟨e, k_e⟩, x, m_e⟩ p r' =
        ∑ β : Fin (χ a), ∑ β' : Fin (χ b), ∑ k : Fin (D x),
          (∑ l : Fin (D y),
            VA a y x μ r' (finProdFinEquiv (β, l)) *
              VA b x y ν l (finProdFinEquiv (β', k))) *
          (∑ u : Fin (χ e),
            WF a b e k_e (finProdFinEquiv (β, β')) u *
              WA e x x m_e (finProdFinEquiv (u, k)) r') := by
    rw [← Equiv.sum_comp (finProdFinEquiv : Fin (χ a * χ b) × Fin (D x) ≃ Fin (χ a * χ b * D x)),
      Fintype.sum_prod_type,
      ← Equiv.sum_comp (finProdFinEquiv : Fin (χ a) × Fin (χ b) ≃ Fin (χ a * χ b)),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun β' _ ↦
      Finset.sum_congr rfl fun k _ ↦ ?_
    rw [MPOTensor.sequentialActionAnalysis_apply, MPOTensor.fusionThenActionSynthesis_apply]
  simp_rw [hreindex]
  have hcollapse (r' : Fin (D x)) (β : Fin (χ a)) (β' : Fin (χ b)) :
      ∑ k : Fin (D x),
          (∑ l : Fin (D y),
            VA a y x μ r' (finProdFinEquiv (β, l)) *
              VA b x y ν l (finProdFinEquiv (β', k))) *
          (∑ u : Fin (χ e),
            WF a b e k_e (finProdFinEquiv (β, β')) u *
              WA e x x m_e (finProdFinEquiv (u, k)) r') =
        ∑ μ' : Fin (M a y x), ∑ l : Fin (D y),
          κ * R μ μ' *
            (VA b x y ν l (finProdFinEquiv (β', r')) * H β' β *
              star (WA a y x μ' (finProdFinEquiv (β, l)) r')) := by
    have hu (k : Fin (D x)) :
        ∑ u : Fin (χ e),
            WF a b e k_e (finProdFinEquiv (β, β')) u *
              WA e x x m_e (finProdFinEquiv (u, k)) r' =
          if k = r' then κ * H β' β else 0 := by
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · rw [hCap, hUnit]; split_ifs <;> simp
      · intro u _ hu; exact (hu (huniq u)).elim
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    simp_rw [hu, mul_ite, mul_zero]
    rw [Finset.sum_eq_single r']
    · simp only [↓reduceIte, Finset.sum_mul]
      simp_rw [hGramRel, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ' _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    · intro k _ hkr; simp [hkr]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  simp_rw [hcollapse]
  have hpull :
      ∑ r' : Fin (D x), ∑ β : Fin (χ a), ∑ β' : Fin (χ b), ∑ μ' : Fin (M a y x), ∑ l : Fin (D y),
          κ * R μ μ' *
            (VA b x y ν l (finProdFinEquiv (β', r')) * H β' β *
              star (WA a y x μ' (finProdFinEquiv (β, l)) r')) =
        ∑ μ' : Fin (M a y x), (κ * R μ μ') *
          ∑ β : Fin (χ a), ∑ β' : Fin (χ b), ∑ l : Fin (D y), ∑ r' : Fin (D x),
            VA b x y ν l (finProdFinEquiv (β', r')) * H β' β *
              star (WA a y x μ' (finProdFinEquiv (β, l)) r') := by
    have h1 (r' : Fin (D x)) :
        ∑ β : Fin (χ a), ∑ β' : Fin (χ b), ∑ μ' : Fin (M a y x), ∑ l : Fin (D y),
            κ * R μ μ' *
              (VA b x y ν l (finProdFinEquiv (β', r')) * H β' β *
                star (WA a y x μ' (finProdFinEquiv (β, l)) r')) =
          ∑ μ' : Fin (M a y x), ∑ β : Fin (χ a), ∑ β' : Fin (χ b), ∑ l : Fin (D y),
            κ * R μ μ' *
              (VA b x y ν l (finProdFinEquiv (β', r')) * H β' β *
                star (WA a y x μ' (finProdFinEquiv (β, l)) r')) := by
      have h2 (β : Fin (χ a)) :
          ∑ β' : Fin (χ b), ∑ μ' : Fin (M a y x), ∑ l : Fin (D y),
              κ * R μ μ' *
                (VA b x y ν l (finProdFinEquiv (β', r')) * H β' β *
                  star (WA a y x μ' (finProdFinEquiv (β, l)) r')) =
            ∑ μ' : Fin (M a y x), ∑ β' : Fin (χ b), ∑ l : Fin (D y),
              κ * R μ μ' *
                (VA b x y ν l (finProdFinEquiv (β', r')) * H β' β *
                  star (WA a y x μ' (finProdFinEquiv (β, l)) r')) := Finset.sum_comm
      simp_rw [h2]; exact Finset.sum_comm
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ' _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun β' _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ (Finset.mul_sum ..).symm
  rw [hpull, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ' _ ↦ ?_
  rw [blockSliceAdjointM]; ring

/-- **Multi-block unit-channel `actionLMatrix` equals a scalar multiple of `blockSliceAdjointM`.**
Specializes `blockActionLMatrix_eq_mul_blockSliceAdjointM` to a scalar multiplicity-Gram matrix
`R = ρ • 1`.
Source: GLM23, `arXiv:2203.12563v3`, lines 517--552 and 1600--1631. -/
theorem blockActionLMatrix_eq_smul_blockSliceAdjointM
    {r s : ℕ} {χ : Fin r → ℕ} {D : Fin s → ℕ}
    {N : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}
    (WF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (VA : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ)
    (WA : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ)
    (a b e : Fin r) (he : χ e = 1) (x y : Fin s)
    (m_e : Fin (M e x x)) (k_e : Fin (N a b e))
    {H : Matrix (Fin (χ b)) (Fin (χ a)) ℂ} {ρ κ : ℂ}
    (hIso : ∀ μ r' β l,
      VA a y x μ r' (finProdFinEquiv (β, l)) =
        ρ * star (WA a y x μ (finProdFinEquiv (β, l)) r'))
    (hUnit : ∀ (u : Fin (χ e)) (k r' : Fin (D x)),
      WA e x x m_e (finProdFinEquiv (u, k)) r' = if k = r' then 1 else 0)
    (hCap : ∀ (β : Fin (χ a)) (β' : Fin (χ b)) (u : Fin (χ e)),
      WF a b e k_e (finProdFinEquiv (β, β')) u = κ * H β' β)
    (μ : Fin (M a y x)) (ν : Fin (M b x y)) :
    MPOTensor.actionLMatrix WF VA WA a b x x ⟨y, μ, ν⟩ ⟨e, m_e, k_e⟩ =
      (ρ * κ) * blockSliceAdjointM H (WA a) (VA b) y x μ ν := by
  have h := blockActionLMatrix_eq_mul_blockSliceAdjointM WF VA WA a b e he x y m_e k_e
    (R := ρ • (1 : Matrix (Fin (M a y x)) (Fin (M a y x)) ℂ))
    (fun μ' r' β l ↦ by
      rw [hIso μ' r' β l, Finset.sum_eq_single μ']
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro hm; exact (hm (Finset.mem_univ _)).elim)
    hUnit hCap μ ν
  rw [h, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **Unit-channel `actionLMatrix` equals a scalar multiple of `sliceAdjointM`.**
On a single MPS block (`s = 1`, bond dimension `D`), specializes
`blockActionLMatrix_eq_smul_blockSliceAdjointM` to `s = 1`, `x = y = 0`.
Source: GLM23, arXiv:2203.12563v3, `eq:F_symbol2`, `1Fsymbol` (lines 517–552), and
Section 5 (lines 1600–1631). -/
theorem actionLMatrix_eq_smul_sliceAdjointM
    {r D : ℕ} {χ : Fin r → ℕ} {N : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    (WF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (VA : ∀ a, Fin (m a) → Matrix (Fin D) (Fin (χ a * D)) ℂ)
    (WA : ∀ a, Fin (m a) → Matrix (Fin (χ a * D)) (Fin D) ℂ)
    (a b e : Fin r) (he : χ e = 1)
    (m_e : Fin (m e)) (k_e : Fin (N a b e))
    {H : Matrix (Fin (χ b)) (Fin (χ a)) ℂ} {ρ κ : ℂ}
    (hIso : ∀ μ r' β l,
      VA a μ r' (finProdFinEquiv (β, l)) =
        ρ * star (WA a μ (finProdFinEquiv (β, l)) r'))
    (hUnit : ∀ (u : Fin (χ e)) (k r' : Fin D),
      WA e m_e (finProdFinEquiv (u, k)) r' = if k = r' then 1 else 0)
    (hCap : ∀ (β : Fin (χ a)) (β' : Fin (χ b)) (u : Fin (χ e)),
      WF a b e k_e (finProdFinEquiv (β, β')) u = κ * H β' β)
    (μ : Fin (m a)) (ν : Fin (m b)) :
    MPOTensor.actionLMatrix (D := fun _ : Fin 1 => D) (M := fun c _ _ => m c)
        WF (fun c _ _ => VA c) (fun c _ _ => WA c) a b 0 0 ⟨0, μ, ν⟩ ⟨e, m_e, k_e⟩ =
      (ρ * κ) * sliceAdjointM H (WA a) (VA b) μ ν := by
  simpa [sliceAdjointM] using
    blockActionLMatrix_eq_smul_blockSliceAdjointM
      (D := fun _ : Fin 1 ↦ D) (M := fun c _ _ ↦ m c)
      WF (fun c _ _ ↦ VA c) (fun c _ _ ↦ WA c) a b e he 0 0 m_e k_e hIso hUnit hCap μ ν

/-- **Constructive `DualEndpointGaugeData` for arbitrary multiplicities from matching
unit-channel `actionLMatrix`.**
For arbitrary endpoint bond dimensions `χ₀ a, χ₁ a` and arbitrary multiplicities `m a`,
matching (or nonzero-scalar-proportional) unit-channel `actionLMatrix` entries between
the two endpoints force `sliceAdjointM₁ = c • sliceAdjointM₀` and construct all data of
`DualEndpointGaugeData` automatically. -/
noncomputable def dualEndpointGaugeData_of_actionLMatrix
    {r d₀ d₁ D₀ D₁ : ℕ} {χ₀ χ₁ : Fin r → ℕ}
    {N : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    (hD₀ : 0 < D₀) (hD₁ : 0 < D₁)
    {A₀ : MPSTensor d₀ D₀} {A₁ : MPSTensor d₁ D₁}
    {lam₀ lam₁ : ℂ} (hlam₀ : lam₀ ≠ 0) (hlam₁ : lam₁ ≠ 0)
    (hGram₀ : (physicalMatrix A₀)ᴴ * physicalMatrix A₀ = lam₀ • 1)
    (hGram₁ : (physicalMatrix A₁)ᴴ * physicalMatrix A₁ = lam₁ • 1)
    {T₀ : ∀ a, MPOTensor d₀ (χ₀ a)} {T₁ : ∀ a, MPOTensor d₁ (χ₁ a)}
    (WF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
    (WF₁ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ)
    (VA₀ : ∀ a, Fin (m a) → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ)
    (WA₀ : ∀ a, Fin (m a) → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ)
    (VA₁ : ∀ a, Fin (m a) → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ)
    (WA₁ : ∀ a, Fin (m a) → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ)
    (a b e : Fin r) (he₀ : χ₀ e = 1) (he₁ : χ₁ e = 1)
    (m_e : Fin (m e)) (k_e : Fin (N a b e))
    (h₀a : IsBiorthogonalDecomposition (actTensor (T₀ a) A₀)
      (fun _ : Fin (m a) => A₀) (VA₀ a) (WA₀ a))
    (h₀b : IsBiorthogonalDecomposition (actTensor (T₀ b) A₀)
      (fun _ : Fin (m b) => A₀) (VA₀ b) (WA₀ b))
    (h₁a : IsBiorthogonalDecomposition (actTensor (T₁ a) A₁)
      (fun _ : Fin (m a) => A₁) (VA₁ a) (WA₁ a))
    (h₁b : IsBiorthogonalDecomposition (actTensor (T₁ b) A₁)
      (fun _ : Fin (m b) => A₁) (VA₁ b) (WA₁ b))
    {G₀ : Matrix (Fin (χ₀ a)) (Fin (χ₀ b)) ℂ}
    {H₀ : Matrix (Fin (χ₀ b)) (Fin (χ₀ a)) ℂ}
    {G₁ : Matrix (Fin (χ₁ a)) (Fin (χ₁ b)) ℂ}
    {H₁ : Matrix (Fin (χ₁ b)) (Fin (χ₁ a)) ℂ}
    (hGH₀ : G₀ * H₀ = 1) (hHG₀ : H₀ * G₀ = 1)
    (hGH₁ : G₁ * H₁ = 1) (hHG₁ : H₁ * G₁ = 1)
    (hT₀ : ∀ i j, physicalAdjointTensor (T₀ a) (i, j) = G₀ * T₀ b (i, j) * H₀)
    (hT₁ : ∀ i j, physicalAdjointTensor (T₁ a) (i, j) = G₁ * T₁ b (i, j) * H₁)
    {ρ₀ κ₀ ρ₁ κ₁ η : ℂ} (hρ₀ : ρ₀ ≠ 0) (hκ₀ : κ₀ ≠ 0)
    (hρ₁ : ρ₁ ≠ 0) (hκ₁ : κ₁ ≠ 0) (hη : η ≠ 0)
    (hIso₀ : ∀ μ r' β l,
      VA₀ a μ r' (finProdFinEquiv (β, l)) =
        ρ₀ * star (WA₀ a μ (finProdFinEquiv (β, l)) r'))
    (hIso₁ : ∀ μ r' β l,
      VA₁ a μ r' (finProdFinEquiv (β, l)) =
        ρ₁ * star (WA₁ a μ (finProdFinEquiv (β, l)) r'))
    (hUnit₀ : ∀ (u : Fin (χ₀ e)) (k r' : Fin D₀),
      WA₀ e m_e (finProdFinEquiv (u, k)) r' = if k = r' then 1 else 0)
    (hUnit₁ : ∀ (u : Fin (χ₁ e)) (k r' : Fin D₁),
      WA₁ e m_e (finProdFinEquiv (u, k)) r' = if k = r' then 1 else 0)
    (hCap₀ : ∀ (β : Fin (χ₀ a)) (β' : Fin (χ₀ b)) (u : Fin (χ₀ e)),
      WF₀ a b e k_e (finProdFinEquiv (β, β')) u = κ₀ * H₀ β' β)
    (hCap₁ : ∀ (β : Fin (χ₁ a)) (β' : Fin (χ₁ b)) (u : Fin (χ₁ e)),
      WF₁ a b e k_e (finProdFinEquiv (β, β')) u = κ₁ * H₁ β' β)
    (hLmatch : ∀ (μ : Fin (m a)) (ν : Fin (m b)),
      MPOTensor.actionLMatrix (D := fun _ : Fin 1 => D₁) (M := fun c _ _ => m c)
          WF₁ (fun c _ _ => VA₁ c) (fun c _ _ => WA₁ c)
          a b 0 0 ⟨0, μ, ν⟩ ⟨e, m_e, k_e⟩ =
        η * MPOTensor.actionLMatrix (D := fun _ : Fin 1 => D₀) (M := fun c _ _ => m c)
          WF₀ (fun c _ _ => VA₀ c) (fun c _ _ => WA₀ c)
          a b 0 0 ⟨0, μ, ν⟩ ⟨e, m_e, k_e⟩) :
    DualEndpointGaugeData (T₀ a) (T₀ b) (T₁ a) (T₁ b)
      (VA₀ a) (VA₀ b) (VA₁ a) (VA₁ b) (WA₀ a) (WA₀ b) (WA₁ a) (WA₁ b) := by
  have h1ne : ρ₁ * κ₁ ≠ 0 := mul_ne_zero hρ₁ hκ₁
  have h0ne : ρ₀ * κ₀ ≠ 0 := mul_ne_zero hρ₀ hκ₀
  let c : ℂ := (ρ₁ * κ₁)⁻¹ * (η * (ρ₀ * κ₀))
  have hc : c ≠ 0 := mul_ne_zero (inv_ne_zero h1ne) (mul_ne_zero hη h0ne)
  refine dualEndpointGaugeData_of_scalarGram_of_sliceAdjointM_smul hD₀ hD₁ hlam₀ hlam₁
    hGram₀ hGram₁ h₀a h₀b h₁a h₁b hGH₀ hHG₀ hGH₁ hHG₁ hT₀ hT₁ hc ?_
  ext μ ν
  have hL₀ := actionLMatrix_eq_smul_sliceAdjointM WF₀ VA₀ WA₀ a b e he₀ m_e k_e
    hIso₀ hUnit₀ hCap₀ μ ν
  have hL₁ := actionLMatrix_eq_smul_sliceAdjointM WF₁ VA₁ WA₁ a b e he₁ m_e k_e
    hIso₁ hUnit₁ hCap₁ μ ν
  have hEq := hLmatch μ ν
  rw [hL₁, hL₀] at hEq
  have hmul := congrArg (fun z => (ρ₁ * κ₁)⁻¹ * z) hEq
  simp only [← mul_assoc, inv_mul_cancel₀ h1ne, one_mul] at hmul
  rw [hmul, Matrix.smul_apply, smul_eq_mul]
  dsimp only [c]
  ring

/-- **Periodic mixed-path parent commutation for arbitrary bond dimensions and arbitrary
multiplicities from fusion/star data and equal unit-channel `actionLMatrix`.**
Given a finite dual-indexed family with arbitrary endpoint bond dimensions `χ₀ a, χ₁ a`
and arbitrary action multiplicities `m a` acting on injective scalar-Gram endpoints,
unit-channel fusion-cap compatibility with the endpoint adjoint bond gauges and equality
of the unit-channel `actionLMatrix` between the two endpoints automatically imply
commutation of the periodic arbitrary-alphabet mixed parent Hamiltonian on `[0, 1]`.
Source: GLM23, arXiv:2203.12563v3, Section 5, `REsubmission.tex`, lines 1600–1631 and
1687–1692; `eq:F_symbol2` and `1Fsymbol`, lines 517–552. -/
theorem hamiltonian_arbitraryPhysicalMixedInteraction_commute_mpo_of_fusion_lMatrix
    {r d₀ d₁ D₀ D₁ N : ℕ} {χ₀ χ₁ : Fin r → ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    (A₀ : MPSTensor d₀ D₀) (A₁ : MPSTensor d₁ D₁)
    (T₀ : ∀ a, MPOTensor d₀ (χ₀ a)) (T₁ : ∀ a, MPOTensor d₁ (χ₁ a))
    (WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
    (WF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ)
    (VA₀ : ∀ a, Fin (m a) → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ)
    (WA₀ : ∀ a, Fin (m a) → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ)
    (VA₁ : ∀ a, Fin (m a) → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ)
    (WA₁ : ∀ a, Fin (m a) → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ)
    [NeZero D₀] [NeZero D₁]
    (hInj₀ : Kraus.IsInjective A₀) (hInj₁ : Kraus.IsInjective A₁)
    {lam₀ lam₁ : ℂ} (hlam₀ : lam₀ ≠ 0) (hlam₁ : lam₁ ≠ 0)
    (hGram₀ : (physicalMatrix A₀)ᴴ * physicalMatrix A₀ = lam₀ • 1)
    (hGram₁ : (physicalMatrix A₁)ᴴ * physicalMatrix A₁ = lam₁ • 1)
    (h₀ : ∀ a, IsBiorthogonalDecomposition (actTensor (T₀ a) A₀)
      (fun _ : Fin (m a) => A₀) (VA₀ a) (WA₀ a))
    (h₁ : ∀ a, IsBiorthogonalDecomposition (actTensor (T₁ a) A₁)
      (fun _ : Fin (m a) => A₁) (VA₁ a) (WA₁ a))
    {dual : Fin r → Fin r} (e : Fin r) (he₀ : χ₀ e = 1) (he₁ : χ₁ e = 1)
    (m_e : Fin (m e)) (k_e : ∀ a, Fin (Nf a (dual a) e))
    (G₀ : ∀ a, Matrix (Fin (χ₀ a)) (Fin (χ₀ (dual a))) ℂ)
    (H₀ : ∀ a, Matrix (Fin (χ₀ (dual a))) (Fin (χ₀ a)) ℂ)
    (G₁ : ∀ a, Matrix (Fin (χ₁ a)) (Fin (χ₁ (dual a))) ℂ)
    (H₁ : ∀ a, Matrix (Fin (χ₁ (dual a))) (Fin (χ₁ a)) ℂ)
    (hGH₀ : ∀ a, G₀ a * H₀ a = 1) (hHG₀ : ∀ a, H₀ a * G₀ a = 1)
    (hGH₁ : ∀ a, G₁ a * H₁ a = 1) (hHG₁ : ∀ a, H₁ a * G₁ a = 1)
    (hT₀ : ∀ a i j,
      physicalAdjointTensor (T₀ a) (i, j) = G₀ a * T₀ (dual a) (i, j) * H₀ a)
    (hT₁ : ∀ a i j,
      physicalAdjointTensor (T₁ a) (i, j) = G₁ a * T₁ (dual a) (i, j) * H₁ a)
    {ρ₀ κ₀ ρ₁ κ₁ : Fin r → ℂ}
    (hρ₀ : ∀ a, ρ₀ a ≠ 0) (hκ₀ : ∀ a, κ₀ a ≠ 0)
    (hρ₁ : ∀ a, ρ₁ a ≠ 0) (hκ₁ : ∀ a, κ₁ a ≠ 0)
    (hIso₀ : ∀ a μ r' β l,
      VA₀ a μ r' (finProdFinEquiv (β, l)) =
        ρ₀ a * star (WA₀ a μ (finProdFinEquiv (β, l)) r'))
    (hIso₁ : ∀ a μ r' β l,
      VA₁ a μ r' (finProdFinEquiv (β, l)) =
        ρ₁ a * star (WA₁ a μ (finProdFinEquiv (β, l)) r'))
    (hUnit₀ : ∀ (u : Fin (χ₀ e)) (k r' : Fin D₀),
      WA₀ e m_e (finProdFinEquiv (u, k)) r' = if k = r' then 1 else 0)
    (hUnit₁ : ∀ (u : Fin (χ₁ e)) (k r' : Fin D₁),
      WA₁ e m_e (finProdFinEquiv (u, k)) r' = if k = r' then 1 else 0)
    (hCap₀ : ∀ a (β : Fin (χ₀ a)) (β' : Fin (χ₀ (dual a))) (u : Fin (χ₀ e)),
      WF₀ a (dual a) e (k_e a) (finProdFinEquiv (β, β')) u = κ₀ a * H₀ a β' β)
    (hCap₁ : ∀ a (β : Fin (χ₁ a)) (β' : Fin (χ₁ (dual a))) (u : Fin (χ₁ e)),
      WF₁ a (dual a) e (k_e a) (finProdFinEquiv (β, β')) u = κ₁ a * H₁ a β' β)
    (hLmatch : ∀ a (μ : Fin (m a)) (ν : Fin (m (dual a))),
      MPOTensor.actionLMatrix (D := fun _ : Fin 1 => D₁) (M := fun c _ _ => m c)
          WF₁ (fun c _ _ => VA₁ c) (fun c _ _ => WA₁ c) a (dual a) 0 0
          ⟨0, μ, ν⟩ ⟨e, m_e, k_e a⟩ =
        MPOTensor.actionLMatrix (D := fun _ : Fin 1 => D₀) (M := fun c _ _ => m c)
          WF₀ (fun c _ _ => VA₀ c) (fun c _ _ => WA₀ c) a (dual a) 0 0
          ⟨0, μ, ν⟩ ⟨e, m_e, k_e a⟩)
    {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (hN : 2 ≤ N) (a : Fin r) :
    haveI : NeZero N := ⟨by omega⟩; Commute (Interaction.translationInvariant N
        (arbitraryPhysicalMixedInteraction A₀ A₁ γ)).hamiltonian
      (mpo (arbitraryPhysicalMixedMPO A₀ A₁ (T₀ a) (T₁ a)
        (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a)) N) := by
  have hD₀ : 0 < D₀ := Nat.pos_of_ne_zero (NeZero.ne D₀)
  have hD₁ : 0 < D₁ := Nat.pos_of_ne_zero (NeZero.ne D₁)
  refine hamiltonian_arbitraryPhysicalMixedInteraction_commute_mpo_of_dual_gauge
    A₀ A₁ T₀ T₁ VA₀ VA₁ WA₀ WA₁ hInj₀ hInj₁ h₀ h₁
    (dual := dual) (fun b => ?_) hγ hN a
  exact dualEndpointGaugeData_of_actionLMatrix hD₀ hD₁ hlam₀ hlam₁ hGram₀ hGram₁
    WF₀ WF₁ VA₀ WA₀ VA₁ WA₁ b (dual b) e he₀ he₁ m_e (k_e b)
    (h₀ b) (h₀ (dual b)) (h₁ b) (h₁ (dual b))
    (hGH₀ b) (hHG₀ b) (hGH₁ b) (hHG₁ b) (hT₀ b) (hT₁ b)
    (hρ₀ b) (hκ₀ b) (hρ₁ b) (hκ₁ b) one_ne_zero
    (hIso₀ b) (hIso₁ b) hUnit₀ hUnit₁ (hCap₀ b) (hCap₁ b)
    (fun μ ν => by simpa only [one_mul] using hLmatch b μ ν)

end FusionLMatrixDerivation

end MPSTensor.MPOSymmetry
