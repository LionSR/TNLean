/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionMultiBlockCanonicalRigidity
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionMultiBlockGlobalDimPos
import TNLean.MPS.CanonicalForm.BlockSeparation.DirectSum

/-!
# Unconditional Multi-Block Ocneanu Rigidity, Orbit Clopenness, and Phase Invariance

Combines `hasNonzeroMultiBlockGlobalDim_of_isFusionRing` (Etingof–Nikshych–Ostrik 2005, Thm. 2.3)
with the off-Haar canonical rigidity reduction in `FusionMultiBlockCanonicalRigidity` to drop
`HasMultiBlockHaarCointegral`, `IsUnitarizableMultiBlockLSymbol`, and
`HasNonzeroMultiBlockGlobalDim` across the entire coupled-pentagon locus of every fusion ring:

1. `multiBlockNonzeroDimCoupledPentagonLocus_eq_coupledPentagonLocus_of_isFusionRing`:
   `MultiBlockNonzeroDimCoupledPentagonLocus hN hMe F = MultiBlockCoupledPentagonLocus F`.
2. `ker_multiBlockCoupledPentagonDeriv_eq_range_orbitDeriv_of_isFusionRing`,
   `exists_open_nhds_multiBlockGaugeEquiv_of_isFusionRing`,
   `locallyRigidMultiBlockLSymbols_coupledPentagonLocus_of_isFusionRing`,
   `closure_orbit_inter_multiBlockCoupledPentagon_eq_of_isFusionRing`, and
   `isClopen_multiBlockGaugeOrbit_of_isFusionRing`: unconditional first-order rigidity, local
   Ocneanu rigidity, and full `GL`-orbit clopenness on `MultiBlockCoupledPentagonLocus F`.
3. `multiBlockLSymbolGaugeEquiv_endpoints_of_regauged_subsequence_path_of_isFusionRing`,
   `multiBlockLSymbolGaugeEquiv_endpoints_of_continuous_path_of_isFusionRing`,
   `multiBlockLSymbolPermGaugeEquiv_endpoints_of_permuted_regauged_subsequence_path_of_isFusionRing`
   and `actionLMatrixPermGaugeEquiv_endpoints_of_isFusionRing`:
   100% unconditional varying-bond fixed-`F` multi-block phase invariance for every fusion ring
   without any unitarity, unitarizability, Haar, or nonzero-dimension endpoint hypothesis.

**Scope restriction (pointwise-normal MPS paths and fixed `F`):** These unconditional rigidity
and phase-invariance results hold across the full algebraic coupled-pentagon locus of every fusion
ring and along all varying-bond `MultiBlockFusionPointwiseNormalMPSGroundPath`s for fixed `F`;
they do not yet cover general beyond-MPS gapped Hamiltonian paths or non-scalar physical Gram
matrices. Documented in `docs/paper-gaps/glm23_mpo_symmetric_mps_scope.tex`.

Source: Etingof–Nikshych–Ostrik 2005, Thms. 2.3 & 2.28; Garre-Rubio–Lootens–Molnár,
`arXiv:2203.12563v3`, §§3 & 5 (lines 517–605, 1240–1331, 1551–1650).
-/

@[expose] public section

open Filter Topology MPOTensor

noncomputable section

namespace MPSTensor.MPOSymmetry

section UnconditionalLocusAndRigidity

variable {r s : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}
variable {e : Fin r} {dual : Fin r → Fin r}

/-- For every fusion ring and `M e x y = δ_{x,y}`, the nonzero-global-dimension locus equals the
entire coupled-pentagon locus `MultiBlockCoupledPentagonLocus F`. -/
theorem multiBlockNonzeroDimCoupledPentagonLocus_eq_coupledPentagonLocus_of_isFusionRing
    (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    (F : FusionFSymbols Nf) :
    MultiBlockNonzeroDimCoupledPentagonLocus hN hMe F = MultiBlockCoupledPentagonLocus F :=
  Set.ext fun _ ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, hasNonzeroMultiBlockGlobalDim_of_isFusionRing hN hMe h⟩⟩

/-- **Unconditional first-order multi-block Ocneanu rigidity:** for every fusion ring with
`M e x y = δ_{x,y}`, arbitrary `F : FusionFSymbols Nf`, and every
`L ∈ MultiBlockCoupledPentagonLocus F`, `ker (dP_L) = range (dΦ_L)`. -/
theorem ker_multiBlockCoupledPentagonDeriv_eq_range_orbitDeriv_of_isFusionRing
    (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} {L : MultiBlockLSymbols Nf M}
    (hL : L ∈ MultiBlockCoupledPentagonLocus F) :
    LinearMap.ker (multiBlockCoupledPentagonDeriv F L).toLinearMap =
      LinearMap.range (multiBlockOrbitDeriv L).toLinearMap :=
  ker_multiBlockCoupledPentagonDeriv_eq_range_orbitDeriv_of_nonzeroDim hN hMe
    ⟨hL, hasNonzeroMultiBlockGlobalDim_of_isFusionRing hN hMe hL⟩

/-- **Unconditional local Ocneanu rigidity at a point:** every
`L ∈ MultiBlockCoupledPentagonLocus F` of a fusion ring with `M e x y = δ_{x,y}` admits an open
neighborhood whose coupled-pentagon solutions all lie in the `GL`-orbit of `L`. -/
theorem exists_open_nhds_multiBlockGaugeEquiv_of_isFusionRing (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} {L : MultiBlockLSymbols Nf M}
    (hL : L ∈ MultiBlockCoupledPentagonLocus F) :
    ∃ U : Set (MultiBlockLSymbols Nf M), IsOpen U ∧ L ∈ U ∧
      ∀ L' ∈ U, MultiBlockCoupledPentagon F L' → MultiBlockLSymbolGaugeEquiv L' L :=
  exists_open_nhds_multiBlockGaugeEquiv_of_nonzeroDim hN hMe
    ⟨hL, hasNonzeroMultiBlockGlobalDim_of_isFusionRing hN hMe hL⟩

/-- **Unconditional local Ocneanu rigidity on `MultiBlockCoupledPentagonLocus F`:** for every
fusion ring with `M e x y = δ_{x,y}` and arbitrary `F : FusionFSymbols Nf`. -/
theorem locallyRigidMultiBlockLSymbols_coupledPentagonLocus_of_isFusionRing
    (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    (F : FusionFSymbols Nf) :
    LocallyRigidMultiBlockLSymbols (MultiBlockCoupledPentagonLocus (M := M) F) := by
  rw [← multiBlockNonzeroDimCoupledPentagonLocus_eq_coupledPentagonLocus_of_isFusionRing hN hMe F]
  exact locallyRigidMultiBlockLSymbols_nonzeroDimCoupledPentagonLocus hN hMe F

/-- **Unconditional full orbit closedness in `MultiBlockCoupledPentagonLocus F`:** for every
fusion ring with `M e x y = δ_{x,y}` and every `L₀ ∈ MultiBlockCoupledPentagonLocus F`, the
`GL`-orbit of `L₀` is closed in `MultiBlockCoupledPentagonLocus F`. -/
theorem closure_orbit_inter_multiBlockCoupledPentagon_eq_of_isFusionRing
    (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} {L₀ : MultiBlockLSymbols Nf M}
    (hL₀ : L₀ ∈ MultiBlockCoupledPentagonLocus F) :
    closure { L : MultiBlockLSymbols Nf M | MultiBlockLSymbolGaugeEquiv L L₀ } ∩
      MultiBlockCoupledPentagonLocus F =
      { L : MultiBlockLSymbols Nf M | MultiBlockLSymbolGaugeEquiv L L₀ } :=
  closure_orbit_inter_multiBlockCoupledPentagon_eq_of_nonzeroDim hN hMe
    ⟨hL₀, hasNonzeroMultiBlockGlobalDim_of_isFusionRing hN hMe hL₀⟩

/-- **Unconditional full `GL`-orbit clopenness in `MultiBlockCoupledPentagonLocus F`:** every
`GL`-orbit in `MultiBlockCoupledPentagonLocus F` is clopen in the subspace topology. -/
theorem isClopen_multiBlockGaugeOrbit_of_isFusionRing (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} {L₀ : MultiBlockLSymbols Nf M}
    (hL₀ : L₀ ∈ MultiBlockCoupledPentagonLocus F) :
    IsClopen { x : MultiBlockCoupledPentagonLocus F | MultiBlockLSymbolGaugeEquiv x.val L₀ } :=
  isClopen_multiBlockGaugeOrbit_of_nonzeroDim hN hMe
    ⟨hL₀, hasNonzeroMultiBlockGlobalDim_of_isFusionRing hN hMe hL₀⟩

end UnconditionalLocusAndRigidity

section UnconditionalPathAndPhaseInvariance

variable {r s : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {e : Fin r} {dual : Fin r → Fin r}

/-- **Unconditional regauged-subsequence path gauge invariance** across the entire
`MultiBlockCoupledPentagonLocus F` of any fusion ring with `M e x y = δ_{x,y}`. -/
theorem multiBlockLSymbolGaugeEquiv_endpoints_of_regauged_subsequence_path_of_isFusionRing
    {M : Fin r → Fin s → Fin s → ℕ} (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} (γ : unitInterval → MultiBlockLSymbols Nf M)
    (hMem : ∀ t : unitInterval, γ t ∈ MultiBlockCoupledPentagonLocus F)
    (hSeq : ∀ (t₀ : unitInterval) (x : ℕ → unitInterval), Tendsto x atTop (𝓝 t₀) →
      ∃ (ρ : ℕ → ℕ) (G : ℕ → ∀ a u v, GL (Fin (M a u v)) ℂ), StrictMono ρ ∧
        Tendsto (fun n ↦ regaugeMultiBlockLSymbols (G n) (γ (x (ρ n)))) atTop (𝓝 (γ t₀))) :
    MultiBlockLSymbolGaugeEquiv (γ 1) (γ 0) :=
  multiBlockLSymbolGaugeEquiv_endpoints_of_regauged_subsequence_path_of_nonzeroDim hN hMe γ hMem
    (hasNonzeroMultiBlockGlobalDim_of_isFusionRing hN hMe (hMem 0)) hSeq

/-- **Unconditional continuous-path gauge invariance** across `MultiBlockCoupledPentagonLocus F`
for any fusion ring with `M e x y = δ_{x,y}`. -/
theorem multiBlockLSymbolGaugeEquiv_endpoints_of_continuous_path_of_isFusionRing
    {M : Fin r → Fin s → Fin s → ℕ} (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} (γ : unitInterval → MultiBlockLSymbols Nf M)
    (hCont : Continuous γ) (hMem : ∀ t : unitInterval, γ t ∈ MultiBlockCoupledPentagonLocus F) :
    MultiBlockLSymbolGaugeEquiv (γ 1) (γ 0) :=
  multiBlockLSymbolGaugeEquiv_endpoints_of_continuous_path_of_nonzeroDim hN hMe γ hCont hMem
    (hasNonzeroMultiBlockGlobalDim_of_isFusionRing hN hMe (hMem 0))

/-- **Unconditional varying-`M` block-permutation-plus-`GL` path invariance on `[0, 1]`** for any
fusion ring with `M 0 e x y = δ_{x,y}`. -/
theorem
    multiBlockLSymbolPermGaugeEquiv_endpoints_of_permuted_regauged_subsequence_path_of_isFusionRing
    (hN : IsFusionRing Nf e dual) {F : FusionFSymbols Nf}
    (M : unitInterval → Fin r → Fin s → Fin s → ℕ)
    (L : ∀ t : unitInterval, MultiBlockLSymbols Nf (M t))
    (hMem : ∀ t : unitInterval, L t ∈ MultiBlockCoupledPentagonLocus F)
    (hMe₀ : ∀ x y : Fin s, M 0 e x y = if x = y then 1 else 0)
    (hSeq : ∀ (t₀ : unitInterval) (x : ℕ → unitInterval), Tendsto x atTop (𝓝 t₀) →
      ∃ (ρ : ℕ → ℕ) (σ : Equiv.Perm (Fin s))
        (hM : ∀ n, M (x (ρ n)) = permuteMultiplicity σ (M t₀))
        (G : ∀ n, ∀ a u v, GL (Fin (M (x (ρ n)) a u v)) ℂ),
        StrictMono ρ ∧
        Tendsto (fun n ↦ hM n ▸ regaugeMultiBlockLSymbols (G n) (L (x (ρ n))))
          atTop (𝓝 (permuteMultiBlockLSymbols σ (L t₀)))) :
    MultiBlockLSymbolPermGaugeEquiv (L 1) (L 0) :=
  multiBlockLSymbolPermGaugeEquiv_endpoints_of_permuted_regauged_subsequence_path_of_nonzeroDim
    hN M L hMem hMe₀ (hasNonzeroMultiBlockGlobalDim_of_isFusionRing hN hMe₀ (hMem 0)) hSeq

namespace MultiBlockFusionPointwiseNormalMPSGroundPath

/-- **Unconditional varying-bond fixed-`F` multi-block phase invariance for every fusion ring:**
along any `MultiBlockFusionPointwiseNormalMPSGroundPath s P` with `WF` satisfying the fusion
`F`-move and `M₀ e x y = δ_{x,y}`, the endpoint `actionLMatrix` families satisfy
`ActionLMatrixPermGaugeEquiv` — with NO unitarity, unitarizability, Haar cointegral, or
nonzero-global-dimension assumption.
Source: Etingof–Nikshych–Ostrik 2005, Thms. 2.3 & 2.28; Garre-Rubio–Lootens–Molnár,
`arXiv:2203.12563v3`, §§3 & 5 (lines 517–605, 1240–1331, 1551–1650). -/
theorem actionLMatrixPermGaugeEquiv_endpoints_of_isFusionRing
    {d : ℕ} {χ : Fin r → ℕ} {D₀ D₁ : Fin s → ℕ} {M₀ M₁ : Fin r → Fin s → Fin s → ℕ}
    (hχ : ∀ a, 0 < χ a) (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x)
    {O : ∀ a : Fin r, MPOTensor d (χ a)}
    (VF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (hF : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2))
    {h₀ h₁ : MPOTensor.ChainOperator d 2} {P : MPOSymmetricGappedPath O h₀ h₁}
    (Q : MultiBlockFusionPointwiseNormalMPSGroundPath s P)
    {A₀ : ∀ x : Fin s, MPSTensor d (D₀ x)} {A₁ : ∀ x : Fin s, MPSTensor d (D₁ x)}
    (hA₀Norm : ∀ x, Kraus.IsNormal (A₀ x)) (hA₁Norm : ∀ x, Kraus.IsNormal (A₁ x))
    (hA₀Sep : BlocksNotGaugePhaseEquiv A₀) (hA₁Sep : BlocksNotGaugePhaseEquiv A₁)
    (hEnd₀ : IsMultiBlockGroundSpace h₀ A₀) (hEnd₁ : IsMultiBlockGroundSpace h₁ A₁)
    {VA₀ : ∀ a x y, Fin (M₀ a x y) → Matrix (Fin (D₀ y)) (Fin (χ a * D₀ x)) ℂ}
    {WA₀ : ∀ a x y, Fin (M₀ a x y) → Matrix (Fin (χ a * D₀ x)) (Fin (D₀ y)) ℂ}
    {VA₁ : ∀ a x y, Fin (M₁ a x y) → Matrix (Fin (D₁ y)) (Fin (χ a * D₁ x)) ℂ}
    {WA₁ : ∀ a x y, Fin (M₁ a x y) → Matrix (Fin (χ a * D₁ x)) (Fin (D₁ y)) ℂ}
    (hAct₀ : ∀ a x, IsBiorthogonalDecomposition (actTensor (O a) (A₀ x))
      (fun q : (y : Fin s) × Fin (M₀ a x y) ↦ A₀ q.1)
      (fun q ↦ VA₀ a x q.1 q.2) (fun q ↦ WA₀ a x q.1 q.2))
    (hAct₁ : ∀ a x, IsBiorthogonalDecomposition (actTensor (O a) (A₁ x))
      (fun q : (y : Fin s) × Fin (M₁ a x y) ↦ A₁ q.1)
      (fun q ↦ VA₁ a x q.1 q.2) (fun q ↦ WA₁ a x q.1 q.2))
    (hN : IsFusionRing Nf e dual)
    (hMe₀ : ∀ x y : Fin s, M₀ e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} (hFmove : SatisfiesFusionSynthesisFMove WF F) :
    ActionLMatrixPermGaugeEquiv WF VA₀ WA₀ WF VA₁ WA₁ := by
  obtain ⟨Llen, hLpos, hSpan₀⟩ :=
    MPSTensor.exists_positive_wordTupleSpanTop_of_isNormal hA₀Norm hD₀ hA₀Sep
  have hAct0Mem : actionLMatrix WF VA₀ WA₀ ∈ MultiBlockCoupledPentagonLocus F :=
    actionLMatrix_mem_multiBlockCoupledPentagonLocus_of_exact_action VF WF hF hAct₀ hA₀Norm hD₀
      hFmove hLpos hSpan₀
  exact Q.actionLMatrixPermGaugeEquiv_endpoints_of_nonzeroDim hχ hD₀ hD₁ VF WF hF hA₀Norm hA₁Norm
    hA₀Sep hA₁Sep hEnd₀ hEnd₁ hAct₀ hAct₁ hN hMe₀ hFmove
    (hasNonzeroMultiBlockGlobalDim_of_isFusionRing hN hMe₀ hAct0Mem)

end MultiBlockFusionPointwiseNormalMPSGroundPath

end UnconditionalPathAndPhaseInvariance
end MPSTensor.MPOSymmetry
