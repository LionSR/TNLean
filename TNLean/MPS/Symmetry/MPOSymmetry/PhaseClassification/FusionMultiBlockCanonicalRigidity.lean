/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.MultiBlockPointwisePhaseInvariance
public import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionMultiBlockFrobeniusReciprocity
public import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionMultiBlockOcneanuRigidity
public import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionMultiBlockFrobeniusCointegral
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionMultiBlockGlobalDimPos
import TNLean.MPS.CanonicalForm.BlockSeparation.DirectSum

/-!
# Rigidity of the coupled pentagon equation over a fusion ring

Let `N` be a fusion ring and let the unit act on the blocks by `M e x y = δ_{x,y}`. Every
invertible solution `L` of the coupled pentagon equation has nonzero canonical block global
dimensions `λ_t(L)` (`canonicalMultiBlockGlobalDim_ne_zero`), so its canonical matrix cointegral
can be normalized, `W_{c,x,t}(L) = λ_t(L)⁻¹ • \widetilde U_{c,x,t}(L)`. The contracting homotopy
with this weight gives rigidity on the whole solution set `MultiBlockCoupledPentagonLocus F`,
without a unitarity or Haar hypothesis:

* `ker_multiBlockCoupledPentagonDeriv_eq_range_orbitDeriv_of_isFusionRing`: the kernel of the
  linearized equation is the tangent space of the gauge orbit.
* `exists_open_nhds_multiBlockGaugeEquiv_of_isFusionRing`: nearby solutions are gauge equivalent.
* `isClopen_multiBlockGaugeOrbit_of_isFusionRing`: every gauge orbit is open and closed in the
  solution set.
* `actionLMatrixPermGaugeEquiv_endpoints_of_isFusionRing`: the action `L`-symbols at the two ends
  of a symmetric gapped path of exact matrix product ground states agree up to a permutation of
  the blocks and a change of basis in the multiplicity spaces.

Source: Etingof–Nikshych–Ostrik 2005, Thms. 2.3 & 2.28; Garre-Rubio–Lootens–Molnár,
`arXiv:2203.12563v3`, §§3 & 5 (lines 517–605, 1240–1331, 1551–1650).
-/

@[expose] public section

noncomputable section
open Filter Topology MPOTensor
open scoped BigOperators Matrix
namespace MPSTensor.MPOSymmetry

/-! ### The normalized canonical matrix cointegral -/

section NormalizedContractingHomotopy
variable {r s : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
  {M : Fin r → Fin s → Fin s → ℕ} {e : Fin r} {dual : Fin r → Fin r}

/-- Normalized canonical matrix cointegral weight
`W_{c,x,t}(L) = (λ_t(L))⁻¹ • \widetilde U_{c,x,t}(L)`. -/
def normalizedMultiBlockCointegralWeight (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    (L : MultiBlockLSymbols Nf M) : MultiBlockBlockAlg M :=
  fun c x t ↦ (canonicalMultiBlockGlobalDim hN hMe L t)⁻¹ •
    canonicalMultiBlockCointegralWeight hN hMe L c x t

/-- Identity-channel multiplicities are preserved under block permutation. -/
theorem permuteMultiplicity_unit (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    (σ : Equiv.Perm (Fin s)) (x y : Fin s) :
    permuteMultiplicity σ M e x y = if x = y then 1 else 0 := by
  simp [permuteMultiplicity, hMe, σ.injective.eq_iff]

/-- Unit normalization of the normalized matrix cointegral weight: `λ_t^{W(L)}(1) = 1`. -/
theorem multiBlockMatBlockTrace_normalized_one (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} {L : MultiBlockLSymbols Nf M}
    (hL : L ∈ MultiBlockCoupledPentagonLocus F) (t : Fin s) :
    multiBlockMatBlockTrace (normalizedMultiBlockCointegralWeight hN hMe L) t 1 = 1 := by
  have htr : multiBlockMatBlockTrace (normalizedMultiBlockCointegralWeight hN hMe L) t 1 =
      (canonicalMultiBlockGlobalDim hN hMe L t)⁻¹ * canonicalMultiBlockGlobalDim hN hMe L t := by
    simp only [multiBlockMatBlockTrace, normalizedMultiBlockCointegralWeight,
      canonicalMultiBlockGlobalDim, Matrix.smul_apply, smul_eq_mul, Pi.one_apply, Matrix.one_apply,
      Matrix.trace, Matrix.diag_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun x _ ↦
      Finset.sum_congr rfl fun l₁ _ ↦ ?_
    rw [Fintype.sum_eq_single l₁ (fun l₂ hl ↦ by simp [Ne.symm hl])]; simp
  rw [htr, inv_mul_cancel₀ (canonicalMultiBlockGlobalDim_ne_zero hN hMe hL t)]

/-- **Normalized canonical matrix cointegral identity:** for every
`L ∈ MultiBlockCoupledPentagonLocus F` with inverse `K` (no connectedness, positivity, or Haar
assumption),
`P_R^{W(L)}(Δ^{ext}_{L,K}(X)) = multiBlockDiagScalar (z ↦ λ_z^{W(L)}(X))`. -/
theorem multiBlockMatPartialTraceRight_coprod_normalized (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} {L : MultiBlockLSymbols Nf M} {K : MultiBlockLSymbolInv Nf M}
    (hLK : ∀ a b x y, L a b x y *ₘ K a b x y = 1)
    (hKL : ∀ a b x y, K a b x y *ₘ L a b x y = 1)
    (hPent : MultiBlockCoupledPentagon F L) (X : MultiBlockExtAlg M) :
    multiBlockMatPartialTraceRight (normalizedMultiBlockCointegralWeight hN hMe L)
        (multiBlockExtCoprod L K X) =
      multiBlockDiagScalar (fun z ↦
        multiBlockMatBlockTrace (normalizedMultiBlockCointegralWeight hN hMe L) z X) := by
  have hL : L ∈ MultiBlockCoupledPentagonLocus F :=
    ⟨fun a b u v ↦ ⟨K a b u v, hLK a b u v, hKL a b u v⟩, hPent⟩
  funext b t; ext ⟨z₁, j₁⟩ ⟨z₂, j₂⟩
  have hscaleL : multiBlockMatPartialTraceRight (normalizedMultiBlockCointegralWeight hN hMe L)
        (multiBlockExtCoprod L K X) b t ⟨z₁, j₁⟩ ⟨z₂, j₂⟩ =
      (canonicalMultiBlockGlobalDim hN hMe L t)⁻¹ *
        multiBlockMatPartialTraceRight (canonicalMultiBlockCointegralWeight hN hMe L)
          (multiBlockExtCoprod L K X) b t ⟨z₁, j₁⟩ ⟨z₂, j₂⟩ := by
    simp only [multiBlockMatPartialTraceRight, normalizedMultiBlockCointegralWeight,
      Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  rw [hscaleL, multiBlockMatPartialTraceRight_coprod_canonical hN hMe hLK hKL hPent X]
  simp only [multiBlockDiagScalar]
  rcases eq_or_ne z₁ z₂ with rfl | hz
  · simp only [↓reduceDIte]
    rcases eq_or_ne j₁ j₂ with rfl | hj
    · simp only [↓reduceIte]
      have hpos : 0 < M b t z₁ := Nat.pos_of_ne_zero (Fin.pos j₁).ne'
      rw [canonicalMultiBlockGlobalDim_eq_of_pos hN hMe hL hpos]
      simp only [multiBlockMatBlockTrace, normalizedMultiBlockCointegralWeight, Matrix.smul_apply,
        smul_eq_mul, Finset.mul_sum, mul_assoc]
    · simp [hj]
  · simp [hz]

/-- **First-order rigidity:** at every invertible solution `L` of the coupled pentagon equation
over a fusion ring with `M e x y = δ_{x,y}`, the kernel of the linearized equation is the tangent
space of the gauge orbit, `ker (dP_L) = range (dΦ_L)`. -/
theorem ker_multiBlockCoupledPentagonDeriv_eq_range_orbitDeriv_of_isFusionRing
    (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} {L : MultiBlockLSymbols Nf M}
    (hL : L ∈ MultiBlockCoupledPentagonLocus F) :
    LinearMap.ker (multiBlockCoupledPentagonDeriv F L).toLinearMap =
      LinearMap.range (multiBlockOrbitDeriv L).toLinearMap := by
  choose K hLK hKL using hL.1
  exact ker_multiBlockCoupledPentagonDeriv_eq_range_orbitDeriv_of_matCointegral
    hLK hKL hL.2 (normalizedMultiBlockCointegralWeight hN hMe L)
    (multiBlockMatBlockTrace_normalized_one hN hMe hL)
    (multiBlockMatPartialTraceRight_coprod_normalized hN hMe hLK hKL hL.2)

end NormalizedContractingHomotopy

/-! ### Local rigidity and gauge orbits -/

section RigidityAndClopenness
variable {r s : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
  {M : Fin r → Fin s → Fin s → ℕ} {e : Fin r} {dual : Fin r → Fin r}

/-- **Local rigidity:** every `L ∈ MultiBlockCoupledPentagonLocus F` over a fusion ring with
`M e x y = δ_{x,y}` has an open neighborhood whose coupled-pentagon solutions all lie in the
`GL`-orbit of `L`. -/
theorem exists_open_nhds_multiBlockGaugeEquiv_of_isFusionRing (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} {L : MultiBlockLSymbols Nf M}
    (hL : L ∈ MultiBlockCoupledPentagonLocus F) :
    ∃ U : Set (MultiBlockLSymbols Nf M), IsOpen U ∧ L ∈ U ∧
      ∀ L' ∈ U, MultiBlockCoupledPentagon F L' → MultiBlockLSymbolGaugeEquiv L' L :=
  exists_open_nhds_multiBlockGaugeEquiv_of_ker_eq_range hL
    (ker_multiBlockCoupledPentagonDeriv_eq_range_orbitDeriv_of_isFusionRing hN hMe hL)

/-- The solution set `MultiBlockCoupledPentagonLocus F` over a fusion ring with
`M e x y = δ_{x,y}` is locally rigid. -/
theorem locallyRigidMultiBlockLSymbols_coupledPentagonLocus_of_isFusionRing
    (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0) (F : FusionFSymbols Nf) :
    LocallyRigidMultiBlockLSymbols (MultiBlockCoupledPentagonLocus (M := M) F) :=
  ⟨fun G L hL ↦ multiBlockCoupledPentagon_regauge_invariant F G L hL, fun _ hL ↦
    let ⟨U, hUopen, hLU, hUsub⟩ := exists_open_nhds_multiBlockGaugeEquiv_of_isFusionRing hN hMe hL
    ⟨U, hUopen, hLU, fun L' ⟨hL'S, hL'U⟩ ↦ hUsub L' hL'U hL'S.2⟩⟩

/-- **Gauge orbits are closed in the solution set:** a coupled-pentagon solution in the closure of
the `GL`-orbit of `L₀` has a neighborhood whose solutions are equivalent to it, and this
neighborhood meets the orbit. -/
theorem closure_orbit_inter_multiBlockCoupledPentagon_eq_of_isFusionRing
    (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} {L₀ : MultiBlockLSymbols Nf M}
    (hL₀ : L₀ ∈ MultiBlockCoupledPentagonLocus F) :
    closure { L : MultiBlockLSymbols Nf M | MultiBlockLSymbolGaugeEquiv L L₀ } ∩
      MultiBlockCoupledPentagonLocus F =
      { L : MultiBlockLSymbols Nf M | MultiBlockLSymbolGaugeEquiv L L₀ } := by
  have hOrbit : ∀ L, MultiBlockLSymbolGaugeEquiv L L₀ → L ∈ MultiBlockCoupledPentagonLocus F := by
    rintro L ⟨G, rfl⟩
    exact multiBlockCoupledPentagon_regauge_invariant F G L₀ hL₀
  refine Set.Subset.antisymm ?_ fun L hL ↦ ⟨subset_closure hL, hOrbit L hL⟩
  rintro L ⟨hCl, hPentL⟩
  obtain ⟨U, hUopen, hLU, hUsub⟩ :=
    exists_open_nhds_multiBlockGaugeEquiv_of_isFusionRing hN hMe hPentL
  obtain ⟨L', hL'U, hL'O⟩ := mem_closure_iff.mp hCl U hUopen hLU
  exact (hUsub L' hL'U (hOrbit L' hL'O).2).symm.trans hL'O

/-- Every `GL`-orbit is open and closed in the solution set
`MultiBlockCoupledPentagonLocus F`. -/
theorem isClopen_multiBlockGaugeOrbit_of_isFusionRing (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} {L₀ : MultiBlockLSymbols Nf M}
    (hL₀ : L₀ ∈ MultiBlockCoupledPentagonLocus F) :
    IsClopen { x : MultiBlockCoupledPentagonLocus F | MultiBlockLSymbolGaugeEquiv x.val L₀ } := by
  refine ⟨?_, ?_⟩
  · rw [isClosed_induced_iff]
    refine ⟨closure { L : MultiBlockLSymbols Nf M | MultiBlockLSymbolGaugeEquiv L L₀ },
      isClosed_closure, Set.ext fun x ↦ ?_⟩
    exact ⟨fun hx ↦ (closure_orbit_inter_multiBlockCoupledPentagon_eq_of_isFusionRing hN hMe
      hL₀).subset ⟨hx, x.property⟩, fun hx ↦ subset_closure hx⟩
  · refine isOpen_iff_mem_nhds.mpr fun x ⟨G, hG⟩ ↦ ?_
    obtain ⟨U, hUopen, hxU, hUsub⟩ :=
      exists_open_nhds_multiBlockGaugeEquiv_of_isFusionRing hN hMe x.property
    refine Filter.mem_of_superset ((hUopen.preimage continuous_subtypeVal).mem_nhds hxU)
      fun y hy ↦ (hUsub y.val hy y.property.2).trans ⟨G, hG⟩

end RigidityAndClopenness

/-! ### Paths of solutions and of ground states -/

section PathAndPhaseInvariance
variable {r s : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {e : Fin r} {dual : Fin r → Fin r}

/-- The two ends of a path of coupled-pentagon solutions are gauge equivalent if every convergent
sequence of parameters has a subsequence along which suitable regaugings converge to the solution
at the limit parameter. -/
theorem multiBlockLSymbolGaugeEquiv_endpoints_of_regauged_subsequence_path_of_isFusionRing
    {M : Fin r → Fin s → Fin s → ℕ} (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} (γ : unitInterval → MultiBlockLSymbols Nf M)
    (hMem : ∀ t : unitInterval, γ t ∈ MultiBlockCoupledPentagonLocus F)
    (hSeq : ∀ (t₀ : unitInterval) (x : ℕ → unitInterval), Tendsto x atTop (𝓝 t₀) →
      ∃ (ρ : ℕ → ℕ) (G : ℕ → ∀ a u v, GL (Fin (M a u v)) ℂ), StrictMono ρ ∧
        Tendsto (fun n ↦ regaugeMultiBlockLSymbols (G n) (γ (x (ρ n)))) atTop (𝓝 (γ t₀))) :
    MultiBlockLSymbolGaugeEquiv (γ 1) (γ 0) := by
  let C : Set unitInterval := { t | MultiBlockLSymbolGaugeEquiv (γ t) (γ 0) }
  have hCopen : IsOpen C := isOpen_iff_mem_nhds.mpr fun t₀ ⟨G₀, hG₀⟩ ↦ by
    obtain ⟨U, hUopen, hγU, hUsub⟩ := exists_open_nhds_multiBlockGaugeEquiv_of_isFusionRing hN hMe
      (hMem t₀)
    by_contra hNot
    obtain ⟨x, hx, hBad⟩ := exists_seq_forall_of_frequently (not_eventually.mp hNot)
    obtain ⟨ρ, G, _, hTend⟩ := hSeq t₀ x hx
    obtain ⟨n, hn⟩ := (hTend.eventually (hUopen.mem_nhds hγU)).exists
    have hEq := hUsub _ hn
      (multiBlockCoupledPentagon_regauge_invariant F (G n) _ (hMem (x (ρ n)))).2
    exact hBad (ρ n) ((MultiBlockLSymbolGaugeEquiv.symm ⟨G n, rfl⟩).trans (hEq.trans ⟨G₀, hG₀⟩))
  have hCclosed : IsClosed C := isSeqClosed_iff_isClosed.mp fun x t₀ hxC hx ↦ by
    obtain ⟨ρ, G, _, hTend⟩ := hSeq t₀ x hx
    exact (closure_orbit_inter_multiBlockCoupledPentagon_eq_of_isFusionRing hN hMe (hMem 0)).subset
      ⟨mem_closure_of_tendsto hTend (Eventually.of_forall fun n ↦
        MultiBlockLSymbolGaugeEquiv.trans ⟨G n, rfl⟩ (hxC (ρ n))), hMem t₀⟩
  have hUniv := IsClopen.eq_univ ⟨hCclosed, hCopen⟩ ⟨0, MultiBlockLSymbolGaugeEquiv.refl _⟩
  exact (show (1 : unitInterval) ∈ C from hUniv.symm ▸ trivial)

/-- The two ends of a continuous path of coupled-pentagon solutions are gauge equivalent. -/
theorem multiBlockLSymbolGaugeEquiv_endpoints_of_continuous_path_of_isFusionRing
    {M : Fin r → Fin s → Fin s → ℕ} (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} (γ : unitInterval → MultiBlockLSymbols Nf M)
    (hCont : Continuous γ) (hMem : ∀ t : unitInterval, γ t ∈ MultiBlockCoupledPentagonLocus F) :
    MultiBlockLSymbolGaugeEquiv (γ 1) (γ 0) :=
  multiBlockLSymbolGaugeEquiv_endpoints_of_regauged_subsequence_path_of_isFusionRing hN hMe γ hMem
    fun _ _ hx ↦ ⟨id, fun _ _ _ _ ↦ 1, strictMono_id,
      (hCont.continuousAt.tendsto.comp hx).congr fun _ ↦ (regaugeMultiBlockLSymbols_one _).symm⟩

/-- **Paths with varying multiplicities:** let `L t` be coupled-pentagon solutions with
multiplicities `M t` and `M 0 e x y = δ_{x,y}`. If every convergent sequence of parameters has a
subsequence along which suitable regaugings converge to the solution at the limit parameter up to
a permutation of the blocks, then `L 1` and `L 0` are equivalent up to a permutation of the blocks
and a gauge. -/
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
  multiBlockLSymbolPermGaugeEquiv_endpoints_of_localRigidity_and_orbitClosed M L hMem
    (fun _ hL' hEq ↦ by
      obtain ⟨σ, rfl, _⟩ := hEq
      exact exists_open_nhds_multiBlockGaugeEquiv_of_isFusionRing hN
        (permuteMultiplicity_unit hMe₀ σ) hL')
    (fun τ _ hCl hL' ↦
      (closure_orbit_inter_multiBlockCoupledPentagon_eq_of_isFusionRing hN
        (permuteMultiplicity_unit hMe₀ τ)
        ⟨isInvertibleMultiBlockLSymbol_permute τ (hMem 0).1,
          multiBlockCoupledPentagon_permute τ (hMem 0).2⟩).subset ⟨hCl, hL'⟩)
    hSeq

namespace MultiBlockFusionPointwiseNormalMPSGroundPath

/-- **Phase invariance for a fusion ring:** along a symmetric gapped path whose ground states are
exact matrix product states with normal blocks, where the fusion tensors satisfy the `F`-move for
a fixed `F` and `M₀ e x y = δ_{x,y}`, the action `L`-symbols at the two ends agree up to a
permutation of the blocks and a gauge. No unitarity or Haar cointegral is assumed.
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
  obtain ⟨M, L, hMem, hMatchEnd, hSeq⟩ := Q.exists_subseq_perm_regauged_tendsto hχ VF WF hF
  have hEnd₀' : IsMultiBlockGroundSpace (P.interaction (0 : unitInterval)) A₀ := by
    change IsMultiBlockGroundSpace (P.interaction 0) A₀; rw [P.interaction_zero]; exact hEnd₀
  have hEnd₁' : IsMultiBlockGroundSpace (P.interaction (1 : unitInterval)) A₁ := by
    change IsMultiBlockGroundSpace (P.interaction 1) A₁; rw [P.interaction_one]; exact hEnd₁
  have hL0 := hMatchEnd 0 hD₀ hA₀Norm hA₀Sep hEnd₀' hAct₀
  have hL1 := hMatchEnd 1 hD₁ hA₁Norm hA₁Sep hEnd₁' hAct₁
  have hMeL0 : ∀ x y : Fin s, M 0 e x y = if x = y then 1 else 0 := by
    obtain ⟨σ, hM, _⟩ := hL0
    exact hM ▸ permuteMultiplicity_unit hMe₀ σ
  have h10 :=
    multiBlockLSymbolPermGaugeEquiv_endpoints_of_permuted_regauged_subsequence_path_of_isFusionRing
      hN M L (hMem F hFmove) hMeL0 hSeq
  exact (multiBlockLSymbolPermGaugeEquiv_iff_actionLMatrixPermGaugeEquiv ..).mp
    ((hL0.symm.trans h10.symm).trans hL1)

end MultiBlockFusionPointwiseNormalMPSGroundPath

end PathAndPhaseInvariance
end MPSTensor.MPOSymmetry
