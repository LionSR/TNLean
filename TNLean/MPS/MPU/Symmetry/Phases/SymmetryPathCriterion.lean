/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Equivalence.Equivalence
public import TNLean.MPS.MPU.StandardForm.StandardFormInterpolation
public import TNLean.MPS.MPU.Index.RepresentativeIndex
import TNLean.MPS.MPU.Equivalence.PhysicalMatrixBlocking
import TNLean.MPS.MPU.StandardForm.SourceFactorChoiceGates
import TNLean.MPS.MPU.Symmetry.Phases.TimeReversalSignInvariance
import TNLean.MPS.MPU.StandardForm.FundamentalTheoremGatesSupplied
import TNLean.MPS.MPU.Symmetry.Phases.ContinuousStandardFormPath
import TNLean.MPS.MPU.CanonicalForm.TransferStabilizationConverse
import TNLean.MPS.MPU.Index.GeneralIndexContinuity
import TNLean.MPS.MPU.StandardForm.VirtualGaugePath
import TNLean.MPS.MPU.Equivalence.EquivalenceIndex

/-!
# The symmetry-preserving standard-form path criterion

Lemma `lem:equivalent-symmetry` of arXiv:1703.09188 (lines 1369--1376) states
that two MPUs described by simple tensors are strictly equivalent under a
symmetry `S` if and only if their standard-form unitaries are joined by
continuous families `u(p), v(p)` whose generated MPUs are invariant under `S`.
Strict equivalence under `S` is Definition `def:strictly-equivalent-symmetry`
(lines 1345--1354), `StrictlyEquivalentUnderSymmetry`.

This file proves the reverse direction for every blocking length `k`. The
tensors built from the gates form a continuous path of tensors on blocks of
`2k` sites. At each endpoint, the block of the given tensor and the tensor
built from its gates are standard forms with the same gates, and
interpolating their half factors joins them through tensors with the same
periodic operators (`TwoSiteStandardFormData.joinedIn_sameMPOSet_padBond`),
hence through invariant MPUs. For `k = 1`, with the lengths of `U^{(N)}`
counted on the two-spin standard-form chain
(`docs/paper-gaps/mpu_standard_form_canonical_convention.tex`,
`docs/paper-gaps/mpu_standard_form_parity_gap.tex`), this is the source's
reverse direction.

Conversely, a symmetric path of MPU tensors joining two simple tensors in
canonical form II, together with continuous gates for its blocks of `k`
sites whose ranks are fixed by the index, gives continuous gates for the
`k`-site blocks of the endpoints that generate MPUs invariant under the
symmetry blocked `2k` sites (`gatePath_of_symmetricPath`).

**Scope restriction (blocked symmetric path):** the proof of the forward
direction through Corollary `coruvSF` yields gates only after blocking `2k₀`
sites, `k₀ ≤ D⁴`, so the forward statement here is the blocked one. The
unblocked forward claim is refuted for general symmetries
(`SymmetryPathCriterionCounterexample.lean`). For complex conjugation it is
proved when one rank is odd (`ConjugationDeterminantInvariant.lean`) and refuted
at even ranks (`ConjugationEvenRankUnrestricted.lean`). The symmetry is imposed
at positive chain lengths. See
`docs/paper-gaps/mpu_symmetry_path_criterion_blocking.tex`.

## Main results

* `MPOTensor.strictlyEquivalentUnderSymmetry_reindexPhysical_of_gate_path`: the reverse
  direction for standard forms on pairs of sites, after a physical relabelling.
* `MPOTensor.strictlyEquivalentUnderSymmetry_blockOp_of_gate_path`: the reverse
  direction after blocking `2k` sites.
* `MPOTensor.strictlyEquivalentUnderSymmetry_blockOp_two_of_gate_path`: the reverse
  direction on the standard-form chain, with gates on pairs of original sites.
* `MPOTensor.gatePath_of_symmetricPath`: the forward direction from gate data along
  a symmetric path, as supplied by Corollary `coruvSF`.
* `MPOTensor.exists_gate_path_of_strictlyEquivalentUnderSymmetry`: the forward
  direction after blocking.
* `MPOTensor.exists_strictlyEquivalentUnderSymmetry_blockOp_iff_exists_gate_path`: the criterion,
  with a common blocking on both sides.
-/

@[expose] public section

open scoped Matrix

namespace MPOTensor

variable {α β : Type*} {D D₁ D₂ ℓ r : ℕ}

/-- Physical relabelling depends continuously on the tensor. -/
theorem continuous_reindexPhysical (e : β ≃ α) :
    Continuous fun W : MPTensor (α × α) (Fin D) ↦ reindexPhysical e W :=
  continuous_pi fun ⟨i, j⟩ ↦ continuous_apply (e i, e j)

/-- Being an MPU and being invariant under a symmetry acting at positive lengths
depend only on the periodic operators at positive lengths. -/
theorem isMPU_and_isInvariant_of_mpo_eq [Fintype α] [DecidableEq α]
    {T : FiniteChainOperatorSymmetry α}
    (hpos : ∀ N ∈ T.applicable, 0 < N) {D' : ℕ}
    {X : MPTensor (α × α) (Fin D)} {Y : MPTensor (α × α) (Fin D')}
    (h : ∀ N : ℕ, 0 < N → mpo X N = mpo Y N) (hY : IsMPU Y)
    (hYi : IsInvariantUnderSymmetry T Y) :
    IsMPU X ∧ IsInvariantUnderSymmetry T X := by
  refine ⟨fun N hN ↦ ?_, fun N hN ↦ ?_⟩
  · rw [h N (by omega)]
    exact hY N hN
  · rw [h N (hpos N hN)]
    exact hYi hN

/-- A path of tensors with the periodic operators of `W`, relabelled and padded,
is a path of symmetric MPU tensors when the relabelled `W` has the operators of
a symmetric MPU `Y`. -/
theorem joinedIn_symmetric_of_sameMPOSet [Fintype β] [DecidableEq β] (e : β ≃ α)
    {T : FiniteChainOperatorSymmetry β} (hpos : ∀ N ∈ T.applicable, 0 < N)
    {D' E : ℕ} (hD : D ≤ D') {W a b : MPTensor (α × α) (Fin D)}
    (hab : JoinedIn (SameMPOSet W) a b)
    {Y : MPTensor (β × β) (Fin E)}
    (hWY : ∀ N : ℕ, 0 < N → mpo (reindexPhysical e W) N = mpo Y N)
    (hY : IsMPU Y) (hYi : IsInvariantUnderSymmetry T Y) :
    JoinedIn {X : MPTensor (β × β) (Fin D') | IsMPU X ∧ IsInvariantUnderSymmetry T X}
      (reindexPhysical e (padBond a D' hD)) (reindexPhysical e (padBond b D' hD)) := by
  obtain ⟨γ, hγ⟩ := hab
  refine ⟨γ.map ((continuous_reindexPhysical e).comp (continuous_padBond D' hD)),
    fun t ↦ isMPU_and_isInvariant_of_mpo_eq hpos (fun N hN ↦ ?_) hY hYi⟩
  have : NeZero N := ⟨hN.ne'⟩
  simp only [Path.map_coe, Function.comp_apply]
  rw [mpo_reindexPhysical, mpo_padBond, hγ t N hN, ← mpo_reindexPhysical]
  exact hWY N hN

/-- **Reverse direction of the symmetry path criterion, for relabelled
standard forms.** Let `W₁, W₂` be tensors on pairs of sites with standard forms
whose gates `u(0), v(0)` and `u(1), v(1)` are joined by continuous families of
unitary gates, and relabel the physical index by `e`. If the relabelled MPU
generated by `u(p), v(p)` is invariant under `S` for every `p` and the
relabelled tensors are in canonical form, then they are strictly equivalent
under `S`.

Source: arXiv:1703.09188, Lemma `lem:equivalent-symmetry`, lines 1369--1376,
"if" direction, with Definition `def:strictly-equivalent-symmetry`
(lines 1345--1354). The symmetry is imposed at positive lengths only. -/
theorem strictlyEquivalentUnderSymmetry_reindexPhysical_of_gate_path
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : β ≃ (Fin 2 → α))
    {S : FiniteChainOperatorSymmetry β} (hpos : ∀ N ∈ S.applicable, 0 < N)
    {W₁ : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D₁)}
    {W₂ : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D₂)}
    (hcf₁ : MPTensor.IsMPUCanonicalForm (reindexPhysical e W₁))
    (hcf₂ : MPTensor.IsMPUCanonicalForm (reindexPhysical e W₂))
    (u : unitInterval → Matrix (Fin ℓ × Fin r) (α × α) ℂ)
    (v : unitInterval → Matrix (α × α) (Fin r × Fin ℓ) ℂ)
    (hu : Continuous u) (hv : Continuous v)
    (hu' : ∀ p, (u p).IsUnitaryBetween) (hv' : ∀ p, (v p).IsUnitaryBetween)
    (S₁ : TwoSiteStandardFormData W₁ (u 0) (v 0))
    (S₂ : TwoSiteStandardFormData W₂ (u 1) (v 1))
    (hinv : ∀ p, IsInvariantUnderSymmetry S
      (reindexPhysical e (standardFormTensorOfGates (u p) (v p)))) :
    StrictlyEquivalentUnderSymmetry S (reindexPhysical e W₁) (reindexPhysical e W₂)
      (Equiv.refl _) := by
  have : Nonempty α := S₁.phys_nonempty
  have : NeZero ℓ := ⟨S₁.left_pos.ne'⟩
  have : NeZero r := ⟨S₁.right_pos.ne'⟩
  let b := Fintype.card α
  let G : unitInterval → MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin (b * r)) := fun p ↦
    standardFormTensorOfGates (u p) (v p)
  let SG : ∀ p, TwoSiteStandardFormData (G p) (u p) (v p) := fun p ↦
    standardFormTensorOfGatesData _ _ (hu' p) (hv' p)
  have hGmpu : ∀ p, IsMPU (reindexPhysical e (G p)) := fun p ↦
    (isMPU_standardFormTensorOfGates _ _ (hu' p) (hv' p)).reindexPhysical e
  set D' := D₁ + b * r + D₂
  have hb₁ : D₁ + b * r ≤ D' := by omega
  have hb₂ : b * r + D₂ ≤ D' := by omega
  have hbr : b * r ≤ D' := by omega
  have hpad : ∀ {D₀ : ℕ} (W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D₀)) (h : D₀ ≤ D'),
      reindexPhysical e (padBond W D' h) = padBond (reindexPhysical e W) D' h :=
    fun _ _ ↦ rfl
  -- First leg: from `W₁` to the tensor of the gates at `0`.
  have hA := joinedIn_symmetric_of_sameMPOSet e hpos hb₁
    (S₁.joinedIn_sameMPOSet_padBond (SG 0)) (Y := reindexPhysical e (G 0))
    (fun N hN ↦ by
      have : NeZero N := ⟨hN.ne'⟩
      rw [mpo_reindexPhysical, mpo_padBond, S₁.mpo_eq_of_same_gates (SG 0) N hN,
        ← mpo_reindexPhysical])
    (hGmpu 0) (hinv 0)
  -- Last leg: from the tensor of the gates at `1` to `W₂`.
  have hC := joinedIn_symmetric_of_sameMPOSet e hpos hb₂
    ((SG 1).joinedIn_sameMPOSet_padBond S₂) (Y := reindexPhysical e (G 1))
    (fun N hN ↦ by
      have : NeZero N := ⟨hN.ne'⟩
      rw [mpo_reindexPhysical, mpo_padBond, ← mpo_reindexPhysical])
    (hGmpu 1) (hinv 1)
  -- Middle leg: the tensors of the gates along the path.
  have hB : JoinedIn {X : MPTensor (β × β) (Fin D') | IsMPU X ∧ IsInvariantUnderSymmetry S X}
      (reindexPhysical e (padBond (G 0) D' hbr)) (reindexPhysical e (padBond (G 1) D' hbr)) := by
    refine ⟨⟨⟨fun p ↦ reindexPhysical e (padBond (G p) D' hbr),
      (continuous_reindexPhysical e).comp ((continuous_padBond D' hbr).comp
        (continuous_standardFormTensorOfGates hu hv))⟩, rfl, rfl⟩, fun p ↦ ?_⟩
    refine isMPU_and_isInvariant_of_mpo_eq hpos (fun N hN ↦ ?_) (hGmpu p) (hinv p)
    have : NeZero N := ⟨hN.ne'⟩
    change mpo (reindexPhysical e (padBond (G p) D' hbr)) N = _
    rw [mpo_reindexPhysical, mpo_padBond, ← mpo_reindexPhysical]
  simp only [padBond_padBond] at hA hC
  rw [hpad] at hA
  rw [hpad W₂] at hC
  refine ⟨hcf₁, hcf₂, D', by omega, by omega, ?_⟩
  exact hA.trans (hB.trans hC)

/-- **Reverse direction of the symmetry path criterion.** Let `𝒰₁, 𝒰₂` be
tensors in canonical form II, fix a blocking length `k`, and let
`u(p), v(p)` be continuous families of unitary gates such that `u(0), v(0)` are
standard-form gates of the two-site block of `𝒰₁` blocked `k` times, `u(1), v(1)`
those of `𝒰₂`, and the MPU generated by `u(p), v(p)` is invariant under the
symmetry `S` at every `p`. Then the blocks of `2k` sites of `𝒰₁` and `𝒰₂` are
strictly equivalent under the blocked symmetry.

For `k = 1` this is the reverse direction of Lemma `lem:equivalent-symmetry`
with lengths counted on the two-spin standard-form chain, see
`strictlyEquivalentUnderSymmetry_blockOp_two_of_gate_path`.

Source: arXiv:1703.09188, Lemma `lem:equivalent-symmetry`, lines 1369--1376,
"if" direction, with Definition `def:strictly-equivalent-symmetry`
(lines 1345--1354) and the reading of standard forms in
`docs/paper-gaps/mpu_standard_form_canonical_convention.tex`. The symmetry is
imposed at positive lengths only. -/
theorem strictlyEquivalentUnderSymmetry_blockOp_of_gate_path
    [Fintype α] [DecidableEq α]
    {S : FiniteChainOperatorSymmetry α} (hpos : ∀ N ∈ S.applicable, 0 < N)
    {𝒰₁ : MPTensor (α × α) (Fin D₁)} {𝒰₂ : MPTensor (α × α) (Fin D₂)}
    (h₁ : IsMPUCanonicalFormII 𝒰₁) (h₂ : IsMPUCanonicalFormII 𝒰₂) {k : ℕ} (hk : 0 < k)
    (u : unitInterval → Matrix (Fin ℓ × Fin r) ((Fin k → α) × (Fin k → α)) ℂ)
    (v : unitInterval → Matrix ((Fin k → α) × (Fin k → α)) (Fin r × Fin ℓ) ℂ)
    (hu : Continuous u) (hv : Continuous v)
    (hu' : ∀ p, (u p).IsUnitaryBetween) (hv' : ∀ p, (v p).IsUnitaryBetween)
    (S₁ : TwoSiteStandardFormData ((𝒰₁.blockOp k).blockOp 2) (u 0) (v 0))
    (S₂ : TwoSiteStandardFormData ((𝒰₂.blockOp k).blockOp 2) (u 1) (v 1))
    (hinv : ∀ p, IsInvariantUnderSymmetry (S.block (2 * k))
      (reindexPhysical (twoSiteDirectBlockEquiv α k) (standardFormTensorOfGates (u p) (v p)))) :
    StrictlyEquivalentUnderSymmetry (S.block (2 * k))
      (𝒰₁.blockOp (2 * k)) (𝒰₂.blockOp (2 * k)) (Equiv.refl _) := by
  have : Nonempty α := h₁.nonempty_phys
  have hB₁ := reindexPhysical_blockOp_two_blockOp_two_mul 𝒰₁ k
  have hB₂ := reindexPhysical_blockOp_two_blockOp_two_mul 𝒰₂ k
  have h := strictlyEquivalentUnderSymmetry_reindexPhysical_of_gate_path
    (twoSiteDirectBlockEquiv α k) (fun N hN ↦ Nat.pos_of_mul_pos_right (hpos _ hN))
    (hB₁ ▸ (h₁.blockOp (2 * k) (by omega)).isMPUCanonicalForm)
    (hB₂ ▸ (h₂.blockOp (2 * k) (by omega)).isMPUCanonicalForm)
    u v hu hv hu' hv' S₁ S₂ hinv
  rwa [hB₁, hB₂] at h

/-- **The reverse direction of the symmetry path criterion on the standard-form
chain.** If continuous families of unitary gates join standard-form gates of
the two-site blocks of `𝒰₁` and `𝒰₂` through gates generating MPUs invariant
under `S` blocked two sites, then the two-site blocks of `𝒰₁` and `𝒰₂` are
strictly equivalent under the blocked symmetry. With the lengths of `U^{(N)}`
counted on the two-spin standard-form chain, as in
`docs/paper-gaps/mpu_standard_form_canonical_convention.tex` and
`docs/paper-gaps/mpu_standard_form_parity_gap.tex`, this is the "if" direction
of the source lemma.

Source: arXiv:1703.09188, Lemma `lem:equivalent-symmetry`, lines 1369--1376,
"if" direction. -/
theorem strictlyEquivalentUnderSymmetry_blockOp_two_of_gate_path
    [Fintype α] [DecidableEq α]
    {S : FiniteChainOperatorSymmetry α} (hpos : ∀ N ∈ S.applicable, 0 < N)
    {𝒰₁ : MPTensor (α × α) (Fin D₁)} {𝒰₂ : MPTensor (α × α) (Fin D₂)}
    (h₁ : IsMPUCanonicalFormII 𝒰₁) (h₂ : IsMPUCanonicalFormII 𝒰₂)
    (u : unitInterval → Matrix (Fin ℓ × Fin r) (α × α) ℂ)
    (v : unitInterval → Matrix (α × α) (Fin r × Fin ℓ) ℂ)
    (hu : Continuous u) (hv : Continuous v)
    (hu' : ∀ p, (u p).IsUnitaryBetween) (hv' : ∀ p, (v p).IsUnitaryBetween)
    (S₁ : TwoSiteStandardFormData (𝒰₁.blockOp 2) (u 0) (v 0))
    (S₂ : TwoSiteStandardFormData (𝒰₂.blockOp 2) (u 1) (v 1))
    (hinv : ∀ p, IsInvariantUnderSymmetry (S.block 2) (standardFormTensorOfGates (u p) (v p))) :
    StrictlyEquivalentUnderSymmetry (S.block 2)
      (𝒰₁.blockOp 2) (𝒰₂.blockOp 2) (Equiv.refl _) := by
  have : Nonempty α := h₁.nonempty_phys
  exact strictlyEquivalentUnderSymmetry_reindexPhysical_of_gate_path
    (Equiv.refl (Fin 2 → α)) (fun N hN ↦ Nat.pos_of_mul_pos_right (hpos _ hN))
    (h₁.blockOp 2 (by omega)).isMPUCanonicalForm
    (h₂.blockOp 2 (by omega)).isMPUCanonicalForm
    u v hu hv hu' hv' S₁ S₂ hinv

/-- **Endpoint gates of the right ranks are standard-form gates of the block.**
Let `𝒰` be a simple tensor in canonical form II and `k ≥ 1`. If gates `u, v`
present the two-site block of some tensor `V` with the periodic operators of
the `k`-site block of `𝒰`, and the right rank of `u` matches the index of `𝒰`,
then `u, v` are also standard-form gates of the two-site block of the
`k`-site block of `𝒰` itself.

Source: arXiv:1703.09188, Theorem `FundamentalMPU` (lines 640--652) and the
index formula after `def:index` (lines 686--688). -/
theorem IsMPUCanonicalFormII.nonempty_twoSiteStandardFormData_blockOp_of_index
    [Fintype α] [DecidableEq α]
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPUCanonicalFormII U) (hs : IsMPUSimple U)
    {k : ℕ} (hk : 0 < k)
    {E : ℕ} {V : MPTensor ((Fin k → α) × (Fin k → α)) (Fin E)}
    {u : Matrix (Fin ℓ × Fin r) ((Fin k → α) × (Fin k → α)) ℂ}
    {v : Matrix ((Fin k → α) × (Fin k → α)) (Fin r × Fin ℓ) ℂ}
    (hV : ∀ N : ℕ, 0 < N → mpo V N = mpo (U.blockOp k) N)
    (T : TwoSiteStandardFormData (V.blockOp 2) u v)
    (hidx : hU.index = Real.logb 2 ((r : ℝ) / (Fintype.card (Fin k → α) : ℕ))) :
    Nonempty (TwoSiteStandardFormData ((U.blockOp k).blockOp 2) u v) := by
  have hK := hU.blockOp k hk
  have hKs : IsMPUSimple (U.blockOp k) := hs.blockOp k hk
  let TK := hK.twoSiteStandardFormData hKs
  have : Nonempty α := hU.nonempty_phys
  have hdk : (0 : ℝ) < (Fintype.card (Fin k → α) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Fin k → α))
  have hr : r = r[U.blockOp k] := by
    have hidx' : hU.index =
        Real.logb 2 ((r[U.blockOp k] : ℝ) / (Fintype.card (Fin k → α) : ℕ)) := by
      simpa only [Fintype.card_fun, Fintype.card_fin] using hU.index_eq_logb_rightRank_div hk hKs
    have h := hidx.symm.trans hidx'
    have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast T.right_pos
    have hrK0 : (0 : ℝ) < (r[U.blockOp k] : ℝ) := by exact_mod_cast TK.right_pos
    have h' : (r : ℝ) / (Fintype.card (Fin k → α) : ℝ) =
        (r[U.blockOp k] : ℝ) / (Fintype.card (Fin k → α) : ℝ) :=
      Real.logb_injOn_pos (b := 2) (by norm_num) (div_pos hr0 hdk) (div_pos hrK0 hdk) h
    have : (r : ℝ) = r[U.blockOp k] := (div_left_inj₀ hdk.ne').mp h'
    exact_mod_cast this
  have hcard : ∀ {a b : ℕ} (w : Matrix (Fin a × Fin b) ((Fin k → α) × (Fin k → α)) ℂ),
      w.IsUnitaryBetween → a * b = Fintype.card (Fin k → α) * Fintype.card (Fin k → α) := by
    intro a b w hw
    have h1 := Matrix.IsIsometry.card_le w hw.1
    have h2 := Matrix.IsCoisometry.card_le w hw.2
    simp only [Fintype.card_prod, Fintype.card_fin] at h1 h2
    omega
  have hℓ : ℓ = ℓ[U.blockOp k] := by
    have h1 := hcard u T.u_unitary
    have h2 := hcard _ TK.u_unitary
    rw [hr] at h1
    exact Nat.eq_of_mul_eq_mul_right TK.right_pos (h1.trans h2.symm)
  subst hr
  subst hℓ
  obtain ⟨x, y, hu, hv⟩ := TK.exists_gate_gauges_of_mpo_eq T (fun N hN ↦
    (mpo_blockOp_eq_of_mpo_eq hV 2 (by norm_num) N (by omega)).symm)
  rw [hu, hv]
  exact ⟨TK.ofGateGauges x y⟩

/-- **Forward direction of the symmetry path criterion, from gate data along a
path.** Let `𝒰₁, 𝒰₂` be simple tensors in canonical form II and `p ↦ γ(p)` a
continuous path of MPU tensors invariant under `S`, with the periodic operators
of `𝒰₁` at `0` and of `𝒰₂` at `1`. Suppose continuous gates `u(p), v(p)` on
blocks of `k` sites present, at every `p`, the two-site block of a tensor with
the operators of the `k`-site block of `γ(p)`, and that their right rank is
fixed by the index. Then `u(0), v(0)` and `u(1), v(1)` are standard-form gates
of the two-site blocks of the `k`-site blocks of `𝒰₁` and `𝒰₂`, the gates are
unitary, and the MPU generated by `u(p), v(p)` is invariant under the symmetry
blocked `2k` sites, for every `p`.

Source: arXiv:1703.09188, Lemma `lem:equivalent-symmetry`, lines 1369--1376,
"only if" direction, with the proof of Corollary `coruvSF` (lines 877--884)
supplying the gates. The symmetry is imposed at positive lengths only. -/
theorem gatePath_of_symmetricPath
    [Fintype α] [DecidableEq α]
    {S : FiniteChainOperatorSymmetry α} (hpos : ∀ N ∈ S.applicable, 0 < N)
    {𝒰₁ : MPTensor (α × α) (Fin D₁)} {𝒰₂ : MPTensor (α × α) (Fin D₂)}
    (h₁ : IsMPUCanonicalFormII 𝒰₁) (h₂ : IsMPUCanonicalFormII 𝒰₂)
    (hs₁ : IsMPUSimple 𝒰₁) (hs₂ : IsMPUSimple 𝒰₂)
    {E : ℕ} {γ : unitInterval → MPTensor (α × α) (Fin E)} (hγ : Continuous γ)
    (hMPU : ∀ p, IsMPU (γ p)) (hinvγ : ∀ p, IsInvariantUnderSymmetry S (γ p))
    (hγ₀ : ∀ N : ℕ, 0 < N → mpo (γ 0) N = mpo 𝒰₁ N)
    (hγ₁ : ∀ N : ℕ, 0 < N → mpo (γ 1) N = mpo 𝒰₂ N)
    {k : ℕ} (hk : 0 < k)
    {u : unitInterval → Matrix (Fin ℓ × Fin r) ((Fin k → α) × (Fin k → α)) ℂ}
    {v : unitInterval → Matrix ((Fin k → α) × (Fin k → α)) (Fin r × Fin ℓ) ℂ}
    (hind : ∀ [Nonempty α] [NeZero E], (hMPU 0).index =
      Real.logb 2 ((r : ℝ) / (Fintype.card (Fin k → α) : ℕ)))
    (hsf : ∀ p, ∃ (D' : ℕ) (V : MPTensor ((Fin k → α) × (Fin k → α)) (Fin D')),
      (∀ N : ℕ, 0 < N → mpo V N = mpo ((γ p).blockOp k) N) ∧
        Nonempty (TwoSiteStandardFormData (V.blockOp 2) (u p) (v p))) :
    Nonempty (TwoSiteStandardFormData ((𝒰₁.blockOp k).blockOp 2) (u 0) (v 0)) ∧
      Nonempty (TwoSiteStandardFormData ((𝒰₂.blockOp k).blockOp 2) (u 1) (v 1)) ∧
      (∀ p, (u p).IsUnitaryBetween) ∧ (∀ p, (v p).IsUnitaryBetween) ∧
      ∀ p, IsInvariantUnderSymmetry (S.block (2 * k))
        (reindexPhysical (twoSiteDirectBlockEquiv α k)
          (standardFormTensorOfGates (u p) (v p))) := by
  have : Nonempty α := h₁.nonempty_phys
  have : NeZero E := (hMPU 0).neZero_bond
  choose D' V hV hS using hsf
  have : NeZero ℓ := ⟨(hS 0).some.left_pos.ne'⟩
  have : NeZero r := ⟨(hS 0).some.right_pos.ne'⟩
  have hidx : (hMPU 0).index = Real.logb 2 ((r : ℝ) / (Fintype.card (Fin k → α) : ℕ)) := hind
  -- The blocked operators of `γ` at the endpoints.
  have hblock : ∀ {D₀ : ℕ} {W : MPTensor (α × α) (Fin D₀)} (p : unitInterval),
      (∀ N : ℕ, 0 < N → mpo (γ p) N = mpo W N) →
      ∀ N : ℕ, 0 < N → mpo (V p) N = mpo (W.blockOp k) N := by
    intro D₀ W p h N hN
    rw [hV p N hN, mpo_blockOp, mpo_blockOp, h (N * k) (Nat.mul_pos hN hk)]
  refine ⟨h₁.nonempty_twoSiteStandardFormData_blockOp_of_index hs₁ hk
      (hblock 0 hγ₀) (hS 0).some ?_,
    h₂.nonempty_twoSiteStandardFormData_blockOp_of_index hs₂ hk
      (hblock 1 hγ₁) (hS 1).some ?_,
    fun p ↦ (hS p).some.u_unitary, fun p ↦ (hS p).some.v_unitary, fun p ↦ ?_⟩
  · rw [← (hMPU 0).index_eq_canonical_representative h₁ fun N hN ↦ (hγ₀ N hN).symm, hidx]
  · rw [← (hMPU 1).index_eq_canonical_representative h₂ fun N hN ↦ (hγ₁ N hN).symm,
      ← IsMPU.index_const_of_continuous hγ hMPU 0 1, hidx]
  · have hposB : ∀ N ∈ (S.block (2 * k)).applicable, 0 < N :=
      fun N hN ↦ Nat.pos_of_mul_pos_right (hpos _ hN)
    let T := (hS p).some
    let G := standardFormTensorOfGatesData (u p) (v p) T.u_unitary T.v_unitary
    refine (isMPU_and_isInvariant_of_mpo_eq hposB (fun N hN ↦ ?_)
      ((hMPU p).blockOp (2 * k) (by omega))
      ((hinvγ p).blockOp (2 * k))).2
    rw [← reindexPhysical_blockOp_two_blockOp_two_mul, mpo_reindexPhysical,
      mpo_reindexPhysical, G.mpo_eq_of_same_gates T N hN,
      mpo_blockOp_eq_of_mpo_eq (hV p) 2 (by norm_num) N hN]

/-- **Forward direction of the symmetry path criterion, after blocking.** Let
`𝒰₁, 𝒰₂` be simple tensors in canonical form II that are strictly equivalent
under a symmetry `S` imposed at positive lengths. Then for some block length
`k > 0` there are continuous families of unitary gates `u(p), v(p)` on blocks of
`k` sites such that `u(0), v(0)` and `u(1), v(1)` are standard-form gates of the
two-site blocks of the `k`-site blocks of `𝒰₁` and `𝒰₂`, and the MPU generated
by `u(p), v(p)` is invariant under `S` blocked `2k` sites for every `p`. The
printed forward direction asks for this with `k = 1`; see
`docs/paper-gaps/mpu_symmetry_path_criterion_blocking.tex`.

Source: arXiv:1703.09188, Lemma `lem:equivalent-symmetry`, lines 1369--1379,
"only if" direction, through Corollary `coruvSF` (lines 869--875). -/
theorem exists_gate_path_of_strictlyEquivalentUnderSymmetry
    [Fintype α] [DecidableEq α]
    {S : FiniteChainOperatorSymmetry α} (hpos : ∀ N ∈ S.applicable, 0 < N)
    {𝒰₁ : MPTensor (α × α) (Fin D₁)} {𝒰₂ : MPTensor (α × α) (Fin D₂)}
    (h₁ : IsMPUCanonicalFormII 𝒰₁) (h₂ : IsMPUCanonicalFormII 𝒰₂)
    (hs₁ : IsMPUSimple 𝒰₁) (hs₂ : IsMPUSimple 𝒰₂)
    (h : StrictlyEquivalentUnderSymmetry S 𝒰₁ 𝒰₂ (Equiv.refl _)) :
    ∃ k : ℕ, 0 < k ∧ ∃ (ℓ r : ℕ)
      (u : unitInterval → Matrix (Fin ℓ × Fin r) ((Fin k → α) × (Fin k → α)) ℂ)
      (v : unitInterval → Matrix ((Fin k → α) × (Fin k → α)) (Fin r × Fin ℓ) ℂ),
      Continuous u ∧ Continuous v ∧
      (∀ p, (u p).IsUnitaryBetween) ∧ (∀ p, (v p).IsUnitaryBetween) ∧
      Nonempty (TwoSiteStandardFormData ((𝒰₁.blockOp k).blockOp 2) (u 0) (v 0)) ∧
      Nonempty (TwoSiteStandardFormData ((𝒰₂.blockOp k).blockOp 2) (u 1) (v 1)) ∧
      ∀ p, IsInvariantUnderSymmetry (S.block (2 * k))
        (reindexPhysical (twoSiteDirectBlockEquiv α k)
          (standardFormTensorOfGates (u p) (v p))) := by
  have : Nonempty α := h₁.nonempty_phys
  obtain ⟨-, -, D', ha, hb, hJ⟩ := h
  let γ := hJ.somePath
  have hγmem := hJ.somePath_mem
  have hMPU : ∀ p, IsMPU (γ p) := fun p ↦ (hγmem p).1
  obtain ⟨k, hk, -, ℓ, r, u, v, hind, -, hu, hv, hsf⟩ :=
    IsMPU.exists_continuous_standardForm_of_path γ.continuous hMPU
  have hγ₀ : ∀ N : ℕ, 0 < N → mpo (γ 0) N = mpo 𝒰₁ N := fun N hN ↦ by
    have : NeZero N := ⟨hN.ne'⟩
    rw [γ.source, mpo_reindexPhysical, mpo_padBond]
    rfl
  have hγ₁ : ∀ N : ℕ, 0 < N → mpo (γ 1) N = mpo 𝒰₂ N := fun N hN ↦ by
    have : NeZero N := ⟨hN.ne'⟩
    rw [γ.target, mpo_padBond]
  obtain ⟨S₁, S₂, hu', hv', hinv⟩ := gatePath_of_symmetricPath hpos h₁ h₂ hs₁ hs₂
    γ.continuous hMPU (fun p ↦ (hγmem p).2) hγ₀ hγ₁ hk (fun {_ _} ↦ hind) hsf
  exact ⟨k, hk, ℓ, r, u, v, hu, hv, hu', hv', S₁, S₂, hinv⟩

/-- Relabelling the letters of a two-site standard form by `e` relabels the physical legs of the
two gates and of the two half factors. -/
def TwoSiteStandardFormData.reindexPhysical [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : β ≃ α) {W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ} {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v) :
    TwoSiteStandardFormData
      (MPOTensor.reindexPhysical (Equiv.arrowCongr (Equiv.refl (Fin 2)) e) W)
      (Matrix.reindex (Equiv.refl _) (Equiv.prodCongr e e).symm u)
      (Matrix.reindex (Equiv.prodCongr e e).symm (Equiv.refl _) v) where
  phys_nonempty := S.phys_nonempty.map e.symm
  bond_pos := S.bond_pos
  left_pos := S.left_pos
  right_pos := S.right_pos
  X₁ := fun ic s ↦ S.X₁ (e ic.1, ic.2) s
  X₂ := fun ai t ↦ S.X₂ (ai.1, e ai.2) t
  u_unitary := S.u_unitary.reindex _ _ _
  v_unitary := S.v_unitary.reindex _ _ _
  v_apply i₁ i₂ s t := S.v_apply (e i₁) (e i₂) s t
  W_apply i j a c := S.W_apply (fun n ↦ e (i n)) (fun n ↦ e (j n)) a c

/-- **The symmetry path criterion.** Let `𝒰₁, 𝒰₂` be simple tensors in canonical form II and let
`S` be a symmetry imposed at positive lengths. The blocks of `m` sites of `𝒰₁` and `𝒰₂` are
strictly equivalent under `S` for some `m ≥ 1` if and only if, for some `k ≥ 1`, there are
continuous families of unitary gates `u(p), v(p)` on blocks of `k` sites that are standard-form
gates of `𝒰₁` at `p = 0` and of `𝒰₂` at `p = 1` and generate MPUs invariant under `S`.

The source states the equivalence without blocking. A path of MPUs may have an interaction range
that grows along the path, so the gates exist only for longer blocks; without blocking the
"only if" direction is false (`not_exists_unblocked_gate_path_rangeThreePathSymmetry`).

Source: arXiv:1703.09188, Lemma `lem:equivalent-symmetry`, lines 1369--1379, with Corollary
`coruvSF` (lines 869--884); see
`docs/paper-gaps/mpu_symmetry_path_criterion_blocking.tex`. -/
theorem exists_strictlyEquivalentUnderSymmetry_blockOp_iff_exists_gate_path
    [Fintype α] [DecidableEq α]
    {S : FiniteChainOperatorSymmetry α} (hpos : ∀ N ∈ S.applicable, 0 < N)
    {𝒰₁ : MPTensor (α × α) (Fin D₁)} {𝒰₂ : MPTensor (α × α) (Fin D₂)}
    (h₁ : IsMPUCanonicalFormII 𝒰₁) (h₂ : IsMPUCanonicalFormII 𝒰₂)
    (hs₁ : IsMPUSimple 𝒰₁) (hs₂ : IsMPUSimple 𝒰₂) :
    (∃ m : ℕ, 0 < m ∧ StrictlyEquivalentUnderSymmetry (S.block m)
      (𝒰₁.blockOp m) (𝒰₂.blockOp m) (Equiv.refl _)) ↔
    ∃ k : ℕ, 0 < k ∧ ∃ (ℓ r : ℕ)
      (u : unitInterval → Matrix (Fin ℓ × Fin r) ((Fin k → α) × (Fin k → α)) ℂ)
      (v : unitInterval → Matrix ((Fin k → α) × (Fin k → α)) (Fin r × Fin ℓ) ℂ),
      Continuous u ∧ Continuous v ∧
      (∀ p, (u p).IsUnitaryBetween) ∧ (∀ p, (v p).IsUnitaryBetween) ∧
      Nonempty (TwoSiteStandardFormData ((𝒰₁.blockOp k).blockOp 2) (u 0) (v 0)) ∧
      Nonempty (TwoSiteStandardFormData ((𝒰₂.blockOp k).blockOp 2) (u 1) (v 1)) ∧
      ∀ p, IsInvariantUnderSymmetry (S.block (2 * k))
        (reindexPhysical (twoSiteDirectBlockEquiv α k)
          (standardFormTensorOfGates (u p) (v p))) := by
  constructor
  · rintro ⟨m, hm, h⟩
    obtain ⟨k, hk, ℓ, r, u, v, hu, hv, hu', hv', ⟨S₁⟩, ⟨S₂⟩, hinv⟩ :=
      exists_gate_path_of_strictlyEquivalentUnderSymmetry
        (fun N hN ↦ Nat.pos_of_mul_pos_right (hpos _ hN))
        (h₁.blockOp m hm) (h₂.blockOp m hm) (hs₁.blockOp m hm) (hs₂.blockOp m hm) h
    let e : (Fin (m * k) → α) ≃ (Fin k → Fin m → α) := MPSTensor.nestedBlockEquiv α rfl
    have hblock : ∀ {D₀ : ℕ} (U : MPTensor (α × α) (Fin D₀)),
        reindexPhysical (Equiv.arrowCongr (Equiv.refl (Fin 2)) e)
          (((U.blockOp m).blockOp k).blockOp 2) = (U.blockOp (m * k)).blockOp 2 := by
      intro D₀ U
      rw [← reindexPhysical_nestedBlockEquiv_blockOp_blockOp U (rfl : m * k = m * k),
        blockOp_reindexPhysical]
    refine ⟨m * k, Nat.mul_pos hm hk, ℓ, r,
      fun p ↦ Matrix.reindex (Equiv.refl _) (Equiv.prodCongr e e).symm (u p),
      fun p ↦ Matrix.reindex (Equiv.prodCongr e e).symm (Equiv.refl _) (v p),
      hu.matrix_submatrix _ _, hv.matrix_submatrix _ _,
      fun p ↦ (hu' p).reindex _ _ _, fun p ↦ (hv' p).reindex _ _ _,
      ⟨hblock 𝒰₁ ▸ S₁.reindexPhysical e⟩, ⟨hblock 𝒰₂ ▸ S₂.reindexPhysical e⟩, fun p ↦ ?_⟩
    have : Nonempty α := h₁.nonempty_phys
    have : NeZero ℓ := ⟨S₁.left_pos.ne'⟩
    have : NeZero r := ⟨S₁.right_pos.ne'⟩
    have hlen : 2 * (m * k) = m * (2 * k) := by ring
    -- Reading `2mk` letters as two blocks of `k` words of `m` letters, in either order.
    have hcfg : ((MPSTensor.nestedBlockEquiv α hlen).trans
          (twoSiteDirectBlockEquiv (Fin m → α) k)) =
        (twoSiteDirectBlockEquiv α (m * k)).trans
          (Equiv.arrowCongr (Equiv.refl (Fin 2)) e) := by
      ext σ a j t
      refine congrArg σ (Fin.ext ?_)
      change t.val + m * (j.val + k * a.val) = t.val + m * j.val + m * k * a.val
      ring
    have hinv' := (hinv p).reindex (MPSTensor.nestedBlockEquiv α hlen)
    rw [S.block_block_reindex_nestedBlockEquiv] at hinv'
    let G := standardFormTensorOfGatesData (u p) (v p) (hu' p) (hv' p)
    let G' := standardFormTensorOfGatesData
      (Matrix.reindex (Equiv.refl _) (Equiv.prodCongr e e).symm (u p))
      (Matrix.reindex (Equiv.prodCongr e e).symm (Equiv.refl _) (v p))
      ((hu' p).reindex _ _ _) ((hv' p).reindex _ _ _)
    intro N hN
    have hN0 : 0 < N := Nat.pos_of_mul_pos_right (hpos _ hN)
    have hmpo : mpo (reindexPhysical (twoSiteDirectBlockEquiv α (m * k))
        (standardFormTensorOfGates
          (Matrix.reindex (Equiv.refl _) (Equiv.prodCongr e e).symm (u p))
          (Matrix.reindex (Equiv.prodCongr e e).symm (Equiv.refl _) (v p)))) N =
        mpo (reindexPhysical (MPSTensor.nestedBlockEquiv α hlen)
          (reindexPhysical (twoSiteDirectBlockEquiv (Fin m → α) k)
            (standardFormTensorOfGates (u p) (v p)))) N := by
      rw [mpo_reindexPhysical, G'.mpo_eq_of_same_gates (G.reindexPhysical e) N hN0,
        ← mpo_reindexPhysical]
      congr 1
      funext ⟨σ, τ⟩
      have h := fun σ ↦ (congrArg (· σ) hcfg).symm
      simp only [Equiv.trans_apply] at h
      simp only [reindexPhysical, h]
    rw [hmpo]
    exact hinv' hN
  · rintro ⟨k, hk, ℓ, r, u, v, hu, hv, hu', hv', ⟨S₁⟩, ⟨S₂⟩, hinv⟩
    exact ⟨2 * k, by omega, strictlyEquivalentUnderSymmetry_blockOp_of_gate_path hpos h₁ h₂ hk
      u v hu hv hu' hv' S₁ S₂ hinv⟩

end MPOTensor
