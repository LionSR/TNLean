/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.MetricPhasePath
import TNLean.MPS.CanonicalForm.BlockSeparation.DirectSum
import TNLean.MPS.Symmetry.GappedPath.ConstantDegeneracy
import TNLean.MPS.Tensor.Words.ScaledNormality
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.MetricPhaseClassification

/-!
# Phases of matrix product states with several ground states

A finite family of normal tensors, no two of them related by a gauge and a scalar, spans the ground
spaces of its parent Hamiltonian, so the number of tensors is the ground state degeneracy. Two
families are in the same symmetric gapped phase if, after blocking and in a common physical space,
their parent interactions are joined by a continuous path of symmetric two-site interactions with a
uniform gap.

The symmetry acts on the ground spaces at the two ends by equivalent representations. Without a
symmetry the ground state degeneracy is the only invariant: two families are in the same phase if
and only if they have the same number of tensors. The representatives are the product states and the
GHZ states.

The path between two families with the same number of tensors is the mixed path of arXiv:2203.12563,
used with an empty set of symmetry operators.

## Main results

* `MPSTensor.IsSameDegenerateGappedPhase`: the phase relation.
* `MPSTensor.IsSameDegenerateGappedPhase.exists_scalar_action`: if a group element multiplies the
  ground states at one end by a scalar, it does so at the other end.
* `MPSTensor.isSameDegenerateGappedPhase_one_iff_card_eq`: the classification without symmetry.

## References

* Schuch, Pérez-García and Cirac, arXiv:1010.3732, lines 404–466 and 738–806.
-/

@[expose] public section

open MPTensor Matrix ManyBody ManyBody.Interaction MPSTensor.MPOSymmetry

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace MPSTensor

variable {G : Type} [Group G] {s₀ s₁ d₀ d₁ : ℕ} {D₀ : Fin s₀ → ℕ} {D₁ : Fin s₁ → ℕ}

/-- **The same symmetric gapped phase**, with any number of ground states. After blocking a common
number of sites to the standard form, and in a common physical space that contains the two on-site
representations, up to characters, as orthogonal subrepresentations, the parent interactions of the
two families are joined by a continuous path of symmetric two-site interactions with a uniform gap
on the rings of at least two sites. Source: arXiv:1010.3732, lines 404–466. -/
def IsSameDegenerateGappedPhase (A₀ : ∀ x, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x, MPSTensor d₁ (D₁ x))
    (U₀ : G →* unitaryGroup (Fin d₀) ℂ) (U₁ : G →* unitaryGroup (Fin d₁) ℂ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ WordTupleSpanTop A₀ k ∧ WordTupleSpanTop A₁ k ∧
    ∃ (m : ℕ) (U : G →* unitaryGroup (Fin m) ℂ) (χ₀ χ₁ : G →* ℂ),
      (∀ g, ‖χ₀ g‖ = 1) ∧ (∀ g, ‖χ₁ g‖ = 1) ∧
      ∃ (E₀ : Matrix (Fin m) (Fin k → Fin d₀) ℂ) (E₁ : Matrix (Fin m) (Fin k → Fin d₁) ℂ),
        E₀ᴴ * E₀ = 1 ∧ E₁ᴴ * E₁ = 1 ∧ E₀ᴴ * E₁ = 0 ∧
        (∀ g, (U g : Matrix (Fin m) (Fin m) ℂ) * E₀ =
          E₀ * (χ₀ g • piKronecker fun _ : Fin k ↦ (U₀ g : Matrix (Fin d₀) (Fin d₀) ℂ))) ∧
        (∀ g, (U g : Matrix (Fin m) (Fin m) ℂ) * E₁ =
          E₁ * (χ₁ g • piKronecker fun _ : Fin k ↦ (U₁ g : Matrix (Fin d₁) (Fin d₁) ℂ))) ∧
        Nonempty (SymmetricGappedInteractionPath U
          (blockParent fun x ↦ rotatePhysical E₀ (Kraus.block (A₀ x) k))
          (blockParent fun x ↦ rotatePhysical E₁ (Kraus.block (A₁ x) k)))

private theorem wordTupleSpanTop_rotatePhysical_block {s d m k : ℕ} {D : Fin s → ℕ}
    {A : ∀ x, MPSTensor d (D x)} (hA : WordTupleSpanTop A k)
    {E : Matrix (Fin m) (Fin k → Fin d) ℂ} (hE : Eᴴ * E = 1) :
    WordTupleSpanTop (fun x ↦ rotatePhysical E (Kraus.block (A x) k)) 1 := by
  have h := wordTupleSpanTop_block_one A hA
  unfold WordTupleSpanTop at h ⊢
  rwa [span_wordTuple_rotatePhysical_eq_of_leftInverse E Eᴴ hE]

private theorem jointMixedPhysicalEmbeddingLeft_conjTranspose_mul_right {s : ℕ} (d₀ d₁ : ℕ)
    (D₀ D₁ : Fin s → ℕ) : (jointMixedPhysicalEmbeddingLeft d₀ d₁ D₀ D₁)ᴴ *
      jointMixedPhysicalEmbeddingRight d₀ d₁ D₀ D₁ = 0 := by
  ext i j
  rw [jointMixedPhysicalEmbeddingLeft, jointMixedPhysicalEmbeddingRight,
    Matrix.mul_coordinateInclusion]
  simp [Matrix.coordinateInclusion, jointMixedLeftPhysicalEmb, jointMixedRightPhysicalEmb]

private theorem exists_isGapped_blockParent {s d : ℕ} {D : Fin s → ℕ} {A : ∀ x, MPSTensor d (D x)}
    (hs : 0 < s) (hD : ∀ x, 0 < D x) (hA : WordTupleSpanTop A 1) {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    Module.finrank ℂ (ManyBody.groundSpace
        (translationInvariant N (blockParent A)).hamiltonian 0) = s ∧
      ∃ δ : ℝ, 0 < δ ∧ IsGapped (translationInvariant N (blockParent A)).hamiltonian 0 δ := by
  have hf : Module.finrank ℂ
      (ManyBody.groundSpace (translationInvariant N (blockParent A)).hamiltonian 0) = s := by
    rw [ManyBody.groundSpace_zero, ker_hamiltonian_blockParent hs hD hA hN,
      LinearMap.finrank_range_of_inj
      (blockPeriodicMpvMapES_injective_of_span hD hA (by omega)), finrank_euclideanSpace_fin]
  obtain ⟨δ, hδ, h⟩ := exists_hamiltonian_blockParent_gap hs hD hA
  refine ⟨hf, δ, hδ, ?_, fun μ hμ ↦ by simpa using h N hN μ hμ⟩
  rw [← Submodule.one_le_finrank_iff, hf]
  exact hs

/-- The ground state degeneracy is an invariant of the phase. -/
theorem IsSameDegenerateGappedPhase.card_eq {A₀ : ∀ x, MPSTensor d₀ (D₀ x)}
    {A₁ : ∀ x, MPSTensor d₁ (D₁ x)} {U₀ : G →* unitaryGroup (Fin d₀) ℂ}
    {U₁ : G →* unitaryGroup (Fin d₁) ℂ} (h : IsSameDegenerateGappedPhase A₀ A₁ U₀ U₁)
    (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x) : s₀ = s₁ := by
  obtain ⟨k, -, h₀, h₁, m, U, χ₀, χ₁, -, -, E₀, E₁, hE₀, hE₁, -, -, -, ⟨P⟩⟩ := h
  obtain ⟨hf₀, δ₀, hδ₀, hg₀⟩ := exists_isGapped_blockParent hs₀ hD₀
    (wordTupleSpanTop_rotatePhysical_block h₀ hE₀) le_rfl
  obtain ⟨hf₁, δ₁, hδ₁, hg₁⟩ := exists_isGapped_blockParent hs₁ hD₁
    (wordTupleSpanTop_rotatePhysical_block h₁ hE₁) le_rfl
  rw [← hf₀, ← hf₁]
  exact P.toGappedInteractionPath.finrank_groundSpace_eq le_rfl hδ₀ hδ₁ hg₀ hg₁

private theorem toEuclideanLin_mpv {α : Type*} [Fintype α] [DecidableEq α] {m D N : ℕ}
    (E : Matrix (Fin m) α ℂ) (A : MPTensor α (Fin D)) :
    toEuclideanLin (piKronecker fun _ : Fin N ↦ E) (WithLp.toLp 2 (mpv A)) =
      WithLp.toLp 2 (mpv (rotatePhysical E A)) := by
  rw [toLpLin_toLp]
  ext σ
  exact (mpv_rotatePhysical E _ σ).symm

/-- The periodic state on `N` blocked and included sites. -/
private noncomputable def blockedState {d m D : ℕ} {k : ℕ} (E : Matrix (Fin m) (Fin k → Fin d) ℂ)
    (A : MPSTensor d D) (N : ℕ) : EuclideanSpace ℂ (Fin N → Fin m) :=
  WithLp.toLp 2 (mpv (rotatePhysical E (Kraus.block A k)))

private theorem mpv_block {d D k N : ℕ} (A : MPSTensor d D) (σ : Fin N → Fin k → Fin d) :
    mpv (Kraus.block A k) σ = mpv A (Kraus.blockConfigEquiv (Fin d) N k σ) := by
  simp only [mpv, coeff, Kraus.evalWord_block, Kraus.ofFn_blockConfigEquiv]

private theorem toEuclideanLin_blockedState {m d D k N : ℕ} {A : MPSTensor d D}
    {W : Matrix (Fin m) (Fin m) ℂ} {E : Matrix (Fin m) (Fin k → Fin d) ℂ}
    {V : Matrix (Fin d) (Fin d) ℂ} {c : ℂ} (hE : W * E = E * (c • piKronecker fun _ : Fin k ↦ V)) :
    toEuclideanLin (piKronecker fun _ : Fin N ↦ W) (blockedState E A N) =
      c ^ N • blockedState E (rotatePhysical V A) N := by
  have h : rotatePhysical W (rotatePhysical E (Kraus.block A k)) =
      fun i ↦ c • rotatePhysical E (Kraus.block (rotatePhysical V A) k) i := by
    rw [rotatePhysical_rotatePhysical, hE, block_rotatePhysical, rotatePhysical_rotatePhysical]
    funext i
    simp only [rotatePhysical_apply, Finset.smul_sum, smul_smul, Matrix.mul_smul, Matrix.smul_apply,
      smul_eq_mul]
  rw [blockedState, toEuclideanLin_mpv, h]
  ext σ
  exact mpv_smul c _ σ

/-- Two states agree up to a scalar before blocking and inclusion if and only if they do after. -/
private theorem blockedState_eq_smul_iff {m d D D' k N : ℕ} {A : MPSTensor d D}
    {B : MPSTensor d D'} {E : Matrix (Fin m) (Fin k → Fin d) ℂ} (hE : Eᴴ * E = 1) (c : ℂ) :
    blockedState E B N = c • blockedState E A N ↔
      (mpv B : (Fin (N * k) → Fin d) → ℂ) = c • mpv A := by
  have hb : (mpv (Kraus.block B k) : (Fin N → Fin k → Fin d) → ℂ) = c • mpv (Kraus.block A k) ↔
      (mpv B : (Fin (N * k) → Fin d) → ℂ) = c • mpv A := by
    rw [funext_iff, funext_iff, ← (Kraus.blockConfigEquiv (Fin d) N k).forall_congr_right]
    simp only [mpv_block, Pi.smul_apply]
  have hE' {D : ℕ} (C : MPSTensor d D) : toEuclideanLin (piKronecker fun _ : Fin N ↦ E)
      (WithLp.toLp 2 (mpv (Kraus.block C k))) = blockedState E C N := toEuclideanLin_mpv E _
  have hinj : Function.Injective (toEuclideanLin (piKronecker fun _ : Fin N ↦ E)) := by
    refine Function.LeftInverse.injective (g := toEuclideanLin (piKronecker fun _ : Fin N ↦ Eᴴ))
      fun v ↦ ?_
    rw [← LinearMap.comp_apply, ← toLpLin_mul_same,
      show ((piKronecker fun _ : Fin N ↦ Eᴴ) * piKronecker fun _ : Fin N ↦ E) = 1 by
        rw [Matrix.piKronecker_mul (fun _ ↦ Eᴴ) fun _ ↦ E, hE]
        exact piKronecker_one]
    simp
  rw [← hb, ← hE', ← hE', ← map_smul, hinj.eq_iff, ← WithLp.toLp_smul,
    (WithLp.toLp_injective 2).eq_iff]

/-- The matrix product states of the blocks are ground states. -/
private theorem blockedState_mem {s d m k N : ℕ} [NeZero N] {D : Fin s → ℕ}
    {A : ∀ x, MPSTensor d (D x)} {E : Matrix (Fin m) (Fin k → Fin d) ℂ} (hs : 0 < s)
    (hD : ∀ x, 0 < D x) (hA : WordTupleSpanTop A k) (hE : Eᴴ * E = 1) (hN : 2 ≤ N) :
    ManyBody.groundSpace (translationInvariant N
        (blockParent fun x ↦ rotatePhysical E (Kraus.block (A x) k))).hamiltonian 0 =
      Submodule.span ℂ (Set.range fun x ↦ blockedState E (A x) N) := by
  rw [ManyBody.groundSpace_zero, ker_hamiltonian_blockParent hs hD
    (wordTupleSpanTop_rotatePhysical_block hA hE) hN]
  ext v
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨WithLp.toLp 2 c, ?_⟩⟩
  all_goals
    rw [← hc]
    ext σ
    simp [blockedState]

/-- **A scalar action on the ground states is an invariant of the phase.** For some `k ≥ 1`, if a
group element multiplies all ground states of the first family on `2 k` sites by one scalar, it
multiplies all ground states of the second family on `2 k` sites by one scalar. -/
theorem IsSameDegenerateGappedPhase.exists_scalar_action {A₀ : ∀ x, MPSTensor d₀ (D₀ x)}
    {A₁ : ∀ x, MPSTensor d₁ (D₁ x)} {U₀ : G →* unitaryGroup (Fin d₀) ℂ}
    {U₁ : G →* unitaryGroup (Fin d₁) ℂ} (h : IsSameDegenerateGappedPhase A₀ A₁ U₀ U₁)
    (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x) (g : G) :
    ∃ k, 0 < k ∧
      ((∃ c : ℂ, ∀ x, (mpv (rotatePhysical (U₀ g).val (A₀ x)) : (Fin (2 * k) → Fin d₀) → ℂ) =
        c • mpv (A₀ x)) →
      ∃ c : ℂ, ∀ x, (mpv (rotatePhysical (U₁ g).val (A₁ x)) : (Fin (2 * k) → Fin d₁) → ℂ) =
        c • mpv (A₁ x)) := by
  obtain ⟨k, hk, h₀, h₁, m, U, χ₀, χ₁, -, hχ₁, E₀, E₁, hE₀, hE₁, -, hU₀, hU₁, ⟨P⟩⟩ := h
  refine ⟨k, hk, fun ⟨c, hc⟩ ↦ ?_⟩
  obtain ⟨-, δ₀, hδ₀, hg₀⟩ := exists_isGapped_blockParent hs₀ hD₀
    (wordTupleSpanTop_rotatePhysical_block h₀ hE₀) (le_refl 2)
  obtain ⟨-, δ₁, hδ₁, hg₁⟩ := exists_isGapped_blockParent hs₁ hD₁
    (wordTupleSpanTop_rotatePhysical_block h₁ hE₁) (le_refl 2)
  obtain ⟨f, hf⟩ := P.toGappedInteractionPath.exists_equiv_groundSpace le_rfl hδ₀ hδ₁ hg₀ hg₁
  let W := toEuclideanLin (piKronecker fun _ : Fin 2 ↦ (U g).val)
  have hW v (hv : v ∈ ManyBody.groundSpace (translationInvariant 2
      (blockParent fun x ↦ rotatePhysical E₀ (Kraus.block (A₀ x) k))).hamiltonian 0) :
      W v = (χ₀ g ^ 2 * c) • v := by
    rw [blockedState_mem hs₀ hD₀ h₀ hE₀ le_rfl] at hv
    refine LinearMap.eqOn_span (g := (χ₀ g ^ 2 * c) • LinearMap.id) ?_ hv
    rintro _ ⟨x, rfl⟩
    rw [toEuclideanLin_blockedState (hU₀ g), (blockedState_eq_smul_iff hE₀ c).mpr (hc x), smul_smul]
    rfl
  refine ⟨(χ₁ g ^ 2)⁻¹ * (χ₀ g ^ 2 * c), fun x ↦ (blockedState_eq_smul_iff hE₁ _).mp ?_⟩
  have hne : χ₁ g ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mp (by simp [hχ₁]))
  have hx : blockedState E₁ (A₁ x) 2 ∈ ManyBody.groundSpace (translationInvariant 2
      (blockParent fun x ↦ rotatePhysical E₁ (Kraus.block (A₁ x) k))).hamiltonian 0 := by
    rw [blockedState_mem hs₁ hD₁ h₁ hE₁ le_rfl]
    exact Submodule.subset_span ⟨x, rfl⟩
  have h2 := hf _ (fun γ hγ ↦ P.symmetric γ hγ g 2 le_rfl) (f.symm ⟨_, hx⟩)
    ((χ₀ g ^ 2 * c) • f.symm ⟨_, hx⟩) (hW _ (Subtype.property _))
  rw [map_smul, f.apply_symm_apply] at h2
  have h3 := (toEuclideanLin_blockedState (hU₁ g)).symm.trans h2
  rw [mul_smul]
  exact (eq_inv_smul_iff₀ hne).mpr h3

private def SymmetricGappedInteractionPath.ofTrivial {d : ℕ}
    {h₀ h₁ : MPOTensor.ChainOperator d 2} (P : GappedInteractionPath h₀ h₁) :
    SymmetricGappedInteractionPath (1 : G →* unitaryGroup (Fin d) ℂ) h₀ h₁ :=
  { P with symmetric := fun _ _ _ _ _ ↦ by simp }

/-- **Two families of normal tensors with the same number of members are in the same phase** if
no symmetry is imposed. -/
theorem isSameDegenerateGappedPhase_one_of_card_eq {s : ℕ} {D₀ D₁ : Fin s → ℕ} (hs : 0 < s)
    {A₀ : ∀ x, MPSTensor d₀ (D₀ x)} {A₁ : ∀ x, MPSTensor d₁ (D₁ x)} (hD₀ : ∀ x, 0 < D₀ x)
    (hD₁ : ∀ x, 0 < D₁ x) (hA₀ : ∀ x, Kraus.IsNormal (A₀ x)) (hA₁ : ∀ x, Kraus.IsNormal (A₁ x))
    (hsep₀ : BlocksNotGaugePhaseEquiv A₀) (hsep₁ : BlocksNotGaugePhaseEquiv A₁) :
    IsSameDegenerateGappedPhase A₀ A₁ (1 : G →* unitaryGroup (Fin d₀) ℂ) 1 := by
  obtain ⟨L₀, h₀⟩ := exists_forall_ge_wordTupleSpanTop_of_isNormal hA₀ hD₀ hsep₀
  obtain ⟨L₁, h₁⟩ := exists_forall_ge_wordTupleSpanTop_of_isNormal hA₁ hD₁ hsep₁
  let k := max L₀ L₁ + 1
  replace h₀ := h₀ k (by omega)
  replace h₁ := h₁ k (by omega)
  let P₀ := Matrix.coordinateInclusion (Fintype.equivFin (Fin k → Fin d₀)).toEmbedding
  let P₁ := Matrix.coordinateInclusion (Fintype.equivFin (Fin k → Fin d₁)).toEmbedding
  have hP₀ : P₀ᴴ * P₀ = 1 := Matrix.coordinateInclusion_isometry _
  have hP₁ : P₁ᴴ * P₁ = 1 := Matrix.coordinateInclusion_isometry _
  obtain ⟨P, -⟩ := exists_mixed_groundPath (r := 0) (M := fun a ↦ a.elim0) (χ := fun a ↦ a.elim0)
    (J := fun a ↦ a.elim0) .one hs (wordTupleSpanTop_rotatePhysical_block h₀ hP₀)
    (wordTupleSpanTop_rotatePhysical_block h₁ hP₁) hD₀ hD₁
    (fun _ ↦ ⟨⟨fun a ↦ a.elim0, fun a ↦ a.elim0, fun a ↦ a.elim0⟩, fun a ↦ a.elim0,
      fun a ↦ a.elim0, fun a ↦ a.elim0⟩)
    ⟨⟨fun a ↦ a.elim0, fun a ↦ a.elim0, fun a ↦ a.elim0⟩, fun a ↦ a.elim0,
      fun a ↦ a.elim0, fun a ↦ a.elim0⟩
    ⟨⟨fun a ↦ a.elim0, fun a ↦ a.elim0, fun a ↦ a.elim0⟩, fun a ↦ a.elim0,
      fun a ↦ a.elim0, fun a ↦ a.elim0⟩
  simp only [rotatePhysical_rotatePhysical] at P
  refine ⟨k, Nat.succ_pos _, h₀, h₁, _, 1, 1, 1, by simp, by simp, _, _, ?_, ?_, ?_, by simp,
    by simp, ⟨.ofTrivial P.toGappedInteractionPath⟩⟩
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ P₀,
      jointMixedPhysicalEmbeddingLeft, Matrix.coordinateInclusion_isometry, Matrix.one_mul, hP₀]
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ P₁,
      jointMixedPhysicalEmbeddingRight, Matrix.coordinateInclusion_isometry, Matrix.one_mul, hP₁]
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ P₁,
      jointMixedPhysicalEmbeddingLeft_conjTranspose_mul_right, Matrix.zero_mul, Matrix.mul_zero]

/-- **Classification of phases without symmetry.** Two nonempty finite families of normal tensors,
no two members of a family related by a gauge and a scalar, are in the same phase if and only if
they have the same number of members, which is the ground state degeneracy. No symmetry is
imposed: the group acts trivially.
Source: arXiv:1010.3732, lines 798–806. -/
theorem isSameDegenerateGappedPhase_one_iff_card_eq (hs₀ : 0 < s₀) (hs₁ : 0 < s₁)
    {A₀ : ∀ x, MPSTensor d₀ (D₀ x)} {A₁ : ∀ x, MPSTensor d₁ (D₁ x)} (hD₀ : ∀ x, 0 < D₀ x)
    (hD₁ : ∀ x, 0 < D₁ x) (hA₀ : ∀ x, Kraus.IsNormal (A₀ x)) (hA₁ : ∀ x, Kraus.IsNormal (A₁ x))
    (hsep₀ : BlocksNotGaugePhaseEquiv A₀) (hsep₁ : BlocksNotGaugePhaseEquiv A₁) :
    IsSameDegenerateGappedPhase A₀ A₁ (1 : G →* unitaryGroup (Fin d₀) ℂ) 1 ↔ s₀ = s₁ := by
  refine ⟨fun h ↦ h.card_eq hs₀ hs₁ hD₀ hD₁, ?_⟩
  rintro rfl
  exact isSameDegenerateGappedPhase_one_of_card_eq hs₀ hD₀ hD₁ hA₀ hA₁ hsep₀ hsep₁

end MPSTensor
