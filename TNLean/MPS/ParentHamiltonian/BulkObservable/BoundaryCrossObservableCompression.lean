/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.LocalExpectation.LocalObservableInsertion
import TNLean.Algebra.InstanceShortcuts
import TNLean.MPS.ParentHamiltonian.BoundaryMap.BlockGroundSpaceOverlap
import QICLean.Analysis.Projection.TwoProjectionCompression
import TNLean.MPS.ParentHamiltonian.BulkObservable.BulkObservableAlgebra
import TNLean.MPS.ParentHamiltonian.ParentInteraction.OpenHamiltonian
import TNLean.MPS.ParentHamiltonian.ParentInteraction.Transport

/-!
# Decay of cross-sector compression by prefix locality

Every open MPS ground vector belongs to the ground space on its prefix,
extended by the full Hilbert space on the remaining sites. An observable
supported beyond that prefix commutes with its ground projection. Consequently,
the cross compression of the observable between two full-chain ground spaces
is bounded by the overlap of their prefix ground projections times the
observable norm.

For inequivalent normalized primitive tensors, prefix overlaps tend to zero.
Thus cross compression tends to zero when the left free interval expands;
the right free interval may vary arbitrarily. This is a locality consequence
of the sector-overlap estimate in Nachtergaele, arXiv:cond-mat/9410110,
proof of Lemma disjoint, lines 1744--1820. It is an intermediate statement
for the ground-projection subtraction in lines 2649--2675.
-/

@[expose] public section

open Filter
open scoped Topology Matrix ComplexOrder InnerProductSpace
open ManyBody (placeAlong chainWindow)

namespace MPSTensor
variable {α : Type*} [Fintype α] [DecidableEq α] {D₁ D₂ : ℕ}

/-- The ground projection placed on a contained window of the open chain fixes the full-chain
ground projection. No injectivity is required. Source: Nachtergaele, arXiv:cond-mat/9410110,
equation (3.12), its frustration-free restriction direction. -/
theorem toEuclideanCLM_placeAlong_chainWindow_comp_groundSpaceProjection
    (A : MPTensor α (Fin D₁)) {L N b : ℕ} (hb : b + L ≤ N) :
    (Matrix.toEuclideanCLM (n := (Fin N → α)) (𝕜 := ℂ)
      (placeAlong (X := fun _ ↦ α) (chainWindow b hb)
        ((Matrix.toEuclideanCLM (n := (Fin L → α)) (𝕜 := ℂ)).symm
          ((groundSpace A L).map (WithLp.linearEquiv 2 ℂ
              (NSiteSpace α L)).symm.toLinearMap).starProjection))).comp
        ((groundSpace A N).map (WithLp.linearEquiv 2 ℂ
          (NSiteSpace α N)).symm.toLinearMap).starProjection =
      ((groundSpace A N).map (WithLp.linearEquiv 2 ℂ
          (NSiteSpace α N)).symm.toLinearMap).starProjection := by
  let p := (Matrix.toEuclideanCLM (n := (Fin L → α)) (𝕜 := ℂ)).symm
    ((groundSpace A L).map (WithLp.linearEquiv 2 ℂ
        (NSiteSpace α L)).symm.toLinearMap).starProjection
  have hc : 1 - p = LinearMap.toMatrix' (parentInteraction A L) := by
    apply Matrix.toEuclideanLin.injective
    rw [toEuclideanLin_toMatrix'_parentInteraction]
    change (Matrix.toEuclideanCLM (n := (Fin L → α)) (𝕜 := ℂ) (1 - p)).toLinearMap = _
    rw [map_sub, map_one, StarAlgEquiv.apply_symm_apply, Submodule.starProjection_orthogonal]
    rfl
  apply ContinuousLinearMap.ext
  intro v
  have hv := map_groundSpace_le_ker_hamiltonian_parentChainInteraction A L N
    (((groundSpace A N).map (WithLp.linearEquiv 2 ℂ
        (NSiteSpace α N)).symm.toLinearMap).starProjection_apply_mem v)
  rw [ContinuousLinearMap.comp_apply]
  generalize ((groundSpace A N).map (WithLp.linearEquiv 2 ℂ
    (NSiteSpace α N)).symm.toLinearMap).starProjection v = w at hv ⊢
  have hkill : Matrix.toEuclideanCLM (n := (Fin N → α)) (𝕜 := ℂ)
      ((parentChainInteraction A L N).term ⟨b, by omega⟩) w = 0 := by
    change Matrix.toEuclideanLin _ w = 0
    rw [Matrix.toLpLin_apply, WithLp.toLp_eq_zero]
    exact (parentChainInteraction_term_mulVec_eq_zero_iff A _ _).mpr fun τ ↦
      contiguousRestrictₗ_mem_groundSpace_of_mem_ker_hamiltonian_parentChainInteraction A hv
        b hb τ
  rw [ManyBody.Interaction.ofPlaceAlong_term, ← hc, ManyBody.placeAlong_sub,
    ManyBody.placeAlong_one, map_sub, map_one, sub_apply, one_apply_eq_self, sub_eq_zero] at hkill
  exact hkill.symm

/-- The ground projection of the first `L` sites of a chain of `N` sites, extended by the
identity on the remaining sites. -/
private noncomputable def prefixGroundProjection (A : MPTensor α (Fin D₁)) {L N : ℕ} (hLN : L ≤ N) :
    EuclideanSpace ℂ (Fin N → α) →L[ℂ] EuclideanSpace ℂ (Fin N → α) :=
  Matrix.toEuclideanCLM (n := (Fin N → α)) (𝕜 := ℂ)
    (placeAlong (X := fun _ ↦ α) (chainWindow 0 (by omega))
      ((Matrix.toEuclideanCLM (n := (Fin L → α)) (𝕜 := ℂ)).symm
        ((groundSpace A L).map (WithLp.linearEquiv 2 ℂ
            (NSiteSpace α L)).symm.toLinearMap).starProjection))

private theorem prefixGroundProjection_comp_groundSpaceProjection
    (A : MPTensor α (Fin D₁)) {L N : ℕ} (hLN : L ≤ N) :
    (prefixGroundProjection A hLN).comp ((groundSpace A N).map (WithLp.linearEquiv 2 ℂ
        (NSiteSpace α N)).symm.toLinearMap).starProjection =
      ((groundSpace A N).map (WithLp.linearEquiv 2 ℂ
          (NSiteSpace α N)).symm.toLinearMap).starProjection :=
  toEuclideanCLM_placeAlong_chainWindow_comp_groundSpaceProjection A (by omega)

private theorem isSelfAdjoint_prefixGroundProjection
    (A : MPTensor α (Fin D₁)) {L N : ℕ} (hLN : L ≤ N) :
    IsSelfAdjoint (prefixGroundProjection A hLN) := by
  have hp : ((Matrix.toEuclideanCLM (n := (Fin L → α)) (𝕜 := ℂ)).symm
      ((groundSpace A L).map (WithLp.linearEquiv 2 ℂ
          (NSiteSpace α L)).symm.toLinearMap).starProjection).IsHermitian := by
    generalize (groundSpace A L).map (WithLp.linearEquiv 2 ℂ (NSiteSpace α L)).symm.toLinearMap = K
    exact (isSelfAdjoint_starProjection K).map
      (Matrix.toEuclideanCLM (n := (Fin L → α)) (𝕜 := ℂ)).symm
  exact (ManyBody.isHermitian_placeAlong _ hp).isSelfAdjoint.map
    (Matrix.toEuclideanCLM (n := (Fin N → α)) (𝕜 := ℂ))

private theorem mul_eq_left_of_isSelfAdjoint {𝔄 : Type*} [Monoid 𝔄] [StarMul 𝔄] {P Q : 𝔄}
    (hP : IsSelfAdjoint P) (hQ : IsSelfAdjoint Q) (h : Q * P = P) : P * Q = P := by
  simpa only [star_mul, hP.star_eq, hQ.star_eq] using congrArg star h

private theorem groundSpaceProjection_comp_prefixGroundProjection
    (A : MPTensor α (Fin D₁)) {L N : ℕ} (hLN : L ≤ N) :
    ((groundSpace A N).map (WithLp.linearEquiv 2 ℂ
        (NSiteSpace α N)).symm.toLinearMap).starProjection.comp (prefixGroundProjection A hLN) =
      ((groundSpace A N).map (WithLp.linearEquiv 2 ℂ
          (NSiteSpace α N)).symm.toLinearMap).starProjection :=
  mul_eq_left_of_isSelfAdjoint (isSelfAdjoint_starProjection _)
    (isSelfAdjoint_prefixGroundProjection A hLN)
    (prefixGroundProjection_comp_groundSpaceProjection A hLN)

/-- The prefix ground projection, extended by the identity, fixes the full-chain
ground projection on both sides. No injectivity hypothesis is needed. -/
theorem placeAlong_chainWindow_groundSpaceProjection_comp_groundSpaceProjection
    (A : MPTensor α (Fin D₁)) {L N : ℕ} (hLN : L ≤ N) :
    (Matrix.toEuclideanCLM (n := (Fin N → α)) (𝕜 := ℂ)
      (placeAlong (X := fun _ ↦ α) (chainWindow 0 (by omega))
        ((Matrix.toEuclideanCLM (n := (Fin L → α)) (𝕜 := ℂ)).symm
          ((groundSpace A L).map (WithLp.linearEquiv 2 ℂ
              (NSiteSpace α L)).symm.toLinearMap).starProjection))).comp
            ((groundSpace A N).map (WithLp.linearEquiv 2 ℂ
                (NSiteSpace α N)).symm.toLinearMap).starProjection = ((groundSpace A N).map
                    (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap).starProjection ∧
    ((groundSpace A N).map (WithLp.linearEquiv 2 ℂ
        (NSiteSpace α N)).symm.toLinearMap).starProjection.comp
      (Matrix.toEuclideanCLM (n := (Fin N → α)) (𝕜 := ℂ)
        (placeAlong (X := fun _ ↦ α) (chainWindow 0 (by omega))
          ((Matrix.toEuclideanCLM (n := (Fin L → α)) (𝕜 := ℂ)).symm
            ((groundSpace A L).map (WithLp.linearEquiv 2 ℂ
                (NSiteSpace α L)).symm.toLinearMap).starProjection))) = ((groundSpace A N).map
                    (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap).starProjection :=
  ⟨prefixGroundProjection_comp_groundSpaceProjection A hLN,
    groundSpaceProjection_comp_prefixGroundProjection A hLN⟩

private theorem norm_prefixGroundProjection_comp_le
    (A : MPTensor α (Fin D₁)) (B : MPTensor α (Fin D₂)) {L N : ℕ} (hLN : L ≤ N) :
    ‖(prefixGroundProjection A hLN).comp (prefixGroundProjection B hLN)‖ ≤
      ‖((groundSpace A L).map (WithLp.linearEquiv 2 ℂ
          (NSiteSpace α L)).symm.toLinearMap).starProjection.comp ((groundSpace B L).map
              (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap).starProjection‖ := by
  let pA := (Matrix.toEuclideanCLM (n := (Fin L → α)) (𝕜 := ℂ)).symm
    ((groundSpace A L).map (WithLp.linearEquiv 2 ℂ
        (NSiteSpace α L)).symm.toLinearMap).starProjection
  let pB := (Matrix.toEuclideanCLM (n := (Fin L → α)) (𝕜 := ℂ)).symm
    ((groundSpace B L).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap).starProjection
  have h0 : 0 + L ≤ N := by omega
  change ‖Matrix.toEuclideanCLM (n := (Fin N → α)) (𝕜 := ℂ)
      (placeAlong (X := fun _ ↦ α) (chainWindow 0 h0) pA) *
    Matrix.toEuclideanCLM (n := (Fin N → α)) (𝕜 := ℂ)
      (placeAlong (X := fun _ ↦ α) (chainWindow 0 h0) pB)‖ ≤ _
  rw [← map_mul, ← ManyBody.placeAlong_mul]
  open scoped Matrix.Norms.L2Operator in
  have h := ManyBody.norm_placeAlong_le (X := fun _ ↦ α) (chainWindow 0 h0) (pA * pB)
  rw [Matrix.cstar_norm_def, Matrix.cstar_norm_def] at h
  simpa only [map_mul, pA, pB, StarAlgEquiv.apply_symm_apply,
    ContinuousLinearMap.mul_def] using h

private theorem prefixGroundProjection_commute_bulkObservable
    (A : MPTensor α (Fin D₁)) {ℓ k r : ℕ} (X : Matrix (Fin k → α) (Fin k → α) ℂ) :
    (prefixGroundProjection A (show ℓ ≤ (ℓ + k) + r by omega)).comp
      (Matrix.toEuclideanCLM (n := (Fin ((ℓ + k) + r) → α)) (𝕜 := ℂ)
        (bulkObservable X ℓ r)) =
      (Matrix.toEuclideanCLM (n := (Fin ((ℓ + k) + r) → α)) (𝕜 := ℂ)
        (bulkObservable X ℓ r)).comp
          (prefixGroundProjection A (show ℓ ≤ (ℓ + k) + r by omega)) := by
  have h := ManyBody.commute_placeAlong_of_disjoint (X := fun _ ↦ α)
    (chainWindow 0 (show 0 + ℓ ≤ (ℓ + k) + r by omega))
    (w' := chainWindow ℓ (Nat.le_add_right (ℓ + k) r))
    (by
      rw [ManyBody.map_chainWindow, ManyBody.map_chainWindow, Nat.zero_add]
      exact ManyBody.disjoint_interval_interval 0 ℓ (ℓ + k))
    ((Matrix.toEuclideanCLM (n := (Fin ℓ → α)) (𝕜 := ℂ)).symm
      ((groundSpace A ℓ).map (WithLp.linearEquiv 2 ℂ
          (NSiteSpace α ℓ)).symm.toLinearMap).starProjection) X
  have hmap := congrArg (Matrix.toEuclideanCLM (n := (Fin ((ℓ + k) + r) → α)) (𝕜 := ℂ)) h.eq
  simpa only [map_mul, ContinuousLinearMap.mul_def, prefixGroundProjection,
    bulkObservable_eq_placeAlong_chainWindow] using hmap

/-- If `P = P Q`, `Q' P' = P'` and `Q'` commutes with `Y`, then `P Y P' = P (Q Q') Y P'`; for
contractions `P` and `P'` this is bounded by `‖Q Q'‖ ‖Y‖`. -/
private theorem norm_mul_mul_le_of_absorb {𝔄 : Type*} [NormedRing 𝔄] {P P' Q Q' Y : 𝔄}
    (hP : ‖P‖ ≤ 1) (hP' : ‖P'‖ ≤ 1) (h : P * Q = P) (h' : Q' * P' = P') (hY : Q' * Y = Y * Q') :
    ‖P * (Y * P')‖ ≤ ‖Q * Q'‖ * ‖Y‖ := by
  have heq : P * (Y * P') = P * (Q * Q' * Y) * P' := by
    calc
      P * (Y * P') = P * Q * (Y * (Q' * P')) := by rw [h, h']
      _ = P * (Q * (Y * Q')) * P' := by simp only [mul_assoc]
      _ = P * (Q * Q' * Y) * P' := by rw [← hY, mul_assoc Q]
  rw [heq]
  refine (norm_mul_le_of_le (norm_mul_le_of_le hP (norm_mul_le _ _)) hP').trans_eq ?_
  rw [one_mul, mul_one]

/-- A local observable beyond a prefix has cross compression bounded
by the overlap of the prefix ground projections times its operator norm.
This finite-volume locality estimate requires no normalization or primitivity. -/
theorem norm_map_groundSpace_bulkObservable_cross_compression_le
    (A : MPTensor α (Fin D₁)) (B : MPTensor α (Fin D₂)) {ℓ k r : ℕ}
    (X : Matrix (Fin k → α) (Fin k → α) ℂ) :
    ‖((groundSpace A ((ℓ + k) + r)).map (WithLp.linearEquiv 2 ℂ
        _).symm.toLinearMap).starProjection.comp
      ((Matrix.toEuclideanCLM (n := (Fin ((ℓ + k) + r) → α)) (𝕜 := ℂ)
        (bulkObservable X ℓ r)).comp ((groundSpace B ((ℓ + k) + r)).map (WithLp.linearEquiv 2 ℂ
            _).symm.toLinearMap).starProjection)‖ ≤
      ‖((groundSpace A ℓ).map (WithLp.linearEquiv 2 ℂ
          (NSiteSpace α ℓ)).symm.toLinearMap).starProjection.comp ((groundSpace B ℓ).map
              (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap).starProjection‖ *
        ‖Matrix.toEuclideanCLM (n := (Fin k → α)) (𝕜 := ℂ) X‖ := by
  have hℓN : ℓ ≤ (ℓ + k) + r := by omega
  exact (norm_mul_mul_le_of_absorb (Submodule.starProjection_norm_le _)
    (Submodule.starProjection_norm_le _)
    (groundSpaceProjection_comp_prefixGroundProjection A hℓN)
    (prefixGroundProjection_comp_groundSpaceProjection B hℓN)
    (prefixGroundProjection_commute_bulkObservable B X)).trans
    (mul_le_mul (norm_prefixGroundProjection_comp_le A B hℓN)
      (norm_toEuclideanCLM_bulkObservable_le X ℓ r) (norm_nonneg _) (norm_nonneg _))

end MPSTensor

namespace Kraus.HasComplementaryFixedPointGap

open MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D₁ D₂ : ℕ}

omit [DecidableEq α] in
/-- The products of the ground projections of inequivalent normalized primitive
tensors tend to zero in operator norm. Source: Nachtergaele,
arXiv:cond-mat/9410110, proof of Lemma disjoint, equations C1C2 and limP12. -/
theorem map_groundSpace_starProjection_comp_tendsto_zero_of_inequivalent
    [NeZero D₁] [NeZero D₂] {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)}
    {ρ : Matrix (Fin D₁) (Fin D₁) ℂ} {σ : Matrix (Fin D₂) (Fin D₂) ℂ}
    (hA : Kraus.HasComplementaryFixedPointGap A ρ) (hB : Kraus.HasComplementaryFixedPointGap B σ)
    (hρ : ρ.PosDef) (hσ : σ.PosDef)
    (hDistinct : ∀ h : D₂ = D₁, ¬ MPTensor.GaugePhaseEquiv (h ▸ B) A) :
    Tendsto (fun n =>
      ‖((groundSpace A n).map (WithLp.linearEquiv 2 ℂ
          (NSiteSpace α n)).symm.toLinearMap).starProjection.comp ((groundSpace B n).map
              (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap).starProjection‖)
      atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · exact fun a ha => Eventually.of_forall fun _ => ha.trans_le (norm_nonneg _)
  · intro ε hε
    filter_upwards [hA.eventually_norm_inner_map_groundSpace_le_of_inequivalent
      hB hρ hσ hDistinct (half_pos hε)] with n hn
    have h := Submodule.norm_starProjection_comp_sub_starProjection_le_of_relative_overlap
      ((groundSpace A n).map (WithLp.linearEquiv 2 ℂ
          (NSiteSpace α n)).symm.toLinearMap) ((groundSpace B n).map
          (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) ⊥ bot_le bot_le (le_of_lt (half_pos hε))
      (fun x hx _ y hy _ => hn x hx y hy)
    simp only [Submodule.starProjection_bot, sub_zero] at h
    exact h.trans_lt (half_lt_self hε)

/-- Cross compression of a fixed nonempty local observable between inequivalent
primitive sectors tends to zero as the left free interval expands. The right
free interval may vary arbitrarily. This follows by prefix locality from the
sector-overlap estimate in Nachtergaele, arXiv:cond-mat/9410110,
proof of Lemma disjoint, lines 1744--1820. -/
theorem bulkObservable_cross_groundSpace_compression_tendsto_zero_of_inequivalent
    [NeZero D₁] [NeZero D₂] {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)}
    {ρ : Matrix (Fin D₁) (Fin D₁) ℂ} {σ : Matrix (Fin D₂) (Fin D₂) ℂ}
    (hA : Kraus.HasComplementaryFixedPointGap A ρ) (hB : Kraus.HasComplementaryFixedPointGap B σ)
    (hρ : ρ.PosDef) (hσ : σ.PosDef)
    (hDistinct : ∀ h : D₂ = D₁, ¬ MPTensor.GaugePhaseEquiv (h ▸ B) A)
    {k : ℕ} (X : Matrix (Fin k → α) (Fin k → α) ℂ)
    {ι : Type*} {f : Filter ι} {ℓ r : ι → ℕ} (hℓ : Tendsto ℓ f atTop) :
    Tendsto (fun n =>
      ‖((groundSpace A ((ℓ n + k) + r n)).map (WithLp.linearEquiv 2 ℂ
          _).symm.toLinearMap).starProjection.comp
        ((Matrix.toEuclideanCLM (n := (Fin ((ℓ n + k) + r n) → α)) (𝕜 := ℂ)
          (bulkObservable X (ℓ n) (r n))).comp
            ((groundSpace B ((ℓ n + k) + r n)).map (WithLp.linearEquiv 2 ℂ
                _).symm.toLinearMap).starProjection)‖) f (𝓝 0) := by
  have hUpper : Tendsto (fun n =>
      ‖((groundSpace A (ℓ n)).map (WithLp.linearEquiv 2 ℂ
          _).symm.toLinearMap).starProjection.comp ((groundSpace B (ℓ
          n)).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap).starProjection‖ *
        ‖Matrix.toEuclideanCLM (n := (Fin k → α)) (𝕜 := ℂ) X‖) f (𝓝 0) := by
    simpa only [zero_mul, Function.comp_def] using
      ((hA.map_groundSpace_starProjection_comp_tendsto_zero_of_inequivalent
        hB hρ hσ hDistinct).comp hℓ).mul_const
          ‖Matrix.toEuclideanCLM (n := (Fin k → α)) (𝕜 := ℂ) X‖
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun _ => norm_map_groundSpace_bulkObservable_cross_compression_le A B X) hUpper

end Kraus.HasComplementaryFixedPointGap
