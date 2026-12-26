/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.BoundaryMap.SpectatorBoundaryGram
public import TNLean.MPS.Tensor.DirectSum.BlockAssembly
public import TNLean.MPS.CanonicalForm.BNT.Separation
public import QICLean.Kraus.Blocking
public import QICLean.Kraus.PrimitiveFixedPoint

import TNLean.MPS.ParentHamiltonian.BoundaryMap.SectorGram
import TNLean.MPS.ParentHamiltonian.ProjectorDefect.OverlappingWindows
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockSumIntervalSpaces
import QICLean.Analysis.Projection.ProjectionProductDefect
import TNLean.Algebra.OrthogonalSectors
import Mathlib.LinearAlgebra.Matrix.Bilinear

/-!
# Decay of the projection defect for primitive sectors

Let the bond space split orthogonally into sectors, and let the words of \(A\) on the middle
interval act on them as words of length \(N\) of pairwise inequivalent normalized primitive
tensors with faithful fixed points. Up to a relative error that tends to zero with \(N\), the middle
boundary map is isometric for the limiting form of the sectors. The estimate for overlapping
intervals then shows that the projection defect tends to zero, uniformly in the outer lengths.

The two instances are a block-diagonal tensor with primitive blocks, where \(V_j\) are the
coordinate inclusions, and a tensor whose \(L\)-fold blocking resolves into primitive sectors.
The latter covers periodic tensors, on chains whose last interval has any length.

Source: Nachtergaele, arXiv:cond-mat/9410110, Section 6, Lemma `commutation` (ii).
-/

@[expose] public section

open Filter MPTensor
open scoped Matrix InnerProductSpace ComplexOrder Topology

namespace MPSTensor

/-- **Decay of the projection defect for primitive sectors.** Let \(V_j\) be isometries that
resolve the bond space, and let \(B_j\) be pairwise inequivalent normalized primitive tensors with
faithful fixed points. For all sufficiently large \(N\), the ground-space projections of the
intervals \([K][M]\) and \([M][Q]\) of a chain \([K][M][Q]\) satisfy
\(\lVert G-G_{\text{first}}G_{\text{last}}\rVert\le\varepsilon\) for all \(K,M,Q\) such that the
words on the middle interval act on the sectors as the words of length \(N\) of the \(B_j\), and
the words on the first interval preserve the sectors.

Source: Nachtergaele, arXiv:cond-mat/9410110, Section 6, Lemma `commutation` (ii),
lines 2443--2589. -/
theorem eventually_groundProjection_defect_le_of_primitive_sectors
    {ι α γ : Type*} [Fintype ι] [Fintype α] [Fintype γ] {D : ℕ} {dim : ι → ℕ}
    [∀ j, NeZero (dim j)] (A : MPTensor α (Fin D)) (B : ∀ j, MPTensor γ (Fin (dim j)))
    (V : ∀ j, Matrix (Fin D) (Fin (dim j)) ℂ)
    (ρ : ∀ j, Matrix (Fin (dim j)) (Fin (dim j)) ℂ)
    (hP : ∀ j, Kraus.HasComplementaryFixedPointGap (B j) (ρ j)) (hρ : ∀ j, (ρ j).PosDef)
    (hDistinct : BlocksNotGaugePhaseEquiv B)
    (hV : ∀ j, (V j)ᴴ * V j = 1) (hSum : ∑ j, V j * (V j)ᴴ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ (K M Q : ℕ) (e : (Fin M → α) ≃ (Fin N → γ)),
      (∀ j m, Kraus.evalWord A (List.ofFn m) * V j =
        V j * Kraus.evalWord (B j) (List.ofFn (e m))) →
      (∀ j (u : Fin K → α), ∃ b : Matrix (Fin (dim j)) (Fin (dim j)) ℂ,
        Kraus.evalWord A (List.ofFn u) * V j = V j * b) →
      ‖((groundSpace A (K + M + Q)).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap).starProjection
          - (leftBoundaryMapES A (K + M) Q).range.starProjection.comp
            (reassocTailBoundaryMapES A K M Q).range.starProjection‖ ≤ ε := by
  classical
  obtain ⟨J, -, hJ, hGram⟩ := exists_sector_form B ρ hP hρ hDistinct
  let a := min (1 / 2) (ε / 2)
  have ha : 0 < a := by positivity
  filter_upwards [hGram a ha] with N hN K M Q e hMid hFirst
  choose β hβ using hFirst
  let c : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] ∀ j, Matrix (Fin (dim j)) (Fin (dim j)) ℂ :=
    LinearMap.pi fun j ↦ mulRightLinearMap _ ℂ (V j) ∘ₗ mulLeftLinearMap _ ℂ (V j)ᴴ
  have hΓ (X) (m : Fin M → α) :
      groundSpaceMap A M X m = (∑ j, groundSpaceMap (B j) N (c X j)) (e m) :=
    groundSpaceMap_eq_sum_sectors hSum (fun j ↦ hMid j m) X
  have hinner (X Y) : ⟪(WithLp.toLp 2 (groundSpaceMap A M X) : EuclideanSpace ℂ (Fin M → α)),
      WithLp.toLp 2 (groundSpaceMap A M Y)⟫_ℂ =
      ⟪(WithLp.toLp 2 (∑ j, groundSpaceMap (B j) N (c X j)) : EuclideanSpace ℂ (Fin N → γ)),
        WithLp.toLp 2 (∑ j, groundSpaceMap (B j) N (c Y j))⟫_ℂ := by
    rw [PiLp.inner_apply, PiLp.inner_apply, ← e.sum_comp]
    exact Finset.sum_congr rfl fun m _ ↦ by simp only [hΓ]
  have hrel (X Y) := hinner X Y ▸ hN (c X) (c Y)
  have hdefect := norm_overlapping_groundProjection_defect_le A K M Q V hV
    (fun i j ↦ Matrix.conjTranspose_mul_eq_zero_of_sum_eq_one hV hSum)
    (fun j ↦ (hρ j).smul (inv_pos.mpr (hρ j).trace_pos)) β hβ (J ∘ₗ c)
    (fun X Y ↦ hJ (c X) (c Y)) ha.le (c := 1 / 2) (by norm_num) hrel fun X ↦ by
      have h := hrel X X
      have ha' : a ≤ 1 / 2 := min_le_left _ _
      simp only [inner_self_eq_norm_sq_to_K] at h
      norm_cast at h
      change 1 / 2 * ‖J (c X)‖ ^ 2 ≤ _
      have := (abs_le.1 h).1
      nlinarith [mul_le_mul_of_nonneg_right ha' (sq_nonneg ‖J (c X)‖)]
  have hadj := Submodule.norm_map_starProjection_comp_sub_eq (LinearIsometryEquiv.refl ℂ
    (EuclideanSpace ℂ (Fin (K + M + Q) → α))) (reassocTailBoundaryMapES A K M Q).range
    (leftBoundaryMapES A (K + M) Q).range
    ((groundSpace A (K + M + Q)).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap)
  have hid (U : Submodule ℂ (EuclideanSpace ℂ (Fin (K + M + Q) → α))) :
      U.map (LinearIsometryEquiv.refl ℂ _).toLinearMap = U := Submodule.map_id U
  simp only [hid] at hadj
  rw [← hadj]
  refine hdefect.trans ?_
  have : a ≤ ε / 2 := min_le_right _ _
  rw [div_le_iff₀ (by norm_num)]
  linarith

/-- The projection defect of a weighted direct sum of pairwise inequivalent normalized primitive
tensors tends to zero with the length of the overlap, uniformly in the outer lengths. The nonzero
weights do not change the ground spaces. This is Nachtergaele, arXiv:cond-mat/9410110, Lemma
`commutation` (ii), as used in condition C3′. -/
theorem eventually_toTensorFromBlocks_projector_defect_le
    {α : Type*} [Fintype α] {r : ℕ} {dim : Fin r → ℕ} [∀ j, NeZero (dim j)]
    (μ : Fin r → ℂ) (A : (j : Fin r) → MPTensor α (Fin (dim j))) (hμ : ∀ j, μ j ≠ 0)
    (ρ : ∀ j, Matrix (Fin (dim j)) (Fin (dim j)) ℂ)
    (hP : ∀ j, Kraus.HasComplementaryFixedPointGap (A j) (ρ j)) (hρ : ∀ j, (ρ j).PosDef)
    (hDistinct : BlocksNotGaugePhaseEquiv A) {η : ℝ} (hη : 0 < η) :
    let B := toTensorFromBlocks (μ := μ) A
    ∀ᶠ L : ℕ in atTop, ∀ K Q : ℕ,
      ‖((groundSpace B (K + L + Q)).map (WithLp.linearEquiv 2 ℂ
          _).symm.toLinearMap).starProjection -
        (leftBoundaryMapES B (K + L) Q).range.starProjection.comp
          (reassocTailBoundaryMapES B K L Q).range.starProjection‖ ≤ η := by
  classical
  have hInt (j : Fin r) (w : List α) :
      Kraus.evalWord (toTensorFromBlocks (fun _ ↦ 1) A) w * blockInclusion dim j =
        blockInclusion dim j * Kraus.evalWord (A j) w :=
    Kraus.evalWord_intertwine _ _ _
      (fun i ↦ by simpa using toTensorFromBlocks_mul_blockInclusion (fun _ ↦ 1) A j i) w
  filter_upwards [eventually_groundProjection_defect_le_of_primitive_sectors
    (toTensorFromBlocks (fun _ ↦ 1) A) A (blockInclusion dim) ρ hP hρ hDistinct
    (blockInclusion_conjTranspose_mul_self dim) (sum_blockInclusion_mul_conjTranspose dim) hη]
    with L hL K Q
  have h := hL K L Q (Equiv.refl _) (fun j m ↦ hInt j _) fun j u ↦ ⟨_, hInt j _⟩
  have hone : ∀ _ : Fin r, (1 : ℂ) ≠ 0 := fun _ ↦ one_ne_zero
  simpa only [map_groundSpace_toTensorFromBlocks_eq_iSup μ A hμ,
    range_leftBoundaryMapES_toTensorFromBlocks_eq_iSup μ A hμ,
    range_reassocTailBoundaryMapES_toTensorFromBlocks_eq_iSup μ A hμ,
    map_groundSpace_toTensorFromBlocks_eq_iSup (fun _ ↦ 1) A hone,
    range_leftBoundaryMapES_toTensorFromBlocks_eq_iSup (fun _ ↦ 1) A hone,
    range_reassocTailBoundaryMapES_toTensorFromBlocks_eq_iSup (fun _ ↦ 1) A hone] using h

/-- Let the \(L\)-fold blocking of a tensor resolve isometrically into pairwise inequivalent
normalized primitive sectors. The projection defects of the original chain tend to zero as the
overlap grows by multiples of \(L\); the first interval has length \(KL\), and the last interval
has any length. Source: Nachtergaele, arXiv:cond-mat/9410110, Lemma `commutation` (ii),
lines 2442--2531. No periodicity of the original tensor is required. -/
theorem residual_cover_projection_defect_tendsto_zero_of_primitive_resolution
    {ι α : Type*} [Fintype ι] [Fintype α] {D L : ℕ} {dim : ι → ℕ} [∀ j, NeZero (dim j)]
    (A : MPTensor α (Fin D)) (B : ∀ j, MPTensor (Fin L → α) (Fin (dim j)))
    (V : ∀ j, Matrix (Fin D) (Fin (dim j)) ℂ)
    (ρ : ∀ j, Matrix (Fin (dim j)) (Fin (dim j)) ℂ)
    (hP : ∀ j, Kraus.HasComplementaryFixedPointGap (B j) (ρ j)) (hρ : ∀ j, (ρ j).PosDef)
    (hDistinct : BlocksNotGaugePhaseEquiv B)
    (hV : ∀ j, (V j)ᴴ * V j = 1) (hSum : ∑ j, V j * (V j)ᴴ = 1)
    (hInt : ∀ j i, Kraus.block A L i * V j = V j * B j i)
    {κ : Type*} {f : Filter κ} {K M r : κ → ℕ} (hM : Tendsto M f atTop) :
    Tendsto (fun n =>
      ‖((groundSpace A (K n * L + M n * L + r n)).map (WithLp.linearEquiv 2 ℂ
          _).symm.toLinearMap).starProjection -
        (leftBoundaryMapES A (K n * L + M n * L) (r n)).range.starProjection.comp
          (reassocTailBoundaryMapES A (K n * L) (M n * L) (r n)).range.starProjection‖)
      f (𝓝 0) := by
  classical
  refine tendsto_order.2 ⟨fun a ha ↦ .of_forall fun _ ↦ ha.trans_le (norm_nonneg _), fun ε hε ↦ ?_⟩
  filter_upwards [hM.eventually (eventually_groundProjection_defect_le_of_primitive_sectors
    A B V ρ hP hρ hDistinct hV hSum (half_pos hε))] with n hn
  exact (hn (K n * L) (M n * L) (r n) (Kraus.blockConfigEquiv α (M n) L).symm
    (fun j ↦ evalWord_mul_eq_of_block_intertwine (hInt j) _)
    fun j u ↦ ⟨_, evalWord_mul_eq_of_block_intertwine (hInt j) _ u⟩).trans_lt (half_lt_self hε)

end MPSTensor
