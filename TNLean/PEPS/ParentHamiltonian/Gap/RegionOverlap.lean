/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Gap.BoundaryContraction
public import TNLean.PEPS.ParentHamiltonian.Gap.BoundaryOptimizer
public import TNLean.PEPS.ParentHamiltonian.Region.RegionParentGapCriterion
import TNLean.PEPS.ParentHamiltonian.Region.RegionFullGroundSpace
import QICLean.ManyBody.Hamiltonian.KernelGap

/-!
# Regional ground projections from the middle boundary

We identify the two ground spaces after blocking three disjoint regions and
carrying all spectator spins along. A relative factorization on the middle
boundary bounds the product of the ground projections minus the projection
onto the intersection. The estimate applies to arbitrary overlapping regions.
-/

@[expose] public section

namespace TNLean.PEPS.Overlap

open Matrix
open scoped ComplexOrder

variable {V : Type*} [Fintype V] [LinearOrder V]
  {Γ : SimpleGraph V} [DecidableRel Γ.Adj] {d : ℕ}

/-- The open ground space of a region, extended by the identity on all other sites. -/
noncomputable def ground (A : Tensor Γ d) (D : Finset V) :
    Submodule ℂ (EuclideanSpace ℂ (V → Fin d)) :=
  (toEuclideanLin (ManyBody.place (X := fun _ ↦ Fin d) D
    (canonicalRegionParentInteraction A D))).ker

/-- The complement is recorded by any label which distinguishes exactly the exterior
physical configurations. Coefficients at each such label are arbitrary boundary vectors. -/
private lemma mem_ground_iff {I J : Type*} [Fintype I] (A : Tensor Γ d) (D : Finset V)
    (e : RegionBoundaryConfig A D ≃ I) (f : (V → Fin d) → J)
    (hf : ∀ σ τ, f σ = f τ ↔ ∀ v ∉ D, σ v = τ v)
    (x : EuclideanSpace ℂ (V → Fin d)) :
    x ∈ ground A D ↔ ∃ w : J → I → ℂ, ∀ σ,
      x σ = ∑ i, w (f σ) i * openRegionWeight A D (e.symm i) (fun v ↦ σ v.val) := by
  classical
  rw [ground, ← ManyBody.groundSpace_zero, ManyBody.mem_groundSpace_iff_mulVec,
    Complex.ofReal_zero, zero_smul,
    place_mulVec_eq_zero_iff A _ (isRegionParentInteraction_canonical A D)]
  constructor
  · intro hx
    have h (j : J) : ∃ w : I → ℂ, ∀ σ, f σ = j →
        x σ = ∑ i, w i * openRegionWeight A D (e.symm i) (fun v ↦ σ v.val) := by
      by_cases hj : ∃ σ, f σ = j
      · obtain ⟨τ, rfl⟩ := hj
        obtain ⟨z, hz⟩ := hx (fun v ↦ τ v.val)
        refine ⟨z ∘ e.symm, fun σ hs ↦ ?_⟩
        have hs' : assembleRegionσ D (fun v ↦ σ v.val) (fun v ↦ τ v.val) = σ := by
          funext v
          by_cases hv : v ∈ D
          · simp [assembleRegionσ, hv]
          · simp [assembleRegionσ, hv, (hf σ τ).mp hs v hv]
        have h1 := congrFun hz (fun v ↦ σ v.val)
        rw [openRegionMap_apply, ← Equiv.sum_comp e.symm] at h1
        simpa only [Function.comp_apply, hs'] using h1.symm
      · exact ⟨0, fun σ hs ↦ (hj ⟨σ, hs⟩).elim⟩
    choose w hw using h
    exact ⟨w, fun σ ↦ hw (f σ) σ rfl⟩
  · rintro ⟨w, hw⟩ τ
    cases isEmpty_or_nonempty (RegionPhysicalConfig (d := d) D) with
    | inl h => exact ⟨0, Subsingleton.elim _ _⟩
    | inr h =>
      obtain ⟨σ₀⟩ := h
      refine ⟨w (f (assembleRegionσ D σ₀ τ)) ∘ e, ?_⟩
      funext σ
      have he : f (assembleRegionσ D σ τ) = f (assembleRegionσ D σ₀ τ) :=
        (hf _ _).mpr fun v hv ↦ by simp [assembleRegionσ, hv]
      rw [openRegionMap_apply, ← Equiv.sum_comp e.symm]
      simpa only [he, Function.comp_apply, e.apply_symm_apply, assembleRegionσ_mem] using
        (hw (assembleRegionσ D σ τ)).symm


private lemma pullback_defect {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] (U W : Submodule ℂ H) (e : H ≃ₗᵢ[ℂ] K) {ε : ℝ} (hε : 0 ≤ ε)
    (h : let f := e.toLinearEquiv.toLinearMap
         ‖(U.map f).starProjection ∘L (W.map f).starProjection -
          (U.map f ⊓ W.map f).starProjection‖ ≤ ε) :
    ‖U.starProjection ∘L W.starProjection - (U ⊓ W).starProjection‖ ≤ ε := by
  let f := e.toLinearIsometry
  apply ContinuousLinearMap.opNorm_le_bound _ hε
  intro x
  change ‖U.starProjection (W.starProjection x) - (U ⊓ W).starProjection x‖ ≤ ε * ‖x‖
  rw [← f.norm_map x, ← f.norm_map, map_sub, f.map_starProjection,
    f.map_starProjection, f.map_starProjection]
  simp only [Submodule.map_inf _ f.injective]
  exact ContinuousLinearMap.le_of_opNorm_le _ h (f x)

/-- The canonical term is the projection away from the open ground space. -/
theorem ground_orthogonal_projection (A : Tensor Γ d) (D : Finset V)
    (x : EuclideanSpace ℂ (V → Fin d)) :
    (ground A D)ᗮ.starProjection x =
      toEuclideanLin (ManyBody.place (X := fun _ ↦ Fin d) D
        (canonicalRegionParentInteraction A D)) x := by
  have h := place_canonical_isSymmetricProjection A D
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · rw [Submodule.mem_orthogonal]
    intro y hy
    rw [← h.isSymmetric, show toEuclideanLin _ y = 0 from hy, inner_zero_left]
  · rw [Submodule.orthogonal_orthogonal, ground, LinearMap.mem_ker, map_sub]
    exact sub_eq_zero.mpr (LinearMap.congr_fun h.isIdempotentElem.eq x).symm

namespace Triplet

variable (g : Triplet V)

/-- Sites outside the triplet. -/
def outside : Finset V := Finset.univ \ (g.X ∪ g.Y ∪ g.Z)

private abbrev Phys (d : ℕ) (D : Finset V) := RegionPhysicalConfig (d := d) D

private def part (D : Finset V) (σ : V → Fin d) : Phys d D := fun v ↦ σ v.val

private def coords (d : ℕ) :
    (V → Fin d) ≃ ((Phys d g.X × Phys d g.outside) × Phys d g.Z) × Phys d g.Y where
  toFun σ := (((part g.X σ, part g.outside σ), part g.Z σ), part g.Y σ)
  invFun t v :=
    if hx : v ∈ g.X then t.1.1.1 ⟨v, hx⟩
    else if hy : v ∈ g.Y then t.2 ⟨v, hy⟩
    else if hz : v ∈ g.Z then t.1.2 ⟨v, hz⟩
    else t.1.1.2 ⟨v, by simp [outside, hx, hy, hz]⟩
  left_inv σ := by
    funext v
    simp [part]
  right_inv t := by
    ext ⟨v, hv⟩
    · simp [part, hv]
    · simp only [outside, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
        not_or] at hv
      simp [part, hv.1.1, hv.1.2, hv.2]
    · simp [part, Finset.disjoint_left.mp g.xz.symm hv, Finset.disjoint_left.mp g.yz.symm hv, hv]
    · simp [part, Finset.disjoint_left.mp g.xy.symm hv, hv]

private lemma parts (p : Phys d g.X × Phys d g.outside) (q : Phys d g.Z) (s : Phys d g.Y) :
    ∃ σ : V → Fin d, (part g.X σ, part g.outside σ) = p ∧ part g.Z σ = q ∧ part g.Y σ = s := by
  obtain ⟨σ, h⟩ := (g.coords d).surjective ((p, q), s)
  exact ⟨σ, congrArg (fun t ↦ t.1.1) h, congrArg (fun t ↦ t.1.2) h, congrArg Prod.snd h⟩

private noncomputable def physical (d : ℕ) :
    EuclideanSpace ℂ (V → Fin d) ≃ₗᵢ[ℂ]
      PiLp 2 (fun _ : (Phys d g.X × Phys d g.outside) × Phys d g.Z ↦
        EuclideanSpace ℂ (Phys d g.Y)) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    ((g.coords d).trans (Equiv.sigmaEquivProd _ _).symm)).trans
    (LinearIsometryEquiv.piLpCurry ℂ 2 fun _ _ ↦ ℂ)

private lemma physical_symm (x : PiLp 2 (fun _ : (Phys d g.X × Phys d g.outside) ×
    Phys d g.Z ↦ EuclideanSpace ℂ (Phys d g.Y))) (σ : V → Fin d) :
    (g.physical d).toLinearEquiv.symm x σ =
      x ((part g.X σ, part g.outside σ), part g.Z σ) (part g.Y σ) := by
  change (g.physical d).symm x σ = _
  simp [physical, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft', coords]
  rfl

variable (A : Tensor Γ d)

private noncomputable def leftExtended (i : g.U A × Phys d g.outside)
    (p : Phys d g.X × Phys d g.outside) (l : g.L A) : ℂ :=
  if i.2 = p.2 then g.leftTensor A i.1 p.1 l else 0

private lemma left_ext (σ τ : V → Fin d) :
    (part g.outside σ, part g.Z σ) = (part g.outside τ, part g.Z τ) ↔
      ∀ v ∉ g.X ∪ g.Y, σ v = τ v := by
  have h₁ := Finset.disjoint_left.mp g.xz
  have h₂ := Finset.disjoint_left.mp g.yz
  simp only [part, Prod.mk.injEq, funext_iff, Subtype.forall, outside, Finset.mem_sdiff,
    Finset.mem_univ, Finset.mem_union]
  grind

private lemma right_ext (σ τ : V → Fin d) :
    (part g.X σ, part g.outside σ) = (part g.X τ, part g.outside τ) ↔
      ∀ v ∉ g.Y ∪ g.Z, σ v = τ v := by
  have h₁ := Finset.disjoint_left.mp g.xy
  have h₂ := Finset.disjoint_left.mp g.xz
  simp only [part, Prod.mk.injEq, funext_iff, Subtype.forall, outside, Finset.mem_sdiff,
    Finset.mem_univ, Finset.mem_union]
  grind


private lemma left_map :
    (ground A (g.X ∪ g.Y)).map (g.physical d).toLinearEquiv.toLinearMap =
      (left (γ := Phys d g.Z) (g.leftExtended A)).map (contract (block (g.middleTensor A))) := by
  classical
  ext x
  rw [Submodule.mem_map_equiv, mem_ground_iff A _ (g.leftBoundary A)
    (fun σ ↦ (part g.outside σ, part g.Z σ)) g.left_ext, mem_left_contract_iff]
  simp only [physical_symm, Fintype.sum_prod_type, leftBoundary_weight]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨fun i e r q ↦ w (i.2, q) (i.1, e, r), fun p q s ↦ ?_⟩
    obtain ⟨σ, rfl, rfl, rfl⟩ := g.parts p q s
    simpa [leftExtended, ite_mul, mul_ite, Finset.sum_ite_irrel] using! hw σ
  · rintro ⟨w, hw⟩
    refine ⟨fun o i ↦ w (i.1, o.1) i.2.1 i.2.2 o.2, fun σ ↦ ?_⟩
    simpa [leftExtended, ite_mul, mul_ite, Finset.sum_ite_irrel] using!
      hw (part g.X σ, part g.outside σ) (part g.Z σ) (part g.Y σ)

private lemma right_map :
    (ground A (g.Y ∪ g.Z)).map (g.physical d).toLinearEquiv.toLinearMap =
      (right (α := Phys d g.X × Phys d g.outside) (g.rightTensor A)).map
        (contract (block (g.middleTensor A))) := by
  ext x
  rw [Submodule.mem_map_equiv, mem_ground_iff A _ (g.rightBoundary A)
    (fun σ ↦ (part g.X σ, part g.outside σ)) g.right_ext, mem_right_contract_iff]
  simp only [physical_symm, Fintype.sum_prod_type, rightBoundary_weight]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨fun j p l e ↦ w p (j, l, e), fun p q s ↦ ?_⟩
    obtain ⟨σ, rfl, rfl, rfl⟩ := g.parts p q s
    exact hw σ
  · rintro ⟨w, hw⟩
    exact ⟨fun p j ↦ w j.1 p j.2.1 j.2.2,
      fun σ ↦ hw (part g.X σ, part g.outside σ) (part g.Z σ) (part g.Y σ)⟩


private lemma both_ext (σ τ : V → Fin d) :
    part g.outside σ = part g.outside τ ↔ ∀ v ∉ g.X ∪ g.Y ∪ g.Z, σ v = τ v := by
  simp only [part, funext_iff, Subtype.forall, outside, Finset.mem_sdiff, Finset.mem_univ, true_and]

private lemma both_map (h : g.Separates Γ) :
    (ground A (g.X ∪ g.Y ∪ g.Z)).map (g.physical d).toLinearEquiv.toLinearMap =
      (both (g.leftExtended A) (g.rightTensor A)).map (contract (block (g.middleTensor A))) := by
  classical
  ext x
  rw [Submodule.mem_map_equiv, mem_ground_iff A _ (g.fullBoundary A h)
    (part g.outside) g.both_ext, mem_both_contract_iff]
  simp only [physical_symm, Fintype.sum_prod_type, fullBoundary_weight]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨fun t e ↦ w t.1.2 (t.1.1, t.2, e), fun p q s ↦ ?_⟩
    obtain ⟨σ, rfl, rfl, rfl⟩ := g.parts p q s
    simpa [leftExtended, ite_mul, mul_ite, Finset.sum_ite_irrel] using! hw σ
  · rintro ⟨w, hw⟩
    refine ⟨fun o i ↦ w ((i.1, o), i.2.1) i.2.2, fun σ ↦ ?_⟩
    simpa [leftExtended, ite_mul, mul_ite, Finset.sum_ite_irrel] using!
      hw (part g.X σ, part g.outside σ) (part g.Z σ) (part g.Y σ)

/-- A relative approximation of the Gram form on the boundary of `g.Y`.
Only the tensor of the middle region appears. -/
def HasFactorization (ε : ℝ) : Prop :=
  Overlap.HasFactorization (block (g.middleTensor A)) ε

/-- Allow the entire right tensor in the test, keeping the left tensor free. -/
def HasCorrection (ε : ℝ) : Prop :=
  Overlap.HasCorrection (block (g.middleTensor A)) (g.rightTensor A) ε

/-- The one-boundary factorization supplies a correction for this right neighbor. -/
theorem correction_of_factorization {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1)
    (hf : g.HasFactorization A ε) : g.HasCorrection A ε :=
  HasFactorization.hasCorrection _ _ hε hε1 hf

/-- A right correction controls the physical defect. This works even
with direct bonds from the left to the right. -/
theorem defect_of_correction {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) (hf : g.HasCorrection A ε) :
    let U := ground A (g.X ∪ g.Y)
    let W := ground A (g.Y ∪ g.Z)
    ‖U.starProjection ∘L W.starProjection - (U ⊓ W).starProjection‖ ≤ ε := by
  have hs := HasCorrection.splitsRows _ _ hε hε1 hf
  have hi := Glues.of_splitsRows _ _ hs (g.leftExtended A)
  apply pullback_defect _ _ (g.physical d) hε
  dsimp only
  unfold Glues at hi
  simp only [g.left_map A, g.right_map A, ← hi]
  exact HasCorrection.angle _ _ (g.leftExtended A) hε hε1 hf

/-- For arbitrary regions, the two projections differ from the projection onto the
intersection by at most the one-boundary error. No condition on the exterior tensors,
the presence of direct bonds from `X` to `Z`, or injectivity is required. -/
theorem defect {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) (hf : g.HasFactorization A ε) :
    let U := ground A (g.X ∪ g.Y)
    let W := ground A (g.Y ∪ g.Z)
    ‖U.starProjection ∘L W.starProjection - (U ⊓ W).starProjection‖ ≤ ε :=
  g.defect_of_correction A hε hε1 (g.correction_of_factorization A hε hε1 hf)

/-- A right constraint that admits a kernel-preserving projection. It
uses only the open tensors of the middle and right regions. -/
def Splits : Prop :=
  SplitsRows (spectatorKernel (RegionPhysicalConfig (d := d) g.Z)
    (block (g.middleTensor A))) (rightSpace (g.rightTensor A))

private lemma intersection_of_glues (h : g.Separates Γ)
    (hg : Glues (block (g.middleTensor A)) (g.rightTensor A) (g.leftExtended A)) :
    ground A (g.X ∪ g.Y ∪ g.Z) = ground A (g.X ∪ g.Y) ⊓ ground A (g.Y ∪ g.Z) := by
  apply Submodule.map_injective_of_injective
    (f := (g.physical d).toLinearEquiv.toLinearMap) (g.physical d).injective
  rw [g.both_map A h, Submodule.map_inf _ (g.physical d).injective, g.left_map A, g.right_map A]
  exact hg

/-- **Intersection with a singular overlap.** The right projection criterion
is sufficient for all left attachments. Direct left-right bonds are excluded. -/
theorem intersection_of_splits (h : g.Separates Γ) (hs : g.Splits A) :
    ground A (g.X ∪ g.Y ∪ g.Z) = ground A (g.X ∪ g.Y) ⊓ ground A (g.Y ∪ g.Z) :=
  g.intersection_of_glues A h (Glues.of_splitsRows _ _ hs _)

/-- The three-way splitting of the virtual boundary preserves injectivity. -/
theorem block_injective (hinj : Function.Injective (openRegionMap A g.Y)) :
    Function.Injective (block (g.middleTensor A)) := by
  let f (x : g.L A → g.E A → g.R A → ℂ) := fun μ ↦
    let p := g.middleBoundary A μ
    x p.1 p.2.1 p.2.2
  have he (x) (σ) : openRegionMap A g.Y (f x) σ = block (g.middleTensor A) x σ := by
    rw [openRegionMap_apply, ← Equiv.sum_comp (g.middleBoundary A).symm]
    simp only [Fintype.sum_prod_type, f, Equiv.apply_symm_apply]
    rfl
  intro x y h
  have h' : f x = f y := hinj (funext fun σ ↦ by rw [he, h, he])
  funext l e r
  simpa only [f, Equiv.apply_symm_apply] using
    congrFun h' ((g.middleBoundary A).symm (l, e, r))

/-- The linear feasibility test is automatic for an injective middle tensor. -/
theorem splits_of_injective (hinj : Function.Injective (openRegionMap A g.Y)) :
    g.Splits A :=
  splitsRows_of_injective _ _ (g.block_injective A hinj)

/-- A relative product bound below one suffices, including for singular overlaps. -/
theorem splits_of_factorization {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1)
    (hf : g.HasFactorization A ε) : g.Splits A :=
  HasFactorization.splitsRows _ _ hε hε1 hf

/-- Only the intersection has to be injective. Compare the assumptions of
Pérez-García et al., arXiv:0707.2260, Lemma 2(2). -/
theorem intersection_of_injective (h : g.Separates Γ)
    (hinj : Function.Injective (openRegionMap A g.Y)) :
    ground A (g.X ∪ g.Y ∪ g.Z) = ground A (g.X ∪ g.Y) ⊓ ground A (g.Y ∪ g.Z) :=
  g.intersection_of_splits A h (g.splits_of_injective A hinj)

/-- The right test suffices both for exact intersection and the norm bound. -/
theorem martingale_of_correction (h : g.Separates Γ) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1)
    (hf : g.HasCorrection A ε) :
    let U := ground A (g.X ∪ g.Y)
    let W := ground A (g.Y ∪ g.Z)
    let B := ground A (g.X ∪ g.Y ∪ g.Z)
    B = U ⊓ W ∧ ‖U.starProjection ∘L W.starProjection - B.starProjection‖ ≤ ε := by
  dsimp only
  have he := g.intersection_of_splits A h (HasCorrection.splitsRows _ _ hε hε1 hf)
  refine ⟨he, ?_⟩
  rw [he]
  exact g.defect_of_correction A hε hε1 hf

/-- **Single-boundary martingale estimate.** When `Y` separates `X` and `Z`, the
open space on the entire union is exactly the intersection, even if the tensors
are singular. The error in the product of the two physical ground projections is
bounded by the relative error on the boundary of `Y` alone. -/
theorem martingale (h : g.Separates Γ) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1)
    (hf : g.HasFactorization A ε) :
    let U := ground A (g.X ∪ g.Y)
    let W := ground A (g.Y ∪ g.Z)
    let B := ground A (g.X ∪ g.Y ∪ g.Z)
    B = U ⊓ W ∧ ‖U.starProjection ∘L W.starProjection - B.starProjection‖ ≤ ε :=
  g.martingale_of_correction A h hε hε1 (g.correction_of_factorization A hε hε1 hf)

end Triplet

/-- The data needed when this pair of regions is used to glue strips.
Linear splitting is used for longer prefixes. The metric estimate
need only hold for this actual pair. -/
structure PairBound (A : Tensor Γ d) (D F : Finset V) (ε : ℝ) : Prop where
  /-- Kernel preservation on the right side of the intersection. -/
  splits : (Triplet.ofPair D F).Splits A
  /-- The physical angle, only for these two regions. -/
  angle : (ground A D).IsFriedrichsBound (ground A F) ε

/-- A single semidefinite test with the right tensor fixed implies both conditions. -/
theorem PairBound.of_correction (A : Tensor Γ d) (D F : Finset V) {ε : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε < 1) (hf : (Triplet.ofPair D F).HasCorrection A ε) :
    PairBound A D F ε := by
  refine ⟨HasCorrection.splitsRows _ _ hε hε1 hf, ?_⟩
  apply Submodule.isFriedrichsBound_of_norm_starProjection_comp_sub_inf_starProjection_le
  have he := (Triplet.ofPair D F).defect_of_correction A hε hε1 hf
  have hr : D ∩ F ∪ F \ D = F := by
    rw [Finset.union_comm, Finset.inter_comm, Finset.sdiff_union_inter]
  simpa only [Triplet.ofPair, Finset.sdiff_union_inter, hr] using he

/-- The stronger relative factorization on the common region is also sufficient. -/
theorem PairBound.of_factorization (A : Tensor Γ d) (D F : Finset V) {ε : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε < 1) (hf : (Triplet.ofPair D F).HasFactorization A ε) :
    PairBound A D F ε :=
  PairBound.of_correction A D F hε hε1 ((Triplet.ofPair D F).correction_of_factorization A
    hε hε1 hf)

/-- Bound the angle of any two canonical ground spaces by the factorization
error of their intersection alone. -/
theorem friedrichs (A : Tensor Γ d) (D F : Finset V) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1)
    (hf : (Triplet.ofPair D F).HasFactorization A ε) :
    (ground A D).IsFriedrichsBound (ground A F) ε :=
  (PairBound.of_factorization A D F hε hε1 hf).angle

open Classical in
/-- Pairwise angles alone give the gap above the common kernel. -/
theorem regional_gap_of_angles {ι : Type*} [Fintype ι] (A : Tensor Γ d) (D : ι → Finset V)
    {ε : ℝ} {m : ℕ} (hε : 0 ≤ ε) (hm : 0 < m) (hmε : (m : ℝ) * ε < 1)
    (hCard : ∀ i, ((Finset.univ.erase i).filter (fun j ↦ ¬ Disjoint (D i) (D j))).card ≤ m)
    (hf : ∀ i j, j ∈ Finset.univ.erase i → ¬ Disjoint (D i) (D j) →
      (ground A (D i)).IsFriedrichsBound (ground A (D j)) ε ∨
        (ground A (D j)).IsFriedrichsBound (ground A (D i)) ε) :
    let H := toEuclideanLin (ManyBody.Interaction.ofPlace (X := fun _ ↦ Fin d) D
      (fun i ↦ canonicalRegionParentInteraction A (D i))).hamiltonian
    ∀ μ : ℂ, Module.End.HasEigenvalue H μ → μ = 0 ∨ ((1 - (m : ℝ) * ε : ℝ) : ℂ) ≤ μ := by
  classical
  apply forall_hasEigenvalue_hamiltonian_ofPlace_of_overlap_anticommutator A D hε hm hmε hCard
  intro P i j hij hD x
  have h (u v : ι) (huv : (ground A (D u)).IsFriedrichsBound (ground A (D v)) ε) :=
    Submodule.re_inner_anticommutator_starProjection_orthogonal_ge_neg_of_friedrichs_bound
      _ _ hε huv x
  rcases hf i j hij hD with hf | hf
  · simpa only [ground_orthogonal_projection] using! h i j hf
  · simpa only [ground_orthogonal_projection, add_comm] using! h j i hf

open Classical in
/-- A finite-overlap gap certificate for the canonical regional PEPS parent, using
only a relative factorization on each pair's common boundary. It does not require
injectivity or identification of the common kernel of the entire Hamiltonian. -/
theorem regional_gap {ι : Type*} [Fintype ι] (A : Tensor Γ d) (D : ι → Finset V)
    {ε : ℝ} {m : ℕ} (hε : 0 ≤ ε) (hm : 0 < m) (hmε : (m : ℝ) * ε < 1)
    (hCard : ∀ i, ((Finset.univ.erase i).filter (fun j ↦ ¬ Disjoint (D i) (D j))).card ≤ m)
    (hf : ∀ i j, j ∈ Finset.univ.erase i → ¬ Disjoint (D i) (D j) →
      (Triplet.ofPair (D i) (D j)).HasFactorization A ε ∨
        (Triplet.ofPair (D j) (D i)).HasFactorization A ε) :
    let H := toEuclideanLin (ManyBody.Interaction.ofPlace (X := fun _ ↦ Fin d) D
      (fun i ↦ canonicalRegionParentInteraction A (D i))).hamiltonian
    ∀ μ : ℂ, Module.End.HasEigenvalue H μ → μ = 0 ∨ ((1 - (m : ℝ) * ε : ℝ) : ℂ) ≤ μ := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hε1 : ε < 1 := (le_mul_of_one_le_left hε hm').trans_lt hmε
  exact regional_gap_of_angles A D hε hm hmε hCard fun i j h d ↦
    (hf i j h d).imp (friedrichs A _ _ hε hε1) (friedrichs A _ _ hε hε1)

end TNLean.PEPS.Overlap
