/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedEndpointCornerSupport
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedEndpointChainNormalization
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedEndpointSwap
import TNLean.MPS.ParentHamiltonian.Gap.BlockParentGap
import QICLean.Spectral.Gap.IsometricGapTransfer
import QICLean.ManyBody.Hamiltonian.LocalTermTranslates
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedEndpointReducingSectors
import TNLean.MPS.Tensor.Gauge.JointOneSiteSpan
import QICLean.ManyBody.Hamiltonian.KernelGap
import QICLean.Spectral.Gap.EigenvalueGap
import QICLean.Spectral.Gap.IsometricConjugationGap

/-!
# Uniform open-chain endpoint gaps for the arbitrary-alphabet joint mixed path

This module proves that the open-chain Hamiltonian of the translates of the continuous extended
joint two-site interaction `jointMixedEndpointParentInteraction A₀ A₁ γ` has a strictly positive
spectral gap at both endpoints `γ = 0` and `γ = 1`, uniform over all open chains of length `N ≥ 3`,
for arbitrary simultaneously one-site spanning endpoint families `A₀, A₁` with positive block
dimensions and no physical sector-separation assumption.

At `γ = 0`, instantiating the active-frame reduction (`JointMixedEndpointActiveFrame`) and
volume-independent boundary normalization (`JointMixedEndpointChainNormalization`) at the
zero-second-sector comparator `d₁ = 0, D₁ = 0` imports the intrinsic uniform open-chain gap of
`A₀` (`exists_hamiltonian_parentChainInteraction_toTensorFromBlocks_gap_of_wordTupleSpanTop`),
transports it to `jointEndpointNormalizedSum A₀ D₀ D₀ n`, transfers it unchanged to the enlarged
spectator sum `jointEndpointNormalizedSum A₀ (D₀ + D₁) (D₀ + D₁) n` via
`jointEndpointNormalizedSum_norm_gap_iff_enlarged`, un-normalizes to the compressed active sum, and
lifts to the full open chain with inactive energy bound `1 / 2`. Physical sector exchange
(`jointMixedEndpointPhysicalSwap`) yields the second endpoint `γ = 1`.

Source: Garre-Rubio–Lootens–Molnár, arXiv:2203.12563v3, Section 5, lines 1695–1777.
-/

@[expose] public section

open MPTensor ManyBody ManyBody.Interaction

open scoped Matrix BigOperators Kronecker ComplexOrder MatrixOrder InnerProductSpace

namespace MPSTensor.MPOSymmetry

noncomputable section

variable {d₀ d₁ r : ℕ} {D₀ D₁ : Fin r → ℕ}

private theorem physicalReindex_symm_apply {α₁ α₂ : Type*} [Fintype α₁] [Fintype α₂]
    (e : α₁ ≃ α₂) (N : ℕ) (v : EuclideanSpace ℂ (Fin N → α₁)) (τ : Fin N → α₂) :
    (physicalReindexLinearIsometryEquiv e N).symm v τ = v (fun i ↦ e.symm (τ i)) := by
  have h := congrArg (fun w ↦ w (fun i ↦ e.symm (τ i)))
    ((physicalReindexLinearIsometryEquiv e N).apply_symm_apply v)
  rw [physicalReindexLinearIsometryEquiv_apply_apply] at h
  simpa using h

private def emptyJointBlockFamily (r : ℕ) : (x : Fin r) → MPSTensor 0 0 :=
  fun _ p ↦ Fin.elim0 p

private theorem wordTupleSpanTop_emptyJointBlockFamily (r : ℕ) :
    WordTupleSpanTop (emptyJointBlockFamily r) 1 := by
  rw [wordTupleSpanTop_one_iff]
  apply top_unique
  intro M _
  have hM : M = 0 := Subsingleton.elim _ _
  rw [hM]
  exact Submodule.zero_mem _

private def jointZeroSectorPhysicalEquiv (d₀ : ℕ) (D₀ : Fin r → ℕ) :
    Fin d₀ ≃ Fin (jointMixedPhysicalDim d₀ 0 D₀ (fun _ ↦ 0)) :=
  Equiv.ofBijective (jointMixedFirstPhysicalIndex (d₀ := d₀) 0 D₀ (fun _ ↦ 0))
    ⟨(jointMixedFirstPhysicalEmb 0 D₀ (fun _ ↦ 0)).injective, fun p ↦ by
      rcases hp : (Fintype.equivFin (JointMixedPhysical d₀ 0 D₀ (fun _ ↦ 0))).symm p with
        i | ⟨x, a, b⟩ | ⟨x, a, b⟩ | i
      · exact ⟨i, by rw [jointMixedFirstPhysicalIndex, ← hp, Equiv.apply_symm_apply]⟩
      · exact Fin.elim0 b
      · exact Fin.elim0 a
      · exact Fin.elim0 i⟩

private theorem jointMixedEndpointParentInteraction_zeroSector_conj
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x)) :
    Matrix.toEuclideanLin (jointMixedEndpointParentInteraction A₀ (emptyJointBlockFamily r) 0) =
      (physicalReindexLinearIsometryEquiv
        (jointZeroSectorPhysicalEquiv d₀ D₀).symm 2).toLinearEquiv.conj
        (Matrix.toEuclideanLin (LinearMap.toMatrix'
          (parentInteraction (toTensorFromBlocks (μ := fun _ ↦ 1) A₀) 2))) := by
  let e := jointZeroSectorPhysicalEquiv d₀ D₀
  let U := physicalReindexLinearIsometryEquiv e.symm 2
  have hcomp : jointMixedEndpointParentInteraction A₀ (emptyJointBlockFamily r) 0 =
      Matrix.reindex (Equiv.piCongrRight fun _ : Fin 2 ↦ e)
        (Equiv.piCongrRight fun _ : Fin 2 ↦ e)
        (LinearMap.toMatrix' (parentInteraction (toTensorFromBlocks (μ := fun _ ↦ 1) A₀) 2)) := by
    let I₀ := Matrix.coordinateInclusion (jointMixedFirstPhysicalEmb (d₀ := d₀) 0 D₀ (fun _ ↦ 0))
    let J : Matrix (Cfg (jointMixedPhysicalDim d₀ 0 D₀ (fun _ ↦ 0)) 2) (Cfg d₀ 2) ℂ :=
      Matrix.piKronecker fun _ : Fin 2 ↦ I₀
    have hJJH : J * Jᴴ = 1 := by
      have he_eq (k : Fin d₀) : e k = jointMixedFirstPhysicalEmb 0 D₀ (fun _ ↦ 0) k := rfl
      have hI₀ : I₀ * I₀ᴴ = 1 := by
        ext p q
        obtain ⟨i, rfl⟩ := e.surjective p
        obtain ⟨j, rfl⟩ := e.surjective q
        simp only [I₀, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.coordinateInclusion,
          Matrix.one_apply, he_eq]
        rw [Finset.sum_eq_single i]
        · by_cases hij : i = j
          · subst hij; simp
          · simp [(jointMixedFirstPhysicalEmb 0 D₀ (fun _ ↦ 0)).injective.ne hij, Ne.symm hij]
        · intro k _ hki
          simp [(jointMixedFirstPhysicalEmb 0 D₀ (fun _ ↦ 0)).injective.ne hki.symm]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      simp only [J, Matrix.conjTranspose_piKronecker, Matrix.piKronecker_mul, hI₀,
        Matrix.piKronecker_one]
    have hparent := jointMixedInteriorEdge_compression_eq_parentInteraction A₀
      (emptyJointBlockFamily r)
    have hJmul : J * (Jᴴ * jointMixedEndpointParentInteraction A₀ (emptyJointBlockFamily r) 0 * J) *
        Jᴴ = jointMixedEndpointParentInteraction A₀ (emptyJointBlockFamily r) 0 := by
      calc _ = (J * Jᴴ) * jointMixedEndpointParentInteraction A₀ (emptyJointBlockFamily r) 0 *
            (J * Jᴴ) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hJJH, Matrix.one_mul, Matrix.mul_one]
    rw [← hJmul, hparent]
    ext σ τ
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply]
    let f : Cfg d₀ 2 ≃ Cfg (jointMixedPhysicalDim d₀ 0 D₀ (fun _ ↦ 0)) 2 :=
      Equiv.piCongrRight fun _ ↦ e
    have hJentry (ρ : Cfg (jointMixedPhysicalDim d₀ 0 D₀ (fun _ ↦ 0)) 2) (ω : Cfg d₀ 2) :
        J ρ ω = if ρ = f ω then 1 else 0 := by
      have hf_eq (k : Fin 2) : f ω k = jointMixedFirstPhysicalEmb 0 D₀ (fun _ ↦ 0) (ω k) := rfl
      simp only [J, Matrix.piKronecker_apply, I₀, Matrix.coordinateInclusion]
      by_cases h : ρ = f ω
      · subst h
        rw [ite_eq_left rfl]
        exact Finset.prod_eq_one fun k _ ↦ by simp [hf_eq k]
      · rw [ite_eq_right h]
        have hex : ∃ k : Fin 2, ρ k ≠ f ω k := by
          by_contra hall; push Not at hall; exact h (funext hall)
        rcases hex with ⟨k, hk⟩
        rw [hf_eq k] at hk
        exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
    simp_rw [hJentry]
    rw [Finset.sum_eq_single (f.symm τ)]
    · rw [Finset.sum_eq_single (f.symm σ)]
      · simp [f]
      · intro ω _ hω
        have hne : σ ≠ f ω := fun h ↦ hω ((f.symm_apply_eq.mpr h).symm)
        simp [hne]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · intro ω _ hω
      have hne : τ ≠ f ω := fun h ↦ hω ((f.symm_apply_eq.mpr h).symm)
      simp [hne]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rw [hcomp]
  apply LinearMap.ext; intro v; apply PiLp.ext; intro σ
  simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.coe_symm_toLinearEquiv,
    physicalReindexLinearIsometryEquiv_apply_apply, physicalReindex_symm_apply, Equiv.symm_symm,
    Matrix.ofLp_toLpLin, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  refine (Fintype.sum_equiv (Equiv.piCongrRight fun _ : Fin 2 ↦ e) _ _ fun τ ↦ ?_).symm
  have h1 : (Equiv.piCongrRight fun _ : Fin 2 ↦ e).symm σ = fun i ↦ e.symm (σ i) := rfl
  have h2 : (Equiv.piCongrRight fun _ : Fin 2 ↦ e) τ = fun i ↦ e (τ i) := rfl
  rw [Equiv.symm_apply_apply, h1, h2]

private theorem chainTranslates_physicalReindex_conj
    {d₁ d₂ R N : ℕ} (e : Fin d₁ ≃ Fin d₂)
    {h' : Matrix (Cfg d₁ R) (Cfg d₁ R) ℂ} {h : Matrix (Cfg d₂ R) (Cfg d₂ R) ℂ}
    (hh : Matrix.toEuclideanLin h' =
      (physicalReindexLinearIsometryEquiv e R).toLinearEquiv.conj (Matrix.toEuclideanLin h)) :
    Matrix.toEuclideanLin (chainTranslates R N h').hamiltonian =
      (physicalReindexLinearIsometryEquiv e N).toLinearEquiv.conj
        (Matrix.toEuclideanLin (chainTranslates R N h).hamiltonian) := by
  have hmat (σ τ : Cfg d₁ R) : h' σ τ = h (fun u ↦ e (σ u)) (fun u ↦ e (τ u)) := by
    have hv := congrArg (fun L ↦ L (WithLp.toLp 2 (Pi.single τ 1)) σ) hh
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.coe_symm_toLinearEquiv,
      physicalReindexLinearIsometryEquiv_apply_apply, physicalReindex_symm_apply,
      Matrix.ofLp_toLpLin, Matrix.mulVec, dotProduct,
      Pi.single_apply] at hv
    rw [Finset.sum_eq_single τ, Finset.sum_eq_single (fun u ↦ e (τ u))] at hv
    · simpa using hv
    · intro ω _ hω
      have hne : (fun u ↦ e.symm (ω u)) ≠ τ := fun heq ↦
        hω (funext fun u ↦ by rw [← heq, e.apply_symm_apply])
      simp [hne]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro ω _ hω; simp [hω]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hHmat (σ τ : Cfg d₁ N) :
      (chainTranslates R N h').hamiltonian σ τ =
        (chainTranslates R N h).hamiltonian (fun u ↦ e (σ u)) (fun u ↦ e (τ u)) := by
    simp only [ManyBody.LocalInteraction.hamiltonian, Matrix.sum_apply, ofPlaceAlong_term,
      placeAlong_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcond : (∀ v : Fin N, (∀ u : Fin R, chainWindow i.val (by omega) u ≠ v) → σ v = τ v) ↔
        (∀ v : Fin N, (∀ u : Fin R, chainWindow i.val (by omega) u ≠ v) →
          e (σ v) = e (τ v)) :=
      ⟨fun h v hv ↦ congrArg e (h v hv), fun h v hv ↦ e.injective (h v hv)⟩
    by_cases hc : ∀ v : Fin N, (∀ u : Fin R, chainWindow i.val (by omega) u ≠ v) → σ v = τ v
    · rw [ite_eq_left hc, ite_eq_left (hcond.mp hc), hmat]
    · rw [ite_eq_right hc, ite_eq_right (mt hcond.mpr hc)]
  apply LinearMap.ext; intro v; apply PiLp.ext; intro σ
  simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.coe_symm_toLinearEquiv,
    physicalReindexLinearIsometryEquiv_apply_apply, physicalReindex_symm_apply,
    Matrix.ofLp_toLpLin, Matrix.mulVec, dotProduct, hHmat]
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ : Fin N ↦ e) _ _ fun τ ↦ ?_
  have h1 : (Equiv.piCongrRight fun _ : Fin N ↦ e) τ = fun i ↦ e (τ i) := rfl
  rw [h1]
  simp only [Equiv.symm_apply_apply]

private theorem pos_physicalDim_of_wordTupleSpanTop {d : ℕ} {D : Fin r → ℕ}
    (A : (x : Fin r) → MPSTensor d (D x)) (hA : WordTupleSpanTop A 1)
    (hr : 0 < r) (hD : ∀ x, 0 < D x) : 0 < d := by
  by_contra hd
  have hd0 : d = 0 := by omega
  subst hd0
  have htop := (wordTupleSpanTop_one_iff A).mp hA
  have h1 : (fun _ : Fin r ↦ (1 : Matrix (Fin (D _)) (Fin (D _)) ℂ)) ∈
      Submodule.span ℂ (Set.range fun i : Fin 0 ↦ fun x ↦ A x i) := by
    rw [htop]; exact Submodule.mem_top
  have hempty : (Set.range fun i : Fin 0 ↦ fun x ↦ A x i) = ∅ := Set.range_eq_empty _
  rw [hempty, Submodule.span_empty, Submodule.mem_bot] at h1
  let x₀ : Fin r := ⟨0, hr⟩
  let a₀ : Fin (D x₀) := ⟨0, hD x₀⟩
  have h01 := congrFun (congrFun (congrFun h1 x₀) a₀) a₀
  simp at h01

/-- **Uniform open-chain spectral gap at the first endpoint (`γ = 0`) without sector separation.**
Under simultaneous one-site spanning of both endpoint block families and positive first-endpoint
block dimensions, the open-chain Hamiltonian of the continuous extended joint two-site interaction
`jointMixedEndpointParentInteraction A₀ A₁ 0` has a single positive spectral gap uniform over all
open chains of length `N ≥ 3`.
Source: Garre-Rubio–Lootens–Molnár, arXiv:2203.12563v3, Section 5, lines 1695–1777. -/
theorem exists_uniform_jointMixedEndpoint_open_zero_gap
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x))
    (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x))
    (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1)
    (hD₀ : ∀ x, 0 < D₀ x) :
    ∃ W : ℕ, 3 ≤ W ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ N : ℕ, W ≤ N → ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin
          (chainTranslates 2 N (jointMixedEndpointParentInteraction A₀ A₁ 0)).hamiltonian) μ →
        μ = 0 ∨ (δ : ℂ) ≤ μ := by
  by_cases hr : r = 0
  · subst hr
    refine ⟨3, le_rfl, 1, one_pos, fun N hN μ hμ ↦ ?_⟩
    have hlocal : jointMixedEndpointParentInteraction A₀ A₁ 0 = 1 := by
      apply Matrix.toEuclideanLin.injective
      rw [toEuclideanLin_jointMixedEndpointParentInteraction, toEuclideanLin_one]
      have hbot : (blockInsertedBoundaryMap (jointMixedEndpointBase A₀ A₁)
          (fun x ↦ bondInterpolationMatrix (D₀ x) (D₁ x) 0) 2).range = ⊥ := by
        rw [eq_bot_iff]
        rintro _ ⟨v, rfl⟩
        have hv : v = 0 := by ext ⟨x, _⟩; exact Fin.elim0 x
        rw [hv, map_zero]; exact Submodule.zero_mem _
      rw [hbot, Submodule.starProjection_bot, sub_zero]; rfl
    have hH : (chainTranslates 2 N (jointMixedEndpointParentInteraction A₀ A₁ 0)).hamiltonian =
        ((N - 1 : ℕ) : ℂ) • (1 : Matrix _ _ ℂ) := by
      rw [hlocal, ManyBody.LocalInteraction.hamiltonian]
      simp only [ofPlaceAlong_term, placeAlong_one, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, show N + 1 - 2 = N - 1 by omega]
      exact (Nat.cast_smul_eq_nsmul ℂ (N - 1) (1 : Matrix _ _ ℂ)).symm
    rw [hH, map_smul, toEuclideanLin_one] at hμ
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have heq : ((N - 1 : ℕ) : ℂ) • v = μ • v := hv.apply_eq_smul
    have hne : ∃ σ, v σ ≠ 0 := by
      by_contra hall; push Not at hall
      exact hv.2 (by ext σ; exact hall σ)
    rcases hne with ⟨σ, hσ⟩
    have hμeq : μ = ((N - 1 : ℕ) : ℂ) := by
      have hσeq := congrArg (fun w : EuclideanSpace ℂ _ ↦ w σ) heq
      simp only [PiLp.smul_apply, smul_eq_mul] at hσeq
      exact mul_right_cancel₀ hσ hσeq.symm
    right
    rw [hμeq]
    exact_mod_cast (by omega : 1 ≤ N - 1)
  have hd₀ : 0 < d₀ := pos_physicalDim_of_wordTupleSpanTop A₀ h₀ (by omega) hD₀
  have : Nonempty (Fin d₀) := ⟨⟨0, hd₀⟩⟩
  have : ∀ x, NeZero (D₀ x) := fun x ↦ ⟨Nat.ne_of_gt (hD₀ x)⟩
  obtain ⟨δ₀, hδ₀, hGapA₀⟩ :=
    exists_hamiltonian_parentChainInteraction_toTensorFromBlocks_gap_of_wordTupleSpanTop
      (fun _ ↦ 1) A₀ (fun _ ↦ one_ne_zero) one_pos h₀ (by decide : 1 + 1 ≤ 2)
  let Z := emptyJointBlockFamily r
  have hZ : WordTupleSpanTop Z 1 := wordTupleSpanTop_emptyJointBlockFamily r
  let C₀ := jointBoundaryInverseBound A₀ Z ^ 2 * jointBoundaryForwardBound A₀ Z ^ 2
  let C₁ := jointBoundaryForwardBound A₀ A₁ ^ 2 * jointBoundaryInverseBound A₀ A₁ ^ 2
  have hC₀ : 0 < C₀ := mul_pos (sq_pos_of_pos (jointBoundaryInverseBound_pos A₀ Z))
    (sq_pos_of_pos (jointBoundaryForwardBound_pos A₀ Z))
  have hC₁ : 0 < C₁ := mul_pos (sq_pos_of_pos (jointBoundaryForwardBound_pos A₀ A₁))
    (sq_pos_of_pos (jointBoundaryInverseBound_pos A₀ A₁))
  let δ₁ := δ₀ / C₀
  have hδ₁ : 0 < δ₁ := div_pos hδ₀ hC₀
  let δ₂ := δ₁ / C₁
  have hδ₂ : 0 < δ₂ := div_pos hδ₁ hC₁
  refine ⟨3, le_rfl, min δ₂ (1 / 2), lt_min hδ₂ (by norm_num), fun N hN ↦ ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 3 := ⟨N - 3, by omega⟩
  have hGapZeroOpen : ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin
      (chainTranslates 2 (n + 3) (jointMixedEndpointParentInteraction A₀ Z 0)).hamiltonian) μ →
      μ = 0 ∨ (δ₀ : ℂ) ≤ μ := by
    let U := physicalReindexLinearIsometryEquiv (jointZeroSectorPhysicalEquiv d₀ D₀).symm (n + 3)
    have hconj := chainTranslates_physicalReindex_conj (N := n + 3)
      (jointZeroSectorPhysicalEquiv d₀ D₀).symm
      (jointMixedEndpointParentInteraction_zeroSector_conj A₀)
    intro μ hμ
    exact hGapA₀ (n + 3) (by omega) μ ((U.hasEigenvalue_iff_of_conj _ _ hconj.symm μ).mpr hμ)
  have hGapZeroComp : ∀ μ : ℂ, Module.End.HasEigenvalue
      (jointChainCompressedHamiltonian A₀ Z n) μ → μ = 0 ∨ (δ₀ : ℂ) ≤ μ := by
    intro μ hμ
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    apply hGapZeroOpen μ
    refine Module.End.hasEigenvalue_of_hasEigenvector
      ⟨?_, fun hzero ↦ hv.2 ((jointChainIsometry A₀ Z h₀ hZ n).injective
        (hzero.trans (map_zero _).symm))⟩
    rw [Module.End.mem_eigenspace_iff,
      jointChainIsometry_intertwines_openHamiltonian A₀ Z h₀ hZ n v, hv.apply_eq_smul, map_smul]
  have hGapZeroNorm : ∀ μ : ℂ, Module.End.HasEigenvalue
      (jointChainNormalizedHamiltonian A₀ (fun _ ↦ 0) n) μ → μ = 0 ∨ (δ₁ : ℂ) ≤ μ :=
    jointChainNormalizedHamiltonian_gap_of_compressed A₀ Z h₀ hZ n hδ₀ hGapZeroComp
  have hPosNorm (E : Fin r → ℕ) : (jointChainNormalizedHamiltonian A₀ E n).IsPositive := by
    apply LinearMap.nonneg_iff_isPositive.mp
    exact Finset.sum_nonneg fun e _ ↦ LinearMap.nonneg_iff_isPositive.mpr
      (isSymmetricProjection_toEuclideanLin_placeAlong _
        (jointChainNormalizedEdgeMatrix_isSymmetricProjection A₀ E n e)).isPositive
  have hGapCoreZero : ∀ μ : ℂ, Module.End.HasEigenvalue
      (jointEndpointNormalizedSum A₀ D₀ D₀ n) μ → μ = 0 ∨ (δ₁ : ℂ) ≤ μ := by
    let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (jointChainConfigEquiv d₀ D₀ (fun _ ↦ 0) n)
    have hconj : U.toLinearEquiv.conj (jointChainNormalizedHamiltonian A₀ (fun _ ↦ 0) n) =
        jointEndpointNormalizedSum A₀ D₀ D₀ n :=
      jointChainNormalizedHamiltonian_conj_eq_normalizedSum A₀ (fun _ ↦ 0) n
    intro μ hμ
    exact hGapZeroNorm μ ((U.hasEigenvalue_iff_of_conj _ _ hconj μ).mpr hμ)
  have hPosSum (E : Fin r → ℕ) : (jointEndpointNormalizedSum A₀ (fun x ↦ D₀ x + E x)
      (fun x ↦ D₀ x + E x) n).IsPositive := by
    let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (jointChainConfigEquiv d₀ D₀ E n)
    have hconj := jointChainNormalizedHamiltonian_conj_eq_normalizedSum A₀ E n
    have hpos := hPosNorm E
    rw [← hconj]
    refine ⟨fun u v ↦ ?_, fun v ↦ ?_⟩
    · simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.coe_symm_toLinearEquiv]
      conv_lhs => rw [← U.apply_symm_apply v]
      rw [U.inner_map_map, hpos.isSymmetric, ← U.inner_map_map, U.apply_symm_apply]
    · simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.coe_symm_toLinearEquiv]
      conv_rhs => rw [← U.apply_symm_apply v]
      rw [U.inner_map_map]
      exact hpos.re_inner_nonneg_left _
  have hPosZero : (jointEndpointNormalizedSum A₀ D₀ D₀ n).IsPositive := hPosSum fun _ ↦ 0
  have hNormCoreZero : ∀ v ∈ (LinearMap.ker (jointEndpointNormalizedSum A₀ D₀ D₀ n))ᗮ,
      δ₁ * ‖v‖ ≤ ‖jointEndpointNormalizedSum A₀ D₀ D₀ n v‖ :=
    hPosZero.forall_hasEigenvalue_iff_norm.mp hGapCoreZero
  have hNormCoreEnlarged : ∀ v ∈ (LinearMap.ker (jointEndpointNormalizedSum A₀
      (fun x ↦ D₀ x + D₁ x) (fun x ↦ D₀ x + D₁ x) n))ᗮ,
      δ₁ * ‖v‖ ≤ ‖jointEndpointNormalizedSum A₀
        (fun x ↦ D₀ x + D₁ x) (fun x ↦ D₀ x + D₁ x) n v‖ :=
    (jointEndpointNormalizedSum_norm_gap_iff_enlarged D₀ D₁ hD₀ A₀ n hδ₁.le).mp hNormCoreZero
  have hGapCoreEnlarged : ∀ μ : ℂ, Module.End.HasEigenvalue (jointEndpointNormalizedSum A₀
      (fun x ↦ D₀ x + D₁ x) (fun x ↦ D₀ x + D₁ x) n) μ → μ = 0 ∨ (δ₁ : ℂ) ≤ μ :=
    (hPosSum D₁).forall_hasEigenvalue_iff_norm.mpr hNormCoreEnlarged
  have hGapEnlargedNorm : ∀ μ : ℂ, Module.End.HasEigenvalue
      (jointChainNormalizedHamiltonian A₀ D₁ n) μ → μ = 0 ∨ (δ₁ : ℂ) ≤ μ := by
    let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (jointChainConfigEquiv d₀ D₀ D₁ n)
    have hconj := jointChainNormalizedHamiltonian_conj_eq_normalizedSum A₀ D₁ n
    intro μ hμ
    exact hGapCoreEnlarged μ ((U.hasEigenvalue_iff_of_conj _ _ hconj μ).mp hμ)
  have hGapEnlargedComp : ∀ μ : ℂ, Module.End.HasEigenvalue
      (jointChainCompressedHamiltonian A₀ A₁ n) μ → μ = 0 ∨ (δ₂ : ℂ) ≤ μ :=
    jointChainCompressedHamiltonian_gap_of_normalized A₀ A₁ h₀ h₁ n hδ₁ hGapEnlargedNorm
  have hHsym : (Matrix.toEuclideanLin (chainTranslates 2 (n + 3)
      (jointMixedEndpointParentInteraction A₀ A₁ 0)).hamiltonian).IsSymmetric :=
    (Matrix.isPositive_toEuclideanLin_iff.mpr
      (posSemidef_hamiltonian_chainTranslates
        (posSemidef_jointMixedEndpointParentInteraction A₀ A₁ 0) (n + 3))).isSymmetric
  exact (jointChainIsometry A₀ A₁ h₀ h₁ n).forall_hasEigenvalue_of_intertwines hHsym
    (jointChainIsometry_intertwines_openHamiltonian A₀ A₁ h₀ h₁ n) hGapEnlargedComp
    (jointChainIsometry_inactive_energy_lower_bound A₀ A₁ h₀ h₁ n)

/-- **Uniform open-chain spectral gap at the second endpoint (`γ = 1`) without sector separation.**
Derived from `exists_uniform_jointMixedEndpoint_open_zero_gap` by physical sector exchange.
Source: Garre-Rubio–Lootens–Molnár, arXiv:2203.12563v3, Section 5, lines 1695–1777. -/
theorem exists_uniform_jointMixedEndpoint_open_one_gap
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x))
    (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x))
    (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1)
    (hD₁ : ∀ x, 0 < D₁ x) :
    ∃ W : ℕ, 3 ≤ W ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ N : ℕ, W ≤ N → ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin
          (chainTranslates 2 N (jointMixedEndpointParentInteraction A₀ A₁ 1)).hamiltonian) μ →
        μ = 0 ∨ (δ : ℂ) ≤ μ := by
  obtain ⟨W, hW, δ, hδ, hGap⟩ := exists_uniform_jointMixedEndpoint_open_zero_gap A₁ A₀ h₁ h₀ hD₁
  refine ⟨W, hW, δ, hδ, fun N hWN μ hμ ↦ ?_⟩
  let U := physicalReindexLinearIsometryEquiv (jointMixedEndpointPhysicalSwap d₀ d₁ D₀ D₁) N
  have hlocal : Matrix.toEuclideanLin (jointMixedEndpointParentInteraction A₀ A₁ 1) =
      (physicalReindexLinearIsometryEquiv (jointMixedEndpointPhysicalSwap d₀ d₁ D₀ D₁)
        2).toLinearEquiv.conj
        (Matrix.toEuclideanLin (jointMixedEndpointParentInteraction A₁ A₀ 0)) := by
    simpa only [sub_self] using jointMixedEndpointParentInteraction_eq_conj_reflect_swap A₀ A₁ 1
  have hconj := chainTranslates_physicalReindex_conj (N := N)
    (jointMixedEndpointPhysicalSwap d₀ d₁ D₀ D₁) hlocal
  exact hGap N hWN μ ((U.hasEigenvalue_iff_of_conj _ _ hconj.symm μ).mpr hμ)

/-- **Common uniform open-chain spectral gap at both endpoints (`γ = 0, 1`) without sector
separation.** One strictly positive constant bounds all nonzero eigenvalues of the open-chain
Hamiltonians of `jointMixedEndpointParentInteraction A₀ A₁ γ` at both `γ = 0` and `γ = 1` for all
open chains of length `N ≥ 3`.
Source: Garre-Rubio–Lootens–Molnár, arXiv:2203.12563v3, Section 5, lines 1695–1777. -/
theorem exists_uniform_jointMixedEndpoint_open_endpoints_gap
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x))
    (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x))
    (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x) :
    ∃ W : ℕ, 3 ≤ W ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ γ : ℝ, γ = 0 ∨ γ = 1 → ∀ N : ℕ, W ≤ N →
        ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin
            (chainTranslates 2 N (jointMixedEndpointParentInteraction A₀ A₁ γ)).hamiltonian) μ →
          μ = 0 ∨ (δ : ℂ) ≤ μ := by
  obtain ⟨W₀, hW₀, δ₀, hδ₀, hGap₀⟩ :=
    exists_uniform_jointMixedEndpoint_open_zero_gap A₀ A₁ h₀ h₁ hD₀
  obtain ⟨W₁, hW₁, δ₁, hδ₁, hGap₁⟩ :=
    exists_uniform_jointMixedEndpoint_open_one_gap A₀ A₁ h₀ h₁ hD₁
  refine ⟨max W₀ W₁, hW₀.trans (le_max_left _ _), min δ₀ δ₁, lt_min hδ₀ hδ₁, ?_⟩
  rintro γ (rfl | rfl) N hWN
  · exact ManyBody.forall_hasEigenvalue_mono (min_le_left _ _)
      (hGap₀ N ((le_max_left _ _).trans hWN))
  · exact ManyBody.forall_hasEigenvalue_mono (min_le_right _ _)
      (hGap₁ N ((le_max_right _ _).trans hWN))

end
end MPSTensor.MPOSymmetry
