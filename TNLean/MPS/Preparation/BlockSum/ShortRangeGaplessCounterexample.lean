/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Preparation.BlockSum.ShortRangeHeisenbergGap
public import QICLean.Kraus.PrimitiveFixedPoint
public import TNLean.MPS.Preparation.BlockSum.OneDimensionalBlocks
import TNLean.MPS.ParentHamiltonian.Gap.BlockParentGap
import QICLean.ManyBody.Hamiltonian.LocalTermTranslates
import TNLean.Algebra.InstanceShortcuts
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockSumIntervalSpaces
import TNLean.MPS.ParentHamiltonian.ParentInteraction.CyclicWindowPermutation
import TNLean.MPS.ParentHamiltonian.ParentInteraction.OpenHamiltonian
import TNLean.MPS.ParentHamiltonian.ParentInteraction.Transport
import TNLean.MPS.Preparation.BlockSum.DiagonalPolar

/-!
# Sharpness of the simultaneous-spanning range for canonical parent Hamiltonians

The three-block qubit tensor `shortRangeHeisenbergTensor`, assembled from the normalized
product-state blocks `|0⟩`, `|1⟩`, and `|+⟩` with unit weights, is in CPSV canonical form
and canonical form II with exact simultaneous word-tuple spanning length `S = 2`.

This module establishes the full interaction-range dichotomy and exact sharpness of the
sufficient threshold `R ≥ S + 1` for both periodic and open canonical parent Hamiltonians:

* At range `R = 1`, the local ground space is all of `ℂ²`, so `parentInteraction A 1 = 0`
  and the parent Hamiltonian vanishes identically (vacuously gapped for every `γ > 0`).
* At every range `R ≥ S + 1 = 3`, both periodic and open parent Hamiltonians have a uniform
  positive spectral gap across all chain lengths.
* At the exact boundary `R = S = 2`, the canonical parent interaction is the nonzero singlet
  projection `(I - Swap) / 2`. On one-magnon states, the periodic Hamiltonian acts by the
  normalized cycle Laplacian with Fourier eigenvalue `1 - cos (2π / N) > 0`, and the open
  Hamiltonian acts by the normalized open-path Laplacian with Neumann cosine eigenvalue
  `1 - cos (π / N) > 0`. Self-adjointness places both eigenvectors in the orthogonal
  complement of the entire kernel, ruling out any eventual uniform positive gap in both
  eigenvalue and kernel-complement norm forms.

This refutes the unrestricted range-free gap claim of CPGSV21, arXiv:2011.12127,
Section IV.C, lines 2183--2187, and proves that `R ≥ S + 1` cannot be lowered to `R = S`.
Documented in `docs/paper-gaps/cpgsv21_short_range_parent_gap.tex`.
-/

@[expose] public section

open MPTensor

open scoped ComplexOrder

namespace MPSTensor

/-! ## Canonical-form and primitive-block certificates -/

/-- Each of the three product-state blocks is left-canonical (trace-preserving). -/
theorem shortRangeHeisenbergBlock_isLeftCanonical (j : Fin 3) :
    IsLeftCanonical (shortRangeHeisenbergBlock j) :=
  isLeftCanonical_of_dim_one _ (shortRangeHeisenbergBlock_normalization j)

/-- Each bond-one product-state block has a complementary fixed-point gap at the identity
fixed point `1 : Matrix (Fin 1) (Fin 1) ℂ`, since its transfer map equals the identity
projection on `M₁(ℂ)`. -/
theorem shortRangeHeisenbergBlock_hasComplementaryFixedPointGap (j : Fin 3) :
    Kraus.HasComplementaryFixedPointGap (shortRangeHeisenbergBlock j) 1 where
  norm := shortRangeHeisenbergBlock_isLeftCanonical j
  fixedPoint_ne_zero := one_ne_zero
  fixedPoint_psd := Matrix.PosDef.one.posSemidef
  fixedPoint_is_fixed := by
    rw [transferMap_eq_id_of_dim_one _ (shortRangeHeisenbergBlock_normalization j),
      LinearMap.id_apply]
  complementary_transfer_map_gap := by
    have hzero : Kraus.mapLM (shortRangeHeisenbergBlock j) -
        fixedPointProj (D := 1) (1 : Matrix (Fin 1) (Fin 1) ℂ) (by simp) = 0 := by
      ext X a b
      fin_cases a
      fin_cases b
      have hmap : Kraus.mapLM (shortRangeHeisenbergBlock j) X = X := by
        rw [transferMap_eq_id_of_dim_one _ (shortRangeHeisenbergBlock_normalization j),
          LinearMap.id_apply]
      simp [LinearMap.sub_apply, hmap, fixedPointProj, Matrix.trace]
    rw [hzero]
    change spectralRadius ℂ (0 : Matrix (Fin 1) (Fin 1) ℂ →L[ℂ] Matrix (Fin 1) (Fin 1) ℂ) < 1
    rw [spectralRadius_zero]
    exact zero_lt_one

/-- Literal CPSV canonical-form witness data for `shortRangeHeisenbergTensor`.
Source: CPSV16, arXiv:1606.00608, equation `II_CF1`, lines 237--244. -/
noncomputable def shortRangeHeisenbergTensor_canonicalFormData :
    CanonicalFormData shortRangeHeisenbergTensor :=
  CanonicalFormData.ofBlocks (dim := fun _ : Fin 3 => 1) (fun _ => Nat.one_pos)
    (fun _ => (1 : ℂ)) (fun _ => one_ne_zero) shortRangeHeisenbergBlock
    shortRangeHeisenbergBlock_isNormalTensor

/-- `shortRangeHeisenbergTensor` is in literal CPSV canonical form.
Source: CPSV16, arXiv:1606.00608, Section 2.3, lines 214--245. -/
theorem shortRangeHeisenbergTensor_isCanonicalForm :
    IsCanonicalForm shortRangeHeisenbergTensor :=
  shortRangeHeisenbergTensor_canonicalFormData.isCanonicalForm

/-- All three unit weights of `shortRangeHeisenbergTensor` satisfy the CPSV16 line-246
weight normalization. -/
theorem shortRangeHeisenbergTensor_isWeightNormalized :
    shortRangeHeisenbergTensor_canonicalFormData.IsWeightNormalized where
  weight_norm_le_one := fun _ => by
    change ‖(1 : ℂ)‖ ≤ 1
    simp
  weight_unit_exists := fun _ => ⟨⟨0, by decide⟩, by change ‖(1 : ℂ)‖ = 1; simp⟩

/-- Literal CPSV canonical-form-II witness data for `shortRangeHeisenbergTensor`.
Source: CPSV16, arXiv:1606.00608, Appendix A, lines 1054--1077. -/
noncomputable def shortRangeHeisenbergTensor_canonicalFormIIData :
    CanonicalFormIIData shortRangeHeisenbergTensor where
  toCanonicalFormData := shortRangeHeisenbergTensor_canonicalFormData
  blocks_left_canonical := shortRangeHeisenbergBlock_isLeftCanonical
  blocks_fixed_point := fun j =>
    ⟨1, posDef_isDiag_transferMap_one_of_dim_one _ (shortRangeHeisenbergBlock_normalization j)⟩

/-- `shortRangeHeisenbergTensor` is in literal CPSV canonical form II.
Source: CPSV16, arXiv:1606.00608, Appendix A, lines 1054--1077. -/
theorem shortRangeHeisenbergTensor_isCanonicalFormII :
    IsCanonicalFormII shortRangeHeisenbergTensor :=
  shortRangeHeisenbergTensor_canonicalFormIIData.isCanonicalFormII

/-! ## Range-one triviality, range-two nontriviality, and uniform gaps for `R ≥ 3` -/

/-- At range `R = 1`, the local ground space of `shortRangeHeisenbergTensor` is the full
one-qubit space `ℂ²`, since `|0⟩` and `|1⟩` already appear as individual blocks. -/
theorem groundSpace_shortRangeHeisenbergTensor_one_eq_top :
    groundSpace shortRangeHeisenbergTensor 1 = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun v => ?_
  change (WithLp.linearEquiv 2 ℂ (NSiteSpace (Fin 2) 1)) (WithLp.toLp 2 v) ∈
    groundSpace shortRangeHeisenbergTensor 1
  rw [← mem_map_groundSpace_iff shortRangeHeisenbergTensor 1 (WithLp.toLp 2 v),
    shortRangeHeisenbergTensor,
    map_groundSpace_toTensorFromBlocks_eq_iSup (fun _ => (1 : ℂ))
      shortRangeHeisenbergBlock (fun _ => one_ne_zero),
    ← range_blockGroundSpaceMapES]
  refine ⟨WithLp.toLp 2 (fun ⟨j, _, _⟩ => ![v ![0], v ![1], (0 : ℂ)] j), ?_⟩
  apply PiLp.ext
  intro σ
  have hσ : σ = ![σ 0] := by
    ext i
    fin_cases i
    rfl
  rw [hσ]
  simp only [ContinuousLinearMap.coe_coe, blockGroundSpaceMapES_apply, groundSpaceMap_apply,
    List.ofFn_succ, List.ofFn_zero, Kraus.evalWord_cons, Kraus.evalWord_nil, mul_one,
    Fin.sum_univ_three]
  generalize σ 0 = a
  fin_cases a <;>
    norm_num [shortRangeHeisenbergBlock, Matrix.trace, Matrix.mul_apply]

/-- At range `R = 1`, the canonical parent interaction of `shortRangeHeisenbergTensor`
vanishes identically (`h₁ = 0`). -/
theorem parentInteraction_shortRangeHeisenbergTensor_one_eq_zero :
    parentInteraction shortRangeHeisenbergTensor 1 = 0 := by
  apply LinearMap.ext
  intro v
  have htop : (groundSpace shortRangeHeisenbergTensor 1).map
      (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap = ⊤ := by
    rw [groundSpace_shortRangeHeisenbergTensor_one_eq_top, Submodule.map_top,
      LinearEquiv.range]
  change (WithLp.linearEquiv 2 ℂ _)
    (((groundSpace shortRangeHeisenbergTensor 1).map
      (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap)ᗮ.starProjection
      ((WithLp.linearEquiv 2 ℂ _).symm v)) = 0
  rw [htop, Submodule.top_orthogonal_eq_bot]
  simp

/-- At range `R = 1`, the periodic parent Hamiltonian of `shortRangeHeisenbergTensor` is zero
on every ring. -/
theorem hamiltonian_parentRingInteraction_shortRangeHeisenbergTensor_one_eq_zero
    (N : ℕ) [NeZero N] :
    (parentRingInteraction shortRangeHeisenbergTensor 1 N).hamiltonian = 0 := by
  simp [parentRingInteraction, parentInteraction_shortRangeHeisenbergTensor_one_eq_zero,
    ManyBody.LocalInteraction.hamiltonian, ManyBody.Interaction.translationInvariant,
    ManyBody.placeAlong_zero]

/-- At range `R = 1`, the open-chain parent Hamiltonian of `shortRangeHeisenbergTensor` is
zero on every chain. -/
theorem hamiltonian_parentChainInteraction_shortRangeHeisenbergTensor_one_eq_zero (N : ℕ) :
    (parentChainInteraction shortRangeHeisenbergTensor 1 N).hamiltonian = 0 := by
  simp [parentChainInteraction, parentInteraction_shortRangeHeisenbergTensor_one_eq_zero,
    ManyBody.LocalInteraction.hamiltonian, ManyBody.Interaction.chainTranslates,
    ManyBody.placeAlong_zero]

/-- At range `R = 1`, `shortRangeHeisenbergTensor` is vacuously uniformly gapped for every
positive constant `γ` because its periodic parent Hamiltonian is identically zero. -/
theorem shortRangeHeisenbergTensor_one_vacuous_uniform_gap (γ : ℝ) :
    ∀ (N : ℕ) [NeZero N], ∀ z : ℂ, Module.End.HasEigenvalue
      (Matrix.toEuclideanLin
        (parentRingInteraction shortRangeHeisenbergTensor 1 N).hamiltonian) z →
      z = 0 ∨ (γ : ℂ) ≤ z := by
  intro N _ z hz
  rw [hamiltonian_parentRingInteraction_shortRangeHeisenbergTensor_one_eq_zero, map_zero] at hz
  obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
  have hzv : z • v = 0 := hv.apply_eq_smul.symm.trans (LinearMap.zero_apply v)
  exact Or.inl ((smul_eq_zero.mp hzv).resolve_right hv.2)

/-- At range `R = 2`, the canonical parent interaction of `shortRangeHeisenbergTensor` is
nonzero: it maps `|01⟩` to `(|01⟩ - |10⟩) / 2`. -/
theorem parentInteraction_shortRangeHeisenbergTensor_two_ne_zero :
    parentInteraction shortRangeHeisenbergTensor 2 ≠ 0 := by
  intro hzero
  let f01 : Cfg 2 2 → ℂ := Pi.single (![0, 1] : Cfg 2 2) 1
  let e01 : EuclideanSpace ℂ (Cfg 2 2) := WithLp.toLp 2 f01
  have h1 := toEuclideanLin_toMatrix'_parentInteraction_shortRangeHeisenbergTensor_two_apply
    e01 ![0, 1]
  rw [hzero, map_zero, map_zero, LinearMap.zero_apply] at h1
  have hrev : (![0, 1] : Cfg 2 2) ∘ Fin.rev = ![1, 0] := by
    funext i
    fin_cases i <;> rfl
  have hne : (![1, 0] : Cfg 2 2) ≠ ![0, 1] := by decide
  change (0 : ℂ) = (f01 ![0, 1] - f01 ((![0, 1] : Cfg 2 2) ∘ Fin.rev)) / 2 at h1
  rw [hrev] at h1
  simp only [f01, Pi.single_eq_same, Pi.single_eq_of_ne hne] at h1
  norm_num at h1

/-- At every range `R ≥ S + 1 = 3`, the periodic parent Hamiltonian of
`shortRangeHeisenbergTensor` has a uniform positive spectral gap across all chain lengths.
Source: CPGSV21, arXiv:2011.12127, Section IV.C, lines 2114--2129 and 2183--2187. -/
theorem exists_hamiltonian_parentRingInteraction_shortRangeHeisenbergTensor_uniform_gap
    {R : ℕ} (hR : 3 ≤ R) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (N : ℕ) [NeZero N], ∀ z : ℂ, Module.End.HasEigenvalue
      (Matrix.toEuclideanLin
        (parentRingInteraction shortRangeHeisenbergTensor R N).hamiltonian) z →
      z = 0 ∨ (γ : ℂ) ≤ z :=
  exists_hamiltonian_parentRingInteraction_toTensorFromBlocks_gap_of_wordTupleSpanTop
    (fun _ => (1 : ℂ)) shortRangeHeisenbergBlock (fun _ => one_ne_zero)
    (S := 2) (by decide) wordTupleSpanTop_shortRangeHeisenbergBlock_two hR

/-- At every range `R ≥ S + 1 = 3`, the open-chain parent Hamiltonian of
`shortRangeHeisenbergTensor` has a uniform positive spectral gap across all chain lengths
`N ≥ R`.
Source: Nachtergaele, arXiv:cond-mat/9410110, Theorem 1.2 and Section 6;
CPGSV21, arXiv:2011.12127, Section IV.C, lines 2114--2129. -/
theorem exists_hamiltonian_parentChainInteraction_shortRangeHeisenbergTensor_uniform_gap
    {R : ℕ} (hR : 3 ≤ R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, R ≤ N → ∀ z : ℂ, Module.End.HasEigenvalue
      (Matrix.toEuclideanLin
        (parentChainInteraction shortRangeHeisenbergTensor R N).hamiltonian) z →
      z = 0 ∨ (δ : ℂ) ≤ z :=
  exists_hamiltonian_parentChainInteraction_toTensorFromBlocks_gap_of_wordTupleSpanTop
    (fun _ => (1 : ℂ)) shortRangeHeisenbergBlock (fun _ => one_ne_zero)
    (S := 2) (by decide) wordTupleSpanTop_shortRangeHeisenbergBlock_two hR

/-! ## Periodic one-magnon cycle Laplacian and kernel-complement gaplessness at `R = 2` -/

/-- On the entire one-magnon sector, the range-two periodic parent Hamiltonian of
`shortRangeHeisenbergTensor` acts by the normalized cycle Laplacian `ZMod.cycleLaplacian`. -/
theorem toEuclideanLin_hamiltonian_parentRingInteraction_shortRangeHeisenbergTensor_oneMagnon
    {N : ℕ} (hN : 2 ≤ N) (f : ZMod N → ℂ) :
    haveI : NeZero N := ⟨by omega⟩;
    Matrix.toEuclideanLin (parentRingInteraction shortRangeHeisenbergTensor 2 N).hamiltonian
        (WithLp.toLp 2 (SpinChain.oneMagnon (f ∘ ZMod.finEquiv N))) =
      WithLp.toLp 2 (SpinChain.oneMagnon (ZMod.cycleLaplacian f ∘ ZMod.finEquiv N)) := by
  have : NeZero N := ⟨by omega⟩
  apply PiLp.ext
  intro σ
  rw [toEuclideanLin_hamiltonian_parentRingInteraction_apply_of_singlet_parentInteraction
    shortRangeHeisenbergTensor
    toEuclideanLin_toMatrix'_parentInteraction_shortRangeHeisenbergTensor_two_apply hN]
  change (∑ i : Fin N,
    (SpinChain.oneMagnon (f ∘ ZMod.finEquiv N) σ -
      SpinChain.oneMagnon (f ∘ ZMod.finEquiv N)
        (σ ∘ Equiv.swap i (cyclicForwardSite i 1)))) / 2 =
    SpinChain.oneMagnon (ZMod.cycleLaplacian f ∘ ZMod.finEquiv N) σ
  simp_rw [← cyclicSuccessorEquiv_apply]
  rw [SpinChain.oneMagnon_edge_sum (cyclicSuccessorEquiv N) (cyclicSuccessorEquiv_ne hN)]
  congr 1
  funext j
  simp only [Function.comp_apply, ZMod.cycleLaplacian, finEquiv_cyclicSuccessorEquiv,
    finEquiv_cyclicSuccessorEquiv_symm]

/-- By self-adjointness and positivity of `1 - cos (2π / N)`, the periodic Fourier one-magnon
eigenvector is orthogonal to the entire kernel of the range-two periodic parent Hamiltonian. -/
theorem shortRangeHeisenbergMagnon_mem_orthogonal_ker {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    shortRangeHeisenbergMagnon N ∈
      (LinearMap.ker (Matrix.toEuclideanLin
        (parentRingInteraction shortRangeHeisenbergTensor 2 N).hamiltonian))ᗮ := by
  have : NeZero N := ⟨by omega⟩
  rw [Submodule.mem_orthogonal]
  intro w hw
  have h := (Matrix.isPositive_toEuclideanLin_iff.mpr
    (posSemidef_hamiltonian_parentRingInteraction shortRangeHeisenbergTensor 2 N)).isSymmetric w
    (shortRangeHeisenbergMagnon N)
  rw [LinearMap.mem_ker.mp hw, inner_zero_left,
    toEuclideanLin_hamiltonian_parentRingInteraction_shortRangeHeisenbergMagnon hN,
    inner_smul_right] at h
  exact (mul_eq_zero.mp h.symm).resolve_left
    (Complex.ofReal_ne_zero.mpr (ZMod.cycleFourierGap_pos hN).ne')

/-- The range-two periodic parent Hamiltonian of `shortRangeHeisenbergTensor` has no
eventual uniform positive lower norm bound on the orthogonal complement of its kernel. -/
theorem not_exists_uniform_norm_gap_parentRingInteraction_shortRangeHeisenbergTensor_two :
    ¬ ∃ γ : ℝ, 0 < γ ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
      ∀ v ∈ (LinearMap.ker (Matrix.toEuclideanLin
          (parentRingInteraction shortRangeHeisenbergTensor 2 N).hamiltonian))ᗮ,
        γ * ‖v‖ ≤ ‖Matrix.toEuclideanLin
          (parentRingInteraction shortRangeHeisenbergTensor 2 N).hamiltonian v‖ := by
  rintro ⟨γ, hγ, N₀, hgap⟩
  obtain ⟨N, hN₀, hN, hη, hsmall⟩ := ZMod.exists_large_cycleFourierGap_pos_lt hγ N₀
  have : NeZero N := ⟨by omega⟩
  have hv := hgap N hN₀ (shortRangeHeisenbergMagnon N)
    (shortRangeHeisenbergMagnon_mem_orthogonal_ker hN)
  rw [toEuclideanLin_hamiltonian_parentRingInteraction_shortRangeHeisenbergMagnon hN,
    norm_smul, Complex.norm_real, Real.norm_of_nonneg hη.le] at hv
  have hnorm : 0 < ‖shortRangeHeisenbergMagnon N‖ :=
    norm_pos_iff.mpr (shortRangeHeisenbergMagnon_ne_zero N)
  exact (not_le_of_gt hsmall) (le_of_mul_le_mul_right hv hnorm)

/-! ## Open-chain Neumann cosine mode and gaplessness at `R = 2` -/

/-- A singlet parent interaction acts at each open-chain bond `i` by one half of the identity
minus the transposition of adjacent sites `i` and `i + 1`. -/
theorem toEuclideanLin_parentChainInteraction_term_apply_of_singlet_parentInteraction
    {D N : ℕ} (A : MPSTensor 2 D)
    (hA : ∀ (v : EuclideanSpace ℂ (Cfg 2 2)) (σ : Cfg 2 2),
      Matrix.toEuclideanLin (LinearMap.toMatrix' (parentInteraction A 2)) v σ =
        (v σ - v (σ ∘ Fin.rev)) / 2)
    (hN : 2 ≤ N) (i : Fin (N + 1 - 2)) (v : EuclideanSpace ℂ (Cfg 2 N)) (σ : Cfg 2 N) :
    Matrix.toEuclideanLin ((parentChainInteraction A 2 N).term i) v σ =
      (v σ - v (σ ∘ Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩)) / 2 := by
  let : NeZero N := ⟨by omega⟩
  rw [ManyBody.Interaction.chainTranslates_term_eq_translationInvariant_term _ (by omega : 0 < 2),
    toEuclideanLin_parentRingInteraction_term_apply_of_singlet_parentInteraction A hA hN,
    show cyclicForwardSite (⟨i.val, by omega⟩ : Fin N) 1 = ⟨i.val + 1, by omega⟩ from
      Fin.ext (by simp only [cyclicForwardSite]; exact Nat.mod_eq_of_lt (by omega))]

/-- The normalized open-path nearest-neighbour Laplacian on `Fin N`. -/
noncomputable def openPathLaplacian (N : ℕ) (f : Fin N → ℂ) (j : Fin N) : ℂ :=
  ((if h : j.val + 1 < N then f j - f ⟨j.val + 1, h⟩ else 0) +
   (if h : 0 < j.val then f j - f ⟨j.val - 1, by omega⟩ else 0)) / 2

private theorem sum_open_bond_sub_swap {N : ℕ} (hN : 2 ≤ N) (f : Fin N → ℂ) (j : Fin N) :
    (∑ i : Fin (N + 1 - 2),
        (f j - f (Equiv.swap (⟨i.val, by omega⟩ : Fin N) ⟨i.val + 1, by omega⟩ j))) / 2 =
      openPathLaplacian N f j := by
  have hi0 (i : Fin (N + 1 - 2)) : i.val < N := by omega
  have hi1 (i : Fin (N + 1 - 2)) : i.val + 1 < N := by omega
  have hsum :
      (∑ i : Fin (N + 1 - 2),
          (f j - f (Equiv.swap (⟨i.val, by omega⟩ : Fin N) ⟨i.val + 1, by omega⟩ j))) =
        (∑ i : Fin (N + 1 - 2),
          if i.val = j.val then f j - f ⟨i.val + 1, hi1 i⟩ else 0) +
        (∑ i : Fin (N + 1 - 2),
          if i.val + 1 = j.val then f j - f ⟨i.val, hi0 i⟩ else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    let a : Fin N := ⟨i.val, hi0 i⟩
    let b : Fin N := ⟨i.val + 1, hi1 i⟩
    change f j - f (Equiv.swap a b j) =
      (if i.val = j.val then f j - f b else 0) + (if i.val + 1 = j.val then f j - f a else 0)
    by_cases h1 : i.val = j.val
    · have h2 : i.val + 1 ≠ j.val := by omega
      have hsw : Equiv.swap a b j = b := by
        rw [show j = a from Fin.ext h1.symm, Equiv.swap_apply_left]
      rw [ite_eq_left h1, ite_eq_right h2, add_zero, hsw]
    · by_cases h2 : i.val + 1 = j.val
      · have hsw : Equiv.swap a b j = a := by
          rw [show j = b from Fin.ext h2.symm, Equiv.swap_apply_right]
        rw [ite_eq_right h1, ite_eq_left h2, zero_add, hsw]
      · have hne1 : j ≠ a := fun h => h1 (congrArg Fin.val h).symm
        have hne2 : j ≠ b := fun h => h2 (congrArg Fin.val h).symm
        rw [ite_eq_right h1, ite_eq_right h2, add_zero, Equiv.swap_apply_of_ne_of_ne hne1 hne2,
          sub_self]
  rw [hsum]
  unfold openPathLaplacian
  congr 1
  congr 1
  · by_cases hj : j.val + 1 < N
    · rw [dite_eq_left hj, Finset.sum_eq_single (⟨j.val, by omega⟩ : Fin (N + 1 - 2))]
      · simp
      · intro i _ hne; exact ite_eq_right fun h => hne (Fin.ext h)
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dite_eq_right hj]
      refine Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)
  · by_cases hj : 0 < j.val
    · rw [dite_eq_left hj, Finset.sum_eq_single (⟨j.val - 1, by omega⟩ : Fin (N + 1 - 2))]
      · simp [show j.val - 1 + 1 = j.val by omega]
      · intro i _ hne; exact ite_eq_right fun h => hne (Fin.ext (show i.val = j.val - 1 by omega))
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dite_eq_right hj]
      refine Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)

/-- On the one-magnon sector, the range-two open-chain parent Hamiltonian of
`shortRangeHeisenbergTensor` acts by the normalized open-path Laplacian. -/
theorem toEuclideanLin_hamiltonian_parentChainInteraction_shortRangeHeisenbergTensor_oneMagnon
    {N : ℕ} (hN : 2 ≤ N) (f : Fin N → ℂ) :
    Matrix.toEuclideanLin (parentChainInteraction shortRangeHeisenbergTensor 2 N).hamiltonian
        (WithLp.toLp 2 (SpinChain.oneMagnon f)) =
      WithLp.toLp 2 (SpinChain.oneMagnon (openPathLaplacian N f)) := by
  rw [ManyBody.LocalInteraction.hamiltonian, map_sum]
  apply PiLp.ext
  intro σ
  simp only [LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
    toEuclideanLin_parentChainInteraction_term_apply_of_singlet_parentInteraction
      shortRangeHeisenbergTensor
      toEuclideanLin_toMatrix'_parentInteraction_shortRangeHeisenbergTensor_two_apply hN,
    ← Finset.sum_div]
  change (∑ i : Fin (N + 1 - 2), (SpinChain.oneMagnon f σ -
    SpinChain.oneMagnon f (σ ∘ Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩))) / 2 =
    SpinChain.oneMagnon (openPathLaplacian N f) σ
  simp_rw [SpinChain.oneMagnon_comp_swap]
  by_cases hσ : ∃ j : Fin N, σ = SpinChain.singleDown j
  · obtain ⟨j, rfl⟩ := hσ
    simp only [SpinChain.oneMagnon_singleDown, Function.comp_apply]
    exact sum_open_bond_sub_swap hN f j
  · have hnot : ∀ j : Fin N, σ ≠ SpinChain.singleDown j := by simpa using hσ
    simp only [SpinChain.oneMagnon_eq_zero_of_not_singleDown _ hnot, sub_self,
      Finset.sum_const_zero, zero_div]

/-- The first nonconstant Neumann cosine eigenvalue `1 - cos (π / N)` of the normalized
open-path Laplacian. -/
noncomputable def openCosineGap (N : ℕ) : ℝ :=
  1 - Real.cos (Real.pi / N)

/-- The open-chain Neumann eigenvalue `1 - cos (π / N)` is strictly positive for `N ≥ 2`. -/
theorem openCosineGap_pos {N : ℕ} (hN : 2 ≤ N) : 0 < openCosineGap N := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_two hN'
  have hθle : Real.pi / N ≤ Real.pi :=
    div_le_self Real.pi_pos.le (by linarith only [hN'])
  have hθpos : 0 < Real.pi / N := div_pos Real.pi_pos hNpos
  simpa only [openCosineGap, Real.cos_zero] using
    sub_pos.mpr (Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) le_rfl hθle hθpos)

/-- The open-chain Neumann eigenvalue `1 - cos (π / N)` tends to zero as `N → ∞`. -/
theorem tendsto_openCosineGap_zero :
    Filter.Tendsto openCosineGap Filter.atTop (nhds 0) := by
  change Filter.Tendsto (fun N : ℕ => 1 - Real.cos (Real.pi / N)) Filter.atTop (nhds 0)
  have hθ : Filter.Tendsto (fun N : ℕ => Real.pi / (N : ℝ)) Filter.atTop (nhds 0) :=
    Filter.Tendsto.div_atTop tendsto_const_nhds tendsto_natCast_atTop_atTop
  simpa only [Function.comp_def, Real.cos_zero, sub_self] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub ((Real.continuous_cos.tendsto 0).comp hθ)

/-- Arbitrarily long open chains have a positive Neumann eigenvalue below any prescribed
positive number. -/
theorem exists_large_openCosineGap_pos_lt {δ : ℝ} (hδ : 0 < δ) (M : ℕ) :
    ∃ N : ℕ, M ≤ N ∧ 2 ≤ N ∧ 0 < openCosineGap N ∧ openCosineGap N < δ := by
  have hlt : ∀ᶠ N in Filter.atTop, openCosineGap N < δ :=
    tendsto_openCosineGap_zero.eventually (gt_mem_nhds hδ)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 hlt
  have htwo : 2 ≤ max (max M 2) N₀ := (le_max_right M 2).trans (le_max_left _ _)
  exact ⟨max (max M 2) N₀, (le_max_left M 2).trans (le_max_left _ _),
    htwo, openCosineGap_pos htwo, hN₀ _ (le_max_right _ _)⟩

/-- The first Neumann cosine one-magnon vector on an open chain of `N` sites, with site
amplitudes `cos (π (2j + 1) / (2N))`. -/
noncomputable def shortRangeHeisenbergOpenMagnon (N : ℕ) : EuclideanSpace ℂ (Cfg 2 N) :=
  WithLp.toLp 2 (SpinChain.oneMagnon fun j : Fin N =>
    (Real.cos (Real.pi * (2 * (j : ℝ) + 1) / (2 * N)) : ℂ))

/-- The open-chain Neumann cosine one-magnon vector is nonzero for `N ≥ 2`, since its
amplitude at site `0` is `cos (π / (2N)) > 0`. -/
theorem shortRangeHeisenbergOpenMagnon_ne_zero {N : ℕ} (hN : 2 ≤ N) :
    shortRangeHeisenbergOpenMagnon N ≠ 0 := by
  intro h
  have hz := congrArg (fun v : EuclideanSpace ℂ (Cfg 2 N) =>
    v (SpinChain.singleDown ⟨0, by omega⟩)) h
  change SpinChain.oneMagnon
    (fun j : Fin N => (Real.cos (Real.pi * (2 * (j : ℝ) + 1) / (2 * N)) : ℂ))
    (SpinChain.singleDown ⟨0, by omega⟩) = 0 at hz
  rw [SpinChain.oneMagnon_singleDown] at hz
  have hreal : Real.cos (Real.pi / (2 * (N : ℝ))) = 0 := by
    have h0 := Complex.ofReal_eq_zero.mp hz
    simpa using h0
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_two hN'
  have hpos : 0 < Real.cos (Real.pi / (2 * (N : ℝ))) :=
    Real.cos_pos_of_mem_Ioo
      ⟨(neg_neg_of_pos Real.pi_div_two_pos).trans
          (div_pos Real.pi_pos (mul_pos zero_lt_two hNpos)),
        div_lt_div_of_pos_left Real.pi_pos zero_lt_two (by linarith only [hN'])⟩
  exact hpos.ne' hreal

/-- On an open chain of at least two sites, the Neumann cosine one-magnon vector is an exact
eigenvector of the range-two open-chain parent Hamiltonian of `shortRangeHeisenbergTensor`,
with eigenvalue `1 - cos (π / N)`.
Source: Koma--Nachtergaele, arXiv:cond-mat/9512120, Lemma 4, equation (3.13). -/
theorem toEuclideanLin_hamiltonian_parentChainInteraction_shortRangeHeisenbergOpenMagnon
    {N : ℕ} (hN : 2 ≤ N) :
    Matrix.toEuclideanLin (parentChainInteraction shortRangeHeisenbergTensor 2 N).hamiltonian
        (shortRangeHeisenbergOpenMagnon N) =
      (openCosineGap N : ℂ) • shortRangeHeisenbergOpenMagnon N := by
  rw [shortRangeHeisenbergOpenMagnon,
    toEuclideanLin_hamiltonian_parentChainInteraction_shortRangeHeisenbergTensor_oneMagnon hN]
  apply PiLp.ext
  intro σ
  change SpinChain.oneMagnon (openPathLaplacian N _) σ =
    (openCosineGap N : ℂ) * SpinChain.oneMagnon _ σ
  rw [← SpinChain.oneMagnon_smul]
  congr 1
  funext j
  have hNpos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let θ : ℝ := Real.pi / N
  let φ : ℝ := Real.pi * (2 * (j : ℝ) + 1) / (2 * N)
  have htrig : ((Real.cos φ - Real.cos (φ + θ)) + (Real.cos φ - Real.cos (φ - θ))) / 2 =
      openCosineGap N * Real.cos φ := by
    rw [openCosineGap, Real.cos_add, Real.cos_sub]
    ring
  have hnext (h : j.val + 1 < N) :
      Real.pi * (2 * ((⟨j.val + 1, h⟩ : Fin N) : ℝ) + 1) / (2 * N) = φ + θ := by
    dsimp [φ, θ]; push_cast; field_simp; ring
  have hprev (h : 0 < j.val) :
      Real.pi * (2 * ((⟨j.val - 1, by omega⟩ : Fin N) : ℝ) + 1) / (2 * N) = φ - θ := by
    have hcast : ((j.val - 1 : ℕ) : ℝ) = (j.val : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ j.val), Nat.cast_one]
    dsimp [φ, θ]; simp only [hcast]; field_simp; ring
  have hstep :
      ((if h : j.val + 1 < N then
          Real.cos φ -
            Real.cos (Real.pi * (2 * ((⟨j.val + 1, h⟩ : Fin N) : ℝ) + 1) / (2 * N))
        else 0) +
       (if h : 0 < j.val then
          Real.cos φ -
            Real.cos (Real.pi * (2 * ((⟨j.val - 1, by omega⟩ : Fin N) : ℝ) + 1) / (2 * N))
        else 0)) / 2 = openCosineGap N * Real.cos φ := by
    by_cases h1 : j.val + 1 < N
    · by_cases h2 : 0 < j.val
      · rw [dite_eq_left h1, dite_eq_left h2, hnext h1, hprev h2]; exact htrig
      · have hj0 : j.val = 0 := by omega
        have hsym : Real.cos (φ - θ) = Real.cos φ := by
          have : φ - θ = -φ := by dsimp [φ, θ]; rw [hj0]; push_cast; field_simp; ring
          rw [this, Real.cos_neg]
        rw [dite_eq_left h1, dite_eq_right h2, hnext h1]
        calc
          (Real.cos φ - Real.cos (φ + θ) + 0) / 2 =
              ((Real.cos φ - Real.cos (φ + θ)) + (Real.cos φ - Real.cos (φ - θ))) / 2 := by
            rw [hsym]; ring
          _ = openCosineGap N * Real.cos φ := htrig
    · have h2 : 0 < j.val := by omega
      have hjN : (j.val : ℝ) = (N : ℝ) - 1 := by
        have : j.val = N - 1 := by omega
        rw [this, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      have hsym : Real.cos (φ + θ) = Real.cos φ := by
        have : φ + θ = 2 * Real.pi - φ := by dsimp [φ, θ]; rw [hjN]; field_simp; ring
        rw [this, Real.cos_two_pi_sub]
      rw [dite_eq_right h1, dite_eq_left h2, hprev h2]
      calc
        (0 + (Real.cos φ - Real.cos (φ - θ))) / 2 =
            ((Real.cos φ - Real.cos (φ + θ)) + (Real.cos φ - Real.cos (φ - θ))) / 2 := by
          rw [hsym]; ring
        _ = openCosineGap N * Real.cos φ := htrig
  have hcastC := congrArg (fun r : ℝ => (r : ℂ)) hstep
  simp only [openPathLaplacian]
  convert hcastC using 1
  · by_cases h1 : j.val + 1 < N <;> by_cases h2 : 0 < j.val <;>
      simp only [h1, ↓reduceDIte, Complex.ofReal_cos, Complex.ofReal_div, Complex.ofReal_mul,
        Complex.ofReal_add, Complex.ofReal_ofNat, Complex.ofReal_natCast, Complex.ofReal_one,
        Nat.cast_add, Nat.cast_one, h2, Nat.cast_pred, Complex.ofReal_sub, φ, add_zero, zero_add,
        zero_div, Complex.ofReal_zero]
  · exact (Complex.ofReal_mul _ _).symm

/-- By self-adjointness and positivity of `1 - cos (π / N)`, the open-chain Neumann cosine
one-magnon eigenvector is orthogonal to the entire kernel of the range-two open-chain parent
Hamiltonian. -/
theorem shortRangeHeisenbergOpenMagnon_mem_orthogonal_ker {N : ℕ} (hN : 2 ≤ N) :
    shortRangeHeisenbergOpenMagnon N ∈
      (LinearMap.ker (Matrix.toEuclideanLin
        (parentChainInteraction shortRangeHeisenbergTensor 2 N).hamiltonian))ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro w hw
  have h := (Matrix.isPositive_toEuclideanLin_iff.mpr
    (posSemidef_hamiltonian_parentChainInteraction shortRangeHeisenbergTensor 2 N)).isSymmetric w
    (shortRangeHeisenbergOpenMagnon N)
  rw [LinearMap.mem_ker.mp hw, inner_zero_left,
    toEuclideanLin_hamiltonian_parentChainInteraction_shortRangeHeisenbergOpenMagnon hN,
    inner_smul_right] at h
  exact (mul_eq_zero.mp h.symm).resolve_left
    (Complex.ofReal_ne_zero.mpr (openCosineGap_pos hN).ne')

/-- The range-two open-chain parent Hamiltonian of `shortRangeHeisenbergTensor` has no
positive spectral gap uniform over all sufficiently long chains. -/
theorem not_exists_eventual_uniform_gap_parentChainInteraction_shortRangeHeisenbergTensor_two :
    ¬ ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toEuclideanLin
          (parentChainInteraction shortRangeHeisenbergTensor 2 N).hamiltonian) μ →
        μ = 0 ∨ (δ : ℂ) ≤ μ := by
  rintro ⟨δ, hδ, N₀, hgap⟩
  obtain ⟨N, hN₀, hN, hη, hsmall⟩ := exists_large_openCosineGap_pos_lt hδ N₀
  have hev : Module.End.HasEigenvalue
      (Matrix.toEuclideanLin
        (parentChainInteraction shortRangeHeisenbergTensor 2 N).hamiltonian)
      (openCosineGap N : ℂ) :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr
      (toEuclideanLin_hamiltonian_parentChainInteraction_shortRangeHeisenbergOpenMagnon hN),
      shortRangeHeisenbergOpenMagnon_ne_zero hN⟩
  rcases hgap N hN₀ _ hev with h0 | hle
  · exact hη.ne' (by exact_mod_cast h0)
  · exact (not_le_of_gt hsmall) (by exact_mod_cast hle)

/-- The range-two open-chain parent Hamiltonian of `shortRangeHeisenbergTensor` has no
eventual uniform positive lower norm bound on the orthogonal complement of its kernel. -/
theorem not_exists_uniform_norm_gap_parentChainInteraction_shortRangeHeisenbergTensor_two :
    ¬ ∃ γ : ℝ, 0 < γ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ v ∈ (LinearMap.ker (Matrix.toEuclideanLin
          (parentChainInteraction shortRangeHeisenbergTensor 2 N).hamiltonian))ᗮ,
        γ * ‖v‖ ≤ ‖Matrix.toEuclideanLin
          (parentChainInteraction shortRangeHeisenbergTensor 2 N).hamiltonian v‖ := by
  rintro ⟨γ, hγ, N₀, hgap⟩
  obtain ⟨N, hN₀, hN, hη, hsmall⟩ := exists_large_openCosineGap_pos_lt hγ N₀
  have hv := hgap N hN₀ (shortRangeHeisenbergOpenMagnon N)
    (shortRangeHeisenbergOpenMagnon_mem_orthogonal_ker hN)
  rw [toEuclideanLin_hamiltonian_parentChainInteraction_shortRangeHeisenbergOpenMagnon hN,
    norm_smul, Complex.norm_real, Real.norm_of_nonneg hη.le] at hv
  have hnorm : 0 < ‖shortRangeHeisenbergOpenMagnon N‖ :=
    norm_pos_iff.mpr (shortRangeHeisenbergOpenMagnon_ne_zero hN)
  exact (not_le_of_gt hsmall) (le_of_mul_le_mul_right hv hnorm)

/-! ## Sharpness of `R ≥ S + 1` and refutation of the range-free gap claim -/

/-- **Exact sharpness of `R ≥ S + 1` at `S = 2`:** there exists a three-block qubit MPS
tensor `A = ⊕ⱼ Bⱼ` in CPSV canonical form and canonical form II, whose blocks are normal,
left-canonical, primitive, and pairwise gauge-phase inequivalent, with exact simultaneous
word-tuple spanning length `S = 2`, such that:
1. `parentInteraction A 1 = 0` and `parentInteraction A 2 ≠ 0`;
2. every range `R ≥ S + 1 = 3` gives uniform positive periodic and open parent-Hamiltonian
   gaps across all chain lengths;
3. at `R = S = 2`, neither the periodic nor the open parent Hamiltonian has an eventual
   uniform positive gap.

Source: refutes the range-free gap claim of CPGSV21, arXiv:2011.12127, Section IV.C,
lines 2183--2187, and proves sharpness of lines 2114--2129. -/
theorem exists_canonicalForm_wordTupleSpanTop_sharp_parentGap :
    ∃ (blocks : (j : Fin 3) → MPSTensor 2 1) (S : ℕ),
      let A : MPSTensor 2 (∑ _j : Fin 3, 1) := toTensorFromBlocks (fun _ => (1 : ℂ)) blocks
      S = 2 ∧
      IsCanonicalForm A ∧
      IsCanonicalFormII A ∧
      (∀ j, IsNormalTensor (blocks j) ∧ IsLeftCanonical (blocks j) ∧
        Kraus.HasComplementaryFixedPointGap (blocks j) 1) ∧
      BlocksNotGaugePhaseEquiv blocks ∧
      ¬ WordTupleSpanTop blocks 1 ∧
      WordTupleSpanTop blocks S ∧
      parentInteraction A 1 = 0 ∧
      parentInteraction A S ≠ 0 ∧
      (∀ R, S + 1 ≤ R →
        (∃ γ : ℝ, 0 < γ ∧ ∀ (N : ℕ) [NeZero N], ∀ z : ℂ, Module.End.HasEigenvalue
          (Matrix.toEuclideanLin (parentRingInteraction A R N).hamiltonian) z →
          z = 0 ∨ (γ : ℂ) ≤ z) ∧
        (∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, R ≤ N → ∀ z : ℂ, Module.End.HasEigenvalue
          (Matrix.toEuclideanLin (parentChainInteraction A R N).hamiltonian) z →
          z = 0 ∨ (δ : ℂ) ≤ z)) ∧
      (¬ ∃ γ : ℝ, 0 < γ ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
        ∀ z : ℂ, Module.End.HasEigenvalue
          (Matrix.toEuclideanLin (parentRingInteraction A S N).hamiltonian) z →
          z = 0 ∨ (γ : ℂ) ≤ z) ∧
      (¬ ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∀ z : ℂ, Module.End.HasEigenvalue
          (Matrix.toEuclideanLin (parentChainInteraction A S N).hamiltonian) z →
          z = 0 ∨ (δ : ℂ) ≤ z) := by
  refine ⟨shortRangeHeisenbergBlock, 2, rfl,
    shortRangeHeisenbergTensor_isCanonicalForm,
    shortRangeHeisenbergTensor_isCanonicalFormII,
    fun j => ⟨shortRangeHeisenbergBlock_isNormalTensor j,
      shortRangeHeisenbergBlock_isLeftCanonical j,
      shortRangeHeisenbergBlock_hasComplementaryFixedPointGap j⟩,
    shortRangeHeisenbergBlock_blocksNotGaugePhaseEquiv,
    not_wordTupleSpanTop_shortRangeHeisenbergBlock_one,
    wordTupleSpanTop_shortRangeHeisenbergBlock_two,
    parentInteraction_shortRangeHeisenbergTensor_one_eq_zero,
    parentInteraction_shortRangeHeisenbergTensor_two_ne_zero,
    fun R hR =>
      ⟨exists_hamiltonian_parentRingInteraction_shortRangeHeisenbergTensor_uniform_gap hR,
       exists_hamiltonian_parentChainInteraction_shortRangeHeisenbergTensor_uniform_gap hR⟩,
    not_exists_eventual_uniform_gap_shortRangeHeisenbergTensor_two,
    not_exists_eventual_uniform_gap_parentChainInteraction_shortRangeHeisenbergTensor_two⟩

/-- **Refutation of the range-free canonical periodic parent-Hamiltonian gap claim:**
there is no general theorem asserting that every canonical-form MPS tensor with a nonzero
positive-range parent interaction has a uniform positive periodic spectral gap.
Source: CPGSV21, arXiv:2011.12127, Section IV.C, lines 2183--2187. -/
theorem not_forall_canonicalForm_parentRingInteraction_uniform_gap :
    ¬ ∀ (d D R : ℕ) [NeZero D] (A : MPSTensor d D),
      IsCanonicalForm A → 0 < R → parentInteraction A R ≠ 0 →
      ∃ γ : ℝ, 0 < γ ∧ ∀ (N : ℕ) [NeZero N], ∀ z : ℂ, Module.End.HasEigenvalue
        (Matrix.toEuclideanLin (parentRingInteraction A R N).hamiltonian) z →
        z = 0 ∨ (γ : ℂ) ≤ z := by
  intro hall
  have : NeZero (∑ _j : Fin 3, 1) := ⟨by decide⟩
  obtain ⟨γ, hγ, hgap⟩ := hall 2 (∑ _j : Fin 3, 1) 2 shortRangeHeisenbergTensor
    shortRangeHeisenbergTensor_isCanonicalForm (by decide)
    parentInteraction_shortRangeHeisenbergTensor_two_ne_zero
  exact not_exists_eventual_uniform_gap_shortRangeHeisenbergTensor_two
    ⟨γ, hγ, 0, fun N _ _ => hgap N⟩

/-- **Refutation of the range-free canonical open-chain parent-Hamiltonian gap claim:**
there is no general theorem asserting that every canonical-form MPS tensor with a nonzero
positive-range parent interaction has a uniform positive open-chain spectral gap.
Source: CPGSV21, arXiv:2011.12127, Section IV.C, lines 2183--2187. -/
theorem not_forall_canonicalForm_parentChainInteraction_uniform_gap :
    ¬ ∀ (d D R : ℕ) [NeZero D] (A : MPSTensor d D),
      IsCanonicalForm A → 0 < R → parentInteraction A R ≠ 0 →
      ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, R ≤ N → ∀ z : ℂ, Module.End.HasEigenvalue
        (Matrix.toEuclideanLin (parentChainInteraction A R N).hamiltonian) z →
        z = 0 ∨ (δ : ℂ) ≤ z := by
  intro hall
  have : NeZero (∑ _j : Fin 3, 1) := ⟨by decide⟩
  obtain ⟨δ, hδ, hgap⟩ := hall 2 (∑ _j : Fin 3, 1) 2 shortRangeHeisenbergTensor
    shortRangeHeisenbergTensor_isCanonicalForm (by decide)
    parentInteraction_shortRangeHeisenbergTensor_two_ne_zero
  exact not_exists_eventual_uniform_gap_parentChainInteraction_shortRangeHeisenbergTensor_two
    ⟨δ, hδ, 2, fun N hN => hgap N hN⟩

end MPSTensor
