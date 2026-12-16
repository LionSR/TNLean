/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Tensor.Overlap
import TNLean.MPS.Tensor.BondReindex
import TNLean.MPS.Transfer.Spectrum.GaugePhase
import TNLean.MPS.Transfer.Spectrum.TransferOperatorGapInjective
import TNLean.MPS.Transfer.Spectrum.TransferOperatorGapNT
import QICLean.Analysis.Topology.MatrixRankClosed

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Topology.Algebra.Star
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import QICLean.Analysis.Subspace.FamilyImage

/-!
# Basis of normal tensors (BNT) and matching theory

This module combines two natural units:

## Part 1: Eventual linear independence of basis tensors

The **basis of normal tensors** (BNT) of a tensor, Definition 4.2 of arXiv:2011.12127,
lines 1846–1850, and arXiv:1606.00608, lines 271–274, is
`MPSTensor.IsBasisOfNormalTensors` in `TNLean.MPS.CanonicalForm.Definitions`. Its last
clause asks that the matrix product vectors of the basis tensors be eventually linearly
independent.

This part provides a criterion for that clause: if pairwise overlaps of a finite family of
MPV states converge to the Kronecker delta (i.e. the Gram matrix tends to the identity), then
the states are eventually linearly independent.
The finite-index and two-family forms of this criterion are the linear-independence
conditions used in the CPSV proof of arXiv:1606.00608, Theorem 2.10.

## Part 2: BNT matching theory (from `BNTMatching`)

Provides the **permutation-matching** linear-algebra results for the proof of
Theorem 4.4 of arXiv:2011.12127 (Cirac–Pérez-García–Schuch–Verstraete, RMP 2021).

### Pure linear algebra

* `exists_invertible_changeBasis`: If two finite families of vectors `v, w : Fin g → V` in a
  complex vector space are both linearly independent and span the same subspace, then there is an
  invertible `g × g` coefficient matrix `U` expressing each `w j` as a linear combination
  `w j = ∑ i, U i j • v i`.

### MPS application

* `MPSTensor.eventually_exists_invertible_changeBasis`: If two BNT-like families produce MPV
  states that are eventually linearly independent and eventually span the same subspace, then
  for all sufficiently large system sizes there is an invertible coefficient matrix `U_N`
  expressing one family in terms of the other.

## Intended use in Theorem 4.4

1. **Block separation** produces two BNT families `A_bnt` and `B_bnt` from tensors `A_total` and
   `B_total` that generate the same MPV family.
2. This module supplies the invertible `U_N` relating the two BNT families at each large `N`.
3. The permutation-rigidity argument identifies the limiting coefficient matrix as a
   permutation times diagonal phases, using the overlap orthonormality conditions.

## Part 3: Permutation rigidity (primitive branch)

Proves `exists_perm_dimEq_gaugePhaseEquiv_of_overlapOrtho` and
`exists_eq_numBlocks_and_equiv_gaugePhase_of_overlapOrtho`: two BNT-like families with
asymptotically orthonormal overlaps and eventually equal MPV spans have the same block count
and agree blockwise up to a permutation, dimension equality, and gauge-phase equivalence.

**Local fix (eventual span equality):** The source comparison holds only on a finite tail.
Accordingly, `eventually_exists_invertible_changeBasis`,
`exists_perm_dimEq_gaugePhaseEquiv_of_overlapOrtho`, and
`exists_eq_numBlocks_and_equiv_gaugePhase_of_overlapOrtho` assume eventual span equality
rather than equality at every length; see
`docs/paper-gaps/cpsv16_nncph_ground_state_scope.tex`.
-/

open MPTensor

open scoped BigOperators InnerProductSpace Matrix
open Filter Finset

namespace MPSTensor

/--
If the MPV overlaps of a finite index family `A j` converge to an orthonormal
Gram matrix, then the MPV states `mpvState (A j) N` are eventually linearly
independent.

This is the finite-index formulation of
`Matrix.eventually_linearIndependent_of_gram_tendsto_id`.
-/
lemma eventually_linearIndependent_of_finite_overlap_tendsto_orthonormal
    {α : Type*} [Fintype α] {ι : Type*} [Finite ι] {dim : ι → ℕ}
    (A : (j : ι) → MPTensor α (Fin (dim j)))
    (h_self : ∀ j,
      Tendsto (fun N => mpvOverlap (α := α) (A j) (A j) N) atTop (nhds (1 : ℂ)))
    (h_cross : ∀ i j, i ≠ j →
      Tendsto (fun N => mpvOverlap (α := α) (A i) (A j) N) atTop (nhds (0 : ℂ))) :
    ∀ᶠ N in atTop,
      LinearIndependent ℂ (fun j : ι => mpvState (α := α) (A j) N) := by
  classical
  -- Work in a fixed Hilbert space containing all `MPVSpace α N` as orthogonal summands.
  let V := lp (fun N : ℕ => MPVSpace α N) 2
  -- Embed each `mpvState (A j) N : MPVSpace α N` into the `N`-th summand of `V`.
  let v : ι → ℕ → V := fun j N => lp.single 2 N (mpvState (α := α) (A j) N)
  -- First show convergence of the inner products `⟪mpvState (A i) N, mpvState (A j) N⟫`.
  have hInnerState : ∀ i j : ι,
      Tendsto (fun N =>
        ⟪mpvState (α := α) (A i) N, mpvState (α := α) (A j) N⟫_ℂ)
        atTop (nhds (if i = j then (1 : ℂ) else 0)) := by
    intro i j
    by_cases h : i = j
    · subst h
      -- `mpvOverlap = star mpvInner`, so `.star` converts the limit.
      have h1 : Tendsto (fun N => star (mpvInner (α := α) (A i) (A i) N)) atTop (nhds 1) :=
        (h_self i).congr fun N =>
          mpvOverlap_eq_star_mpvInner (A := A i) (B := A i) N
      simpa [mpvInner] using h1.star
    · have h1 : Tendsto (fun N => star (mpvInner (α := α) (A i) (A j) N)) atTop (nhds 0) :=
        (h_cross i j h).congr fun N =>
          mpvOverlap_eq_star_mpvInner (A := A i) (B := A j) N
      simpa [mpvInner, ite_eq_right h] using h1.star
  -- Translate the Gram convergence to the embedded vectors `v` in the fixed space `V`.
  have hGram : ∀ i j : ι,
      Tendsto (fun N => ⟪v i N, v j N⟫_ℂ)
        atTop (nhds (if i = j then (1 : ℂ) else 0)) := fun i j =>
    -- `⟪v i N, v j N⟫ = ⟪lp.single 2 N (mpvState A i N), ...⟫ = ⟪mpvState A i N, ...⟫`
    -- by `lp.inner_single_left` and `lp.single_apply_self`.
    (hInnerState i j).congr fun N => by
      simp only [v]
      rw [lp.inner_single_left, lp.single_apply_self]
  -- Apply the Gram-matrix criterion in the fixed inner product space `V`.
  have hLI_emb : ∀ᶠ N in atTop, LinearIndependent ℂ (fun j : ι => v j N) :=
    Matrix.eventually_linearIndependent_of_gram_tendsto_id (v := v) hGram
  -- Pull back linear independence along the linear map `lp.lsingle 2 N`.
  refine hLI_emb.mono ?_
  intro N hN
  -- `lp.lsingle 2 N` is the linear map `MPVSpace α N →ₗ[ℂ] V` sending `x` to
  -- `lp.single 2 N x`.
  let fN : MPVSpace α N →ₗ[ℂ] V :=
    lp.lsingle (𝕜 := ℂ) (E := fun N : ℕ => MPVSpace α N) 2 N
  -- Rewrite the embedded family as `fN ∘ mpvState` and apply `LinearIndependent.of_comp`.
  have hN' : LinearIndependent ℂ (fun j : ι => fN (mpvState (α := α) (A j) N)) := by
    convert hN using 1
    ext j L i
    rfl
  exact LinearIndependent.of_comp fN hN'

/-- **Eventual coefficient extraction from eventual linear independence.**

Source context: arXiv:1606.00608, Theorem `thm1`, line 1182 invokes Lemma
`Lem1` to rule out a vanishing-overlap alternative. Once Lemma `Lem1` gives
linear independence for all sufficiently large lengths, equality of two finite
linear combinations forces equality of the corresponding coefficients for all
sufficiently large lengths. -/
lemma coefficient_eventually_eq_of_eventually_linearIndependent
    {ι : Type*} [Fintype ι]
    {E : ℕ → Type*} [∀ N, AddCommGroup (E N)] [∀ N, Module ℂ (E N)]
    (v : (N : ℕ) → ι → E N) (a b : ℕ → ι → ℂ)
    (hLI : ∀ᶠ N in atTop, LinearIndependent ℂ (v N))
    (hEq : ∀ᶠ N in atTop, ∑ i : ι, a N i • v N i = ∑ i : ι, b N i • v N i) :
    ∀ᶠ N in atTop, ∀ i : ι, a N i = b N i := by
  refine (hLI.and hEq).mono ?_
  intro N hN i
  rcases hN with ⟨hLIN, hEqN⟩
  have hdiff : ∑ j : ι, (a N j - b N j) • v N j = 0 := by
    simpa [Finset.sum_sub_distrib, sub_smul] using sub_eq_zero.mpr hEqN
  have hzero := Fintype.linearIndependent_iff.mp hLIN
    (fun j : ι => a N j - b N j) hdiff
  exact sub_eq_zero.mp (hzero i)

/-- Eventual linear independence for the union of two asymptotically orthonormal
MPV families whose mixed overlaps vanish.

Source context: arXiv:1606.00608, Lemma `Lem1`, lines 1131--1133, and the
application in Theorem `thm1`, proof line 1182, where the
linear-independence corollary is applied after adjoining one block from one BNT
family to the other family.  This auxiliary lemma records the symmetric
two-family strengthening of that Gram-matrix input; it is not the equal-MPV
coefficient comparison of lines 1184--1192. -/
lemma eventually_linearIndependent_of_two_family_overlap_tendsto_orthonormal
    {d : ℕ} {gA gB : ℕ} {dimA : Fin gA → ℕ} {dimB : Fin gB → ℕ}
    (A : (j : Fin gA) → MPSTensor d (dimA j))
    (B : (k : Fin gB) → MPSTensor d (dimB k))
    (hA_self : ∀ j,
      Tendsto (fun N => mpvOverlap (α := Fin d) (A j) (A j) N) atTop (nhds (1 : ℂ)))
    (hA_off : ∀ i j, i ≠ j →
      Tendsto (fun N => mpvOverlap (α := Fin d) (A i) (A j) N) atTop (nhds 0))
    (hB_self : ∀ k,
      Tendsto (fun N => mpvOverlap (α := Fin d) (B k) (B k) N) atTop (nhds (1 : ℂ)))
    (hB_off : ∀ k₁ k₂, k₁ ≠ k₂ →
      Tendsto (fun N => mpvOverlap (α := Fin d) (B k₁) (B k₂) N) atTop (nhds 0))
    (hAB : ∀ j k,
      Tendsto (fun N => mpvOverlap (α := Fin d) (A j) (B k) N) atTop (nhds 0)) :
    ∀ᶠ N in atTop,
      LinearIndependent ℂ
        (Sum.elim
          (fun j : Fin gA => mpvState (α := Fin d) (A j) N)
          (fun k : Fin gB => mpvState (α := Fin d) (B k) N)) := by
  classical
  let C : (x : Sum (Fin gA) (Fin gB)) → MPSTensor d (Sum.elim dimA dimB x) :=
    Sum.rec (motive := fun x => MPSTensor d (Sum.elim dimA dimB x)) A B
  have h_self : ∀ x,
      Tendsto (fun N => mpvOverlap (α := Fin d) (C x) (C x) N) atTop
        (nhds (1 : ℂ)) := by
    intro x
    cases x with
    | inl j => simpa [C] using hA_self j
    | inr k => simpa [C] using hB_self k
  have h_cross : ∀ x y, x ≠ y →
      Tendsto (fun N => mpvOverlap (α := Fin d) (C x) (C y) N) atTop
        (nhds (0 : ℂ)) := by
    intro x y hxy
    cases x with
    | inl i =>
        cases y with
        | inl j =>
            have hij : i ≠ j := by
              intro hij
              apply hxy
              simp [hij]
            simpa [C] using hA_off i j hij
        | inr k =>
            simpa [C] using hAB i k
    | inr k =>
        cases y with
        | inl i =>
            simpa [C] using tendsto_mpvOverlap_zero_swap (A i) (B k) (hAB i k)
        | inr l =>
            have hkl : k ≠ l := by
              intro hkl
              apply hxy
              simp [hkl]
            simpa [C] using hB_off k l hkl
  have hLI :=
    MPSTensor.eventually_linearIndependent_of_finite_overlap_tendsto_orthonormal C
      h_self h_cross
  refine hLI.mono ?_
  intro N hN
  have key :
      (fun x : Sum (Fin gA) (Fin gB) => mpvState (α := Fin d) (C x) N) =
        Sum.elim
          (fun j : Fin gA => mpvState (α := Fin d) (A j) N)
          (fun k : Fin gB => mpvState (α := Fin d) (B k) N) := by
    funext x
    cases x <;> rfl
  rw [← key]
  exact hN

end MPSTensor

/-! ## Pure linear algebra: invertible change of basis -/

/-! ## MPS application -/

namespace MPSTensor

open MPSTensor

/--
**Eventually invertible change-of-basis matrix from equal spans.**

Given two BNT-like families of MPS tensors whose pairwise overlaps converge to orthonormality
(so both are eventually linearly independent), and whose MPV state spans eventually agree,
there is—for all large enough `N`—an invertible `g × g` coefficient matrix `U_N`
satisfying

`mpvState (B j) N = ∑ i, U_N i j • mpvState (A i) N`.

This converts the equal-MPV-subspace condition into a matrix equation whose
asymptotics can then be analysed in the permutation-matching step of Theorem 4.4.

Source context: CPSV16, arXiv:1606.00608, lines 522--525 and 1305--1307.
-/
lemma eventually_exists_invertible_changeBasis
    {d g : ℕ} {dimA dimB : Fin g → ℕ}
    (A : (j : Fin g) → MPSTensor d (dimA j))
    (B : (j : Fin g) → MPSTensor d (dimB j))
    (hA_diag : ∀ j,
      Tendsto (fun N => mpvOverlap (α := Fin d) (A j) (A j) N) atTop (nhds (1 : ℂ)))
    (hA_off : ∀ i j, i ≠ j →
      Tendsto (fun N => mpvOverlap (α := Fin d) (A i) (A j) N) atTop (nhds (0 : ℂ)))
    (hB_diag : ∀ j,
      Tendsto (fun N => mpvOverlap (α := Fin d) (B j) (B j) N) atTop (nhds (1 : ℂ)))
    (hB_off : ∀ i j, i ≠ j →
      Tendsto (fun N => mpvOverlap (α := Fin d) (B i) (B j) N) atTop (nhds (0 : ℂ)))
    (hspan : ∀ᶠ N : ℕ in atTop,
      Submodule.span ℂ (Set.range (fun j : Fin g => mpvState (α := Fin d) (A j) N)) =
      Submodule.span ℂ (Set.range (fun j : Fin g => mpvState (α := Fin d) (B j) N))) :
    ∀ᶠ N in atTop, ∃ U : Matrix (Fin g) (Fin g) ℂ,
      U.det ≠ 0 ∧
      ∀ j : Fin g,
        mpvState (α := Fin d) (B j) N =
          ∑ i : Fin g, U i j • mpvState (α := Fin d) (A i) N := by
  -- Both families are eventually LI.
  have hA_li := eventually_linearIndependent_of_finite_overlap_tendsto_orthonormal A hA_diag hA_off
  have hB_li := eventually_linearIndependent_of_finite_overlap_tendsto_orthonormal B hB_diag hB_off
  -- Intersect the three eventual conditions.
  filter_upwards [hA_li, hB_li, hspan] with N hA_N hB_N hspanN
  -- Apply the pure linear-algebra change-of-basis lemma.
  exact exists_invertible_changeBasis
    (fun j => mpvState (α := Fin d) (A j) N)
    (fun j => mpvState (α := Fin d) (B j) N)
    hA_N hB_N hspanN

/-! ## Permutation rigidity (primitive branch) -/

private lemma tendsto_mpvInner_zero_of_overlap_zero
    {d D₁ D₂ : ℕ} (A : MPSTensor d D₁) (B : MPSTensor d D₂)
    (h : Tendsto (fun N => mpvOverlap (α := Fin d) A B N) atTop (nhds (0 : ℂ))) :
    Tendsto (fun N => mpvInner (α := Fin d) A B N) atTop (nhds (0 : ℂ)) := by
  have h' := h.star
  simpa only [mpvOverlap_eq_star_mpvInner, star_star, star_zero] using h'

private lemma tendsto_mpvInner_one_of_overlap_one
    {d D : ℕ} (A : MPSTensor d D)
    (h : Tendsto (fun N => mpvOverlap (α := Fin d) A A N) atTop (nhds (1 : ℂ))) :
    Tendsto (fun N => mpvInner (α := Fin d) A A N) atTop (nhds (1 : ℂ)) := by
  have h' := h.star
  simpa only [mpvOverlap_eq_star_mpvInner, star_star, star_one] using h'

/-- Given an asymptotically orthonormal family `A` and an eventually valid expansion of `B`
in terms of `A`, every block `B j` has non-decaying overlap with some `A i`. -/
private theorem exists_nondecaying_overlap_of_changeBasis
    {d g : ℕ} {dimA dimB : Fin g → ℕ}
    (A : (j : Fin g) → MPSTensor d (dimA j))
    (B : (j : Fin g) → MPSTensor d (dimB j))
    (hA_self : ∀ j,
      Tendsto (fun N => mpvOverlap (α := Fin d) (A j) (A j) N) atTop (nhds (1 : ℂ)))
    (hA_off : ∀ i j, i ≠ j →
      Tendsto (fun N => mpvOverlap (α := Fin d) (A i) (A j) N) atTop (nhds 0))
    (hB_self : ∀ j,
      Tendsto (fun N => mpvOverlap (α := Fin d) (B j) (B j) N) atTop (nhds (1 : ℂ)))
    (U : ℕ → Matrix (Fin g) (Fin g) ℂ) (N0 : ℕ)
    (hU_spec : ∀ N, N0 ≤ N →
      ∀ j : Fin g,
        mpvState (α := Fin d) (B j) N =
          ∑ i : Fin g, (U N) i j • mpvState (α := Fin d) (A i) N) :
    ∀ j : Fin g,
      ∃ i : Fin g,
        ¬ Tendsto (fun N => mpvOverlap (α := Fin d) (A i) (B j) N) atTop (nhds (0 : ℂ)) := by
  classical
  have hA_inner_diag : ∀ i : Fin g,
      Tendsto (fun N => mpvInner (α := Fin d) (A i) (A i) N) atTop (nhds (1 : ℂ)) :=
    fun i => tendsto_mpvInner_one_of_overlap_one (A i) (hA_self i)
  have hA_inner_off : ∀ i j : Fin g, i ≠ j →
      Tendsto (fun N => mpvInner (α := Fin d) (A i) (A j) N) atTop (nhds (0 : ℂ)) :=
    fun i j hij => tendsto_mpvInner_zero_of_overlap_zero (A i) (A j) (hA_off i j hij)
  let GA : ℕ → Matrix (Fin g) (Fin g) ℂ :=
    fun N i j => mpvInner (α := Fin d) (A i) (A j) N
  have hGA_tendsto :
      Tendsto GA atTop (nhds (1 : Matrix (Fin g) (Fin g) ℂ)) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    by_cases h : i = j
    · subst j
      simpa [GA, Matrix.one_apply] using hA_inner_diag i
    · simpa [GA, Matrix.one_apply, h] using hA_inner_off i j h
  have hGA_inv_tendsto :
      Tendsto (fun N => (GA N)⁻¹) atTop
        (nhds (1 : Matrix (Fin g) (Fin g) ℂ)) := by
    have hcont : ContinuousAt Inv.inv (1 : Matrix (Fin g) (Fin g) ℂ) := by
      apply continuousAt_matrix_inv
      simp only [Ring.inverse_eq_inv', Matrix.det_one]
      exact ContinuousInv₀.continuousAt_inv₀ (x := (1 : ℂ)) one_ne_zero
    have h1 := hcont.tendsto.comp hGA_tendsto
    rwa [Function.comp_def, show (1 : Matrix (Fin g) (Fin g) ℂ)⁻¹ = 1 from
      Matrix.inv_eq_left_inv (one_mul _)] at h1
  have hGA_inv_entry : ∀ i j : Fin g,
      Tendsto (fun N => (GA N)⁻¹ i j) atTop
        (nhds (if i = j then (1 : ℂ) else 0)) := by
    intro i j
    have h1 := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hGA_inv_tendsto i)) j
    simpa only [Matrix.one_apply] using h1
  have hGA_det_tendsto : Tendsto (fun N => (GA N).det) atTop (nhds (1 : ℂ)) := by
    have hdet :=
      (continuous_id.matrix_det.tendsto
        (1 : Matrix (Fin g) (Fin g) ℂ)).comp hGA_tendsto
    change Tendsto ((fun M : Matrix (Fin g) (Fin g) ℂ => M.det) ∘ GA)
      atTop (nhds (1 : ℂ))
    simpa only [Function.id_def, Matrix.det_one] using hdet
  have hGA_det_ne : ∀ᶠ N in atTop, (GA N).det ≠ 0 :=
    hGA_det_tendsto.eventually_ne one_ne_zero
  intro j
  by_contra hall
  push Not at hall
  have hall_inner : ∀ i : Fin g,
      Tendsto (fun N => mpvInner (α := Fin d) (A i) (B j) N) atTop (nhds (0 : ℂ)) :=
    fun i => tendsto_mpvInner_zero_of_overlap_zero (A i) (B j) (hall i)
  let u : ℕ → Fin g → ℂ := fun N i => U N i j
  let v : ℕ → Fin g → ℂ := fun N k => mpvInner (α := Fin d) (A k) (B j) N
  have hvu : ∀ N, N0 ≤ N →
      ∀ k : Fin g, v N k = ∑ i : Fin g, GA N k i * u N i := by
    intro N hN k
    have hexp := hU_spec N hN j
    change mpvInner (α := Fin d) (A k) (B j) N =
      ∑ i, mpvInner (α := Fin d) (A k) (A i) N * U N i j
    simp only [mpvInner, hexp, inner_sum, inner_smul_right]
    congr 1; ext i; ring
  have hu_tendsto_zero : ∀ i : Fin g,
      Tendsto (fun N => u N i) atTop (nhds (0 : ℂ)) := by
    intro i
    have hterm : ∀ k : Fin g,
        Tendsto (fun N => (GA N)⁻¹ i k * v N k) atTop (nhds (0 : ℂ)) := by
      intro k
      simpa only [mul_zero] using (hGA_inv_entry i k).mul (hall_inner k)
    have hsum :
        Tendsto (fun N => ∑ k : Fin g, (GA N)⁻¹ i k * v N k) atTop (nhds (0 : ℂ)) := by
      simpa only [Finset.sum_const_zero] using
        tendsto_finsetSum Finset.univ (fun k _ => hterm k)
    have hev : ∀ᶠ N in atTop, u N i = ∑ k : Fin g, (GA N)⁻¹ i k * v N k := by
      filter_upwards [hGA_det_ne, Filter.eventually_atTop.2 ⟨N0, fun N h => h⟩]
        with N hdetN hN0N
      have hunit : IsUnit (GA N).det := isUnit_iff_ne_zero.2 hdetN
      have : Invertible (GA N) := Matrix.invertibleOfIsUnitDet _ hunit
      have hvk : ∀ k, v N k = ∑ i, GA N k i * u N i := hvu N hN0N
      have hmat : (GA N).mulVec (u N) = v N := by
        ext k'; simp only [Matrix.mulVec, dotProduct, hvk k']
      have hinv :=
        Matrix.inv_mulVec_eq_vec (A := GA N) (u := v N) (v := u N) hmat.symm
      have := congr_fun hinv i
      simp only [Matrix.mulVec, dotProduct] at this
      exact this.symm
    exact hsum.congr' (hev.mono fun N hN => hN.symm)
  have hBj_inner_zero :
      Tendsto (fun N => mpvInner (α := Fin d) (B j) (B j) N) atTop (nhds (0 : ℂ)) := by
    have hprod : ∀ i : Fin g,
        Tendsto (fun N => starRingEnd ℂ (u N i) * v N i) atTop (nhds (0 : ℂ)) := by
      intro i
      change Tendsto
        (fun N => star (u N i) * mpvInner (α := Fin d) (A i) (B j) N)
        atTop (nhds (0 : ℂ))
      simpa only [star_zero, zero_mul] using
        (hu_tendsto_zero i).star.mul (hall_inner i)
    have hsum :
        Tendsto (fun N => ∑ i : Fin g, starRingEnd ℂ (u N i) * v N i)
          atTop (nhds (0 : ℂ)) := by
      simpa only [Finset.sum_const_zero] using
        tendsto_finsetSum Finset.univ (fun i _ => hprod i)
    have hev : ∀ᶠ N in atTop, mpvInner (α := Fin d) (B j) (B j) N =
        ∑ i : Fin g, starRingEnd ℂ (u N i) * v N i := by
      filter_upwards [Filter.eventually_atTop.2 ⟨N0, fun N h => h⟩] with N hN0N
      have hexp := hU_spec N hN0N j
      simp only [mpvInner, hexp, sum_inner, inner_smul_left, v, u]
    exact hsum.congr' (hev.mono fun N hN => hN.symm)
  have hBj_inner_one :
      Tendsto (fun N => mpvInner (α := Fin d) (B j) (B j) N) atTop (nhds (1 : ℂ)) :=
    tendsto_mpvInner_one_of_overlap_one (B j) (hB_self j)
  exact zero_ne_one (tendsto_nhds_unique hBj_inner_zero hBj_inner_one)

/-- An assignment `f` matching each `B j` by gauge-phase equivalence to `A (f j)` must be
injective when `A` and `B` have asymptotically normalized self-overlaps and `B` has
asymptotically vanishing off-diagonal overlaps. -/
private theorem injective_of_gaugePhaseEquiv_ortho
    {d g : ℕ} {dimA dimB : Fin g → ℕ}
    (A : (j : Fin g) → MPSTensor d (dimA j))
    (B : (j : Fin g) → MPSTensor d (dimB j))
    (hA_self : ∀ j,
      Tendsto (fun N => mpvOverlap (α := Fin d) (A j) (A j) N) atTop (nhds (1 : ℂ)))
    (hB_self : ∀ j,
      Tendsto (fun N => mpvOverlap (α := Fin d) (B j) (B j) N) atTop (nhds (1 : ℂ)))
    (hB_off : ∀ i j, i ≠ j →
      Tendsto (fun N => mpvOverlap (α := Fin d) (B i) (B j) N) atTop (nhds 0))
    (f : Fin g → Fin g)
    (hf_dim : ∀ j : Fin g, dimA (f j) = dimB j)
    (hf_gauge : ∀ j : Fin g,
      GaugePhaseEquiv (α := Fin d)
        (cast (congr_arg (MPSTensor d) (hf_dim j)) (A (f j))) (B j)) :
    Function.Injective f := by
  intro j1 j2 hfj
  by_contra hne
  have h_cross :
      Tendsto (fun N => mpvOverlap (α := Fin d) (B j1) (B j2) N) atTop (nhds 0) :=
    hB_off j1 j2 hne
  obtain ⟨X1, ζ1, _, hX1⟩ := hf_gauge j1
  obtain ⟨X2, ζ2, _, hX2⟩ := hf_gauge j2
  have hmpv1 : ∀ (N : ℕ) (σ : Fin N → Fin d),
      mpv (B j1) σ = ζ1 ^ N * mpv (A (f j1)) σ := by
    intro N σ
    rw [mpv_eq_pow_mul_of_gaugePhase _ _ X1 ζ1 hX1 N σ, mpv_cast_dim (hf_dim j1)]
  have hmpv2 : ∀ (N : ℕ) (σ : Fin N → Fin d),
      mpv (B j2) σ = ζ2 ^ N * mpv (A (f j1)) σ := by
    intro N σ
    rw [mpv_eq_pow_mul_of_gaugePhase _ _ X2 ζ2 hX2 N σ, mpv_cast_dim (hf_dim j2), hfj]
  have hAA_norm_tendsto :
      Tendsto (fun N => ‖mpvOverlap (α := Fin d) (A (f j1)) (A (f j1)) N‖)
        atTop (nhds 1) := by
    simpa only [norm_one] using (hA_self (f j1)).norm
  have hBB1_norm :
      Tendsto (fun N => ‖mpvOverlap (α := Fin d) (B j1) (B j1) N‖)
        atTop (nhds 1) := by
    simpa only [norm_one] using (hB_self j1).norm
  have hBB2_norm :
      Tendsto (fun N => ‖mpvOverlap (α := Fin d) (B j2) (B j2) N‖)
        atTop (nhds 1) := by
    simpa only [norm_one] using (hB_self j2).norm
  have hζ1_norm : ‖ζ1‖ = 1 :=
    norm_eq_one_of_selfOverlap_scale hAA_norm_tendsto hBB1_norm
      (mpvOverlap_self_scale_of_mpv_eq_pow_mul
        (A := A (f j1)) (B := B j1) (ζ := ζ1) hmpv1)
  have hζ2_norm : ‖ζ2‖ = 1 :=
    norm_eq_one_of_selfOverlap_scale hAA_norm_tendsto hBB2_norm
      (mpvOverlap_self_scale_of_mpv_eq_pow_mul
        (A := A (f j1)) (B := B j2) (ζ := ζ2) hmpv2)
  have hCross_eq : ∀ N : ℕ,
      mpvOverlap (α := Fin d) (B j1) (B j2) N =
      (ζ1 * star ζ2) ^ N *
        mpvOverlap (α := Fin d) (A (f j1)) (A (f j1)) N :=
    mpvOverlap_cross_scale_of_mpv_eq_pow_mul
      (A := A (f j1)) (B1 := B j1) (B2 := B j2) (ζ1 := ζ1) (ζ2 := ζ2)
      hmpv1 hmpv2
  have hNormζ : ‖ζ1 * star ζ2‖ = 1 := by
    have hζ2_star : ‖star ζ2‖ = ‖ζ2‖ := by simp
    rw [norm_mul, hζ2_star, hζ1_norm, hζ2_norm, mul_one]
  have hCross_norm_one :
      Tendsto (fun N => ‖mpvOverlap (α := Fin d) (B j1) (B j2) N‖)
        atTop (nhds 1) := by
    have heq : (fun N => ‖mpvOverlap (α := Fin d) (B j1) (B j2) N‖) =
        fun N => ‖(ζ1 * star ζ2) ^ N‖ *
          ‖mpvOverlap (α := Fin d) (A (f j1)) (A (f j1)) N‖ := by
      ext N; rw [hCross_eq, norm_mul]
    rw [heq]
    have hconst : (fun N => ‖(ζ1 * star ζ2) ^ N‖ *
        ‖mpvOverlap (α := Fin d) (A (f j1)) (A (f j1)) N‖) =
        fun N => 1 * ‖mpvOverlap (α := Fin d) (A (f j1)) (A (f j1)) N‖ := by
      ext N; rw [norm_pow, hNormζ, one_pow]
    rw [hconst]; simpa only [one_mul] using hAA_norm_tendsto
  have hCross_norm_zero :
      Tendsto (fun N => ‖mpvOverlap (α := Fin d) (B j1) (B j2) N‖)
        atTop (nhds 0) := by
    simpa only [norm_zero] using h_cross.norm
  exact zero_ne_one (tendsto_nhds_unique hCross_norm_zero hCross_norm_one)

/--
**Permutation rigidity for basis-of-normal-tensors (BNT) decompositions, primitive branch.**

Two finite families of primitive blocks whose MPV overlaps are asymptotically orthonormal
and which eventually span the same MPV subspace must agree blockwise up to a permutation,
dimension equality, and gauge-phase equivalence.

Source context: CPSV16, arXiv:1606.00608, lines 522--525 and 1305--1307.
-/
theorem exists_perm_dimEq_gaugePhaseEquiv_of_overlapOrtho
    {d g : ℕ}
    {dimA dimB : Fin g → ℕ}
    [∀ j, NeZero (dimA j)] [∀ j, NeZero (dimB j)]
    (A : (j : Fin g) → MPSTensor d (dimA j))
    (B : (j : Fin g) → MPSTensor d (dimB j))
    (hA_inj : ∀ j, Kraus.IsInjective (A j))
    (hB_inj : ∀ j, Kraus.IsInjective (B j))
    (hA_norm : ∀ j, (∑ i : Fin d, (A j i)ᴴ * (A j i)) = 1)
    (hB_norm : ∀ j, (∑ i : Fin d, (B j i)ᴴ * (B j i)) = 1)
    (hA_self : ∀ j,
      Tendsto (fun N => mpvOverlap (α := Fin d) (A j) (A j) N) atTop (nhds (1 : ℂ)))
    (hA_off : ∀ i j, i ≠ j →
      Tendsto (fun N => mpvOverlap (A i) (A j) N) atTop (nhds 0))
    (hB_self : ∀ j,
      Tendsto (fun N => mpvOverlap (α := Fin d) (B j) (B j) N) atTop (nhds (1 : ℂ)))
    (hB_off : ∀ i j, i ≠ j →
      Tendsto (fun N => mpvOverlap (B i) (B j) N) atTop (nhds 0))
    (hspan : ∀ᶠ N : ℕ in atTop,
      Submodule.span ℂ (Set.range (fun j : Fin g => mpvState (α := Fin d) (A j) N))
      =
      Submodule.span ℂ (Set.range (fun j : Fin g => mpvState (α := Fin d) (B j) N))) :
    ∃ perm : Fin g ≃ Fin g,
      ∀ j,
        ∃ hdim : dimA j = dimB (perm j),
          GaugePhaseEquiv (α := Fin d)
            (cast (congr_arg (MPSTensor d) hdim) (A j))
            (B (perm j)) := by
  classical
  have hU_event :=
    MPSTensor.eventually_exists_invertible_changeBasis
      (A := A) (B := B)
      (hA_diag := hA_self) (hA_off := hA_off)
      (hB_diag := hB_self) (hB_off := hB_off)
      (hspan := hspan)
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 hU_event
  let U : ℕ → Matrix (Fin g) (Fin g) ℂ := fun N =>
    if h : N0 ≤ N then (hN0 N h).choose else 0
  have hU_spec : ∀ N, N0 ≤ N →
      ∀ j : Fin g,
        mpvState (α := Fin d) (B j) N =
          ∑ i : Fin g, (U N) i j • mpvState (α := Fin d) (A i) N := by
    intro N hN
    simp only [U, dite_eq_left hN]
    exact (hN0 N hN).choose_spec.2
  have exists_nonzero_overlap :=
    exists_nondecaying_overlap_of_changeBasis A B hA_self hA_off hB_self U N0 hU_spec
  let f : Fin g → Fin g := fun j => (exists_nonzero_overlap j).choose
  have hf_spec : ∀ j : Fin g,
      ¬ Tendsto (fun N => mpvOverlap (α := Fin d) (A (f j)) (B j) N)
          atTop (nhds (0 : ℂ)) :=
    fun j => (exists_nonzero_overlap j).choose_spec
  have hf_dim : ∀ j : Fin g, dimA (f j) = dimB j := by
    intro j
    by_contra hne
    exact hf_spec j (mpvOverlap_tendsto_zero_of_dim_ne (A (f j)) (B j)
      (hA_inj (f j)) (hB_inj j) (hA_norm (f j)) (hB_norm j) hne)
  have hf_gauge : ∀ j : Fin g,
      GaugePhaseEquiv (α := Fin d)
        (cast (congr_arg (MPSTensor d) (hf_dim j)) (A (f j)))
        (B j) := by
    intro j
    by_contra hNot
    have hdim := hf_dim j
    have hAcst_inj : Kraus.IsInjective (cast (congr_arg (MPSTensor d) hdim) (A (f j))) :=
      (isInjective_cast_dim hdim (A (f j))).mpr (hA_inj (f j))
    have hAcst_norm : ∑ i : Fin d,
        (cast (congr_arg (MPSTensor d) hdim) (A (f j)) i)ᴴ *
        (cast (congr_arg (MPSTensor d) hdim) (A (f j)) i) = 1 :=
      (leftCanonical_cast_dim hdim (A (f j))).mpr (hA_norm (f j))
    exact hf_spec j (tendsto_mpvOverlap_uncast_left hdim (A (f j)) (B j) <|
      mpvOverlap_tendsto_zero
        (cast (congr_arg (MPSTensor d) hdim) (A (f j))) (B j)
        hAcst_inj (hB_inj j) hAcst_norm (hB_norm j) hNot)
  have hf_inj : Function.Injective f :=
    injective_of_gaugePhaseEquiv_ortho A B hA_self hB_self hB_off f hf_dim hf_gauge
  have hf_bij : Function.Bijective f :=
    ⟨hf_inj, (Finite.injective_iff_surjective.mp hf_inj)⟩
  let e : Fin g ≃ Fin g := Equiv.ofBijective f hf_bij
  refine ⟨e.symm, fun j => ?_⟩
  have hfe : f (e.symm j) = j := Equiv.ofBijective_apply_symm_apply f hf_bij j
  have hdim : dimA j = dimB (e.symm j) := by
    simpa [hfe] using hf_dim (e.symm j)
  exact ⟨hdim,
    gaugePhaseEquiv_cast_idx A B hfe (hf_dim (e.symm j)) (hf_gauge (e.symm j))⟩

/--
**Primitive basis-of-normal-tensors permutation step, span-equality formulation.**

Two BNT-like families with possibly different numbers of blocks `gA`, `gB`
that are injective, normalised, asymptotically orthonormal, and eventually span
the same MPV subspace must have `gA = gB` and agree blockwise up to a
permutation, dimension equality, and gauge-phase equivalence.

Source context: CPSV16, arXiv:1606.00608, lines 522--525 and 1305--1307.
-/
lemma exists_eq_numBlocks_and_equiv_gaugePhase_of_overlapOrtho
    {d gA gB : ℕ}
    {dimA : Fin gA → ℕ} {dimB : Fin gB → ℕ}
    [∀ j, NeZero (dimA j)] [∀ j, NeZero (dimB j)]
    (A : (j : Fin gA) → MPSTensor d (dimA j))
    (B : (j : Fin gB) → MPSTensor d (dimB j))
    (hA_inj : ∀ j, Kraus.IsInjective (A j))
    (hB_inj : ∀ j, Kraus.IsInjective (B j))
    (hA_norm : ∀ j, (∑ i : Fin d, (A j i)ᴴ * (A j i)) = 1)
    (hB_norm : ∀ j, (∑ i : Fin d, (B j i)ᴴ * (B j i)) = 1)
    (hA_self : ∀ j,
      Tendsto (fun N => mpvOverlap (α := Fin d) (A j) (A j) N) atTop (nhds (1 : ℂ)))
    (hA_off : ∀ i j, i ≠ j →
      Tendsto (fun N => mpvOverlap (α := Fin d) (A i) (A j) N) atTop (nhds 0))
    (hB_self : ∀ j,
      Tendsto (fun N => mpvOverlap (α := Fin d) (B j) (B j) N) atTop (nhds (1 : ℂ)))
    (hB_off : ∀ i j, i ≠ j →
      Tendsto (fun N => mpvOverlap (α := Fin d) (B i) (B j) N) atTop (nhds 0))
    (hspan : ∀ᶠ N : ℕ in atTop,
      Submodule.span ℂ (Set.range (fun j : Fin gA => mpvState (α := Fin d) (A j) N))
        =
      Submodule.span ℂ (Set.range (fun j : Fin gB => mpvState (α := Fin d) (B j) N))) :
    ∃ _h : gA = gB,
      ∃ perm : Fin gA ≃ Fin gB,
        ∀ j : Fin gA,
          ∃ hdim : dimA j = dimB (perm j),
            GaugePhaseEquiv (α := Fin d)
              (cast (congr_arg (MPSTensor d) hdim) (A j))
              (B (perm j)) := by
  have hA_li :=
    eventually_linearIndependent_of_finite_overlap_tendsto_orthonormal A hA_self hA_off
  have hB_li :=
    eventually_linearIndependent_of_finite_overlap_tendsto_orthonormal B hB_self hB_off
  have hBoth : ∀ᶠ N in atTop,
      LinearIndependent ℂ (fun j : Fin gA => mpvState (α := Fin d) (A j) N) ∧
      LinearIndependent ℂ (fun j : Fin gB => mpvState (α := Fin d) (B j) N) ∧
      Submodule.span ℂ
          (Set.range (fun j : Fin gA => mpvState (α := Fin d) (A j) N)) =
        Submodule.span ℂ
          (Set.range (fun j : Fin gB => mpvState (α := Fin d) (B j) N)) := by
    filter_upwards [hA_li, hB_li, hspan] with N hA hB hspanN
    exact ⟨hA, hB, hspanN⟩
  obtain ⟨N, hA_N, hB_N, hspanN⟩ := hBoth.exists
  have hfA := finrank_span_eq_card hA_N
  have hfB := finrank_span_eq_card hB_N
  have hfAB : Module.finrank ℂ ↥(Submodule.span ℂ (Set.range
      (fun j : Fin gA => mpvState (α := Fin d) (A j) N))) =
    Module.finrank ℂ ↥(Submodule.span ℂ (Set.range
      (fun j : Fin gB => mpvState (α := Fin d) (B j) N))) := by
    rw [hspanN]
  have hcard : Fintype.card (Fin gA) = Fintype.card (Fin gB) := by
    rw [← hfA, hfAB, hfB]
  simp only [Fintype.card_fin] at hcard
  refine ⟨hcard, ?_⟩
  subst hcard
  exact exists_perm_dimEq_gaugePhaseEquiv_of_overlapOrtho
    A B hA_inj hB_inj hA_norm hB_norm hA_self hA_off hB_self hB_off hspan

end MPSTensor
