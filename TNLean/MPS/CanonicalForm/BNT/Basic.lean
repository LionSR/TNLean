/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.Overlap
public import Mathlib.Analysis.CStarAlgebra.Classes
import TNLean.MPS.Tensor.BondReindex
import TNLean.MPS.Transfer.Spectrum.GaugePhase
import TNLean.MPS.Transfer.Spectrum.TransferOperatorGapInjective
import TNLean.MPS.Transfer.Spectrum.TransferOperatorGapNT
import QICLean.Analysis.Topology.MatrixRankClosed
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Basis of normal tensors (BNT) and permutation rigidity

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

## Part 2: Permutation rigidity (primitive branch)

Proves `exists_perm_dimEq_gaugePhaseEquiv_of_overlapOrtho` and
`exists_eq_numBlocks_and_equiv_gaugePhase_of_overlapOrtho`: two BNT-like families with
asymptotically orthonormal overlaps and eventually equal MPV spans have the same block count
and agree blockwise up to a permutation, dimension equality, and gauge-phase equivalence. This is
the matching step of Theorem 4.4 of arXiv:2011.12127: each `B j` lies in the span of `A`, so it
cannot be asymptotically orthogonal to every `A i`.

**Local fix (eventual span equality):** The source comparison holds only on a finite tail.
Accordingly, `exists_perm_dimEq_gaugePhaseEquiv_of_overlapOrtho` and
`exists_eq_numBlocks_and_equiv_gaugePhase_of_overlapOrtho` assume eventual span equality
rather than equality at every length; see
`docs/paper-gaps/cpsv16_nncph_ground_state_scope.tex`.
-/

@[expose] public section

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
    {α : Type*} [Fintype α] {ι κ : Type*} [Finite ι] [Finite κ] {dimA : ι → ℕ} {dimB : κ → ℕ}
    (A : (j : ι) → MPTensor α (Fin (dimA j)))
    (B : (k : κ) → MPTensor α (Fin (dimB k)))
    (hA_self : ∀ j, Tendsto (fun N => mpvOverlap (A j) (A j) N) atTop (nhds 1))
    (hA_off : ∀ i j, i ≠ j → Tendsto (fun N => mpvOverlap (A i) (A j) N) atTop (nhds 0))
    (hB_self : ∀ k, Tendsto (fun N => mpvOverlap (B k) (B k) N) atTop (nhds 1))
    (hB_off : ∀ k₁ k₂, k₁ ≠ k₂ →
      Tendsto (fun N => mpvOverlap (B k₁) (B k₂) N) atTop (nhds 0))
    (hAB : ∀ j k, Tendsto (fun N => mpvOverlap (A j) (B k) N) atTop (nhds 0)) :
    ∀ᶠ N in atTop,
      LinearIndependent ℂ
        (Sum.elim (fun j => mpvState (A j) N) (fun k => mpvState (B k) N)) := by
  let C : (x : ι ⊕ κ) → MPTensor α (Fin (Sum.elim dimA dimB x)) :=
    Sum.rec (motive := fun x => MPTensor α (Fin (Sum.elim dimA dimB x))) A B
  refine (eventually_linearIndependent_of_finite_overlap_tendsto_orthonormal C ?_ ?_).mono
    fun N hN => ?_
  · rintro (j | k)
    exacts [hA_self j, hB_self k]
  · rintro (i | k) (j | l) h
    exacts [hA_off i j fun hij => h (congrArg Sum.inl hij), hAB i l,
      tendsto_mpvOverlap_zero_swap (A j) (B k) (hAB j k),
      hB_off k l fun hkl => h (congrArg Sum.inr hkl)]
  · convert hN using 1
    funext x
    cases x <;> rfl

/-! ## Permutation rigidity (primitive branch) -/

/-- If the overlaps of `A` are asymptotically orthonormal, `B` has asymptotic norm one, and `B`
eventually lies in the span of `A`, then `B` has a non-decaying overlap with some `A i`: otherwise
`A` together with `B` would eventually be linearly independent. -/
private theorem exists_nondecaying_overlap_of_mem_span
    {d g D : ℕ} {dimA : Fin g → ℕ} (A : (j : Fin g) → MPSTensor d (dimA j)) (B : MPSTensor d D)
    (hA_self : ∀ j, Tendsto (fun N => mpvOverlap (A j) (A j) N) atTop (nhds (1 : ℂ)))
    (hA_off : ∀ i j, i ≠ j → Tendsto (fun N => mpvOverlap (A i) (A j) N) atTop (nhds 0))
    (hB_self : Tendsto (fun N => mpvOverlap B B N) atTop (nhds (1 : ℂ)))
    (hB : ∀ᶠ N in atTop, mpvState B N ∈
      Submodule.span ℂ (Set.range fun j : Fin g => mpvState (A j) N)) :
    ∃ i, ¬ Tendsto (fun N => mpvOverlap (A i) B N) atTop (nhds (0 : ℂ)) := by
  by_contra! h
  obtain ⟨N, hN, hBN⟩ := ((eventually_linearIndependent_of_two_family_overlap_tendsto_orthonormal A
    (fun _ : Unit => B) hA_self hA_off (fun _ => hB_self) (fun _ _ h => (h rfl).elim)
    fun i _ => h i).and hB).exists
  refine hN.notMem_span_image (s := Set.range Sum.inl) (x := Sum.inr ()) (by simp) ?_
  rwa [← Set.range_comp, Sum.elim_comp_inl]

/-- An assignment `f` matching each `B j` by gauge-phase equivalence to `A (f j)` must be
injective when the overlaps of `B` are asymptotically orthonormal: two tensors matched to the same
`A i` generate proportional vectors. -/
private theorem injective_of_gaugePhaseEquiv_ortho
    {d g : ℕ} {dimA dimB : Fin g → ℕ}
    (A : (j : Fin g) → MPSTensor d (dimA j))
    (B : (j : Fin g) → MPSTensor d (dimB j))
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
  intro j₁ j₂ hf
  by_contra hne
  obtain ⟨X₁, ζ₁, hζ₁, hX₁⟩ := hf_gauge j₁
  obtain ⟨X₂, ζ₂, _, hX₂⟩ := hf_gauge j₂
  obtain ⟨N, hN⟩ :=
    (eventually_linearIndependent_of_finite_overlap_tendsto_orthonormal B hB_self hB_off).exists
  refine hN.notMem_span_image (s := {j₁}) (x := j₂) (Ne.symm hne) ?_
  rw [Set.image_singleton, Submodule.mem_span_singleton]
  refine ⟨ζ₂ ^ N * (ζ₁ ^ N)⁻¹, PiLp.ext fun σ => ?_⟩
  simp only [PiLp.smul_apply, mpvState_apply, smul_eq_mul]
  rw [mpv_eq_pow_mul_of_cast_gaugePhase (hf_dim j₁) hX₁,
    mpv_eq_pow_mul_of_cast_gaugePhase (hf_dim j₂) hX₂, hf, mul_assoc,
    inv_mul_cancel_left₀ (pow_ne_zero N hζ₁)]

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
  choose f hf_spec using fun j => exists_nondecaying_overlap_of_mem_span A (B j) hA_self hA_off
    (hB_self j) (hspan.mono fun N h => h ▸ Submodule.subset_span ⟨j, rfl⟩)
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
    injective_of_gaugePhaseEquiv_ortho A B hB_self hB_off f hf_dim hf_gauge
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
