/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Kraus.IrreducibleAction
public import QICLean.Kraus.Transfer
public import TNLean.MPS.Tensor.Defs
import TNLean.MPS.FundamentalTheorem.Compression.IrreducibleTensor
import TNLean.MPS.Tensor.Gauge.GaugeUniqueness

/-!
# The uniform tensor of a matrix product state with a two-site unit cell

For tensors `A`, `B` of the same bond dimension let `C i = (0, A i; B i, 0)`. Its periodic states
vanish on rings of odd length; on a ring of even length the state of `C` is the sum of the state
with the two-site unit cell `A i * B j` and of its translate by one site, with the cell
`B i * A j`. Conjugation by `diag(1, -1)` changes the sign of `C`, so the spectrum of the transfer
map is symmetric under `λ ↦ -λ`: the tensor has the structure of a limit cycle.

If the two cells are normal, `C` has a nontrivial invariant subspace if and only if
`B i = X * A i * X` for an invertible matrix `X`, that is, if the two summands are the same state.
The source says that `C` has no invariant subspace. It speaks of two different ground states, and
then this is true (`isIrreducibleFamily_twoSiteCell_of_mpv_ne`); for `A = B` it is false.

Source: arXiv:2011.12127, Section III.A.5, lines 1219–1227, equation `nonijAB`.
-/

public section

open MPTensor Matrix
open scoped Kraus

namespace MPSTensor

variable {α : Type*} {D : ℕ}

/-- The tensor with the matrices `(0, A i; B i, 0)`, arXiv:2011.12127, equation `nonijAB`. -/
@[expose] def twoSiteCell (A B : MPTensor α (Fin D)) : MPTensor α (Fin (D + D)) := fun i =>
  (fromBlocks 0 (A i) (B i) 0).reindex finSumFinEquiv finSumFinEquiv

/-- The two-site unit cell `A i * B j`. -/
@[expose] def pairTensor (A B : MPTensor α (Fin D)) : MPTensor (α × α) (Fin D) :=
  fun p => A p.1 * B p.2

/-- A word of `twoSiteCell A B` of even length is the direct sum of the words of the two cells. -/
theorem evalWord_twoSiteCell_even (A B : MPTensor α (Fin D)) (w : List (α × α)) :
    Kraus.evalWord (twoSiteCell A B) (w.flatMap fun p => [p.1, p.2]) =
      (fromBlocks (Kraus.evalWord (pairTensor A B) w) 0 0
        (Kraus.evalWord (pairTensor B A) w)).reindex finSumFinEquiv finSumFinEquiv := by
  induction w with
  | nil => simp [Kraus.evalWord]
  | cons p w ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, Kraus.evalWord, ih,
      twoSiteCell, pairTensor, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply]
    simp [Matrix.mul_assoc]

/-- On a ring of even length the state of `twoSiteCell A B` is the sum of the states with the
two-site cells `A i * B j` and `B i * A j`. -/
theorem coeff_twoSiteCell_even (A B : MPTensor α (Fin D)) (w : List (α × α)) :
    coeff (twoSiteCell A B) (w.flatMap fun p => [p.1, p.2]) =
      coeff (pairTensor A B) w + coeff (pairTensor B A) w := by
  simp only [coeff_eq, evalWord_twoSiteCell_even, reindex_apply, trace_submatrix_equiv,
    trace_fromBlocks]

/-- The sign `diag(1, -1)` on the two halves of the bond space. -/
@[expose] def halfSign (D : ℕ) : Matrix (Fin (D + D)) (Fin (D + D)) ℂ :=
  (fromBlocks 1 0 0 (-1)).reindex finSumFinEquiv finSumFinEquiv

theorem halfSign_mul_self : halfSign D * halfSign D = 1 := by
  simp [halfSign, fromBlocks_multiply, submatrix_mul_equiv]

theorem conjTranspose_halfSign : (halfSign D)ᴴ = halfSign D := by
  simp [halfSign, conjTranspose_submatrix, fromBlocks_conjTranspose]

theorem twoSiteCell_mul_halfSign (A B : MPTensor α (Fin D)) (i : α) :
    twoSiteCell A B i * halfSign D = -(halfSign D * twoSiteCell A B i) := by
  simp only [halfSign, twoSiteCell, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply]
  ext k l
  rcases hk : finSumFinEquiv.symm k with k' | k' <;>
    rcases hl : finSumFinEquiv.symm l with l' | l' <;> simp [hk, hl]

/-- On a ring of odd length the state of `twoSiteCell A B` vanishes. -/
theorem coeff_twoSiteCell_odd (A B : MPTensor α (Fin D)) {w : List α} (hw : Odd w.length) :
    coeff (twoSiteCell A B) w = 0 := by
  have h (w : List α) : Kraus.evalWord (twoSiteCell A B) w * halfSign D =
      (-1 : ℂ) ^ w.length • (halfSign D * Kraus.evalWord (twoSiteCell A B) w) := by
    induction w with
    | nil => simp [Kraus.evalWord]
    | cons i w ih =>
      rw [Kraus.evalWord, Matrix.mul_assoc, ih, Matrix.mul_smul, ← Matrix.mul_assoc,
        twoSiteCell_mul_halfSign, List.length_cons, pow_succ]
      simp [Matrix.mul_assoc]
  have h1 := congrArg (fun M => trace (M * halfSign D)) (h w)
  simp only [hw.neg_one_pow, neg_one_smul, Matrix.mul_assoc, halfSign_mul_self, mul_one,
    neg_mul, trace_neg] at h1
  rw [trace_mul_comm, Matrix.mul_assoc, halfSign_mul_self, mul_one] at h1
  rw [coeff_eq]
  exact self_eq_neg.mp h1

/-- The spectrum of the transfer map of `twoSiteCell A B` is symmetric under `λ ↦ -λ`. In
particular, with the eigenvalue `1` it has the eigenvalue `-1`. -/
theorem hasEigenvalue_neg_mapLM_twoSiteCell [Fintype α] (A B : MPTensor α (Fin D)) {μ : ℂ}
    (h : Module.End.HasEigenvalue (Kraus.mapLM (twoSiteCell A B)) μ) :
    Module.End.HasEigenvalue (Kraus.mapLM (twoSiteCell A B)) (-μ) := by
  obtain ⟨X, hX, h0⟩ := h.exists_hasEigenvector
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := halfSign D * X)
    ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun h => h0 ?_⟩
  · have hX' := Module.End.mem_eigenspace_iff.mp hX
    rw [Kraus.mapLM_apply, Kraus.map] at hX' ⊢
    simp only [← Matrix.mul_assoc, twoSiteCell_mul_halfSign]
    simp only [Matrix.mul_assoc, neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]
    simp only [Matrix.mul_assoc] at hX'
    rw [hX', Matrix.mul_smul, neg_smul]
  · rw [← one_mul X, ← halfSign_mul_self, Matrix.mul_assoc, h, mul_zero]

/-! ### Invariant subspaces -/

/-- The vector with the halves `x`, `y`. -/
private noncomputable def halves : ((Fin D → ℂ) × (Fin D → ℂ)) ≃ₗ[ℂ] (Fin (D + D) → ℂ) :=
  (LinearEquiv.sumArrowLequivProdArrow (Fin D) (Fin D) ℂ ℂ).symm.trans
    (LinearEquiv.funCongrLeft ℂ ℂ finSumFinEquiv.symm)

private theorem twoSiteCell_mulVec_halves (A B : MPTensor α (Fin D)) (i : α)
    (p : (Fin D → ℂ) × (Fin D → ℂ)) :
    twoSiteCell A B i *ᵥ halves p = halves (A i *ᵥ p.2, B i *ᵥ p.1) := by
  have h (q : (Fin D → ℂ) × (Fin D → ℂ)) :
      halves q = Sum.elim q.1 q.2 ∘ finSumFinEquiv.symm := by
    ext k; simp [halves, LinearEquiv.funCongrLeft_apply]; rfl
  rw [h, h, twoSiteCell, reindex_apply, submatrix_mulVec_equiv, Function.comp_assoc]
  simp [fromBlocks_mulVec]

private theorem invariant_halves_iff (A B : MPTensor α (Fin D))
    (W : Submodule ℂ (Fin (D + D) → ℂ)) :
    IsInvariantSubmodule (twoSiteCell A B) W ↔
      ∀ i, ∀ p ∈ W.comap (halves (D := D)).toLinearMap,
        (A i *ᵥ p.2, B i *ᵥ p.1) ∈ W.comap (halves (D := D)).toLinearMap := by
  refine forall_congr' fun i => ⟨fun h p hp => ?_, fun h v hv => ?_⟩
  · simpa [twoSiteCell_mulVec_halves] using h _ hp
  · have := h (halves.symm v) (by simpa using hv)
    simpa [← twoSiteCell_mulVec_halves] using this

/-- **Invariant subspaces of a tensor with a two-site unit cell.** If the cells `A i * B j` and
`B i * A j` are normal, the matrices `(0, A i; B i, 0)` have no common nontrivial invariant
subspace if and only if there is no invertible `X` with `B i = X * A i * X` for every `i`. -/
theorem isIrreducibleFamily_twoSiteCell_iff [NeZero D] {A B : MPTensor α (Fin D)}
    (hAB : Kraus.IsNormal (pairTensor A B)) (hBA : Kraus.IsNormal (pairTensor B A)) :
    Kraus.IsIrreducibleFamily (twoSiteCell A B) ↔
      ¬ ∃ X : GL (Fin D) ℂ, ∀ i, B i = X.val * A i * X.val := by
  rw [← Kraus.isIrreducibleAction_iff_isIrreducibleFamily]
  constructor
  · rintro h ⟨X, hX⟩
    let W : Submodule ℂ ((Fin D → ℂ) × (Fin D → ℂ)) := X.val.mulVecLin.graph
    have hW : W = (W.comap halves.symm.toLinearMap).comap (halves (D := D)).toLinearMap := by
      ext p; simp
    have hx (x : Fin D → ℂ) : (0, x) ∈ W ↔ x = 0 := by simp [W, LinearMap.mem_graph_iff]
    have hne : (fun _ => 1 : Fin D → ℂ) ≠ 0 := fun h =>
      one_ne_zero (congrFun h (0 : Fin D))
    have hinv : IsInvariantSubmodule (twoSiteCell A B) (W.comap halves.symm.toLinearMap) := by
      refine (invariant_halves_iff A B _).mpr fun i p hp => ?_
      rw [← hW] at hp ⊢
      simp only [W, LinearMap.mem_graph_iff, mulVecLin_apply] at hp ⊢
      rw [hp, hX i]
      simp [mulVec_mulVec, Matrix.mul_assoc]
    rcases h _ hinv with h | h
    · rw [h] at hW
      have h1 : ((fun _ => 1 : Fin D → ℂ), X.val *ᵥ fun _ => 1) ∈ W := by
        simp [W, LinearMap.mem_graph_iff]
      rw [hW] at h1
      have h2 : ((fun _ => 1 : Fin D → ℂ), X.val *ᵥ fun _ => 1) = 0 := by simpa using h1
      exact hne (congrArg Prod.fst h2)
    · rw [h] at hW
      exact hne ((hx _).mp (hW ▸ Submodule.mem_top))
  · intro hX W hW
    rw [invariant_halves_iff] at hW
    set V := W.comap (halves (D := D)).toLinearMap with hV
    have hiAB := isIrreducibleAction_of_isNormal _ hAB (NeZero.pos D)
    have hiBA := isIrreducibleAction_of_isNormal _ hBA (NeZero.pos D)
    have h2 (i j : α) (p) (hp : p ∈ V) :
        (pairTensor A B (i, j) *ᵥ p.1, pairTensor B A (i, j) *ᵥ p.2) ∈ V := by
      simpa [pairTensor, mulVec_mulVec] using hW i _ (hW j p hp)
    obtain ⟨⟨i, j⟩, hij⟩ := exists_apply_ne_zero_of_isNormal hAB
    have hAi : A i ≠ 0 := fun h => hij (by simp [pairTensor, h])
    have hBj : B j ≠ 0 := fun h => hij (by simp [pairTensor, h])
    have hinl := hiAB (V.comap (LinearMap.inl ℂ _ _)) fun ij x hx => by
      simpa using h2 ij.1 ij.2 _ hx
    have hinr := hiBA (V.comap (LinearMap.inr ℂ _ _)) fun ij x hx => by
      simpa using h2 ij.1 ij.2 _ hx
    have hfst := hiAB (V.map (LinearMap.fst ℂ _ _)) fun ij x hx => by
      obtain ⟨p, hp, rfl⟩ := hx
      exact ⟨_, h2 ij.1 ij.2 p hp, rfl⟩
    have hsnd := hiBA (V.map (LinearMap.snd ℂ _ _)) fun ij x hx => by
      obtain ⟨p, hp, rfl⟩ := hx
      exact ⟨_, h2 ij.1 ij.2 p hp, rfl⟩
    have htop (h1 : V.comap (LinearMap.inl ℂ _ _) = ⊤) (h2 : V.comap (LinearMap.inr ℂ _ _) = ⊤) :
        V = ⊤ := eq_top_iff.mpr fun p _ => by
      have a : (p.1, (0 : Fin D → ℂ)) ∈ V := by
        simpa using (h1 ▸ Submodule.mem_top : p.1 ∈ V.comap (LinearMap.inl ℂ _ _))
      have b : ((0 : Fin D → ℂ), p.2) ∈ V := by
        simpa using (h2 ▸ Submodule.mem_top : p.2 ∈ V.comap (LinearMap.inr ℂ _ _))
      simpa using V.add_mem a b
    have hback : (V = ⊥ → W = ⊥) ∧ (V = ⊤ → W = ⊤) := by
      have hWV : W = V.map (halves (D := D)).toLinearMap := by
        rw [hV, Submodule.map_comap_eq_of_surjective halves.surjective]
      constructor <;> intro h <;> rw [hWV, h]
      · simp
      · rw [Submodule.map_top, LinearEquiv.range]
    rcases hinl with hl | hl
    swap
    · refine .inr (hback.2 (htop hl (hinr.resolve_left fun hr => hBj ?_)))
      refine Matrix.ext_of_mulVec_single fun k => ?_
      have hk : (Pi.single k 1, (0 : Fin D → ℂ)) ∈ V := by
        simpa using (hl ▸ Submodule.mem_top :
          (Pi.single k 1 : Fin D → ℂ) ∈ V.comap (LinearMap.inl ℂ _ _))
      have := hW j _ hk
      have h' : B j *ᵥ Pi.single k 1 ∈ V.comap (LinearMap.inr ℂ _ _) := by simpa using this
      rw [hr] at h'
      simpa using h'
    rcases hinr with hr | hr
    swap
    · refine absurd ?_ hAi
      refine Matrix.ext_of_mulVec_single fun k => ?_
      have hk : ((0 : Fin D → ℂ), Pi.single k 1) ∈ V := by
        simpa using (hr ▸ Submodule.mem_top :
          (Pi.single k 1 : Fin D → ℂ) ∈ V.comap (LinearMap.inr ℂ _ _))
      have h' : A i *ᵥ Pi.single k 1 ∈ V.comap (LinearMap.inl ℂ _ _) := by
        simpa using hW i _ hk
      rw [hl] at h'
      simpa using h'
    have hl0 (x : Fin D → ℂ) (hx : (x, (0 : Fin D → ℂ)) ∈ V) : x = 0 := by
      have : x ∈ V.comap (LinearMap.inl ℂ _ _) := by simpa using hx
      rw [hl] at this; simpa using this
    have hr0 (x : Fin D → ℂ) (hx : ((0 : Fin D → ℂ), x) ∈ V) : x = 0 := by
      have : x ∈ V.comap (LinearMap.inr ℂ _ _) := by simpa using hx
      rw [hr] at this; simpa using this
    rcases hfst with hf | hf
    · refine .inl (hback.1 (eq_bot_iff.mpr fun p hp => ?_))
      have h1 : p.1 = 0 := by
        have := Submodule.mem_map_of_mem (f := LinearMap.fst ℂ _ _) hp
        rw [hf] at this; simpa using this
      have h2 := hr0 p.2 (by rw [← h1]; exact hp)
      simp [Prod.ext_iff, h1, h2]
    rcases hsnd with hs | hs
    · refine .inl (hback.1 (eq_bot_iff.mpr fun p hp => ?_))
      have h1 : p.2 = 0 := by
        have := Submodule.mem_map_of_mem (f := LinearMap.snd ℂ _ _) hp
        rw [hs] at this; simpa using this
      have h2 := hl0 p.1 (by rw [← h1]; exact hp)
      simp [Prod.ext_iff, h1, h2]
    have h1 : Function.Bijective (Prod.fst ∘ V.subtype) := by
      refine ⟨fun ⟨⟨x, y⟩, hp⟩ ⟨⟨x', y'⟩, hq⟩ hpq => ?_, fun x => ?_⟩
      · obtain rfl : x = x' := hpq
        obtain rfl := sub_eq_zero.mp (hr0 (y - y') (by simpa using V.sub_mem hp hq))
        rfl
      · obtain ⟨p, hp, h⟩ := (hf ▸ Submodule.mem_top : x ∈ V.map (LinearMap.fst ℂ _ _))
        exact ⟨⟨p, hp⟩, h⟩
    have h2 : Function.Bijective (Prod.snd ∘ V.subtype) := by
      refine ⟨fun ⟨⟨x, y⟩, hp⟩ ⟨⟨x', y'⟩, hq⟩ hpq => ?_, fun x => ?_⟩
      · obtain rfl : y = y' := hpq
        obtain rfl := sub_eq_zero.mp (hl0 (x - x') (by simpa using V.sub_mem hp hq))
        rfl
      · obtain ⟨p, hp, h⟩ := (hs ▸ Submodule.mem_top : x ∈ V.map (LinearMap.snd ℂ _ _))
        exact ⟨⟨p, hp⟩, h⟩
    obtain ⟨e, he⟩ := V.exists_equiv_eq_graph h1 h2
    have hX' (x : Fin D → ℂ) : LinearMap.toMatrix' e.toLinearMap *ᵥ x = e x := by
      rw [← mulVecLin_apply, LinearMap.mulVecLin_toMatrix']; rfl
    have hu : IsUnit (LinearMap.toMatrix' e.toLinearMap) :=
      LinearMap.isUnit_toMatrix'_iff.mpr ((Module.End.isUnit_iff _).mpr e.bijective)
    refine absurd ⟨hu.unit, fun i => Matrix.ext_of_mulVec_single fun k => ?_⟩ hX
    have hm : (Pi.single k 1, e (Pi.single k 1)) ∈ V := by
      rw [he, LinearMap.mem_graph_iff]; rfl
    have := hW i _ hm
    rw [he, LinearMap.mem_graph_iff] at this
    rw [IsUnit.unit_spec, ← mulVec_mulVec, ← mulVec_mulVec, hX', hX']
    exact this

/-- If the state with the two-site unit cell differs from its translate by one site on some ring,
the matrices `(0, A i; B i, 0)` have no common nontrivial invariant subspace. This is the
statement of arXiv:2011.12127, lines 1223–1227, for two different ground states. -/
theorem isIrreducibleFamily_twoSiteCell_of_mpv_ne [NeZero D] {A B : MPTensor α (Fin D)}
    (hAB : Kraus.IsNormal (pairTensor A B)) (hBA : Kraus.IsNormal (pairTensor B A))
    {N : ℕ} {σ : Fin N → α × α} (hne : mpv (pairTensor A B) σ ≠ mpv (pairTensor B A) σ) :
    Kraus.IsIrreducibleFamily (twoSiteCell A B) := by
  refine (isIrreducibleFamily_twoSiteCell_iff hAB hBA).mpr fun ⟨X, hX⟩ => hne ?_
  have h : GaugeEquiv (pairTensor A B) (pairTensor B A) := ⟨X, fun p => by
    simp only [pairTensor, hX]
    simp [Matrix.mul_assoc]⟩
  exact h.sameMPV N σ

end MPSTensor
