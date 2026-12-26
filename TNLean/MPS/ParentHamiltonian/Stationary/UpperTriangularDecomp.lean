/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.Irreducible.InvariantProjection
public import QICLean.Kraus.Word
public import TNLean.MPS.Tensor
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import TNLean.Algebra.OrthogonalSectors

/-!
# Block-upper-triangular irreducible decomposition and commuting-projection bounds

This module supplies two finite-dimensional algebraic ingredients used to
eliminate transient and off-diagonal blocks of a raw GVBS transfer operator:

* `MPSTensor.exists_upperTriangular_irreducible_decomp`: every finite matrix
  family $T : \operatorname{Fin} d \to M_k(\mathbb{C})$ decomposes via a
  complete orthogonal family of isometries into block-upper-triangular form
  with irreducible diagonal blocks (some of which may be identically zero).
* `MPSTensor.upperTriangular_evalWord`: words of a block-upper-triangular
  tensor remain block-upper-triangular with diagonal blocks equal to the
  diagonal words.
* `MPSTensor.norm_sum_starProjection_apply_le`: if every product of $m$ distinct members
  of a finite commuting family of projections $P_a$ annihilates $v$, then
  $\lVert\sum_a P_a v\rVert \le m \lVert v\rVert$.

Source: Fannes--Nachtergaele--Werner (1992), Lemma 3.5 and Proposition 3.7;
Nachtergaele, arXiv:cond-mat/9410110, Section 3, equations (3.1)--(3.5).
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder MatrixOrder

namespace MPSTensor

variable {d k : ℕ}

/-! ## Block-upper-triangular irreducible decomposition -/

private structure UTBlock (d k : ℕ) where
  dim : ℕ
  V : Matrix (Fin k) (Fin dim) ℂ
  B : MPSTensor d dim

/-- `b` is an irreducible diagonal block of `T`, cut out by an isometry. -/
private def UTBlock.IsBlock (T : MPSTensor d k) (b : UTBlock d k) : Prop :=
  0 < b.dim ∧ b.Vᴴ * b.V = 1 ∧ (∀ s, b.B s = b.Vᴴ * T s * b.V) ∧ Kraus.IsIrreducibleFamily b.B

/-- The projection onto the bond space of a block. -/
private def UTBlock.proj (b : UTBlock d k) : Matrix (Fin k) (Fin k) ℂ :=
  b.V * b.Vᴴ

/-- The corner of `T` from the block `b'` to the block `b` vanishes. -/
private def UTBlock.Corner (T : MPSTensor d k) (b b' : UTBlock d k) : Prop :=
  ∀ s, b.Vᴴ * T s * b'.V = 0

/-- A block of the compression of a tensor by `W`, as a block of the tensor. -/
private def UTBlock.push {k₁ : ℕ} (W : Matrix (Fin k) (Fin k₁) ℂ) (b : UTBlock d k₁) :
    UTBlock d k :=
  ⟨b.dim, W * b.V, b.B⟩

private theorem UTBlock.IsBlock.push {k₁ : ℕ} {T : MPSTensor d k} {W : Matrix (Fin k) (Fin k₁) ℂ}
    (hW : Wᴴ * W = 1) {b : UTBlock d k₁} (h : b.IsBlock fun s ↦ Wᴴ * T s * W) :
    (b.push W).IsBlock T := by
  obtain ⟨hdim, hiso, hB, hirr⟩ := h
  refine ⟨hdim, ?_, fun s ↦ ?_, hirr⟩
  · change (W * b.V)ᴴ * (W * b.V) = 1
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hW, Matrix.one_mul, hiso]
  · change b.B s = (W * b.V)ᴴ * T s * (W * b.V)
    simp only [hB, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- A nontrivial invariant projection splits the bond space into two orthogonal isometric summands
of positive dimension, with the lower off-diagonal corner of every matrix equal to zero. -/
private theorem exists_isometry_pair_of_hasInvariantProj {T : MPSTensor d k}
    (hT : Kraus.HasInvariantProj T) :
    ∃ (k₁ k₂ : ℕ) (W₁ : Matrix (Fin k) (Fin k₁) ℂ) (W₂ : Matrix (Fin k) (Fin k₂) ℂ),
      k₁ + k₂ = k ∧ 0 < k₁ ∧ 0 < k₂ ∧ W₁ᴴ * W₁ = 1 ∧ W₂ᴴ * W₂ = 1 ∧
        W₁ * W₁ᴴ + W₂ * W₂ᴴ = 1 ∧ ∀ s, W₂ᴴ * T s * W₁ = 0 := by
  obtain ⟨P, hProj, hP0, hP1, hLower⟩ := hT
  obtain ⟨k₁, W₁, hW₁iso, hW₁proj⟩ := hProj.exists_range_isometry
  obtain ⟨k₂, W₂, hW₂iso, hW₂proj⟩ := hProj.one_sub.exists_range_isometry
  have hsum_k : k₁ + k₂ = k := by
    have htr1 : Matrix.trace P = (k₁ : ℂ) := by
      rw [← hW₁proj, Matrix.trace_mul_comm, hW₁iso, Matrix.trace_one, Fintype.card_fin]
    have htr2 : Matrix.trace (1 - P) = (k₂ : ℂ) := by
      rw [← hW₂proj, Matrix.trace_mul_comm, hW₂iso, Matrix.trace_one, Fintype.card_fin]
    have hsumC : ((k₁ + k₂ : ℕ) : ℂ) = (k : ℂ) := by
      push_cast
      rw [← htr1, ← htr2, ← Matrix.trace_add, add_sub_cancel, Matrix.trace_one,
        Fintype.card_fin]
    exact Nat.cast_injective hsumC
  have hk₁_pos : 0 < k₁ := by
    by_contra h
    have h0 : k₁ = 0 := Nat.eq_zero_of_not_pos h
    subst h0
    apply hP0
    rw [← hW₁proj]
    ext a b
    simp [Matrix.mul_apply]
  have hk₂_pos : 0 < k₂ := by
    by_contra h
    have h0 : k₂ = 0 := Nat.eq_zero_of_not_pos h
    subst h0
    apply hP1
    have h1P : (1 : Matrix (Fin k) (Fin k) ℂ) - P = 0 := by
      rw [← hW₂proj]
      ext a b
      simp [Matrix.mul_apply]
    exact (sub_eq_zero.mp h1P).symm
  have hPW₁ : P * W₁ = W₁ := by
    rw [← hW₁proj, Matrix.mul_assoc, hW₁iso, Matrix.mul_one]
  have hQW₂ : (1 - P) * W₂ = W₂ := by
    rw [← hW₂proj, Matrix.mul_assoc, hW₂iso, Matrix.mul_one]
  have hW₂Q : W₂ᴴ * (1 - P) = W₂ᴴ := by
    have h := congrArg Matrix.conjTranspose hQW₂
    rw [Matrix.conjTranspose_mul, hProj.one_sub.1.eq] at h
    exact h
  have hCross (s : Fin d) : W₂ᴴ * T s * W₁ = 0 := by
    rw [← hW₂Q, ← hPW₁]
    calc
      W₂ᴴ * (1 - P) * T s * (P * W₁)
          = W₂ᴴ * ((1 - P) * T s * P) * W₁ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hLower s, Matrix.mul_zero, Matrix.zero_mul]
  exact ⟨k₁, k₂, W₁, W₂, hsum_k, hk₁_pos, hk₂_pos, hW₁iso, hW₂iso,
    by rw [hW₁proj, hW₂proj, add_sub_cancel], hCross⟩

private theorem UTBlock.corner_push {k₁ k₂ : ℕ} {T : MPSTensor d k}
    {W : Matrix (Fin k) (Fin k₁) ℂ} {W' : Matrix (Fin k) (Fin k₂) ℂ} {b : UTBlock d k₁}
    {b' : UTBlock d k₂} (h : ∀ s, b.Vᴴ * (Wᴴ * T s * W') * b'.V = 0) :
    (b.push W).Corner T (b'.push W') := fun s ↦ by
  change (W * b.V)ᴴ * T s * (W' * b'.V) = 0
  simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using h s

private theorem exists_upperTriangular_irreducible_decomp_aux (T : MPSTensor d k) :
    ∃ (m : ℕ) (b : Fin m → UTBlock d k), (∀ j, (b j).IsBlock T) ∧
      (∑ j, (b j).proj) = 1 ∧ ∀ i j, j < i → (b i).Corner T (b j) := by
  classical
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact ⟨0, Fin.elim0, fun j => j.elim0, Subsingleton.elim _ _, fun i => i.elim0⟩
    by_cases hIrr : Kraus.IsIrreducibleFamily T
    · exact ⟨1, fun _ => ⟨k, 1, T⟩, fun _ => ⟨hkpos, by simp, by simp, hIrr⟩,
        by simp [UTBlock.proj],
        fun i j hlt => absurd (Subsingleton.elim i j) hlt.ne'⟩
    obtain ⟨k₁, k₂, W₁, W₂, hsum_k, hk₁_pos, hk₂_pos, hW₁iso, hW₂iso, hWsum, hCross⟩ :=
      exists_isometry_pair_of_hasInvariantProj (not_not.mp hIrr)
    obtain ⟨m₁, b₁, hb₁, hcompl₁, hut₁⟩ := ih k₁ (by omega) fun s => W₁ᴴ * T s * W₁
    obtain ⟨m₂, b₂, hb₂, hcompl₂, hut₂⟩ := ih k₂ (by omega) fun s => W₂ᴴ * T s * W₂
    have hproj {k₁ m₁ : ℕ} (W : Matrix (Fin k) (Fin k₁) ℂ) {b : Fin m₁ → UTBlock d k₁}
        (h : (∑ j, (b j).proj) = 1) : ∑ j, ((b j).push W).proj = W * Wᴴ := by
      calc _ = ∑ j, W * (b j).V * (W * (b j).V)ᴴ := rfl
        _ = W * (∑ j, (b j).proj) * Wᴴ := by
            simp only [UTBlock.proj, Matrix.conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul,
              Matrix.mul_assoc]
        _ = _ := by rw [h, Matrix.mul_one]
    refine ⟨m₁ + m₂, Fin.append (fun a => (b₁ a).push W₁) fun a => (b₂ a).push W₂, ?_, ?_, ?_⟩
    · rw [Fin.forall_fin_add]
      simp only [Fin.append_left, Fin.append_right]
      exact ⟨fun a => (hb₁ a).push hW₁iso, fun a => (hb₂ a).push hW₂iso⟩
    · simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]
      rw [hproj W₁ hcompl₁, hproj W₂ hcompl₂, hWsum]
    · simp only [Fin.forall_fin_add, Fin.append_left, Fin.append_right]
      refine ⟨fun a => ⟨fun a' hlt => UTBlock.corner_push (hut₁ a a' ?_), fun a' hlt => ?_⟩,
        fun a => ⟨fun a' _ => UTBlock.corner_push fun s => ?_,
          fun a' hlt => UTBlock.corner_push (hut₂ a a' ?_)⟩⟩
      · rw [Fin.lt_def] at hlt ⊢
        simpa using hlt
      · simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hlt
        omega
      · rw [hCross s, Matrix.mul_zero, Matrix.zero_mul]
      · rw [Fin.lt_def] at hlt ⊢
        simpa using hlt

/-- Every finite MPS tensor admits a complete orthogonal isometric decomposition
into block-upper-triangular form with irreducible diagonal blocks (some of which
may be identically zero). -/
theorem exists_upperTriangular_irreducible_decomp (T : MPSTensor d k) :
    ∃ (m : ℕ) (dim : Fin m → ℕ), (∀ j, 0 < dim j) ∧ (∑ j, dim j) = k ∧
      ∃ (V : ∀ j, Matrix (Fin k) (Fin (dim j)) ℂ) (B : ∀ j, MPSTensor d (dim j)),
        (∀ j, (V j)ᴴ * V j = 1) ∧
        (∑ j, V j * (V j)ᴴ) = 1 ∧
        (∀ i j, i ≠ j → (V i)ᴴ * V j = 0) ∧
        (∀ j s, B j s = (V j)ᴴ * T s * V j) ∧
        (∀ i j, j < i → ∀ s, (V i)ᴴ * T s * V j = 0) ∧
        (∀ j, Kraus.IsIrreducibleFamily (B j)) := by
  obtain ⟨m, b, hb, hcompl, hut⟩ := exists_upperTriangular_irreducible_decomp_aux T
  let V j := (b j).V
  replace hcompl : (∑ j, V j * (V j)ᴴ) = 1 := hcompl
  have hiso (j : Fin m) : (V j)ᴴ * V j = 1 := (hb j).2.1
  have hproj (j : Fin m) : IsOrthogonalProjection (V j * (V j)ᴴ) := by
    refine ⟨Matrix.isHermitian_mul_conjTranspose_self (V j), ?_⟩
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ (V j), hiso, Matrix.one_mul]
  refine ⟨m, fun j => (b j).dim, fun j => (hb j).1, ?_, V, fun j => (b j).B, hiso, hcompl,
    fun i j hij => ?_, fun j => (hb j).2.2.1, hut, fun j => (hb j).2.2.2⟩
  · have h := congrArg Matrix.trace hcompl
    simp only [Matrix.trace_sum, Matrix.trace_mul_comm (V _), hiso, Matrix.trace_one,
      Fintype.card_fin] at h
    exact_mod_cast h
  · have h := Matrix.mul_eq_zero_of_isOrthogonalProjection_of_sum_eq_one hproj hcompl hij
    calc (V i)ᴴ * V j
        = ((V i)ᴴ * V i) * (V i)ᴴ * (V j * ((V j)ᴴ * V j)) := by
          rw [hiso, hiso, Matrix.one_mul, Matrix.mul_one]
      _ = (V i)ᴴ * (V i * (V i)ᴴ * (V j * (V j)ᴴ)) * V j := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h, Matrix.mul_zero, Matrix.zero_mul]

/-- Words of a block-upper-triangular tensor remain block-upper-triangular, and
their diagonal blocks equal the words of the diagonal tensors. -/
theorem upperTriangular_evalWord {m : ℕ} {dim : Fin m → ℕ}
    (T : MPSTensor d k) (V : ∀ j, Matrix (Fin k) (Fin (dim j)) ℂ)
    (B : ∀ j, MPSTensor d (dim j))
    (hIso : ∀ j, (V j)ᴴ * V j = 1) (hCompl : (∑ j, V j * (V j)ᴴ) = 1)
    (hOrth : ∀ i j, i ≠ j → (V i)ᴴ * V j = 0)
    (hDiag : ∀ j s, B j s = (V j)ᴴ * T s * V j)
    (hUT : ∀ i j, j < i → ∀ s, (V i)ᴴ * T s * V j = 0)
    (w : List (Fin d)) :
    (∀ i j, j < i → (V i)ᴴ * Kraus.evalWord T w * V j = 0) ∧
    (∀ i, (V i)ᴴ * Kraus.evalWord T w * V i = Kraus.evalWord (B i) w) := by
  induction w with
  | nil =>
    constructor
    · intro i j hji
      simp [Kraus.evalWord_nil, hOrth i j (ne_of_gt hji)]
    · intro i
      simp [Kraus.evalWord_nil, hIso i]
  | cons s ws ih =>
    have hsplit : ∀ i j,
        (V i)ᴴ * Kraus.evalWord T (s :: ws) * V j =
          ∑ u : Fin m, ((V i)ᴴ * T s * V u) * ((V u)ᴴ * Kraus.evalWord T ws * V j) := by
      intro i j
      rw [Kraus.evalWord_cons]
      calc
        (V i)ᴴ * (T s * Kraus.evalWord T ws) * V j
            = (V i)ᴴ * T s * (∑ u : Fin m, V u * (V u)ᴴ) * Kraus.evalWord T ws * V j := by
              rw [hCompl, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = ∑ u : Fin m, ((V i)ᴴ * T s * V u) * ((V u)ᴴ * Kraus.evalWord T ws * V j) := by
              rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mul]
              refine Finset.sum_congr rfl fun u _ => by simp only [Matrix.mul_assoc]
    constructor
    · intro i j hji
      rw [hsplit]
      refine Finset.sum_eq_zero fun u _ => ?_
      by_cases hui : u < i
      · rw [hUT i u hui s, Matrix.zero_mul]
      · have hju : j < u := lt_of_lt_of_le hji (not_lt.mp hui)
        rw [ih.1 u j hju, Matrix.mul_zero]
    · intro i
      rw [hsplit, Kraus.evalWord_cons]
      rw [Finset.sum_eq_single i]
      · rw [← hDiag i s, ih.2 i]
      · intro u _ hui
        rcases lt_or_gt_of_ne hui with hlt | hgt
        · rw [hUT i u hlt s, Matrix.zero_mul]
        · rw [ih.1 u i hgt, Matrix.mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h

/-! ## Counting bound for commuting projections -/

/-- Let $P_a$ be pairwise commuting orthogonal projections such that every product of $m$
distinct ones among $a\in T$ annihilates $v$. Then
$\lVert\sum_{a\in T}P_av\rVert\le m\lVert v\rVert$.

By induction on $m$: the vector $P_av$ is annihilated by the products of $m-1$ distinct
projections other than $P_a$, so $N=\sum_{a\in T}P_a$ satisfies
$\lVert NP_av\rVert\le m\lVert P_av\rVert$. Since $N$ commutes with each $P_a$,
$\lVert Nv\rVert^2=\sum_a\langle P_av,NP_av\rangle\le m\sum_a\lVert P_av\rVert^2
=m\langle Nv,v\rangle\le m\lVert Nv\rVert\lVert v\rVert$. -/
theorem norm_sum_starProjection_apply_le {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {P : ι → E →L[ℂ] E}
    (hProj : ∀ a, IsStarProjection (P a)) (hComm : ∀ a b, Commute (P a) (P b))
    (m : ℕ) (T : Finset ι) (v : E)
    (hKill : ∀ l : List ι, l.Nodup → (∀ a ∈ l, a ∈ T) → l.length = m →
      (l.map P).prod v = 0) :
    ‖∑ a ∈ T, P a v‖ ≤ m * ‖v‖ := by
  classical
  induction m generalizing T v with
  | zero =>
    have hv : v = 0 := by simpa using hKill [] List.nodup_nil (by simp) rfl
    simp [hv]
  | succ m ih =>
    have hIdem (a : ι) (x : E) : P a (P a x) = P a x :=
      congrArg (fun F : E →L[ℂ] E ↦ F x) (hProj a).isIdempotentElem.eq
    have hSelf (a : ι) (x y : E) : inner ℂ (P a x) y = inner ℂ x (P a y) :=
      (hProj a).isSelfAdjoint.isSymmetric x y
    have hStep (a : ι) (ha : a ∈ T) :
        ‖∑ b ∈ T, P b (P a v)‖ ≤ (m + 1 : ℕ) * ‖P a v‖ := by
      have h := ih (T.erase a) (P a v) fun l hl hlT hlen ↦ by
        have := hKill (l ++ [a])
          (hl.append (List.nodup_singleton a) (List.disjoint_singleton.mpr fun h ↦
            Finset.notMem_erase a T (hlT a h)))
          (fun b hb ↦ (List.mem_append.mp hb).elim (fun h ↦ Finset.mem_of_mem_erase (hlT b h))
            fun h ↦ List.mem_singleton.mp h ▸ ha) (by simp [hlen])
        simpa using this
      rw [← Finset.sum_erase_add _ _ ha, hIdem]
      calc _ ≤ _ := norm_add_le _ _
        _ ≤ m * ‖P a v‖ + ‖P a v‖ := by gcongr
        _ = _ := by push_cast; ring
    set w := ∑ a ∈ T, P a v with hw
    have hTerm (a : ι) (ha : a ∈ T) :
        (inner ℂ (P a v) w).re ≤ (m + 1 : ℕ) * (inner ℂ (P a v) v).re := by
      have hwa : P a w = ∑ b ∈ T, P b (P a v) := by
        rw [hw, map_sum]
        exact Finset.sum_congr rfl fun b _ ↦
          congrArg (fun F : E →L[ℂ] E ↦ F v) (hComm a b).eq
      calc (inner ℂ (P a v) w).re = (inner ℂ (P a v) (P a w)).re := by rw [← hSelf, hIdem]
        _ ≤ ‖P a v‖ * ‖P a w‖ := re_inner_le_norm (𝕜 := ℂ) _ _
        _ ≤ ‖P a v‖ * ((m + 1 : ℕ) * ‖P a v‖) := by rw [hwa]; gcongr; exact hStep a ha
        _ = (m + 1 : ℕ) * (inner ℂ (P a v) v).re := by
          have h : (inner ℂ (P a v) v).re = ‖P a v‖ ^ 2 := by
            rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (P a v), ← hSelf, hIdem]
            rfl
          rw [h]; ring
    have hSq : ‖w‖ ^ 2 ≤ (m + 1 : ℕ) * (‖w‖ * ‖v‖) := by
      calc ‖w‖ ^ 2 = ∑ a ∈ T, (inner ℂ (P a v) w).re := by
            rw [← Complex.re_sum, ← sum_inner, ← hw]
            exact (inner_self_eq_norm_sq (𝕜 := ℂ) w).symm
        _ ≤ ∑ a ∈ T, (m + 1 : ℕ) * (inner ℂ (P a v) v).re := Finset.sum_le_sum hTerm
        _ = (m + 1 : ℕ) * (inner ℂ w v).re := by
            rw [← Finset.mul_sum, ← Complex.re_sum, ← sum_inner]
        _ ≤ _ := by gcongr; exact re_inner_le_norm (𝕜 := ℂ) _ _
    rcases (norm_nonneg w).eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · nlinarith

end MPSTensor
