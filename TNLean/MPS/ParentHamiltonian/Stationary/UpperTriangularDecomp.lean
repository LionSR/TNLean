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

private theorem exists_upperTriangular_irreducible_decomp_aux (T : MPSTensor d k) :
    ∃ (m : ℕ) (dim : Fin m → ℕ), (∀ j, 0 < dim j) ∧
      ∃ (V : ∀ j, Matrix (Fin k) (Fin (dim j)) ℂ) (B : ∀ j, MPSTensor d (dim j)),
        (∀ j, (V j)ᴴ * V j = 1) ∧
        (∑ j, V j * (V j)ᴴ) = 1 ∧
        (∀ j s, B j s = (V j)ᴴ * T s * V j) ∧
        (∀ i j, j < i → ∀ s, (V i)ᴴ * T s * V j = 0) ∧
        (∀ j, Kraus.IsIrreducibleFamily (B j)) := by
  classical
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨0, Fin.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
        fun j => j.elim0, Subsingleton.elim _ _, fun j => j.elim0,
        fun i => i.elim0, fun j => j.elim0⟩
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      by_cases hIrr : Kraus.IsIrreducibleFamily T
      · refine ⟨1, fun _ => k, fun _ => hkpos, fun _ => 1, fun _ => T,
          fun _ => by simp, by simp, fun _ _ => by simp,
          fun i j hlt => absurd (Subsingleton.elim i j) (ne_of_gt hlt),
          fun _ => hIrr⟩
      · have hHas : Kraus.HasInvariantProj T := by
          unfold Kraus.IsIrreducibleFamily at hIrr
          exact not_not.mp hIrr
        obtain ⟨k₁, k₂, W₁, W₂, hsum_k, hk₁_pos, hk₂_pos, hW₁iso, hW₂iso, hWsum,
          hCross⟩ := exists_isometry_pair_of_hasInvariantProj hHas
        let T₁ : MPSTensor d k₁ := fun s => W₁ᴴ * T s * W₁
        let T₂ : MPSTensor d k₂ := fun s => W₂ᴴ * T s * W₂
        obtain ⟨m₁, dim₁, hdim₁, V₁, B₁, hiso₁, hcompl₁, hB₁, hut₁, hirr₁⟩ :=
          ih k₁ (by omega) T₁
        obtain ⟨m₂, dim₂, hdim₂, V₂, B₂, hiso₂, hcompl₂, hB₂, hut₂, hirr₂⟩ :=
          ih k₂ (by omega) T₂
        let blocks : Fin (m₁ + m₂) → UTBlock d k :=
          Fin.addCases (fun a => ⟨dim₁ a, W₁ * V₁ a, B₁ a⟩)
            (fun b => ⟨dim₂ b, W₂ * V₂ b, B₂ b⟩)
        have hblL (a : Fin m₁) : blocks (Fin.castAdd m₂ a) = ⟨dim₁ a, W₁ * V₁ a, B₁ a⟩ :=
          Fin.addCases_left a
        have hblR (b : Fin m₂) : blocks (Fin.natAdd m₁ b) = ⟨dim₂ b, W₂ * V₂ b, B₂ b⟩ :=
          Fin.addCases_right b
        refine ⟨m₁ + m₂, fun j => (blocks j).dim, ?_,
          fun j => (blocks j).V, fun j => (blocks j).B, ?_, ?_, ?_, ?_, ?_⟩
        · intro j
          refine Fin.addCases (motive := fun j => 0 < (blocks j).dim)
            (fun a => by rw [hblL]; exact hdim₁ a)
            (fun b => by rw [hblR]; exact hdim₂ b) j
        · intro j
          refine Fin.addCases (motive := fun j => (blocks j).Vᴴ * (blocks j).V = 1)
            (fun a => ?_) (fun b => ?_) j
          · generalize h : blocks (Fin.castAdd m₂ a) = u
            rw [hblL] at h; subst h
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc W₁ᴴ, hW₁iso, Matrix.one_mul, hiso₁ a]
          · generalize h : blocks (Fin.natAdd m₁ b) = u
            rw [hblR] at h; subst h
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc W₂ᴴ, hW₂iso, Matrix.one_mul, hiso₂ b]
        · rw [Fin.sum_univ_add]
          have hL : (∑ a : Fin m₁, (blocks (Fin.castAdd m₂ a)).V *
              (blocks (Fin.castAdd m₂ a)).Vᴴ) = W₁ * W₁ᴴ := by
            have hterm (a : Fin m₁) : (blocks (Fin.castAdd m₂ a)).V *
                (blocks (Fin.castAdd m₂ a)).Vᴴ = W₁ * (V₁ a * (V₁ a)ᴴ) * W₁ᴴ := by
              generalize h : blocks (Fin.castAdd m₂ a) = u
              rw [hblL] at h; subst h
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            simp_rw [hterm]
            rw [← Matrix.sum_mul, ← Matrix.mul_sum, hcompl₁, Matrix.mul_one]
          have hR : (∑ b : Fin m₂, (blocks (Fin.natAdd m₁ b)).V *
              (blocks (Fin.natAdd m₁ b)).Vᴴ) = W₂ * W₂ᴴ := by
            have hterm (b : Fin m₂) : (blocks (Fin.natAdd m₁ b)).V *
                (blocks (Fin.natAdd m₁ b)).Vᴴ = W₂ * (V₂ b * (V₂ b)ᴴ) * W₂ᴴ := by
              generalize h : blocks (Fin.natAdd m₁ b) = u
              rw [hblR] at h; subst h
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            simp_rw [hterm]
            rw [← Matrix.sum_mul, ← Matrix.mul_sum, hcompl₂, Matrix.mul_one]
          rw [hL, hR, hWsum]
        · intro j s
          refine Fin.addCases
            (motive := fun j => (blocks j).B s = (blocks j).Vᴴ * T s * (blocks j).V)
            (fun a => ?_) (fun b => ?_) j
          · generalize h : blocks (Fin.castAdd m₂ a) = u
            rw [hblL] at h; subst h
            simpa only [T₁, Matrix.conjTranspose_mul, Matrix.mul_assoc] using hB₁ a s
          · generalize h : blocks (Fin.natAdd m₁ b) = u
            rw [hblR] at h; subst h
            simpa only [T₂, Matrix.conjTranspose_mul, Matrix.mul_assoc] using hB₂ b s
        · intro i j
          refine Fin.addCases
            (motive := fun i => j < i → ∀ s, (blocks i).Vᴴ * T s * (blocks j).V = 0)
            (fun a => Fin.addCases
              (motive := fun j => j < Fin.castAdd m₂ a →
                ∀ s, (blocks (Fin.castAdd m₂ a)).Vᴴ * T s * (blocks j).V = 0)
              (fun a' hlt s => ?_) (fun b' hlt _ => ?_) j)
            (fun b => Fin.addCases
              (motive := fun j => j < Fin.natAdd m₁ b →
                ∀ s, (blocks (Fin.natAdd m₁ b)).Vᴴ * T s * (blocks j).V = 0)
              (fun a' _ s => ?_) (fun b' hlt s => ?_) j) i
          · have ha : a' < a :=
              Fin.lt_def.mpr (by simpa only [Fin.val_castAdd] using Fin.lt_def.mp hlt)
            generalize h1 : blocks (Fin.castAdd m₂ a) = u1
            generalize h2 : blocks (Fin.castAdd m₂ a') = u2
            rw [hblL] at h1 h2; subst h1; subst h2
            simpa only [T₁, Matrix.conjTranspose_mul, Matrix.mul_assoc] using hut₁ a a' ha s
          · have hval := Fin.lt_def.mp hlt
            simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
            omega
          · generalize h1 : blocks (Fin.natAdd m₁ b) = u1
            generalize h2 : blocks (Fin.castAdd m₂ a') = u2
            rw [hblR] at h1; rw [hblL] at h2; subst h1; subst h2
            simp only [Matrix.conjTranspose_mul]
            calc
              (V₂ b)ᴴ * W₂ᴴ * T s * (W₁ * V₁ a')
                  = (V₂ b)ᴴ * (W₂ᴴ * T s * W₁) * V₁ a' := by simp only [Matrix.mul_assoc]
              _ = 0 := by rw [hCross s, Matrix.mul_zero, Matrix.zero_mul]
          · have hb : b' < b := by
              have hval := Fin.lt_def.mp hlt
              simp only [Fin.val_natAdd] at hval
              exact Fin.lt_def.mpr (by omega)
            generalize h1 : blocks (Fin.natAdd m₁ b) = u1
            generalize h2 : blocks (Fin.natAdd m₁ b') = u2
            rw [hblR] at h1 h2; subst h1; subst h2
            simpa only [T₂, Matrix.conjTranspose_mul, Matrix.mul_assoc] using hut₂ b b' hb s
        · intro j
          refine Fin.addCases (motive := fun j => Kraus.IsIrreducibleFamily (blocks j).B)
            (fun a => ?_) (fun b => ?_) j
          · generalize h : blocks (Fin.castAdd m₂ a) = u
            rw [hblL] at h; subst h
            exact hirr₁ a
          · generalize h : blocks (Fin.natAdd m₁ b) = u
            rw [hblR] at h; subst h
            exact hirr₂ b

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
  obtain ⟨m, dim, hdim, V, B, hiso, hcompl, hB, hut, hirr⟩ :=
    exists_upperTriangular_irreducible_decomp_aux T
  have hproj (j : Fin m) : IsOrthogonalProjection (V j * (V j)ᴴ) := by
    refine ⟨Matrix.isHermitian_mul_conjTranspose_self (V j), ?_⟩
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ (V j), hiso, Matrix.one_mul]
  refine ⟨m, dim, hdim, ?_, V, B, hiso, hcompl, fun i j hij => ?_, hB, hut, hirr⟩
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
