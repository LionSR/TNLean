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
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order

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
* `MPSTensor.commuting_starProjections_sum_inner_le`: if pairwise commuting
  star projections $P_0, \dots, P_{q-1}$ have every $m$-fold product
  annihilating $v$, then $\operatorname{Re} \langle (\sum_a P_a) v, v \rangle \le m \|v\|^2$.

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
        W₁ * W₁ᴴ + W₂ * W₂ᴴ = 1 ∧ W₂ᴴ * W₁ = 0 ∧ W₁ᴴ * W₂ = 0 ∧
        ∀ s, W₂ᴴ * T s * W₁ = 0 := by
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
  have hW₁P : W₁ᴴ * P = W₁ᴴ := by
    have h := congrArg Matrix.conjTranspose hPW₁
    rw [Matrix.conjTranspose_mul, hProj.1.eq] at h
    exact h
  have hQP : (1 - P) * P = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, hProj.2, sub_self]
  have hPQ : P * (1 - P) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, hProj.2, sub_self]
  have hW₂W₁ : W₂ᴴ * W₁ = 0 := by
    rw [← hW₂Q, ← hPW₁, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - P), hQP,
      Matrix.zero_mul, Matrix.mul_zero]
  have hW₁W₂ : W₁ᴴ * W₂ = 0 := by
    rw [← hW₁P, ← hQW₂, Matrix.mul_assoc, ← Matrix.mul_assoc P, hPQ,
      Matrix.zero_mul, Matrix.mul_zero]
  have hCross (s : Fin d) : W₂ᴴ * T s * W₁ = 0 := by
    rw [← hW₂Q, ← hPW₁]
    calc
      W₂ᴴ * (1 - P) * T s * (P * W₁)
          = W₂ᴴ * ((1 - P) * T s * P) * W₁ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hLower s, Matrix.mul_zero, Matrix.zero_mul]
  exact ⟨k₁, k₂, W₁, W₂, hsum_k, hk₁_pos, hk₂_pos, hW₁iso, hW₂iso,
    by rw [hW₁proj, hW₂proj, add_sub_cancel], hW₂W₁, hW₁W₂, hCross⟩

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
  classical
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨0, Fin.elim0, fun j => j.elim0, by simp, fun j => j.elim0, fun j => j.elim0,
        fun j => j.elim0, Subsingleton.elim _ _, fun i => i.elim0, fun j => j.elim0,
        fun i => i.elim0, fun j => j.elim0⟩
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      by_cases hIrr : Kraus.IsIrreducibleFamily T
      · refine ⟨1, fun _ => k, fun _ => hkpos, by simp, fun _ => 1, fun _ => T,
          fun _ => by simp, by simp, fun i j hij => absurd (Subsingleton.elim i j) hij,
          fun _ _ => by simp, fun i j hlt => absurd (Subsingleton.elim i j) (ne_of_gt hlt),
          fun _ => hIrr⟩
      · have hHas : Kraus.HasInvariantProj T := by
          unfold Kraus.IsIrreducibleFamily at hIrr
          exact not_not.mp hIrr
        obtain ⟨k₁, k₂, W₁, W₂, hsum_k, hk₁_pos, hk₂_pos, hW₁iso, hW₂iso, hWsum, hW₂W₁, hW₁W₂,
          hCross⟩ := exists_isometry_pair_of_hasInvariantProj hHas
        let T₁ : MPSTensor d k₁ := fun s => W₁ᴴ * T s * W₁
        let T₂ : MPSTensor d k₂ := fun s => W₂ᴴ * T s * W₂
        obtain ⟨m₁, dim₁, hdim₁, hsum₁, V₁, B₁, hiso₁, hcompl₁, horth₁, hB₁, hut₁, hirr₁⟩ :=
          ih k₁ (by omega) T₁
        obtain ⟨m₂, dim₂, hdim₂, hsum₂, V₂, B₂, hiso₂, hcompl₂, horth₂, hB₂, hut₂, hirr₂⟩ :=
          ih k₂ (by omega) T₂
        let blocks : Fin (m₁ + m₂) → UTBlock d k :=
          Fin.addCases (fun a => ⟨dim₁ a, W₁ * V₁ a, B₁ a⟩)
            (fun b => ⟨dim₂ b, W₂ * V₂ b, B₂ b⟩)
        have hblL (a : Fin m₁) : blocks (Fin.castAdd m₂ a) = ⟨dim₁ a, W₁ * V₁ a, B₁ a⟩ :=
          Fin.addCases_left a
        have hblR (b : Fin m₂) : blocks (Fin.natAdd m₁ b) = ⟨dim₂ b, W₂ * V₂ b, B₂ b⟩ :=
          Fin.addCases_right b
        refine ⟨m₁ + m₂, fun j => (blocks j).dim, ?_, ?_,
          fun j => (blocks j).V, fun j => (blocks j).B, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro j
          refine Fin.addCases (motive := fun j => 0 < (blocks j).dim)
            (fun a => by rw [hblL]; exact hdim₁ a)
            (fun b => by rw [hblR]; exact hdim₂ b) j
        · rw [Fin.sum_univ_add]
          simp only [hblL, hblR, hsum₁, hsum₂, hsum_k]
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
        · intro i j
          refine Fin.addCases
            (motive := fun i => i ≠ j → (blocks i).Vᴴ * (blocks j).V = 0)
            (fun a => Fin.addCases
              (motive := fun j => Fin.castAdd m₂ a ≠ j →
                (blocks (Fin.castAdd m₂ a)).Vᴴ * (blocks j).V = 0)
              (fun a' hne => ?_) (fun b' _ => ?_) j)
            (fun b => Fin.addCases
              (motive := fun j => Fin.natAdd m₁ b ≠ j →
                (blocks (Fin.natAdd m₁ b)).Vᴴ * (blocks j).V = 0)
              (fun a' _ => ?_) (fun b' hne => ?_) j) i
          · have ha : a ≠ a' := fun h => hne (by subst h; rfl)
            generalize h1 : blocks (Fin.castAdd m₂ a) = u1
            generalize h2 : blocks (Fin.castAdd m₂ a') = u2
            rw [hblL] at h1 h2; subst h1; subst h2
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc W₁ᴴ, hW₁iso, Matrix.one_mul, horth₁ a a' ha]
          · generalize h1 : blocks (Fin.castAdd m₂ a) = u1
            generalize h2 : blocks (Fin.natAdd m₁ b') = u2
            rw [hblL] at h1; rw [hblR] at h2; subst h1; subst h2
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc W₁ᴴ, hW₁W₂, Matrix.zero_mul, Matrix.mul_zero]
          · generalize h1 : blocks (Fin.natAdd m₁ b) = u1
            generalize h2 : blocks (Fin.castAdd m₂ a') = u2
            rw [hblR] at h1; rw [hblL] at h2; subst h1; subst h2
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc W₂ᴴ, hW₂W₁, Matrix.zero_mul, Matrix.mul_zero]
          · have hb : b ≠ b' := fun h => hne (by subst h; rfl)
            generalize h1 : blocks (Fin.natAdd m₁ b) = u1
            generalize h2 : blocks (Fin.natAdd m₁ b') = u2
            rw [hblR] at h1 h2; subst h1; subst h2
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc W₂ᴴ, hW₂iso, Matrix.one_mul, horth₂ b b' hb]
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

/-! ## Commuting-projection Finset bound -/

section CommutingProjections

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Ordered product of a finite family of square matrices. -/
def listCommProd {q : ℕ} (F : Fin q → Matrix α α ℂ) : Matrix α α ℂ :=
  (List.ofFn F).prod

/-- Product of the projections in a subset `S` of a commuting projection family. -/
def subsetProj {q : ℕ} (P : Fin q → Matrix α α ℂ) (S : Finset (Fin q)) : Matrix α α ℂ :=
  listCommProd fun a => if a ∈ S then P a else 1

private def atomProj {q : ℕ} (P : Fin q → Matrix α α ℂ) (A : Finset (Fin q)) :
    Matrix α α ℂ :=
  listCommProd fun a => if a ∈ A then P a else 1 - P a

private theorem commute_list_prod {M : Matrix α α ℂ} {l : List (Matrix α α ℂ)}
    (h : ∀ X ∈ l, Commute M X) : Commute M l.prod := by
  induction l with
  | nil => exact Commute.one_right M
  | cons X xs ih =>
    rw [List.prod_cons]
    exact (h X List.mem_cons_self).mul_right
      (ih fun Y hY => h Y (List.mem_cons_of_mem _ hY))

private theorem commute_listCommProd {q : ℕ} {M : Matrix α α ℂ}
    {F : Fin q → Matrix α α ℂ} (h : ∀ a, Commute M (F a)) :
    Commute M (listCommProd F) :=
  commute_list_prod fun X hX => by
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hX
    exact h a

/-- Pointwise multiplication of ordered products of pairwise commuting families. -/
theorem listCommProd_mul_listCommProd {q : ℕ}
    {F G : Fin q → Matrix α α ℂ}
    (hComm : ∀ a b, Commute (F a) (G b)) :
    listCommProd F * listCommProd G = listCommProd (fun a => F a * G a) := by
  induction q with
  | zero => simp [listCommProd]
  | succ q ih =>
    simp only [listCommProd, List.ofFn_succ, List.prod_cons]
    have h1 : Commute (List.ofFn fun i : Fin q => F i.succ).prod (G 0) :=
      (commute_listCommProd (F := fun i : Fin q => F i.succ) fun a => (hComm a.succ 0).symm).symm
    calc
      F 0 * (List.ofFn fun i : Fin q => F i.succ).prod *
          (G 0 * (List.ofFn fun i : Fin q => G i.succ).prod)
          = F 0 * ((List.ofFn fun i : Fin q => F i.succ).prod * G 0) *
              (List.ofFn fun i : Fin q => G i.succ).prod := by
            simp only [Matrix.mul_assoc]
      _ = F 0 * (G 0 * (List.ofFn fun i : Fin q => F i.succ).prod) *
              (List.ofFn fun i : Fin q => G i.succ).prod := by
            rw [h1.eq]
      _ = F 0 * G 0 * ((List.ofFn fun i : Fin q => F i.succ).prod *
              (List.ofFn fun i : Fin q => G i.succ).prod) := by
            simp only [Matrix.mul_assoc]
      _ = F 0 * G 0 * (List.ofFn fun a : Fin q => F a.succ * G a.succ).prod := by
            rw [show (List.ofFn fun i : Fin q => F i.succ).prod *
                (List.ofFn fun i : Fin q => G i.succ).prod =
                (List.ofFn fun a : Fin q => F a.succ * G a.succ).prod from
              ih (fun a b => hComm a.succ b.succ)]

private theorem conjTranspose_listCommProd {q : ℕ} {F : Fin q → Matrix α α ℂ}
    (hHerm : ∀ a, (F a)ᴴ = F a) (hComm : ∀ a b, Commute (F a) (F b)) :
    (listCommProd F)ᴴ = listCommProd F := by
  induction q with
  | zero => simp [listCommProd]
  | succ q ih =>
    simp only [listCommProd, List.ofFn_succ, List.prod_cons, Matrix.conjTranspose_mul, hHerm 0]
    rw [show (List.ofFn fun i : Fin q => F i.succ).prodᴴ =
        (List.ofFn fun i : Fin q => F i.succ).prod from
      ih (fun a => hHerm a.succ) (fun a b => hComm a.succ b.succ)]
    exact (commute_listCommProd (F := fun i : Fin q => F i.succ) fun a => hComm 0 a.succ).symm.eq

private theorem listCommProd_eq_zero_of_exists_zero {q : ℕ} {F : Fin q → Matrix α α ℂ}
    (a : Fin q) (ha : F a = 0) : listCommProd F = 0 := by
  have hmem : (0 : Matrix α α ℂ) ∈ List.ofFn F := ha ▸ List.mem_ofFn.mpr ⟨a, rfl⟩
  exact List.prod_eq_zero hmem

private theorem subsetProj_singleton {q : ℕ} (P : Fin q → Matrix α α ℂ) (a : Fin q) :
    subsetProj P {a} = P a := by
  simp only [subsetProj, listCommProd]
  induction q with
  | zero => exact a.elim0
  | succ q ih =>
    rw [List.ofFn_succ, List.prod_cons]
    refine Fin.cases ?_ (fun i => ?_) a
    · simp only [Finset.mem_singleton, ite_true]
      have hones : (List.ofFn fun b : Fin q =>
          if b.succ = 0 then P b.succ else (1 : Matrix α α ℂ)) = List.replicate q 1 := by
        apply List.ext_getElem <;> simp
      rw [hones, List.prod_replicate, one_pow, Matrix.mul_one]
    · simp only [Finset.mem_singleton, (Fin.succ_ne_zero i).symm, ite_false, Matrix.one_mul]
      simpa [Fin.succ_inj] using ih (P ∘ Fin.succ) i

/-- Factoring out one member of a subset product of commuting projections. -/
theorem subsetProj_eq_mul_proj {q : ℕ} {P : Fin q → Matrix α α ℂ}
    (hComm : ∀ a b, Commute (P a) (P b)) {S : Finset (Fin q)} {a : Fin q} (ha : a ∈ S) :
    subsetProj P S = subsetProj P (S.erase a) * P a := by
  rw [← subsetProj_singleton P a, subsetProj, subsetProj, subsetProj,
    listCommProd_mul_listCommProd]
  · congr 1
    funext b
    by_cases hba : b = a
    · subst hba; simp [ha]
    · simp [hba]
  · intro b c
    split_ifs
    · exact hComm b c
    · exact Commute.one_right _
    · exact Commute.one_left _
    · exact Commute.one_left _

private theorem sum_atomProj {q : ℕ} (P : Fin q → Matrix α α ℂ) :
    (∑ A : Finset (Fin q), atomProj P A) = 1 := by
  induction q with
  | zero =>
    rw [Fintype.sum_unique]
    simp [atomProj, listCommProd]
  | succ q ih =>
    let e : Finset (Fin (q + 1)) ≃ Bool × Finset (Fin q) :=
      { toFun := fun A => (0 ∈ A, A.preimage Fin.succ (Fin.succ_injective q).injOn)
        invFun := fun p =>
          let B := p.2.map ⟨Fin.succ, Fin.succ_injective q⟩
          if p.1 then insert 0 B else B
        left_inv := fun A => by
          ext x
          refine Fin.cases ?_ (fun i => ?_) x
          · by_cases h0 : (0 : Fin (q + 1)) ∈ A <;> simp [h0]
          · by_cases h0 : (0 : Fin (q + 1)) ∈ A <;> simp [h0]
        right_inv := fun ⟨b, B⟩ => by
          ext
          · cases b <;> simp
          · cases b <;> simp }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Fintype.sum_bool]
    have hT (B : Finset (Fin q)) :
        atomProj P (e.symm (true, B)) = P 0 * atomProj (P ∘ Fin.succ) B := by
      simp only [atomProj, listCommProd, List.ofFn_succ, List.prod_cons, e,
        Equiv.coe_fn_symm_mk, ite_true, Finset.mem_insert_self]
      congr 2
      ext i
      simp
    have hF (B : Finset (Fin q)) :
        atomProj P (e.symm (false, B)) = (1 - P 0) * atomProj (P ∘ Fin.succ) B := by
      simp only [atomProj, listCommProd, List.ofFn_succ, List.prod_cons, e,
        Equiv.coe_fn_symm_mk, Bool.false_eq_true, ite_false, Finset.mem_map,
        Function.Embedding.coeFn_mk, Fin.succ_ne_zero, and_false, exists_false]
      congr 2
      ext i
      simp
    simp_rw [hT, hF]
    rw [← Matrix.mul_sum, ← Matrix.mul_sum, ih, Matrix.mul_one, Matrix.mul_one, add_sub_cancel]

private theorem commute_proj_piece {q : ℕ} {P : Fin q → Matrix α α ℂ}
    (hComm : ∀ a b, Commute (P a) (P b)) (a b : Fin q) (p₁ p₂ : Prop)
    [Decidable p₁] [Decidable p₂] :
    Commute (if p₁ then P a else 1 - P a) (if p₂ then P b else 1 - P b) := by
  split_ifs
  · exact hComm a b
  · exact (Commute.one_right _).sub_right (hComm a b)
  · exact (Commute.one_left _).sub_left (hComm a b)
  · exact ((Commute.one_right _).sub_right (Commute.one_left _)).sub_left
      ((Commute.one_right _).sub_right (hComm a b))

private theorem atomProj_mul_atomProj {q : ℕ} {P : Fin q → Matrix α α ℂ}
    (hProj : ∀ a, IsStarProjection (P a)) (hComm : ∀ a b, Commute (P a) (P b))
    (A B : Finset (Fin q)) :
    atomProj P A * atomProj P B = if A = B then atomProj P A else 0 := by
  rw [atomProj, atomProj,
    listCommProd_mul_listCommProd (fun a b => commute_proj_piece hComm a b _ _)]
  by_cases hAB : A = B
  · subst hAB
    rw [ite_eq_left rfl]
    congr 1
    funext a
    split_ifs
    · exact (hProj a).isIdempotentElem.eq
    · exact (hProj a).one_sub.isIdempotentElem.eq
  · rw [ite_eq_right hAB]
    have hne : ∃ a, (a ∈ A ∧ a ∉ B) ∨ (a ∉ A ∧ a ∈ B) := by
      by_contra hall
      push Not at hall
      apply hAB
      ext a
      exact ⟨fun ha => (hall a).1 ha, fun hb => by_contra fun ha => (hall a).2 ha hb⟩
    obtain ⟨a, ⟨haA, haB⟩ | ⟨haA, haB⟩⟩ := hne
    · refine listCommProd_eq_zero_of_exists_zero a ?_
      simp [haA, haB, Matrix.mul_sub, (hProj a).isIdempotentElem.eq]
    · refine listCommProd_eq_zero_of_exists_zero a ?_
      simp [haA, haB, Matrix.sub_mul, (hProj a).isIdempotentElem.eq]

private theorem atomProj_conjTranspose {q : ℕ} {P : Fin q → Matrix α α ℂ}
    (hProj : ∀ a, IsStarProjection (P a)) (hComm : ∀ a b, Commute (P a) (P b))
    (A : Finset (Fin q)) :
    (atomProj P A)ᴴ = atomProj P A := by
  refine conjTranspose_listCommProd (fun a => ?_) (fun a b => commute_proj_piece hComm a b _ _)
  split_ifs
  · simpa [Matrix.star_eq_conjTranspose] using (hProj a).isSelfAdjoint.star_eq
  · simpa [Matrix.star_eq_conjTranspose] using (hProj a).one_sub.isSelfAdjoint.star_eq

private theorem atomProj_mul_subsetProj {q : ℕ} {P : Fin q → Matrix α α ℂ}
    (hProj : ∀ a, IsStarProjection (P a)) (hComm : ∀ a b, Commute (P a) (P b))
    {S A : Finset (Fin q)} (hSA : S ⊆ A) :
    atomProj P A * subsetProj P S = atomProj P A := by
  rw [atomProj, subsetProj, listCommProd_mul_listCommProd]
  · congr 1
    funext a
    by_cases haS : a ∈ S
    · simp [haS, hSA haS, (hProj a).isIdempotentElem.eq]
    · simp [haS]
  · intro a b
    by_cases hbS : b ∈ S
    · simp only [hbS, ite_true]
      split_ifs
      · exact hComm a b
      · exact (Commute.one_left _).sub_left (hComm a b)
    · simp [hbS]

private theorem proj_mul_atomProj {q : ℕ} {P : Fin q → Matrix α α ℂ}
    (hProj : ∀ a, IsStarProjection (P a)) (hComm : ∀ a b, Commute (P a) (P b))
    (a : Fin q) (A : Finset (Fin q)) :
    P a * atomProj P A = if a ∈ A then atomProj P A else 0 := by
  rw [← subsetProj_singleton P a, subsetProj, atomProj, listCommProd_mul_listCommProd]
  · by_cases haA : a ∈ A
    · rw [ite_eq_left haA]
      congr 1
      funext b
      by_cases hba : b = a
      · subst hba; simp [haA, (hProj b).isIdempotentElem.eq]
      · simp [hba]
    · rw [ite_eq_right haA]
      refine listCommProd_eq_zero_of_exists_zero a ?_
      simp [haA, Matrix.mul_sub, (hProj a).isIdempotentElem.eq]
  · intro b c
    by_cases hba : b = a
    · simp only [Finset.mem_singleton, hba, ite_true]
      split_ifs
      · exact hComm a c
      · exact (Commute.one_right _).sub_right (hComm a c)
    · simp [hba]

private theorem inner_toEuclideanLin_conjTranspose_mul_self
    (M : Matrix α α ℂ) (v : EuclideanSpace ℂ α) :
    inner ℂ (Matrix.toEuclideanLin (Mᴴ * M) v) v = (‖Matrix.toEuclideanLin M v‖ ^ 2 : ℂ) := by
  have h1 : Matrix.toEuclideanLin (Mᴴ * M) v =
      ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (n := α) (𝕜 := ℂ) M)
        (Matrix.toEuclideanCLM (n := α) (𝕜 := ℂ) M v) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, Matrix.star_eq_conjTranspose,
      ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul]
    rfl
  rw [h1, ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K]
  rfl

/-- If pairwise commuting star projections $P_0, \dots, P_{q-1}$ have the property
that every $m$-fold product annihilates $v$, then
$\operatorname{Re} \langle (\sum_a P_a) v, v \rangle \le m \|v\|^2$. -/
theorem commuting_starProjections_sum_inner_le {q m : ℕ}
    (P : Fin q → Matrix α α ℂ) (hProj : ∀ a, IsStarProjection (P a))
    (hComm : ∀ a b, Commute (P a) (P b))
    (v : EuclideanSpace ℂ α)
    (hKill : ∀ S : Finset (Fin q), S.card = m →
      Matrix.toEuclideanLin (subsetProj P S) v = 0) :
    (inner ℂ (Matrix.toEuclideanLin (∑ a : Fin q, P a) v) v).re ≤ (m : ℝ) * ‖v‖ ^ 2 := by
  have hAtomKill : ∀ A : Finset (Fin q), m ≤ A.card →
      Matrix.toEuclideanLin (atomProj P A) v = 0 := by
    intro A hA
    obtain ⟨S, hSA, hScard⟩ := Finset.exists_subset_card_eq hA
    rw [← atomProj_mul_subsetProj hProj hComm hSA]
    change Matrix.toEuclideanCLM (n := α) (𝕜 := ℂ) (atomProj P A * subsetProj P S) v = 0
    rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    have hS0 : Matrix.toEuclideanCLM (n := α) (𝕜 := ℂ) (subsetProj P S) v = 0 := hKill S hScard
    rw [hS0, map_zero]
  have hAtomIdem (A : Finset (Fin q)) :
      atomProj P A = (atomProj P A)ᴴ * atomProj P A := by
    rw [atomProj_conjTranspose hProj hComm, atomProj_mul_atomProj hProj hComm, ite_eq_left rfl]
  have hSP : (∑ a : Fin q, P a) =
      ∑ A : Finset (Fin q), (A.card : ℂ) • atomProj P A := by
    calc
      (∑ a : Fin q, P a) = (∑ a : Fin q, P a) * (∑ A : Finset (Fin q), atomProj P A) := by
        rw [sum_atomProj, Matrix.mul_one]
      _ = ∑ A : Finset (Fin q), ∑ a : Fin q, P a * atomProj P A := by
        rw [Matrix.mul_sum]
        refine Finset.sum_congr rfl fun A _ => Finset.sum_mul Finset.univ P (atomProj P A)
      _ = ∑ A : Finset (Fin q), (A.card : ℂ) • atomProj P A := by
        refine Finset.sum_congr rfl fun A _ => ?_
        simp_rw [proj_mul_atomProj hProj hComm]
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, Nat.cast_smul_eq_nsmul]
  have hsum_inner :
      inner ℂ (Matrix.toEuclideanLin (∑ a : Fin q, P a) v) v =
        ∑ A : Finset (Fin q), (A.card : ℂ) *
          (‖Matrix.toEuclideanLin (atomProj P A) v‖ ^ 2 : ℂ) := by
    rw [hSP, map_sum, LinearMap.sum_apply, sum_inner]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [map_smul, LinearMap.smul_apply, inner_smul_left]
    simp only [Complex.conj_natCast]
    congr 1
    conv_lhs => rw [hAtomIdem A]
    exact inner_toEuclideanLin_conjTranspose_mul_self (atomProj P A) v
  have hnorm_sq : (‖v‖ ^ 2 : ℝ) =
      ∑ A : Finset (Fin q), ‖Matrix.toEuclideanLin (atomProj P A) v‖ ^ 2 := by
    have hC : (‖v‖ ^ 2 : ℂ) =
        ∑ A : Finset (Fin q), (‖Matrix.toEuclideanLin (atomProj P A) v‖ ^ 2 : ℂ) := by
      calc
        (‖v‖ ^ 2 : ℂ) = inner ℂ v v := by rw [inner_self_eq_norm_sq_to_K]; rfl
        _ = inner ℂ (Matrix.toEuclideanLin (∑ A : Finset (Fin q), atomProj P A) v) v := by
          rw [sum_atomProj, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, map_one]; rfl
        _ = ∑ A : Finset (Fin q), inner ℂ (Matrix.toEuclideanLin (atomProj P A) v) v := by
          rw [map_sum, LinearMap.sum_apply, sum_inner]
        _ = ∑ A : Finset (Fin q), (‖Matrix.toEuclideanLin (atomProj P A) v‖ ^ 2 : ℂ) := by
          refine Finset.sum_congr rfl fun A _ => ?_
          conv_lhs => rw [hAtomIdem A]
          exact inner_toEuclideanLin_conjTranspose_mul_self (atomProj P A) v
    exact_mod_cast hC
  rw [hsum_inner, Complex.re_sum]
  have hterm (A : Finset (Fin q)) :
      ((A.card : ℂ) * (‖Matrix.toEuclideanLin (atomProj P A) v‖ ^ 2 : ℂ)).re ≤
        (m : ℝ) * ‖Matrix.toEuclideanLin (atomProj P A) v‖ ^ 2 := by
    have hre : ((A.card : ℂ) * (‖Matrix.toEuclideanLin (atomProj P A) v‖ ^ 2 : ℂ)).re =
        (A.card : ℝ) * ‖Matrix.toEuclideanLin (atomProj P A) v‖ ^ 2 := by norm_cast
    rw [hre]
    by_cases hlt : A.card < m
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlt.le) (sq_nonneg _)
    · have hzero := hAtomKill A (Nat.le_of_not_lt hlt)
      simp [hzero]
  calc
    ∑ A : Finset (Fin q),
        ((A.card : ℂ) * (‖Matrix.toEuclideanLin (atomProj P A) v‖ ^ 2 : ℂ)).re
        ≤ ∑ A : Finset (Fin q), (m : ℝ) * ‖Matrix.toEuclideanLin (atomProj P A) v‖ ^ 2 :=
      Finset.sum_le_sum fun A _ => hterm A
    _ = (m : ℝ) * ‖v‖ ^ 2 := by rw [← Finset.mul_sum, hnorm_sq]

end CommutingProjections

end MPSTensor
