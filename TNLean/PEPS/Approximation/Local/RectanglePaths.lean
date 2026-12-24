/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Sites.Lattice.SnakeOrder
public import TNLean.PEPS.Approximation.Local.PathProduct
public import TNLean.PEPS.Approximation.Local.ShiftedTiling

/-!
# Nearest-neighbor snake paths within physical rectangles

Enumerate each rectangle by alternating the direction of its columns. At a column boundary
the two successive sites have the same height. The translated snakes partition exactly the
original vertices, including the end fragments of the shifted tiling.
-/

@[expose] public section

open ManyBody

namespace TNLean.PEPS.Approximation

private theorem consecutive_offsets {H c d a b : ℕ} (ha : a < H) (hb : b < H)
    (h : a + H * c + 1 = b + H * d) :
    (c = d ∧ a + 1 = b) ∨ (c + 1 = d ∧ a + 1 = H ∧ b = 0) := by
  rcases lt_trichotomy c d with hc | rfl | hc
  · have h₁ := Nat.mul_le_mul_left H hc
    rw [Nat.mul_succ] at h₁
    have h₂ : ¬ c + 1 < d := by
      intro hh
      have h₂ := Nat.mul_le_mul_left H hh
      rw [Nat.mul_succ, Nat.mul_succ] at h₂
      omega
    have hd : d = c + 1 := by omega
    subst d
    rw [Nat.mul_succ] at h
    omega
  · omega
  · have h₁ := Nat.mul_le_mul_left H hc
    rw [Nat.mul_succ] at h₁
    omega

/-- Consecutive positions of the rectangle snake are nearest neighbors. -/
theorem snakeIndex_consecutive_adj {W H : ℕ} {a b : SquareLatticeVertex W H}
    (h : (snakeIndex W H a).val + 1 = (snakeIndex W H b).val) :
    (squareLatticeGraph W H).Adj a b := by
  rw [snakeIndex_val, snakeIndex_val] at h
  have hr (v : SquareLatticeVertex W H) :
      (if v.1.val % 2 = 0 then v.2.val else H - 1 - v.2.val) < H := by
    have := v.2.isLt
    split <;> omega
  have ha := a.2.isLt
  have hb := b.2.isLt
  rcases consecutive_offsets (hr a) (hr b) h with ⟨hc,hw⟩ | ⟨hc,ht,hu⟩
  · refine Or.inr ⟨Fin.ext hc, ?_⟩
    rw [hc] at hw
    split at hw <;> omega
  · refine Or.inl ⟨Fin.ext ?_, Or.inl hc⟩
    split_ifs at ht hu <;> omega

/-- Axis-aligned, nonempty rectangles partitioning an open square. Coordinates use
half-open intervals. -/
structure RectanglePartition (L : ℕ) (K : Type*) where
  /-- First column. -/
  left : K → ℕ
  /-- First row. -/
  bottom : K → ℕ
  /-- Horizontal side length. -/
  width : K → ℕ
  /-- Vertical side length. -/
  height : K → ℕ
  width_pos : ∀ k, 0 < width k
  height_pos : ∀ k, 0 < height k
  right_le : ∀ k, left k + width k ≤ L
  top_le : ∀ k, bottom k + height k ≤ L
  /-- Index of the unique rectangle containing a vertex. -/
  owner : SquareLatticeVertex L L → K
  owner_iff : ∀ v k, owner v = k ↔ left k ≤ v.1.val ∧ v.1.val < left k + width k ∧
    bottom k ≤ v.2.val ∧ v.2.val < bottom k + height k

namespace RectanglePartition

variable {L : ℕ} {K : Type*} (C : RectanglePartition L K)

/-- The site of the square lattice with coordinates `v` in the rectangle `k`. -/
def siteMap (k : K) (v : Fin (C.width k) × Fin (C.height k)) : SquareLatticeVertex L L :=
  (⟨C.left k + v.1.val, by have := C.right_le k; have := v.1.isLt; omega⟩,
   ⟨C.bottom k + v.2.val, by have := C.top_le k; have := v.2.isLt; omega⟩)

private theorem owner_siteMap (k : K) (v : Fin (C.width k) × Fin (C.height k)) :
    C.owner (C.siteMap k v) = k := (C.owner_iff ..).mpr (by
  have := v.1.isLt
  have := v.2.isLt
  dsimp [siteMap]
  omega)

/-- The rectangles of the partition with their coordinates enumerate the square lattice. -/
noncomputable def coordinateEquiv :
    (Σ k, Fin (C.width k) × Fin (C.height k)) ≃ SquareLatticeVertex L L :=
  Equiv.ofBijective (fun a ↦ C.siteMap a.1 a.2) <| by
    constructor
    · rintro ⟨k,a⟩ ⟨l,b⟩ h
      have hk := (C.owner_siteMap k a).symm.trans ((congrArg C.owner h).trans (C.owner_siteMap l b))
      subst l
      apply congrArg (Sigma.mk k)
      have hx := congrArg (fun p : SquareLatticeVertex L L ↦ p.1.val) h
      have hy := congrArg (fun p : SquareLatticeVertex L L ↦ p.2.val) h
      simpa [siteMap, Prod.ext_iff, Fin.ext_iff] using And.intro hx hy
    · intro v
      have h := (C.owner_iff v (C.owner v)).mp rfl
      refine ⟨⟨C.owner v, ⟨v.1.val - C.left (C.owner v), by omega⟩,
        ⟨v.2.val - C.bottom (C.owner v), by omega⟩⟩, ?_⟩
      apply Prod.ext <;> apply Fin.ext <;> dsimp [siteMap] <;> omega

/-- The enumeration of a rectangle along the path that alternates its direction from row to row. -/
noncomputable def snake (k : K) : Fin (C.width k * C.height k) ≃
    Fin (C.width k) × Fin (C.height k) :=
  finProdFinEquiv.symm.trans (snakeFlip _ _)

/-- Partition the open square into the nearest-neighbor snakes of its rectangles. -/
noncomputable def paths : PathPartition (squareLatticeGraph L L) K where
  size k := C.width k * C.height k
  pos k := Nat.mul_pos (C.width_pos k) (C.height_pos k)
  site := (Equiv.sigmaCongrRight C.snake).trans C.coordinateEquiv
  adj k a b h := by
    have ha (j : Fin (C.width k * C.height k)) :
        snakeIndex _ _ (C.snake k j) = j := (C.snake k).symm_apply_apply j
    have hed := snakeIndex_consecutive_adj (a := C.snake k a) (b := C.snake k b)
      (by simpa only [ha] using h)
    change (squareLatticeGraph L L).Adj (C.siteMap k (C.snake k a)) (C.siteMap k (C.snake k b))
    rcases hed with ⟨hy,hx⟩ | ⟨hx,hy⟩
    · exact Or.inl ⟨Fin.ext (congrArg (C.bottom k + ·) (congrArg Fin.val hy)), by
        dsimp only [siteMap]
        omega⟩
    · exact Or.inr ⟨Fin.ext (congrArg (C.left k + ·) (congrArg Fin.val hx)), by
        dsimp only [siteMap]
        omega⟩

/-- Every site on the snake of rectangle `k` belongs to that rectangle. -/
@[simp] theorem owner_paths_site (k : K) (a : Fin (C.width k * C.height k)) :
    C.owner (C.paths.site ⟨k,a⟩) = k := C.owner_siteMap k _

private noncomputable def fiberEquiv (k : K) :
    Fin (C.width k * C.height k) ≃ {v // C.owner v = k} :=
  Equiv.ofBijective (fun i ↦ ⟨C.paths.site ⟨k,i⟩, C.owner_paths_site k i⟩) <| by
    constructor
    · intro i j h
      have he := C.paths.site.injective (congrArg Subtype.val h)
      exact Sigma.mk.inj_iff.mp he |>.2 |> eq_of_heq
    · rintro ⟨v,hv⟩
      obtain ⟨⟨l,i⟩, rfl⟩ := C.paths.site.surjective v
      have hl : l = k := (C.owner_paths_site l i).symm.trans hv
      cases hl
      exact ⟨i, rfl⟩

/-- An arbitrary product of pure rectangle amplitudes is represented exactly on its original
open square, with bond at most `q^⌊N/2⌋` for rectangles of at most `N` sites. -/
theorem exists_tensor [Fintype K] {N q : ℕ} (hq : 1 ≤ q)
    (hN : ∀ k, C.width k * C.height k ≤ N)
    (f : (k : K) → ({v // C.owner v = k} → Fin q) → ℂ) :
    ∃ A : Tensor (squareLatticeGraph L L) q,
      (∀ e, 0 < A.bondDim e ∧ A.bondDim e ≤ q ^ (N / 2)) ∧
      ∀ σ, stateCoeff A σ = ∏ k, f k (fun v ↦ σ v.val) := by
  obtain ⟨A, hA, he⟩ := C.paths.exists_tensor hq hN
    (fun k τ ↦ f k (fun v ↦ τ ((C.fiberEquiv k).symm v)))
  refine ⟨A, hA, fun σ ↦ (he σ).trans ?_⟩
  apply Finset.prod_congr rfl
  intro k _
  apply congrArg (f k)
  funext v
  exact congrArg (fun u ↦ σ u.val) ((C.fiberEquiv k).apply_symm_apply v)

/-- The entire nonempty square as a single rectangle, for the exact small-square construction. -/
def whole (L : ℕ) (hL : 0 < L) : RectanglePartition L Unit where
  left _ := 0
  bottom _ := 0
  width _ := L
  height _ := L
  width_pos _ := hL
  height_pos _ := hL
  right_le _ := by simp
  top_le _ := by simp
  owner _ := ()
  owner_iff v k := by simp [v.1.isLt,v.2.isLt]

end RectanglePartition

namespace ShiftedTiling

/-- The actual shifted rectangle partition used for the window branches. -/
def rectangles {L m : ℕ} [NeZero m] (hL : 3 * m ≤ L) (t : ZMod m) :
    RectanglePartition L (AxisIndex L t × AxisIndex L t) where
  left k := left t k.1
  bottom k := left t k.2
  width k := right t k.1 - left t k.1
  height k := right t k.2 - left t k.2
  width_pos k := lt_of_lt_of_le (NeZero.pos m) (side_bounds t k.1).1
  height_pos k := lt_of_lt_of_le (NeZero.pos m) (side_bounds t k.2).1
  right_le k := by have := core_bounds t k.1; omega
  top_le k := by have := core_bounds t k.2; omega
  owner v := (locate hL t v.1, locate hL t v.2)
  owner_iff v k := by
    have hi := core_bounds t k.1
    have hj := core_bounds t k.2
    simp only [Prod.ext_iff, locate_eq_iff]
    omega

end ShiftedTiling
end TNLean.PEPS.Approximation
