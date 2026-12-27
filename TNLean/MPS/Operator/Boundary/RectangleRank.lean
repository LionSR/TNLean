/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.Product.OperatorProduct
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The rank of open MPO rectangles

For each number of sites and each number of stacked layers keep every physical
and bond index open. The rows of the resulting table are indexed by physical
words, the columns by matrix entries on the stacked bonds. Include all positive
lengths through each cutoff in the same matrix.

If increasing both cutoffs by one leaves the rank unchanged, then it stays
unchanged for every larger rectangle. In particular, rank at most `k` on the
square through `k + 1` sites and layers is equivalent to rank at most `k` on
all rectangles. The proof uses the action of one site on rows and the action
of one layer on columns. It requires no assumptions on the tensor.
-/

@[expose] public section

noncomputable section

open Module Submodule

namespace MPOTensor.Rectangle

/-- A pair of physical configurations on a positive number of sites. -/
abbrev Site (d i : ℕ) := (Fin (i + 1) → Fin d) × (Fin (i + 1) → Fin d)

/-- A matrix entry on the bond of a positive stack. -/
abbrev Edge (D j : ℕ) := Fin (D ^ (j + 1)) × Fin (D ^ (j + 1))

/-- All indices up to the cutoff. Level zero denotes one site or one layer. -/
abbrev Through (ι : ℕ → Type) (n : ℕ) := (i : Fin n) × ι i.val

variable {d D : ℕ} (M : MPOTensor d D)

/-- The open contraction at one physical and one bond index. -/
def entry {i j : ℕ} (x : Site d i) (y : Edge D j) : ℂ :=
  evalWord (stackedTensor M (j + 1)) (List.ofFn x.1) (List.ofFn x.2) y.1 y.2

/-- The joint table for at most `n` sites and at most `m` layers. -/
def table (n m : ℕ) :
    Matrix (Through (Site d) n) (Through (Edge D) m) ℂ :=
  Matrix.of fun x y ↦ entry M x.2 y.2

/-- The joint rank with independent open boundaries on every layer. -/
def rank (n m : ℕ) : ℕ := (table M n m).rank

section Spans

variable {ι : ℕ → Type} {V : Type} [AddCommGroup V] [Module ℂ V] (v : ∀ i, ι i → V)

private def levels (n : ℕ) : Submodule ℂ V :=
  span ℂ (Set.range fun a : Through ι n ↦ v a.1 a.2)

private theorem mem_levels {i n : ℕ} (hi : i < n) (a : ι i) :
    v i a ∈ levels v n :=
  subset_span ⟨⟨⟨i, hi⟩, a⟩, rfl⟩

private theorem levels_mono : Monotone (levels v) := by
  intro i j hij
  refine span_le.mpr ?_
  rintro _ ⟨⟨k, a⟩, rfl⟩
  exact mem_levels v (k.isLt.trans_le hij) a

/-- If the same linear maps generate each successive level, equality at
one step makes the span invariant under all of them. -/
private theorem levels_stable [FiniteDimensional ℂ V]
    {α : Type} (step : α → V →ₗ[ℂ] V)
    (grow : ∀ i a x, ∃ y, step a (v i x) = v (i + 1) y)
    (peel : ∀ i y, ∃ a x, step a (v i x) = v (i + 1) y)
    {n : ℕ} (h : finrank ℂ (levels v n) = finrank ℂ (levels v (n + 1)))
    (N : ℕ) : finrank ℂ (levels v N) ≤ finrank ℂ (levels v n) := by
  have eq := Submodule.eq_of_le_of_finrank_eq (levels_mono v (Nat.le_succ n)) h
  have closed (a : α) : levels v n ≤ (levels v n).comap (step a) := by
    refine span_le.mpr ?_
    rintro _ ⟨⟨i, x⟩, rfl⟩
    change step a (v i x) ∈ levels v n
    rw [eq]
    obtain ⟨y, hy⟩ := grow i a x
    rw [hy]
    exact mem_levels v (Nat.succ_lt_succ i.isLt) y
  have all (i : ℕ) (x : ι i) : v i x ∈ levels v n := by
    induction i with
    | zero =>
      rw [eq]
      exact mem_levels v (Nat.zero_lt_succ _) x
    | succ i ih =>
      obtain ⟨a, y, hy⟩ := peel i x
      rw [← hy]
      exact closed a (ih y)
  apply Submodule.finrank_mono
  refine span_le.mpr ?_
  rintro _ ⟨⟨i, x⟩, rfl⟩
  exact all i x

end Spans

/-- A physical word evaluated simultaneously on the first `m` stacks. -/
def row (m i : ℕ) (x : Site d i) (y : Through (Edge D) m) : ℂ :=
  entry M x y.2

/-- A stacked bond entry evaluated simultaneously on the first `n` chains. -/
def col (n j : ℕ) (y : Edge D j) (x : Through (Site d) n) : ℂ :=
  entry M x.2 y

private theorem row_dim (n m : ℕ) : finrank ℂ (levels (row M m) n) = rank M n m :=
  (table M n m).finrank_span_range_row

private theorem col_dim (n m : ℕ) : finrank ℂ (levels (col M n) m) = rank M n m :=
  (table M n m).finrank_span_range_col

/-- Increasing either cutoff preserves all earlier measurements. -/
theorem rank_mono {n m N L : ℕ} (hn : n ≤ N) (hm : m ≤ L) : rank M n m ≤ rank M N L := by
  apply le_trans (b := rank M N m)
  · rw [← row_dim, ← row_dim]
    exact Submodule.finrank_mono (levels_mono _ hn)
  · rw [← col_dim, ← col_dim]
    exact Submodule.finrank_mono (levels_mono _ hm)

/-- Prefix one physical letter, acting on every included virtual space. -/
private def addSite (m : ℕ) (a : Fin d × Fin d) :
    Module.End ℂ (Through (Edge D) m → ℂ) where
  toFun f y := ∑ k, stackedTensor M (y.1.val + 1) a y.2.1 k * f ⟨y.1, k, y.2.2⟩
  map_add' f g := by
    ext
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    ext
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]

private theorem addSite_row (m i : ℕ) (a : Fin d × Fin d) (x : Site d i) :
    addSite M m a (row M m i x) =
      row M m (i + 1) (Fin.cons a.1 x.1, Fin.cons a.2 x.2) := by
  ext y
  simp only [row, entry, List.ofFn_cons, evalWord_cons, Matrix.mul_apply]
  rfl

private theorem rank_sites {n m : ℕ} (h : rank M n m = rank M (n + 1) m)
    (N : ℕ) : rank M N m ≤ rank M n m := by
  rw [← row_dim, ← row_dim] at h ⊢
  refine levels_stable (row M m) (addSite M m) (fun i a x ↦ ⟨_, addSite_row M m i a x⟩) ?_ h N
  rintro i ⟨σ, τ⟩
  refine ⟨(σ 0, τ 0), (Fin.tail σ, Fin.tail τ), ?_⟩
  rw [addSite_row, Fin.cons_self_tail, Fin.cons_self_tail]

/-- Append one layer with a fixed pair of virtual endpoints. -/
private def addLayer (n : ℕ) (b : Fin D × Fin D) :
    Module.End ℂ (Through (Site d) n → ℂ) where
  toFun f x := ∑ τ : Fin (x.1.val + 1) → Fin d,
    f ⟨x.1, x.2.1, τ⟩ * evalWord M (List.ofFn τ) (List.ofFn x.2.2) b.1 b.2
  map_add' f g := by
    ext
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c f := by
    ext
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private theorem addLayer_col (n j : ℕ) (b : Fin D × Fin D) (y : Edge D j) :
    addLayer M n b (col M n j y) =
      col M n (j + 1) (finProdFinEquiv (y.1, b.1), finProdFinEquiv (y.2, b.2)) := by
  ext x
  change _ = evalWord (mulTensor (stackedTensor M (j + 1)) M)
    (List.ofFn x.2.1) (List.ofFn x.2.2) (finProdFinEquiv (y.1, b.1))
    (finProdFinEquiv (y.2, b.2))
  rw [evalWord_mulTensor]
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.sum_apply,
    Matrix.kroneckerMap_apply]
  rfl

private theorem rank_layers {n m : ℕ} (h : rank M n m = rank M n (m + 1))
    (L : ℕ) : rank M n L ≤ rank M n m := by
  rw [← col_dim, ← col_dim] at h ⊢
  refine levels_stable (col M n) (addLayer M n) (fun j b y ↦ ⟨_, addLayer_col M n j b y⟩) ?_ h L
  rintro j ⟨u, v⟩
  obtain ⟨⟨i, a⟩, rfl⟩ := (@finProdFinEquiv (D ^ (j + 1)) D).surjective u
  obtain ⟨⟨k, b⟩, rfl⟩ := (@finProdFinEquiv (D ^ (j + 1)) D).surjective v
  exact ⟨(a, b), (i, k), addLayer_col M n j (a, b) (i, k)⟩

/-- **Stabilization of open rectangle rank.** Testing one extra site and one
extra layer together detects whether all larger tables have the same rank.
The two cutoffs need not be equal. -/
theorem rank_eq_succ_iff {n m : ℕ} :
    rank M n m = rank M (n + 1) (m + 1) ↔ ∀ N L, rank M N L ≤ rank M n m := by
  constructor
  · intro h N L
    have step : rank M n (m + 1) = rank M (n + 1) (m + 1) := by
      exact le_antisymm (rank_mono M (Nat.le_succ n) le_rfl)
        (h.ge.trans (rank_mono M le_rfl (Nat.le_succ m)))
    have upper := (rank_sites M step (max N n)).trans (step.le.trans h.ge)
    have flat : rank M (max N n) m = rank M (max N n) (m + 1) :=
      le_antisymm (rank_mono M le_rfl (Nat.le_succ m))
        (upper.trans (rank_mono M (le_max_right N n) le_rfl))
    exact (rank_mono M (le_max_left N n) le_rfl).trans
      ((rank_layers M flat L).trans (flat.le.trans upper))
  · intro h
    exact le_antisymm (rank_mono M (Nat.le_succ n) (Nat.le_succ m)) (h _ _)

private theorem exists_stable {k : ℕ} (h : rank M (k + 1) (k + 1) ≤ k) :
    ∃ i ≤ k, rank M i i = rank M (i + 1) (i + 1) := by
  by_contra! hne
  have lower (i : ℕ) (hi : i ≤ k + 1) : i ≤ rank M i i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      exact Nat.succ_le_of_lt ((ih ((Nat.le_succ i).trans hi)).trans_lt
        (lt_of_le_of_ne (rank_mono M (Nat.le_succ i) (Nat.le_succ i))
          (hne i (Nat.le_of_succ_le_succ hi))))
  exact Nat.not_succ_le_self k ((lower _ le_rfl).trans h)

/-- **A finite test for a prescribed dimension.** All open rectangles have
rank at most `k` if and only if the square through `k + 1` suffices. -/
theorem rank_le_iff (k : ℕ) :
    rank M (k + 1) (k + 1) ≤ k ↔ ∀ n m, rank M n m ≤ k := by
  refine ⟨fun h n m ↦ ?_, fun h ↦ h _ _⟩
  obtain ⟨i, hi, heq⟩ := exists_stable M h
  have hik := hi.trans (Nat.le_succ k)
  exact ((rank_eq_succ_iff M).mp heq n m).trans ((rank_mono M hik hik).trans h)

/-! ### The simultaneous image on all positive stacks -/

/-- An element of the product of the positive stacked bond algebras. -/
abbrev Stacks (D : ℕ) :=
  (j : ℕ) → Matrix (Fin (D ^ (j + 1))) (Fin (D ^ (j + 1))) ℂ

/-- Evaluate a physical word on every positive stack with no boundary trace. -/
def stackWord {i : ℕ} (x : Site d i) : Stacks D :=
  fun j ↦ evalWord (stackedTensor M (j + 1)) (List.ofFn x.1) (List.ofFn x.2)

/-- The simultaneous linear image of all positive words. -/
def imageSpace : Submodule ℂ (Stacks D) :=
  span ℂ (Set.range fun x : (i : ℕ) × Site d i ↦ stackWord M x.2)

theorem stackWord_mem {i : ℕ} (x : Site d i) : stackWord M x ∈ imageSpace M :=
  subset_span ⟨⟨i, x⟩, rfl⟩

/-- The span of a multiplicatively closed set of coefficients is an algebra,
whether or not a coefficient for the empty word is available. -/
theorem mul_mem_span {V : Type} [NonUnitalRing V] [Module ℂ V]
    [SMulCommClass ℂ V V] [IsScalarTower ℂ V V]
    (s : Set V) (h : ∀ a ∈ s, ∀ b ∈ s, a * b ∈ s) {x y : V}
    (hx : x ∈ span ℂ s) (hy : y ∈ span ℂ s) : x * y ∈ span ℂ s := by
  have he := apply_mem_map₂ (LinearMap.mul ℂ V) hx hy
  rw [map₂_span_span] at he
  refine span_mono (R := ℂ) ?_ he
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact h a ha b hb

/-- Concatenation of physical words makes the simultaneous image an algebra.
No identity is adjoined for the empty word. -/
def imageAlgebra : NonUnitalSubalgebra ℂ (Stacks D) where
  toSubmodule := imageSpace M
  mul_mem' := by
    intro a b ha hb
    apply mul_mem_span _ _ ha hb
    rintro _ ⟨⟨i, σ, τ⟩, rfl⟩ _ ⟨⟨j, υ, ω⟩, rfl⟩
    refine ⟨⟨i + 1 + j, Fin.append (m := i + 1) (n := j + 1) σ υ,
      Fin.append (m := i + 1) (n := j + 1) τ ω⟩, ?_⟩
    funext l
    simp only [Pi.mul_apply, stackWord, List.ofFn_fin_append]
    rw [evalWord_append _ _ _ _ _ (by simp)]


variable {M}

/-- Keep just the entries through the indicated number of layers. -/
def observe (m : ℕ) : Stacks D →ₗ[ℂ] (Through (Edge D) m → ℂ) where
  toFun f y := f y.1 y.2.1 y.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem levels_le_observe (M : MPOTensor d D) (n m : ℕ) :
    levels (row M m) n ≤ (imageSpace M).map (observe m) := by
  refine span_le.mpr ?_
  rintro _ ⟨⟨i, x⟩, rfl⟩
  exact ⟨stackWord M x, stackWord_mem M x, rfl⟩

private theorem observe_image {n m L : ℕ}
    (h : rank M n m = rank M (n + 1) (m + 1)) (hL : m ≤ L) :
    (imageSpace M).map (observe L) = levels (row M L) n := by
  refine le_antisymm ?_ (levels_le_observe M n L)
  rw [imageSpace, Submodule.map_span]
  refine span_le.mpr ?_
  rintro _ ⟨_, ⟨⟨i, x⟩, rfl⟩, rfl⟩
  let N := max (i + 1) n
  have heq : levels (row M L) n = levels (row M L) N := by
    apply Submodule.eq_of_le_of_finrank_le (levels_mono _ (le_max_right _ _))
    rw [row_dim, row_dim]
    exact ((rank_eq_succ_iff M).mp h N L).trans (rank_mono M le_rfl hL)
  change row M L i x ∈ levels (row M L) n
  rw [heq]
  exact mem_levels _ (Nat.lt_of_succ_le (le_max_left _ _)) x

private def truncate {m L : ℕ} (h : m ≤ L) :
    (Through (Edge D) L → ℂ) →ₗ[ℂ] (Through (Edge D) m → ℂ) :=
  LinearMap.funLeft ℂ ℂ fun a ↦ ⟨Fin.castLE h a.1, a.2⟩

/-- At stabilization, the first `m` stacks separate all simultaneous word
combinations, including combinations of words of different lengths. -/
theorem observe_injOn {n m : ℕ} (h : rank M n m = rank M (n + 1) (m + 1)) :
    Set.InjOn (observe m) (imageSpace M : Set (Stacks D)) := by
  intro x hx y hy hxy
  ext j a b
  let L := max m (j + 1)
  have hL : m ≤ L := le_max_left _ _
  have inj : Set.InjOn (truncate (D := D) hL)
      ((imageSpace M).map (observe L) : Set (Through (Edge D) L → ℂ)) := by
    apply LinearMap.disjoint_ker_iff_injOn.mp
    apply Submodule.disjoint_ker_of_finrank_le
    rw [← Submodule.map_comp]
    change finrank ℂ ((imageSpace M).map (observe L)) ≤
      finrank ℂ ((imageSpace M).map (observe m))
    rw [observe_image h hL, observe_image h le_rfl, row_dim, row_dim]
    exact (rank_eq_succ_iff M).mp h n L
  have heq := inj (show observe L x ∈ (imageSpace M).map (observe L) from ⟨x, hx, rfl⟩)
    (show observe L y ∈ (imageSpace M).map (observe L) from ⟨y, hy, rfl⟩) hxy
  exact congrFun heq ⟨⟨j, Nat.lt_of_succ_le (le_max_right _ _)⟩, a, b⟩

/-- The stabilized rectangle rank equals the dimension of the algebra seen
by unrestricted boundary entries on all positive stacks. -/
theorem finite_and_finrank_imageSpace {n m : ℕ}
    (h : rank M n m = rank M (n + 1) (m + 1)) :
    Module.Finite ℂ (imageSpace M) ∧ finrank ℂ (imageSpace M) = rank M n m := by
  have inj := LinearMap.injective_domRestrict_iff.mpr
    (LinearMap.disjoint_ker_iff_injOn.mpr (observe_injOn h))
  refine ⟨Module.Finite.of_injective _ inj, ?_⟩
  rw [(LinearEquiv.ofInjective _ inj).finrank_eq, LinearMap.range_domRestrict,
    observe_image h le_rfl, row_dim]

/-- The least dimension retaining every positive word on every positive
stack is at most `k` exactly when the square through `k + 1` has rank at most `k`. -/
theorem finite_imageSpace_iff (M : MPOTensor d D) (k : ℕ) :
    (Module.Finite ℂ (imageSpace M) ∧ finrank ℂ (imageSpace M) ≤ k) ↔
      rank M (k + 1) (k + 1) ≤ k := by
  constructor
  · rintro ⟨hfin, h⟩
    rw [← row_dim]
    exact (Submodule.finrank_mono (levels_le_observe M _ _)).trans
      ((Submodule.finrank_map_le _ _).trans h)
  · intro h
    obtain ⟨n, _, hn⟩ := exists_stable M h
    obtain ⟨hfin, hr⟩ := finite_and_finrank_imageSpace hn
    exact ⟨hfin, hr.le.trans ((rank_le_iff M k).mp h n n)⟩

end MPOTensor.Rectangle
