/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.HighTemperature.Truncation
public import QICLean.ManyBody.Sites.Subregion
public import TNLean.Algebra.QueryProgram.ForallQueries
public import TNLean.Algebra.QueryProgram.MatrixProgram

/-!
# A program for the truncated parent terms at high temperature

Ge, Molnár and Cirac, [arXiv:1508.00570v2](https://arxiv.org/pdf/1508.00570), Supplemental
Material, Theorem `thm:clusterLogLocal`: "each of the terms can be computed in `O(poly(N))` time".
The input consists of the matrices of the interaction terms and of the projections on their own
supports, read entry by entry, and of the overlap graph of the supports, read through the lists of
neighbours. The program

* finds the sets `Ω` of fewer than `r` terms that are connected together with a projection `P_μ`,
  adding one neighbour at a time;
* computes for every such pair the matrix
  `∑_{Θ ⊆ Ω} (-1)^{|Ω \ Θ|} e^{tH_Θ} P_μ e^{-2tH_Θ} P_μ e^{tH_Θ}` on the sites of the cluster, with
  the exponential series cut off after `m + 1` terms.

**Scope restriction (cost model):** An elementary operation is an addition or a multiplication of
two complex numbers, the reading of an entry of an input matrix, or the reading of the neighbours
of a vertex. Arithmetic is exact, and the handling of index sets is not counted. The restriction is
recorded in `docs/paper-gaps/gmc15_preparation_resources.tex`.

## Main definitions and results

* `HighTemperature.ClusterQuery`, `HighTemperature.honest` — the elementary operations.
* `HighTemperature.program` — the program.
* `HighTemperature.eval_program_fst`, `HighTemperature.eval_program_snd` — its result.
* `HighTemperature.countQueries_program_le` — the number of elementary operations.
-/

@[expose] public section

open Cslib Matrix ManyBody Finset

noncomputable section

namespace TNLean

namespace PEPS.HighTemperature

open ManyBody.HighTemperature ClusterExpansion SimpleGraph

variable {V I E : Type} [DecidableEq V] {X : V → Type} (T : I → Finset V) (B : E → Finset V)

variable (X) in
/-- The elementary operations: the arithmetic operations on two complex numbers, the reading of
the neighbours of a vertex of the overlap graph, and the reading of an entry of the matrix of an
interaction term or of a projection on its own support. -/
inductive ClusterQuery : Type → Type
  /-- Addition. -/
  | add (x y : ℂ) : ClusterQuery ℂ
  /-- Multiplication. -/
  | mul (x y : ℂ) : ClusterQuery ℂ
  /-- The neighbours of a vertex of the overlap graph. -/
  | neighbours (x : I ⊕ E) : ClusterQuery (Finset (I ⊕ E))
  /-- An entry of an interaction term. -/
  | term (i : I) (a b : RegionConfig X (T i)) : ClusterQuery ℂ
  /-- An entry of a projection. -/
  | projection (e : E) (a b : RegionConfig X (B e)) : ClusterQuery ℂ

variable {T B}

/-- The correct answers, for the interaction terms `h i` and the projections `p e`. -/
def honest [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    (h : ∀ i, Matrix (RegionConfig X (T i)) (RegionConfig X (T i)) ℂ)
    (p : ∀ e, Matrix (RegionConfig X (B e)) (RegionConfig X (B e)) ℂ) :
    {ι : Type} → ClusterQuery X T B ι → ι
  | _, .add x y => x + y
  | _, .mul x y => x * y
  | _, .neighbours x => {y | (graph T B).Adj x y}
  | _, .term i a b => h i a b
  | _, .projection e a b => p e a b

variable (X T B) in
/-- The arithmetic operations among the elementary operations. -/
def scalars : ScalarQueries (ClusterQuery X T B) := ⟨.add, .mul⟩

/-- The sites of a projection and a set of terms. -/
abbrev region (T : I → Finset V) (B : E → Finset V) (z : E × Finset I) : Finset V :=
  B z.1 ∪ z.2.biUnion T

/-! ### The clusters -/

section Clusters

variable [DecidableEq I] [DecidableEq E]

/-- The sets obtained from `Ω` by adding one of the terms in a set of vertices. -/
def enlarge (Ω : Finset I) (s : Finset (I ⊕ E)) : Finset (Finset I) :=
  s.biUnion (Sum.elim (fun i ↦ if i ∈ Ω then ∅ else {insert i Ω}) fun _ ↦ ∅)

omit [DecidableEq E] in
theorem mem_enlarge {Ω Ω' : Finset I} {s : Finset (I ⊕ E)} :
    Ω' ∈ enlarge Ω s ↔ ∃ i, .inl i ∈ s ∧ i ∉ Ω ∧ Ω' = insert i Ω := by
  rw [enlarge, mem_biUnion]
  constructor
  · rintro ⟨x | x, hx, h⟩
    · rw [Sum.elim_inl] at h
      split_ifs at h with hi
      · simp at h
      · exact ⟨x, hx, hi, mem_singleton.mp h⟩
    · simp at h
  · rintro ⟨i, hi, hiΩ, rfl⟩
    exact ⟨.inl i, hi, by rw [Sum.elim_inl, ite_eq_right hiΩ]; exact mem_singleton_self _⟩

variable (X T B) in
/-- The sets of `m` terms that are connected together with the projection `e`. -/
def level (e : E) : ℕ → FreeM (ClusterQuery X T B) (Finset (Finset I))
  | 0 => pure {∅}
  | m + 1 => do
    let L ← level e m
    unionOver L.toList fun Ω ↦ unionOver (cluster e Ω).toList fun x ↦
      enlarge Ω <$> FreeM.lift (.neighbours x)

variable (X T B) in
/-- The connected clusters of fewer than `r` terms. -/
def clustersProgram [Fintype E] (r : ℕ) : FreeM (ClusterQuery X T B) (Finset (E × Finset I)) :=
  unionOver univ.toList fun e ↦ unionOver (List.range r) fun m ↦
    (fun L ↦ L.image (Prod.mk e)) <$> level X T B e m

variable [Fintype I] [Fintype E]
  (h : ∀ i, Matrix (RegionConfig X (T i)) (RegionConfig X (T i)) ℂ)
  (p : ∀ e, Matrix (RegionConfig X (B e)) (RegionConfig X (B e)) ℂ)

omit [Fintype I] [Fintype E] in
theorem cluster_insert (e : E) (i : I) (Ω : Finset I) :
    cluster e (insert i Ω) = insert (.inl i) (cluster e Ω) := by
  simp only [cluster, map_insert, Function.Embedding.inl_apply]
  exact insert_comm _ _ _

theorem mem_level (e : E) (m : ℕ) (Ω : Finset I) :
    Ω ∈ FreeM.eval (honest h p) (level X T B e m) ↔
      #Ω = m ∧ ((graph T B).induce (cluster e Ω : Set (I ⊕ E))).Connected := by
  induction m generalizing Ω with
  | zero =>
    simp only [level, FreeM.eval_pure, mem_singleton, card_eq_zero]
    refine ⟨fun hΩ ↦ ⟨hΩ, ?_⟩, fun hΩ ↦ hΩ.1⟩
    subst hΩ
    have h1 : (cluster e (∅ : Finset I) : Set (I ⊕ E)) = {.inr e} := by simp [cluster]
    rw [h1]
    exact (connected_iff_exists_forall_reachable _).mpr
      ⟨⟨.inr e, rfl⟩, fun ⟨w, hw⟩ ↦ by cases Set.mem_singleton_iff.mp hw; exact .refl _⟩
  | succ m ih =>
    simp only [level, FreeM.eval_bind, eval_unionOver, FreeM.eval_map, FreeM.eval_lift,
      toList_toFinset, mem_biUnion, mem_enlarge, ih]
    constructor
    · rintro ⟨Ω', ⟨hm, hc⟩, x, hx, i, hi, hiΩ, rfl⟩
      refine ⟨by rw [card_insert_of_notMem hiΩ, hm], ?_⟩
      rw [cluster_insert, coe_insert]
      exact connected_induce_insert _ hc hx (mem_filter.mp hi).2
    · rintro ⟨hm, hc⟩
      obtain ⟨b, hb, hbe, hc', x, hx, hadj⟩ := exists_connected_induce_erase _
        (S := cluster e Ω) (mem_insert_self (Sum.inr e) _) hc (by rw [card_cluster]; omega)
      obtain ⟨i, hi, rfl⟩ := mem_map.mp ((mem_insert.mp hb).resolve_left hbe)
      have h1 : (cluster e Ω).erase (.inl i) = cluster e (Ω.erase i) := by
        conv_lhs => rw [← insert_erase hi, cluster_insert]
        exact erase_insert (by simp [cluster])
      rw [Function.Embedding.inl_apply, h1] at hx hc'
      exact ⟨Ω.erase i, ⟨by rw [card_erase_of_mem hi]; omega, hc'⟩, x, hx, i,
        mem_filter.mpr ⟨mem_univ _, hadj⟩, notMem_erase _ _, (insert_erase hi).symm⟩

theorem eval_clustersProgram (r : ℕ) :
    FreeM.eval (honest h p) (clustersProgram X T B r) = clusters T B r := by
  ext ⟨e, Ω⟩
  simp only [clustersProgram, eval_unionOver, FreeM.eval_map, toList_toFinset, mem_biUnion,
    mem_univ, true_and, mem_image, mem_level, mem_clusters, List.mem_toFinset, List.mem_range,
    Prod.mk.injEq]
  constructor
  · rintro ⟨e, m, hm, Ω, ⟨rfl, hc⟩, rfl, rfl⟩; exact ⟨hm, hc⟩
  · rintro ⟨hm, hc⟩; exact ⟨e, _, hm, Ω, ⟨rfl, hc⟩, rfl, rfl⟩

theorem countQueries_level_le {Δ : ℕ} (hΔ : ∀ v, (graph T B).degree v ≤ Δ) (e : E) {m r : ℕ}
    (hm : m ≤ r) : FreeM.countQueries (honest h p) (level X T B e m) ≤
      m * ((Δ ^ 2 + 1) ^ r * r) := by
  induction m with
  | zero => simp [level]
  | succ m ih =>
    simp only [level, FreeM.countQueries_bind]
    rw [Nat.add_mul, one_mul]
    refine Nat.add_le_add (ih (by omega)) ?_
    refine (countQueries_unionOver_le _ _ (c := r) _ fun Ω hΩ ↦ ?_).trans ?_
    · have h1 := ((mem_level h p e m Ω).mp (mem_toList.mp hΩ)).1
      refine (countQueries_unionOver_le _ _ (c := 1) _ fun x _ ↦ by simp).trans ?_
      rw [length_toList, card_cluster]; omega
    · rw [length_toList]
      refine Nat.mul_le_mul_right _ ?_
      have h2 : FreeM.eval (honest h p) (level X T B e m) =
          univ.filter fun Ω : Finset I ↦ #Ω = m ∧
            ((graph T B).induce (cluster e Ω : Set (I ⊕ E))).Connected := by
        ext Ω; rw [mem_level, mem_filter]; simp
      rw [h2]
      exact ((card_connected_cluster_le hΔ e m).trans (Nat.pow_le_pow_left (Nat.le_succ _) _)).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))

theorem countQueries_clustersProgram_le {Δ : ℕ} (hΔ : ∀ v, (graph T B).degree v ≤ Δ) (r : ℕ) :
    FreeM.countQueries (honest h p) (clustersProgram X T B r) ≤
      Fintype.card E * (r * (r * ((Δ ^ 2 + 1) ^ r * r))) := by
  refine (countQueries_unionOver_le _ _ _ fun e _ ↦ (countQueries_unionOver_le _ _ _
    fun m hm ↦ ?_).trans_eq (by rw [List.length_range])).trans_eq
      (by rw [length_toList, card_univ])
  rw [FreeM.countQueries_map]
  have hm' := (List.mem_range.mp hm).le
  exact (countQueries_level_le h p hΔ e hm').trans (Nat.mul_le_mul_right _ hm')

end Clusters

/-! ### The term of one cluster -/

section Term

variable [DecidableEq I] [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]

/-- Read a matrix on the region `S` as a matrix on the region `R ⊇ S`. -/
def readMatrix (R S : Finset V)
    (q : RegionConfig X S → RegionConfig X S → ClusterQuery X T B ℂ) :
    FreeM (ClusterQuery X T B) (Matrix (RegionConfig X R) (RegionConfig X R) ℂ) :=
  if hS : S ⊆ R then ofEntries fun α β ↦
    if ∀ w : {v // v ∈ R}, w.val ∉ S → α w = β w then
      FreeM.lift (q (fun w ↦ α ⟨w.val, hS w.property⟩) (fun w ↦ β ⟨w.val, hS w.property⟩))
    else pure 0
  else pure 0

variable (X) in
/-- The matrix `h i` on the region `R`, or zero if `R` does not contain its support. -/
def extend {S : Finset V} (R : Finset V) (K : Matrix (RegionConfig X S) (RegionConfig X S) ℂ) :
    Matrix (RegionConfig X R) (RegionConfig X R) ℂ :=
  if hS : S ⊆ R then subregionPlace hS K else 0

/-- The matrix `e^{tK} P e^{-2tK} P e^{tK}` with exponential series cut off after `m + 1` terms. -/
def sandwichProgram {n : Type} [Fintype n] [DecidableEq n] (t : ℝ) (m : ℕ) (P K : Matrix n n ℂ) :
    FreeM (ClusterQuery X T B) (Matrix n n ℂ) := do
  let K₁ ← (scalars X T B).smulMatrix t K
  let K₂ ← (scalars X T B).smulMatrix ((-(2 * t) : ℝ) : ℂ) K
  let E₁ ← (scalars X T B).taylor K₁ m
  let E₂ ← (scalars X T B).taylor K₂ m
  let M₁ ← (scalars X T B).mulMatrix E₁ P
  let M₂ ← (scalars X T B).mulMatrix M₁ E₂
  let M₃ ← (scalars X T B).mulMatrix M₂ P
  (scalars X T B).mulMatrix M₃ E₁

/-- The matrix computed by `sandwichProgram`. -/
def approxSandwich {A : Type*} [Ring A] [Algebra ℂ A] (t : ℝ) (m : ℕ) (P K : A) : A :=
  (∑ k ∈ range (m + 1), (k.factorial : ℂ)⁻¹ • ((t : ℂ) • K) ^ k) * P *
    (∑ k ∈ range (m + 1), (k.factorial : ℂ)⁻¹ • (((-(2 * t) : ℝ) : ℂ) • K) ^ k) * P *
    (∑ k ∈ range (m + 1), (k.factorial : ℂ)⁻¹ • ((t : ℂ) • K) ^ k)

/-- The term of the cluster `z`. -/
def termProgram (t : ℝ) (m : ℕ) (z : E × Finset I) : FreeM (ClusterQuery X T B)
    (Matrix (RegionConfig X (region T B z)) (RegionConfig X (region T B z)) ℂ) :=
  (scalars X T B).sumMatrix (fun Θ : Finset I ↦ do
    let K ← (scalars X T B).sumMatrix
      (fun i ↦ readMatrix (region T B z) (T i) (.term i)) Θ.toList
    let P ← readMatrix (region T B z) (B z.1) (.projection z.1)
    let S ← sandwichProgram t m P K
    (scalars X T B).smulMatrix ((-1) ^ #(z.2 \ Θ)) S) z.2.powerset.toList

variable [DecidableEq E] [Fintype I] [Fintype E]
  (h : ∀ i, Matrix (RegionConfig X (T i)) (RegionConfig X (T i)) ℂ)
  (p : ∀ e, Matrix (RegionConfig X (B e)) (RegionConfig X (B e)) ℂ)

/-- The matrix computed by `termProgram`. -/
def approxTerm (t : ℝ) (m : ℕ) (z : E × Finset I) :
    Matrix (RegionConfig X (region T B z)) (RegionConfig X (region T B z)) ℂ :=
  ∑ Θ ∈ z.2.powerset, ((-1 : ℂ) ^ #(z.2 \ Θ)) •
    approxSandwich t m (extend X (region T B z) (p z.1)) (∑ i ∈ Θ, extend X (region T B z) (h i))

omit [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] in
theorem scalars_isCorrect : (scalars X T B).IsCorrect (honest h p) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

theorem eval_readMatrix (R S : Finset V)
    (q : RegionConfig X S → RegionConfig X S → ClusterQuery X T B ℂ) :
    FreeM.eval (honest h p) (readMatrix R S q) =
      extend X R (Matrix.of fun a b ↦ honest h p (q a b)) := by
  by_cases hS : S ⊆ R
  · rw [readMatrix, extend, dite_eq_left hS, dite_eq_left hS, eval_ofEntries]
    ext α β
    rw [of_apply, subregionPlace_apply]
    split_ifs
    · rfl
    · rfl
  · rw [readMatrix, extend, dite_eq_right hS, dite_eq_right hS]; rfl

theorem countQueries_readMatrix_le (R S : Finset V)
    (q : RegionConfig X S → RegionConfig X S → ClusterQuery X T B ℂ) :
    FreeM.countQueries (honest h p) (readMatrix R S q) ≤ Fintype.card (RegionConfig X R) ^ 2 := by
  by_cases hS : S ⊆ R
  · rw [readMatrix, dite_eq_left hS]
    refine (countQueries_ofEntries_le _ _ (c := 1) fun α β ↦ ?_).trans_eq (mul_one _)
    split_ifs <;> simp
  · rw [readMatrix, dite_eq_right hS]; simp

omit [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] in
theorem eval_sandwichProgram {n : Type} [Fintype n] [DecidableEq n] (t : ℝ) (m : ℕ)
    (P K : Matrix n n ℂ) :
    FreeM.eval (honest h p) (sandwichProgram t m P K) = approxSandwich t m P K := by
  have hs := scalars_isCorrect h p
  simp only [sandwichProgram, FreeM.eval_bind, ScalarQueries.eval_smulMatrix hs,
    ScalarQueries.eval_taylor hs, ScalarQueries.eval_mulMatrix hs, approxSandwich]

omit [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] in
theorem countQueries_sandwichProgram_le {n : Type} [Fintype n] [DecidableEq n] (t : ℝ) (m : ℕ)
    (P K : Matrix n n ℂ) :
    FreeM.countQueries (honest h p) (sandwichProgram t m P K) ≤
      (8 * m + 10) * Fintype.card n ^ 3 := by
  simp only [sandwichProgram, FreeM.countQueries_bind]
  have h4 : Fintype.card n ^ 2 ≤ Fintype.card n ^ 3 := by
    rcases Nat.eq_zero_or_pos (Fintype.card n) with h | h
    · simp [h]
    · exact Nat.pow_le_pow_right h (by norm_num)
  have hs := fun c A ↦ (ScalarQueries.countQueries_smulMatrix_le (n := n) (S := scalars X T B)
    (oracle := honest h p) c A).trans h4
  have hm := fun A C ↦ ScalarQueries.countQueries_mulMatrix_le (n := n) (S := scalars X T B)
    (oracle := honest h p) A C
  have ht := fun A ↦ ScalarQueries.countQueries_taylor_le (n := n) (S := scalars X T B)
    (oracle := honest h p) A m
  refine (Nat.add_le_add (hs _ _) (Nat.add_le_add (hs _ _) (Nat.add_le_add (ht _)
    (Nat.add_le_add (ht _) (Nat.add_le_add (hm _ _) (Nat.add_le_add (hm _ _)
      (Nat.add_le_add (hm _ _) (hm _ _)))))))).trans_eq ?_
  ring

theorem eval_termProgram (t : ℝ) (m : ℕ) (z : E × Finset I) :
    FreeM.eval (honest h p) (termProgram t m z) = approxTerm h p t m z := by
  have hs := scalars_isCorrect h p
  rw [termProgram, ScalarQueries.eval_sumMatrix hs, sum_map_toList, approxTerm]
  refine sum_congr rfl fun Θ _ ↦ ?_
  simp only [FreeM.eval_bind, ScalarQueries.eval_smulMatrix hs, eval_sandwichProgram,
    ScalarQueries.eval_sumMatrix hs, sum_map_toList, eval_readMatrix]
  rfl

theorem countQueries_termProgram_le (t : ℝ) (m : ℕ) (z : E × Finset I) :
    FreeM.countQueries (honest h p) (termProgram t m z) ≤
      2 ^ #z.2 * ((2 * #z.2 + 8 * m + 13) * Fintype.card (RegionConfig X (region T B z)) ^ 3) := by
  set D := Fintype.card (RegionConfig X (region T B z))
  have h4 : D ^ 2 ≤ D ^ 3 := by
    rcases Nat.eq_zero_or_pos D with h | h
    · simp [h]
    · exact Nat.pow_le_pow_right h (by norm_num)
  refine (ScalarQueries.countQueries_sumMatrix_le _ (c := #z.2 * (D ^ 2 + D ^ 2) + (D ^ 2 +
    ((8 * m + 10) * D ^ 3 + D ^ 2))) _ fun Θ hΘ ↦ ?_).trans ?_
  · simp only [FreeM.countQueries_bind]
    refine Nat.add_le_add ((ScalarQueries.countQueries_sumMatrix_le _ _
      fun i _ ↦ countQueries_readMatrix_le h p _ _ _).trans ?_)
      (Nat.add_le_add (countQueries_readMatrix_le h p _ _ _)
        (Nat.add_le_add (countQueries_sandwichProgram_le h p t m _ _)
          (ScalarQueries.countQueries_smulMatrix_le _ _)))
    rw [length_toList]
    exact Nat.mul_le_mul_right _ (card_le_card (mem_powerset.mp (mem_toList.mp hΘ)))
  · rw [length_toList, card_powerset]
    refine Nat.mul_le_mul_left _ ?_
    calc _ = 2 * #z.2 * D ^ 2 + 3 * D ^ 2 + (8 * m + 10) * D ^ 3 := by ring
      _ ≤ 2 * #z.2 * D ^ 3 + 3 * D ^ 3 + (8 * m + 10) * D ^ 3 := by gcongr
      _ = _ := by ring

/-! ### The program -/

variable (X T B) in
/-- **The program**: the connected clusters of fewer than `r` terms and the matrix of each on its
own sites, with exponential series cut off after `m + 1` terms. -/
def program (t : ℝ) (r m : ℕ) : FreeM (ClusterQuery X T B) (Finset (E × Finset I) ×
    ∀ z, Matrix (RegionConfig X (region T B z)) (RegionConfig X (region T B z)) ℂ) := do
  let Z ← clustersProgram X T B r
  let g ← tabulate (fun _ ↦ 0) (termProgram t m) Z.toList
  pure (Z, g)

theorem eval_program_fst (t : ℝ) (r m : ℕ) :
    (FreeM.eval (honest h p) (program X T B t r m)).1 = clusters T B r := by
  simp only [program, FreeM.eval_bind, FreeM.eval_pure, eval_clustersProgram]

theorem eval_program_snd (t : ℝ) (r m : ℕ) {z : E × Finset I} (hz : z ∈ clusters T B r) :
    (FreeM.eval (honest h p) (program X T B t r m)).2 z = approxTerm h p t m z := by
  simp only [program, FreeM.eval_bind, FreeM.eval_pure, eval_clustersProgram]
  rw [eval_tabulate _ _ _ (mem_toList.mpr hz), eval_termProgram]

/-- **The number of elementary operations.** `D` bounds the dimension of the space of a cluster of
fewer than `r` terms. -/
theorem countQueries_program_le {Δ : ℕ} (hΔ : ∀ v, (graph T B).degree v ≤ Δ) (t : ℝ) {r m D : ℕ}
    (hD : ∀ z ∈ clusters T B r, Fintype.card (RegionConfig X (region T B z)) ≤ D) :
    FreeM.countQueries (honest h p) (program X T B t r m) ≤
      Fintype.card E * (r * (r * ((Δ ^ 2 + 1) ^ r * r))) +
        #(clusters T B r) * (2 ^ r * ((2 * r + 8 * m + 13) * D ^ 3)) := by
  simp only [program, FreeM.countQueries_bind, FreeM.countQueries_pure, eval_clustersProgram,
    add_zero]
  refine Nat.add_le_add (countQueries_clustersProgram_le h p hΔ r) ?_
  refine (countQueries_tabulate_le _ _ _ _ fun z hz ↦ ?_).trans_eq (by rw [length_toList])
  have hz' := mem_toList.mp hz
  have h1 := (mem_clusters.mp hz').1.le
  refine (countQueries_termProgram_le h p t m z).trans ?_
  have h2 := hD z hz'
  gcongr

end Term

end PEPS.HighTemperature

end TNLean
