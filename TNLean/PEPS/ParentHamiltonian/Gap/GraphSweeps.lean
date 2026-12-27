/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Gap.SweepMoments
public import QICLean.ManyBody.Hamiltonian.FrustrationFreeSweep
import QICLean.Analysis.Norm.MatrixToEuclidean
import QICLean.Algebra.Combinatorics.ConnectedSetCount

/-!
# Frustration-free correlations on a finite graph

We use the projection product and its exact light cone from QICLean with
the overlap graph of the interaction supports. The graph need not embed in
the plane, so periodic boundary conditions are allowed. A sweep followed by
its reverse is self-adjoint. Its low moments between separated perturbations
are constant. See Gosset and Huang, arXiv:1509.06360v3, Eqs. (3), (9), (15),
for the polynomial method with a different choice of polynomial.
-/

public section

open Matrix ManyBody SimpleGraph
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace TNLean.PEPS

variable {κ V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {T : κ → Finset V} {g R : ℕ}

/-- Process a list of layers, including layers run in reverse. -/
private theorem retained_layers
    (hR : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, G.edist x y ≤ R)
    (ls : List (List κ))
    (hp : ∀ l ∈ ls, l.Pairwise fun i j ↦ Disjoint (T i) (T j)) (U : Finset V) :
    retainedSet T U ls.flatten ⊆ graphNeighborhood G U (R * ls.length) := by
  induction ls generalizing U with
  | nil => exact subset_graphNeighborhood
  | cons l ls ih =>
    rw [List.flatten_cons, retainedSet_append]
    have h : retainedSet T U l ⊆ graphNeighborhood G U R := by
      apply retainedSet_subset_of_pairwise_disjoint subset_graphNeighborhood (hp l (by simp))
      intro i _ hi y hy
      obtain ⟨x, hx, hu⟩ := Finset.not_disjoint_iff.mp hi
      exact mem_graphNeighborhood.mpr ⟨x, hu, hR i x hx y hy⟩
    refine (ih (fun k hk ↦ hp k (List.mem_cons_of_mem _ hk)) _).trans
      ((graphNeighborhood_mono_left h).trans (graphNeighborhood_graphNeighborhood_subset.trans ?_))
    exact le_of_eq (by rw [List.length_cons]; congr 1; ring)

private theorem exists_sweep_word [Fintype κ] [DecidableEq κ]
    (hR : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, G.edist x y ≤ R)
    (hg : ∀ i, (overlapGraph T).degree i ≤ g) :
    ∃ l : List κ, l.Nodup ∧ (∀ i, i ∈ l) ∧ ∀ (a : ℕ) (U : Finset V),
      retainedSet T U (List.replicate a (l ++ l.reverse)).flatten ⊆
        graphNeighborhood G U (2 * R * (g + 1) * a) := by
  obtain ⟨c⟩ := colorable_succ_of_forall_degree_le _ hg
  let layer (j : Fin (g + 1)) := (Finset.univ.filter fun i ↦ c i = j).toList
  let ls := List.ofFn layer
  refine ⟨ls.flatten, ?_, ?_, ?_⟩
  · rw [List.nodup_flatten]
    refine ⟨fun l hl ↦ ?_, ?_⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
      exact Finset.nodup_toList _
    · refine List.pairwise_ofFn.mpr fun i j hij ↦ List.disjoint_left.mpr fun k hi hj ↦ ?_
      simp only [layer, Finset.mem_toList, Finset.mem_filter] at hi hj
      exact hij.ne (hi.2.symm.trans hj.2)
  · intro i
    exact List.mem_flatten.mpr ⟨layer (c i), List.mem_ofFn.mpr ⟨c i, rfl⟩, by simp [layer]⟩
  · have hp : ∀ l ∈ ls, l.Pairwise fun i j ↦ Disjoint (T i) (T j) := by
      intro l hl
      obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hl
      refine (Finset.nodup_toList _).pairwise_of_forall_ne fun i hi j hj hij ↦ ?_
      simp only [Finset.mem_toList, Finset.mem_filter] at hi hj
      exact c.disjoint_of_overlapGraph hij (hi.2.trans hj.2.symm)
    have hp' : ∀ l ∈ ls ++ (ls.map List.reverse).reverse,
        l.Pairwise fun i j ↦ Disjoint (T i) (T j) := by
      intro l hl
      rcases List.mem_append.mp hl with h | h
      · exact hp l h
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp h)
      exact List.pairwise_reverse.mpr ((hp k hk).imp fun hd ↦ hd.symm)
    intro a
    induction a with
    | zero => exact fun _ ↦ subset_graphNeighborhood
    | succ a ih =>
      intro U
      have h := retained_layers hR _ hp' U
      rw [List.flatten_append, ← List.reverse_flatten] at h
      rw [List.replicate_succ, List.flatten_cons, retainedSet_append]
      refine (ih _).trans ((graphNeighborhood_mono_left h).trans
        (graphNeighborhood_graphNeighborhood_subset.trans ?_))
      exact le_of_eq (by simp only [ls, List.length_append, List.length_reverse, List.length_map,
        List.length_ofFn]; congr 1; ring)

variable {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {Ω : EuclideanSpace ℂ (Config X)}
  {f : κ → Matrix (Config X) (Config X) ℂ}

local notation "clm" => toEuclideanCLM (n := Config X) (𝕜 := ℂ)

private theorem sweep_eq_retained (hf : ∀ i, f i ∈ supportedOperators X (T i))
    (hΩ : ∀ i, f i *ᵥ Ω.ofLp = Ω.ofLp) (l : List κ) {B : Matrix (Config X) (Config X) ℂ}
    {U : Finset V} (hB : B ∈ supportedOperators X U) :
    sweepProd f l *ᵥ (B *ᵥ Ω.ofLp) = retainedProd f T U l *ᵥ (B *ᵥ Ω.ofLp) := by
  induction l generalizing B U with
  | nil => rfl
  | cons i l ih =>
    rw [sweepProd, ← mulVec_mulVec, retainedProd]
    split_ifs with hd
    · rw [mulVec_mulVec _ (f i) B, (commute_of_mem_supportedOperators_of_disjoint (hf i) hB hd).eq,
        ← mulVec_mulVec, hΩ, ih hB]
    · rw [← mulVec_mulVec, mulVec_mulVec _ (f i) B]
      exact ih (mul_mem (supportedOperators_mono Finset.subset_union_left (hf i))
        (supportedOperators_mono Finset.subset_union_right hB))

private theorem sweep_moment {Φ : EuclideanSpace ℂ (Config X)}
    (hf : ∀ i, f i ∈ supportedOperators X (T i))
    (hs : ∀ i, (f i)ᴴ = f i) (hΩ : ∀ i, f i *ᵥ Ω.ofLp = Ω.ofLp)
    (hΦ : ∀ i, f i *ᵥ Φ.ofLp = Φ.ofLp) (l : List κ)
    {A B : Matrix (Config X) (Config X) ℂ} {U W : Finset V}
    (hA : A ∈ supportedOperators X U) (hB : B ∈ supportedOperators X W)
    (hd : Disjoint (retainedSet T W l) U) :
    ⟪clm A Φ, clm (sweepProd f l) (clm B Ω)⟫_ℂ = ⟪clm A Φ, clm B Ω⟫_ℂ := by
  let L := retainedProd f T W l
  have he : clm (sweepProd f l) (clm B Ω) = clm L (clm B Ω) :=
    congrArg (WithLp.toLp 2) (sweep_eq_retained hf hΩ l hB)
  have hc : Commute Lᴴ A :=
    commute_of_mem_supportedOperators_of_disjoint
      (star_mem (retainedProd_mem_supportedOperators hf W l)) hA hd
  have hl : clm Lᴴ Φ = Φ := congrArg (WithLp.toLp 2)
    (conjTranspose_retainedProd_mulVec_eq_self (T := T) (f := f) (Ω := Φ.ofLp)
      (fun i ↦ by rw [hs, hΦ]) W l)
  have hm : clm Lᴴ (clm A Φ) = clm A Φ := by
    change (clm Lᴴ * clm A) Φ = _
    rw [(hc.map clm).eq]
    exact congrArg (clm A) hl
  rw [he, ← conjTranspose_conjTranspose L, ← inner_toEuclideanCLM_left, hm]


private theorem sweep_adjoint (hs : ∀ i, (f i)ᴴ = f i) (l : List κ) :
    (sweepProd f l)ᴴ = sweepProd f l.reverse := by
  induction l with
  | nil => simp [sweepProd]
  | cons i l ih => simp [sweepProd, sweepProd_append, hs, ih]

private theorem sweep_fixed (hΩ : ∀ i, f i *ᵥ Ω.ofLp = Ω.ofLp) (l : List κ) :
    sweepProd f l *ᵥ Ω.ofLp = Ω.ofLp := by
  induction l with
  | nil => simp [sweepProd]
  | cons i l ih => rw [sweepProd, ← mulVec_mulVec, hΩ, ih]

private theorem sweep_norm (hs : ∀ i, IsStarProjection (f i)) (l : List κ)
    (x : EuclideanSpace ℂ (Config X)) : ‖clm (sweepProd f l) x‖ ≤ ‖x‖ := by
  induction l generalizing x with
  | nil => simp [sweepProd]
  | cons i l ih =>
    rw [sweepProd, map_mul]
    exact (ih (clm (f i) x)).trans ((norm_toEuclideanLin_apply_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hs i).norm_le))

variable [Fintype κ] [DecidableEq κ] {γ : ℝ}
  {P : κ → Matrix (Config X) (Config X) ℂ}

open scoped Classical in
private theorem sweep_contraction (hp : ∀ i, IsStarProjection (P i))
    (hs : ∀ i, P i ∈ supportedOperators X (T i))
    (hg : ∀ i, (overlapGraph T).degree i ≤ g)
    (l : List κ) (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    (x : EuclideanSpace ℂ (Config X))
    (hgap : let y := clm (sweepProd (fun i ↦ 1 - P i) l) x
            γ * ‖y‖ ^ 2 ≤ (⟪y, clm (∑ i, P i) y⟫_ℂ).re) :
    (((g : ℝ) + 1) ^ 2 + γ) * ‖clm (sweepProd (fun i ↦ 1 - P i) l) x‖ ^ 2 ≤
      ((g : ℝ) + 1) ^ 2 * ‖x‖ ^ 2 := by
  let Q := wordProjections P l
  have hQ : ∀ i (hi : i < l.length), Q i = clm (P l[i]) := fun i hi ↦ by
    simp [Q, wordProjections, List.getElem?_eq_getElem hi]
  have hd : ∀ i < l.length, ((Finset.range l.length).filter
      fun j ↦ j ≠ i ∧ ¬Commute (Q i) (Q j)).card ≤ g := by
    intro i hi
    refine (Finset.card_le_card_of_injOn (fun j ↦ l.getD j l[i])
      (t := (overlapGraph T).neighborFinset l[i]) ?_ ?_).trans (hg _)
    · intro j hj
      obtain ⟨hjr, hji, hc⟩ := Finset.mem_filter.mp hj
      have hj' := Finset.mem_range.mp hjr
      rw [Finset.mem_coe, mem_neighborFinset, overlapGraph_adj_iff_not_disjoint]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
      refine ⟨fun heq ↦ hji (hl.getElem_inj_iff.mp heq.symm), fun h ↦ hc ?_⟩
      rw [hQ i hi, hQ j hj']
      exact (commute_of_mem_supportedOperators_of_disjoint (hs _) (hs _) h).map clm
    · intro j hj k hk hjk
      have hj' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      have hk' := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj',
        List.getElem?_eq_getElem hk', Option.getD_some] at hjk
      exact hl.getElem_inj_iff.mp hjk
  have hstar : ∀ i, IsStarProjection (Q i) := by
    intro i
    by_cases hi : i < l.length
    · rw [hQ i hi]
      exact (hp _).map clm
    · simp [Q, wordProjections, List.getElem?_eq_none (by omega : l.length ≤ i),
        IsStarProjection.zero]
  have hsum : ∑ i ∈ Finset.range l.length, Q i = clm (∑ i, P i) := by
    rw [map_sum]
    exact sum_range_option_elim _ hl hall
  have hbound := ContinuousLinearMap.re_inner_sum_complementProd_le hstar
    (m := l.length) (g := g + 1) (fun i hi ↦ (hd i hi).trans (Nat.le_succ g)) x
  rw [hsum, Nat.cast_add, Nat.cast_one] at hbound
  dsimp only at hgap
  rw [toEuclideanCLM_sweepProd] at hgap ⊢
  have h := hgap.trans hbound
  linarith only [h]

omit [Fintype κ] [DecidableEq κ] in
private theorem sweep_inner (hs : ∀ i, (f i)ᴴ = f i)
    (hΩ : ∀ i, f i *ᵥ Ω.ofLp = Ω.ofLp) (l : List κ) (z : EuclideanSpace ℂ (Config X)) :
    ⟪Ω, clm (sweepProd f l) z⟫_ℂ = ⟪Ω, z⟫_ℂ := by
  have h : clm (sweepProd f l)ᴴ Ω = Ω := by
    rw [sweep_adjoint hs]
    exact congrArg (WithLp.toLp 2) (sweep_fixed hΩ _)
  rw [← conjTranspose_conjTranspose (sweepProd f l), ← inner_toEuclideanCLM_left, h]

/-- Inverse-square gap bound from two separated perturbations of a common zero
vector of local projectors. The number `g` bounds the degree of the overlap graph,
and `R` bounds each support diameter. No volume or support prefactor is needed. -/
theorem gap_mul_sq_inner_le_of_separated
    (hp : ∀ i, IsStarProjection (P i)) (hs : ∀ i, P i ∈ supportedOperators X (T i))
    (hΩ : ∀ i, P i *ᵥ Ω.ofLp = 0) (hg : ∀ i, (overlapGraph T).degree i ≤ g)
    (hR : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, G.edist x y ≤ R) (hγ : 0 ≤ γ)
    (hgap : ∀ x, ⟪Ω, x⟫_ℂ = 0 → γ * ‖x‖ ^ 2 ≤ (⟪x, clm (∑ i, P i) x⟫_ℂ).re)
    {A B : Matrix (Config X) (Config X) ℂ} {U W : Finset V} {m : ℕ}
    (hA : A ∈ supportedOperators X U) (hB : B ∈ supportedOperators X W)
    (hc : ⟪Ω, clm B Ω⟫_ℂ = 0) (hd : IsGraphSeparated G U W (2 * R * (g + 1) * m)) :
    γ * ((m : ℝ) * ‖⟪clm A Ω, clm B Ω⟫_ℂ‖) ^ 2 ≤
      (((g : ℝ) + 1) ^ 2 + γ) * ‖clm B Ω‖ ^ 2 * ‖clm A Ω‖ ^ 2 := by
  obtain ⟨l, hl, hall, hprop⟩ := exists_sweep_word hR hg
  let F := fun i ↦ 1 - P i
  have hf : ∀ i, F i ∈ supportedOperators X (T i) := fun i ↦ sub_mem (one_mem _) (hs i)
  have hfp : ∀ i, IsStarProjection (F i) := fun i ↦ (hp i).one_sub
  have hfs : ∀ i, (F i)ᴴ = F i := fun i ↦ (hfp i).isSelfAdjoint
  have hfix : ∀ i, F i *ᵥ Ω.ofLp = Ω.ofLp := fun i ↦ by
    rw [show F i = 1 - P i from rfl, sub_mulVec, one_mulVec, hΩ, sub_zero]
  refine gap_mul_sq_inner_le_of_sweep (D := clm (sweepProd F (l ++ l.reverse)))
    ?_ ?_ hc ?_ (sq_nonneg _) hγ ?_
  · intro x y
    rw [inner_toEuclideanCLM_left, sweep_adjoint hfs, List.reverse_append, List.reverse_reverse]
  · exact congrArg (WithLp.toLp 2) (sweep_fixed hfix _)
  · intro a ha
    rw [← map_pow, ← sweepProd_flatten_replicate]
    apply sweep_moment hf hfs hfix hfix _ hA hB
    exact Finset.disjoint_left.mpr fun _ hx hu ↦ hd.symm.notMem_graphNeighborhood hu
      (graphNeighborhood_mono G W (Nat.mul_le_mul_left _ ha.le) (hprop a W hx))
  · intro x hx
    rw [sweepProd_append, map_mul]
    refine le_trans ?_ (sweep_contraction hp hs hg l hl hall x
      (hgap _ ((sweep_inner hfs hfix l x).trans hx)))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (sweep_norm hfp l.reverse (clm (sweepProd F l) x)) 2) (add_nonneg (sq_nonneg _) hγ)

/-- Exponential suppression of the excited-space matrix element for a possibly degenerate
frustration-free ground space. Both vectors and both supports can be arbitrary. In particular
the bound has no factor growing with the circumference of a strip. -/
theorem norm_inner_excited_le_of_separated
    (hp : ∀ i, IsStarProjection (P i)) (hs : ∀ i, P i ∈ supportedOperators X (T i))
    {Q : EuclideanSpace ℂ (Config X) →L[ℂ] EuclideanSpace ℂ (Config X)}
    (hQ : IsStarProjection Q) (hz : ∀ i x, P i *ᵥ (Q x).ofLp = 0)
    (hg : ∀ i, (overlapGraph T).degree i ≤ g)
    (hR : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, G.edist x y ≤ R) (hγ : 0 ≤ γ)
    (hgap : ∀ x, Q x = 0 → γ * ‖x‖ ^ 2 ≤ (⟪x, clm (∑ i, P i) x⟫_ℂ).re)
    {A B : Matrix (Config X) (Config X) ℂ} {U W : Finset V} {m : ℕ}
    (hA : A ∈ supportedOperators X U) (hB : B ∈ supportedOperators X W)
    (hd : IsGraphSeparated G U W (2 * R * (g + 1) * m))
    (x y : EuclideanSpace ℂ (Config X)) :
    ‖⟪clm A (Q x), (1 - Q) (clm B (Q y))⟫_ℂ‖ ≤ ‖clm A (Q x)‖ *
      ((√(1 + γ / ((g : ℝ) + 1) ^ 2))⁻¹ ^ m * ‖(1 - Q) (clm B (Q y))‖) := by
  obtain ⟨l, hl, hall, hprop⟩ := exists_sweep_word hR hg
  let F := fun i ↦ 1 - P i
  have hf : ∀ i, F i ∈ supportedOperators X (T i) := fun i ↦ sub_mem (one_mem _) (hs i)
  have hfp : ∀ i, IsStarProjection (F i) := fun i ↦ (hp i).one_sub
  have hfs : ∀ i, (F i)ᴴ = F i := fun i ↦ (hfp i).isSelfAdjoint
  have hfix : ∀ z i, F i *ᵥ (Q z).ofLp = (Q z).ofLp := fun z i ↦ by
    rw [show F i = 1 - P i from rfl, sub_mulVec, one_mulVec, hz, sub_zero]
  have hker : ∀ k z, Q z = 0 → Q (clm (sweepProd F k) z) = 0 := by
    intro k z h
    refine ext_inner_left ℂ fun w ↦ ?_
    rw [← ContinuousLinearMap.IsStarProjection.inner_apply_left hQ, sweep_inner hfs (hfix w),
      ContinuousLinearMap.IsStarProjection.inner_apply_left hQ, h]
  let D := clm (sweepProd F (l ++ l.reverse))
  have hstep : ∀ z, Q z = 0 →
      (((g : ℝ) + 1) ^ 2 + γ) * ‖D z‖ ^ 2 ≤ ((g : ℝ) + 1) ^ 2 * ‖z‖ ^ 2 := by
    intro z h
    unfold D
    rw [sweepProd_append, map_mul]
    refine le_trans ?_ (sweep_contraction hp hs hg l hl hall z (hgap _ (hker l z h)))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (sweep_norm hfp l.reverse (clm (sweepProd F l) z)) 2) (add_nonneg (sq_nonneg _) hγ)
  let v := clm B (Q y)
  have hw : Q ((1 - Q) v) = 0 := by
    change Q (v - Q v) = 0
    rw [map_sub, ContinuousLinearMap.IsStarProjection.apply_apply_self hQ, sub_self]
  have hpow := ContinuousLinearMap.norm_pow_le_of_one_step_gap (D := D)
    (Q := fun z ↦ Q z = 0) hγ (hker (l ++ l.reverse)) hstep m hw
  have hm : ⟪clm A (Q x), (D ^ m) v⟫_ℂ = ⟪clm A (Q x), v⟫_ℂ := by
    unfold D
    rw [← map_pow, ← sweepProd_flatten_replicate]
    apply sweep_moment hf hfs (hfix y) (hfix x) _ hA hB
    exact Finset.disjoint_left.mpr fun _ hx hu ↦ hd.symm.notMem_graphNeighborhood hu (hprop m W hx)
  have hQpow : ∀ n : ℕ, (D ^ n) (Q v) = Q v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ']
      change D ((D ^ n) (Q v)) = _
      rw [ih]
      exact congrArg (WithLp.toLp 2) (sweep_fixed (hfix v) _)
  have hval : ⟪clm A (Q x), (D ^ m) ((1 - Q) v)⟫_ℂ = ⟪clm A (Q x), (1 - Q) v⟫_ℂ := by
    change ⟪clm A (Q x), (D ^ m) (v - Q v)⟫_ℂ = ⟪clm A (Q x), v - Q v⟫_ℂ
    rw [map_sub, hQpow, inner_sub_right, inner_sub_right, hm]
  rw [← hval]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hpow (norm_nonneg _))

end TNLean.PEPS
