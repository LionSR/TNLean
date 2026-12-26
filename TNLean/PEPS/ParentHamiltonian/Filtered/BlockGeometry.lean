/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Filtered.BlockSwitch
public import TNLean.PEPS.ParentHamiltonian.Filtered.LocalSchedule

/-!
# Blocks of the size of the light cone

The filters of a lattice system are divided into blocks around a maximal family of centres at
distance larger than `2q`. If balls of twice the radius have at most `κ` times as many sites, a ball
of radius `O(q)` meets only a constant number of blocks. For `q` of the order of the radius of the
light cone it follows that the blocks need a constant number of colours, and that the light cones of
all blocks together contain `O(N)` parent terms. This is used to switch on whole blocks in the
preparation of Ge, Molnár and Cirac, arXiv:1508.00570v2; the source considers single filters only.

## Main results

* `CommutingFilters.exists_isNet` — the blocks around the centres.
* `CommutingFilters.IsNet.card_colours_le`, `CommutingFilters.IsNet.sum_card_nearTerms_le` — the
  number of overlapping light cones and the total size of the light cones.
-/

@[expose] public section

noncomputable section

namespace TNLean.PEPS.CommutingFilters

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {N K : ℕ} {S : Fin N → Finset V}
  {T : E → Finset V} {G : SimpleGraph V} {κ D : ℕ}

/-- Balls of twice the radius have at most `κ` times as many sites. A regular lattice and its boxes
have this property. -/
def IsDoubling (G : SimpleGraph V) (κ : ℕ) : Prop :=
  ∀ v r, (ball G v (2 * r)).card ≤ κ * (ball G v r).card

omit [DecidableEq V] in
theorem IsDoubling.mono {κ' : ℕ} (h : IsDoubling G κ) (hκ : κ ≤ κ') : IsDoubling G κ' :=
  fun v r ↦ (h v r).trans (Nat.mul_le_mul_right _ hκ)

omit [DecidableEq V] in
theorem mem_ball_iff {v w : V} {r : ℕ} : w ∈ ball G v r ↔ G.edist v w ≤ r := by
  classical simp [ball]

omit [Fintype V] [DecidableEq V] in
private theorem edist_symm_le {v w : V} {n : ℕ∞} (h : G.edist v w ≤ n) : G.edist w v ≤ n := by
  rwa [SimpleGraph.edist_comm]

omit [DecidableEq V] in
private theorem card_ball_two_pow_le (h : IsDoubling G κ) (v : V) (r m : ℕ) :
    (ball G v (2 ^ m * r)).card ≤ κ ^ m * (ball G v r).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc (ball G v (2 ^ (m + 1) * r)).card = (ball G v (2 * (2 ^ m * r))).card := by
          congr 2; ring
      _ ≤ κ * (κ ^ m * (ball G v r).card) := (h v _).trans (Nat.mul_le_mul_left _ ih)
      _ = _ := by ring

omit [DecidableEq V] in
/-- **Packing.** At most `κ^4` points at mutual distance larger than `2q` lie in a ball of radius
`7q`. -/
theorem card_separated_le (h : IsDoubling G κ) {ι : Type*} (I : Finset ι) (y : ι → V) {q : ℕ}
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ G.edist (y i) (y j) ≤ (2 * q : ℕ)) (x : V)
    (hx : ∀ i ∈ I, G.edist x (y i) ≤ (7 * q : ℕ)) : I.card ≤ κ ^ 4 := by
  classical
  set B := ball G x (8 * q)
  have hB : 0 < B.card := Finset.card_pos.mpr
    ⟨x, mem_ball_iff.mpr (by rw [SimpleGraph.edist_self]; exact zero_le)⟩
  have h1 : ∀ i ∈ I, B.card ≤ κ ^ 4 * (ball G (y i) q).card := fun i hi ↦ by
    refine (Finset.card_le_card fun z hz ↦ mem_ball_iff.mpr ?_).trans
      (card_ball_two_pow_le h (y i) q 4)
    refine (G.edist_triangle (v := x)).trans ((add_le_add
      (edist_symm_le (hx i hi)) (mem_ball_iff.mp hz)).trans ?_)
    exact_mod_cast (by omega : 7 * q + 8 * q ≤ 2 ^ 4 * q)
  have h2 : ∑ i ∈ I, (ball G (y i) q).card ≤ B.card := by
    rw [← Finset.card_biUnion]
    · refine Finset.card_le_card (Finset.biUnion_subset.mpr fun i hi z hz ↦ mem_ball_iff.mpr ?_)
      refine (G.edist_triangle (v := y i)).trans ((add_le_add (hx i hi)
        (mem_ball_iff.mp hz)).trans ?_)
      exact_mod_cast (by omega : 7 * q + q ≤ 8 * q)
    · refine fun i hi j hj hij ↦ Finset.disjoint_left.mpr fun z hz hz' ↦ hsep i hi j hj hij ?_
      refine (G.edist_triangle (v := z)).trans ((add_le_add (mem_ball_iff.mp hz)
        (edist_symm_le (mem_ball_iff.mp hz'))).trans ?_)
      exact_mod_cast (by omega : q + q ≤ 2 * q)
  have h3 : I.card * B.card ≤ κ ^ 4 * B.card := by
    calc I.card * B.card = ∑ _i ∈ I, B.card := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ i ∈ I, κ ^ 4 * (ball G (y i) q).card := Finset.sum_le_sum h1
      _ = κ ^ 4 * ∑ i ∈ I, (ball G (y i) q).card := by rw [Finset.mul_sum]
      _ ≤ _ := Nat.mul_le_mul_left _ h2
  exact Nat.le_of_mul_le_mul_right h3 hB

/-- The filters `ctr k` are centres at distance larger than `2q`, and every filter `i` in the block
`k` lies within the distance `κ + 2q` of the centre `ctr k`. -/
structure IsNet (G : SimpleGraph V) (S : Fin N → Finset V) (κ q : ℕ) (ctr : Fin K → Fin N)
    (b : Fin N → Fin K) : Prop where
  separated : ∀ k l, k ≠ l → ∀ x ∈ S (ctr k), ∀ y ∈ S (ctr l), ¬ G.edist x y ≤ (2 * q : ℕ)
  near : ∀ i, ∀ x ∈ S i, ∃ y ∈ S (ctr (b i)), G.edist x y ≤ (κ + 2 * q : ℕ)

omit [Fintype V] [DecidableEq V] in
/-- A maximal family of separated filters. -/
theorem exists_isNet (hS : ∀ n, ∀ x ∈ S n, ∀ y ∈ S n, G.edist x y ≤ κ) (q : ℕ) :
    ∃ (K : ℕ) (_ : K ≤ N) (ctr : Fin K → Fin N) (b : Fin N → Fin K), IsNet G S κ q ctr b := by
  classical
  let far : Fin N → Fin N → Prop := fun i j ↦
    ∀ x ∈ S i, ∀ y ∈ S j, ¬ G.edist x y ≤ (2 * q : ℕ)
  have hsymm : ∀ i j, far i j → far j i := fun i j h x hx y hy h1 ↦
    h y hy x hx (by rwa [SimpleGraph.edist_comm])
  obtain ⟨I, hI, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun I : Finset (Fin N) ↦ ∀ i ∈ I, ∀ j ∈ I, i ≠ j → far i j)
    Finset.card ⟨∅, by simp⟩
  have hI := (Finset.mem_filter.mp hI).2
  have hnear : ∀ i, ∃ c : I, ∀ x ∈ S i, ∃ y ∈ S c, G.edist x y ≤ (κ + 2 * q : ℕ) := by
    intro i
    by_cases hi : i ∈ I
    · exact ⟨⟨i, hi⟩, fun x hx ↦ ⟨x, hx, by rw [SimpleGraph.edist_self]; exact zero_le⟩⟩
    · have h1 : ∃ c ∈ I, ¬ far i c := by
        by_contra h2
        push Not at h2
        have h3 := hmax (insert i I) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        · rw [Finset.card_insert_of_notMem hi] at h3; omega
        · intro a ha b hb hab
          rcases Finset.mem_insert.mp ha with ha' | ha' <;>
            rcases Finset.mem_insert.mp hb with hb' | hb'
          · exact absurd (ha'.trans hb'.symm) hab
          · rw [ha']; exact h2 b hb'
          · rw [hb']; exact hsymm _ _ (h2 a ha')
          · exact hI a ha' b hb' hab
      obtain ⟨c, hc, h2⟩ := h1
      simp only [far] at h2
      push Not at h2
      obtain ⟨x', hx', y, hy, hxy⟩ := h2
      refine ⟨⟨c, hc⟩, fun x hx ↦ ⟨y, hy, (G.edist_triangle (v := x')).trans ?_⟩⟩
      rw [Nat.cast_add]
      exact add_le_add (hS i x hx x' hx') hxy
  choose a ha using hnear
  refine ⟨I.card, by simpa using I.card_le_univ, fun k ↦ I.equivFin.symm k,
    fun i ↦ I.equivFin (a i), fun k l hkl ↦ ?_, fun i x hx ↦ ?_⟩
  · exact hI _ (I.equivFin.symm k).property _ (I.equivFin.symm l).property fun h ↦
      hkl (I.equivFin.symm.injective (Subtype.ext h))
  · rw [Equiv.symm_apply_apply]; exact ha i x hx

omit [Fintype V] [DecidableEq V] in
theorem IsNet.perm {q : ℕ} {ctr : Fin K → Fin N} {b : Fin N → Fin K} (h : IsNet G S κ q ctr b)
    (σ : Equiv.Perm (Fin K)) : IsNet G S κ q (ctr ∘ σ) (σ.symm ∘ b) where
  separated k l hkl := h.separated _ _ (σ.injective.ne hkl)
  near i x hx := by
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
    exact h.near i x hx

namespace IsNet

variable {q R : ℕ} {ctr : Fin K → Fin N} {b : Fin N → Fin K}

omit [Fintype V] in
/-- The light cone of radius `R ≤ q - 2κ` around a block lies near its centre. -/
theorem exists_edist_le (h : IsNet G S κ q ctr b) (hG : BoundedGeometry G S T κ)
    (hR : R + 2 * κ ≤ q) {k : Fin K} {z : V}
    (hz : z ∈ nearRegion G S T (blockSupport S b k) (R : ℝ)) :
    ∃ y ∈ S (ctr k), G.edist z y ≤ (3 * q : ℕ) := by
  obtain ⟨x, hx, h1⟩ := exists_edist_le_of_mem_nearRegion hG le_rfl hz
  obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨y, hy, h2⟩ := h.near i x hxi
  rw [(Finset.mem_filter.mp hi).2] at hy
  refine ⟨y, hy, (G.edist_triangle (v := x)).trans ((add_le_add (edist_symm_le h1) h2).trans ?_)⟩
  exact_mod_cast (by omega : R + κ + (κ + 2 * q) ≤ 3 * q)

omit [Fintype V] in
/-- The diameter of the light cone of a block. -/
theorem edist_nearRegion_le (h : IsNet G S κ q ctr b) (hG : BoundedGeometry G S T κ)
    (hS : ∀ n, ∀ x ∈ S n, ∀ y ∈ S n, G.edist x y ≤ κ) (hR : R + 2 * κ ≤ q) (k : Fin K) :
    ∀ x ∈ nearRegion G S T (blockSupport S b k) (R : ℝ),
      ∀ y ∈ nearRegion G S T (blockSupport S b k) (R : ℝ), G.edist x y ≤ (7 * q : ℕ) := by
  intro x hx y hy
  obtain ⟨u, hu, h1⟩ := h.exists_edist_le hG hR hx
  obtain ⟨w, hw, h2⟩ := h.exists_edist_le hG hR hy
  refine (G.edist_triangle (v := u)).trans ((add_le_add h1 ((G.edist_triangle (v := w)).trans
    (add_le_add (hS _ u hu w hw) (edist_symm_le h2)))).trans ?_)
  exact_mod_cast (by omega : 3 * q + (κ + 3 * q) ≤ 7 * q)

/-- The number of blocks whose light cones overlap with a given one. -/
theorem card_colours_le (h : IsNet G S κ q ctr b) (hG : BoundedGeometry G S T κ)
    (hS : ∀ n, ∀ x ∈ S n, ∀ y ∈ S n, G.edist x y ≤ κ) (hκ : IsDoubling G κ)
    (hR : R + 2 * κ ≤ q) (k : Fin K) :
    (Finset.univ.filter fun l ↦ ¬ Disjoint (nearRegion G S T (blockSupport S b k) (R : ℝ))
      (nearRegion G S T (blockSupport S b l) (R : ℝ))).card ≤ κ ^ 4 := by
  classical
  set I := Finset.univ.filter fun l ↦ ¬ Disjoint (nearRegion G S T (blockSupport S b k) (R : ℝ))
      (nearRegion G S T (blockSupport S b l) (R : ℝ))
  rcases I.eq_empty_or_nonempty with h0 | ⟨l₀, hl₀⟩
  · rw [h0]; exact Nat.zero_le _
  have h1 : ∀ l ∈ I, ∃ x ∈ S (ctr k), ∃ y ∈ S (ctr l), G.edist x y ≤ (6 * q : ℕ) := fun l hl ↦ by
    obtain ⟨z, hz, hz'⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hl).2
    obtain ⟨x, hx, h2⟩ := h.exists_edist_le hG hR hz
    obtain ⟨y, hy, h3⟩ := h.exists_edist_le hG hR hz'
    refine ⟨x, hx, y, hy, (G.edist_triangle (v := z)).trans
      ((add_le_add (edist_symm_le h2) h3).trans ?_)⟩
    exact_mod_cast (by omega : 3 * q + 3 * q ≤ 6 * q)
  obtain ⟨x₀, hx₀, -⟩ := h1 l₀ hl₀
  have h2 : ∀ l, ∃ y, l ∈ I → y ∈ S (ctr l) ∧ G.edist x₀ y ≤ (7 * q : ℕ) := fun l ↦ by
    by_cases hl : l ∈ I
    · obtain ⟨x, hx, y, hy, h3⟩ := h1 l hl
      refine ⟨y, fun _ ↦ ⟨hy, (G.edist_triangle (v := x)).trans ((add_le_add
        (hS _ x₀ hx₀ x hx) h3).trans ?_)⟩⟩
      exact_mod_cast (by omega : κ + 6 * q ≤ 7 * q)
    · exact ⟨x₀, fun h ↦ absurd h hl⟩
  choose y hy using h2
  exact card_separated_le hκ I y (fun i hi j hj hij ↦
    h.separated i j hij _ (hy i hi).1 _ (hy j hj).1) x₀ fun i hi ↦ (hy i hi).2

omit [Fintype V] [DecidableEq V] in
private theorem mem_nearRegion_of_nearTerms [DecidableEq V] {Z : Finset V} {e : E} {ρ : ℝ}
    (he : e ∈ nearTerms G T Z ρ) : ∃ x ∈ T e, x ∈ nearRegion G S T Z ρ := by
  have h1 := he
  simp only [nearTerms, Finset.mem_filter, Finset.mem_univ, true_and] at h1
  obtain ⟨x, hx, -⟩ := h1
  exact ⟨x, hx, Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_union_left _ hx⟩⟩

/-- The light cones of all blocks together contain `O(N)` parent terms. -/
theorem sum_card_nearTerms_le (h : IsNet G S κ q ctr b) (hG : BoundedGeometry G S T κ)
    (hκ : IsDoubling G κ) (hR : R + 2 * κ ≤ q) :
    ∑ k, (nearTerms G T (blockSupport S b k) (R : ℝ)).card ≤ κ ^ 4 * (κ * N) := by
  classical
  have h1 : ∀ e : E, (Finset.univ.filter fun k ↦
      e ∈ nearTerms G T (blockSupport S b k) (R : ℝ)).card ≤ κ ^ 4 := fun e ↦ by
    set I := Finset.univ.filter fun k ↦ e ∈ nearTerms G T (blockSupport S b k) (R : ℝ)
    rcases I.eq_empty_or_nonempty with h0 | ⟨k₀, hk₀⟩
    · rw [h0]; exact Nat.zero_le _
    obtain ⟨x₀, hx₀, -⟩ := mem_nearRegion_of_nearTerms (S := S) (Finset.mem_filter.mp hk₀).2
    have h2 : ∀ k, ∃ y, k ∈ I → y ∈ S (ctr k) ∧ G.edist x₀ y ≤ (7 * q : ℕ) := fun k ↦ by
      by_cases hk : k ∈ I
      · obtain ⟨x, hx, hx'⟩ := mem_nearRegion_of_nearTerms (S := S) (Finset.mem_filter.mp hk).2
        obtain ⟨y, hy, h3⟩ := h.exists_edist_le hG hR hx'
        refine ⟨y, fun _ ↦ ⟨hy, (G.edist_triangle (v := x)).trans ((add_le_add
          (hG.diam_region e x₀ (Finset.mem_union_left _ hx₀) x (Finset.mem_union_left _ hx))
          h3).trans ?_)⟩⟩
        exact_mod_cast (by omega : κ + 3 * q ≤ 7 * q)
      · exact ⟨x₀, fun h ↦ absurd h hk⟩
    choose y hy using h2
    exact card_separated_le hκ I y (fun i hi j hj hij ↦
      h.separated i j hij _ (hy i hi).1 _ (hy j hj).1) x₀ fun i hi ↦ (hy i hi).2
  calc ∑ k, (nearTerms G T (blockSupport S b k) (R : ℝ)).card
      = ∑ e : E, (Finset.univ.filter fun k ↦
          e ∈ nearTerms G T (blockSupport S b k) (R : ℝ)).card := by
        have h2 : ∀ s : Finset E, s.card = ∑ e : E, if e ∈ s then 1 else 0 := fun s ↦ by simp
        rw [Finset.sum_congr rfl fun k _ ↦ h2 _, Finset.sum_comm]
        exact Finset.sum_congr rfl fun e _ ↦ (Finset.card_filter _ _).symm
    _ ≤ ∑ _e : E, κ ^ 4 := Finset.sum_le_sum fun e _ ↦ h1 e
    _ = κ ^ 4 * Fintype.card E := by rw [Finset.sum_const, smul_eq_mul, mul_comm]; rfl
    _ ≤ _ := Nat.mul_le_mul_left _ hG.card_le

/-- The number of parent terms in the light cone of one block. -/
theorem card_nearTerms_le (h : IsNet G S κ q ctr b) (hG : BoundedGeometry G S T κ)
    (hG' : PolynomialGeometry G S κ D) (hR : R + 2 * κ ≤ q) (k : Fin K) :
    (nearTerms G T (blockSupport S b k) (R : ℝ)).card ≤ κ * (κ * (3 * q + 2) ^ D * κ) := by
  refine (Finset.card_le_card fun e he ↦ ?_).trans
    (card_localTerms_le hG hG' (ctr k) (ρ := (3 * q + 1 : ℕ)) le_rfl)
  obtain ⟨x, hx, hx'⟩ := mem_nearRegion_of_nearTerms (S := S) he
  obtain ⟨y, hy, h1⟩ := h.exists_edist_le hG hR hx'
  simp only [localTerms, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨x, hx, y, hy, 3 * q, h1, by exact_mod_cast Nat.lt_succ_self _⟩

end IsNet

end TNLean.PEPS.CommutingFilters
