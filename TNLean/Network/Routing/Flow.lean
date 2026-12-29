/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Network.Routing.Cuts
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Order.Int.LeastGreatest

/-!
# Integral routing from an unknown source

A tensor index of dimension `2^k` can be transmitted as `k` bits.
The source is free to be chosen. The alternative to a flow is a
partition on which every part has insufficient capacity.

Flows are given in signed coordinates. A positive entry runs from the
left endpoint to the right endpoint, without a requirement of positivity
relative to that reference direction. No tensor representation theorem
is assumed in this argument.
-/

@[expose] public section

open Finset
namespace TNLean.Network.Routing.Graph

variable {V E : Type*} [DecidableEq V] (G : Graph V E)

/-- The magnitude on each edge must fit its capacity. -/
def Bounded (f : E → ℤ) : Prop :=
  ∀ e, -(G.width e : ℤ) ≤ f e ∧ f e ≤ (G.width e : ℤ)

variable [Fintype E]

/-- Net inflow, with the convention that a loop contributes zero. -/
def net (f : E → ℤ) (i : V) : ℤ :=
  ∑ e, ((if i = G.right e then f e else 0) - (if i = G.left e then f e else 0))

/-- The contribution of a single edge to the net inflow of a set. -/
def incoming (f : E → ℤ) (S : Finset V) (e : E) : ℤ :=
  (if G.right e ∈ S then f e else 0) - (if G.left e ∈ S then f e else 0)

theorem sum_net (f : E → ℤ) (S : Finset V) :
    ∑ i ∈ S, G.net f i = ∑ e, G.incoming f S e := by
  unfold net
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [sum_sub_distrib]
  simp [incoming]

theorem net_le_cut {f : E → ℤ} (hf : G.Bounded f) (S : Finset V) :
    ∑ i ∈ S, G.net f i ≤ (G.cut S : ℤ) := by
  rw [sum_net, cut, Nat.cast_sum]
  apply sum_le_sum
  intro e _
  have := hf e
  by_cases hl : G.left e ∈ S <;> by_cases hr : G.right e ∈ S <;>
    simp [incoming, crossing, hl, hr] <;> omega

/-- Only the source can supply indices. All other demands are met exactly. -/
def Supplies (a : V → ℕ) (z : V) (f : E → ℤ) : Prop :=
  G.Bounded f ∧ ∀ i, i ≠ z → G.net f i = a i

theorem admissible_of_supplies {a : V → ℕ} {z : V} {f : E → ℤ} (h : G.Supplies a z f) :
    G.Admissible a z := by
  intro S hs
  have he : ∑ i ∈ S, G.net f i = ∑ i ∈ S, (a i : ℤ) := by
    exact sum_congr rfl fun i hi ↦ h.2 i (by rintro rfl; exact hs hi)
  have := G.net_le_cut h.1 S
  rw [he, ← Nat.cast_sum] at this
  exact_mod_cast this

private def mark (i x : V) : ℤ := if i = x then 1 else 0

/-- Each vertex of this set can receive one extra unit from `z` by
changing the flow only on internal edges. -/
private def CanReach (z : V) (f : E → ℤ) (S : Finset V) : Prop :=
  z ∈ S ∧ ∀ x ∈ S, ∃ g : E → ℤ, G.Bounded g ∧
    (∀ i, G.net g i = G.net f i + mark i x - mark i z) ∧
    (∀ e, G.left e ∉ S ∨ G.right e ∉ S → g e = f e)

private theorem reach_start {f : E → ℤ} (hf : G.Bounded f) (z : V) :
    G.CanReach z f {z} := by
  refine ⟨mem_singleton_self _, ?_⟩
  intro x hx
  obtain rfl := mem_singleton.mp hx
  exact ⟨f, hf, fun _ ↦ by omega, fun _ _ ↦ rfl⟩

private theorem reach_step {z : V} {f : E → ℤ} {S : Finset V}
    (hs : G.CanReach z f S) {x y : V} (hx : x ∈ S) (hy : y ∉ S)
    (e : E) (d : ℤ)
    (hd : -(G.width e : ℤ) ≤ f e + d ∧ f e + d ≤ G.width e)
    (he : (G.left e = x ∧ G.right e = y ∧ d = 1) ∨
          (G.left e = y ∧ G.right e = x ∧ d = -1)) :
    G.CanReach z f (insert y S) := by
  classical
  obtain ⟨g, hg, hnet, hoff⟩ := hs.2 x hx
  have heq : g e = f e := by
    refine hoff e ?_
    rcases he with ⟨_, her, _⟩ | ⟨hel, _, _⟩
    · exact Or.inr (her.symm ▸ hy)
    · exact Or.inl (hel.symm ▸ hy)
  refine ⟨mem_insert_of_mem hs.1, ?_⟩
  intro v hv
  rcases mem_insert.mp hv with rfl | hv
  · let h := Function.update g e (g e + d)
    refine ⟨h, ?_, ?_, ?_⟩
    · intro k
      by_cases hk : k = e
      · subst k
        simpa [h, heq] using hd
      · simpa [h, hk] using hg k
    · intro i
      have hh : G.net h i = G.net g i + mark i v - mark i x := by
        unfold net
        rw [← add_sum_erase _ _ (mem_univ e), ← add_sum_erase _ _ (mem_univ e)]
        have hrest :
            (∑ k ∈ univ.erase e, ((if i = G.right k then h k else 0) -
              (if i = G.left k then h k else 0))) =
            (∑ k ∈ univ.erase e, ((if i = G.right k then g k else 0) -
              (if i = G.left k then g k else 0))) := by
          refine sum_congr rfl fun k hk ↦ ?_
          simp [h, (mem_erase.mp hk).1]
        rw [hrest]
        have hhead : h e = g e + d := Function.update_self ..
        rw [hhead]
        unfold mark
        rcases he with ⟨hl, hr, hd'⟩ | ⟨hl, hr, hd'⟩ <;>
          rw [hl, hr, hd'] <;> split_ifs <;> omega
      rw [hh, hnet]
      omega
    · intro k hk
      have hne : k ≠ e := by
        rintro rfl
        rcases he with ⟨hl, hr, _⟩ | ⟨hl, hr, _⟩ <;>
          simp [hl, hr, hx] at hk
      rw [show h k = g k from Function.update_of_ne hne ..]
      exact hoff k (hk.imp (fun H H' ↦ H (mem_insert_of_mem H'))
        (fun H H' ↦ H (mem_insert_of_mem H')))
  · obtain ⟨g', hg', hnet', hoff'⟩ := hs.2 v hv
    exact ⟨g', hg', hnet', fun k hk ↦ hoff' k
      (hk.imp (fun H H' ↦ H (mem_insert_of_mem H')) (fun H H' ↦ H (mem_insert_of_mem H')))⟩

variable [Fintype V]

private theorem saturated_set {f : E → ℤ} (hf : G.Bounded f) (z : V) :
    ∃ S, G.CanReach z f S ∧ ∑ i ∈ Sᶜ, G.net f i = (G.cut Sᶜ : ℤ) := by
  classical
  let c := univ.filter (G.CanReach z f)
  have hc : c.Nonempty := ⟨{z}, mem_filter.mpr ⟨mem_univ _, G.reach_start hf z⟩⟩
  obtain ⟨S, h, hmax⟩ := exists_max_image c card hc
  have hs := (mem_filter.mp h).2
  have hclosed (y : V) (hy : y ∉ S) (hx : G.CanReach z f (insert y S)) : False := by
    have := hmax _ (mem_filter.mpr ⟨mem_univ _, hx⟩)
    rw [card_insert_of_notMem hy] at this
    omega
  refine ⟨S, hs, ?_⟩
  rw [sum_net, cut, Nat.cast_sum]
  apply sum_congr rfl
  intro e _
  obtain ⟨hlo, hhi⟩ := hf e
  by_cases hl : G.left e ∈ S <;> by_cases hr : G.right e ∈ S
  · simp [incoming, crossing, hl, hr]
  · have he : f e = G.width e := by
      by_contra hn
      exact hclosed _ hr (G.reach_step hs hl hr e 1 (by omega) (.inl ⟨rfl, rfl, rfl⟩))
    simp [incoming, crossing, hl, hr, he]
  · have he : f e = -(G.width e : ℤ) := by
      by_contra hn
      exact hclosed _ hl (G.reach_step hs hr hl e (-1) (by omega) (.inr ⟨rfl, rfl, rfl⟩))
    simp [incoming, crossing, hl, hr, he]
  · simp [incoming, crossing, hl, hr]

private def Truncated (a : V → ℕ) (z : V) (f : E → ℤ) : Prop :=
  G.Bounded f ∧ ∀ i, i ≠ z → G.net f i ≤ a i

omit [Fintype V] in
private theorem maximizing (a : V → ℕ) (z : V) :
    ∃ f, G.Truncated a z f ∧ ∀ g, G.Truncated a z g → G.net f z ≤ G.net g z := by
  let ok := fun n : ℤ ↦ ∃ f, G.Truncated a z f ∧ -G.net f z = n
  have hb : ∃ t, ∀ n : ℤ, ok n → n ≤ t := by
    refine ⟨∑ e, (G.width e : ℤ), ?_⟩
    rintro n ⟨f, hf, rfl⟩
    rw [net, ← sum_neg_distrib]
    apply sum_le_sum
    intro e _
    have := hf.1 e
    split_ifs <;> omega
  have h0 : G.Truncated a z (fun _ ↦ 0) := by
    exact ⟨fun _ ↦ by simp, fun i _ ↦ by simp [net]⟩
  obtain ⟨n, ⟨f, hf, he⟩, h⟩ := Int.exists_greatest_of_bdd hb ⟨_, _, h0, rfl⟩
  refine ⟨f, hf, fun g hg ↦ ?_⟩
  have := h _ ⟨g, hg, rfl⟩
  omega

omit [Fintype V] in
/-- The cut inequalities with a specified source are sufficient over the
integers. The proof uses a maximum of delivered flow and a set of vertices
reachable by increasing that flow by one. -/
theorem supplies_of_admissible [Finite V] {a : V → ℕ} {z : V} (ha : G.Admissible a z) :
    ∃ f, G.Supplies a z f := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨f, hf, hm⟩ := G.maximizing a z
  obtain ⟨S, h, hsat⟩ := G.saturated_set hf.1 z
  refine ⟨f, hf.1, ?_⟩
  intro i hi
  by_contra hn
  by_cases hs : i ∈ S
  · obtain ⟨g, hg, he, _⟩ := h.2 i hs
    have hg' : G.Truncated a z g := by
      refine ⟨hg, ?_⟩
      intro j hj
      have := hf.2 j hj
      rw [he]
      by_cases hj' : j = i
      · subst j
        simp [mark, hi]
        omega
      · simp [mark, hj, hj', this]
    have := hm _ hg'
    rw [he] at this
    simp [mark, Ne.symm hi] at this
  · have hs' : z ∉ Sᶜ := by simpa using h.1
    have hlt : ∑ j ∈ Sᶜ, G.net f j < ∑ j ∈ Sᶜ, (a j : ℤ) := by
      apply sum_lt_sum
      · intro j hj
        exact hf.2 j (by rintro rfl; exact hs' hj)
      · exact ⟨i, mem_compl.mpr hs, lt_of_le_of_ne (hf.2 i hi) hn⟩
    rw [hsat, ← Nat.cast_sum] at hlt
    exact (not_lt.mpr (ha _ hs')) (by exact_mod_cast hlt)

/-- **Integral flow with free source.** Exactly one obstruction has to be
excluded. There cannot be a partition such that at every part the number
of bits required outside the part exceeds its boundary capacity. -/
theorem exists_flow_iff (a : V → ℕ) :
    (∃ z f, G.Supplies a z f) ↔ G.PassesPartitions a := by
  rw [← exists_source_iff]
  exact ⟨fun ⟨z, _, h⟩ ↦ ⟨z, G.admissible_of_supplies h⟩,
    fun ⟨z, h⟩ ↦ ⟨z, G.supplies_of_admissible h⟩⟩

/-- The same alternative in terms of actual tensor index dimensions.
The bond and physical dimensions are powers of two. Contracting within each
part leaves its physical dimensions and one dimension per boundary edge. -/
theorem exists_flow_iff_dimensions (a : V → ℕ) :
    (∃ z f, G.Supplies a z f) ↔
      ∀ P : Finpartition (univ : Finset V), ∃ A ∈ P.parts,
        (∏ i, (2 : ℕ) ^ a i) ≤ (∏ i ∈ A, (2 : ℕ) ^ a i) *
          ∏ e, 2 ^ G.crossing A e := by
  rw [exists_flow_iff, PassesPartitions]
  refine forall_congr' fun P ↦ exists_congr fun A ↦ and_congr_right fun _ ↦ ?_
  have hsum : ∑ i ∈ Aᶜ, a i + ∑ i ∈ A, a i = ∑ i, a i := sum_compl_add_sum A a
  rw [prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, ← pow_add,
    Nat.pow_le_pow_iff_right (by decide : 1 < 2), ← hsum, cut]
  omega

end TNLean.Network.Routing.Graph
