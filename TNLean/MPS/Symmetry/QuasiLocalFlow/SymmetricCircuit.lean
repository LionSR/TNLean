/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.QuasiLocalFlow.QuasiLocalInvariance
import QICLean.ManyBody.Sites.Lattice.Ring

/-!
# Bounded-depth circuits of symmetric gates preserve the cohomology class

A layer of symmetric gates on a ring is a product of unitaries supported on disjoint regions of
bounded diameter, each commuting with the on-site symmetry; a circuit is a product of layers. Cut
such a circuit at the two ends of an arc: the gates inside the arc and those inside its complement
give two unitaries that commute with the symmetry, and the remaining gates of all layers, moved to
the right, give one unitary near each end. Hence a circuit of symmetric gates is a symmetric
quasi-local unitary without error, and two symmetric normal tensors whose periodic states are
related by symmetric circuits of bounded depth have the same class in `H²(G, ℂˣ)`.

## Main definitions

* `MPSTensor.IsSymmetricGateList`, `MPSTensor.IsSymmetricCircuit`: layers and circuits of symmetric
  gates. The bound on a circuit is the sum over its layers of the diameters of the gates; a circuit
  of depth `T` with gates of diameter at most `r` has range at most `T r`.

## Main results

* `MPSTensor.IsSymmetricCircuit.exists_isSymmetricCutFactorization`: the factorization of a circuit
  at the two ends of an arc.
* `MPSTensor.cohomologousTo_of_isSymmetricCircuit`: circuits of symmetric gates of bounded range
  preserve the class in `H²(G, ℂˣ)`.

## References

* Chen, Gu and Wen, arXiv:1008.3745, for the classification of phases under symmetric local
  unitary circuits.
* Schuch, Pérez-García and Cirac, arXiv:1010.3732, Section II.F.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator
open MPTensor Matrix ManyBody

namespace MPSTensor

variable {d D D' N : ℕ} {G : Type*} {u : G → Matrix (Fin d) (Fin d) ℂ} {r s : ℕ}

/-! ### Layers -/

/-- A finite list of symmetric gates on the ring of `N` sites with disjoint regions: each entry is a
region of diameter at most `r` and a unitary supported on it that commutes with the product of `u g`
over the ring, for every `g`. -/
structure IsSymmetricGateList (u : G → Matrix (Fin d) (Fin d) ℂ) (r : ℕ)
    (L : List (Finset (Fin N) × Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ)) : Prop where
  /-- The regions of the gates are pairwise disjoint. -/
  pairwise_disjoint : L.Pairwise fun p q ↦ Disjoint p.1 q.1
  /-- The regions have diameter at most `r`. -/
  edist_le : ∀ p ∈ L, ∀ x ∈ p.1, ∀ y ∈ p.1, (SimpleGraph.cycleGraph N).edist x y ≤ r
  mem_supportedOperators : ∀ p ∈ L, p.2 ∈ supportedOperators (fun _ : Fin N ↦ Fin d) p.1
  mem_unitaryGroup : ∀ p ∈ L, p.2 ∈ unitaryGroup (Fin N → Fin d) ℂ
  /-- The gates commute with the symmetry. -/
  commute : ∀ p ∈ L, ∀ g, Commute p.2 (piKronecker fun _ : Fin N ↦ u g)

/-- A unitary that commutes with a matrix has an adjoint that commutes with it. -/
theorem commute_star_left_of_mem_unitary {R : Type*} [Monoid R] [StarMul R] {U W : R}
    (hU : U ∈ unitary R) (h : Commute U W) : Commute (star U) W := by
  have h1 := (Unitary.mem_iff.mp hU).1
  have h2 := (Unitary.mem_iff.mp hU).2
  calc star U * W = star U * (W * U) * star U := by
        rw [mul_assoc, mul_assoc, h2, mul_one]
    _ = W * star U := by rw [← h.eq, ← mul_assoc, h1, one_mul]

namespace IsSymmetricGateList

variable {L L' : List (Finset (Fin N) × Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ)}

theorem sublist (h : IsSymmetricGateList u r L) (hL : L'.Sublist L) : IsSymmetricGateList u r L' :=
  ⟨h.pairwise_disjoint.sublist hL, fun p hp ↦ h.edist_le p (hL.subset hp),
    fun p hp ↦ h.mem_supportedOperators p (hL.subset hp),
    fun p hp ↦ h.mem_unitaryGroup p (hL.subset hp), fun p hp ↦ h.commute p (hL.subset hp)⟩

/-- The gates of a layer commute with each other. -/
theorem pairwise_commute (h : IsSymmetricGateList u r L) :
    (L.map Prod.snd).Pairwise Commute := by
  rw [List.pairwise_map]
  exact h.pairwise_disjoint.imp_of_mem fun hp hq hpq ↦
    commute_of_mem_supportedOperators_of_disjoint (h.mem_supportedOperators _ hp)
      (h.mem_supportedOperators _ hq) hpq

theorem prod_mem_unitaryGroup (h : IsSymmetricGateList u r L) :
    (L.map Prod.snd).prod ∈ unitaryGroup (Fin N → Fin d) ℂ :=
  list_prod_mem fun _ hx ↦ by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact h.mem_unitaryGroup p hp

theorem prod_mem_supportedOperators (h : IsSymmetricGateList u r L) {S : Finset (Fin N)}
    (hS : ∀ p ∈ L, p.1 ⊆ S) :
    (L.map Prod.snd).prod ∈ supportedOperators (fun _ : Fin N ↦ Fin d) S :=
  list_prod_mem fun _ hx ↦ by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact supportedOperators_mono (hS p hp) (h.mem_supportedOperators p hp)

theorem prod_commute (h : IsSymmetricGateList u r L) (g : G) :
    Commute (L.map Prod.snd).prod (piKronecker fun _ : Fin N ↦ u g) :=
  Commute.list_prod_left _ _ fun _ hx ↦ by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact h.commute p hp g

/-- The adjoint of a layer is a layer. -/
theorem exists_star (h : IsSymmetricGateList u r L) :
    ∃ L', IsSymmetricGateList u r L' ∧ (L'.map Prod.snd).prod = ((L.map Prod.snd).prod)ᴴ := by
  refine ⟨(L.map fun p ↦ (p.1, star p.2)).reverse, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [List.pairwise_reverse, List.pairwise_map]
    exact h.pairwise_disjoint.imp fun hpq ↦ hpq.symm
  · simp only [List.mem_reverse, List.mem_map]
    rintro _ ⟨p, hp, rfl⟩
    exact h.edist_le p hp
  · simp only [List.mem_reverse, List.mem_map]
    rintro _ ⟨p, hp, rfl⟩
    exact star_mem (h.mem_supportedOperators p hp)
  · simp only [List.mem_reverse, List.mem_map]
    rintro _ ⟨p, hp, rfl⟩
    exact Unitary.star_mem (h.mem_unitaryGroup p hp)
  · simp only [List.mem_reverse, List.mem_map]
    rintro _ ⟨p, hp, rfl⟩ g
    exact commute_star_left_of_mem_unitary (h.mem_unitaryGroup p hp) (h.commute p hp g)
  · rw [← Matrix.star_eq_conjTranspose, List.map_reverse, List.map_map]
    clear h
    induction L with
    | nil => simp
    | cons p L ih => simp [List.prod_append, star_mul, ih]

/-- Conjugation by a layer enlarges the support only by the regions of the gates that meet it. -/
private theorem exists_conj_mem (h : IsSymmetricGateList u r L) {Z : Finset (Fin N)}
    {O : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ}
    (hO : O ∈ supportedOperators (fun _ : Fin N ↦ Fin d) Z) :
    ∃ W : Finset (Fin N), (∀ x ∈ W, ∃ p ∈ L, x ∈ p.1 ∧ ∃ z ∈ Z, z ∈ p.1) ∧
      (L.map Prod.snd).prod * O * ((L.map Prod.snd).prod)ᴴ ∈
        supportedOperators (fun _ : Fin N ↦ Fin d) (Z ∪ W) := by
  induction L with
  | nil => exact ⟨∅, by simp, by simpa using hO⟩
  | cons p L ih =>
    obtain ⟨W, hW, hc⟩ := ih (h.sublist (List.sublist_cons_self p L))
    have hp : p ∈ p :: L := List.mem_cons_self
    have hd := (List.pairwise_cons.mp h.pairwise_disjoint).1
    set M := (L.map Prod.snd).prod with hM
    have e : ((p :: L).map Prod.snd).prod * O * (((p :: L).map Prod.snd).prod)ᴴ =
        p.2 * (M * O * Mᴴ) * star p.2 := by
      rw [List.map_cons, List.prod_cons, Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose]
      simp only [Matrix.mul_assoc]
      rfl
    rw [e]
    by_cases hz : ∃ z ∈ Z, z ∈ p.1
    · refine ⟨W ∪ p.1, fun x hx ↦ ?_, ?_⟩
      · rcases Finset.mem_union.mp hx with hx | hx
        · obtain ⟨q, hq, h'⟩ := hW x hx
          exact ⟨q, List.mem_cons_of_mem p hq, h'⟩
        · exact ⟨p, hp, hx, hz⟩
      · have h1 := supportedOperators_mono (X := fun _ : Fin N ↦ Fin d)
          (show p.1 ⊆ Z ∪ (W ∪ p.1) from fun x hx ↦ by simp [hx]) (h.mem_supportedOperators p hp)
        exact mul_mem (mul_mem h1 (supportedOperators_mono
          (Finset.union_subset_union_right Finset.subset_union_left) hc)) (star_mem h1)
    · refine ⟨W, fun x hx ↦ ?_, ?_⟩
      · obtain ⟨q, hq, h'⟩ := hW x hx
        exact ⟨q, List.mem_cons_of_mem p hq, h'⟩
      · have hdisj : Disjoint p.1 (Z ∪ W) := by
          rw [Finset.disjoint_left]
          intro x hx hx'
          rcases Finset.mem_union.mp hx' with hx' | hx'
          · exact hz ⟨x, hx', hx⟩
          · obtain ⟨q, hq, hxq, -⟩ := hW x hx'
            exact Finset.disjoint_left.mp (hd q hq) hx hxq
        have hcomm := commute_of_mem_supportedOperators_of_disjoint
          (h.mem_supportedOperators p hp) hc hdisj
        rw [hcomm.eq, mul_assoc, (Unitary.mem_iff.mp (h.mem_unitaryGroup p hp)).2, mul_one]
        exact hc

/-- **Light cone of a layer.** Conjugation by a layer of gates of diameter at most `r` carries
operators supported on a ball to operators supported on the ball of radius larger by `r`. -/
theorem conj_mem_supportedOperators (h : IsSymmetricGateList u r L) {c : Fin N} {k : ℕ}
    {O : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ}
    (hO : O ∈ supportedOperators (fun _ : Fin N ↦ Fin d)
      (graphBall (SimpleGraph.cycleGraph N) c k)) :
    (L.map Prod.snd).prod * O * ((L.map Prod.snd).prod)ᴴ ∈
      supportedOperators (fun _ : Fin N ↦ Fin d)
        (graphBall (SimpleGraph.cycleGraph N) c (k + r)) := by
  obtain ⟨W, hW, hc⟩ := h.exists_conj_mem hO
  refine supportedOperators_mono (Finset.union_subset (graphBall_mono _ _ (Nat.le_add_right k r))
    fun x hx ↦ ?_) hc
  obtain ⟨p, hp, hxp, z, hz, hzp⟩ := hW x hx
  rw [mem_graphBall] at hz ⊢
  push_cast
  exact SimpleGraph.edist_triangle.trans (add_le_add hz (h.edist_le p hp z hzp x hxp))

end IsSymmetricGateList

/-! ### Circuits -/

/-- **Circuits of symmetric gates on a ring.** `IsSymmetricCircuit u s M` says that `M` is a product
of layers of symmetric gates on disjoint regions, the sum over the layers of the bounds on the
diameters being `s`. A circuit of depth `T` with gates of diameter at most `r` has `s = T r`. -/
inductive IsSymmetricCircuit (u : G → Matrix (Fin d) (Fin d) ℂ) :
    ℕ → Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ → Prop
  | one : IsSymmetricCircuit u 0 1
  | layer {r s : ℕ} {M : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ}
      {L : List (Finset (Fin N) × Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ)}
      (hL : IsSymmetricGateList u r L) (hM : IsSymmetricCircuit u s M) :
      IsSymmetricCircuit u (s + r) ((L.map Prod.snd).prod * M)

theorem IsSymmetricCircuit.mono {M : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ} {s' : ℕ}
    (h : IsSymmetricCircuit u s M) (hs : s ≤ s') : IsSymmetricCircuit u s' M := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
  have h0 : IsSymmetricGateList (N := N) (d := d) u k [] :=
    ⟨List.Pairwise.nil, by simp, by simp, by simp, by simp⟩
  simpa using IsSymmetricCircuit.layer h0 h

/-! ### Cutting a circuit at the ends of an arc -/

/-- A region of diameter at most `r` that meets an arc and its complement lies in the ball of radius
`2 r` about one of the two ends of the arc. -/
theorem subset_graphBall_of_inter_Icc {a b : Fin N} {R : Finset (Fin N)}
    (hR : ∀ x ∈ R, ∀ y ∈ R, (SimpleGraph.cycleGraph N).edist x y ≤ r)
    (h1 : ¬ R ⊆ Finset.Icc a b) (h2 : ¬ R ⊆ (Finset.Icc a b)ᶜ) :
    R ⊆ graphBall (SimpleGraph.cycleGraph N) a (2 * r) ∨
      R ⊆ graphBall (SimpleGraph.cycleGraph N) b (2 * r) := by
  obtain ⟨y, hyR, hy⟩ := Finset.not_subset.mp h1
  obtain ⟨x, hxR, hx⟩ := Finset.not_subset.mp h2
  rw [Finset.mem_compl, not_not] at hx
  have hxy := hR x hxR y hyR
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top r) hxy)
  obtain ⟨e, he, he1, he2⟩ := p.exists_boundary_dart (Finset.Icc a b : Set (Fin N))
    (by exact_mod_cast hx) (by exact_mod_cast hy)
  -- the end of the arc on the walk from `x` to `y` has distance at most `r` from `x`
  have hdist : (SimpleGraph.cycleGraph N).edist e.fst x ≤ r := by
    have hmem : e.fst ∈ p.support := p.dart_fst_mem_support_of_mem_darts he
    rw [SimpleGraph.edist_comm]
    classical
    calc _ ≤ ((p.takeUntil e.fst hmem).length : ℕ∞) := SimpleGraph.edist_le _
      _ ≤ (p.length : ℕ∞) := by exact_mod_cast p.length_takeUntil_le_length hmem
      _ ≤ r := hp.trans_le hxy
  have hsub : R ⊆ graphBall (SimpleGraph.cycleGraph N) e.fst (2 * r) := fun z hz ↦ by
    rw [mem_graphBall, two_mul]
    push_cast
    exact SimpleGraph.edist_triangle.trans (add_le_add hdist (hR x hxR z hz))
  have hend : e.fst = a ∨ e.fst = b := by
    have hadj := SimpleGraph.cycleGraph_adj'.mp e.adj
    simp only [Finset.coe_Icc, Set.mem_Icc, Fin.le_def] at he1 he2
    have h3 := e.fst.isLt
    have h4 := e.snd.isLt
    have hb := b.isLt
    rw [Fin.val_sub, Fin.val_sub] at hadj
    rw [Fin.ext_iff, Fin.ext_iff]
    have key : ∀ i j : ℕ, i < N → j < N → (N - j + i) % N = 1 →
        i = j + 1 ∨ (j = N - 1 ∧ i = 0) ∨ N = 1 := by
      intro i j hi hj h
      rcases lt_or_ge (N - j + i) N with h' | h'
      · rw [Nat.mod_eq_of_lt h'] at h; omega
      · rw [Nat.mod_eq_sub_mod h', Nat.mod_eq_of_lt (by omega)] at h; omega
    rcases hadj with h | h
    · rcases key _ _ h3 h4 h with h | h | h <;> omega
    · rcases key _ _ h4 h3 h with h | h | h <;> omega
  rcases hend with h | h
  · exact Or.inl (h ▸ hsub)
  · exact Or.inr (h ▸ hsub)

/-- A layer is the product of its gates whose region has a property and of its other gates. -/
private theorem IsSymmetricGateList.prod_eq_mul_filter
    {L : List (Finset (Fin N) × Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ)}
    (h : IsSymmetricGateList u r L) (P : Finset (Fin N) → Prop) :
    ∃ L₁ L₂, IsSymmetricGateList u r L₁ ∧ IsSymmetricGateList u r L₂ ∧
      (∀ p ∈ L₁, p ∈ L ∧ P p.1) ∧ (∀ p ∈ L₂, p ∈ L ∧ ¬ P p.1) ∧
      (L.map Prod.snd).prod = (L₁.map Prod.snd).prod * (L₂.map Prod.snd).prod := by
  classical
  refine ⟨L.filter fun p ↦ P p.1, L.filter fun p ↦ !decide (P p.1),
    h.sublist List.filter_sublist, h.sublist List.filter_sublist, fun p hp ↦ ?_, fun p hp ↦ ?_, ?_⟩
  · exact ⟨(List.mem_filter.mp hp).1, of_decide_eq_true (List.mem_filter.mp hp).2⟩
  · exact ⟨(List.mem_filter.mp hp).1, by simpa using (List.mem_filter.mp hp).2⟩
  · rw [← List.prod_append, ← List.map_append]
    exact ((List.filter_append_perm (fun p ↦ decide (P p.1)) L).symm.map _).prod_eq'
      h.pairwise_commute

/-- **A layer cut at the ends of an arc.** A layer is the product of the gates inside the arc, of
those inside its complement, and of one operator near each end. The first two together are again a
layer. -/
theorem IsSymmetricGateList.exists_cut
    {L : List (Finset (Fin N) × Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ)}
    (h : IsSymmetricGateList u r L) (a b : Fin N) :
    ∃ L₀ L₁ L₂ La Lb : List (Finset (Fin N) × Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ),
      IsSymmetricGateList u r L₀ ∧ IsSymmetricGateList u r L₁ ∧ IsSymmetricGateList u r L₂ ∧
      IsSymmetricGateList u r La ∧ IsSymmetricGateList u r Lb ∧
      (L₀.map Prod.snd).prod = (L₁.map Prod.snd).prod * (L₂.map Prod.snd).prod ∧
      (∀ p ∈ L₁, p.1 ⊆ Finset.Icc a b) ∧ (∀ p ∈ L₂, p.1 ⊆ (Finset.Icc a b)ᶜ) ∧
      (∀ p ∈ La, p.1 ⊆ graphBall (SimpleGraph.cycleGraph N) a (2 * r)) ∧
      (∀ p ∈ Lb, p.1 ⊆ graphBall (SimpleGraph.cycleGraph N) b (2 * r)) ∧
      (L.map Prod.snd).prod =
        (L₀.map Prod.snd).prod * ((La.map Prod.snd).prod * (Lb.map Prod.snd).prod) := by
  obtain ⟨L₀, L₀', h₀, h₀', m₀, m₀', e⟩ :=
    h.prod_eq_mul_filter fun R ↦ R ⊆ Finset.Icc a b ∨ R ⊆ (Finset.Icc a b)ᶜ
  obtain ⟨L₁, L₂, h₁, h₂, m₁, m₂, e₀⟩ := h₀.prod_eq_mul_filter fun R ↦ R ⊆ Finset.Icc a b
  obtain ⟨La, Lb, ha, hb, ma, mb, e₀'⟩ := h₀'.prod_eq_mul_filter fun R ↦
    R ⊆ graphBall (SimpleGraph.cycleGraph N) a (2 * r)
  refine ⟨L₀, L₁, L₂, La, Lb, h₀, h₁, h₂, ha, hb, e₀, fun p hp ↦ (m₁ p hp).2,
    fun p hp ↦ (m₀ p (m₂ p hp).1).2.resolve_left (m₂ p hp).2, fun p hp ↦ (ma p hp).2,
    fun p hp ↦ ?_, by rw [e, e₀']⟩
  obtain ⟨hp, h1⟩ := mb p hp
  obtain ⟨hp, h2⟩ := m₀' p hp
  exact (subset_graphBall_of_inter_Icc (h.edist_le p hp) (fun h3 ↦ h2 (Or.inl h3))
    fun h3 ↦ h2 (Or.inr h3)).resolve_left h1

/-- **A circuit of symmetric gates cut at the ends of an arc.** When the balls of radius `2 s` about
the ends `a` and `b` are disjoint, a circuit of range `s` is `U U' K₁ K₂` with `U`, `U'`, `K₁`, `K₂`
as in `IsSymmetricCutFactorization`, with radii `2 s` and `3 s` and without error. -/
theorem IsSymmetricCircuit.exists_isSymmetricCutFactorization
    {M : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ} (h : IsSymmetricCircuit u s M) {a b : Fin N}
    (hd : Disjoint (graphBall (SimpleGraph.cycleGraph N) a (2 * s))
      (graphBall (SimpleGraph.cycleGraph N) b (2 * s))) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ U U' K₁ K₂, IsSymmetricCutFactorization u a b (2 * s) (3 * s) ε U U' K₁ K₂ ∧
      M = U * U' * (K₁ * K₂) := by
  suffices H : ∃ U U' K₁ K₂ : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ,
      U ∈ supportedOperators (fun _ : Fin N ↦ Fin d) (Finset.Icc a b) ∧
      U' ∈ supportedOperators (fun _ : Fin N ↦ Fin d) (Finset.Icc a b)ᶜ ∧
      K₁ ∈ supportedOperators (fun _ : Fin N ↦ Fin d)
        (graphBall (SimpleGraph.cycleGraph N) a (2 * s)) ∧
      K₂ ∈ supportedOperators (fun _ : Fin N ↦ Fin d)
        (graphBall (SimpleGraph.cycleGraph N) b (2 * s)) ∧
      U ∈ unitaryGroup (Fin N → Fin d) ℂ ∧ U' ∈ unitaryGroup (Fin N → Fin d) ℂ ∧
      K₁ ∈ unitaryGroup (Fin N → Fin d) ℂ ∧ K₂ ∈ unitaryGroup (Fin N → Fin d) ℂ ∧
      (∀ g, Commute U (piKronecker fun _ : Fin N ↦ u g)) ∧
      (∀ g, Commute U' (piKronecker fun _ : Fin N ↦ u g)) ∧
      (∀ (c : Fin N) (k : ℕ), ∀ O ∈ supportedOperators (fun _ : Fin N ↦ Fin d)
        (graphBall (SimpleGraph.cycleGraph N) c k),
        U * U' * O * (U * U')ᴴ ∈ supportedOperators (fun _ : Fin N ↦ Fin d)
          (graphBall (SimpleGraph.cycleGraph N) c (k + s)) ∧
        (U * U')ᴴ * O * (U * U') ∈ supportedOperators (fun _ : Fin N ↦ Fin d)
          (graphBall (SimpleGraph.cycleGraph N) c (k + s))) ∧
      M = U * U' * (K₁ * K₂) by
    obtain ⟨U, U', K₁, K₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := H
    have hrad : 2 * s + s = 3 * s := by ring
    refine ⟨U, U', K₁, K₂, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, fun O hO ↦
      ⟨_, hrad ▸ (h11 a _ O hO).1, ?_⟩, fun O hO ↦ ⟨_, hrad ▸ (h11 b _ O hO).1, ?_⟩⟩, h12⟩ <;>
    · rw [sub_self, norm_zero]; positivity
  induction h with
  | one =>
    refine ⟨1, 1, 1, 1, one_mem _, one_mem _, one_mem _, one_mem _, one_mem _, one_mem _,
      one_mem _, one_mem _, fun g ↦ Commute.one_left _, fun g ↦ Commute.one_left _, ?_, by simp⟩
    intro c k O hO
    simpa using hO
  | @layer r s M L hL hM ih =>
    have hs : 2 * s ≤ 2 * (s + r) := by omega
    obtain ⟨U, U', K₁, K₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
      ih (hd.mono (graphBall_mono _ _ hs) (graphBall_mono _ _ hs))
    obtain ⟨L₀, L₁, L₂, La, Lb, hL₀, hL₁, hL₂, hLa, hLb, e₀, s₁, s₂, sa, sb, eL⟩ :=
      hL.exists_cut a b
    obtain ⟨L₀', hL₀', e₀'⟩ := hL₀.exists_star
    have hVs := hL₀'
    set P := (L₁.map Prod.snd).prod
    set P' := (L₂.map Prod.snd).prod
    set Sa := (La.map Prod.snd).prod
    set Sb := (Lb.map Prod.snd).prod
    have mP' : P' ∈ supportedOperators (fun _ : Fin N ↦ Fin d) (Finset.Icc a b)ᶜ :=
      hL₂.prod_mem_supportedOperators s₂
    have hW : (U * U') * (U * U')ᴴ = 1 := (Unitary.mem_iff.mp (mul_mem h5 h6)).2
    have hWu : U * U' ∈ unitaryGroup (Fin N → Fin d) ℂ := mul_mem h5 h6
    have hPU : P' * U = U * P' :=
      (commute_of_mem_supportedOperators_of_disjoint h1 mP' disjoint_compl_right).eq.symm
    have hprod : P * U * (P' * U') = (L₀.map Prod.snd).prod * (U * U') := by
      rw [e₀]
      calc P * U * (P' * U') = P * (U * P') * U' := by simp only [Matrix.mul_assoc]
        _ = P * P' * (U * U') := by rw [← hPU]; simp only [Matrix.mul_assoc]
    -- the operators at the two ends, moved through the previous unitary
    have mA : (U * U')ᴴ * Sa * (U * U') ∈ supportedOperators (fun _ : Fin N ↦ Fin d)
        (graphBall (SimpleGraph.cycleGraph N) a (2 * (s + r))) :=
      supportedOperators_mono (graphBall_mono _ _ (by omega))
        (h11 a _ _ (hLa.prod_mem_supportedOperators sa)).2
    have mB : (U * U')ᴴ * Sb * (U * U') ∈ supportedOperators (fun _ : Fin N ↦ Fin d)
        (graphBall (SimpleGraph.cycleGraph N) b (2 * (s + r))) :=
      supportedOperators_mono (graphBall_mono _ _ (by omega))
        (h11 b _ _ (hLb.prod_mem_supportedOperators sb)).2
    have m₁ := supportedOperators_mono (X := fun _ : Fin N ↦ Fin d)
      (graphBall_mono (SimpleGraph.cycleGraph N) a hs) h3
    have m₂ := supportedOperators_mono (X := fun _ : Fin N ↦ Fin d)
      (graphBall_mono (SimpleGraph.cycleGraph N) b hs) h4
    refine ⟨P * U, P' * U', (U * U')ᴴ * Sa * (U * U') * K₁, (U * U')ᴴ * Sb * (U * U') * K₂,
      mul_mem (hL₁.prod_mem_supportedOperators s₁) h1, mul_mem mP' h2, mul_mem mA m₁,
      mul_mem mB m₂, mul_mem hL₁.prod_mem_unitaryGroup h5, mul_mem hL₂.prod_mem_unitaryGroup h6,
      mul_mem (mul_mem (mul_mem (Unitary.star_mem hWu) hLa.prod_mem_unitaryGroup) hWu) h7,
      mul_mem (mul_mem (mul_mem (Unitary.star_mem hWu) hLb.prod_mem_unitaryGroup) hWu) h8,
      fun g ↦ (hL₁.prod_commute g).mul_left (h9 g), fun g ↦ (hL₂.prod_commute g).mul_left (h10 g),
      fun c k O hO ↦ ⟨?_, ?_⟩, ?_⟩
    · rw [hprod, Matrix.conjTranspose_mul]
      have := hL₀.conj_mem_supportedOperators (h11 c k O hO).1
      rw [add_assoc] at this
      convert this using 1
      simp only [Matrix.mul_assoc]
    · rw [hprod, Matrix.conjTranspose_mul]
      have h0 := hL₀'.conj_mem_supportedOperators hO
      rw [e₀', Matrix.conjTranspose_conjTranspose] at h0
      have := (h11 c (k + r) _ h0).2
      rw [add_assoc, add_comm r s] at this
      convert this using 1
      simp only [Matrix.mul_assoc]
    · have hc : ((U * U')ᴴ * Sb * (U * U')) * K₁ = K₁ * ((U * U')ᴴ * Sb * (U * U')) :=
        (commute_of_mem_supportedOperators_of_disjoint m₁ mB hd).eq.symm
      rw [hprod, eL, h12]
      set W := U * U'
      set Q := (L₀.map Prod.snd).prod
      symm
      calc Q * W * (Wᴴ * Sa * W * K₁ * (Wᴴ * Sb * W * K₂))
          = Q * W * (Wᴴ * Sa * W * (K₁ * (Wᴴ * Sb * W)) * K₂) := by simp only [Matrix.mul_assoc]
        _ = Q * (W * Wᴴ) * Sa * (W * Wᴴ) * Sb * W * (K₁ * K₂) := by
            rw [← hc]; simp only [Matrix.mul_assoc]
        _ = Q * (Sa * Sb) * (W * (K₁ * K₂)) := by
            rw [hW]; simp only [Matrix.mul_assoc, Matrix.mul_one]

/-- If circuits of symmetric gates of fixed range carry the periodic state of `A` to that of `B`
with arbitrarily small error on arbitrarily long rings, then `B` is obtained from `A` by symmetric
quasi-local unitaries. -/
theorem isSymmetricQuasiLocalTransform_of_isSymmetricCircuit {A : MPSTensor d D}
    {B : MPSTensor d D'} (s : ℕ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ, ∃ N, N₀ ≤ N ∧ ∃ (M : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ)
      (θ : ℂ), IsSymmetricCircuit u s M ∧ ‖θ‖ = 1 ∧
        ‖toEuclideanLin M (normalizedMPVState A N) - θ • normalizedMPVState B N‖ ≤ ε) :
    IsSymmetricQuasiLocalTransform u A B := by
  intro ε hε ℓ
  -- a circuit of range `s` is one of every larger range
  obtain ⟨s', hs, hℓ⟩ : ∃ s', s ≤ s' ∧ ℓ ≤ s' := ⟨max s ℓ, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨N, hN, M, θ, hM, hθ, hAB⟩ := h ε hε (2 * (1 + 2 * (3 * s') + ℓ))
  have : NeZero N := ⟨by omega⟩
  set a : Fin N := ⟨0, by omega⟩
  set b : Fin N := ⟨1 + 2 * (3 * s') + ℓ, by omega⟩
  have hd : Disjoint (graphBall (SimpleGraph.cycleGraph N) a (2 * s'))
      (graphBall (SimpleGraph.cycleGraph N) b (2 * s')) := by
    have h : IsGraphSeparated (SimpleGraph.cycleGraph N) {a} {b} (2 * (2 * s')) :=
      isGraphSeparated_cycleGraph_of_val_bounds (a := a.val) (w := 1) (b := b.val) (w' := 1)
        (by simp) (by simp) (by simp only [a, b]; omega) (by simp only [a, b]; omega)
    simpa only [graphNeighborhood_singleton] using h.disjoint_graphNeighborhood
  obtain ⟨U, U', K₁, K₂, hcut, rfl⟩ := (hM.mono hs).exists_isSymmetricCutFactorization hd hε.le
  exact ⟨N, a, b, 2 * s', 3 * s', U, U', K₁, K₂, θ, by simp only [a, b]; omega,
    by simp only [a, b]; omega, by omega, by omega, hcut, hθ, hAB⟩

open groupCohomology ScalarCohomology in
/-- **Bounded-depth circuits of symmetric gates preserve the class.** Let `A` and `B` be normal
tensors on the same physical space, symmetric under the same on-site unitary representation up to
characters, with virtual projective representations `ρ` and `ρ'`. If on arbitrarily long rings
circuits of symmetric gates of fixed range carry the periodic state of `A` to that of `B`, exactly
or with arbitrarily small error, then the factor systems of `ρ` and `ρ'` have the same class in
`H²(G, ℂˣ)`. Compare Chen, Gu and Wen, arXiv:1008.3745. -/
theorem cohomologousTo_of_isSymmetricCircuit {G : Type} [Group G] {A : MPSTensor d D}
    {B : MPSTensor d D'} (hA : Kraus.IsNormal A) (hB : Kraus.IsNormal B) (hD : 0 < D)
    (hD' : 0 < D') {u : G →* Matrix (Fin d) (Fin d) ℂ} (huu : ∀ g, u g ∈ unitaryGroup (Fin d) ℂ)
    {χ χ' : G →* ℂ} {ω ω' : ScalarCocycle G} {ρ : ProjectiveRepresentation (D := D) ω}
    {ρ' : ProjectiveRepresentation (D := D') ω'}
    (hρ : ∀ g i, twistedTensor A u g i =
      χ g • ((ρ.X g⁻¹ : Matrix (Fin D) (Fin D) ℂ) * A i *
        (((ρ.X g⁻¹)⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)))
    (hρ' : ∀ g i, twistedTensor B u g i =
      χ' g • ((ρ'.X g⁻¹ : Matrix (Fin D') (Fin D') ℂ) * B i *
        (((ρ'.X g⁻¹)⁻¹ : GL (Fin D') ℂ) : Matrix (Fin D') (Fin D') ℂ)))
    (s : ℕ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ, ∃ N, N₀ ≤ N ∧ ∃ (M : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ)
      (θ : ℂ), IsSymmetricCircuit u s M ∧ ‖θ‖ = 1 ∧
        ‖toEuclideanLin M (normalizedMPVState A N) - θ • normalizedMPVState B N‖ ≤ ε) :
    H2π _ (cocyclesOfIsMulCocycle₂ (ScalarCocycle.isMulCocycle₂_of_projRep ρ hD)) =
      H2π _ (cocyclesOfIsMulCocycle₂ (ScalarCocycle.isMulCocycle₂_of_projRep ρ' hD')) :=
  (isSymmetricQuasiLocalTransform_of_isSymmetricCircuit s h).cohomologousTo hA hB hD hD' huu hρ hρ'

end MPSTensor
