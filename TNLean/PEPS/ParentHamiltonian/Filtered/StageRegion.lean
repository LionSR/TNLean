/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Filtered.AdiabaticPreparation

/-!
# The regions of the localized Hamiltonians

Ge, Molnár and Cirac, [arXiv:1508.00570v2](https://arxiv.org/pdf/1508.00570), main text. On a
lattice whose balls grow polynomially, the Hamiltonian `G_n` of Eq. (7) with cutoff `r` has
polynomially many terms in `r`, and its support meets the supports of polynomially many of the
other `G_{n'}`. With `r = O(log^{1+α}(N/ε))` both numbers are polylogarithmic.

## Main results

* `CommutingFilters.PolynomialGeometry` — a lattice with polynomial growth of balls.
* `CommutingFilters.stageRegion` — the support of a localized Hamiltonian.
* `CommutingFilters.card_localTerms_le` — the number of its terms.
* `CommutingFilters.card_conflicts_le` — the number of overlapping supports.
-/

@[expose] public section

open Matrix ManyBody

noncomputable section

namespace TNLean.PEPS.CommutingFilters

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  {N : ℕ} {S : Fin N → Finset V} {T : E → Finset V}

open scoped Classical in
/-- The ball of radius `r`. -/
def ball (G : SimpleGraph V) (v : V) (r : ℕ) : Finset V :=
  Finset.univ.filter fun w ↦ G.edist v w ≤ r

/-- Polynomial growth of the lattice: balls of radius `r` have at most `κ (r + 1)^D` sites, the
filters are supported on at most `κ` sites and each site is in at most `κ` of their supports. A
regular lattice of dimension `D` with filters of bounded range has these properties. -/
structure PolynomialGeometry (G : SimpleGraph V) (S : Fin N → Finset V) (κ D : ℕ) : Prop where
  card_ball : ∀ v r, (ball G v r).card ≤ κ * (r + 1) ^ D
  card_support : ∀ n, (S n).card ≤ κ
  card_filters : ∀ v, (Finset.univ.filter fun n ↦ v ∈ S n).card ≤ κ

/-- The support of the localized Hamiltonian of the filter `n` with cutoff `ρ`. -/
def stageRegion (G : SimpleGraph V) (S : Fin N → Finset V) (T : E → Finset V) (n : Fin N)
    (ρ : ℝ) : Finset V :=
  (localTerms G S T n ρ).biUnion fun e ↦ region S (T e)

omit [Fintype E] [DecidableEq V] in
private theorem mem_ball {G : SimpleGraph V} {v w : V} {r : ℕ} :
    w ∈ ball G v r ↔ G.edist v w ≤ r := by simp [ball]

omit [Fintype E] in
private theorem card_near_le {ι : Type*} [DecidableEq ι] {G : SimpleGraph V} {κ D : ℕ}
    (hG : PolynomialGeometry G S κ D) (n : Fin N) (r : ℕ) (f : V → Finset ι)
    (hf : ∀ x, (f x).card ≤ κ) :
    ((S n).biUnion fun y ↦ (ball G y r).biUnion f).card ≤ κ * (κ * (r + 1) ^ D * κ) :=
  (Finset.card_biUnion_le_card_mul _ _ _ fun y _ ↦
    (Finset.card_biUnion_le_card_mul _ _ _ fun x _ ↦ hf x).trans
      (Nat.mul_le_mul_right _ (hG.card_ball y r))).trans
    (Nat.mul_le_mul_right _ (hG.card_support n))

/-- The number of terms at distance less than `ρ` from a filter. -/
theorem card_localTerms_le {G : SimpleGraph V} {κ D : ℕ} (hG : BoundedGeometry G S T κ)
    (hG' : PolynomialGeometry G S κ D) (n : Fin N) {ρ : ℝ} {r : ℕ} (hr : ρ ≤ r) :
    (localTerms G S T n ρ).card ≤ κ * (κ * (r + 1) ^ D * κ) := by
  classical
  have h : localTerms G S T n ρ ⊆ (S n).biUnion fun y ↦ (ball G y r).biUnion fun x ↦
      Finset.univ.filter fun e ↦ x ∈ region S (T e) := by
    intro e he
    simp only [localTerms, Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨x, hx, y, hy, k, hk, hkρ⟩ := he
    have hkr : k ≤ r := by exact_mod_cast (hkρ.trans_le hr).le
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨y, hy, x, mem_ball.mpr ?_, Finset.mem_union_left _ hx⟩
    rw [SimpleGraph.edist_comm]
    exact hk.trans (by exact_mod_cast hkr)
  exact (Finset.card_le_card h).trans (card_near_le hG' n r _ hG.card_site)

omit [Fintype V] in
/-- The support of a localized Hamiltonian is near its filter. -/
theorem exists_edist_le_of_mem_stageRegion {G : SimpleGraph V} {κ : ℕ}
    (hG : BoundedGeometry G S T κ) {n : Fin N} {ρ : ℝ} {r : ℕ} (hr : ρ ≤ r) {x : V}
    (hx : x ∈ stageRegion G S T n ρ) : ∃ y ∈ S n, G.edist y x ≤ (r + κ : ℕ) := by
  obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.mp hx
  simp only [localTerms, Finset.mem_filter, Finset.mem_univ, true_and] at he
  obtain ⟨x', hx', y, hy, k, hk, hkρ⟩ := he
  have hkr : k ≤ r := by exact_mod_cast (hkρ.trans_le hr).le
  refine ⟨y, hy, (G.edist_triangle (v := x')).trans ?_⟩
  push_cast
  refine add_le_add ?_ (hG.diam_region e x' (Finset.mem_union_left _ hx') x hxe)
  rw [SimpleGraph.edist_comm]
  exact hk.trans (by exact_mod_cast hkr)

/-- The number of filters whose localized Hamiltonians overlap with a given one. -/
theorem card_conflicts_le {G : SimpleGraph V} {κ D : ℕ} (hG : BoundedGeometry G S T κ)
    (hG' : PolynomialGeometry G S κ D) (n : Fin N) {ρ : ℝ} {r : ℕ} (hr : ρ ≤ r) :
    (Finset.univ.filter fun m ↦
      ¬ Disjoint (stageRegion G S T n ρ) (stageRegion G S T m ρ)).card ≤
        κ * (κ * (2 * (r + κ) + 1) ^ D * κ) := by
  have h : (Finset.univ.filter fun m ↦
      ¬ Disjoint (stageRegion G S T n ρ) (stageRegion G S T m ρ)) ⊆
        (S n).biUnion fun y ↦ (ball G y (2 * (r + κ))).biUnion fun x ↦
          Finset.univ.filter fun m ↦ x ∈ S m := by
    intro m hm
    obtain ⟨x, hx, hx'⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hm).2
    obtain ⟨y, hy, h1⟩ := exists_edist_le_of_mem_stageRegion hG hr hx
    obtain ⟨y', hy', h2⟩ := exists_edist_le_of_mem_stageRegion hG hr hx'
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨y, hy, y', mem_ball.mpr ((G.edist_triangle (v := x)).trans ?_), hy'⟩
    rw [two_mul, Nat.cast_add]
    exact add_le_add h1 (by rwa [SimpleGraph.edist_comm])
  exact (Finset.card_le_card h).trans (card_near_le hG' n _ _ hG'.card_filters)

end TNLean.PEPS.CommutingFilters
