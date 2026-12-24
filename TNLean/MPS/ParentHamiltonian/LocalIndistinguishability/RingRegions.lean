/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.InteractionOperations
public import QICLean.ManyBody.Hamiltonian.LocalTermTranslates
public import QICLean.ManyBody.Hamiltonian.Models
public import QICLean.ManyBody.Sites.Lattice.Ring

/-!
# Regions of the ring and the local Hamiltonians of a translation-invariant interaction

The ball of radius \(s\) in the cycle graph on \(N\) sites is a window of \(2s+1\) consecutive
sites when \(2s+1\le N\), and the whole ring otherwise. The terms of a translation-invariant
interaction supported in a window of \(W<N\) consecutive sites are the terms of the open chain of
\(W\) sites, so the Hamiltonian of the window is the open-chain Hamiltonian placed on it.

The last section records the locality constants of such an interaction: the diameter and the size
of the supports, the number of terms at a site and the size of the spheres of the cycle graph.

## References

* Michalakis and Zwolak, arXiv:1109.1588, Section `sec:ham` and Definition `defn:local_gs`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace ManyBody

open Fin.CommRing

variable {N : ℕ} [NeZero N]

/-- The ball of radius \(s\) about a site consists of the sites at signed distance at most
\(s\). -/
theorem mem_graphBall_cycleGraph {u x : Fin N} {s : ℕ} :
    x ∈ graphBall (SimpleGraph.cycleGraph N) u s ↔ ∃ m : ℤ, |m| ≤ s ∧ x = u + (m : Fin N) := by
  rw [← graphNeighborhood_singleton, mem_graphNeighborhood_cycleGraph]
  simp only [Finset.mem_singleton, exists_eq_left]

/-- The ball of radius \(s\) consists of the sites \(u-s+j\) with \(j<2s+1\). -/
theorem graphBall_cycleGraph_eq_image (u : Fin N) (s : ℕ) :
    graphBall (SimpleGraph.cycleGraph N) u s =
      (Finset.range (2 * s + 1)).image fun j : ℕ ↦ (u - (s : Fin N)) + (j : Fin N) := by
  ext x
  rw [mem_graphBall_cycleGraph]
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨m, hm, rfl⟩
    rw [abs_le] at hm
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m + s by omega)
    refine ⟨j, by omega, ?_⟩
    have h : ((j : ℤ) : Fin N) = ((m + s : ℤ) : Fin N) := by rw [hj]
    rw [Int.cast_natCast, Int.cast_add, Int.cast_natCast] at h
    rw [h]
    ring
  · rintro ⟨j, hj, rfl⟩
    refine ⟨(j : ℤ) - s, abs_le.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    ring

/-- A ball of at most \(N\) sites of the ring is a window of consecutive sites. -/
theorem graphBall_cycleGraph_eq_map_ringWindow (u : Fin N) {s W : ℕ} (hW : W = 2 * s + 1)
    (hWN : W ≤ N) :
    graphBall (SimpleGraph.cycleGraph N) u s =
      Finset.univ.map (ringWindow hWN (u - (s : Fin N))) := by
  subst hW
  rw [map_ringWindow, graphBall_cycleGraph_eq_image]

/-- A ball of radius \(s\) with \(N\le2s+1\) is the whole ring. -/
theorem graphBall_cycleGraph_eq_univ (u : Fin N) {s : ℕ} (hN : N ≤ 2 * s + 1) :
    graphBall (SimpleGraph.cycleGraph N) u s = Finset.univ := by
  refine Finset.eq_univ_of_forall fun x ↦ ?_
  rw [graphBall_cycleGraph_eq_image, Finset.mem_image]
  refine ⟨(x - (u - (s : Fin N))).val, Finset.mem_range.mpr
    ((x - (u - (s : Fin N))).isLt.trans_le hN), ?_⟩
  rw [Fin.cast_val_eq_self]
  ring

/-- The positions \(j<N\) are determined by the sites \(b+j\) of the ring. -/
theorem natCast_add_injOn (b : Fin N) {i j : ℕ} (hi : i < N) (hj : j < N)
    (h : b + (i : Fin N) = b + (j : Fin N)) : i = j := by
  have h' := congrArg Fin.val (add_left_cancel h)
  rwa [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h'

/-- The support of \(R\ge1\) consecutive sites starting at \(i\) lies in a window of \(W<N\)
consecutive sites starting at \(b\) exactly when \(i=b+q\) with \(q+R\le W\). -/
theorem image_range_add_subset_map_ringWindow_iff {R W : ℕ} (hR : 1 ≤ R) (hW : W < N)
    (b i : Fin N) :
    ((Finset.range R).image fun j : ℕ ↦ i + (j : Fin N)) ⊆
        Finset.univ.map (ringWindow hW.le b) ↔
      ∃ q : ℕ, q + R ≤ W ∧ i = b + (q : Fin N) := by
  rw [map_ringWindow]
  constructor
  · intro h
    set q := (i - b).val with hq
    have hiq : i = b + (q : Fin N) := by
      rw [hq, Fin.cast_val_eq_self]
      ring
    have hmem : ∀ j < R, ∃ k < W, b + ((q + j : ℕ) : Fin N) = b + (k : Fin N) := by
      intro j hj
      obtain ⟨k, hk, hkj⟩ := Finset.mem_image.mp
        (h (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩))
      refine ⟨k, Finset.mem_range.mp hk, ?_⟩
      rw [hkj]
      conv_rhs => rw [hiq]
      rw [Nat.cast_add, add_assoc]
    have hqN : q < N := (i - b).isLt
    have hqW : q < W := by
      obtain ⟨k, hk, hkq⟩ := hmem 0 hR
      have := natCast_add_injOn b (by simpa using hqN) (hk.trans hW) hkq
      omega
    refine ⟨q, ?_, hiq⟩
    by_contra hcon
    obtain ⟨k, hk, hkq⟩ := hmem (W - q) (by omega)
    have := natCast_add_injOn b (by omega) (hk.trans hW) hkq
    omega
  · rintro ⟨q, hq, rfl⟩ x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    refine Finset.mem_image.mpr ⟨q + j, Finset.mem_range.mpr ?_, ?_⟩
    · have := Finset.mem_range.mp hj
      omega
    · rw [Nat.cast_add, add_assoc]

namespace Interaction

variable {α : Type*} [Fintype α] [DecidableEq α] {R : ℕ}

/-- **The Hamiltonian of a window of the ring.** For a translation-invariant interaction of range
\(R\ge1\) and a window of \(W<N\) consecutive sites, the terms supported in the window sum to the
Hamiltonian of the open chain of \(W\) sites placed on the window. For \(W<R\) both vanish. This
is \(H_B\) of arXiv:1109.1588, Definition `defn:local_gs`, for an arc \(B\) of the ring. -/
theorem partialHamiltonian_translationInvariant_map_ringWindow
    (h : Matrix (Fin R → α) (Fin R → α) ℂ) (hR : 1 ≤ R) {W : ℕ} (hW : W < N) (b : Fin N) :
    (translationInvariant N h).partialHamiltonian
        {i | ((Finset.range R).image fun j : ℕ ↦ i + (j : Fin N)) ⊆
          Finset.univ.map (ringWindow hW.le b)} =
      placeAlong (X := fun _ ↦ α) (ringWindow hW.le b) (chainTranslates R W h).hamiltonian := by
  rw [partialHamiltonian, hamiltonian, placeAlong_sum]
  symm
  refine Finset.sum_bij (fun (q : Fin (W + 1 - R)) _ ↦ b + ((q : ℕ) : Fin N)) ?_ ?_ ?_ ?_
  · intro q _
    rw [Finset.mem_filter_univ, image_range_add_subset_map_ringWindow_iff hR hW]
    exact ⟨q, by omega, rfl⟩
  · intro q _ q' _ hqq
    exact Fin.ext (natCast_add_injOn b (by omega) (by omega) hqq)
  · intro i hi
    rw [Finset.mem_filter_univ, image_range_add_subset_map_ringWindow_iff hR hW] at hi
    obtain ⟨q, hq, rfl⟩ := hi
    exact ⟨⟨q, by omega⟩, Finset.mem_univ _, rfl⟩
  · intro q _
    have hq := q.isLt
    have hRN : R ≤ N := by omega
    rw [translationInvariant_term_of_le h hRN]
    refine (placeAlong_placeAlong (X := fun _ : Fin N ↦ α) (ringWindow hW.le b)
      (chainWindow (N := W) (k := R) q.val (by omega)) h).trans ?_
    rw [chainWindow_trans_ringWindow]

/-- All terms of an interaction are supported in the whole system. -/
theorem partialHamiltonian_filter_subset_univ {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {T : ι → Finset V}
    (Φ : Interaction X T) : Φ.partialHamiltonian {i | T i ⊆ Finset.univ} = Φ.hamiltonian := by
  simp [partialHamiltonian, hamiltonian]

end Interaction

/-! ### Locality constants -/

/-- Two sites of a support of \(R\) consecutive sites are at distance at most \(R\). -/
theorem edist_cycleGraph_le_of_mem_image_range {R : ℕ} {i x y : Fin N}
    (hx : x ∈ (Finset.range R).image fun j : ℕ ↦ i + (j : Fin N))
    (hy : y ∈ (Finset.range R).image fun j : ℕ ↦ i + (j : Fin N)) :
    (SimpleGraph.cycleGraph N).edist x y ≤ R := by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
  rw [Finset.mem_range] at hj hk
  rw [← mem_graphBall, mem_graphBall_cycleGraph]
  refine ⟨(k : ℤ) - j, abs_le.mpr ⟨by omega, by omega⟩, ?_⟩
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  ring

/-- At most \(R\) of the supports of \(R\) consecutive sites contain a given site. -/
theorem card_filter_mem_image_range_le (R : ℕ) (x : Fin N) :
    (Finset.univ.filter fun i : Fin N ↦
      x ∈ (Finset.range R).image fun j : ℕ ↦ i + (j : Fin N)).card ≤ R := by
  have hsub : (Finset.univ.filter fun i : Fin N ↦
      x ∈ (Finset.range R).image fun j : ℕ ↦ i + (j : Fin N)) ⊆
      (Finset.range R).image fun j : ℕ ↦ x - (j : Fin N) := by
    intro i hi
    obtain ⟨j, hj, hjx⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hi).2
    exact Finset.mem_image.mpr ⟨j, hj, by rw [← hjx]; ring⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_range R).le)

/-- A sphere of the cycle graph has at most two sites. -/
theorem card_filter_edist_cycleGraph_eq_le (x : Fin N) (d : ℕ) :
    (Finset.univ.filter fun y ↦ (SimpleGraph.cycleGraph N).edist x y = d).card ≤ 2 := by
  have hsub : (Finset.univ.filter fun y ↦ (SimpleGraph.cycleGraph N).edist x y = d) ⊆
      {x + (d : Fin N), x - (d : Fin N)} := by
    intro y hy
    have hd := (Finset.mem_filter.mp hy).2
    obtain ⟨m, hm, rfl⟩ := mem_graphBall_cycleGraph.mp (mem_graphBall.mpr hd.le)
    have hge : (d : ℤ) ≤ |m| := by
      have h : (SimpleGraph.cycleGraph N).edist x (x + (m : Fin N)) ≤ (m.natAbs : ℕ) :=
        mem_graphBall.mp (mem_graphBall_cycleGraph.mpr ⟨m, by rw [Int.natCast_natAbs], rfl⟩)
      rw [hd] at h
      have h' : d ≤ m.natAbs := by exact_mod_cast h
      rw [← Int.natCast_natAbs]
      exact_mod_cast h'
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases abs_choice m with h | h
    · left
      rw [show m = (d : ℤ) by omega, Int.cast_natCast]
    · right
      rw [show m = -(d : ℤ) by omega, Int.cast_neg, Int.cast_natCast, sub_eq_add_neg]
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- **Locality of a translation-invariant interaction on the ring.** With one operator \(h\) on
\(R\ge1\) consecutive sites, the supports are nonempty, of diameter and size at most \(R\), the
norms of the terms at one site sum to at most \(R\|h\|\), and the sphere of radius \(d\) of the
cycle graph has at most \(2(d+1)\) sites. These are the constants of arXiv:1109.1588, Section
`sec:ham`, item 1; none depends on \(N\). -/
theorem translationInvariant_uniformlyLocal {α : Type*} [Fintype α] [DecidableEq α] {R : ℕ}
    (hR : 1 ≤ R) (h : Matrix (Fin R → α) (Fin R → α) ℂ) :
    (∀ i : Fin N, ((Finset.range R).image fun j : ℕ ↦ i + (j : Fin N)).Nonempty) ∧
    (∀ i : Fin N, ∀ x ∈ (Finset.range R).image fun j : ℕ ↦ i + (j : Fin N),
      ∀ y ∈ (Finset.range R).image fun j : ℕ ↦ i + (j : Fin N),
        (SimpleGraph.cycleGraph N).edist x y ≤ R) ∧
    (∀ i : Fin N, ((Finset.range R).image fun j : ℕ ↦ i + (j : Fin N)).card ≤ R) ∧
    (∀ x : Fin N, ∑ i with x ∈ (Finset.range R).image fun j : ℕ ↦ i + (j : Fin N),
      ‖(Interaction.translationInvariant N h).term i‖ ≤ R * ‖h‖) ∧
    (∀ (x : Fin N) (d : ℕ),
      ((Finset.univ.filter fun y ↦ (SimpleGraph.cycleGraph N).edist x y = d).card : ℝ) ≤
        2 * ((d : ℝ) + 1) ^ 1) := by
  refine ⟨fun i ↦ (Finset.nonempty_range_iff.mpr (by omega)).image _,
    fun i x hx y hy ↦ edist_cycleGraph_le_of_mem_image_range hx hy,
    fun i ↦ Finset.card_image_le.trans (Finset.card_range R).le, fun x ↦ ?_, fun x d ↦ ?_⟩
  · refine (Finset.sum_le_card_nsmul _ _ ‖h‖ fun i _ ↦
      Interaction.norm_translationInvariant_term_le h i).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_mem_image_range_le R x)
      (norm_nonneg h)
  · have h2 : ((Finset.univ.filter fun y ↦
        (SimpleGraph.cycleGraph N).edist x y = d).card : ℝ) ≤ 2 := by
      exact_mod_cast card_filter_edist_cycleGraph_eq_le x d
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    rw [pow_one]
    linarith

end ManyBody
