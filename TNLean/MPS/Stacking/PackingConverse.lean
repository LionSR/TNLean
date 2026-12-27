/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Stacking.Packing
public import TNLean.MPS.Stacking.WordPairs

/-!
# Restriction of superpositions of wires gives a packing

This file proves the necessary half of the statement that translation-invariant conversion
between superpositions of wire rings is bin packing: if the superposition with sector
dimensions \(D_j\) restricts to the superposition with positive sector dimensions \(E_k\), then
the target sectors can be assigned to source sectors so that the dimensions assigned to a
source sector add up to at most its dimension.

The argument compares characters.  The image \(C\) of the source tensor under the physical map
is block diagonal, with blocks of sizes \(D_j\), and its words have the traces of the words of
the target tensor \(B\).  An element of the span of the words on which \(B\) vanishes is
therefore nilpotent on \(C\), so each of its blocks is traceless: the trace over the block \(j\)
of a word of \(C\) depends only on the word of \(B\).  For the letter \((a, a)\) of the target
sector \(k\), whose matrix in \(B\) is a diagonal matrix unit, the trace over the block \(j\) is
a natural number \(n_j(k, a)\); these numbers add up to one over \(j\), and they do not depend on
\(a\), because \((a, a)\) and \((b, b)\) are the two cyclic orders of the product of the letters
\((a, b)\) and \((b, a)\).  The sector \(k\) is assigned to the block \(j\) with
\(n_j(k, a) = 1\), and the sum of all \(n_j(k, a)\) is at most \(D_j\) because the sum of the
diagonal letters is the identity in \(B\).

## Main definitions

* `MPTensor.sectorProj` : the projection onto one sector of the bond space of a superposition
  of wires.

## Main results

* `MPTensor.exists_assignment_of_tiRestricts_sectors` : restriction gives an assignment within
  the capacities.
* `MPTensor.tiRestricts_sectors_iff_exists_assignment` : restriction is equivalent to the
  existence of such an assignment.
* `MPTensor.tiRestricts_wire_iff_le` : a wire restricts to a wire exactly when its dimension is
  at least as large.
* `BinPacking.packs_iff_exists_assignment` : a packing of indexed profiles is an assignment of
  the items to the bins within the capacities.
* `MPTensor.tiRestricts_sectors_iff_packs` : restriction of superpositions of wires is the
  bin-packing relation of their profiles.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace MPTensor

variable {α ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- The projection onto the sector `j` of the bond space of a superposition of wires. -/
def sectorProj (D : ι → ℕ) (j : ι) : Matrix (Σ i, Fin (D i)) (Σ i, Fin (D i)) ℂ :=
  Matrix.diagonal fun y ↦ if y.1 = j then 1 else 0

/-- A sector projection is idempotent. -/
lemma sectorProj_mul_self (D : ι → ℕ) (j : ι) :
    sectorProj D j * sectorProj D j = sectorProj D j := by
  simp [sectorProj, Matrix.diagonal_mul_diagonal]

/-- The trace of a sector projection is the dimension of the sector. -/
lemma trace_sectorProj (D : ι → ℕ) (j : ι) : (sectorProj D j).trace = D j := by
  rw [sectorProj, Matrix.trace_diagonal, Fintype.sum_sigma,
    Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij]) (by simp)]
  simp

/-- The traces of a matrix over the sectors add up to its trace. -/
lemma sum_trace_sectorProj_mul (D : ι → ℕ) (M : Matrix (Σ i, Fin (D i)) (Σ i, Fin (D i)) ℂ) :
    ∑ j, (sectorProj D j * M).trace = M.trace := by
  simp only [sectorProj, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ ↦ by simp

/-- A sector projection commutes with the matrices of the superposition of wires. -/
lemma commute_sectorProj_sectors (D : ι → ℕ) (j : ι) (x : Σ i, Fin (D i) × Fin (D i)) :
    Commute (sectorProj D j) (sectors D x) := by
  ext y z
  simp only [sectorProj, sectors, matrixUnitTensor_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Matrix.single_apply]
  by_cases hyz : (⟨x.1, x.2.1⟩ : Σ i, Fin (D i)) = y ∧ (⟨x.1, x.2.2⟩ : Σ i, Fin (D i)) = z
  · obtain ⟨rfl, rfl⟩ := hyz
    simp
  · simp [hyz]

/-- A sector projection commutes with the matrices of every physical image of the superposition
of wires. -/
lemma commute_sectorProj_physMap_sectors (D : ι → ℕ) (j : ι)
    (P : Matrix α (Σ i, Fin (D i) × Fin (D i)) ℂ) (x : α) :
    Commute (sectorProj D j) (physMap P (sectors D) x) :=
  Commute.sum_right _ _ _ fun i _ ↦ (commute_sectorProj_sectors D j i).smul_right _

variable [Fintype κ] [DecidableEq κ]

/-- **Restriction gives packing.**  If a superposition of wire rings with sector dimensions `D`
restricts, translation-invariantly and without blocking, to the superposition with positive
sector dimensions `E`, then the target sectors can be assigned to source sectors so that the
dimensions assigned to a source sector add up to at most its dimension. -/
theorem exists_assignment_of_tiRestricts_sectors (D : ι → ℕ) (E : κ → ℕ) (hE : ∀ k, 0 < E k)
    (h : TIRestricts (sectors D) (sectors E)) :
    ∃ f : κ → ι, ∀ j, ∑ k with f k = j, E k ≤ D j := by
  obtain ⟨P, hP⟩ := h
  set C := physMap P (sectors D) with hC
  have hπ : ∀ j x, Commute (sectorProj D j) (C x) := fun j x ↦
    commute_sectorProj_physMap_sectors D j P x
  -- The diagonal letters, paired with the diagonal matrix units of the target.
  let p : (Σ k, Fin (E k)) → Matrix (Σ i, Fin (D i)) (Σ i, Fin (D i)) ℂ ×
      Matrix (Σ k, Fin (E k)) (Σ k, Fin (E k)) ℂ := fun y ↦
    (C ⟨y.1, (y.2, y.2)⟩, Matrix.single y y 1)
  have hp : ∀ y, p y ∈ wordPairs C (sectors E) := fun y ↦
    letter_mem_wordPairs C (sectors E) ⟨y.1, (y.2, y.2)⟩
  have hp₂ : ∀ y, (p y).2 * (p y).2 = (p y).2 := fun y ↦ by simp [p]
  -- The trace of a diagonal letter over the block `j` is a natural number.
  have hn : ∀ j y, ∃ n : ℕ, (sectorProj D j * (p y).1).trace = n := fun j y ↦
    hP.exists_nat_trace_mul_fst (hπ j) (sectorProj_mul_self D j) (hp y) (hp₂ y)
  choose n hn using hn
  -- These numbers add up to one over the blocks.
  have hsum : ∀ y, ∑ j, n j y = 1 := by
    intro y
    have hcast : ((∑ j, n j y : ℕ) : ℂ) = 1 := by
      push_cast
      simp_rw [← hn]
      rw [sum_trace_sectorProj_mul, hP.trace_fst_eq_trace_snd (hp y)]
      simp [p]
    exact_mod_cast hcast
  -- They do not depend on the label within a target sector.
  have hconst : ∀ j k (a b : Fin (E k)), n j ⟨k, a⟩ = n j ⟨k, b⟩ := by
    intro j k a b
    let u : Fin (E k) → Fin (E k) → Matrix (Σ i, Fin (D i)) (Σ i, Fin (D i)) ℂ ×
        Matrix (Σ k, Fin (E k)) (Σ k, Fin (E k)) ℂ := fun a b ↦
      (C ⟨k, (a, b)⟩, sectors E ⟨k, (a, b)⟩)
    have hu : ∀ a b, u a b ∈ wordPairs C (sectors E) := fun a b ↦
      letter_mem_wordPairs C (sectors E) ⟨k, (a, b)⟩
    have key : ∀ a b, (sectorProj D j * (p ⟨k, a⟩).1).trace =
        (sectorProj D j * ((u a b).1 * (u b a).1)).trace := by
      intro a b
      have h0 := hP.trace_mul_fst_eq_zero (hπ j)
        (sub_mem (hp ⟨k, a⟩) (mul_mem_wordPairs (hu a b) (hu b a))) (by simp [p, u])
      rw [Prod.fst_sub, mul_sub, Matrix.trace_sub, sub_eq_zero] at h0
      exact h0
    have hcyc : (sectorProj D j * ((u a b).1 * (u b a).1)).trace =
        (sectorProj D j * ((u b a).1 * (u a b).1)).trace := by
      rw [← mul_assoc, Matrix.trace_mul_comm, ← mul_assoc,
        ← (commute_fst_of_mem_wordPairs (hπ j) (hu b a)).eq, mul_assoc]
    have hcast : (n j ⟨k, a⟩ : ℂ) = n j ⟨k, b⟩ := by
      rw [← hn, ← hn, key a b, hcyc, ← key b a]
    exact_mod_cast hcast
  -- The diagonal letters of all target sectors fit in the block `j`.
  have htot : ∀ j, ∑ y, n j y ≤ D j := by
    intro j
    have hX : ∑ y, p y ∈ wordPairs C (sectors E) := sum_mem fun y _ ↦ hp y
    have hX₂ : (∑ y, p y).2 = 1 := by
      rw [Prod.snd_sum]
      exact Matrix.sum_single_one
    obtain ⟨m, hm⟩ := hP.exists_nat_trace_sub_trace_mul_fst (hπ j) (sectorProj_mul_self D j) hX
      (by rw [hX₂, mul_one])
    have hcast : ((∑ y, n j y + m : ℕ) : ℂ) = D j := by
      push_cast
      rw [← hm, Prod.fst_sum, Finset.mul_sum, Matrix.trace_sum, trace_sectorProj]
      simp_rw [hn]
      ring
    have hnat : ∑ y, n j y + m = D j := by exact_mod_cast hcast
    omega
  -- Each target sector goes to the block that carries its diagonal letters.
  have hex : ∀ k, ∃ j, n j ⟨k, ⟨0, hE k⟩⟩ ≠ 0 := by
    intro k
    by_contra hcon
    push Not at hcon
    have := hsum ⟨k, ⟨0, hE k⟩⟩
    simp [hcon] at this
  choose f hf using hex
  refine ⟨f, fun j ↦ ?_⟩
  calc ∑ k with f k = j, E k
      ≤ ∑ k with f k = j, ∑ a : Fin (E k), n j ⟨k, a⟩ := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hone : ∀ a : Fin (E k), 1 ≤ n j ⟨k, a⟩ := fun a ↦ by
          have := hf k
          rw [(Finset.mem_filter.mp hk).2] at this
          rw [hconst j k a ⟨0, hE k⟩]
          omega
        calc E k = ∑ _a : Fin (E k), 1 := by simp
          _ ≤ ∑ a : Fin (E k), n j ⟨k, a⟩ := Finset.sum_le_sum fun a _ ↦ hone a
    _ ≤ ∑ k, ∑ a : Fin (E k), n j ⟨k, a⟩ :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = ∑ y, n j y := (Fintype.sum_sigma _).symm
    _ ≤ D j := htot j

/-- **Conversion of superpositions of wires is packing.**  A superposition of wire rings with
sector dimensions `D` restricts to the superposition with positive sector dimensions `E` if and
only if the target sectors can be assigned to source sectors within the capacities. -/
theorem tiRestricts_sectors_iff_exists_assignment (D : ι → ℕ) (E : κ → ℕ) (hE : ∀ k, 0 < E k) :
    TIRestricts (sectors D) (sectors E) ↔ ∃ f : κ → ι, ∀ j, ∑ k with f k = j, E k ≤ D j :=
  ⟨exists_assignment_of_tiRestricts_sectors D E hE,
    fun ⟨f, hf⟩ ↦ tiRestricts_sectors_of_assignment D E f hf⟩

/-- The wire of dimension `D` and the superposition of wires with the single sector dimension
`D` restrict to each other. -/
lemma tiRestricts_wire_sectors_unit (D : ℕ) :
    TIRestricts (wire D) (sectors fun _ : Unit ↦ D) ∧
      TIRestricts (sectors fun _ : Unit ↦ D) (wire D) :=
  ⟨tiRestricts_matrixUnitTensor_of_injective (fun x ↦ x.2) (e := fun y ↦ y.2)
      (fun y z hyz ↦ Sigma.ext (Subsingleton.elim _ _) (heq_of_eq hyz)) (fun _ ↦ rfl)
      fun _ ↦ rfl,
    tiRestricts_matrixUnitTensor_of_injective (fun x ↦ ⟨(), x⟩) (e := fun a ↦ ⟨(), a⟩)
      (fun _ _ hab ↦ by simpa using hab) (fun _ ↦ rfl) fun _ ↦ rfl⟩

/-- A wire restricts to another wire exactly when its bond dimension is at least as large. -/
theorem tiRestricts_wire_iff_le {D E : ℕ} : TIRestricts (wire D) (wire E) ↔ E ≤ D := by
  refine ⟨fun h ↦ ?_, tiRestricts_wire_of_le⟩
  rcases E.eq_zero_or_pos with rfl | hE
  · exact D.zero_le
  · obtain ⟨f, hf⟩ := exists_assignment_of_tiRestricts_sectors (fun _ : Unit ↦ D)
      (fun _ : Unit ↦ E) (fun _ ↦ hE)
      (((tiRestricts_wire_sectors_unit D).2.trans h).trans (tiRestricts_wire_sectors_unit E).1)
    simpa using hf ()

end MPTensor

namespace BinPacking

variable {ι κ : Type*}

/-- An assignment of the items to the bins within the capacities is a packing of the indexed
profiles. -/
theorem Packs.of_assignment [Fintype ι] [DecidableEq ι] [Fintype κ] {D : ι → ℕ+} {E : κ → ℕ+}
    (f : κ → ι) (h : ∀ j, ∑ k with f k = j, (E k : ℕ) ≤ D j) :
    Packs (Finset.univ.val.map D) (Finset.univ.val.map E) := by
  classical
  have hmap : ∀ s : Finset κ, s.val.map E = ∑ k ∈ s, ({E k} : Multiset ℕ+) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.insert_val_of_notMem ha, Multiset.map_cons, ih, Finset.sum_insert ha,
        Multiset.singleton_add]
  refine ⟨Finset.univ.val.map fun j ↦ (D j, (Finset.univ.filter fun k ↦ f k = j).val.map E),
    by simp, ?_, fun p hp ↦ ?_⟩
  · rw [Multiset.map_map]
    change ∑ j, (Finset.univ.filter fun k ↦ f k = j).val.map E = _
    simp_rw [hmap]
    exact Finset.sum_fiberwise _ _ _
  · obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp hp
    simpa [weight_apply, Finset.sum] using h j

/-- A profile indexed by `κ` packs into a profile indexed by `ι` exactly when the items can be
assigned to the bins within the capacities. -/
theorem packs_iff_exists_assignment [Fintype ι] [DecidableEq ι] [Fintype κ] {D : ι → ℕ+}
    {E : κ → ℕ+} :
    Packs (Finset.univ.val.map D) (Finset.univ.val.map E) ↔
      ∃ f : κ → ι, ∀ j, ∑ k with f k = j, (E k : ℕ) ≤ D j :=
  ⟨Packs.exists_assignment, fun ⟨f, hf⟩ ↦ Packs.of_assignment f hf⟩

end BinPacking

namespace MPTensor

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **Conversion of superpositions of wires is bin packing.**  The superposition of wire rings
with sector dimensions `D` restricts, translation-invariantly and without blocking, to the
superposition with sector dimensions `E` if and only if the profile of `E` packs into the
profile of `D`. -/
theorem tiRestricts_sectors_iff_packs {D : ι → ℕ+} {E : κ → ℕ+} :
    TIRestricts (sectors fun i ↦ (D i : ℕ)) (sectors fun k ↦ (E k : ℕ)) ↔
      BinPacking.Packs (Finset.univ.val.map D) (Finset.univ.val.map E) := by
  rw [BinPacking.packs_iff_exists_assignment]
  exact tiRestricts_sectors_iff_exists_assignment _ _ fun k ↦ (E k).pos

end MPTensor
