/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Fusion.CutDimension

import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/-!
# Shifting the spectrum by a charge of zero energy

For each energy, multiplication by a crystal momentum rotates its closed
momentum set. A charge with zero in its spectrum gives a rotation into each
allowed output by energy and momentum addition. Although the charge may have
no inverse under fusion, every one of these inclusions is an equality.

The proof uses the two dimension identities of a fusion ring. The weight
`d b * N a b c * d c` has equal total input and output at every label. Thus
any property preserved by fusing with `a` also propagates backwards. Applied
to reachability by rotations, this gives a return rotation. A closed subset
of a compact group cannot be mapped strictly inside itself by translation.
-/

@[expose] public section

noncomputable section

namespace MPOTensor

namespace IsFusionRing

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {N : ι → ι → ι → ℕ} {e : ι} {dual : ι → ι}

/-- In the graph of left multiplication by a fixed label, every forward
closed set is also backward closed. -/
theorem backward_closed (hN : IsFusionRing N e dual) (a : ι) (P : ι → Prop)
    (forward : ∀ b c, 0 < N a b c → P b → P c) {b c : ι}
    (edge : 0 < N a b c) (hc : P c) : P b := by
  classical
  let d := perronFrobeniusDim N
  let w (i j : ι) := d i * (N a i j : ℝ) * d j
  have nn (i j) : 0 ≤ w i j := mul_nonneg
    (mul_nonneg (hN.perronFrobeniusDim_pos i).le (Nat.cast_nonneg _))
    (hN.perronFrobeniusDim_pos j).le
  have balance (i) : ∑ j, w i j = ∑ j, w j i := by
    simp_rw [w, mul_assoc (d i) (↑(N a i _))]
    rw [← Finset.mul_sum, ← Finset.sum_mul, ← hN.isFusionCharacter_perronFrobeniusDim.2,
      hN.sum_dim_mul]
    dsimp only [d]
    ring
  let f (i j) := if P i then w i j else 0
  let g (i j) := if P j then w i j else 0
  have le (i j) : f i j ≤ g i j := by
    dsimp only [f, g]
    split_ifs with hi hj hj
    · exact le_rfl
    · have hz := Nat.eq_zero_of_not_pos (fun h ↦ hj (forward i j h hi))
      simp [w, hz]
    · exact nn _ _
    · exact le_rfl
  have eq : ∑ i, ∑ j, f i j = ∑ i, ∑ j, g i j := by
    rw [Finset.sum_comm (f := g)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : P i
    · simpa only [f, g, h, ↓reduceIte] using balance i
    · simp [f, g, h]
  by_contra hb
  apply eq.not_lt
  refine Finset.sum_lt_sum (fun i _ ↦ Finset.sum_le_sum (fun j _ ↦ le i j))
    ⟨b, Finset.mem_univ _, Finset.sum_lt_sum (fun j _ ↦ le b j) ⟨c, Finset.mem_univ _, ?_⟩⟩
  simp only [f, g, hb, hc, ↓reduceIte]
  exact mul_pos (mul_pos (hN.perronFrobeniusDim_pos b) (Nat.cast_pos.mpr edge))
    (hN.perronFrobeniusDim_pos c)

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]

/-- At a fixed energy, a closed momentum set which contains a translate
of itself also contains the inverse translate. -/
private theorem undo_rotation {A : Set G} (hA : IsClosed A)
    (r : G) (h : ∀ p ∈ A, r * p ∈ A) (p : G) (hp : r * p ∈ A) : p ∈ A := by
  have hr : r⁻¹ ∈ closure (Set.range (r ^ · : ℕ → G)) := by
    rw [← closure_range_zpow_eq_pow]
    exact subset_closure ⟨(-1 : ℤ), zpow_neg_one _⟩
  have sub : Set.range (r ^ · : ℕ → G) ⊆ (fun x ↦ x * (r * p)) ⁻¹' A := by
    rintro _ ⟨n, rfl⟩
    change r ^ n * (r * p) ∈ A
    induction n with
    | zero => simpa using hp
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      exact h _ ih
  have ret := closure_minimal sub (hA.preimage (by fun_prop)) hr
  simpa using ret

/-- Let `S b E` be the closed set of momenta of charge `b` at energy `E`.
A charge `a` gives an energy-preserving momentum shift into every output
of fusion by `a`. Then each allowed shift maps onto the entire output
spectrum at that energy, including for a noninvertible charge. -/
theorem momentum_shift_iff (hN : IsFusionRing N e dual)
    (S : ι → ℝ → Set G) (closed : ∀ i E, IsClosed (S i E)) (a : ι)
    (moves : ∀ i j, 0 < N a i j → ∃ r, ∀ E p, p ∈ S i E → r * p ∈ S j E)
    {b c : ι} (edge : 0 < N a b c) (q : G)
    (hq : ∀ E p, p ∈ S b E → q * p ∈ S c E) (E : ℝ) (p : G) :
    q * p ∈ S c E ↔ p ∈ S b E := by
  refine ⟨fun hp ↦ ?_, hq E p⟩
  let P (i : ι) := ∃ r, ∀ F t, t ∈ S c F → r * t ∈ S i F
  have forward (i j) (h : 0 < N a i j) : P i → P j := by
    rintro ⟨r, hr⟩
    obtain ⟨s, hs⟩ := moves i j h
    exact ⟨s * r, fun F t ht ↦ by rw [mul_assoc]; exact hs _ _ (hr F t ht)⟩
  have start : P c := ⟨1, fun _ _ ht ↦ by simpa using ht⟩
  obtain ⟨r, hr⟩ := hN.backward_closed a P forward edge start
  apply undo_rotation (closed b E) (r * q) _ p
  · rw [mul_assoc]
    exact hr E _ hp
  · intro t ht
    rw [mul_assoc]
    exact hr E _ (hq E t ht)

end IsFusionRing

end MPOTensor
