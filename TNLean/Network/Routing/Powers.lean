/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Network.Routing.Obstruction

/-!
# An exact finite test for universality at all powers

Raise each dimension, both physical and virtual, to the same power
`n`. Allow completely arbitrary local tensors over the complex numbers.
If the resulting contractions are dense and `2 ^ n` exceeds the number
of vertices, then every power, even the first, has an exact representation
of every array with just one variable tensor.
-/

@[expose] public section

open Finset
namespace TNLean.Network.Routing

variable {V E : Type*} [DecidableEq V] [Fintype V]

namespace Graph
variable (G : Graph V E) (a : V → ℕ)

/-- Raise the dimension of every edge to the same power. -/
def power (n : ℕ) : Graph V E := { G with width := fun e ↦ n * G.width e }

omit [Fintype V] in
theorem crossing_power (n : ℕ) (S : Finset V) (e : E) :
    (G.power n).crossing S e = n * G.crossing S e := by
  unfold crossing power
  dsimp only
  split_ifs <;> simp

variable [Fintype E]

omit [Fintype V] in
theorem cut_power (n : ℕ) (S : Finset V) :
    (G.power n).cut S = n * G.cut S := by
  simp only [cut, crossing_power, mul_sum]

theorem PassesPartitions.power {G : Graph V E} {a : V → ℕ}
    (h : G.PassesPartitions a) (n : ℕ) :
    (G.power n).PassesPartitions (fun v ↦ n * a v) := by
  intro P
  obtain ⟨S, hS, he⟩ := h P
  exact ⟨S, hS, by rw [← mul_sum, cut_power]; exact Nat.mul_le_mul_left n he⟩

omit [Fintype V] in
/-- The same directed routes work at all powers, with multiplicities scaled by `m`. -/
theorem Supplies.power {G : Graph V E} {a : V → ℕ} {z : V} {f : E → ℤ}
    (h : G.Supplies a z f) (m : ℕ) :
    (G.power m).Supplies (fun v ↦ m * a v) z (fun e ↦ m * f e) := by
  constructor
  · intro e
    simp only [Graph.power, Nat.cast_mul, ← mul_neg]
    exact ⟨mul_le_mul_of_nonneg_left (h.1 e).1 (Int.natCast_nonneg m),
      mul_le_mul_of_nonneg_left (h.1 e).2 (Int.natCast_nonneg m)⟩
  · intro i hi
    rw [Nat.cast_mul, ← h.2 i hi]
    simp only [net, Graph.power, mul_sum, mul_sub, mul_ite, mul_zero]
    rfl

variable [DecidableEq E]

/-- At most the tensor at `z` depends on the array to be represented.
The fixed signed widths `f` specify the orientation and the number of bits on each bond. -/
def OneTable (R : Type*) [CommSemiring R] (z : V) (f : E → ℤ) : Prop :=
  G.Bounded f ∧ ∃ T : (Config a → R) → G.Tensors a f R,
    (∀ A B i, i ≠ z → T A i = T B i) ∧ ∀ A, contract (T A) = A

/-- Some allowed choice of virtual dimensions has dense image. Here
every tensor may be changed when the array changes. -/
def DenseContractions (R : Type*) [CommSemiring R] [TopologicalSpace R] : Prop :=
  ∃ f, G.Bounded f ∧ DenseRange (contract : G.Tensors a f R → Config a → R)

variable {G a} {z : V} {f : E → ℤ}

/-- An integral flow places every variable coefficient at the source. -/
theorem Supplies.oneTable (h : G.Supplies a z f) (R : Type*) [CommSemiring R] :
    G.OneTable a R z f :=
  ⟨h.1, realize h.wiring, realize_away h.wiring, contract_realize h.wiring⟩

omit [DecidableEq V] in
theorem OneTable.dense {R : Type*} [CommSemiring R] [TopologicalSpace R]
    (h : G.OneTable a R z f) : G.DenseContractions a R := by
  obtain ⟨hf, T, _, ht⟩ := h
  exact ⟨f, hf, Function.Surjective.denseRange fun A ↦ ⟨T A, ht A⟩⟩

variable {R : Type*} [CommRing R] [IsDomain R] [Infinite R]
  [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]

/-- A single dense power with `2 ^ n > |V|` rules out any obstructing
partition. The saving at each part would be at least a factor `2 ^ n`,
which exceeds the number of parts. -/
theorem passes_of_dense_power {n : ℕ} (hn : Fintype.card V < 2 ^ n)
    (h : (G.power n).DenseContractions (fun v ↦ n * a v) R) :
    G.PassesPartitions a := by
  obtain ⟨f, hf, hd⟩ := h
  intro P
  have he := (G.power n).partition_lower (fun v ↦ n * a v) f hf hd P
  by_contra hb
  push Not at hb
  let D := (2 : ℕ) ^ (n * ∑ v, a v)
  have hlo : (2 : ℕ) ^ n * D ≤ ∑ _S ∈ P.parts, D := by
    simp only [prod_pow_eq_pow_sum, ← mul_sum] at he
    refine (Nat.mul_le_mul_left ((2 : ℕ) ^ n) he).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun S hs ↦ ?_
    dsimp only [D]
    rw [← pow_add, ← pow_add, Nat.pow_le_pow_iff_right (by decide : 1 < 2)]
    have hcut : (∑ e, (G.power n).crossing S e) = n * G.cut S := G.cut_power n S
    rw [hcut]
    have hsum := sum_compl_add_sum S a
    have hu : 1 + (∑ v ∈ S, a v + G.cut S) ≤ ∑ v, a v := by
      have := hb S hs
      omega
    simpa only [Nat.mul_add, Nat.mul_one] using Nat.mul_le_mul_left n hu
  rw [sum_const, smul_eq_mul] at hlo
  exact (not_le.mpr (Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt
    (by simpa using P.card_parts_le_card : P.parts.card ≤ Fintype.card V) hn)
    (show 0 < D from Nat.pow_pos (by decide)))) hlo

/-- Density at a sufficiently large power is equivalent to an ordinary
signed integral flow on the original indices. -/
theorem dense_power_iff_flow (G : Graph V E) (a : V → ℕ) {n : ℕ}
    (hn : Fintype.card V < 2 ^ n) :
    (G.power n).DenseContractions (fun v ↦ n * a v) R ↔
      ∃ z f, G.Supplies a z f := by
  refine ⟨fun h ↦ (G.exists_flow_iff a).mpr (passes_of_dense_power hn h), ?_⟩
  rintro ⟨_, _, h⟩
  exact ((h.power n).oneTable R).dense

omit [DecidableEq V] in
/-- The vertex and signed widths can be fixed before the choice of
power or scalars. At power `m` each width is simply multiplied by `m`. -/
theorem change_scalars {n : ℕ} (hn : Fintype.card V < 2 ^ n)
    (h : (G.power n).DenseContractions (fun v ↦ n * a v) R) :
    ∃ (z : V) (f : E → ℤ), ∀ (m : ℕ) (S : Type*) [CommSemiring S],
      (G.power m).OneTable (fun v ↦ m * a v) S z (fun e ↦ m * f e) := by
  classical
  obtain ⟨z, f, hf⟩ := (dense_power_iff_flow G a hn).mp h
  exact ⟨z, f, fun m S _ ↦ (hf.power m).oneTable S⟩

omit [DecidableEq V] in
/-- **Exact finite test for universality at every power.** The test
allows arbitrary approximating tensors. The conclusion fixes every
tensor except one, at the same vertex for all powers, including the
original dimensions. The target ranges over all arrays, including
arrays entangled between the different copies. -/
theorem power_test (G : Graph V E) (a : V → ℕ) {n : ℕ}
    (hn : Fintype.card V < 2 ^ n) :
    (G.power n).DenseContractions (fun v ↦ n * a v) R ↔
      ∃ (z : V) (f : E → ℤ), ∀ m : ℕ,
        (G.power m).OneTable (fun v ↦ m * a v) R z (fun e ↦ m * f e) := by
  constructor
  · intro h
    obtain ⟨z, f, hf⟩ := change_scalars hn h
    exact ⟨z, f, fun m ↦ hf m R⟩
  · rintro ⟨z, f, h⟩
    exact (h n).dense

end TNLean.Network.Routing.Graph
