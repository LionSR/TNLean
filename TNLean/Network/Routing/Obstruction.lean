/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Network.Routing.Parameters
public import TNLean.Network.Routing.Blocks

/-!
# The partition obstruction for arbitrary local tensors

If the contractions are dense, the sum of the numbers of entries over
the blocks of any partition is at least the number of physical
coefficients. The field may be any infinite Hausdorff topological field.
The proof also works over an infinite Hausdorff topological domain.
-/

@[expose] public section

open Finset
namespace TNLean.Network.Routing.Graph

variable {V E B : Type*} (G : Graph V E) (a : V → ℕ) (f : E → ℤ) (b : V → B)

variable [Fintype V] [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq B]
  {R : Type*} [CommRing R]

open MvPolynomial in
/-- Each coordinate of the contraction is a polynomial in the table entries. -/
noncomputable def coordinate (x : Config a) : MvPolynomial (G.Parameter a f b) R :=
  ∑ t : G.Between f b → Bool, ∏ i, X ⟨i, G.keyAt a f b x t i⟩

theorem eval_coordinate (T : G.Tensors a f R) (x : Config a) :
    MvPolynomial.eval (blockTable b T) (G.coordinate a f b x) = contract T x := by
  simp [coordinate, contract_blocks b T x]

variable [DecidableEq V]

open scoped Classical in
/-- A dense set of tensors has at least as many parameters as
physical coefficients after any grouping of vertices. -/
theorem card_le_parameters [IsDomain R] [Infinite R] [TopologicalSpace R]
    [IsTopologicalRing R] [T2Space R]
    (hd : DenseRange (contract : G.Tensors a f R → Config a → R)) :
    Fintype.card (Config a) ≤ Fintype.card (G.Parameter a f b) := by
  refine dimension_le_parameters (G.coordinate a f b)
    (fun T : G.Tensors a f R ↦ blockTable b T) ?_
  simpa only [eval_coordinate] using hd

omit [Fintype V] [Fintype B] [DecidableEq E] in
theorem card_across_le (i : B) (S : Finset V) (hs : ∀ v, v ∈ S ↔ b v = i)
    (hf : G.Bounded f) : Fintype.card (G.Across f b i) ≤ G.cut S := by
  unfold Across cut
  rw [Fintype.card_subtype]
  have he (p : Wire f → Prop) [DecidablePred p] :
      (univ.filter p).card = ∑ w, if p w then (1 : ℕ) else 0 := by
    simp only [sum_boole, Nat.cast_id]
  rw [he, Fintype.sum_sigma]
  apply sum_le_sum
  intro e _
  have := hf e
  have hw : (f e).natAbs ≤ G.width e := by omega
  by_cases hl : b (G.left e) = i <;> by_cases hr : b (G.right e) = i <;>
    by_cases h : 0 ≤ f e <;> simp [crossing, src, dst, hs, hl, hr, h, hw]

omit [Fintype B] in
theorem card_key_le (i : B) (S : Finset V) (hs : ∀ v, v ∈ S ↔ b v = i)
    (hf : G.Bounded f) : Fintype.card (G.Key a f b i) ≤
      (∏ v ∈ S, (2 : ℕ) ^ a v) * ∏ e, 2 ^ G.crossing S e := by
  unfold Key Physical
  rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_fun, Fintype.card_bool,
    prod_subtype (p := fun v ↦ b v = i) S hs]
  · simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, prod_pow_eq_pow_sum]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (G.card_across_le f b i S hs hf))

variable [IsDomain R] [Infinite R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]

/-- **Partition obstruction for border representations.** If the
contractions are dense, every partition leaves enough entries in total.
There is no regularity or boundedness requirement on the local tensors. -/
theorem partition_lower (hf : G.Bounded f)
    (hd : DenseRange (contract : G.Tensors a f R → Config a → R))
    (P : Finpartition (univ : Finset V)) :
    (∏ v, (2 : ℕ) ^ a v) ≤
      ∑ S ∈ P.parts, (∏ v ∈ S, (2 : ℕ) ^ a v) * ∏ e, 2 ^ G.crossing S e := by
  let c : V → ↥P.parts := fun v ↦ ⟨P.part v, P.part_mem.mpr (mem_univ _)⟩
  have hc (i : ↥P.parts) (v : V) : v ∈ i.val ↔ c v = i := by
    rw [← P.part_eq_iff_mem i.property, Subtype.ext_iff]
  have he := G.card_le_parameters a f c hd
  rw [Fintype.card_sigma] at he
  unfold Config at he
  rw [Fintype.card_pi] at he
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at he
  rw [sum_subtype P.parts (p := fun S ↦ S ∈ P.parts) (fun _ ↦ Iff.rfl)]
  exact he.trans (sum_le_sum fun i _ ↦ G.card_key_le a f c i i.val (hc i) hf)

end TNLean.Network.Routing.Graph
