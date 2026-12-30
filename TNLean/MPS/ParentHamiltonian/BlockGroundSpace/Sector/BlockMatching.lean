/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.GaugePhaseRepresentatives
public import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.PeriodicCutRank
public import TNLean.MPS.CanonicalForm.BlockSeparation.DirectSum

/-!
# Matching blocks from a single local state

Consider two decompositions of a common physical vector into nonzero local
vectors, one per scalar-gauge class in each family. If the combined bond
dimension is at most `K`, the decompositions match term by term at lengths
at least `blockInjectivityBound K` for normal blocks and `periodicWordSpanBound K`
for periodic blocks. The boundaries can be arbitrary and the periods need
not divide the length.

These are finite-length statements about boundary vectors. Unlike the
all-length fundamental theorem they make no claim about a multiplicity or
a coefficient that is invisible at the chosen length.
-/

@[expose] public section

open MPTensor
open scoped BigOperators

namespace MPSTensor

variable {ι κ η α : Type*} [Fintype ι] [Fintype κ]

private theorem extend_sum_mem {V : Type*} [AddCommGroup V] [Module ℂ V] [Fintype η]
    (W : η → Submodule ℂ V) {a : ι → η} (ha : Function.Injective a)
    {x : ι → V} (hx : ∀ i, x i ∈ W (a i)) :
    (∑ k, Function.extend a x 0 k) = (∑ i, x i) ∧
      ∀ k, Function.extend a x 0 k ∈ W k := by
  constructor
  · symm
    exact Fintype.sum_of_injective a ha _ _
      (fun k hk ↦ Function.extend_apply' _ _ _ hk) fun i ↦ (ha.extend_apply _ _ i).symm
  · intro k
    by_cases hk : ∃ i, a i = k
    · obtain ⟨i, rfl⟩ := hk
      rw [ha.extend_apply]
      exact hx i
    · rw [Function.extend_apply' _ _ _ hk]
      exact Submodule.zero_mem _

private theorem match_of_independent_sums {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Finite η] (W : η → Submodule ℂ V) (hW : iSupIndep W)
    {a : ι → η} {b : κ → η} (ha : Function.Injective a) (hb : Function.Injective b)
    {x : ι → V} {y : κ → V} (hx : ∀ i, x i ∈ W (a i)) (hy : ∀ j, y j ∈ W (b j))
    (hx0 : ∀ i, x i ≠ 0) (hy0 : ∀ j, y j ≠ 0) (hsum : ∑ i, x i = ∑ j, y j) :
    ∃ e : ι ≃ κ, ∀ i, a i = b (e i) ∧ x i = y (e i) := by
  have := Fintype.ofFinite η
  obtain ⟨hsx, hmx⟩ := extend_sum_mem W ha hx
  obtain ⟨hsy, hmy⟩ := extend_sum_mem W hb hy
  have h (k) : Function.extend a x 0 k = Function.extend b y 0 k := by
    refine sub_eq_zero.mp ((iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero W).mp hW
      Finset.univ (fun t ↦ Function.extend a x 0 t - Function.extend b y 0 t)
      (fun t _ ↦ (W t).sub_mem (hmx t) (hmy t)) ?_ k (Finset.mem_univ _))
    rw [Finset.sum_sub_distrib, hsx, hsy, hsum, sub_self]
  have hf (i) : ∃ j, b j = a i := by
    by_contra hn
    exact hx0 i ((ha.extend_apply x 0 i).symm.trans
      ((h _).trans (Function.extend_apply' _ _ _ hn)))
  choose f hf using hf
  have hbij : Function.Bijective f := by
    refine ⟨fun i j he ↦ ha ((hf i).symm.trans ((congrArg b he).trans (hf j))), ?_⟩
    intro j
    by_cases hj : ∃ i, a i = b j
    · obtain ⟨i, hi⟩ := hj
      exact ⟨i, hb ((hf i).trans hi)⟩
    · exact False.elim (hy0 j ((hb.extend_apply y 0 j).symm.trans
        ((h _).symm.trans (Function.extend_apply' _ _ _ hj))))
  refine ⟨Equiv.ofBijective f hbij, fun i ↦ ⟨(hf i).symm, ?_⟩⟩
  have he := h (a i)
  rw [ha.extend_apply, ← hf i, hb.extend_apply] at he
  exact he

variable {d : ι → ℕ} {d' : κ → ℕ} {N K : ℕ}
  (A : (i : ι) → MPTensor α (Fin (d i))) (B : (j : κ) → MPTensor α (Fin (d' j)))

private theorem match_of_class_independence
    (P : ∀ {n : ℕ}, MPTensor α (Fin n) → Prop)
    (hind : ∀ {r : ℕ} {dim : Fin r → ℕ} (C : (k : Fin r) → MPTensor α (Fin (dim k))),
      (∀ k, P (C k)) → BlocksNotGaugePhaseEquiv C → (∑ k, dim k) ≤ K →
        iSupIndep fun k ↦ groundSpace (C k) N)
    (hA : ∀ i, P (A i)) (hB : ∀ j, P (B j))
    (hsepA : BlocksNotGaugePhaseEquiv A) (hsepB : BlocksNotGaugePhaseEquiv B)
    (hK : (∑ i, d i) + ∑ j, d' j ≤ K)
    {x : ι → NSiteSpace α N} {y : κ → NSiteSpace α N}
    (hx : ∀ i, x i ∈ groundSpace (A i) N) (hy : ∀ j, y j ∈ groundSpace (B j) N)
    (hx0 : ∀ i, x i ≠ 0) (hy0 : ∀ j, y j ≠ 0) (hsum : ∑ i, x i = ∑ j, y j) :
    ∃ e : ι ≃ κ, ∀ i, x i = y (e i) ∧ ∃ h : d i = d' (e i),
      GaugePhaseEquiv (cast (congrArg (fun n ↦ MPTensor α (Fin n)) h) (A i)) (B (e i)) := by
  classical
  let D : ι ⊕ κ → ℕ := Sum.elim d d'
  let C : (u : ι ⊕ κ) → MPTensor α (Fin (D u)) := Sum.rec A B
  obtain ⟨b, sel, cl, hsel, hcl⟩ := exists_gaugePhase_index C
  have hP (u) : P (C u) := by cases u with
    | inl i => exact hA i
    | inr j => exact hB j
  let W := fun k ↦ groundSpace (C (sel k)) N
  have hW : iSupIndep W := by
    refine hind (fun k ↦ C (sel k)) (fun k ↦ hP _) (fun j k hjk e h ↦ hjk ?_) ?_
    · exact (hsel j).symm.trans (((hcl _ _).mpr ⟨e, h⟩).trans (hsel k))
    · rw [← Finset.sum_image hsel.injective.injOn]
      refine (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans ?_
      rw [Fintype.sum_sum_type]
      exact hK
  have hG (u) : groundSpace (C u) N = W (cl u) := by
    obtain ⟨e, h⟩ := (hcl _ _).mp (hsel (cl u)).symm
    exact groundSpace_eq_of_gaugePhaseEquiv_cast e (by simpa only [eqRec_eq_cast] using h) N
  have ha : Function.Injective (fun i ↦ cl (.inl i)) := by
    intro i j hij
    obtain ⟨e, h⟩ := (hcl _ _).mp hij
    exact by_contra fun hn ↦ hsepA i j hn e h
  have hb : Function.Injective (fun j ↦ cl (.inr j)) := by
    intro i j hij
    obtain ⟨e, h⟩ := (hcl _ _).mp hij
    exact by_contra fun hn ↦ hsepB i j hn e h
  obtain ⟨e, he⟩ := match_of_independent_sums W hW ha hb
    (fun i ↦ (hG (.inl i)) ▸ hx i) (fun j ↦ (hG (.inr j)) ▸ hy j) hx0 hy0 hsum
  exact ⟨e, fun i ↦ ⟨(he i).2, (hcl _ _).mp (he i).1⟩⟩

/-- At a single length of at least the quadratic joint injectivity bound,
two nonzero local decompositions into inequivalent normal blocks determine
the same scalar-gauge classes and exactly the same local summands. -/
theorem exists_equiv_of_normal_groundSpace_sum_eq [Finite α]
    (hA : ∀ i, Kraus.IsNormal (A i)) (hB : ∀ j, Kraus.IsNormal (B j))
    (hd : ∀ i, 0 < d i) (hd' : ∀ j, 0 < d' j)
    (hN : blockInjectivityBound K ≤ N)
    (hsepA : BlocksNotGaugePhaseEquiv A) (hsepB : BlocksNotGaugePhaseEquiv B)
    (hK : (∑ i, d i) + ∑ j, d' j ≤ K)
    {x : ι → NSiteSpace α N} {y : κ → NSiteSpace α N}
    (hx : ∀ i, x i ∈ groundSpace (A i) N) (hy : ∀ j, y j ∈ groundSpace (B j) N)
    (hx0 : ∀ i, x i ≠ 0) (hy0 : ∀ j, y j ≠ 0) (hsum : ∑ i, x i = ∑ j, y j) :
    ∃ e : ι ≃ κ, ∀ i, x i = y (e i) ∧ ∃ h : d i = d' (e i),
      GaugePhaseEquiv (cast (congrArg (fun n ↦ MPTensor α (Fin n)) h) (A i)) (B (e i)) := by
  refine match_of_class_independence A B
    (fun {n} X ↦ 0 < n ∧ Kraus.IsNormal X) ?_
    (fun i ↦ ⟨hd i, hA i⟩) (fun j ↦ ⟨hd' j, hB j⟩) hsepA hsepB hK hx hy hx0 hy0 hsum
  intro r dim C hC hsep hdim
  exact groundSpace_iSupIndep_of_wordTupleSpanTop C
    (wordTupleSpanTop_of_isNormal_of_sum_le C (fun k ↦ (hC k).2)
      (fun k ↦ (hC k).1) hsep hdim hN)

/-- Matching from a single open-chain vector of length at least `K(K-1)+1`.
The hypothesis only concerns individual local vectors, so no period needs
to divide the length. The result also applies to periodic trace states. -/
theorem exists_equiv_of_periodic_groundSpace_sum_eq [Fintype α]
    {m : ι → ℕ} {p : κ → ℕ}
    (hA : ∀ i, IsPeriodic (m i) (A i)) (hB : ∀ j, IsPeriodic (p j) (B j))
    (hN : periodicWordSpanBound K ≤ N)
    (hsepA : BlocksNotGaugePhaseEquiv A) (hsepB : BlocksNotGaugePhaseEquiv B)
    (hK : (∑ i, d i) + ∑ j, d' j ≤ K)
    {x : ι → NSiteSpace α N} {y : κ → NSiteSpace α N}
    (hx : ∀ i, x i ∈ groundSpace (A i) N) (hy : ∀ j, y j ∈ groundSpace (B j) N)
    (hx0 : ∀ i, x i ≠ 0) (hy0 : ∀ j, y j ≠ 0) (hsum : ∑ i, x i = ∑ j, y j) :
    ∃ e : ι ≃ κ, ∀ i, x i = y (e i) ∧ ∃ h : d i = d' (e i),
      GaugePhaseEquiv (cast (congrArg (fun n ↦ MPTensor α (Fin n)) h) (A i)) (B (e i)) := by
  refine match_of_class_independence A B (fun {_} X ↦ ∃ t, IsPeriodic t X) ?_
    (fun i ↦ ⟨_, hA i⟩) (fun j ↦ ⟨_, hB j⟩) hsepA hsepB hK hx hy hx0 hy0 hsum
  intro r dim C hC hsep hdim
  choose period hper using hC
  exact groundSpace_iSupIndep_of_isPeriodic C hper hsep
    ((periodicTupleSpanBound_le_of_isPeriodic hper hdim).trans hN)

end MPSTensor
