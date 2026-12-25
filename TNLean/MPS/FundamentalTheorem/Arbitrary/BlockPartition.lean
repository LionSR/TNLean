/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Arbitrary.ArbitraryTensor
import TNLean.MPS.FundamentalTheorem.Compression.IrreducibleTensor
import TNLean.MPS.FundamentalTheorem.Arbitrary.Basic
import TNLean.MPS.FundamentalTheorem.Compression.MultiBlockTrace
import QICLean.Spectral.Eigenvalue.NonzeroTraceEigenvalue

/-!
# Distributing a family of blocks over several tensors

Two counting consequences of the fundamental theorem for arbitrary tensors.

* If the states of a finite family of tensors `B_j` add up to those of an admissible family
  `(E_u)`, the blocks `E_u` are distributed over the `B_j`: a map `π` assigns a `j` to every `u`,
  and each `B_j` has a reduction onto the blocks assigned to it.
* If the word traces of a tensor are a combination, with coefficients independent of the word, of
  those of pairwise gauge inequivalent admissible tensors, the coefficients are the numbers of
  times these tensors occur as blocks. In particular they are nonnegative integers.

Repetitions in the family `(E_u)` are allowed, no tensor is assumed normal, and nothing is blocked.

## Main results

* `MPSTensor.sum_trace_eq_iff_exists_partition`.
* `MPSTensor.surjective_of_exists_trace_ne_zero`.
* `MPSTensor.exists_nat_eq_of_forall_trace_evalWord_eq_sum_mul`.
* `MPSTensor.pairwise_not_isGaugeRelated_of_linearIndependent`.
-/

@[expose] public section

open MPTensor

namespace MPSTensor

variable {α : Type*} {κ : Type*} [Fintype κ] {DE : κ → ℕ} {E : ∀ u, MPTensor α (Fin (DE u))}

section Partition

variable {J : Type*} [Fintype J] [DecidableEq J] [DecidableEq κ] {DB : J → ℕ}
  {B : ∀ j, MPTensor α (Fin (DB j))}

/-- **Distribution of blocks.** The word traces of the tensors `B_j` add up to those of the
admissible family `(E_u)` if and only if the blocks `E_u` can be distributed over the `B_j` so that
each `B_j` has a reduction onto the blocks assigned to it. -/
theorem sum_trace_eq_iff_exists_partition [Finite α] (hE : ∀ u, IsAdmissible (E u)) :
    (∀ w : List α, w ≠ [] →
        ∑ j, (Kraus.evalWord (B j) w).trace = ∑ u, (Kraus.evalWord (E u) w).trace) ↔
      ∃ π : κ → J, ∀ j, Nonempty (MultiBlockCompression (B j) {u | π u = j} E) := by
  refine ⟨fun h => ?_, fun ⟨π, hπ⟩ w hw => ?_⟩
  · choose r D C hC hP using fun j => exists_isAdmissible_multiBlockCompression (B j)
    have htr : ∀ j, ∀ w : List α, w ≠ [] → (Kraus.evalWord (B j) w).trace =
        ∑ k, (Kraus.evalWord (C j k) w).trace := fun j => (hP j).some.trace_evalWord_eq_sum
    obtain ⟨τ, hτ⟩ := exists_equiv_isGaugeRelated_of_sum_trace_eq
      (A := E) (A' := fun x : Σ j, Fin (r j) => C x.1 x.2) hE (fun x => hC x.1 x.2) fun w hw => by
        rw [← h w hw, Fintype.sum_sigma]
        exact Finset.sum_congr rfl fun j _ => htr j w hw
    refine ⟨fun u => (τ u).1, fun j => (nonempty_multiBlockCompression_iff fun u _ => hE u).2
      fun w hw => ?_⟩
    rw [htr j w hw, Finset.sum_congr rfl fun u _ => (hτ u).trace_evalWord_eq w, Finset.sum_filter,
      Fintype.sum_equiv τ _
        (fun x => if x.1 = j then (Kraus.evalWord (C x.1 x.2) w).trace else 0) fun _ => rfl,
      Fintype.sum_sigma, Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp
  · rw [Finset.sum_congr rfl fun j _ => (hπ j).some.trace_evalWord_eq_sum w hw]
    exact Finset.sum_fiberwise _ π _

omit [Fintype J] in
/-- If every `B_j` has a nonzero word trace, every `B_j` receives a block. -/
theorem surjective_of_exists_trace_ne_zero {π : κ → J}
    (hπ : ∀ j, Nonempty (MultiBlockCompression (B j) {u | π u = j} E))
    (hB : ∀ j, ∃ w : List α, w ≠ [] ∧ (Kraus.evalWord (B j) w).trace ≠ 0) :
    Function.Surjective π := fun j => by
  obtain ⟨w, hw, h⟩ := hB j
  rw [(hπ j).some.trace_evalWord_eq_sum w hw] at h
  obtain ⟨u, hu, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨u, by simpa using hu⟩

end Partition

/-- **Coefficients are multiplicities.** If the word traces of `B` are the combination
`tr B^w = ∑_u c_u tr E_u^w` of those of pairwise gauge inequivalent admissible tensors, for every
nonempty word `w`, then every `c_u` is a nonnegative integer: the number of blocks of `B` that are
gauge related to `E_u`. -/
theorem exists_nat_eq_of_forall_trace_evalWord_eq_sum_mul [Finite α] {DB : ℕ}
    (B : MPTensor α (Fin DB)) (hE : ∀ u, IsAdmissible (E u))
    (hne : Pairwise fun u v => ¬ IsGaugeRelated (E u) (E v)) (c : κ → ℂ)
    (h : ∀ w : List α, w ≠ [] →
      (Kraus.evalWord B w).trace = ∑ u, c u * (Kraus.evalWord (E u) w).trace) (u : κ) :
    ∃ m : ℕ, c u = m := by
  classical
  obtain ⟨r, D, C, hC, ⟨P⟩⟩ := exists_isAdmissible_multiBlockCompression B
  let T : ∀ j : Fin r ⊕ κ, MPTensor α (Fin (Sum.elim D DE j)) := Sum.rec C E
  have key := sum_isGaugeRelated_eq_zero (E := T) (Sum.rec hC hE)
    (c := Sum.elim (fun _ => 1) fun v => -c v) (fun w hw => by
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, one_mul, neg_mul,
        Finset.sum_neg_distrib]
      exact add_neg_eq_zero.2 ((P.trace_evalWord_eq_sum w hw).symm.trans (h w hw))) (hE u)
  have hu : ∀ v, IsGaugeRelated (E v) (E u) ↔ v = u := fun v =>
    ⟨fun hv => by_contra fun hvu => hne hvu hv, fun hv => hv ▸ .refl _⟩
  refine ⟨Fintype.card {k // IsGaugeRelated (C k) (E u)}, ?_⟩
  rw [Finset.sum_filter, Fintype.sum_sum_type] at key
  simp only [T, hu, Sum.elim_inl, Sum.elim_inr, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at key
  rw [Fintype.card_subtype, Finset.card_filter]
  push_cast
  exact (add_neg_eq_zero.1 key).symm

omit [Fintype κ] in
/-- Tensors whose periodic vectors are linearly independent at one length are pairwise not gauge
related. -/
theorem pairwise_not_isGaugeRelated_of_linearIndependent {L : ℕ}
    (h : LinearIndependent ℂ fun u => fun σ : Fin L → α => mpv (E u) σ) :
    Pairwise fun u v => ¬ IsGaugeRelated (E u) (E v) := fun _ _ huv hg =>
  huv <| h.injective <| funext fun σ => hg.trace_evalWord_eq (List.ofFn σ)

end MPSTensor
