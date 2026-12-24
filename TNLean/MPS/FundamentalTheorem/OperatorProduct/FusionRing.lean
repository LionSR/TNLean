/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.OperatorProduct.MultiBlockFusion
public import TNLean.MPS.Operator.Fusion.MPOSymmetry
import QICLean.Spectral.Eigenvalue.NonzeroTraceEigenvalue

/-!
# Matrix product operator algebras: the structure constants are multiplicities

Let `(O_a)` be a finite family of admissible, pairwise gauge inequivalent matrix product operator
tensors whose periodic operators span an algebra with structure constants independent of the length,
`O_a O_b = ∑_c f_{ab}^c O_c` with complex `f_{ab}^c`. Then `f_{ab}^c` is a nonnegative integer,
the number of blocks of the stacked tensor `O_a · O_b` gauge related to `O_c`; the stacked tensor
has a reduction onto these blocks; and the integers are associative. The blocks may be periodic,
and two of them may differ by a phase.

arXiv:2203.12563, lines 361–362, and arXiv:1511.08090 start from integer structure constants, the
multiplicities of normal blocks.

An operator `O_a` of such an algebra has an inverse, relative to the unit, among all matrix product
operators exactly when its label is invertible in the fusion ring.

## Main results

* `MPOTensor.exists_isMPOFusionAlgebra_of_mpo_mul_mpo_eq_sum`;
* `MPOTensor.IsMPOFusionAlgebra.isInvertibleLabel_iff_exists_mpo_mul_mpo_eq`.
-/

@[expose] public section

open MPTensor MPSTensor

namespace MPOTensor

variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {χ : ι → ℕ} {O : ∀ a, MPOTensor d (χ a)}
  {f : ι → ι → ι → ℂ}

omit [DecidableEq ι] in
private theorem trace_evalWord_mulTensor_eq_sum {a b : ι} {f : ι → ℂ}
    (h : ∀ L, 0 < L → mpo (O a) L * mpo (O b) L = ∑ c, f c • mpo (O c) L)
    (w : List (Fin d × Fin d)) (hw : w ≠ []) :
    (Kraus.evalWord (mulTensor (O a) (O b)) w).trace =
      ∑ c, f c * (Kraus.evalWord (O c) w).trace := by
  simpa using (forall_sum_mpo_eq_iff (B := fun _ : Unit => mulTensor (O a) (O b)) (E := O)
    (c := f)).1 (fun L hL => by
      simpa only [mpo_mulTensor, Finset.univ_unique, Finset.sum_singleton] using h L hL) w hw

/-- In a matrix product operator fusion algebra with admissible blocks the stacked tensor
`O_a · O_b` has a reduction onto `N_{ab}^c` copies of each `O_c`. -/
theorem IsMPOFusionAlgebra.nonempty_multiBlockCompression {N : ι → ι → ι → ℕ}
    (h : IsMPOFusionAlgebra O N) (hO : ∀ a, IsAdmissible (O a)) (a b : ι) :
    Nonempty (MultiBlockCompression (mulTensor (O a) (O b)) Finset.univ
      fun x : Σ c, Fin (N a b c) => O x.1) := by
  refine (nonempty_multiBlockCompression_iff fun x _ => hO x.1).2 fun w hw => ?_
  rw [trace_evalWord_mulTensor_eq_sum (h a b) w hw, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun x _ => by
    change _ = ∑ _y : Fin (N a b x), (Kraus.evalWord (O x) w).trace
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Structure constants are multiplicities.** If the periodic operators of admissible, pairwise
gauge inequivalent tensors satisfy `O_a O_b = ∑_c f_{ab}^c O_c` at every positive length, with
complex `f` independent of the length, then `f` takes nonnegative integer values `N`, the stacked
tensor `O_a · O_b` has a reduction onto `N_{ab}^c` copies of each `O_c`, and
`∑_e N_{ab}^e N_{ec}^k = ∑_e N_{bc}^e N_{ae}^k`. -/
theorem exists_isMPOFusionAlgebra_of_mpo_mul_mpo_eq_sum (hO : ∀ a, IsAdmissible (O a))
    (hne : Pairwise fun a b => ¬ IsGaugeRelated (O a) (O b))
    (h : ∀ a b L, 0 < L → mpo (O a) L * mpo (O b) L = ∑ c, f a b c • mpo (O c) L) :
    ∃ N : ι → ι → ι → ℕ, (∀ a b c, f a b c = N a b c) ∧ IsMPOFusionAlgebra O N ∧
      (∀ a b, Nonempty (MultiBlockCompression (mulTensor (O a) (O b)) Finset.univ
        fun x : Σ c, Fin (N a b c) => O x.1)) ∧
      ∀ a b c k, ∑ e, N a b e * N e c k = ∑ e, N b c e * N a e k := by
  choose N hN using fun a b => exists_nat_eq_of_forall_trace_evalWord_eq_sum_mul _ hO hne _
    (trace_evalWord_mulTensor_eq_sum (h a b))
  have hfus : IsMPOFusionAlgebra O N := fun a b L hL => by simp only [h a b L hL, hN]
  refine ⟨N, hN, hfus, hfus.nonempty_multiBlockCompression hO, fun a b c k => ?_⟩
  have key := congrFun (eq_zero_of_forall_mpo_sum_eq_zero hO hne
    (c := fun k => ∑ e, (N a b e * N e c k : ℂ) - ∑ e, (N b c e * N a e k : ℂ))
    fun L hL => ?_) k
  · exact_mod_cast sub_eq_zero.1 key
  · have := Matrix.mul_assoc (mpo (O a) L) (mpo (O b) L) (mpo (O c) L)
    simp only [h _ _ L hL, hN, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      Finset.smul_sum, smul_smul] at this
    simp only [sub_smul, Finset.sum_smul, Finset.sum_sub_distrib, sub_eq_zero]
    rw [Finset.sum_comm, this, Finset.sum_comm]

section Inverse

variable {N : ι → ι → ι → ℕ} {e a : ι} {DM : ℕ} {M : MPOTensor d DM}

private theorem mpo_unit_mul (h : IsMPOFusionAlgebra O N) (he : IsFusionUnit N e) (b : ι) {L : ℕ}
    (hL : 0 < L) : mpo (O e) L * mpo (O b) L = mpo (O b) L := by
  simp [h e b L hL, he b _]

/-- **An invertible operator permutes the blocks of the algebra.** If some matrix product operator
`M`, of any bond dimension, inverts `O_a` relative to the unit `O_e` of a fusion algebra, then
every product `O_a O_b` is a single block, `∑_c N_{ab}^c = 1`. In particular an operator with
`O_a O_b = O_c + O_{c'} + …` for some `b` has no inverse that is a matrix product operator. -/
theorem IsMPOFusionAlgebra.sum_eq_one_of_mpo_mul_mpo_eq (h : IsMPOFusionAlgebra O N)
    (hO : ∀ a, IsAdmissible (O a)) (he : IsFusionUnit N e)
    (haM : ∀ L, 0 < L → mpo (O a) L * mpo M L = mpo (O e) L)
    (hMa : ∀ L, 0 < L → mpo M L * mpo (O a) L = mpo (O e) L) (b : ι) : ∑ c, N a b c = 1 := by
  have := card_eq_one_of_mpo_mul_mpo_eq (M := M) (N := O a) (hO b) (fun x => hO x.1)
    (h.nonempty_multiBlockCompression hO a b)
    (fun L hL => by rw [mpo_mulTensor, ← Matrix.mul_assoc, hMa L hL, mpo_unit_mul h he b hL])
    fun x L hL => by rw [← Matrix.mul_assoc, haM L hL, mpo_unit_mul h he x.1 hL]
  simpa only [Fintype.card_sigma, Fintype.card_fin] using this

/-- **Invertible labels and invertible operators.** In a fusion algebra of admissible, pairwise
gauge inequivalent blocks with unit `e`, the label `a` is invertible if and only if some matrix
product operator, of any bond dimension and not assumed to lie in the algebra, inverts `O_a`
relative to `O_e` at every positive length. -/
theorem IsMPOFusionAlgebra.isInvertibleLabel_iff_exists_mpo_mul_mpo_eq
    (h : IsMPOFusionAlgebra O N) (hO : ∀ a, IsAdmissible (O a))
    (hne : Pairwise fun a b => ¬ IsGaugeRelated (O a) (O b)) (he : IsFusionUnit N e) :
    IsInvertibleLabel N e a ↔ ∃ (DM : ℕ) (M : MPOTensor d DM), ∀ L, 0 < L →
      mpo (O a) L * mpo M L = mpo (O e) L ∧ mpo M L * mpo (O a) L = mpo (O e) L := by
  refine ⟨fun ⟨b, hb⟩ => ⟨_, O b, fun L hL => ?_⟩, fun ⟨DM, M, hM⟩ => ?_⟩
  · simp [h a b L hL, h b a L hL, hb _]
  have hu := fun b {L} (hL : 0 < L) => mpo_unit_mul h he b hL
  -- `O_a O_b = O_{σ b}`, and `σ` is injective because `O_a` is invertible
  have hσ : ∀ b, ∃ c, ∀ c', N a b c' = if c' = c then 1 else 0 := fun b => by
    have h1 := h.sum_eq_one_of_mpo_mul_mpo_eq hO he
      (fun L hL => (hM L hL).1) (fun L hL => (hM L hL).2) b
    obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1.trans_ne one_ne_zero)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)] at h1
    refine ⟨c, fun c' => ?_⟩
    split_ifs with hcc
    · subst hcc; omega
    · exact Finset.sum_eq_zero_iff.1 (by omega) c' (Finset.mem_erase.2 ⟨hcc, Finset.mem_univ _⟩)
  choose σ hσ using hσ
  have hmul : ∀ b L, 0 < L → mpo (O a) L * mpo (O b) L = mpo (O (σ b)) L := fun b L hL => by
    simp [h a b L hL, hσ]
  have hinj : Function.Injective σ := fun b b' hbb => by
    by_contra hb
    have := congrFun (eq_zero_of_forall_mpo_sum_eq_zero hO hne
      (c := fun c => (if c = b then 1 else 0) - if c = b' then 1 else 0) fun L hL => by
        simp only [sub_smul, ite_smul, one_smul, zero_smul, Finset.sum_sub_distrib,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [← hu b hL, ← hu b' hL, ← (hM L hL).2, Matrix.mul_assoc, Matrix.mul_assoc,
          hmul b L hL, hmul b' L hL, hbb, sub_self]) b
    simp [hb] at this
  obtain ⟨b, hb⟩ := Finite.surjective_of_injective hinj e
  refine ⟨b, fun c => ⟨by rw [hσ b c, hb], ?_⟩⟩
  have := congrFun (eq_zero_of_forall_mpo_sum_eq_zero hO hne
    (c := fun c => (N b a c : ℂ) - if c = e then 1 else 0) fun L hL => by
      simp only [sub_smul, ite_smul, one_smul, zero_smul, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [← h b a L hL, ← hu b hL, ← (hM L hL).2, Matrix.mul_assoc (mpo M L), hmul b L hL, hb,
        Matrix.mul_assoc, hu a hL, sub_self]) c
  exact_mod_cast sub_eq_zero.1 this

end Inverse

/-- The bond dimensions of an algebra of matrix product operators satisfy
`∑_c N_{ab}^c D_c ≤ D_a D_b`; the difference counts the zero blocks of the stacked tensor. -/
theorem sum_mul_bondDim_le {N : ι → ι → ι → ℕ} {a b : ι}
    (h : Nonempty (MultiBlockCompression (mulTensor (O a) (O b)) Finset.univ
      fun x : Σ c, Fin (N a b c) => O x.1)) :
    ∑ c, N a b c * χ c ≤ χ a * χ b := by
  have := h.some.dim_eq
  rw [Fintype.sum_sigma] at this
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
  omega

end MPOTensor
