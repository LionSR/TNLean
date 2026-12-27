/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.MarkedLayers
import QICLean.Kraus.NormalCommutant

/-!
# Two marks suffice when the middle physical legs have full support

The ordinary site in the three-site table tests all products of two letters on
either layer. Recovering their relations only needs independence of the middle
leg on the other layer. The two-site end equations imply this independence.
-/

@[expose] public section

noncomputable section

open MPTensor MPSTensor Matrix
open scoped Matrix Kronecker ComplexOrder

namespace MPOTensor

variable {d D E D' E' : ℕ} {A : MPOTensor d D} {B : MPOTensor d E}
  {A' : MPOTensor d D'} {B' : MPOTensor d E'}

private abbrev Pair (d : ℕ) := Fin d × Fin d

/-- The matrices on the second physical leg are independent when the first
physical leg and both bond legs are available together. -/
def FullInput (A : MPOTensor d D) : Prop :=
  ∀ c : Fin d → ℂ, (∀ i, ∑ a, c a • A (i, a) = 0) → ∀ a, c a = 0

private theorem full_output [NeZero d] [NeZero D]
    {X : Matrix (Fin D) (Fin D) ℂ} (hX : X.PosDef)
    (h : ∀ p q, gramEnd A p (gramEnd A q X) = if q.1 = q.2 then gramEnd A p X else 0)
    (hf : ∑ i, gramEnd A (i, i) X = (d : ℂ) • X) :
    FullInput (A ∘ Prod.swap) := by
  intro c hc a
  by_contra ha
  apply hX.isUnit.ne_zero
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  refine (smul_eq_zero.mp (show (d : ℂ) • X = 0 from ?_)).resolve_left hd
  rw [← hf]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hz : ∑ b, c b • gramEnd A (b, a) X = 0 := by
    simp only [gramEnd_apply, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    simpa only [Function.comp_apply, Prod.swap_prod_mk, Matrix.sum_mul,
      Matrix.smul_mul, Matrix.zero_mul] using
      congrArg (fun M => M * X * (A (a, j))ᴴ) (hc j)
  apply (smul_eq_zero.mp (show c a • gramEnd A (i,i) X = 0 from ?_)).resolve_left ha
  simpa [map_sum, h, smul_ite] using congrArg (gramEnd A (i,i)) hz

/-- Inamura's two-site tests exclude every missing input or output direction. -/
theorem HasTopologicalEnds.full_support [NeZero d] [NeZero D]
    {X Y : Matrix (Fin D) (Fin D) ℂ} (h : HasTopologicalEnds A X Y) :
    FullInput A ∧ FullInput (A ∘ Prod.swap) := by
  have hf := h.fixed
  obtain ⟨hx, hy, h₁, h₂, _⟩ := h
  refine ⟨?_, full_output hx h₁ (by rw [sum_gramEnd, hf.fixedX])⟩
  have ho := full_output hy h₂ (by rw [sum_gramEnd_daggerTensor, hf.fixedY])
  intro c hc a
  have he (i) : ∑ b, star (c b) • (daggerTensor A ∘ Prod.swap) (i, b) = 0 := by
    change ∑ b, star (c b) • (A (i,b))ᴴ = 0
    simpa only [conjTranspose_sum, conjTranspose_smul, conjTranspose_zero] using
      congrArg Matrix.conjTranspose (hc i)
  simpa using ho (fun b => star (c b)) he a

private def rowTest (A : MPOTensor d D) (B : MPOTensor d E)
    (M : Matrix (Fin D) (Fin D) ℂ) (i j : Fin d) (r s : Pair d) : ℂ :=
  ∑ a, (M * A (i,a)).trace * (B r * B s * B (j,a)).trace

private theorem pairTrace_separates (hB : Kraus.IsInjective B)
    {N : Matrix (Fin E) (Fin E) ℂ}
    (h : ∀ r s, (B r * B s * N).trace = 0) : N = 0 := by
  obtain ⟨c, hc⟩ := hB.exists_decomposition 1
  apply hB.eq_zero_of_forall_trace_mul_eq_zero
  intro r
  rw [trace_mul_comm, ← Matrix.mul_one (B r), hc, Matrix.mul_sum _ _ (B r),
    Matrix.sum_mul, trace_sum]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, trace_smul, h, smul_zero]

private theorem rowTest_separates (hA : Kraus.IsInjective A) (hB : Kraus.IsInjective B)
    (hs : FullInput B) {M : Matrix (Fin D) (Fin D) ℂ}
    (h : ∀ i j r s, rowTest A B M i j r s = 0) : M = 0 := by
  apply hA.eq_zero_of_forall_trace_mul_eq_zero
  rintro ⟨i,a⟩
  refine hs (fun t => (M * A (i,t)).trace) (fun j => ?_) a
  refine pairTrace_separates hB fun r s => ?_
  simp only [Matrix.mul_sum, trace_sum, Matrix.mul_smul, trace_smul, smul_eq_mul]
  exact h i j r s

private theorem probe_eq (p q r s : Pair d) (i j : Fin d) :
    interventionTable A B [(i,j)] (q,s) (p,r) =
      rowTest A (B ∘ Prod.swap) (A p * A q) i j r.swap s.swap := by
  rw [interventionTable, separatedTable_apply, Kraus.evalWord_nil, Matrix.mul_one,
    Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one, mulTensor_apply]
  simp only [MPSTensor.tensorProduct, Matrix.reindex_apply]
  rw [Matrix.submatrix_mul_equiv _ _ _ finProdFinEquiv.symm _,
    Matrix.submatrix_mul_equiv _ _ _ finProdFinEquiv.symm _, Matrix.trace_submatrix_equiv,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
  simp only [← Matrix.mul_kronecker_mul, trace_kronecker, rowTest, Function.comp_apply,
    Prod.swap_swap]
  exact Finset.sum_congr rfl fun a _ =>
    congrArg₂ (· * ·) (trace_mul_cycle _ _ _) (trace_mul_cycle _ _ _)

private def combo (A : MPOTensor d D) (x : Pair d → ℂ) := ∑ p, x p • A p

private theorem rowTest_combo (x y : Pair d → ℂ) (i j : Fin d) (r s : Pair d) :
    rowTest A B (combo A x * combo A y) i j r s =
      ∑ p, ∑ q, x p * (y q * rowTest A B (A p * A q) i j r s) := by
  simp only [combo, Matrix.smul_mul, Matrix.mul_smul,
    rowTest, trace_sum, trace_smul, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun p q => ∑ a,
    x p * (y q * ((A p * (A q * A (i,a))).trace * (B r * (B s * B (j,a))).trace)))]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

private def TestsAgree (A : MPOTensor d D) (B : MPOTensor d E)
    (A' : MPOTensor d D') (B' : MPOTensor d E') : Prop :=
  ∀ p q i j r s, rowTest A B (A p * A q) i j r s = rowTest A' B' (A' p * A' q) i j r s

private theorem TestsAgree.exchange (h : TestsAgree A B A' B') :
    TestsAgree B A B' A' := by
  intro r s j i p q
  simpa only [rowTest, mul_comm] using h p q i j r s

private theorem TestsAgree.relations (h : TestsAgree A B A' B')
    (hA' : Kraus.IsInjective A') (hB' : Kraus.IsInjective B') (hs : FullInput B')
    {x y z w : Pair d → ℂ} (he : combo A x * combo A y = combo A z * combo A w) :
    combo A' x * combo A' y = combo A' z * combo A' w := by
  apply sub_eq_zero.mp
  refine rowTest_separates hA' hB' hs fun i j r s => ?_
  have hc (u v : Pair d → ℂ) : rowTest A' B' (combo A' u * combo A' v) i j r s =
      rowTest A B (combo A u * combo A v) i j r s := by
    rw [rowTest_combo, rowTest_combo]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
      rw [h p q i j r s]
  have h0 := (hc x y).trans ((congrArg (fun M => rowTest A B M i j r s) he).trans
    (hc z w).symm)
  simpa only [rowTest, Matrix.sub_mul, trace_sub, sub_mul, Finset.sum_sub_distrib] using
    sub_eq_zero.mpr h0

private theorem combo_unit (A : MPOTensor d D) (p : Pair d) :
    combo A (Pi.single p 1) = A p := by
  simp [combo, Pi.single_apply, ite_smul]

private theorem TestsAgree.multiplier (h : TestsAgree A B A' B')
    (hA : Kraus.IsInjective A) (hA' : Kraus.IsInjective A') (hB' : Kraus.IsInjective B')
    (hs : FullInput B') :
    ∃ a : ℂ, ∀ (p q : Pair d) (x : Pair d → ℂ), A p * A q = combo A x →
      A' p * A' q = a • combo A' x := by
  obtain ⟨u, hu⟩ := hA.exists_decomposition 1
  change 1 = combo A u at hu
  have hm (i : Pair d) : combo A' u * A' i = A' i * combo A' u := by
    rw [← combo_unit A' i]
    apply h.relations hA' hB' hs
    rw [← hu, Matrix.one_mul, Matrix.mul_one]
  obtain ⟨a, ha⟩ := hA'.isNormal.eq_smul_one_of_commute hm
  refine ⟨a, fun p q x hx => ?_⟩
  rw [← combo_unit A' p, ← combo_unit A' q, ← Matrix.one_mul (combo A' x),
    ← Matrix.smul_mul, ← ha]
  apply h.relations hA' hB' hs
  rw [combo_unit, combo_unit, ← hu, Matrix.one_mul, hx]

private theorem TestsAgree.triples (h : TestsAgree A B A' B')
    (hA : Kraus.IsInjective A) (hB : Kraus.IsInjective B)
    (hA' : Kraus.IsInjective A') (hB' : Kraus.IsInjective B')
    (ha : FullInput A') (hb : FullInput B')
    (hp : ∀ p q r s, (A p * A q).trace * (B r * B s).trace =
      (A' p * A' q).trace * (B' r * B' s).trace) :
    ∃ c : ℂ, ∀ p q t r s u, (A' p * A' q * A' t).trace * (B' r * B' s * B' u).trace =
      c * ((A p * A q * A t).trace * (B r * B s * B u).trace) := by
  obtain ⟨a, hx⟩ := h.multiplier hA hA' hB' hb
  obtain ⟨b, hy⟩ := h.exchange.multiplier hB hB' hA' ha
  refine ⟨a * b, fun p q t r s u => ?_⟩
  obtain ⟨x, he⟩ := hA.exists_decomposition (A p * A q)
  obtain ⟨y, hf⟩ := hB.exists_decomposition (B r * B s)
  rw [hx p q x he, hy r s y hf, he, hf, Matrix.smul_mul, Matrix.smul_mul, trace_smul,
    trace_smul, smul_eq_mul, smul_eq_mul, mul_mul_mul_comm a _ b]
  congr 1
  simp only [combo, Matrix.smul_mul, trace_sum, trace_smul, smul_eq_mul,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_mul_mul_comm, mul_mul_mul_comm (x _) ((A _ * A _).trace), hp]

private theorem TestsAgree.exact [NeZero D'] (h : TestsAgree A B A' B')
    (hA : Kraus.IsInjective A) (hB : Kraus.IsInjective B)
    (hA' : Kraus.IsInjective A') (hB' : Kraus.IsInjective B')
    (ha : FullInput A') (hb : FullInput B')
    (hp : ∀ p q r s, (A p * A q).trace * (B r * B s).trace =
      (A' p * A' q).trace * (B' r * B' s).trace) :
    ∀ p q t r s u, (A p * A q * A t).trace * (B r * B s * B u).trace =
      (A' p * A' q * A' t).trace * (B' r * B' s * B' u).trace := by
  obtain ⟨c, hc⟩ := h.triples hA hB hA' hB' ha hb hp
  suffices c = 1 by simpa only [this, one_mul, eq_comm] using hc
  by_contra hn
  have hz (p q : Pair d) : A' p * A' q = 0 := by
    refine rowTest_separates hA' hB' hb fun i j r s => ?_
    have he := h p q i j r s
    have ht : rowTest A' B' (A' p * A' q) i j r s =
        c * rowTest A B (A p * A q) i j r s := by
      simp only [rowTest, Finset.mul_sum, hc]
    rw [he] at ht
    exact by_contra fun hh => hn (mul_right_cancel₀ hh (ht.symm.trans (one_mul _).symm))
  obtain ⟨x, hx⟩ := hA'.exists_decomposition 1
  apply one_ne_zero (α := Matrix (Fin D') (Fin D') ℂ)
  rw [← Matrix.one_mul (1 : Matrix (Fin D') (Fin D') ℂ), hx]
  simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, hz,
    smul_zero, Finset.sum_const_zero]

private theorem pair_eq (p q r s : Pair d) :
    interventionTable A B [] (p,r) (q,s) =
      (A p * A q).trace * (B r * B s).trace := by
  rw [interventionTable, separatedTable_apply, Kraus.evalWord_nil, Matrix.mul_one, Matrix.mul_one]
  simp only [MPSTensor.tensorProduct, Matrix.reindex_apply]
  rw [Matrix.submatrix_mul_equiv _ _ _ finProdFinEquiv.symm _, Matrix.trace_submatrix_equiv,
    ← Matrix.mul_kronecker_mul, trace_kronecker]

private theorem full_three [NeZero D'] (hA : Kraus.IsInjective A)
    (hB : Kraus.IsInjective B) (hA' : Kraus.IsInjective A') (hB' : Kraus.IsInjective B')
    (ha : FullInput A') (hb : FullInput (B' ∘ Prod.swap))
    (hp : interventionTable A B [] = interventionTable A' B' [])
    (ht : ∀ p, interventionTable A B [p] = interventionTable A' B' [p]) :
    fullTable A B 3 = fullTable A' B' 3 := by
  have h : TestsAgree A (B ∘ Prod.swap) A' (B' ∘ Prod.swap) := by
    intro p q i j r s
    have he := congrArg (fun M => M (q,s.swap) (p,r.swap)) (ht (i,j))
    simpa only [probe_eq, Prod.swap_swap] using he
  have hi {N : ℕ} {C : MPOTensor d N} (hc : Kraus.IsInjective C) :
      Kraus.IsInjective (C ∘ Prod.swap) := by
    have hs : Function.Surjective (@Prod.swap (Fin d) (Fin d)) :=
      (Equiv.prodComm (Fin d) (Fin d)).surjective
    rwa [Kraus.IsInjective, hs.range_comp]
  have he := h.exact hA (hi hB) hA' (hi hB') ha hb (fun p q r s => by
    simpa only [pair_eq, Function.comp_apply] using
      congrArg (fun M => M (p,r.swap) (q,s.swap)) hp)
  ext x y
  simpa [fullTable, mpv, coeff, Matrix.mul_assoc, List.ofFn_succ] using
    he (x 0) (x 1) (x 2) (y 0).swap (y 1).swap (y 2).swap

/-- Two marks on short rings determine every physical insertion as soon as the
two middle physical legs of one realization have full support. In particular
this holds under the two-site end equations by `HasTopologicalEnds.full_support`. -/
theorem two_marks_iff_all_insertions [NeZero D] [NeZero E] [NeZero D']
    (hA : Kraus.IsInjective A) (hB : Kraus.IsInjective B)
    (hA' : Kraus.IsInjective A') (hB' : Kraus.IsInjective B')
    (ha : FullInput A') (hb : FullInput (B' ∘ Prod.swap)) :
    (interventionTable A B [] = interventionTable A' B' [] ∧
      ∀ p, interventionTable A B [p] = interventionTable A' B' [p]) ↔
      ∀ n, 0 < n → ∀ H : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ,
        mpo A n * H * mpo B n = mpo A' n * H * mpo B' n := by
  rw [← full_tables_iff_all_insertions hA hB hA' hB']
  constructor
  · rintro ⟨hp, ht⟩
    refine ⟨?_, full_three hA hB hA' hB' ha hb hp ht⟩
    ext x y
    simpa [fullTable, mpv, coeff, List.ofFn_succ, pair_eq] using
      congrArg (fun M => M (x 0,y 0) (x 1,y 1)) hp
  rintro ⟨hp, ht⟩
  constructor
  · ext ⟨p,r⟩ ⟨q,s⟩
    simpa [pair_eq, fullTable, mpv, coeff] using
      congrArg (fun M => M ![p,q] ![r,s]) hp
  rintro ⟨i,j⟩
  ext ⟨q,s⟩ ⟨p,r⟩
  rw [probe_eq, probe_eq]
  refine Finset.sum_congr rfl fun a _ => ?_
  simpa [fullTable, mpv, coeff, Matrix.mul_assoc] using
    congrArg (fun M => M ![p,q,(i,a)] ![r,s,(a,j)]) ht

private def responses (A : MPOTensor d D) :
    Matrix (Pair d × Pair d × Fin d) (Fin d) ℂ :=
  fun ⟨p,q,i⟩ a => (A p * A q * A (i,a)).trace

private theorem responses_rank (hA : Kraus.IsInjective A) :
    (responses A).rank = d ↔ FullInput A := by
  have heq := linearIndependent_iff_card_eq_finrank_span (R := ℂ) (b := (responses A).col)
  rw [Fintype.card_fin, Set.finrank, finrank_span_range_col] at heq
  rw [eq_comm, ← heq, ← Matrix.mulVec_injective_iff,
    ← Matrix.coe_mulVecLin, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  have he (c : Fin d → ℂ) (p q : Pair d) (i : Fin d) :
      (responses A).mulVecLin c (p,q,i) =
        (A p * A q * ∑ a, c a • A (i,a)).trace := by
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, responses, Matrix.mul_sum,
      Matrix.mul_smul, trace_sum, trace_smul, smul_eq_mul, mul_comm]
  constructor
  · intro h c hc a
    have hz : c = 0 := h c (by
      funext ⟨p,q,i⟩
      rw [he, hc, Matrix.mul_zero, trace_zero]
      rfl)
    rw [hz]
    rfl
  · intro h c hc
    funext a
    refine h c (fun i => pairTrace_separates hA fun p q => ?_) a
    rw [← he, hc]
    rfl

/-- Reshape the three-site data along the layer partition. All entries
are two-mark amplitudes with an ordinary site between the marks. -/
def layerPartition (T : List (Fin d × Fin d) → Matrix (ProbeIndex d) (ProbeIndex d) ℂ) :
    Matrix ((Fin d × Fin d) × (Fin d × Fin d) × Fin d)
      ((Fin d × Fin d) × (Fin d × Fin d) × Fin d) ℂ :=
  fun ⟨p,q,i⟩ ⟨r,s,j⟩ => T [(i,j)] (q,s.swap) (p,r.swap)

/-- Full support on the two middle legs can itself be read from the
physical data. It means that the layer partition has rank exactly `d`. -/
theorem layerPartition_rank_iff (hA : Kraus.IsInjective A) (hB : Kraus.IsInjective B) :
    (layerPartition (interventionTable A B)).rank = d ↔
      FullInput A ∧ FullInput (B ∘ Prod.swap) := by
  have hswap : Function.Surjective (@Prod.swap (Fin d) (Fin d)) :=
    (Equiv.prodComm (Fin d) (Fin d)).surjective
  have hs : Kraus.IsInjective (B ∘ Prod.swap) := by
    rwa [Kraus.IsInjective, hswap.range_comp]
  have he : layerPartition (interventionTable A B) =
      responses A * (responses (B ∘ Prod.swap))ᵀ := by
    ext ⟨p,q,i⟩ ⟨r,s,j⟩
    simp only [layerPartition, probe_eq, Prod.swap_swap, rowTest, Matrix.mul_apply,
      transpose_apply, responses]
  rw [he, ← responses_rank hA, ← responses_rank hs]
  have hl := rank_mul_le_left (responses A) (responses (B ∘ Prod.swap))ᵀ
  have hr := rank_mul_le_right (responses A) (responses (B ∘ Prod.swap))ᵀ
  have hg := rank_mul_ge (responses A) (responses (B ∘ Prod.swap))ᵀ
  rw [rank_transpose] at hr
  rw [rank_transpose, Fintype.card_fin] at hg
  have h₁ := (responses A).rank_le_card_width
  have h₂ := (responses (B ∘ Prod.swap)).rank_le_card_width
  rw [Fintype.card_fin] at h₁ h₂
  lia

end MPOTensor
