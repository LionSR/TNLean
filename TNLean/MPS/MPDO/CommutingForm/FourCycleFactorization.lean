/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.Gauge.WordTupleGauge
import TNLean.MPS.Tensor.Gauge.JointOneSiteSpan
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Tensors whose four-letter closures factor over the edges of a ring

Let `A s` be finitely many tensors over one alphabet whose letters jointly span the product of
the matrix algebras, and let `W a b` be a weight on ordered pairs of letters. Suppose that, with
nonzero coefficients `n s`,
`∑ s, n s * tr (A s a * A s b * A s c * A s d) = W a b * W b c * W c d * W d a`.
If `W` has the splitting property of a neighbouring operator — every letter carries a sector label,
`W a b` depends on `a` only through its label and its right half and on `b` only through its label
and its left half, and two letters with the same label can exchange halves — then:

* `MPOTensor.FourCycle.not_active_of_ne`: letters of different tensors have disjoint labels;
* `MPOTensor.FourCycle.exists_edge_factorization`: every letter has rank at most one,
  `A s a = L s a * (R s a)ᵀ`, and `R s a ⬝ᵥ L s b = t s k h * W a b` for letters with labels
  `k` and `h`.

Closing the second and fourth sites on matrix units turns the identity into a product of two
functions of the remaining letters; exchanging halves then separates the variables. Four sites
suffice, and no positivity is used.

The splitting property holds for the cyclic edge weights of a positive commuting bond, by the
decomposition of arXiv:1606.00608, Appendix C.2, equation `sigmaNK2`, lines 1581--1605. The
results are applied there to the GSNNCH form of Definition 4.8, lines 838--850.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace MPOTensor.FourCycle

variable {β κ : Type*} [Fintype β] {g : ℕ} {D : Fin g → ℕ}

/-- A weight on ordered pairs of letters with a partial sector label. Letters without a label have
weight zero with every letter. For two letters with the same label, `mix a a'` has the right half
of `a` and the left half of `a'`: as a first argument of `W` it is equivalent to `a`, and as a
second argument to `a'`.

Abstracts the edge factors in arXiv:1606.00608, Appendix C.2, equation `sigmaNK2`,
lines 1581--1605. -/
structure EdgeSplitting (β κ : Type*) where
  /-- The weight of an ordered pair of letters. -/
  W : β → β → ℂ
  /-- The sector label of a letter, if it has one. -/
  lab : β → Option κ
  /-- The letter with the right half of the first letter and the left half of the second. -/
  mix : β → β → β
  /-- An unlabelled first letter has weight zero. -/
  left_none : ∀ a b, lab a = none → W a b = 0
  /-- An unlabelled second letter has weight zero. -/
  right_none : ∀ a b, lab b = none → W a b = 0
  /-- Exchanging halves inside a sector keeps the label. -/
  lab_mix : ∀ a a', lab a = lab a' → lab (mix a a') = lab a
  /-- As a first argument the mixed letter is equivalent to the first letter. -/
  mix_left : ∀ a a' b, lab a = lab a' → W (mix a a') b = W a b
  /-- As a second argument the mixed letter is equivalent to the second letter. -/
  mix_right : ∀ a a' b, lab a = lab a' → W b (mix a a') = W b a'

/-- The four-letter closures of the tensors `A s`, summed with the coefficients `n s`, are the
products of the weights over the four edges of the ring. -/
def EdgeSplitting.Closes (E : EdgeSplitting β κ) (n : Fin g → ℂ)
    (A : (s : Fin g) → MPTensor β (Fin (D s))) : Prop :=
  ∀ a b c d : β, ∑ s, n s * Matrix.trace (A s a * A s b * A s c * A s d) =
    E.W a b * E.W b c * E.W c d * E.W d a

/-- Tensors with joint one-letter span: every tuple of matrices is a common linear combination of
the letters. -/
theorem _root_.MPSTensor.WordTupleSpanTop.exists_sum_smul_eq
    {A : (s : Fin g) → MPTensor β (Fin (D s))} (h : MPSTensor.WordTupleSpanTop A 1)
    (X : (s : Fin g) → Matrix (Fin (D s)) (Fin (D s)) ℂ) :
    ∃ x : β → ℂ, ∀ s, ∑ b, x b • A s b = X s := by
  have hX : X ∈ Submodule.span ℂ (Set.range fun i s ↦ A s i) := by
    rw [(MPSTensor.wordTupleSpanTop_one_iff A).mp h]
    exact Submodule.mem_top
  obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hX
  exact ⟨x, fun s ↦ by rw [← hx, Finset.sum_apply]; rfl⟩

variable (E : EdgeSplitting β κ) {n : Fin g → ℂ} {A : (s : Fin g) → MPTensor β (Fin (D s))}

/-- The weight of the two edges `a, c` and `c, b`, summed over the middle letter with the
coefficients `x`. -/
noncomputable def bridge (x : β → ℂ) (a b : β) : ℂ := ∑ c, x c * (E.W a c * E.W c b)

theorem bridge_none_left (x : β → ℂ) {a b : β} (h : E.lab a = none) : bridge E x a b = 0 := by
  simp [bridge, E.left_none _ _ h]

theorem bridge_mix (x : β → ℂ) {a a' b b' : β} (ha : E.lab a = E.lab a')
    (hb : E.lab b = E.lab b') : bridge E x (E.mix a a') (E.mix b' b) = bridge E x a b := by
  simp [bridge, E.mix_left _ _ _ ha, E.mix_right _ _ _ hb.symm]

private theorem trace_expand {m : ℕ} (P Q : Matrix (Fin m) (Fin m) ℂ)
    (F : β → Matrix (Fin m) (Fin m) ℂ)
    (x y : β → ℂ) :
    Matrix.trace (P * (∑ c, x c • F c) * Q * (∑ c, y c • F c)) =
      ∑ c, ∑ c', x c * y c' * Matrix.trace (P * F c * Q * F c') := by
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun c' _ ↦ by ring

/-- Closing the second and fourth sites leaves a product of two bridges. -/
theorem sum_trace_bridge (hE : E.Closes n A) (x y : β → ℂ) (a b : β) :
    ∑ s, n s * Matrix.trace (A s a * (∑ c, x c • A s c) * A s b * (∑ c, y c • A s c)) =
      bridge E x a b * bridge E y b a := by
  calc
    _ = ∑ c, ∑ c', x c * y c' * ∑ s, n s * Matrix.trace (A s a * A s c * A s b * A s c') := by
      rw [Finset.sum_congr rfl fun s _ ↦ by rw [trace_expand (A s a) (A s b) (A s) x y]]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c' _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    _ = _ := by
      simp only [hE _ _ _ _, bridge, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun c' _ ↦ by ring

private theorem trace_single_single {m : ℕ} (P Q : Matrix (Fin m) (Fin m) ℂ) (p q r s : Fin m) :
    Matrix.trace (P * Matrix.single p q 1 * Q * Matrix.single r s 1) = P s p * Q q r := by
  rw [Matrix.trace_mul_single]
  simp [Matrix.mul_apply, Matrix.single_apply, Finset.sum_ite_eq, ite_and]

/-- Closing the second and fourth sites on matrix units: products of entries of two letters of one
tensor are products of two bridges, and bridges belonging to different tensors multiply to zero. -/
theorem exists_bridge_entries (hE : E.Closes n A) (hA : MPSTensor.WordTupleSpanTop A 1) :
    ∃ u : (s : Fin g) → Fin (D s) → Fin (D s) → β → ℂ,
      (∀ s p q p' q' a b, n s * (A s a p q * A s b p' q') =
        bridge E (u s q p') a b * bridge E (u s q' p) b a) ∧
      ∀ s t, s ≠ t → ∀ p q p' q' a b,
        bridge E (u s p q) a b * bridge E (u t p' q') b a = 0 := by
  classical
  choose u hu using fun (s : Fin g) (p q : Fin (D s)) ↦
    hA.exists_sum_smul_eq (Pi.single s (Matrix.single p q 1))
  refine ⟨u, fun s p q p' q' a b ↦ ?_, fun s t hst p q p' q' a b ↦ ?_⟩
  · rw [← sum_trace_bridge E hE]
    simp only [hu]
    rw [Finset.sum_eq_single s (fun t _ hts ↦ by simp [Pi.single_eq_of_ne hts]) (by simp),
      Pi.single_eq_same, Pi.single_eq_same, trace_single_single]
  · rw [← sum_trace_bridge E hE]
    simp only [hu]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hr : r = s
    · subst hr
      simp [Pi.single_eq_of_ne hst]
    · simp [Pi.single_eq_of_ne hr]

omit [Fintype β] in
/-- An unlabelled letter is zero in every tensor. -/
theorem eq_zero_of_lab_none [Finite β] (hn : ∀ s, n s ≠ 0) (hE : E.Closes n A)
    (hA : MPSTensor.WordTupleSpanTop A 1)
    (s : Fin g) {a : β} (ha : E.lab a = none) : A s a = 0 := by
  have := Fintype.ofFinite β
  obtain ⟨u, hu, -⟩ := exists_bridge_entries E hE hA
  ext p q
  have h := hu s p q p q a a
  rw [bridge_none_left E _ ha, zero_mul] at h
  exact mul_self_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (hn s))

/-- The label `k` is active in the tensor `A s` if some letter with this label is nonzero. -/
def Active (A : (s : Fin g) → MPTensor β (Fin (D s))) (s : Fin g) (k : κ) : Prop :=
  ∃ a, E.lab a = some k ∧ A s a ≠ 0

omit [Fintype β] in
private theorem exists_entry_ne_zero {m : ℕ} {P : Matrix (Fin m) (Fin m) ℂ} (h : P ≠ 0) :
    ∃ p q, P p q ≠ 0 := by
  by_contra! hc
  exact h (Matrix.ext hc)

omit [Fintype β] in
/-- No label is active in two different tensors. -/
theorem not_active_of_ne [Finite β] (hn : ∀ s, n s ≠ 0) (hE : E.Closes n A)
    (hA : MPSTensor.WordTupleSpanTop A 1)
    {s t : Fin g} (hst : s ≠ t) {k : κ} (hs : Active E A s k) : ¬ Active E A t k := by
  have := Fintype.ofFinite β
  rintro ⟨b, hb, hbne⟩
  obtain ⟨a, ha, hane⟩ := hs
  obtain ⟨u, hu, hcross⟩ := exists_bridge_entries E hE hA
  obtain ⟨p, q, hpq⟩ := exists_entry_ne_zero hane
  obtain ⟨p', q', hpq'⟩ := exists_entry_ne_zero hbne
  have hab : E.lab a = E.lab b := ha.trans hb.symm
  have h1 : bridge E (u s q p) a a ≠ 0 := fun h0 ↦
    mul_ne_zero (hn s) (mul_ne_zero hpq hpq) (by rw [hu s p q p q a a, h0, zero_mul])
  have h2 : bridge E (u t q' p') b b ≠ 0 := fun h0 ↦
    mul_ne_zero (hn t) (mul_ne_zero hpq' hpq') (by rw [hu t p' q' p' q' b b, h0, zero_mul])
  have h := hcross s t hst q p q' p' (E.mix a b) (E.mix b a)
  rw [bridge_mix E _ hab hab, bridge_mix E _ hab.symm hab.symm] at h
  exact mul_ne_zero h1 h2 h

omit [Fintype β] in
/-- The letters with a given label have rank at most one, with row and column vectors that depend
only on the corresponding halves of the letter. -/
theorem exists_vecMulVec [Finite β] (hn : ∀ s, n s ≠ 0) (hE : E.Closes n A)
    (hA : MPSTensor.WordTupleSpanTop A 1)
    (s : Fin g) (k : κ) :
    ∃ L R : β → Fin (D s) → ℂ,
      (∀ a, E.lab a = some k → A s a = Matrix.vecMulVec (L a) (R a)) ∧
      (∀ a a', E.lab a = some k → E.lab a' = some k →
        L (E.mix a a') = L a' ∧ R (E.mix a a') = R a) ∧
      (¬ Active E A s k → L = 0 ∧ R = 0) := by
  have := Fintype.ofFinite β
  by_cases hact : Active E A s k
  · obtain ⟨b, hb, hbne⟩ := hact
    obtain ⟨u, hu, -⟩ := exists_bridge_entries E hE hA
    obtain ⟨p₀, q₀, h₀⟩ := exists_entry_ne_zero hbne
    refine ⟨fun a p ↦ bridge E (u s q₀ p) b a / (n s * A s b p₀ q₀),
      fun a q ↦ bridge E (u s q p₀) a b, fun a _ ↦ ?_, fun a a' ha ha' ↦ ?_,
      fun h ↦ (h ⟨b, hb, hbne⟩).elim⟩
    · ext p q
      rw [Matrix.vecMulVec_apply, div_mul_eq_mul_div,
        eq_div_iff (mul_ne_zero (hn s) h₀), mul_comm (bridge E _ b a), ← hu]
      ring
    · constructor
      · funext p
        simp only [bridge, E.mix_right _ _ _ (ha.trans ha'.symm)]
      · funext q
        simp only [bridge, E.mix_left _ _ _ (ha.trans ha'.symm)]
  · refine ⟨0, 0, fun a ha ↦ ?_, fun a a' _ _ ↦ ⟨rfl, rfl⟩, fun _ ↦ ⟨rfl, rfl⟩⟩
    by_contra hne
    exact hact ⟨a, ha, fun h ↦ hne (by simp [h])⟩

private theorem trace_outer {m : ℕ} (P Q : Matrix (Fin m) (Fin m) ℂ)
    (F : β → Matrix (Fin m) (Fin m) ℂ)
    (x y : β → ℂ) :
    Matrix.trace ((∑ c, x c • F c) * P * Q * (∑ c, y c • F c)) =
      ∑ c, ∑ c', x c * y c' * Matrix.trace (F c * P * Q * F c') := by
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun c' _ ↦ by ring

omit [Fintype β] in
/-- An entry of a product of two letters is the weight of their common edge times a function of the
two outer halves. -/
theorem exists_mul_entry [Finite β] (hE : E.Closes n A)
    (hA : MPSTensor.WordTupleSpanTop A 1) (s : Fin g) (p q : Fin (D s)) :
    ∃ J : β → β → ℂ,
      (∀ a b, n s * (A s a * A s b) p q = E.W a b * J a b) ∧
      ∀ a a' b b', E.lab a = E.lab a' → E.lab b = E.lab b' →
        J (E.mix a a') (E.mix b' b) = J a' b' := by
  have := Fintype.ofFinite β
  classical
  obtain ⟨x, hx⟩ := hA.exists_sum_smul_eq (Pi.single s (Matrix.single p p 1))
  obtain ⟨y, hy⟩ := hA.exists_sum_smul_eq (Pi.single s (Matrix.single q p 1))
  refine ⟨fun a b ↦ ∑ c, ∑ c', x c * y c' * (E.W c a * E.W b c' * E.W c' c), fun a b ↦ ?_,
    fun a a' b b' ha hb ↦ ?_⟩
  · have h1 : ∑ r, n r * Matrix.trace
        ((∑ c, x c • A r c) * A r a * A r b * (∑ c, y c • A r c)) =
        n s * (A s a * A s b) p q := by
      simp only [hx, hy]
      rw [Finset.sum_eq_single s (fun t _ hts ↦ by simp [Pi.single_eq_of_ne hts]) (by simp),
        Pi.single_eq_same, Pi.single_eq_same, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, Matrix.single_mul_single_same, mul_one, Matrix.mul_assoc,
        Matrix.trace_mul_comm, Matrix.trace_mul_single]
      simp
    rw [← h1, Finset.sum_congr rfl fun r _ ↦ by rw [trace_outer (A r a) (A r b) (A r) x y]]
    calc
      _ = ∑ c, ∑ c', x c * y c' *
          ∑ r, n r * Matrix.trace (A r c * A r a * A r b * A r c') := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c' _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
      _ = _ := by
        simp only [hE _ _ _ _, Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun c' _ ↦ by ring
  · simp only [E.mix_right _ _ _ ha, E.mix_left _ _ _ hb.symm]

omit [Fintype β] in
/-- For two active labels, the contraction of a row vector with a column vector is a constant
multiple of the edge weight. -/
theorem exists_dotProduct_eq [Finite β] (hn : ∀ s, n s ≠ 0) (hE : E.Closes n A)
    (hA : MPSTensor.WordTupleSpanTop A 1)
    (s : Fin g) {k h : κ} {L R L' R' : β → Fin (D s) → ℂ}
    (hLR : ∀ a, E.lab a = some k → A s a = Matrix.vecMulVec (L a) (R a))
    (hmix : ∀ a a', E.lab a = some k → E.lab a' = some k →
        L (E.mix a a') = L a' ∧ R (E.mix a a') = R a)
    (hLR' : ∀ a, E.lab a = some h → A s a = Matrix.vecMulVec (L' a) (R' a))
    (hmix' : ∀ a a', E.lab a = some h → E.lab a' = some h →
        L' (E.mix a a') = L' a' ∧ R' (E.mix a a') = R' a)
    (hk : Active E A s k) (hh : Active E A s h) :
    ∃ t : ℂ, ∀ a b, E.lab a = some k → E.lab b = some h →
      R a ⬝ᵥ L' b = t * E.W a b := by
  have := Fintype.ofFinite β
  obtain ⟨a₀, ha₀, hne⟩ := hk
  obtain ⟨b₀, hb₀, hne'⟩ := hh
  obtain ⟨p, q₁, hp⟩ := exists_entry_ne_zero hne
  obtain ⟨p₁, q, hq⟩ := exists_entry_ne_zero hne'
  rw [hLR a₀ ha₀, Matrix.vecMulVec_apply] at hp
  rw [hLR' b₀ hb₀, Matrix.vecMulVec_apply] at hq
  obtain ⟨J, hJ, hJmix⟩ := exists_mul_entry E hE hA s p q
  have hL := left_ne_zero_of_mul hp
  have hR := right_ne_zero_of_mul hq
  refine ⟨J a₀ b₀ / (n s * (L a₀ p * R' b₀ q)), fun a b ha hb ↦ ?_⟩
  have ha' : E.lab a = E.lab a₀ := ha.trans ha₀.symm
  have hb' : E.lab b₀ = E.lab b := hb₀.trans hb.symm
  have h1 := hJ (E.mix a a₀) (E.mix b₀ b)
  rw [hJmix _ _ _ _ ha' hb'.symm, E.mix_left _ _ _ ha', E.mix_right _ _ _ hb',
    hLR _ ((E.lab_mix _ _ ha').trans ha), hLR' _ ((E.lab_mix _ _ hb').trans hb₀),
    Matrix.vecMulVec_mul_vecMulVec, (hmix _ _ ha ha₀).1, (hmix _ _ ha ha₀).2,
    (hmix' _ _ hb₀ hb).1, (hmix' _ _ hb₀ hb).2, Matrix.vecMulVec_apply] at h1
  rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero (hn s) (mul_ne_zero hL hR)),
    mul_comm (J a₀ b₀), ← h1]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

omit [Fintype β] in
/-- **Factorization of the letters over the edges.** If the four-letter closures of jointly spanning
tensors factor over the edges of the ring, every letter is `L s a * (R s a)ᵀ`, and contracting the
bond between two labelled letters gives a constant, depending only on the tensor and the two
labels, times their edge weight. The constant vanishes unless both labels are active in the tensor.

Used for arXiv:1606.00608, Appendix C.2, Proposition `prop4to2`, lines 1801--1808. -/
theorem exists_edge_factorization [Finite β] (hn : ∀ s, n s ≠ 0) (hE : E.Closes n A)
    (hA : MPSTensor.WordTupleSpanTop A 1) :
    ∃ (L R : (s : Fin g) → β → Fin (D s) → ℂ) (t : Fin g → κ → κ → ℂ),
      (∀ s a, A s a = Matrix.vecMulVec (L s a) (R s a)) ∧
      (∀ s k h, ¬ Active E A s k ∨ ¬ Active E A s h → t s k h = 0) ∧
      (∀ s a, E.lab a = none → L s a = 0 ∧ R s a = 0) ∧
      ∀ s a b k h, E.lab a = some k → E.lab b = some h →
        R s a ⬝ᵥ L s b = t s k h * E.W a b := by
  have := Fintype.ofFinite β
  classical
  choose L R hLR hmix hzero using exists_vecMulVec E hn hE hA
  have ht (s : Fin g) (k h : κ) : ∃ t : ℂ, (¬ Active E A s k ∨ ¬ Active E A s h → t = 0) ∧
      ∀ a b, E.lab a = some k → E.lab b = some h → R s k a ⬝ᵥ L s h b = t * E.W a b := by
    by_cases hk : Active E A s k
    · by_cases hh : Active E A s h
      · obtain ⟨t, ht⟩ := exists_dotProduct_eq E hn hE hA s (hLR s k) (hmix s k) (hLR s h)
          (hmix s h) hk hh
        exact ⟨t, fun h ↦ (h.elim (· hk) (· hh)).elim, ht⟩
      · exact ⟨0, fun _ ↦ rfl, fun a b _ _ ↦ by simp [(hzero s h hh).1]⟩
    · exact ⟨0, fun _ ↦ rfl, fun a b _ _ ↦ by simp [(hzero s k hk).2]⟩
  choose t ht0 ht using ht
  refine ⟨fun s a ↦ (E.lab a).elim 0 fun k ↦ L s k a, fun s a ↦ (E.lab a).elim 0 fun k ↦ R s k a,
    t, fun s a ↦ ?_, ht0, fun s a ha ↦ by simp [ha], fun s a b k h ha hb ↦ ?_⟩
  · cases ha : E.lab a with
    | none =>
      dsimp only
      rw [ha, eq_zero_of_lab_none E hn hE hA s ha]
      simp
    | some k =>
      dsimp only
      rw [ha]
      exact hLR s k a ha
  · simpa [ha, hb] using ht s k h a b ha hb

end MPOTensor.FourCycle
