/-
Copyright (c) 2026 Sirui Lu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
module

public import TNLean.MPS.FundamentalTheorem.Compression.FusionTensors
public import TNLean.MPS.FundamentalTheorem.Compression.RingEmbedding

/-!
# Sums of scaled matrix units

The letters of many matrix product operator tensors are sums of very few scaled matrix units, and
so are their fusion tensors. A matrix is recorded here as the list of its scaled matrix units, with
the coefficient, the row and the column of each. Products, sums, scalar multiples and stacked
letters of such matrices are again given by lists, and an identity between two of them only has to
be compared at the listed positions. For stacked letters of large bond dimension this is far
cheaper than comparing all entries.

## Main definitions

* `Matrix.ofUnits`: the matrix of a list of scaled matrix units.
* `Matrix.mulUnits`, `Matrix.smulUnits`, `Matrix.transposeUnits`, `MPSTensor.mulTensorUnits`: the
  lists of a product, a scalar multiple, a transpose and a stacked letter.
* `MPSTensor.MultiBlockCompression.ofUnits`: a split compression from fusion tensors, with the
  letters, the targets and the fusion tensors given by lists.

## Main results

* `Matrix.ofUnits_ext`: two such matrices agree once they agree at the listed positions.
-/

@[expose] public section

open scoped Matrix Kronecker

namespace Matrix

variable {l m n : Type*} {R : Type*}

section Defs

variable [DecidableEq l] [DecidableEq m] [DecidableEq n]

/-- The sum of the matrix units `c • E_{xy}` over the entries `(c, x, y)` of a list. -/
def ofUnits [AddMonoid R] (L : List (R × m × n)) : Matrix m n R :=
  of fun x y => (L.map fun p => if p.2.1 = x ∧ p.2.2 = y then p.1 else 0).sum

/-- The scaled matrix units of a product. -/
def mulUnits [Mul R] (L : List (R × l × m)) (L' : List (R × m × n)) : List (R × l × n) :=
  L.flatMap fun p => (L'.filter fun q => p.2.2 = q.2.1).map fun q => (p.1 * q.1, p.2.1, q.2.2)

end Defs

/-- The list of one scaled matrix unit, empty if its coefficient vanishes. -/
def singleUnit [Zero R] [DecidableEq R] (c : R) (x : m) (y : n) : List (R × m × n) :=
  if c = 0 then [] else [(c, x, y)]

/-- The scaled matrix units of a scalar multiple. -/
def smulUnits [Mul R] (c : R) (L : List (R × m × n)) : List (R × m × n) :=
  L.map fun p => (c * p.1, p.2)

/-- The scaled matrix units of the transpose. -/
def transposeUnits (L : List (R × m × n)) : List (R × n × m) := L.map fun p => (p.1, p.2.2, p.2.1)

variable [DecidableEq l] [DecidableEq m] [DecidableEq n]

section Semiring

variable [Semiring R]

@[simp] theorem ofUnits_nil : ofUnits ([] : List (R × m × n)) = 0 := rfl

theorem ofUnits_cons (p : R × m × n) (L : List (R × m × n)) :
    ofUnits (p :: L) = p.1 • single p.2.1 p.2.2 1 + ofUnits L := by
  ext x y
  simp [ofUnits, single_apply]

theorem ofUnits_append (L L' : List (R × m × n)) :
    ofUnits (L ++ L') = ofUnits L + ofUnits L' := by
  induction L with
  | nil => simp
  | cons p L ih => rw [List.cons_append, ofUnits_cons, ih, ofUnits_cons, add_assoc]

theorem smul_ofUnits (c : R) (L : List (R × m × n)) :
    c • ofUnits L = ofUnits (smulUnits c L) := by
  induction L with
  | nil => simp [smulUnits]
  | cons p L ih =>
    rw [ofUnits_cons, smul_add, ih, smul_smul]
    exact (ofUnits_cons (c * p.1, p.2) _).symm

theorem transpose_ofUnits (L : List (R × m × n)) : (ofUnits L)ᵀ = ofUnits (transposeUnits L) := by
  ext x y
  simp [ofUnits, transposeUnits, Function.comp_def, and_comm]

theorem smul_single_eq_ofUnits [DecidableEq R] (c : R) (x : m) (y : n) :
    c • single x y 1 = ofUnits (singleUnit c x y) := by
  unfold singleUnit
  split_ifs with h
  · rw [h, zero_smul, ofUnits_nil]
  · rw [ofUnits_cons, ofUnits_nil, add_zero]

private theorem smul_single_mul_ofUnits [Fintype m] (p : R × l × m) (L : List (R × m × n)) :
    (p.1 • single p.2.1 p.2.2 (1 : R)) * ofUnits L =
      ofUnits ((L.filter fun q => p.2.2 = q.2.1).map fun q => (p.1 * q.1, p.2.1, q.2.2)) := by
  induction L with
  | nil => simp
  | cons q L ih =>
    rw [ofUnits_cons, Matrix.mul_add, ih, List.filter_cons]
    by_cases h : p.2.2 = q.2.1
    · simp only [h, decide_true, ↓reduceIte, List.map_cons, ofUnits_cons]
      congr 1
      simp [smul_single, single_mul_single_same]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      simp [smul_single, single_mul_single_of_ne _ _ _ _ h]

theorem ofUnits_mul_ofUnits [Fintype m] (L : List (R × l × m)) (L' : List (R × m × n)) :
    ofUnits L * ofUnits L' = ofUnits (mulUnits L L') := by
  induction L with
  | nil => simp [mulUnits]
  | cons p L ih =>
    rw [ofUnits_cons, Matrix.add_mul, ih, smul_single_mul_ofUnits, mulUnits, mulUnits,
      List.flatMap_cons, ofUnits_append]

private theorem ofUnits_apply_eq_zero {L : List (R × m × n)} {x : m} {y : n}
    (h : ∀ p ∈ L, ¬(p.2.1 = x ∧ p.2.2 = y)) : ofUnits L x y = 0 :=
  List.sum_eq_zero fun r hr => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    exact ite_eq_right (h p hp)

/-- Two sums of scaled matrix units agree at all listed positions. -/
abbrev AgreeOnUnits (L L' : List (R × m × n)) : Prop :=
  ∀ p ∈ L ++ L', ofUnits L p.2.1 p.2.2 = ofUnits L' p.2.1 p.2.2

/-- Two sums of scaled matrix units agree once they agree at the listed positions. -/
theorem ofUnits_ext {L L' : List (R × m × n)} (h : AgreeOnUnits L L') :
    ofUnits L = ofUnits L' := by
  ext x y
  by_cases hxy : ∃ p ∈ L ++ L', p.2.1 = x ∧ p.2.2 = y
  · obtain ⟨p, hp, rfl, rfl⟩ := hxy
    exact h p hp
  · push Not at hxy
    rw [ofUnits_apply_eq_zero fun p hp e => hxy p (List.mem_append_left _ hp) e.1 e.2,
      ofUnits_apply_eq_zero fun p hp e => hxy p (List.mem_append_right _ hp) e.1 e.2]

theorem ofUnits_flatMap {ι : Type*} (I : List ι) (L : ι → List (R × m × n)) :
    ofUnits (I.flatMap L) = (I.map fun i => ofUnits (L i)).sum := by
  induction I with
  | nil => simp
  | cons i I ih => rw [List.flatMap_cons, ofUnits_append, ih, List.map_cons, List.sum_cons]

end Semiring

end Matrix

namespace MPSTensor

open Matrix

variable {R : Type*} [CommRing R] {d D₁ D₂ : ℕ}

/-- The scaled matrix units of a letter of the stacked tensor. -/
def mulTensorUnits (M : Fin d × Fin d → List (R × Fin D₁ × Fin D₁))
    (N : Fin d × Fin d → List (R × Fin D₂ × Fin D₂)) (ik : Fin d × Fin d) :
    List (R × Fin (D₁ * D₂) × Fin (D₁ * D₂)) :=
  (List.finRange d).flatMap fun j => (M (ik.1, j)).flatMap fun p => (N (j, ik.2)).map fun q =>
    (p.1 * q.1, finProdFinEquiv (p.2.1, q.2.1), finProdFinEquiv (p.2.2, q.2.2))

private theorem kronecker_ofUnits (L : List (R × Fin D₁ × Fin D₁))
    (L' : List (R × Fin D₂ × Fin D₂)) :
    (ofUnits L ⊗ₖ ofUnits L').submatrix finProdFinEquiv.symm finProdFinEquiv.symm =
      ofUnits (L.flatMap fun p => L'.map fun q =>
        (p.1 * q.1, finProdFinEquiv (p.2.1, q.2.1), finProdFinEquiv (p.2.2, q.2.2))) := by
  ext x y
  obtain ⟨⟨x₁, x₂⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨y₁, y₂⟩, rfl⟩ := finProdFinEquiv.surjective y
  rw [submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, kronecker_apply]
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [ofUnits_cons, Matrix.add_apply, add_mul, ih, List.flatMap_cons, ofUnits_append,
      Matrix.add_apply]
    congr 1
    simp only [ofUnits, of_apply, List.map_map, Function.comp_def, Matrix.smul_apply, single_apply,
      smul_eq_mul, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
    rw [← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun q _ => ?_)
    by_cases h₁ : p.2.1 = x₁ <;> by_cases h₂ : p.2.2 = y₁ <;> by_cases h₃ : q.2.1 = x₂ <;>
      by_cases h₄ : q.2.2 = y₂ <;> simp [h₁, h₂, h₃, h₄]

/-- A letter of the stacked product of two tensors of sums of scaled matrix units. -/
theorem mulTensorR_ofUnits {M : Fin d × Fin d → Matrix (Fin D₁) (Fin D₁) R}
    {N : Fin d × Fin d → Matrix (Fin D₂) (Fin D₂) R}
    {Mu : Fin d × Fin d → List (R × Fin D₁ × Fin D₁)}
    {Nu : Fin d × Fin d → List (R × Fin D₂ × Fin D₂)}
    (hM : ∀ ij, M ij = ofUnits (Mu ij)) (hN : ∀ ij, N ij = ofUnits (Nu ij)) (ik : Fin d × Fin d) :
    mulTensorR M N ik = ofUnits (mulTensorUnits Mu Nu ik) := by
  rw [mulTensorUnits, ofUnits_flatMap, ← List.ofFn_eq_map, List.sum_ofFn, mulTensorR]
  ext x y
  simp only [← kronecker_ofUnits, ← hM, ← hN, submatrix_apply, Matrix.sum_apply]

/-- The letters of the stacked product of two matrix product operator tensors whose letters are
images of sums of scaled matrix units over a ring. -/
theorem mulTensor_eq_ofUnits (f : R →+* ℂ) {M : MPOTensor d D₁} {N : MPOTensor d D₂}
    {Mu : Fin d × Fin d → List (R × Fin D₁ × Fin D₁)}
    {Nu : Fin d × Fin d → List (R × Fin D₂ × Fin D₂)}
    (hM : ∀ a, M a = complexOfRing f (ofUnits (Mu a)))
    (hN : ∀ a, N a = complexOfRing f (ofUnits (Nu a))) (a : Fin d × Fin d) :
    MPOTensor.mulTensor M N a = complexOfRing f (ofUnits (mulTensorUnits Mu Nu a)) := by
  obtain rfl := funext hM
  obtain rfl := funext hN
  rw [mulTensor_complexOfRing, mulTensorR_ofUnits (fun _ => rfl) fun _ => rfl]

section Compression

variable {α : Type*} {DB n : ℕ} {D : Fin n → ℕ} {B : MPTensor α (Fin DB)}
  {C : ∀ s, MPTensor α (Fin (D s))} (f : R →+* ℂ)

/-- The scaled matrix units of a sum `∑_s V_s C_s^i W_s`. -/
def splitUnits (V : ∀ s, List (R × Fin DB × Fin (D s)))
    (Cu : ∀ s, α → List (R × Fin (D s) × Fin (D s)))
    (W : ∀ s, List (R × Fin (D s) × Fin DB)) (i : α) : List (R × Fin DB × Fin DB) :=
  (List.finRange n).flatMap fun s => mulUnits (mulUnits (V s) (Cu s i)) (W s)

/-- **A split compression datum from fusion tensors with few nonzero entries.** The letters of `B`,
the targets and the fusion tensors `V_s`, `W_s` are sums of scaled matrix units over a ring, with
`W_s V_t = c δ_{st}` and `c B^i = ∑_s V_s C_s^i W_s`; the last identity is compared only at the
listed positions. -/
noncomputable def MultiBlockCompression.ofUnits (z : ℕ) (hz : DB = ∑ s, D s + z)
    (Bu : α → List (R × Fin DB × Fin DB)) (hB : ∀ i, B i = complexOfRing f (Matrix.ofUnits (Bu i)))
    (Cu : ∀ s, α → List (R × Fin (D s) × Fin (D s)))
    (hC : ∀ s i, C s i = complexOfRing f (Matrix.ofUnits (Cu s i)))
    (V : ∀ s, List (R × Fin DB × Fin (D s))) (W : ∀ s, List (R × Fin (D s) × Fin DB))
    (c : R) (hc : f c ≠ 0)
    (hWV : ∀ s t, Matrix.ofUnits (mulUnits (W s) (V t)) =
      Matrix.of fun (i : Fin (D s)) (j : Fin (D t)) => if s = t ∧ (i : ℕ) = j then c else 0)
    (hsplit : ∀ i, AgreeOnUnits (smulUnits c (Bu i)) (splitUnits V Cu W i)) :
    MultiBlockCompression B Finset.univ C :=
  .ofRingFusionTensors f z hz (fun i => Matrix.ofUnits (Bu i)) hB
    (fun s i => Matrix.ofUnits (Cu s i)) hC
    (fun s => Matrix.ofUnits (V s)) (fun s => Matrix.ofUnits (W s)) c hc
    (fun s _ t _ => by rw [ofUnits_mul_ofUnits, hWV])
    fun i => by
      rw [smul_ofUnits, ofUnits_ext (hsplit i), splitUnits, ofUnits_flatMap, ← List.ofFn_eq_map,
        List.sum_ofFn]
      simp only [ofUnits_mul_ofUnits]

end Compression

end MPSTensor
