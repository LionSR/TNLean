/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.NormalBlocks.ProjectorClosure
public import TNLean.MPS.Tensor.DirectSum.BlockAssembly
import TNLean.Algebra.OrthogonalSectors

/-!
# Direct-sum decomposition under invariant-projector closure

This file combines the reducing projections produced by the invariant-projector
closure condition of Cirac, Pérez-García, Schuch, and Verstraete,
arXiv:1606.00608, lines 253--254, into a direct-sum decomposition into
irreducible corner tensors.  This is the decomposition step towards the
canonical form \(A^i = \oplus_k \mu_k A_k^i\) of arXiv:1606.00608,
eq:II_CF1, lines 237--241.

Under projector closure every invariant orthogonal projection commutes with all
tensor matrices (`MPSTensor.commutes_of_hasInvariantProjectorClosure_of_lowerZero`),
so the two corners of such a projection are genuine compressions
\(V^\dagger A^i V\) along support isometries, not merely trace-equal blocks.
Strong induction on the bond dimension yields a family of isometries with
pairwise orthogonal ranges summing to the identity whose corner tensors are all
irreducible and intertwine the original tensor matrices.  No left-canonical or
unital normalization is assumed anywhere; the source proposition does not
provide one.

The remaining steps towards the full sufficient condition for canonical form —
rescaling each block to spectral radius one and converting the absence of
nontrivial periodic vectors into primitivity of every rescaled block — are
carried out in `TNLean.MPS.CanonicalForm.NormalBlocks.ProjectorClosureSpectral`; the
positive-length treatment of zero blocks is recorded in
`docs/paper-gaps/cpsv16_projector_closure_canonical_form.tex`.
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators

namespace MPSTensor

variable {α : Type*} {d D : ℕ}

/-- If the range projection `V * Vᴴ` of the isometry `V` commutes with every
tensor matrix, then each `A i` intertwines `V` with the corner matrix
`Vᴴ * A i * V`.

This records that the corners of a reducing projection in
arXiv:1606.00608, lines 253--254, are genuine compressions. -/
private lemma mul_isometry_of_commutes {n : ℕ} (A : MPTensor α (Fin D))
    (V : Matrix (Fin D) (Fin n) ℂ) (hV : Vᴴ * V = 1)
    (hComm : ∀ i : α, A i * (V * Vᴴ) = (V * Vᴴ) * A i) (i : α) :
    A i * V = V * (Vᴴ * A i * V) := by
  have hPV : (V * Vᴴ) * V = V := by rw [Matrix.mul_assoc, hV, Matrix.mul_one]
  calc A i * V
      = A i * ((V * Vᴴ) * V) := by rw [hPV]
    _ = (A i * (V * Vᴴ)) * V := (Matrix.mul_assoc _ _ _).symm
    _ = ((V * Vᴴ) * A i) * V := by rw [hComm i]
    _ = V * (Vᴴ * A i * V) := by simp only [Matrix.mul_assoc]

/-- Adjoint counterpart of `mul_isometry_of_commutes`: the corner matrix
`Vᴴ * A i * V` intertwines `Vᴴ` with `A i`. -/
private lemma conjTranspose_isometry_mul_of_commutes {n : ℕ} (A : MPTensor α (Fin D))
    (V : Matrix (Fin D) (Fin n) ℂ) (hV : Vᴴ * V = 1)
    (hComm : ∀ i : α, A i * (V * Vᴴ) = (V * Vᴴ) * A i) (i : α) :
    Vᴴ * A i = (Vᴴ * A i * V) * Vᴴ := by
  have hVP : Vᴴ * (V * Vᴴ) = Vᴴ := by rw [← Matrix.mul_assoc, hV, Matrix.one_mul]
  calc Vᴴ * A i
      = (Vᴴ * (V * Vᴴ)) * A i := by rw [hVP]
    _ = Vᴴ * ((V * Vᴴ) * A i) := Matrix.mul_assoc _ _ _
    _ = Vᴴ * (A i * (V * Vᴴ)) := by rw [← hComm i]
    _ = (Vᴴ * A i * V) * Vᴴ := by simp only [Matrix.mul_assoc]

/-- Corner tensors inherit invariant-projector closure.

If `A` satisfies the projector hypothesis of arXiv:1606.00608, lines 253--254,
and `V` is an isometry whose range projection `V * Vᴴ` commutes with every
tensor matrix, then the corner tensor `Vᴴ * A i * V` satisfies the same
projector hypothesis.  A left-invariant projection of the corner lifts along
`V` to a left-invariant projection of `A`, closure applies in the ambient
algebra, and compressing back returns the closure identity for the corner.
No normalization on `A` is assumed. -/
theorem hasInvariantProjectorClosure_compress_of_commutes
    (A : MPTensor α (Fin D)) (hClosure : HasInvariantProjectorClosure A)
    {n : ℕ} (V : Matrix (Fin D) (Fin n) ℂ) (hV : Vᴴ * V = 1)
    (hComm : ∀ i : α, A i * (V * Vᴴ) = (V * Vᴴ) * A i) :
    HasInvariantProjectorClosure (fun i => Vᴴ * A i * V) := by
  intro Q hQ hQleft
  -- The ambient lift `V * Q * Vᴴ` is an orthogonal projection.
  have hQ' : IsOrthogonalProjection (V * Q * Vᴴ) := by
    constructor
    · change (V * Q * Vᴴ)ᴴ = V * Q * Vᴴ
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hQ.1.eq]
      simp only [Matrix.mul_assoc]
    · show V * Q * Vᴴ * (V * Q * Vᴴ) = V * Q * Vᴴ
      calc V * Q * Vᴴ * (V * Q * Vᴴ)
          = V * Q * ((Vᴴ * V) * (Q * Vᴴ)) := by simp only [Matrix.mul_assoc]
        _ = V * Q * (Q * Vᴴ) := by rw [hV, Matrix.one_mul]
        _ = V * (Q * Q) * Vᴴ := by simp only [Matrix.mul_assoc]
        _ = V * Q * Vᴴ := by rw [hQ.2]
  -- The lift is left-invariant for the ambient tensor.
  have hlift : ∀ i : α,
      (V * Q * Vᴴ) * A i = (V * Q * Vᴴ) * A i * (V * Q * Vᴴ) := by
    intro i
    have h1 : Vᴴ * A i = (Vᴴ * A i * V) * Vᴴ :=
      conjTranspose_isometry_mul_of_commutes A V hV hComm i
    have h2 : Q * (Vᴴ * A i * V) = Q * (Vᴴ * A i * V) * Q := hQleft i
    set B : Matrix (Fin n) (Fin n) ℂ := Vᴴ * A i * V with hB
    have hRHS : (V * Q * Vᴴ) * A i * (V * Q * Vᴴ) = V * (Q * B * Q) * Vᴴ := by
      calc (V * Q * Vᴴ) * A i * (V * Q * Vᴴ)
          = V * Q * ((Vᴴ * A i) * (V * Q * Vᴴ)) := by simp only [Matrix.mul_assoc]
        _ = V * Q * ((B * Vᴴ) * (V * Q * Vᴴ)) := by rw [h1]
        _ = V * Q * (B * ((Vᴴ * V) * (Q * Vᴴ))) := by simp only [Matrix.mul_assoc]
        _ = V * Q * (B * (Q * Vᴴ)) := by rw [hV, Matrix.one_mul]
        _ = V * (Q * B * Q) * Vᴴ := by simp only [Matrix.mul_assoc]
    calc (V * Q * Vᴴ) * A i
        = V * Q * (Vᴴ * A i) := by simp only [Matrix.mul_assoc]
      _ = V * Q * (B * Vᴴ) := by rw [h1]
      _ = V * (Q * B) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * (Q * B * Q) * Vᴴ := by rw [← h2]
      _ = (V * Q * Vᴴ) * A i * (V * Q * Vᴴ) := hRHS.symm
  -- Apply ambient closure and compress back.
  have happly := hClosure (V * Q * Vᴴ) hQ' hlift
  intro i
  change Vᴴ * A i * V * Q = Q * (Vᴴ * A i * V) * Q
  have h4 : Vᴴ * (A i * (V * Q * Vᴴ)) * V =
      Vᴴ * ((V * Q * Vᴴ) * A i * (V * Q * Vᴴ)) * V := by
    rw [happly i]
  have hL : Vᴴ * (A i * (V * Q * Vᴴ)) * V = Vᴴ * A i * V * Q := by
    calc Vᴴ * (A i * (V * Q * Vᴴ)) * V
        = (Vᴴ * A i * V) * (Q * (Vᴴ * V)) := by simp only [Matrix.mul_assoc]
      _ = (Vᴴ * A i * V) * Q := by rw [hV, Matrix.mul_one]
  have hR : Vᴴ * ((V * Q * Vᴴ) * A i * (V * Q * Vᴴ)) * V =
      Q * (Vᴴ * A i * V) * Q := by
    calc Vᴴ * ((V * Q * Vᴴ) * A i * (V * Q * Vᴴ)) * V
        = (Vᴴ * V) * (Q * ((Vᴴ * A i * V) * (Q * (Vᴴ * V)))) := by
          simp only [Matrix.mul_assoc]
      _ = Q * ((Vᴴ * A i * V) * Q) := by rw [hV, Matrix.one_mul, Matrix.mul_one]
      _ = Q * (Vᴴ * A i * V) * Q := (Matrix.mul_assoc _ _ _).symm
  rw [hL, hR] at h4
  exact h4

/-- If isometries with ranges summing to the identity intertwine the tensor
matrices with corner tensors, then the matrix product vectors of the tensor
agree with those of the unit-weight direct sum of the corner tensors.

This is the trace decomposition along the partition of unity used in the
direct-sum step of arXiv:1606.00608, eq:II_CF1, lines 237--241. -/
theorem sameMPV_toTensorFromBlocks_of_isometry_family [Finite α]
    {r : ℕ} {dim : Fin r → ℕ} (A : MPTensor α (Fin D))
    (blocks : (k : Fin r) → MPTensor α (Fin (dim k)))
    (V : (k : Fin r) → Matrix (Fin D) (Fin (dim k)) ℂ)
    (hiso : ∀ k, (V k)ᴴ * V k = 1)
    (hsum : ∑ k : Fin r, V k * (V k)ᴴ = 1)
    (hint : ∀ (k : Fin r) (i : α), A i * V k = V k * blocks k i) :
    SameMPV A (toTensorFromBlocks (α := α) (μ := fun _ : Fin r => (1 : ℂ)) blocks) := by
  have : Fintype α := Fintype.ofFinite α
  intro N σ
  rw [mpv_toTensorFromBlocks_eq_sum]
  simp only [one_pow, one_smul]
  simp only [mpv, coeff]
  set w : List α := List.ofFn σ with hw
  calc Matrix.trace (Kraus.evalWord A w)
      = Matrix.trace ((∑ k : Fin r, V k * (V k)ᴴ) * Kraus.evalWord A w) := by
        rw [hsum, Matrix.one_mul]
    _ = ∑ k : Fin r, Matrix.trace (V k * (V k)ᴴ * Kraus.evalWord A w) := by
        rw [Finset.sum_mul, Matrix.trace_sum]
    _ = ∑ k : Fin r, Matrix.trace (Kraus.evalWord (blocks k) w) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        calc Matrix.trace (V k * (V k)ᴴ * Kraus.evalWord A w)
            = Matrix.trace (V k * ((V k)ᴴ * Kraus.evalWord A w)) := by
              rw [Matrix.mul_assoc]
          _ = Matrix.trace (((V k)ᴴ * Kraus.evalWord A w) * V k) := Matrix.trace_mul_comm _ _
          _ = Matrix.trace ((V k)ᴴ * (Kraus.evalWord A w * V k)) := by rw [Matrix.mul_assoc]
          _ = Matrix.trace ((V k)ᴴ * (V k * Kraus.evalWord (blocks k) w)) := by
              rw [Kraus.evalWord_intertwine A (blocks k) (V k) (hint k) w]
          _ = Matrix.trace (((V k)ᴴ * V k) * Kraus.evalWord (blocks k) w) := by
              rw [Matrix.mul_assoc]
          _ = Matrix.trace (Kraus.evalWord (blocks k) w) := by rw [hiso k, Matrix.one_mul]

/-- An irreducible corner of `A`: an isometry `V` whose range projection commutes with every
tensor matrix, with `Vᴴ * A i * V` irreducible. -/
private structure IrreducibleCorner (A : MPTensor α (Fin D)) where
  n : ℕ
  pos : 0 < n
  V : Matrix (Fin D) (Fin n) ℂ
  iso : Vᴴ * V = 1
  comm : ∀ i, A i * (V * Vᴴ) = (V * Vᴴ) * A i
  irr : Kraus.IsIrreducibleFamily fun i => Vᴴ * A i * V

/-- An irreducible corner of a corner of `A` is an irreducible corner of `A`. -/
private def IrreducibleCorner.comp {A : MPTensor α (Fin D)} {n : ℕ}
    {V : Matrix (Fin D) (Fin n) ℂ} (hV : Vᴴ * V = 1)
    (hComm : ∀ i, A i * (V * Vᴴ) = (V * Vᴴ) * A i)
    (c : IrreducibleCorner fun i => Vᴴ * A i * V) : IrreducibleCorner A where
  n := c.n
  pos := c.pos
  V := V * c.V
  iso := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul,
      c.iso]
  comm i := by
    calc A i * (V * c.V * (V * c.V)ᴴ) = A i * V * (c.V * c.Vᴴ) * Vᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = V * (Vᴴ * A i * V * (c.V * c.Vᴴ)) * Vᴴ := by
          rw [mul_isometry_of_commutes A V hV hComm]; simp only [Matrix.mul_assoc]
      _ = V * (c.V * c.Vᴴ) * (Vᴴ * A i * V * Vᴴ) := by
          rw [c.comm]; simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [← conjTranspose_isometry_mul_of_commutes A V hV hComm]
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  irr := by simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using c.irr

/-- Strong-induction core of the direct-sum decomposition under invariant-projector closure
(arXiv:1606.00608, lines 253--254): the range projections of finitely many irreducible corners
sum to the identity. A reducing projection `P` splits the bond space into the ranges of `P` and
`1 - P`, and the two corners inherit projector closure. -/
private theorem exists_irreducibleCorner_sum_eq_one [Finite α] (D : ℕ) :
    ∀ A : MPTensor α (Fin D), HasInvariantProjectorClosure A →
      ∃ l : List (IrreducibleCorner A), (l.map fun c => c.V * c.Vᴴ).sum = 1 := by
  have : Fintype α := Fintype.ofFinite α
  induction D using Nat.strong_induction_on with
  | _ D ih =>
  intro A hClosure
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · exact ⟨[], Subsingleton.elim _ _⟩
  by_cases hirr : Kraus.IsIrreducibleFamily A
  · exact ⟨[⟨D, hD, 1, by simp, by simp, by simpa using hirr⟩], by simp⟩
  rw [Kraus.IsIrreducibleFamily, not_not] at hirr
  obtain ⟨P, hP, hP0, hP1, hLower⟩ := hirr
  have hComm i := commutes_of_hasInvariantProjectorClosure_of_lowerZero A P hClosure hP hLower i
  obtain ⟨n, V, hn, hV, hVP⟩ := hP.exists_support_isometry
  obtain ⟨m, W, hm, hW, hWP⟩ := hP.one_sub.exists_support_isometry
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hP0 (hVP.symm.trans (by ext; simp [Matrix.mul_apply]))
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hP1 (sub_eq_zero.mp (hWP.symm.trans (by ext; simp [Matrix.mul_apply]))).symm
  have hnm : n + m = D := by
    have h : (n : ℂ) + m = D := by simp [hn, hm, Matrix.trace_sub]
    exact_mod_cast h
  have hVc i : A i * (V * Vᴴ) = (V * Vᴴ) * A i := by rw [hVP, hComm]
  have hWc i : A i * (W * Wᴴ) = (W * Wᴴ) * A i := by
    rw [hWP, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hComm]
  obtain ⟨l, hl⟩ := ih n (by omega) _
    (hasInvariantProjectorClosure_compress_of_commutes A hClosure V hV hVc)
  obtain ⟨l', hl'⟩ := ih m (by omega) _
    (hasInvariantProjectorClosure_compress_of_commutes A hClosure W hW hWc)
  have hsum {k : ℕ} (U : Matrix (Fin D) (Fin k) ℂ) (hU hUc)
      (l : List (IrreducibleCorner fun i => Uᴴ * A i * U)) :
      ((l.map (·.comp hU hUc)).map fun c => c.V * c.Vᴴ).sum =
        U * (l.map fun c => c.V * c.Vᴴ).sum * Uᴴ := by
    induction l with
    | nil => simp
    | cons c l ihl =>
      simp only [List.map_cons, List.sum_cons, ihl, Matrix.mul_add, Matrix.add_mul]
      congr 1
      simp only [IrreducibleCorner.comp, Matrix.conjTranspose_mul, ← Matrix.mul_assoc]
      exact (Matrix.mul_assoc _ _ _).symm
  exact ⟨l.map (·.comp hV hVc) ++ l'.map (·.comp hW hWc), by
    rw [List.map_append, List.sum_append, hsum, hsum, hl, hl', Matrix.mul_one, Matrix.mul_one,
      hVP, hWP, add_sub_cancel]⟩

/-- **Direct-sum decomposition into irreducible corners under projector
closure** (arXiv:1606.00608, lines 253--254).

If `A` satisfies the invariant-projector closure condition, then there are
isometries `V k` with pairwise orthogonal ranges summing to the identity such
that every tensor matrix `A i` commutes with each range projection, the corner
tensors `blocks k i = (V k)ᴴ * A i * V k` are irreducible, and the matrix
product vectors of `A` equal those of the unit-weight direct sum of the corner
tensors.

This combines the reducing projections of
`MPSTensor.exists_reducing_projection_of_hasInvariantProj` into the direct-sum
decomposition of the canonical form of arXiv:1606.00608, eq:II_CF1,
lines 237--241.
Unlike `MPSTensor.exists_irreducible_blockDecomp`, the corner tensors are
related to `A` by the intertwining `A i * V k = V k * blocks k i`, not only by
equality of matrix product vectors, and no left-canonical normalization is
assumed.  The spectral steps — rescaling every block to spectral radius one
and deducing blockwise primitivity from the absence of nontrivial periodic
vectors — are carried out in
`TNLean.MPS.CanonicalForm.NormalBlocks.ProjectorClosureSpectral`. -/
theorem exists_irreducible_blockDecomp_with_isometry_of_hasInvariantProjectorClosure [Finite α]
    (A : MPTensor α (Fin D)) (hClosure : HasInvariantProjectorClosure A) :
    ∃ (r : ℕ) (dim : Fin r → ℕ) (blocks : (k : Fin r) → MPTensor α (Fin (dim k)))
      (V : (k : Fin r) → Matrix (Fin D) (Fin (dim k)) ℂ),
      (∀ k, 0 < dim k) ∧
      (∀ k, (V k)ᴴ * V k = 1) ∧
      (∑ k : Fin r, V k * (V k)ᴴ = 1) ∧
      (∀ k l, k ≠ l → (V k)ᴴ * V l = 0) ∧
      (∀ (k : Fin r) (i : α), A i * V k = V k * blocks k i) ∧
      (∀ (k : Fin r) (i : α), (V k)ᴴ * A i = blocks k i * (V k)ᴴ) ∧
      (∀ (k : Fin r) (i : α), blocks k i = (V k)ᴴ * A i * V k) ∧
      (∀ k, Kraus.IsIrreducibleFamily (blocks k)) ∧
      SameMPV A (toTensorFromBlocks (α := α) (μ := fun _ : Fin r => (1 : ℂ)) blocks) := by
  obtain ⟨l, hl⟩ := exists_irreducibleCorner_sum_eq_one D A hClosure
  have hsum : ∑ k, (l.get k).V * (l.get k).Vᴴ = 1 :=
    (Fin.sum_univ_fun_getElem l fun c => c.V * c.Vᴴ).trans hl
  have hint k i := mul_isometry_of_commutes A _ (l.get k).iso (l.get k).comm i
  exact ⟨l.length, fun k => (l.get k).n, _, fun k => (l.get k).V, fun k => (l.get k).pos,
    fun k => (l.get k).iso, hsum,
    fun _ _ => Matrix.conjTranspose_mul_eq_zero_of_sum_eq_one (fun k => (l.get k).iso) hsum, hint,
    fun k => conjTranspose_isometry_mul_of_commutes A _ (l.get k).iso (l.get k).comm,
    fun _ _ => rfl, fun k => (l.get k).irr,
    sameMPV_toTensorFromBlocks_of_isometry_family A _ _ (fun k => (l.get k).iso) hsum hint⟩

end MPSTensor
