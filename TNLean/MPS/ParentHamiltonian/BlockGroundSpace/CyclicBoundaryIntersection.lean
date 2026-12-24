/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.GroundSpace.IntersectionProperty
public import TNLean.MPS.CanonicalForm.Periodic.CyclicWordSpan
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Cyclic boundary matrices and the one-step intersection property

The boundary map of a periodic tensor need only be injective on the opposite
cyclic matrix degree relevant to the interval length. Under this restricted
injectivity, the usual comparison of the two overlapping boundaries gives
the one-step intersection property. The left-canonical identity reconstructs
the boundary matrix of the enlarged interval.

The declarations below isolate this algebraic implication; they do not assume
injectivity on the whole matrix algebra. The eventual restricted injectivity
of a periodic tensor is a separate step.

Source: Nachtergaele, arXiv:cond-mat/9410110, equations (3.10)--(3.11)
and Lemma existenceinteraction; arXiv:1708.00029, Lemma bdcf.
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder
namespace MPSTensor
variable {α : Type*} [Fintype α] [DecidableEq α] {D m : ℕ}

/-- The opposite cyclic degree-\(n\) boundary matrices satisfy
\(P_{u+n}X=XP_u\). Source: Nachtergaele, arXiv:cond-mat/9410110,
equations (3.10)--(3.11), with the cyclic-sector coordinates of
arXiv:1708.00029, Lemma bdcf. -/
def cyclicBoundarySpace
    (P : ZMod m → Matrix (Fin D) (Fin D) ℂ) (n : ℕ) :
    Submodule ℂ (Matrix (Fin D) (Fin D) ℂ) where
  carrier := {X | ∀ u, P (u + n) * X = X * P u}
  zero_mem' := by simp
  add_mem' := by
    intro X Y hX hY u
    simp only [Matrix.mul_add, Matrix.add_mul, hX u, hY u]
  smul_mem' := by
    intro c X hX u
    simp only [Matrix.mul_smul, Matrix.smul_mul, hX u]

omit [DecidableEq α] [Fintype α] in
/-- Multiplication by one physical matrix lowers the opposite cyclic degree.
Source: arXiv:1708.00029, Lemma bdcf. -/
theorem cyclicBoundarySpace_mul_left
    (A : MPTensor α (Fin D)) (P : ZMod m → Matrix (Fin D) (Fin D) ℂ)
    (hCycle : ∀ u i, P u * A i = A i * P (u + 1))
    {n : ℕ} {X : Matrix (Fin D) (Fin D) ℂ}
    (hX : X ∈ cyclicBoundarySpace P (n + 1)) (i : α) :
    A i * X ∈ cyclicBoundarySpace P n := by
  intro u
  rw [← Matrix.mul_assoc, hCycle, Matrix.mul_assoc]
  simpa only [Nat.cast_add, Nat.cast_one, add_assoc, Matrix.mul_assoc] using
    congrArg (fun Y => A i * Y) (hX u)

omit [DecidableEq α] [Fintype α] in
/-- Right multiplication by one physical matrix lowers the opposite cyclic degree.
Source: arXiv:1708.00029, Lemma bdcf. -/
theorem cyclicBoundarySpace_mul_right
    (A : MPTensor α (Fin D)) (P : ZMod m → Matrix (Fin D) (Fin D) ℂ)
    (hCycle : ∀ u i, P u * A i = A i * P (u + 1))
    {n : ℕ} {X : Matrix (Fin D) (Fin D) ℂ}
    (hX : X ∈ cyclicBoundarySpace P (n + 1)) (i : α) :
    X * A i ∈ cyclicBoundarySpace P n := by
  intro u
  have h := hX (u - 1)
  have hindex : u - 1 + ((n + 1 : ℕ) : ZMod m) = u + n := by
    simp [Nat.cast_add, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  rw [← hindex, ← Matrix.mul_assoc, h, Matrix.mul_assoc, hCycle,
    sub_add_cancel, ← Matrix.mul_assoc]

omit [DecidableEq α] in
/-- Restricted cyclic-boundary injectivity gives the one-step intersection
property. Source: Nachtergaele, arXiv:cond-mat/9410110, equations
(3.10)--(3.11) and Lemma existenceinteraction. The hypotheses concern
only the relevant cyclic matrix corners, not the full matrix algebra. -/
theorem mem_groundSpace_of_cyclicBoundary_restrictions
    (A : MPTensor α (Fin D)) (P : ZMod m → Matrix (Fin D) (Fin D) ℂ)
    (hCycle : ∀ u i, P u * A i = A i * P (u + 1))
    (hLeftCanonical : ∑ i, (A i)ᴴ * A i = 1) {n : ℕ}
    (hRepresent : ∀ ψ ∈ groundSpace A (n + 1),
      ∃ X ∈ cyclicBoundarySpace P (n + 1), groundSpaceMap A (n + 1) X = ψ)
    (hInjective : Set.InjOn (groundSpaceMap A n)
      (cyclicBoundarySpace P n : Set (Matrix (Fin D) (Fin D) ℂ)))
    {ψ : NSiteSpace α (n + 2)}
    (hLeft : InLeftGround A (n + 1) ψ)
    (hRight : InRightGround A (n + 1) ψ) :
    ψ ∈ groundSpace A (n + 2) := by
  classical
  choose Y hYmem hY using fun i => hRepresent _ (hRight i)
  choose Z hZmem hZ using fun j => hRepresent _ (hLeft j)
  have hCompat : ∀ i j, A j * Y i = Z j * A i := fun i j =>
    hInjective (cyclicBoundarySpace_mul_left A P hCycle (hYmem i) j)
      (cyclicBoundarySpace_mul_right A P hCycle (hZmem j) i)
      (groundSpaceMap_mul_eq_of_restrict (fun i => (hY i).symm)
        (fun j => (hZ j).symm) i j)
  exact mem_groundSpace_succ_of_intertwine (fun j => (A j)ᴴ) hLeftCanonical
    (fun i => (hY i).symm) hCompat

omit [DecidableEq α] in
/-- The cyclic-boundary criterion identifies the intersection of both
one-site restrictions with the enlarged ground space.
Source: Nachtergaele, arXiv:cond-mat/9410110, equations (3.10)--(3.11). -/
theorem groundSpace_eq_restriction_intersection_of_cyclicBoundary
    (A : MPTensor α (Fin D)) (P : ZMod m → Matrix (Fin D) (Fin D) ℂ)
    (hCycle : ∀ u i, P u * A i = A i * P (u + 1))
    (hLeftCanonical : ∑ i, (A i)ᴴ * A i = 1) {n : ℕ}
    (hRepresent : ∀ ψ ∈ groundSpace A (n + 1),
      ∃ X ∈ cyclicBoundarySpace P (n + 1), groundSpaceMap A (n + 1) X = ψ)
    (hInjective : Set.InjOn (groundSpaceMap A n)
      (cyclicBoundarySpace P n : Set (Matrix (Fin D) (Fin D) ℂ))) :
    ((⨅ b : α, (groundSpace A (n + 1)).comap (restrictLastₗ b)) ⊓
      ⨅ a : α, (groundSpace A (n + 1)).comap (restrictFirstₗ a)) =
      groundSpace A (n + 2) := by
  classical
  ext ψ
  simp only [Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap]
  exact ⟨fun h => mem_groundSpace_of_cyclicBoundary_restrictions A P hCycle
      hLeftCanonical hRepresent hInjective h.1 h.2,
    fun h => ⟨groundSpace_inLeftGround A (n + 1) h,
      groundSpace_inRightGround A (n + 1) h⟩⟩

/-- Compression \(X\mapsto\sum_u P_{u+n}XP_u\) to the opposite cyclic corners.
Source: arXiv:1708.00029, Lemma bdcf. -/
def cyclicBoundaryProj [NeZero m] (P : ZMod m → Matrix (Fin D) (Fin D) ℂ) (n : ℕ)
    (X : Matrix (Fin D) (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  ∑ u : ZMod m, P (u + n) * X * P u

/-- Compression to opposite cyclic corners has the required boundary degree.
Source: arXiv:1708.00029, Lemma bdcf. -/
theorem cyclicBoundaryProj_mem [NeZero m]
    {P : ZMod m → Matrix (Fin D) (Fin D) ℂ}
    (hOrth : ∀ u v, P u * P v = if u = v then P u else 0)
    (n : ℕ) (X : Matrix (Fin D) (Fin D) ℂ) :
    cyclicBoundaryProj P n X ∈ cyclicBoundarySpace P n := by
  intro v
  have hL : P (v + n) * cyclicBoundaryProj P n X = P (v + n) * X * P v := by
    simp [cyclicBoundaryProj, Finset.mul_sum, ← Matrix.mul_assoc, hOrth]
  have hR : cyclicBoundaryProj P n X * P v = P (v + n) * X * P v := by
    simp [cyclicBoundaryProj, Finset.sum_mul, Matrix.mul_assoc, hOrth]
  exact hL.trans hR.symm

/-- Compression to opposite cyclic corners preserves the trace pairing with every matrix of
word degree \(n\). Source: arXiv:1708.00029, Lemma bdcf. -/
theorem trace_cyclicBoundaryProj_mul [NeZero m]
    {P : ZMod m → Matrix (Fin D) (Fin D) ℂ}
    (hOrth : ∀ u v, P u * P v = if u = v then P u else 0)
    (hSum : ∑ u : ZMod m, P u = 1) {n : ℕ} (X : Matrix (Fin D) (Fin D) ℂ)
    {Y : Matrix (Fin D) (Fin D) ℂ} (hY : Y ∈ cyclicMatrixSubspace P n) :
    Matrix.trace (cyclicBoundaryProj P n X * Y) = Matrix.trace (X * Y) := by
  have hTerm (u : ZMod m) :
      Matrix.trace (P (u + n) * X * P u * Y) = Matrix.trace (X * (P u * Y)) := by
    have hCorner : P u * Y * P (u + n) = P u * Y := by
      rw [hY u, Matrix.mul_assoc, hOrth, ite_eq_left rfl]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hCorner]
  simp only [cyclicBoundaryProj, Matrix.sum_mul, Matrix.trace_sum, hTerm]
  rw [← Matrix.trace_sum, ← Matrix.mul_sum, ← Matrix.sum_mul, hSum, Matrix.one_mul]

omit [DecidableEq α] [Fintype α] in
/-- Compression to opposite cyclic corners preserves every open-boundary MPS vector.
Source: Nachtergaele, arXiv:cond-mat/9410110, equations (3.10)--(3.11). -/
theorem groundSpaceMap_cyclicBoundaryProj [NeZero m]
    (A : MPTensor α (Fin D)) {P : ZMod m → Matrix (Fin D) (Fin D) ℂ}
    (hOrth : ∀ u v, P u * P v = if u = v then P u else 0)
    (hSum : ∑ u : ZMod m, P u = 1) (n : ℕ)
    (hWord : ∀ u (σ : Fin n → α),
      P u * Kraus.evalWord A (List.ofFn σ) =
        Kraus.evalWord A (List.ofFn σ) * P (u + n))
    (X : Matrix (Fin D) (Fin D) ℂ) :
    groundSpaceMap A n (cyclicBoundaryProj P n X) = groundSpaceMap A n X := by
  ext σ
  simp only [groundSpaceMap_apply, Matrix.trace_mul_comm (Kraus.evalWord A (List.ofFn σ))]
  exact trace_cyclicBoundaryProj_mul hOrth hSum X fun u => hWord u σ

omit [DecidableEq α] [Fintype α] in
/-- Every open-boundary MPS vector has a representative in its opposite cyclic degree.
Source: Nachtergaele, arXiv:cond-mat/9410110, equations (3.10)--(3.11). -/
theorem exists_cyclicBoundary_of_mem_groundSpace [Finite α] [NeZero m]
    (A : MPTensor α (Fin D)) (P : ZMod m → Matrix (Fin D) (Fin D) ℂ)
    (hOrth : ∀ u v, P u * P v = if u = v then P u else 0)
    (hSum : ∑ u : ZMod m, P u = 1) (n : ℕ)
    (hWord : ∀ u (σ : Fin n → α),
      P u * Kraus.evalWord A (List.ofFn σ) =
        Kraus.evalWord A (List.ofFn σ) * P (u + n))
    {ψ : NSiteSpace α n} (hψ : ψ ∈ groundSpace A n) :
    ∃ X ∈ cyclicBoundarySpace P n, groundSpaceMap A n X = ψ := by
  classical
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨X, rfl⟩ := LinearMap.mem_range.mp hψ
  exact ⟨_, cyclicBoundaryProj_mem hOrth n X,
    groundSpaceMap_cyclicBoundaryProj A hOrth hSum n hWord X⟩

omit [DecidableEq α] [Fintype α] in
/-- The boundary map is injective on a subspace whose adjoints are spanned by words.
The trace pairing tests each difference against its own adjoint.
Source: FNW92, Section 3; Nachtergaele, arXiv:cond-mat/9410110, equation (3.7). -/
theorem groundSpaceMap_injOn_of_adjoint_mem_wordSpan
    (A : MPTensor α (Fin D)) (n : ℕ)
    (S : Submodule ℂ (Matrix (Fin D) (Fin D) ℂ))
    (hAdjoint : ∀ X ∈ S, Xᴴ ∈ Kraus.wordSpan A n) :
    Set.InjOn (groundSpaceMap A n) (S : Set (Matrix (Fin D) (Fin D) ℂ)) := by
  intro X hX Y hY hXY
  have hΓ : groundSpaceMap A n (X - Y) = 0 := by
    rw [map_sub, hXY, sub_self]
  have hWord : Kraus.wordSpan A n ≤
      ((Matrix.traceLinearMap (Fin D) ℂ ℂ).comp (LinearMap.mulRight ℂ (X - Y))).ker := by
    rw [Kraus.wordSpan, Submodule.span_le]
    rintro _ ⟨σ, rfl⟩
    simpa [LinearMap.mem_ker, Matrix.traceLinearMap_apply, groundSpaceMap_apply] using
      congrArg (fun ψ => ψ σ) hΓ
  have hTrace : Matrix.trace ((X - Y)ᴴ * (X - Y)) = 0 :=
    hWord (hAdjoint (X - Y) (S.sub_mem hX hY))
  exact sub_eq_zero.mp (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hTrace)

/-- Taking the adjoint exchanges boundary and word cyclic degrees.
Source: arXiv:1708.00029, Lemma bdcf. -/
theorem conjTranspose_mem_cyclicMatrixSubspace_iff
    {P : ZMod m → Matrix (Fin D) (Fin D) ℂ}
    (hP : ∀ u, (P u).IsHermitian) {n : ℕ} {X : Matrix (Fin D) (Fin D) ℂ} :
    Xᴴ ∈ cyclicMatrixSubspace P n ↔ X ∈ cyclicBoundarySpace P n := by
  refine forall_congr' fun u => ?_
  rw [← Matrix.conjTranspose_inj, eq_comm]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, (hP u).eq,
    (hP (u + n)).eq]

omit [DecidableEq α] in
/-- Full spanning of the relevant cyclic degree gives the original one-step
intersection. Source: Nachtergaele, arXiv:cond-mat/9410110,
equations (3.10)--(3.11) and Lemma existenceinteraction. -/
theorem groundSpace_eq_restriction_intersection_of_cyclic_wordSpan [NeZero m]
    (A : MPTensor α (Fin D)) (P : ZMod m → Matrix (Fin D) (Fin D) ℂ)
    (hP : ∀ u, (P u).IsHermitian)
    (hOrth : ∀ u v, P u * P v = if u = v then P u else 0)
    (hSum : ∑ u : ZMod m, P u = 1)
    (hCycle : ∀ u i, P u * A i = A i * P (u + 1))
    (hLeftCanonical : ∑ i, (A i)ᴴ * A i = 1) {n : ℕ}
    (hSpan : Kraus.wordSpan A n = cyclicMatrixSubspace P n) :
    ((⨅ b : α, (groundSpace A (n + 1)).comap (restrictLastₗ b)) ⊓
      ⨅ a : α, (groundSpace A (n + 1)).comap (restrictFirstₗ a)) =
      groundSpace A (n + 2) := by
  classical
  apply groundSpace_eq_restriction_intersection_of_cyclicBoundary A P hCycle hLeftCanonical
  case hInjective =>
    exact groundSpaceMap_injOn_of_adjoint_mem_wordSpan A n _ fun X hX =>
      hSpan.symm ▸ (conjTranspose_mem_cyclicMatrixSubspace_iff hP).mpr hX
  case hRepresent =>
    exact fun ψ hψ => exists_cyclicBoundary_of_mem_groundSpace A P hOrth hSum (n + 1)
      (fun u σ => by
        simpa only [List.length_ofFn] using
          (evalWord_mem_cyclicMatrixSubspace A P hCycle (List.ofFn σ) u)) hψ

end MPSTensor
