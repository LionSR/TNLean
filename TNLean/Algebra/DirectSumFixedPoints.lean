/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.FixedPoint.DirectSum.DirectSumKraus
import QICLean.Channel.FixedPoint.Algebra.AbstractAlgebra
import QICLean.Channel.FixedPoint.DirectSum.TraceNonincreasingDirectSum
import QICLean.Channel.FixedPoint.MeanErgodic.MeanErgodicAdjoint
import QICLean.Channel.Schwarz.TwoPositive

/-!
# Channels whose fixed points generate the algebra

Let `F` be a trace-preserving completely positive endomorphism of a finite direct sum of matrix
algebras, and suppose that the products of `L` fixed points of `F`, for some `L > 0`, span the whole
algebra. Then `F` is the identity.

The products themselves need not be fixed. Since they span the identity, `F` has a positive definite
fixed point `ρ`. The fixed points of the trace adjoint of `F` then form a `*`-algebra `B`, and `F`
is a map of left and of right `B`-modules. Hence `ρ B` consists of fixed points of `F`, and by
comparing dimensions `ρ B` is the space `V` of all fixed points. From `B V ⊆ V = ρ B` every product
of `L` elements of `V` lies in `ρ ^ L B`, so the products of `L` fixed points span a space whose
dimension is at most `dim B = dim V`.

## Main results

* `Matrix.IsKrausDirectSumMap.eq_id_of_span_prod_eq_top`: the statement above.

## References

* M. Wolf, *Quantum Channels & Operations: Guided Tour*, Theorem 6.12 and Theorem 6.14.
* [Cirac--Perez-Garcia--Schuch--Verstraete 2017] arXiv:1606.00608, Appendix C.4,
  lines 1980--1995.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace Matrix

/-- A linear map and its trace adjoint have kernels of the same dimension. -/
theorem finrank_ker_traceAdjointMap {n : Type*} [Fintype n]
    (E : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    Module.finrank ℂ (LinearMap.ker (traceAdjointMap E)) = Module.finrank ℂ (LinearMap.ker E) := by
  classical
  let b := Matrix.stdBasis ℂ n n
  let bT := b.reindex (Equiv.prodComm n n)
  have hrange : Module.finrank ℂ (LinearMap.range (traceAdjointMap E)) =
      Module.finrank ℂ (LinearMap.range E) := by
    have h₁ := Matrix.rank_eq_finrank_range_toLin (LinearMap.toMatrix bT bT (traceAdjointMap E))
      bT bT
    have h₂ := Matrix.rank_eq_finrank_range_toLin (LinearMap.toMatrix b b E) b b
    rw [Matrix.toLin_toMatrix] at h₁ h₂
    rw [← h₁, ← h₂, traceAdjointMap_toMatrix_transpose, Matrix.rank_transpose]
  have h₁ := (traceAdjointMap E).finrank_range_add_finrank_ker
  have h₂ := E.finrank_range_add_finrank_ker
  omega

/-- Let the positive trace-preserving map `G` have a positive definite fixed point, and let its
trace adjoint satisfy the Schwarz inequality. A space of matrices which contains all fixed points
of `G` and is spanned by products of `L` fixed points consists of fixed points.

Source: arXiv:1606.00608, Appendix C.4, lines 1980--1995, where the density-block description of
Wolf, Theorem 6.14, is used instead of the comparison of dimensions. -/
theorem apply_eq_self_of_le_span_prod {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (hG : IsPositiveMap G) (hTP : IsTracePreservingMap G)
    (hE : IsSchwarzMap (traceAdjointMap G)) {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) (hGρ : G ρ = ρ)
    {A : Submodule ℂ (Matrix n n ℂ)} (hGA : ∀ X, G X = X → X ∈ A) (L : ℕ)
    (hA : A ≤ Submodule.span ℂ
      {P | ∃ l : List (Matrix n n ℂ), l.length = L ∧ (∀ X ∈ l, G X = X) ∧ P = l.prod})
    {X : Matrix n n ℂ} (hX : X ∈ A) : G X = X := by
  let E := traceAdjointMap G
  let V := LinearMap.ker (G - LinearMap.id)
  let B := LinearMap.ker (E - LinearMap.id)
  have hV : ∀ {X}, X ∈ V ↔ G X = X := by simp [V, sub_eq_zero]
  have hB : ∀ {X}, X ∈ B ↔ E X = X := by simp [B, sub_eq_zero]
  have hE1 : E 1 = 1 := isTracePreservingMap_iff_traceAdjointMap_one.1 hTP
  have hmd : ∀ {Y}, E Y = Y → Y ∈ SchwarzMap.multiplicativeDomain E := fun hY ↦
    SchwarzMap.mem_multiplicativeDomain_of_mem_fixedPoints E hG.traceAdjointMap hE hρ
      ((congrArg (· ρ) (traceAdjointMap_traceAdjointMap G)).trans hGρ) hY
  -- `G` is a map of left and of right `B`-modules.
  have hleft : ∀ {Y}, E Y = Y → ∀ X, G (Y * X) = Y * G X := fun {Y} hY X ↦ by
    refine Matrix.ext_iff_trace_mul_right.mpr fun Z ↦ ?_
    rw [Matrix.trace_mul_comm, ← trace_traceAdjointMap_mul, Matrix.mul_assoc Y,
      Matrix.trace_mul_comm Y, Matrix.mul_assoc, Matrix.trace_mul_comm (G X),
      ← trace_traceAdjointMap_mul, (hmd hY).1 Z, hY, Matrix.mul_assoc]
  have hright : ∀ {Y}, E Y = Y → ∀ X, G (X * Y) = G X * Y := fun {Y} hY X ↦ by
    refine Matrix.ext_iff_trace_mul_right.mpr fun Z ↦ ?_
    rw [Matrix.trace_mul_comm, ← trace_traceAdjointMap_mul, Matrix.mul_assoc (G X),
      Matrix.trace_mul_comm (G X), ← trace_traceAdjointMap_mul, (hmd hY).2 Z, hY,
      Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.trace_mul_comm]
  have hρu : IsUnit ρ := hρ.isUnit
  have hinj : ∀ k, Function.Injective (LinearMap.mulLeft ℂ (ρ ^ k)) := fun k Y Z h ↦
    (hρu.pow k).mul_right_injective h
  have hid : traceAdjointMap (LinearMap.id : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) = LinearMap.id :=
    LinearMap.ext fun Y ↦ Matrix.ext_iff_trace_mul_right.mpr fun Z ↦ trace_traceAdjointMap_mul _ Y Z
  have hfin : ∀ k, Module.finrank ℂ (B.map (LinearMap.mulLeft ℂ (ρ ^ k))) = Module.finrank ℂ V :=
    fun k ↦ (Submodule.equivMapOfInjective _ (hinj k) B).finrank_eq.symm.trans (by
      have h := finrank_ker_traceAdjointMap (G - LinearMap.id)
      rwa [traceAdjointMap_sub, hid] at h)
  -- Every fixed point of `G` is of the form `ρ Y` with `Y ∈ B`.
  have hVB : B.map (LinearMap.mulLeft ℂ (ρ ^ 1)) = V := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ (hfin 1)
    rintro _ ⟨Y, hY, rfl⟩
    rw [hV, LinearMap.mulLeft_apply, pow_one, hright (hB.1 hY), hGρ]
  have hprod : ∀ l : List (Matrix n n ℂ), (∀ X ∈ l, G X = X) →
      l.prod ∈ B.map (LinearMap.mulLeft ℂ (ρ ^ l.length)) := fun l ↦ by
    induction l using List.reverseRecOn with
    | nil => exact fun _ ↦ ⟨1, hB.2 hE1, by simp⟩
    | append_singleton l X ih =>
      intro h
      obtain ⟨Y, hY, hYl⟩ := ih fun Z hZ ↦ h Z (by simp [hZ])
      have hX : Y * X ∈ V := by
        rw [hV, hleft (hB.1 hY), h X (by simp)]
      obtain ⟨Z, hZ, hZX⟩ := hVB ▸ hX
      refine ⟨Z, hZ, ?_⟩
      simp only [LinearMap.mulLeft_apply, pow_one] at hYl hZX ⊢
      rw [List.prod_append, List.prod_singleton, ← hYl, Matrix.mul_assoc, ← hZX, List.length_append,
        List.length_singleton, pow_succ, Matrix.mul_assoc]
  have hAB : A ≤ B.map (LinearMap.mulLeft ℂ (ρ ^ L)) :=
    hA.trans (Submodule.span_le.2 (by rintro _ ⟨l, rfl, hl, rfl⟩; exact hprod l hl))
  have hVA : V = A := Submodule.eq_of_le_of_finrank_le (fun X hX ↦ hGA X (hV.1 hX))
    ((Submodule.finrank_mono hAB).trans (hfin L).le)
  exact hV.1 (hVA ▸ hX)

/-- **Channels whose fixed points generate the algebra.** Let `F` be a trace-preserving completely
positive endomorphism of a finite direct sum of matrix algebras. If the products of `L > 0` members
of a family of fixed points span the algebra, then `F` is the identity.

Source: arXiv:1606.00608, Appendix C.4, lines 1974--1995. -/
theorem IsKrausDirectSumMap.eq_id_of_span_prod_eq_top {ι J : Type*} [Fintype ι] [DecidableEq ι]
    {n : ι → Type*} [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
    {F : (∀ k, Matrix (n k) (n k) ℂ) →ₗ[ℂ] (∀ k, Matrix (n k) (n k) ℂ)}
    (hF : IsKrausDirectSumMap F) (hTP : IsTracePreservingDirectSumMap F)
    (V : J → ∀ k, Matrix (n k) (n k) ℂ) (hV : ∀ j, F (V j) = V j) {L : ℕ} (hL : 0 < L)
    (hspan : Submodule.span ℂ (Set.range fun w : Fin L → J ↦
      (List.ofFn fun t ↦ V (w t)).prod) = ⊤) :
    F = LinearMap.id := by
  have hpos : IsPositiveDirectSumMap F := fun _ hA ↦ hF.map_posSemidef hA
  obtain ⟨ρ, hρ, hFρ⟩ := hpos.exists_posDef_fixedFamily_of_fixed_product_span hTP V L hL hV
    (hspan ▸ Submodule.mem_top)
  have hlist : ∀ l : List (∀ k, Matrix (n k) (n k) ℂ),
      directSumDiagonalEmbedding l.prod = (l.map directSumDiagonalEmbedding).prod := fun l ↦ by
    induction l with
    | nil => exact Matrix.blockDiagonal'_one
    | cons X l ih => rw [List.prod_cons, directSumDiagonalEmbedding_mul, ih]; rfl
  refine LinearMap.ext fun X ↦ (directSumExtension_embedding_eq_self_iff F X).1 ?_
  refine apply_eq_self_of_le_span_prod hpos.directSumExtension_isPositiveMap
    hTP.directSumExtension_isTracePreservingMap
    (IsSchwarzDirectSumMap.traceAdjointMap_directSumExtension_isSchwarzMap hpos
      (hF.directSumTraceAdjointMap_isSchwarz hTP))
    (directSumDiagonalEmbedding_posDef hρ) ((directSumExtension_embedding_eq_self_iff F ρ).2 hFρ)
    (A := LinearMap.range directSumDiagonalEmbedding)
    (fun Y hY ↦ ⟨_, by rwa [directSumExtension_apply] at hY⟩) L ?_ ⟨X, rfl⟩
  rw [LinearMap.range_eq_map, ← hspan, Submodule.map_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
  refine ⟨_, by simp, ?_, hlist _⟩
  simp only [List.map_ofFn, List.mem_ofFn, forall_exists_index]
  rintro _ t rfl
  exact (directSumExtension_embedding_eq_self_iff F _).2 (hV _)

end Matrix
