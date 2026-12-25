/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.Periodic.Overlap.SectorMatch
public import TNLean.MPS.CanonicalForm.Periodic.CyclicSectors.PeriodicSectorDecomposition
import QICLean.Algebra.Combinatorics.FiniteCycleCoboundary
import QICLean.Algebra.Kronecker.PiTensorProductPhase
import TNLean.MPS.CanonicalForm.Periodic.Overlap.GlobalGauge
import TNLean.MPS.CanonicalForm.Periodic.Overlap.SectorContraction
import QICLean.Algebra.Word.OrderedProduct
import TNLean.MPS.CanonicalForm.Periodic.CyclicSectors.FixedAdjoint
import TNLean.MPS.CanonicalForm.Periodic.CyclicSectors.SectorLift
import TNLean.MPS.CanonicalForm.Periodic.Overlap.CornerContraction
import Mathlib.Analysis.Complex.Polynomial.Basic
import QICLean.Kraus.Transfer

/-!
# Cyclic corner-product transport

This module proves the concatenation, telescoping, and normalization identities
used to transport periodic corner products around a full cycle.
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder InnerProductSpace TensorProduct
open Filter Matrix Module

namespace MPSTensor

variable {α : Type*} [Fintype α] {D : ℕ}

omit [Fintype α] in
/-- Concatenating cyclic word segments multiplies their corner products in
cyclic order.

This is the word-level concatenation in arXiv:1708.00029, Appendix A,
lines 1041--1056. -/
lemma cornerProd_cyclicList_flatten_succ [Finite α]
    {m : ℕ} [NeZero m]
    (P : Fin m → MatrixAlg D) (A : MPTensor α (Fin D))
    (hP : ∀ u, IsOrthogonalProjection (P u))
    (segments : Fin m → List α)
    (hsegments : ∀ u, (segments u).length • (1 : Fin m) = 1)
    (u : Fin m) (n : ℕ) :
    cornerProd P A u (cyclicList segments u (n + 1)).flatten =
      (cyclicList (fun k => cornerProd P A k (segments k)) u (n + 1)).prod := by
  have : Fintype α := Fintype.ofFinite α
  induction n generalizing u with
  | zero => simp [cyclicList]
  | succ n ih =>
      rw [show n + 1 + 1 = (n + 1) + 1 by omega, cyclicList, List.flatten_cons,
        cornerProd_append P A hP u, hsegments u, ih (u + 1), cyclicList,
        List.prod_cons]
      rw [cyclicList, cyclicList]
      simp only [List.prod_cons]

/-- Supported corner implementers telescope across a cyclic ordered product.

This is the adjacent cancellation \(U_{v+1}^\dagger U_{v+1}=Q_{v+1}\)
in arXiv:1708.00029, Appendix A, lines 1041--1056. -/
private lemma cyclic_partial_isometry_prod_succ
    {m : ℕ} [NeZero m]
    (Q : Fin m → MatrixAlg D) (q : Fin m)
    (U R : Fin m → MatrixAlg D)
    (hU_star_U : ∀ u, (U u)ᴴ * U u = Q (u + q))
    (hR_right : ∀ u, R u * Q (u + 1 + q) = R u)
    (u : Fin m) (n : ℕ) :
    (cyclicList (fun k => U k * R k * (U (k + 1))ᴴ) u (n + 1)).prod =
      U u * (cyclicList R u (n + 1)).prod *
        (U (u + (n + 1) • (1 : Fin m)))ᴴ := by
  induction n generalizing u with
  | zero => simp [cyclicList]
  | succ n ih =>
      change
        (U u * R u * (U (u + 1))ᴴ ::
          cyclicList (fun k => U k * R k * (U (k + 1))ᴴ) (u + 1) (n + 1)).prod =
        U u * (R u :: cyclicList R (u + 1) (n + 1)).prod *
          (U (u + (n + 1 + 1) • (1 : Fin m)))ᴴ
      simp only [List.prod_cons]
      rw [ih (u + 1)]
      have hindex :
          u + (n + 1 + 1) • (1 : Fin m) =
            u + 1 + (n + 1) • (1 : Fin m) := by
        rw [add_nsmul, one_nsmul]
        abel
      rw [hindex]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (U (u + 1))ᴴ (U (u + 1)),
        hU_star_U (u + 1),
        ← Matrix.mul_assoc (R u) (Q (u + 1 + q)), hR_right u]

omit [Fintype α] in
/-- Translating the projection labels translates the starting label of a
corner product.

This is the fixed sector offset in arXiv:1708.00029, Appendix A,
equation `eq:vprop` and lines 1041--1056. -/
private lemma cornerProd_add_shift
    {m : ℕ} [NeZero m]
    (Q : Fin m → MatrixAlg D) (B : MPTensor α (Fin D))
    (q u : Fin m) (w : List α) :
    cornerProd (fun k => Q (k + q)) B u w =
      cornerProd Q B (u + q) w := by
  induction w generalizing u with
  | nil => rfl
  | cons i w ih =>
      simp only [cornerProd_cons, ih]
      congr 2
      abel

omit [Fintype α] in
/-- A cyclic chain of corner products transported by adjacent partial
isometries is the transport of the concatenated corner product.

This is the cancellation of adjacent implementers in arXiv:1708.00029,
Appendix A, lines 1041--1056. -/
lemma cyclic_transport_cornerProd_segments [Finite α]
    {m : ℕ} [NeZero m]
    (Q : Fin m → MatrixAlg D) (B : MPTensor α (Fin D)) (q : Fin m)
    (U : Fin m → MatrixAlg D)
    (hQ : ∀ k, IsOrthogonalProjection (Q k))
    (hQ_shift : ∀ k (i : α), Q k * B i = B i * Q (k + 1))
    (hU_star_U : ∀ k, (U k)ᴴ * U k = Q (k + q))
    (segments : Fin m → List α)
    (hsegments : ∀ k, (segments k).length • (1 : Fin m) = 1)
    (u : Fin m) (n : ℕ) :
    (cyclicList
        (fun k => U k * cornerProd Q B (k + q) (segments k) * (U (k + 1))ᴴ)
        u (n + 1)).prod =
      U u *
        cornerProd Q B (u + q) (cyclicList segments u (n + 1)).flatten *
          (U (u + (n + 1) • (1 : Fin m)))ᴴ := by
  have : Fintype α := Fintype.ofFinite α
  let S : Fin m → MatrixAlg D := fun k => Q (k + q)
  have hS : ∀ k, IsOrthogonalProjection (S k) := fun k => hQ (k + q)
  have hS_shift : ∀ k (i : α), S k * B i = B i * S (k + 1) := by
    intro k i
    change Q (k + q) * B i = B i * Q (k + 1 + q)
    rw [show k + 1 + q = k + q + 1 by abel]
    exact hQ_shift (k + q) i
  let R : Fin m → MatrixAlg D := fun k => cornerProd S B k (segments k)
  have hR_right : ∀ k, R k * S (k + 1) = R k := by
    intro k
    simpa only [R, hsegments k] using
      cornerProd_mul_finalCorner S B hS hS_shift k (segments k)
  have hconcat :=
    cornerProd_cyclicList_flatten_succ S B hS segments hsegments u n
  have hU_star_U' : ∀ k, (U k)ᴴ * U k = S (k + 0) := by
    intro k
    simpa only [S, add_zero] using hU_star_U k
  have hR_right' : ∀ k, R k * S (k + 1 + 0) = R k := by
    intro k
    simpa only [add_zero] using hR_right k
  have htransport :=
    cyclic_partial_isometry_prod_succ S (0 : Fin m) U R
      hU_star_U' hR_right' u n
  calc
    (cyclicList
        (fun k => U k * cornerProd Q B (k + q) (segments k) * (U (k + 1))ᴴ)
        u (n + 1)).prod =
        (cyclicList (fun k => U k * R k * (U (k + 1))ᴴ) u (n + 1)).prod := by
          apply congrArg List.prod
          apply congrArg (fun f => cyclicList f u (n + 1))
          funext k
          change U k * cornerProd Q B (k + q) (segments k) * (U (k + 1))ᴴ =
            U k * cornerProd S B k (segments k) * (U (k + 1))ᴴ
          rw [cornerProd_add_shift]
    _ = U u * (cyclicList R u (n + 1)).prod *
          (U (u + (n + 1) • (1 : Fin m)))ᴴ := htransport
    _ = U u * cornerProd S B u (cyclicList segments u (n + 1)).flatten *
          (U (u + (n + 1) • (1 : Fin m)))ᴴ := by rw [hconcat]
    _ = U u *
          cornerProd Q B (u + q) (cyclicList segments u (n + 1)).flatten *
            (U (u + (n + 1) • (1 : Fin m)))ᴴ := by
              rw [cornerProd_add_shift]

omit [Fintype α] in
/-- Splitting a transported corner segment at its first letter inserts the
adjacent partial isometry and cancels it at the internal corner.

This is one local cancellation in arXiv:1708.00029, Appendix A,
lines 1041--1056. -/
lemma transported_cornerProd_cons [Finite α]
    {m : ℕ} [NeZero m]
    (Q : Fin m → MatrixAlg D) (B : MPTensor α (Fin D)) (q : Fin m)
    (U : Fin m → MatrixAlg D)
    (hQ : ∀ k, IsOrthogonalProjection (Q k))
    (hU_star_U : ∀ k, (U k)ᴴ * U k = Q (k + q))
    (u : Fin m) (i : α) (w : List α) :
    U u * cornerProd Q B (u + q) (i :: w) * (U (u + 1))ᴴ =
      (U u * cornerLetter Q B (u + q) i * (U (u + 1))ᴴ) *
        (U (u + 1) * cornerProd Q B (u + 1 + q) w * (U (u + 1))ᴴ) := by
  have : Fintype α := Fintype.ofFinite α
  have hindex : u + q + 1 = u + 1 + q := by abel
  have hcorner :
      Q (u + 1 + q) * cornerProd Q B (u + 1 + q) w =
        cornerProd Q B (u + 1 + q) w :=
    corner_mul_cornerProd Q B (u + 1 + q) w (hQ (u + 1 + q))
  have hcorner' :
      Q (u + 1 + q) *
          (Q (u + 1 + q) *
            (cornerProd Q B (u + 1 + q) w * (U (u + 1))ᴴ)) =
        cornerProd Q B (u + 1 + q) w * (U (u + 1))ᴴ := by
    rw [← Matrix.mul_assoc, (hQ (u + 1 + q)).2]
    rw [← Matrix.mul_assoc, hcorner]
  simp only [cornerProd_cons, cornerLetter, Matrix.mul_assoc]
  rw [hindex]
  rw [← Matrix.mul_assoc (U (u + 1))ᴴ (U (u + 1))
    (cornerProd Q B (u + 1 + q) w * (U (u + 1))ᴴ)]
  rw [hU_star_U (u + 1)]
  rw [hcorner']

/-- Left-canonical normalization restricts to each one-site corner transition.

This is the norm identity used in arXiv:1708.00029, Appendix A,
lines 1082--1084. -/
lemma sum_cornerLetter_star_mul
    {m : ℕ} [NeZero m]
    (P : Fin m → MatrixAlg D) (A : MPTensor α (Fin D))
    (hP : ∀ k, IsOrthogonalProjection (P k))
    (htransfer : ∀ k, ∑ i, (A i)ᴴ * P k * A i = P (k + 1))
    (k : Fin m) :
    ∑ i, (cornerLetter P A k i)ᴴ * cornerLetter P A k i = P (k + 1) := by
  calc
    ∑ i, (cornerLetter P A k i)ᴴ * cornerLetter P A k i =
        ∑ i, P (k + 1) * ((A i)ᴴ * P k * A i) * P (k + 1) := by
          apply Finset.sum_congr rfl
          intro i _
          simp only [cornerLetter, Matrix.conjTranspose_mul, (hP k).1.eq,
            (hP (k + 1)).1.eq, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (P k) (P k) (A i * P (k + 1)), (hP k).2]
    _ = P (k + 1) * (∑ i, (A i)ᴴ * P k * A i) * P (k + 1) := by
      rw [Finset.mul_sum, Finset.sum_mul]
    _ = P (k + 1) := by
      rw [htransfer k, (hP (k + 1)).2]
      exact (hP (k + 1)).2

/-! ## Full-cycle sector-match contraction -/

section SectorMatchContraction

open MPTensor

omit [Fintype α] in
/-- Combining one letter and an `m * L`-letter gap word at every cyclic sector
matches the full-cycle corner product of `A` against the transported product of `B`. -/
private lemma combinedWord_corner_eq_transported
    [Finite α] {m : ℕ} [NeZero m]
    (P Q : Fin m → MatrixAlg D) (A B : MPTensor α (Fin D))
    (q' : Fin m) (U' : Fin m → MatrixAlg D) (c' : Fin m → ℂ) (L : ℕ)
    (hP_proj : ∀ u, IsOrthogonalProjection (P u))
    (hQ_proj : ∀ v, IsOrthogonalProjection (Q v))
    (hQ_shift : ∀ (v : Fin m) (i : α), Q v * B i = B i * Q (v + 1))
    (hU'_star_U : ∀ u, (U' u)ᴴ * U' u = Q (u + q'))
    (hBC : ∀ (u : Fin m) (w : List α), w.length = m →
      cornerProd P A u w = c' u • (U' u * cornerProd Q B (u + q') w * (U' u)ᴴ))
    (σ : Fin m → α) (ρ : Fin m → (Fin (m * L) → α)) :
    (List.ofFn (fun k => cornerLetter P A k (σ k) *
        cornerProd P A (k + 1) (List.ofFn (ρ k)))).prod =
      (c' 0) ^ (m * L + 1) •
        (List.ofFn (fun k =>
          (U' k * cornerLetter Q B (k + q') (σ k) * (U' (k + 1))ᴴ) *
            (U' (k + 1) * cornerProd Q B (k + 1 + q') (List.ofFn (ρ k)) *
              (U' (k + 1))ᴴ))).prod := by
  let segments (k : Fin m) : List α := σ k :: List.ofFn (ρ k)
  let combinedWord : List α := (cyclicList segments 0 m).flatten
  have hsegments : ∀ k : Fin m, (segments k).length • (1 : Fin m) = 1 := by
    intro k
    simp only [segments, List.length_cons, List.length_ofFn, add_nsmul, one_nsmul,
      mul_nsmul, nsmul_card_one_fin, nsmul_zero, zero_add]
  have hcombinedWord_length : combinedWord.length = (m * L + 1) * m := by
    simp only [combinedWord, cyclicList_zero_card_eq_ofFn, List.length_flatten,
      List.map_ofFn, List.sum_ofFn, segments]
    simp only [Function.comp_apply, List.length_cons, List.length_ofFn]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact Nat.mul_comm m (m * L + 1)
  have hm : m.pred + 1 = m := Nat.succ_pred_eq_of_pos (NeZero.pos m)
  have hcombinedWord_corner :
      cornerProd P A 0 combinedWord =
        (List.ofFn (fun k => cornerLetter P A k (σ k) *
          cornerProd P A (k + 1) (List.ofFn (ρ k)))).prod := by
    have hconcat :=
      cornerProd_cyclicList_flatten_succ P A hP_proj segments hsegments 0 m.pred
    rw [hm, cyclicList_zero_card_eq_ofFn, cyclicList_zero_card_eq_ofFn] at hconcat
    change cornerProd P A 0 (cyclicList segments 0 m).flatten = _
    rw [cyclicList_zero_card_eq_ofFn, hconcat]
    apply congrArg List.prod
    apply List.ofFn_inj.mpr
    funext k
    simp only [segments, cornerProd_cons, cornerLetter, Matrix.mul_assoc,
      corner_mul_cornerProd P A (k + 1) (List.ofFn (ρ k)) (hP_proj (k + 1))]
  have hBcombined :
      U' 0 * cornerProd Q B q' combinedWord * (U' 0)ᴴ =
        (List.ofFn (fun k =>
          (U' k * cornerLetter Q B (k + q') (σ k) * (U' (k + 1))ᴴ) *
            (U' (k + 1) * cornerProd Q B (k + 1 + q') (List.ofFn (ρ k)) *
              (U' (k + 1))ᴴ))).prod := by
    have hchain :=
      cyclic_transport_cornerProd_segments Q B q' U' hQ_proj hQ_shift
        hU'_star_U segments hsegments 0 m.pred
    rw [hm, nsmul_card_one_fin, zero_add] at hchain
    have hchain' :
        U' 0 * cornerProd Q B q' combinedWord * (U' 0)ᴴ =
          (cyclicList
            (fun k => U' k * cornerProd Q B (k + q') (segments k) *
              (U' (k + 1))ᴴ) 0 m).prod := by
      simpa only [combinedWord, zero_add] using hchain.symm
    rw [hchain', cyclicList_zero_card_eq_ofFn]
    apply congrArg List.prod
    apply List.ofFn_inj.mpr
    funext k
    exact transported_cornerProd_cons Q B q' U' hQ_proj hU'_star_U k
      (σ k) (List.ofFn (ρ k))
  rw [← hcombinedWord_corner, ← hBcombined]
  simpa only [zero_add] using
    cornerProd_blockMatch_partial_isometry_pow P Q A B q' U' c'
      hP_proj hQ_proj hQ_shift hU'_star_U hBC 0 (m * L)
      combinedWord hcombinedWord_length

/-- Contracting the ambient corner right inverses into every cyclic gap turns
the combined-word identity into an inserted-matrix product identity. -/
private lemma insertedProduct_eq_smul_of_cornerRightInverse
    {m : ℕ} [NeZero m]
    (P Q : Fin m → MatrixAlg D) (A B : MPTensor α (Fin D))
    (q' : Fin m) (U' : Fin m → MatrixAlg D) (c' : Fin m → ℂ)
    (L : ℕ) (hL_pos : 0 < L)
    (hP_proj : ∀ u, IsOrthogonalProjection (P u))
    (hQ_proj : ∀ v, IsOrthogonalProjection (Q v))
    (hQ_shift : ∀ (v : Fin m) (i : α), Q v * B i = B i * Q (v + 1))
    (hU'_star_U : ∀ u, (U' u)ᴴ * U' u = Q (u + q'))
    (hc'_norm : ∀ u, ‖c' u‖ = 1)
    (hBC : ∀ (u : Fin m) (w : List α), w.length = m →
      cornerProd P A u w = c' u • (U' u * cornerProd Q B (u + q') w * (U' u)ᴴ))
    (Ωhat : Fin m → MatrixAlg D → (Fin (m * L) → α) → ℂ)
    (hΩhat : ∀ (k : Fin m) (X : MatrixAlg D), P k * X * P k = X →
      ∑ ρ, Ωhat k X ρ • cornerProd P A k (List.ofFn ρ) = X)
    (σ : Fin m → α) (X : Fin m → MatrixAlg D)
    (hX : ∀ k, P (k + 1) * X k * P (k + 1) = X k) :
    (List.ofFn (fun k => cornerLetter P A k (σ k) * X k)).prod =
      ((c' 0) ^ (m * L + 1) * ∏ k : Fin m, ((c' (k + 1)) ^ L)⁻¹) •
        (List.ofFn (fun k =>
          (U' k * cornerLetter Q B (k + q') (σ k) * (U' (k + 1))ᴴ) * X k)).prod := by
  let T : Fin m → α → MatrixAlg D :=
    fun k i => U' k * cornerLetter Q B (k + q') i * (U' (k + 1))ᴴ
  let G : Fin m → (Fin (m * L) → α) → MatrixAlg D :=
    fun k ρ => U' k * cornerProd Q B (k + q') (List.ofFn ρ) * (U' k)ᴴ
  have hGapMatch : ∀ (k : Fin m) (ρ : Fin (m * L) → α),
      cornerProd P A k (List.ofFn ρ) = (c' k) ^ L • G k ρ := by
    intro k ρ
    have hL : L.pred + 1 = L := Nat.succ_pred_eq_of_pos hL_pos
    have hword : (List.ofFn ρ).length = (L.pred + 1) * m := by
      rw [List.length_ofFn, hL, Nat.mul_comm]
    simpa only [G, hL] using
      cornerProd_blockMatch_partial_isometry_pow P Q A B q' U' c'
        hP_proj hQ_proj hQ_shift hU'_star_U hBC k L.pred (List.ofFn ρ) hword
  have hc'_pow_ne : ∀ k : Fin m, (c' k) ^ L ≠ 0 := fun k =>
    pow_ne_zero _ (norm_ne_zero_iff.mp (by rw [hc'_norm k]; exact one_ne_zero))
  have hG_contraction : ∀ (k : Fin m) (Y : MatrixAlg D), P k * Y * P k = Y →
      ∑ ρ, Ωhat k Y ρ • G k ρ = ((c' k) ^ L)⁻¹ • Y := by
    intro k Y hY
    have hsolve : ∀ ρ, G k ρ = ((c' k) ^ L)⁻¹ • cornerProd P A k (List.ofFn ρ) := by
      intro ρ
      calc G k ρ = 1 • G k ρ := (one_smul ℂ _).symm
        _ = (((c' k) ^ L)⁻¹ * (c' k) ^ L) • G k ρ := by
          rw [inv_mul_cancel₀ (hc'_pow_ne k)]
        _ = ((c' k) ^ L)⁻¹ • ((c' k) ^ L • G k ρ) := by rw [smul_smul]
        _ = ((c' k) ^ L)⁻¹ • cornerProd P A k (List.ofFn ρ) := by rw [hGapMatch k ρ]
    simp_rw [hsolve, smul_smul]
    calc ∑ ρ, (Ωhat k Y ρ * ((c' k) ^ L)⁻¹) • cornerProd P A k (List.ofFn ρ)
        = ((c' k) ^ L)⁻¹ • ∑ ρ, Ωhat k Y ρ • cornerProd P A k (List.ofFn ρ) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun ρ _ => ?_
          rw [smul_smul]
          congr 1
          ring
      _ = ((c' k) ^ L)⁻¹ • Y := by rw [hΩhat k Y hY]
  let a : Fin m → ℂ := fun k => ((c' (k + 1)) ^ L)⁻¹
  let weight : (Fin m → (Fin (m * L) → α)) → ℂ :=
    fun ρ => ∏ k, Ωhat (k + 1) (X k) (ρ k)
  have hweighted :
      ∑ ρ, weight ρ •
          (List.ofFn (fun k => cornerLetter P A k (σ k) *
            cornerProd P A (k + 1) (List.ofFn (ρ k)))).prod =
        (c' 0) ^ (m * L + 1) •
          ∑ ρ, weight ρ •
            (List.ofFn (fun k => T k (σ k) * G (k + 1) (ρ k))).prod := by
    calc ∑ ρ, weight ρ •
            (List.ofFn (fun k => cornerLetter P A k (σ k) *
              cornerProd P A (k + 1) (List.ofFn (ρ k)))).prod
        = ∑ ρ, weight ρ • ((c' 0) ^ (m * L + 1) •
            (List.ofFn (fun k => T k (σ k) * G (k + 1) (ρ k))).prod) := by
          refine Finset.sum_congr rfl fun ρ _ => ?_
          rw [combinedWord_corner_eq_transported P Q A B q' U' c' L
            hP_proj hQ_proj hQ_shift hU'_star_U hBC σ ρ]
      _ = (c' 0) ^ (m * L + 1) •
            ∑ ρ, weight ρ •
              (List.ofFn (fun k => T k (σ k) * G (k + 1) (ρ k))).prod := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun ρ _ =>
            smul_comm (weight ρ) ((c' 0) ^ (m * L + 1)) _
  have hleft :=
    cornerProd_contraction P A (m * L) Ωhat σ X (fun k => hΩhat (k + 1) (X k) (hX k))
  have hright :=
    ofFn_contraction
      (fun k => T k (σ k)) (fun k => a k • X k)
      (fun k ρ => G (k + 1) ρ) (fun k _ ρ => Ωhat (k + 1) (X k) ρ)
      (fun k => hG_contraction (k + 1) (X k) (hX k))
  change ∑ ρ, weight ρ •
      (List.ofFn (fun k => cornerLetter P A k (σ k) *
        cornerProd P A (k + 1) (List.ofFn (ρ k)))).prod =
    (List.ofFn (fun k => cornerLetter P A k (σ k) * X k)).prod at hleft
  change ∑ ρ, weight ρ •
      (List.ofFn (fun k => T k (σ k) * G (k + 1) (ρ k))).prod =
    (List.ofFn (fun k => T k (σ k) * (a k • X k))).prod at hright
  rw [hleft, hright] at hweighted
  have hfactor :
      (List.ofFn (fun k => T k (σ k) * (a k • X k))).prod =
        (∏ k, a k) • (List.ofFn (fun k => T k (σ k) * X k)).prod := by
    simpa only [mul_smul_comm] using
      List.prod_ofFn_smul a (fun k => T k (σ k) * X k)
  rw [hfactor] at hweighted
  simpa only [smul_smul] using hweighted

/-- Extract per-sector unit phases `κ` (with `∏ κ = 1`) and a global unit phase
`ξ` from the cyclic tensor-product proportionality and left-canonical norms. -/
private lemma exists_unit_phase_and_kappa_of_tprod_eq_smul
    {m : ℕ} [NeZero m]
    (P : Fin m → MatrixAlg D) (A : MPTensor α (Fin D))
    (T : Fin m → α → MatrixAlg D) (z : ℂ)
    (hz_norm : ‖z‖ = 1)
    (hP_ne : ∀ k, P k ≠ 0)
    (hAcorner_norm : ∀ k, ∑ i, (cornerLetter P A k i)ᴴ * cornerLetter P A k i = P (k + 1))
    (hT_norm : ∀ k, ∑ i, (T k i)ᴴ * T k i = P (k + 1))
    (hresult : ∀ σ : Fin m → α,
      (⨂ₜ[ℂ] k : Fin m, cornerLetter P A k (σ k)) =
        z • (⨂ₜ[ℂ] k : Fin m, T k (σ k))) :
    ∃ (ξ : ℂ) (κ : Fin m → ℂ),
      ‖ξ‖ = 1 ∧ (∀ k, ‖κ k‖ = 1) ∧ (∏ k, κ k = 1) ∧
      ∀ k i, cornerLetter P A k i = (κ k * ξ) • T k i := by
  have hz : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz_norm]; exact one_ne_zero)
  obtain ⟨ξ, hξ_pow⟩ := IsAlgClosed.exists_pow_nat_eq (k := ℂ) z (NeZero.pos m)
  have hT_nonzero : ∀ k, ∃ i, T k i ≠ 0 := by
    intro k
    by_contra h
    have hzeroT : ∀ i, T k i = 0 := fun i => not_ne_iff.mp ((not_exists.mp h) i)
    have hzero : P (k + 1) = 0 := by symm; simpa [hzeroT] using hT_norm k
    exact hP_ne (k + 1) hzero
  let ref : Fin m → α := fun k => (hT_nonzero k).choose
  have href_ne : ∀ k, T k (ref k) ≠ 0 := fun k => (hT_nonzero k).choose_spec
  have hentry : ∀ k, ∃ r c : Fin D, T k (ref k) r c ≠ 0 := by
    intro k
    by_contra h
    have hzeroEntry : ∀ r c, T k (ref k) r c = 0 :=
      fun r c => not_ne_iff.mp ((not_exists.mp (not_exists.mp h r)) c)
    exact href_ne k (Matrix.ext fun r c => hzeroEntry r c)
  let r : Fin m → Fin D := fun k => (hentry k).choose
  let s : Fin m → Fin D := fun k => (hentry k).choose_spec.choose
  have href_entry : ∀ k, T k (ref k) (r k) (s k) ≠ 0 :=
    fun k => (hentry k).choose_spec.choose_spec
  obtain ⟨κ, hκ_prod, hκ⟩ :=
    PiTensorProduct.exists_kappa_product_one_of_tprod_eq_root_smul
      (fun k i => cornerLetter P A k i) T z ξ hz hξ_pow ref r s href_entry hresult
  let γ : Fin m → ℂ := fun k => κ k * ξ
  have hnorm_matrix : ∀ k, P (k + 1) = (star (γ k) * γ k) • P (k + 1) := by
    intro k
    calc P (k + 1)
        = ∑ i, (cornerLetter P A k i)ᴴ * cornerLetter P A k i := (hAcorner_norm k).symm
      _ = ∑ i, (γ k • T k i)ᴴ * (γ k • T k i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hκ k i]
      _ = (star (γ k) * γ k) • ∑ i, (T k i)ᴴ * T k i := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Matrix.conjTranspose_smul, smul_mul_smul_comm]
      _ = (star (γ k) * γ k) • P (k + 1) := by rw [hT_norm]
  have hP_entry : ∀ k, ∃ r c : Fin D, P k r c ≠ 0 := by
    intro k
    by_contra h
    have hzeroEntry : ∀ r c, P k r c = 0 :=
      fun r c => not_ne_iff.mp ((not_exists.mp (not_exists.mp h r)) c)
    exact hP_ne k (Matrix.ext fun r c => hzeroEntry r c)
  have hγ_star_mul : ∀ k, star (γ k) * γ k = 1 := by
    intro k
    obtain ⟨rk, ck, hPk⟩ := hP_entry (k + 1)
    have heq := congrArg (fun M : MatrixAlg D => M rk ck) (hnorm_matrix k)
    simp only [Matrix.smul_apply, smul_eq_mul] at heq
    apply mul_right_cancel₀ hPk
    simpa only [one_mul] using heq.symm
  have hγ_norm : ∀ k, ‖γ k‖ = 1 := by
    intro k
    have hnorm := congrArg norm (hγ_star_mul k)
    simp only [norm_mul, norm_star, norm_one] at hnorm
    nlinarith [norm_nonneg (γ k)]
  have hξ_norm : ‖ξ‖ = 1 := by
    have hpow_norm := congrArg norm hξ_pow
    rw [norm_pow, hz_norm] at hpow_norm
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg ξ) (NeZero.ne m)).mp hpow_norm
  have hκ_norm : ∀ k, ‖κ k‖ = 1 := fun k => by
    simpa only [γ, norm_mul, hξ_norm, mul_one] using hγ_norm k
  exact ⟨ξ, κ, hξ_norm, hκ_norm, hκ_prod, hκ⟩

omit [Fintype α] in
/-- Telescope the per-sector unit phases `κ` (with `∏ κ = 1`) into a single
global unitary gauge `Uglob` intertwining `A` and `B` up to the global phase `ξ`. -/
private lemma exists_globalGauge_of_cyclic_corner_proportional
    {m : ℕ} [NeZero m]
    (P Q : Fin m → MatrixAlg D) (A B : MPTensor α (Fin D))
    (q' : Fin m) (U' : Fin m → MatrixAlg D) (ξ : ℂ) (κ : Fin m → ℂ)
    (hP_proj : ∀ u, IsOrthogonalProjection (P u))
    (hQ_proj : ∀ v, IsOrthogonalProjection (Q v))
    (hP_sum : ∑ k, P k = 1) (hQ_sum : ∑ k, Q k = 1)
    (hP_shift : ∀ (u : Fin m) (i : α), P u * A i = A i * P (u + 1))
    (hQ_shift : ∀ (v : Fin m) (i : α), Q v * B i = B i * Q (v + 1))
    (hU'_corner : ∀ u, U' u = P u * U' u * Q (u + q'))
    (hU'_star_U : ∀ u, (U' u)ᴴ * U' u = Q (u + q'))
    (hU'_U_star : ∀ u, U' u * (U' u)ᴴ = P u)
    (hκ_norm : ∀ k, ‖κ k‖ = 1) (hκ_prod : ∏ k, κ k = 1)
    (hκ : ∀ k i, cornerLetter P A k i =
      (κ k * ξ) • (U' k * cornerLetter Q B (k + q') i * (U' (k + 1))ᴴ)) :
    ∃ (Uglob : MatrixAlg D),
      Uglob * Uglobᴴ = 1 ∧
      Uglobᴴ * Uglob = 1 ∧
      ∀ i, A i = ξ • (Uglob * B i * Uglobᴴ) := by
  have hA_cyclic : ∀ i, A i = ∑ k, P k * A i * P (k + 1) := by
    intro i
    calc A i = (∑ k, P k) * A i := by rw [hP_sum, Matrix.one_mul]
      _ = ∑ k, P k * A i := by rw [Finset.sum_mul]
      _ = ∑ k, P k * A i * P (k + 1) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hP_shift k i, Matrix.mul_assoc, (hP_proj (k + 1)).2]
  have hB_cyclic : ∀ i, B i = ∑ k, Q k * B i * Q (k + 1) := by
    intro i
    calc B i = (∑ k, Q k) * B i := by rw [hQ_sum, Matrix.one_mul]
      _ = ∑ k, Q k * B i := by rw [Finset.sum_mul]
      _ = ∑ k, Q k * B i * Q (k + 1) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hQ_shift k i, Matrix.mul_assoc, (hQ_proj (k + 1)).2]
  let κB : Fin m → ℂ := fun v => κ (v - q')
  have hκB_norm : ∀ v, ‖κB v‖ = 1 := fun v => hκ_norm (v - q')
  have hκB_prod : ∏ v, κB v = 1 := by
    change (∏ v, κ (v - q')) = 1
    convert (Equiv.prod_comp (Equiv.subRight q') κ).trans hκ_prod using 1
    rfl
  obtain ⟨φ, hφ_norm, hφ⟩ :=
    Fin.exists_complex_unit_cyclic_coboundary_shift_of_prod_eq_one
      κB hκB_norm hκB_prod q'
  have hφ_ne : ∀ v, φ v ≠ 0 := fun v =>
    norm_ne_zero_iff.mp (by rw [hφ_norm v]; exact one_ne_zero)
  have hφ_star : ∀ v, star (φ v) = (φ v)⁻¹ := by
    intro v
    apply mul_right_cancel₀ (hφ_ne v)
    rw [inv_mul_cancel₀ (hφ_ne v)]
    have hnormSq := Complex.normSq_eq_conj_mul_self (z := φ v)
    rw [Complex.normSq_eq_norm_sq, hφ_norm v, one_pow] at hnormSq
    convert hnormSq.symm using 1; norm_num [Complex.star_def]
  let V : Fin m → MatrixAlg D := fun v => φ v • U' (v - q')
  have hV_corner : ∀ v, V v = P (v - q') * V v * Q v := by
    intro v
    have hindex : v - q' + q' = v := by abel
    simp only [V, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc U' (v - q') = P (v - q') * U' (v - q') * Q (v - q' + q') := hU'_corner (v - q')
      _ = P (v - q') * U' (v - q') * Q v := by rw [hindex]
  have hV_star_V : ∀ v, (V v)ᴴ * V v = Q v := by
    intro v
    have hindex : v - q' + q' = v := by abel
    simp only [V, Matrix.conjTranspose_smul, smul_mul_smul_comm,
      hφ_star, inv_mul_cancel₀ (hφ_ne v), one_smul]
    rw [hU'_star_U, hindex]
  have hV_V_star : ∀ v, V v * (V v)ᴴ = P (v - q') := by
    intro v
    simp only [V, Matrix.conjTranspose_smul, smul_mul_smul_comm]
    have hunit : φ v * star (φ v) = 1 := by rw [hφ_star, mul_inv_cancel₀ (hφ_ne v)]
    rw [hunit, one_smul, hU'_U_star]
  have hphase : ∀ u, φ (u + q') * star (φ (u + q' + 1)) = κ u := by
    intro u
    rw [hφ_star]
    have hcob := hφ u
    change κ (u + q' - q') = φ (u + q') * (φ (u + q' + 1))⁻¹ at hcob
    convert hcob.symm using 1; abel_nf
  have hprop : ∀ (u : Fin m) (i : α),
      P u * A i * P (u + 1) =
        ξ • (V (u + q') * (Q (u + q') * B i * Q (u + q' + 1)) *
          (V (u + q' + 1))ᴴ) := by
    intro u i
    have hindex₀ : u + q' - q' = u := by abel
    have hindex₁ : u + q' + 1 - q' = u + 1 := by abel
    have hVprod :
        V (u + q') * cornerLetter Q B (u + q') i * (V (u + q' + 1))ᴴ =
          κ u • (U' u * cornerLetter Q B (u + q') i * (U' (u + 1))ᴴ) := by
      simp only [V, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, hindex₀, hindex₁]
      rw [mul_comm (star (φ (u + q' + 1))) (φ (u + q')), hphase]
    change cornerLetter P A u i =
      ξ • (V (u + q') * cornerLetter Q B (u + q') i * (V (u + q' + 1))ᴴ)
    rw [hκ u i, hVprod, smul_smul]
    congr 1
    ring
  obtain ⟨hU, hconj⟩ := globalGauge_mem_unitaryGroup_and_conj hP_sum hQ_proj hQ_sum
    hV_corner hV_V_star hA_cyclic hB_cyclic hprop
  exact ⟨_, Matrix.mem_unitaryGroup_iff.1 hU, Matrix.mem_unitaryGroup_iff'.1 hU, hconj⟩

/-- Transported corner letters inherit the left-canonical sum-of-squares norm
identity from the `B` corner letters. -/
private lemma sum_transportedCornerLetter_star_mul
    {m : ℕ} [NeZero m]
    (P Q : Fin m → MatrixAlg D) (B : MPTensor α (Fin D))
    (q' : Fin m) (U' : Fin m → MatrixAlg D)
    (hQ_proj : ∀ v, IsOrthogonalProjection (Q v))
    (hU'_corner : ∀ u, U' u = P u * U' u * Q (u + q'))
    (hU'_star_U : ∀ u, (U' u)ᴴ * U' u = Q (u + q'))
    (hU'_U_star : ∀ u, U' u * (U' u)ᴴ = P u)
    (hQcorner_norm : ∀ k,
      ∑ i, (cornerLetter Q B k i)ᴴ * cornerLetter Q B k i = Q (k + 1))
    (k : Fin m) :
    ∑ i, (U' k * cornerLetter Q B (k + q') i * (U' (k + 1))ᴴ)ᴴ *
      (U' k * cornerLetter Q B (k + q') i * (U' (k + 1))ᴴ) = P (k + 1) := by
  have hU_Q : U' (k + 1) * Q (k + 1 + q') = U' (k + 1) := by
    calc U' (k + 1) * Q (k + 1 + q')
        = (P (k + 1) * U' (k + 1) * Q (k + 1 + q')) * Q (k + 1 + q') := by
          rw [← hU'_corner (k + 1)]
      _ = P (k + 1) * U' (k + 1) * Q (k + 1 + q') := by
          rw [Matrix.mul_assoc, (hQ_proj (k + 1 + q')).2]
      _ = U' (k + 1) := (hU'_corner (k + 1)).symm
  calc ∑ i, (U' k * cornerLetter Q B (k + q') i * (U' (k + 1))ᴴ)ᴴ *
          (U' k * cornerLetter Q B (k + q') i * (U' (k + 1))ᴴ)
      = ∑ i, U' (k + 1) * ((cornerLetter Q B (k + q') i)ᴴ *
          cornerLetter Q B (k + q') i) * (U' (k + 1))ᴴ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (U' k)ᴴ (U' k), hU'_star_U k,
          ← Matrix.mul_assoc (Q (k + q')) (cornerLetter Q B (k + q') i) (U' (k + 1))ᴴ]
        have hQcorner :
            Q (k + q') * cornerLetter Q B (k + q') i = cornerLetter Q B (k + q') i := by
          simp only [cornerLetter, ← Matrix.mul_assoc, (hQ_proj (k + q')).2]
        rw [hQcorner]
    _ = U' (k + 1) * (∑ i, (cornerLetter Q B (k + q') i)ᴴ *
          cornerLetter Q B (k + q') i) * (U' (k + 1))ᴴ := by
        rw [Finset.mul_sum, Finset.sum_mul]
    _ = U' (k + 1) * Q (k + 1 + q') * (U' (k + 1))ᴴ := by
        rw [hQcorner_norm]; congr 2; abel_nf
    _ = P (k + 1) := by rw [hU_Q, hU'_U_star]

/-- Full-cycle contraction step for periodic-overlap Case 3.

At this point the sector transport has already been abstracted into
`hBlockMatch`, so this contraction step is no longer the per-step
eq:blockedABprop staircase identification (lines 985--1002). What is still
needed is the contraction argument around the whole cycle, arXiv:1708.00029,
Appendix A lines 1023--1117:

* For each sector `u`, Lemma bdcf normality gives a repetition length `N₀` after
  which the blocked product F_u (eq:Fu, lines 1026--1030) is injective, with a
  right inverse Ω_u (eq:Omegauprop, lines 1035--1040).
* Concatenating and applying the Ω_u inverses contracts the repeated products to
  per-site proportionality A_u^i = κ_v · e^{iη/m} · B_v^i (eq:resultprop/
  eq:thetaACprop, lines 1063--1076).
* The phase bookkeeping is load-bearing: ∏_v κ_v = 1 (eq:prodkappaprop, line
  1079) and |κ_v| = 1 from ‖Σ_i A_u^{i†} A_u^i‖ = 1 (lines 1082--1084), so
  κ_v = e^{iθ_v} with Σ_v θ_v = 0; choosing φ_v with θ_v = φ_v − φ_{v+1}
  (lines 1093--1102) telescopes the per-sector phases into a single global phase
  ξ = η/m and a single global unitary U = Σ_u e^{iφ_{u+q}} P_u U_{u+q} Q_{u+q}
  (eq:result and lines 1110--1117), giving A^i = e^{iξ} U B^i U†.

The cyclic offset `q` records the fixed displacement between matched sector orbits:
`hBlockMatch` pairs sector `u` of `A` with sector `u + q` of `B`. Every sector
is nonempty and left-canonical, by `IsCyclicSectorDecomp.dim_ne_zero` and
`IsCyclicSectorDecomp.isLeftCanonical_blocks`. Finally, `hA_lc` and `hB_lc` normalize the original
tensors; comparing the resulting norm identities is what forces the gauge phases
produced by the contraction to have unit modulus.

The available chain inputs are `blockDecompositionMap` /
`Kraus.IsNBlkInjective.exists_rightInverse` in `QICLean/Kraus/Injectivity.lean`
(realizing Ω_u for a chosen injective word length) and the two-site
proportionality theorem `tensor_proportional` in `TNLean/MPS/Tensor/Words/OneSidedInverse.lean`.
The finite-cycle phase choice in lines 1093--1102 is now isolated as
`Fin.exists_complex_unit_cyclic_coboundary_of_prod_eq_one`; the
offset-indexed form needed for the sector match `(u, u + q)` is
`Fin.exists_complex_unit_cyclic_coboundary_shift_of_prod_eq_one`.
The product-one scalar extraction in lines 1072--1080 is isolated as
`PiTensorProduct.exists_kappa_product_one_of_tprod_eq_root_smul`.
The `m`-factor cyclic contraction below produces the uniform product-tensor
identity and the unit-modulus
normalization of the resulting sector phases; after that, the algebraic scalar
extraction and the phase-coboundary lemma perform the κ/θ/φ telescoping. See
docs/paper-gaps/dccsp17_periodic_overlap_route_alignment.tex. -/
lemma sectorTensor_proportional_of_blockedMatch
    (A B : MPTensor α (Fin D))
    {m : ℕ} [NeZero m]
    (hA_lc : IsLeftCanonical A) (hB_lc : IsLeftCanonical B)
    {dimA dimB : Fin m → ℕ}
    (blocksA :
      (k : Fin m) → MPTensor (Fin m → α) (Fin (dimA k)))
    (blocksB :
      (k : Fin m) → MPTensor (Fin m → α) (Fin (dimB k)))
    {PA PB : Fin m → MatrixAlg D}
    {φA : (k : Fin m) →
      Matrix (Fin (dimA k)) (Fin (dimA k)) ℂ ≃ₗ[ℂ] cornerSubmodule (PA k)}
    {φB : (k : Fin m) →
      Matrix (Fin (dimB k)) (Fin (dimB k)) ℂ ≃ₗ[ℂ] cornerSubmodule (PB k)}
    (hA_cyclic : IsCyclicSectorDecompWith A blocksA PA φA)
    (hB_cyclic : IsCyclicSectorDecompWith B blocksB PB φB)
    (hA_letter : ∀ k (i : Fin m → α),
      (φA k (blocksA k i)).val = PA k * (Kraus.block A m) i * PA k)
    (hB_letter : ∀ k (i : Fin m → α),
      (φB k (blocksB k i)).val = PB k * (Kraus.block B m) i * PB k)
    (q : Fin m)
    (hBlockMatch : ∀ u : Fin m,
      ∃ (hdim : dimA u = dimB (u + q)),
        GaugePhaseEquiv
          (cast (congr_arg
            (fun n ↦ MPTensor (Fin m → α) (Fin n)) hdim)
            (blocksA u))
          (blocksB (u + q)))
    (hNormal : ∀ u, Kraus.IsNormal (blocksA u)) :
    ∃ (ξ : ℂ) (Uglob : MatrixAlg D),
      ‖ξ‖ = 1 ∧
      Uglob * Uglobᴴ = 1 ∧
      Uglobᴴ * Uglob = 1 ∧
      ∀ i, A i = ξ • (Uglob * B i * Uglobᴴ) := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · exact ⟨1, 1, by simp, Subsingleton.elim _ _, Subsingleton.elim _ _,
      fun _ ↦ Subsingleton.elim _ _⟩
  have : NeZero D := ⟨hD.ne'⟩
  have hA_blocks_lc :=
    IsCyclicSectorDecomp.isLeftCanonical_blocks hA_lc ⟨PA, φA, hA_cyclic⟩
  have hB_blocks_lc :=
    IsCyclicSectorDecomp.isLeftCanonical_blocks hB_lc ⟨PB, φB, hB_cyclic⟩
  have hNondeg := IsCyclicSectorDecomp.dim_ne_zero ⟨PA, φA, hA_cyclic⟩
  obtain ⟨L, hL_pos, Ω, hΩ⟩ :=
    exists_common_sectorDecompositionMaps_of_isNormal blocksA hNormal
  rcases hA_cyclic with
    ⟨hPA_proj, hPA_sum, hPA_shift, _, _, _, hφA_mul, hφA_star⟩
  rcases hB_cyclic with
    ⟨hPB_proj, hPB_sum, hPB_shift, _, _, _, hφB_mul, hφB_star⟩
  have hCornerData : ∀ u : Fin m,
      ∃ (U : MatrixAlg D) (c : ℂ),
        U = PA u * U * PB (u + q) ∧ Uᴴ * U = PB (u + q) ∧
        U * Uᴴ = PA u ∧ ‖c‖ = 1 ∧
        ∀ i : (Fin m → α), (φA u (blocksA u i)).val =
          c • (U * (φB (u + q) (blocksB (u + q) i)).val * Uᴴ) := by
    intro u
    obtain ⟨hdim, hMatch⟩ := hBlockMatch u
    have : NeZero (dimA u) := ⟨hNondeg u⟩
    exact exists_ambient_corner_gauge_of_gaugePhase
      (blocksA u) (blocksB (u + q)) hdim (PA u) (PB (u + q))
      (φA u) (φB (u + q)) (hPA_proj u) (hPB_proj (u + q))
      (hφA_mul u) (hφB_mul (u + q)) (hφA_star u) (hφB_star (u + q))
      (hA_blocks_lc u) (hB_blocks_lc (u + q)) (hNormal u) hMatch
  let P : Fin m → MatrixAlg D := fun u => PA (-u)
  let Q : Fin m → MatrixAlg D := fun v => PB (-v)
  let q' : Fin m := -q
  let U' : Fin m → MatrixAlg D := fun u => (hCornerData (-u)).choose
  let c' : Fin m → ℂ := fun u => (hCornerData (-u)).choose_spec.choose
  have hP_proj : ∀ u, IsOrthogonalProjection (P u) := fun u => hPA_proj (-u)
  have hQ_proj : ∀ v, IsOrthogonalProjection (Q v) := fun v => hPB_proj (-v)
  have hP_shift : ∀ (u : Fin m) (i : α), P u * A i = A i * P (u + 1) := by
    intro u i
    have h := offDiag_shift_of_adjoint_cyclic_shift A hA_lc hPA_proj hPA_shift (-(u + 1)) i
    have hindex : -(u + 1) + 1 = -u := by abel
    rwa [hindex] at h
  have hQ_shift : ∀ (v : Fin m) (i : α), Q v * B i = B i * Q (v + 1) := by
    intro v i
    have h := offDiag_shift_of_adjoint_cyclic_shift B hB_lc hPB_proj hPB_shift (-(v + 1)) i
    have hindex : -(v + 1) + 1 = -v := by abel
    rwa [hindex] at h
  have hU'_corner : ∀ u, U' u = P u * U' u * Q (u + q') := fun u => by
    have hindex : -(u + q') = -u + q := by simp only [q']; abel
    change U' u = PA (-u) * U' u * PB (-(u + q'))
    rw [hindex]
    exact (hCornerData (-u)).choose_spec.choose_spec.1
  have hU'_star_U : ∀ u, (U' u)ᴴ * U' u = Q (u + q') := fun u => by
    have hindex : -(u + q') = -u + q := by simp only [q']; abel
    change (U' u)ᴴ * U' u = PB (-(u + q'))
    rw [hindex]
    exact (hCornerData (-u)).choose_spec.choose_spec.2.1
  have hU'_U_star : ∀ u, U' u * (U' u)ᴴ = P u :=
    fun u => (hCornerData (-u)).choose_spec.choose_spec.2.2.1
  have hc'_norm : ∀ u, ‖c' u‖ = 1 :=
    fun u => (hCornerData (-u)).choose_spec.choose_spec.2.2.2.1
  have hBC : ∀ (u : Fin m) (w : List α), w.length = m →
      cornerProd P A u w = c' u • (U' u * cornerProd Q B (u + q') w * (U' u)ᴴ) := by
    intro u w hw
    induction w using List.ofFnRec with
    | _ n σ =>
      simp only [List.length_ofFn] at hw
      subst n
      rw [cornerProd_eq_blockDiagCorner P A hP_proj hP_shift,
        cornerProd_eq_blockDiagCorner Q B hQ_proj hQ_shift]
      have hindex : -(u + q') = -u + q := by simp only [q']; abel
      change PA (-u) * (Kraus.block A m) σ * PA (-u) =
        c' u • (U' u * (PB (-(u + q')) * (Kraus.block B m) σ * PB (-(u + q'))) * (U' u)ᴴ)
      rw [hindex, ← hA_letter (-u) σ, ← hB_letter (-u + q) σ]
      exact (hCornerData (-u)).choose_spec.choose_spec.2.2.2.2 σ
  obtain ⟨Ωhat, hΩhat⟩ :=
    exists_ambientCornerRightInverse_of_sectorRightInverse
      P A (fun u => blocksA (-u)) (fun u => φA (-u)) hP_proj hP_shift
      (fun u => hφA_mul (-u)) (fun u => hA_letter (-u)) L hL_pos
      (fun u => Ω (-u)) (fun u => hΩ (-u))
  let T : Fin m → α → MatrixAlg D :=
    fun k i => U' k * cornerLetter Q B (k + q') i * (U' (k + 1))ᴴ
  let z : ℂ := (c' 0) ^ (m * L + 1) * ∏ k : Fin m, ((c' (k + 1)) ^ L)⁻¹
  have hP_U : ∀ k, P k * U' k = U' k := fun k => by
    calc P k * U' k = P k * (P k * U' k * Q (k + q')) := by rw [← hU'_corner k]
      _ = P k * U' k * Q (k + q') := by
        rw [← Matrix.mul_assoc (P k) (P k * U' k) (Q (k + q')),
          ← Matrix.mul_assoc (P k) (P k) (U' k), (hP_proj k).2]
      _ = U' k := (hU'_corner k).symm
  have hUstar_P : ∀ k, (U' k)ᴴ * P k = (U' k)ᴴ := fun k => by
    simpa only [Matrix.conjTranspose_mul, (hP_proj k).1.eq] using
      congrArg (fun M : MatrixAlg D => Mᴴ) (hP_U k)
  have hresult : ∀ σ : Fin m → α,
      (⨂ₜ[ℂ] k : Fin m, cornerLetter P A k (σ k)) =
        z • (⨂ₜ[ℂ] k : Fin m, T k (σ k)) :=
    fun σ => piTensorProduct_eq_smul_of_corner_cyclic_products
      P (fun k => cornerLetter P A k (σ k)) (fun k => T k (σ k)) z hP_proj
      (fun k => by simp only [cornerLetter, ← Matrix.mul_assoc, (hP_proj k).2])
      (fun k => by simp only [cornerLetter, Matrix.mul_assoc, (hP_proj (k + 1)).2])
      (fun k => by simp only [T, ← Matrix.mul_assoc, hP_U])
      (fun k => by simp only [T, Matrix.mul_assoc, hUstar_P])
      (fun X hX => insertedProduct_eq_smul_of_cornerRightInverse P Q A B q' U' c' L hL_pos
        hP_proj hQ_proj hQ_shift hU'_star_U hc'_norm hBC Ωhat hΩhat σ X hX)
  have hAcorner_norm : ∀ k, ∑ i, (cornerLetter P A k i)ᴴ * cornerLetter P A k i = P (k + 1) :=
    fun k => sum_cornerLetter_star_mul P A hP_proj (fun j => by
      have h := hPA_shift (-(j + 1))
      have hsource : -(j + 1) + 1 = -j := by abel
      change Kraus.mapLM (fun i => (A i)ᴴ) (PA (-(j + 1) + 1)) = PA (-(j + 1)) at h
      rw [hsource] at h
      simpa only [Kraus.transferMap_apply, Matrix.conjTranspose_conjTranspose, P] using h) k
  have hQcorner_norm : ∀ k, ∑ i, (cornerLetter Q B k i)ᴴ * cornerLetter Q B k i = Q (k + 1) :=
    fun k => sum_cornerLetter_star_mul Q B hQ_proj (fun j => by
      have h := hPB_shift (-(j + 1))
      have hsource : -(j + 1) + 1 = -j := by abel
      change Kraus.mapLM (fun i => (B i)ᴴ) (PB (-(j + 1) + 1)) = PB (-(j + 1)) at h
      rw [hsource] at h
      simpa only [Kraus.transferMap_apply, Matrix.conjTranspose_conjTranspose, Q] using h) k
  have hT_norm : ∀ k, ∑ i, (T k i)ᴴ * T k i = P (k + 1) :=
    sum_transportedCornerLetter_star_mul P Q B q' U' hQ_proj
      hU'_corner hU'_star_U hU'_U_star hQcorner_norm
  have hz_norm : ‖z‖ = 1 := by
    simp only [z, norm_mul, norm_pow, hc'_norm, one_pow, one_mul, norm_prod, norm_inv,
      inv_one, Finset.prod_const_one]
  have hP_ne : ∀ k, P k ≠ 0 := by
    intro k hPk
    have : NeZero (dimA (-k)) := ⟨hNondeg (-k)⟩
    have hPAk : PA (-k) = 0 := hPk
    have hval : (φA (-k) (1 : MatrixAlg (dimA (-k)))).val = 0 := by
      simpa only [hPAk, zero_mul, mul_zero] using
        (φA (-k) (1 : MatrixAlg (dimA (-k)))).property.symm
    have hφ : φA (-k) (1 : MatrixAlg (dimA (-k))) = φA (-k) 0 := by
      rw [map_zero]; exact Subtype.ext hval
    exact one_ne_zero ((φA (-k)).injective hφ)
  obtain ⟨ξ, κ, hξ_norm, hκ_norm, hκ_prod, hκ⟩ :=
    exists_unit_phase_and_kappa_of_tprod_eq_smul P A T z hz_norm hP_ne
      hAcorner_norm hT_norm hresult
  have hP_sum : ∑ k, P k = 1 := by
    change (∑ k, PA (-k)) = 1
    convert (Equiv.sum_comp (Equiv.neg (Fin m)) PA).trans hPA_sum using 1; rfl
  have hQ_sum : ∑ k, Q k = 1 := by
    change (∑ k, PB (-k)) = 1
    convert (Equiv.sum_comp (Equiv.neg (Fin m)) PB).trans hPB_sum using 1; rfl
  obtain ⟨Uglob, hU1, hU2, hU3⟩ :=
    exists_globalGauge_of_cyclic_corner_proportional P Q A B q' U' ξ κ
      hP_proj hQ_proj hP_sum hQ_sum hP_shift hQ_shift
      hU'_corner hU'_star_U hU'_U_star hκ_norm hκ_prod hκ
  exact ⟨ξ, Uglob, hξ_norm, hU1, hU2, hU3⟩

end SectorMatchContraction

end MPSTensor
