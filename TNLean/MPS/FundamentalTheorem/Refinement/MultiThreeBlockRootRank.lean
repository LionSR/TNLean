/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.KrausMap.KrausAction
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.RingTheory.FiniteLength
import Mathlib.RingTheory.PiTensorProduct
import QICLean.Algebra.Matrix.MatrixAux

/-!
# Single-block `(d - 1, 1)`-compressed expansion and projection invariance

Contains the single-block `(d - 1, 1)`-compressed expansion (`d ≥ 3`),
subspace rank-nullity (`Submodule.finrank_map_add_finrank_inf_ker`), and projection invariance
(`Channel.lower_eq_zero_of_proj_invariant`) feeding `QuarticWordExpansion` and `QuarticRootRank`
for de las Cuevas--Cirac--Schuch--Pérez-García, arXiv:1708.00029, Theorem 4.1, lines 715--818.
Multi-block lifting and faithful channel bounds for block dimensions `≤ 4` (including `≤ 3`) are
established in `QuarticRootRank`.

**Scope restriction (single-block `(d - 1, 1)`-compressed subspaces):** Proves square
invertibility (`Matrix.exists_isUnit_mem_sq_of_compressed_pred_one`) and step-two subspace-product
expansion (`Matrix.finrank_le_finrank_mul_add_mul_of_compressed_pred_one`) for irreducible
`(d - 1, 1)`-compressed matrix subspaces (`d ≥ 3`); see
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

@[expose] public section

open Module (finrank)
open Submodule (finrank_mono mem_map mem_map_of_mem mul_mem_mul mem_sup_left mem_sup_right)
open LinearMap (ker range mem_ker)
open scoped Matrix BigOperators Pointwise

/-! ## Section 1: Single-block subspace-product expansion -/

namespace Submodule

/-- Rank-nullity on a finite-dimensional subspace:
`finrank K (M.map f) + finrank K (M ⊓ ker f) = finrank K M`. -/
theorem finrank_map_add_finrank_inf_ker {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K W] (f : V →ₗ[K] W)
    (M : Submodule K V) :
    finrank K (M.map f) + finrank K (M ⊓ ker f : Submodule K V) = finrank K M := by
  have hEq : (ker (f.comp M.subtype)).map M.subtype = M ⊓ ker f := by
    ext x; simp [mem_ker, Submodule.mem_inf]; tauto
  rw [← hEq, Submodule.finrank_map_subtype_eq,
    ← show range (f.comp M.subtype) = M.map f by rw [LinearMap.range_comp, M.range_subtype]]
  exact LinearMap.finrank_range_add_finrank_ker _

end Submodule

section SingleBlockExpansion
namespace Matrix

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev Vec (n : ℕ) := Fin n → ℂ
private abbrev IsIrrSub {n : ℕ} (S : Submodule ℂ (Mat n)) : Prop :=
  ∀ W : Submodule ℂ (Vec n), (∀ M ∈ S, ∀ v ∈ W, M *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤
private abbrev IsBlkZero {m : ℕ} (S : Submodule ℂ (Mat (m + 1))) : Prop :=
  ∀ M ∈ S, ∀ i j : Fin m, M i.castSucc j.castSucc = 0
private def uLin {m : ℕ} : Mat (m + 1) →ₗ[ℂ] Vec m :=
  ⟨⟨fun M i => M i.castSucc (Fin.last m), fun _ _ => rfl⟩, fun _ _ => rfl⟩
private def vLin {m : ℕ} : Mat (m + 1) →ₗ[ℂ] Vec m :=
  ⟨⟨fun M j => M (Fin.last m) j.castSucc, fun _ _ => rfl⟩, fun _ _ => rfl⟩
private lemma uLin_apply {m} (M : Mat (m + 1)) (i) : uLin M i = M i.castSucc (Fin.last m) := rfl
private lemma vLin_apply {m} (M : Mat (m + 1)) (j) : vLin M j = M (Fin.last m) j.castSucc := rfl

private def conjAlgEquiv {n : ℕ} (u : (Mat n)ˣ) : Mat n ≃ₐ[ℂ] Mat n :=
  AlgEquiv.ofLinearEquiv ⟨⟨⟨fun M => ↑u⁻¹ * M * u,
    fun _ _ => by simp [mul_add, add_mul]⟩, fun _ _ => by simp⟩,
    fun M => u * M * ↑u⁻¹, fun _ => by simp [mul_assoc],
    fun _ => by simp [mul_assoc]⟩ (fun _ _ => by simp [mul_assoc])

private theorem compressed_mul_tl {m : ℕ} {X Y : Mat (m + 1)}
    (hX : ∀ i j : Fin m, X i.castSucc j.castSucc = 0)
    (hY : ∀ i j : Fin m, Y i.castSucc j.castSucc = 0) (i j : Fin m) :
    (X * Y) i.castSucc j.castSucc = uLin X i * vLin Y j := by
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]; simp [hX, hY, uLin_apply, vLin_apply]

private theorem compressed_std_u_v_surj {m : ℕ} (hm : 1 ≤ m)
    {S₀ : Submodule ℂ (Mat (m + 1))} (hIrr : IsIrrSub S₀) (hBlk : IsBlkZero S₀) :
    S₀.map uLin = ⊤ ∧ S₀.map vLin = ⊤ := by
  refine ⟨by_contra fun hne => ?_, by_contra fun hne => ?_⟩
  · let πu : Vec (m + 1) →ₗ[ℂ] Vec m :=
      ⟨⟨fun x i => x i.castSucc, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    let W := (S₀.map uLin).comap πu
    rcases hIrr W (fun M hM x _ => by
      change πu (M *ᵥ x) ∈ S₀.map uLin
      rw [show πu (M *ᵥ x) = x (Fin.last m) • uLin M from funext fun i => by
        simp only [πu, LinearMap.coe_mk, AddHom.coe_mk, mulVec, dotProduct, Fin.sum_univ_castSucc,
          hBlk M hM, zero_mul, Finset.sum_const_zero, zero_add, Pi.smul_apply, smul_eq_mul,
          uLin_apply]; ring]
      exact (S₀.map uLin).smul_mem _ (mem_map_of_mem hM)) with hbot | htop
    · have hMem : (Pi.single (Fin.last m) (1 : ℂ) : Vec (m + 1)) ∈ W := by
        change πu _ ∈ S₀.map uLin; convert (S₀.map uLin).zero_mem using 1
        exact funext fun i => Pi.single_eq_of_ne (Fin.castSucc_ne_last i) _
      have h0 := congrFun ((Submodule.mem_bot (R := ℂ)).mp (hbot ▸ hMem)) (Fin.last m)
      simp at h0
    · exact hne <| eq_top_iff.mpr fun y _ => by
        simpa [W, πu] using (htop ▸ Submodule.mem_top : Fin.snoc (α := fun _ => ℂ) y 0 ∈ W)
  · obtain ⟨φ, hφne, hφker⟩ :=
      (S₀.map vLin).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hne)
    let a : Vec m := fun j => φ (Pi.single j 1); let x : Vec (m + 1) := Fin.snoc a 0
    have hφdot (w : Vec m) : w ⬝ᵥ a = φ w := by
      conv_rhs => rw [show w = ∑ j : Fin m, w j • Pi.single j (1 : ℂ) from
        funext fun k => by simp [Finset.sum_apply, Pi.single_apply]]
      rw [map_sum]; simp [dotProduct, a, smul_eq_mul]
    have hx0 : x ≠ 0 := fun h0 => hφne <| LinearMap.ext fun w => by
      simp [← hφdot w, show a = 0 from funext fun i => by simpa [x] using congrFun h0 i.castSucc]
    have h1 := finrank_span_singleton (K := ℂ) hx0
    rcases hIrr (ℂ ∙ x) (fun M hM _ hv => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
      have hMx : M *ᵥ x = 0 := funext <| Fin.lastCases (by
        rw [mulVec, dotProduct, Fin.sum_univ_castSucc]
        simp only [x, Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero, Pi.zero_apply]
        change vLin M ⬝ᵥ a = 0; rw [hφdot]; exact mem_ker.mp (hφker (mem_map_of_mem hM)))
        (fun i => by rw [mulVec, dotProduct, Fin.sum_univ_castSucc]; simp [x, hBlk M hM])
      rw [mulVec_smul, hMx, smul_zero]; exact Submodule.zero_mem _) with h | h
    · rw [h] at h1; simp [finrank_bot] at h1
    · rw [h] at h1; simp [finrank_top] at h1; omega

private theorem compressed_std_exists_isUnit_mem_sq {m : ℕ} (hm : 2 ≤ m)
    {S₀ : Submodule ℂ (Mat (m + 1))} (hIrr : IsIrrSub S₀) (hBlk : IsBlkZero S₀) :
    ∃ G ∈ (S₀ * S₀ : Submodule ℂ (Mat (m + 1))), IsUnit G := by
  obtain ⟨hUtop, hVtop⟩ := compressed_std_u_v_surj (by omega) hIrr hBlk
  choose A hAS hAu using fun i : Fin m =>
    mem_map.mp (hUtop ▸ Submodule.mem_top : Pi.single i (1 : ℂ) ∈ S₀.map uLin)
  choose B hBS hBv using fun j : Fin m =>
    mem_map.mp (hVtop ▸ Submodule.mem_top : Pi.single j (1 : ℂ) ∈ S₀.map vLin)
  let α : Vec m := fun i => A i (Fin.last m) (Fin.last m)
  let β : Vec m := fun j => B j (Fin.last m) (Fin.last m)
  let p (X : Mat (m + 1)) := X (Fin.last m) (Fin.last m) - α ⬝ᵥ uLin X
  let q (Y : Mat (m + 1)) := Y (Fin.last m) (Fin.last m) - vLin Y ⬝ᵥ β
  let H₀ : Mat (m + 1) := ∑ i : Fin m, A i * B i
  have hH₀S : H₀ ∈ S₀ * S₀ := Submodule.sum_mem _ fun i _ => mul_mem_mul (hAS i) (hBS i)
  let L : Mat (m + 1) := Matrix.of fun r c =>
    if r = Fin.last m then Fin.snoc (α := fun _ => ℂ) (-α) 1 c else (1 : Mat _) r c
  let R : Mat (m + 1) := Matrix.of fun r c =>
    if c = Fin.last m then Fin.snoc (α := fun _ => ℂ) (-β) 1 r else (1 : Mat _) r c
  have hLX {X : Mat (m + 1)} (hX : X ∈ S₀) (r c : Fin (m + 1)) : (L * X) r c =
      Fin.lastCases (Fin.lastCases (p X) (vLin X) c)
        (fun i => Fin.lastCases (uLin X i) (fun _ => 0) c) r := by
    have hlast (c) : (L * X) (Fin.last m) c = X (Fin.last m) c - α ⬝ᵥ fun i => X i.castSucc c := by
      simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, L, Matrix.of_apply, ite_true,
        Fin.snoc_castSucc, Fin.snoc_last, one_mul, Pi.neg_apply, neg_mul, dotProduct,
        Finset.sum_neg_distrib]
      exact neg_add_eq_sub _ _
    have hcast (i : Fin m) (c) : (L * X) i.castSucc c = X i.castSucc c := by
      simp only [Matrix.mul_apply, L, Matrix.of_apply, Fin.castSucc_ne_last, ite_false,
        Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine Fin.lastCases ?_ (fun i => ?_) r <;> refine Fin.lastCases ?_ (fun j => ?_) c <;>
      simp only [hlast, hcast, Fin.lastCases_last, Fin.lastCases_castSucc]
    · rfl
    · simp only [hBlk X hX, dotProduct, mul_zero, Finset.sum_const_zero, sub_zero, vLin_apply]
    · rfl
    · exact hBlk X hX i j
  have hYR {Y : Mat (m + 1)} (hY : Y ∈ S₀) (r c : Fin (m + 1)) : (Y * R) r c =
      Fin.lastCases (Fin.lastCases (q Y) (vLin Y) c)
        (fun i => Fin.lastCases (uLin Y i) (fun _ => 0) c) r := by
    have hlast (r) : (Y * R) r (Fin.last m) =
        Y r (Fin.last m) - (fun j => Y r j.castSucc) ⬝ᵥ β := by
      simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, R, Matrix.of_apply, ite_true,
        Fin.snoc_castSucc, Fin.snoc_last, mul_one, Pi.neg_apply, mul_neg, dotProduct,
        Finset.sum_neg_distrib]
      exact neg_add_eq_sub _ _
    have hcast (r) (j : Fin m) : (Y * R) r j.castSucc = Y r j.castSucc := by
      simp only [Matrix.mul_apply, R, Matrix.of_apply, Fin.castSucc_ne_last, ite_false,
        Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    refine Fin.lastCases ?_ (fun i => ?_) r <;> refine Fin.lastCases ?_ (fun j => ?_) c <;>
      simp only [hlast, hcast, Fin.lastCases_last, Fin.lastCases_castSucc]
    · rfl
    · rfl
    · simp only [hBlk Y hY, dotProduct, zero_mul, Finset.sum_const_zero, sub_zero, uLin_apply]
    · exact hBlk Y hY i j
  have hLXYR {X Y : Mat (m + 1)} (hX : X ∈ S₀) (hY : Y ∈ S₀) :
      L * (X * Y) * R = diagonal (Fin.snoc (α := fun _ => ℂ) 0 (vLin X ⬝ᵥ uLin Y)) +
        vecMulVec (Fin.snoc (uLin X) (p X)) (Fin.snoc (vLin Y) (q Y)) := by
    rw [show L * (X * Y) * R = (L * X) * (Y * R) by simp [mul_assoc]]
    ext r c; refine Fin.lastCases ?_ (fun i => ?_) r <;> refine Fin.lastCases ?_ (fun j => ?_) c
    · simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, hLX hX, hYR hY, Fin.lastCases_last,
        Fin.lastCases_castSucc, Matrix.add_apply, diagonal_apply_eq, vecMulVec_apply, Fin.snoc_last,
        dotProduct]
    · simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, hLX hX, hYR hY, Fin.lastCases_last,
        Fin.lastCases_castSucc, mul_zero, Finset.sum_const_zero, zero_add, Matrix.add_apply,
        diagonal_apply_ne _ (Fin.castSucc_ne_last j).symm, vecMulVec_apply, Fin.snoc_last,
        Fin.snoc_castSucc]
    · simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, hLX hX, hYR hY, Fin.lastCases_last,
        Fin.lastCases_castSucc, zero_mul, Finset.sum_const_zero, zero_add, Matrix.add_apply,
        diagonal_apply_ne _ (Fin.castSucc_ne_last i), vecMulVec_apply, Fin.snoc_last,
        Fin.snoc_castSucc]
    · simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, hLX hX, hYR hY, Fin.lastCases_last,
        Fin.lastCases_castSucc, zero_mul, Finset.sum_const_zero, zero_add, Matrix.add_apply,
        diagonal_apply, Fin.snoc_castSucc, Pi.zero_apply, ite_self, vecMulVec_apply]
  by_contra! hNoUnit
  have hDetSq {P : Mat (m + 1)} (hP : P ∈ S₀ * S₀) : P.det = 0 := by
    have h := hNoUnit P hP; rwa [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at h
  have hLH₀R_eq : L * H₀ * R = diagonal (Fin.snoc (α := fun _ => ℂ) (fun _ => 1) 0) := by
    have hdiag : L * H₀ * R = diagonal (Fin.snoc (α := fun _ => ℂ) (fun _ => 1)
        ((L * H₀ * R) (Fin.last m) (Fin.last m))) := by
      have hsum : L * H₀ * R = ∑ k : Fin m, L * (A k * B k) * R := by
        simp [H₀, Finset.mul_sum, Finset.sum_mul]
      have hpA (k) : p (A k) = 0 := by simp [p, hAu, dotProduct, Pi.single_apply, α]
      have hqB (k) : q (B k) = 0 := by simp [q, hBv, dotProduct, Pi.single_apply, β]
      ext r c; refine Fin.lastCases ?_ (fun i => ?_) r <;> refine Fin.lastCases ?_ (fun j => ?_) c
      · simp
      · rw [hsum, Matrix.sum_apply, diagonal_apply_ne _ (Fin.castSucc_ne_last j).symm]
        exact Finset.sum_eq_zero fun k _ => by
          simp only [hLXYR (hAS k) (hBS k), Matrix.add_apply, diagonal_apply_ne _
            (Fin.castSucc_ne_last j).symm, vecMulVec_apply, Fin.snoc_last, hpA k, zero_mul,
            add_zero]
      · rw [hsum, Matrix.sum_apply, diagonal_apply_ne _ (Fin.castSucc_ne_last i)]
        exact Finset.sum_eq_zero fun k _ => by
          simp only [hLXYR (hAS k) (hBS k), Matrix.add_apply,
            diagonal_apply_ne _ (Fin.castSucc_ne_last i), vecMulVec_apply, Fin.snoc_last, hqB k,
            mul_zero, add_zero]
      · simp only [hsum, Matrix.sum_apply, hLXYR (hAS _) (hBS _), Matrix.add_apply, diagonal_apply,
          vecMulVec_apply, Fin.castSucc_inj, Fin.snoc_castSucc, Pi.zero_apply, ite_self, zero_add,
          hAu, hBv, Pi.single_apply]
        by_cases hij : i = j <;> simp [hij]
    have hdet : (L * H₀ * R).det = 0 := by simp [det_mul, hDetSq hH₀S]
    rw [hdiag, det_diagonal, Fin.prod_univ_castSucc] at hdet
    simp only [Fin.snoc_castSucc, Finset.prod_const_one, Fin.snoc_last, one_mul] at hdet
    rwa [hdet] at hdiag
  have hProd (X Y : Mat (m + 1)) (hX : X ∈ S₀) (hY : Y ∈ S₀) :
      vLin X ⬝ᵥ uLin Y + p X * q Y = 0 := by
    let e₀ := vLin X ⬝ᵥ uLin Y; let e := e₀ + p X * q Y; let s := vLin Y ⬝ᵥ uLin X
    by_contra he0
    obtain ⟨t, ht0, htd⟩ : ∃ t : ℂ, t ≠ 0 ∧ t * e + s * e₀ ≠ 0 :=
      if h1 : e + s * e₀ = 0 then ⟨2, two_ne_zero, by
        rwa [show 2 * e + s * e₀ = e + (e + s * e₀) by ring, h1, add_zero]⟩
      else ⟨1, one_ne_zero, by simpa using h1⟩
    let d : Vec (m + 1) := Fin.snoc (α := fun _ => ℂ) (fun _ => t) e₀
    let a : Vec (m + 1) := Fin.snoc (uLin X) (p X)
    let b : Vec (m + 1) := Fin.snoc (vLin Y) (q Y)
    have hM : L * (t • H₀ + X * Y) * R = diagonal d + vecMulVec a b := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hLH₀R_eq,
        hLXYR hX hY, ← add_assoc, ← diagonal_smul, Matrix.diagonal_add]
      congr 1; congr 1; funext r; refine Fin.lastCases ?_ (fun i => ?_) r <;> simp [d, e₀]
    have hUnit : IsUnit (L * (t • H₀ + X * Y) * R) := by
      rw [hM]; refine mulVec_injective_iff_isUnit.mp <|
        (LinearMap.ker_eq_bot (f := (diagonal d + vecMulVec a b).mulVecLin)).mp <|
        (Submodule.eq_bot_iff _).mpr fun z hz0 => ?_
      have hz (r) : d r * z r + (b ⬝ᵥ z) * a r = 0 := by
        have h : ((diagonal d + vecMulVec a b) *ᵥ z) r = 0 := congrFun (mem_ker.mp hz0) r
        rw [add_mulVec, Pi.add_apply, mulVec_diagonal,
          show (vecMulVec a b *ᵥ z) r = (b ⬝ᵥ z) * a r by
            rw [mulVec, dotProduct, dotProduct, mul_comm, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by simp [vecMulVec_apply, mul_assoc]] at h
        exact h
      let σ := b ⬝ᵥ z; let x : Vec m := fun i => z i.castSucc; let y := z (Fin.last m)
      have hx (i) : t * x i + σ * uLin X i = 0 := by
        have h := hz i.castSucc; simp only [d, a, Fin.snoc_castSucc] at h; exact h
      have hy : e₀ * y + σ * p X = 0 := by
        have h := hz (Fin.last m); simp only [d, a, Fin.snoc_last] at h; exact h
      have hσdef : σ = vLin Y ⬝ᵥ x + q Y * y := by
        simp only [σ, b, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, x, y]
      have hsig : t * (vLin Y ⬝ᵥ x) + σ * s = 0 := by
        simp only [s, dotProduct, Finset.mul_sum]; rw [← Finset.sum_add_distrib]
        exact Finset.sum_eq_zero fun i _ => by linear_combination vLin Y i * hx i
      have hσ0 : σ = 0 := (mul_eq_zero.mp (show (t * e + s * e₀) * σ = 0 by
        linear_combination e₀ * hsig + e₀ * t * hσdef + t * q Y * hy)).resolve_left htd
      have hx0 (i) : x i = 0 := (mul_eq_zero.mp (by
        have h := hx i; rwa [hσ0, zero_mul, add_zero] at h)).resolve_left ht0
      have hy0 : y = 0 := (mul_eq_zero.mp (show (e₀ + p X * q Y) * y = 0 by
        rw [show vLin Y ⬝ᵥ x = 0 by simp [dotProduct, hx0], zero_add, hσ0] at hσdef
        rw [hσ0, zero_mul, add_zero] at hy; linear_combination hy - p X * hσdef)).resolve_left he0
      exact funext (Fin.lastCases hy0 hx0)
    have hmem := (S₀ * S₀).add_mem ((S₀ * S₀).smul_mem t hH₀S) (mul_mem_mul hX hY)
    rw [isUnit_iff_isUnit_det, det_mul, det_mul, hDetSq hmem] at hUnit; simp at hUnit
  let i0 : Fin m := ⟨0, by omega⟩; let i1 : Fin m := ⟨1, by omega⟩
  have hdot (i j) : vLin (B i) ⬝ᵥ uLin (A j) = if i = j then 1 else 0 := by
    simp [hBv, hAu, dotProduct, Pi.single_apply, eq_comm]
  have e00 := hProd _ _ (hBS i0) (hAS i0); have e01 := hProd _ _ (hBS i0) (hAS i1)
  have e11 := hProd _ _ (hBS i1) (hAS i1)
  simp only [hdot, ↓reduceIte, show i0 ≠ i1 from fun h => zero_ne_one (congrArg Fin.val h),
    zero_add] at e00 e01 e11
  have hq1 := (mul_eq_zero.mp e01).resolve_left fun hp0 =>
    one_ne_zero (by rwa [hp0, zero_mul, add_zero] at e00)
  rw [hq1, mul_zero, add_zero] at e11; exact one_ne_zero e11

private theorem compressed_std_finrank_le_mul_add_mul {m : ℕ} (hm : 2 ≤ m)
    {S₀ : Submodule ℂ (Mat (m + 1))} (hIrr : IsIrrSub S₀) (hBlk : IsBlkZero S₀)
    {K : Submodule ℂ (Mat (m + 1))} (hKS : K ≤ S₀) :
    finrank ℂ K ≤ finrank ℂ (S₀ * K + K * S₀ : Submodule ℂ (Mat (m + 1))) := by
  obtain ⟨hUtop, hVtop⟩ := compressed_std_u_v_surj (by omega) hIrr hBlk
  set T : Submodule ℂ (Mat (m + 1)) := S₀ * K + K * S₀
  set UK := K.map uLin; set VK := K.map vLin; set ru := finrank ℂ UK; set rv := finrank ℂ VK
  set K00 : Submodule ℂ (Mat (m + 1)) := K ⊓ ker uLin ⊓ ker vLin; set rc := finrank ℂ K00
  have hru_le : ru ≤ m := by simpa [Module.finrank_fin_fun] using Submodule.finrank_le UK
  have hrv_le : rv ≤ m := by simpa [Module.finrank_fin_fun] using Submodule.finrank_le VK
  let cK : K00 →ₗ[ℂ] ℂ :=
    ⟨⟨fun M => M.val (Fin.last m) (Fin.last m), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hcKinj : Function.Injective cK := fun X Y hEq => Subtype.ext <| ext fun r c => by
    refine Fin.lastCases ?_ (fun i => ?_) r <;> refine Fin.lastCases ?_ (fun j => ?_) c
    exacts [hEq,
      (congrFun (mem_ker.mp X.property.2) j).trans (congrFun (mem_ker.mp Y.property.2) j).symm,
      (congrFun (mem_ker.mp X.property.1.2) i).trans (congrFun (mem_ker.mp Y.property.1.2) i).symm,
      (hBlk X.val (hKS X.property.1.1) i j).trans (hBlk Y.val (hKS Y.property.1.1) i j).symm]
  have hrc_le : rc ≤ 1 := by simpa [rc] using LinearMap.finrank_le_finrank_of_injective hcKinj
  have hK_le : finrank ℂ K ≤ ru + rv + rc := by
    have h1 := Submodule.finrank_map_add_finrank_inf_ker uLin K; change ru + _ = _ at h1
    have h2 := Submodule.finrank_map_add_finrank_inf_ker vLin (K ⊓ ker uLin)
    change _ + rc = _ at h2
    have : finrank ℂ ((K ⊓ ker uLin).map vLin) ≤ rv :=
      finrank_mono (Submodule.map_mono inf_le_left)
    omega
  let πTL : Mat (m + 1) →ₗ[ℂ] Mat m :=
    ⟨⟨fun Z i j => Z i.castSucc j.castSucc, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let P : Submodule ℂ (Mat m) := ⟨⟨⟨{M | ∀ j, (fun i => M i j) ∈ UK}, fun a b j =>
    UK.add_mem (a j) (b j)⟩, fun _ => UK.zero_mem⟩, fun c _ a j => UK.smul_mem c (a j)⟩
  let Q : Submodule ℂ (Mat m) := ⟨⟨⟨{M | ∀ i, (fun j => M i j) ∈ VK}, fun a b i =>
    VK.add_mem (a i) (b i)⟩, fun _ => VK.zero_mem⟩, fun c _ a i => VK.smul_mem c (a i)⟩
  have hP_le : P ≤ T.map πTL := fun M hM => by
    choose Y hYK hYu using fun j => mem_map.mp (hM j)
    choose X hXS hXv using fun j : Fin m =>
      mem_map.mp (hVtop ▸ Submodule.mem_top : Pi.single j (1 : ℂ) ∈ S₀.map vLin)
    refine ⟨∑ j, Y j * X j, Submodule.sum_mem _ fun j _ =>
      mem_sup_right (mul_mem_mul (hYK j) (hXS j)), ext fun i k => ?_⟩
    change (∑ j, Y j * X j) i.castSucc k.castSucc = M i k
    simp only [Matrix.sum_apply, compressed_mul_tl (hBlk _ (hKS (hYK _))) (hBlk _ (hXS _)), hXv,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact congrFun (hYu k) i
  have hQ_le : Q ≤ T.map πTL := fun M hM => by
    choose Y hYK hYv using fun i => mem_map.mp (hM i)
    choose X hXS hXu using fun i : Fin m =>
      mem_map.mp (hUtop ▸ Submodule.mem_top : Pi.single i (1 : ℂ) ∈ S₀.map uLin)
    refine ⟨∑ i, X i * Y i, Submodule.sum_mem _ fun i _ =>
      mem_sup_left (mul_mem_mul (hXS i) (hYK i)), ext fun a b => ?_⟩
    change (∑ i, X i * Y i) a.castSucc b.castSucc = M a b
    simp only [Matrix.sum_apply, compressed_mul_tl (hBlk _ (hXS _)) (hBlk _ (hKS (hYK _))), hXu,
      Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact congrFun (hYv a) b
  have hP_dim : finrank ℂ P = m * ru := by
    rw [(⟨⟨⟨fun M j => ⟨fun i => M.val i j, M.property j⟩, fun _ _ => rfl⟩,
        fun _ _ => rfl⟩,
      fun f => ⟨fun i j => (f j).val i, fun j => (f j).property⟩, fun _ => rfl,
      fun _ => rfl⟩ :
        P ≃ₗ[ℂ] (Fin m → UK)).finrank_eq, Module.finrank_pi_fintype]; simp [ru]
  have hQ_dim : finrank ℂ Q = m * rv := by
    rw [(⟨⟨⟨fun M i => ⟨fun j => M.val i j, M.property i⟩, fun _ _ => rfl⟩,
        fun _ _ => rfl⟩,
      fun f => ⟨fun i j => (f i).val j, fun i => (f i).property⟩, fun _ => rfl,
      fun _ => rfl⟩ :
        Q ≃ₗ[ℂ] (Fin m → VK)).finrank_eq, Module.finrank_pi_fintype]; simp [rv]
  have hPQ_inf : finrank ℂ (P ⊓ Q : Submodule ℂ (Mat m)) ≤ ru * rv := by
    let bU := Module.finBasisOfFinrankEq ℂ UK rfl
    obtain ⟨πU, hπU⟩ := UK.subtype.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    let f := bU.repr.toLinearMap.comp πU
    have hra (M : ↥(P ⊓ Q : Submodule ℂ (Mat m))) (a : Fin ru) :
        (fun j => f (fun i => M.val i j) a) ∈ VK := by
      rw [show (fun j => f (fun i => M.val i j) a) =
          ∑ i : Fin m, (f (Pi.single i 1) a) • (fun j => M.val i j) from funext fun j => by
        conv_lhs => rw [show (fun i => M.val i j) = ∑ i, M.val i j • Pi.single i (1 : ℂ) from
          funext fun r => by simp [Finset.sum_apply, Pi.single_apply]]
        rw [map_sum]; simp [Finset.sum_apply, mul_comm]]
      exact Submodule.sum_mem _ fun i _ => VK.smul_mem _ (M.property.2 i)
    let Ψ : ↥(P ⊓ Q : Submodule ℂ (Mat m)) →ₗ[ℂ] (Fin ru → VK) :=
      ⟨⟨fun M a => ⟨fun j => f (fun i => M.val i j) a, hra M a⟩, fun _ _ => funext fun a =>
        Subtype.ext <| funext fun _ => congrArg (· a) (f.map_add _ _)⟩,
      fun c _ => funext fun a => Subtype.ext <| funext fun _ => congrArg (· a) (f.map_smul c _)⟩
    have hπ (Z : ↥(P ⊓ Q : Submodule ℂ (Mat m))) (j) :
        πU (fun r => Z.val r j) = ⟨fun r => Z.val r j, Z.property.1 j⟩ :=
      congrArg (fun g : UK →ₗ[ℂ] UK => g ⟨fun r => Z.val r j, Z.property.1 j⟩) hπU
    exact (LinearMap.finrank_le_finrank_of_injective (f := Ψ) fun M N hEq => Subtype.ext <|
      ext fun i j => congrFun (congrArg Subtype.val (hπ M j ▸ hπ N j ▸ bU.repr.injective
        (Finsupp.ext fun a => congrFun (congrArg Subtype.val (congrFun hEq a)) j))) i).trans
      (by rw [Module.finrank_pi_fintype]; simp [rv])
  have hRange_ge : ru + rv ≤ finrank ℂ (T.map πTL) := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq P Q
    have := finrank_mono (sup_le hP_le hQ_le); rw [hP_dim, hQ_dim] at hsup
    have : ru + rv + ru * rv ≤ m * ru + m * rv := by nlinarith only [hm, hru_le, hrv_le]
    omega
  have hrnT := Submodule.finrank_map_add_finrank_inf_ker πTL T
  by_cases hrc0 : rc = 0
  · omega
  · have hKerPos : 1 ≤ finrank ℂ (T ⊓ ker πTL : Submodule ℂ (Mat (m + 1))) := by
      obtain ⟨E, hE, hEne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := K00)
        fun hbot => hrc0 (by simp [rc, hbot])
      let i0 : Fin m := ⟨0, by omega⟩
      obtain ⟨X, hXS, hXu⟩ := mem_map.mp
        (hUtop ▸ Submodule.mem_top : Pi.single i0 (1 : ℂ) ∈ S₀.map uLin)
      have hZmem : X * E ∈ T ⊓ ker πTL :=
        ⟨mem_sup_left (mul_mem_mul hXS hE.1.1), mem_ker.mpr <| ext fun i j => by
          change (X * E) i.castSucc j.castSucc = 0
          rw [compressed_mul_tl (hBlk X hXS) (hBlk E (hKS hE.1.1)),
            show vLin E j = 0 from congrFun (mem_ker.mp hE.2) j, mul_zero]⟩
      refine Nat.pos_of_ne_zero fun h0 => hEne <| congrArg Subtype.val <|
        hcKinj (a₁ := ⟨E, hE⟩) (a₂ := 0) <| by
          have h0' : X * E = 0 :=
            (Submodule.mem_bot (R := ℂ)).mp (Submodule.finrank_eq_zero.mp h0 ▸ hZmem)
          have h1 : (X * E) i0.castSucc (Fin.last m) = 0 := congrFun (congrFun h0' i0.castSucc) _
          rw [Matrix.mul_apply, Fin.sum_univ_castSucc] at h1; change E (Fin.last m) (Fin.last m) = 0
          simpa [hBlk X hXS, show X i0.castSucc (Fin.last m) = 1 from
            (congrFun hXu i0).trans (Pi.single_eq_same _ _)] using h1
    omega

private theorem compressed_similarity_std {m : ℕ} (hm : 2 ≤ m) {S : Submodule ℂ (Mat (m + 1))}
    (hIrr : IsIrrSub S) (V W : Submodule ℂ (Vec (m + 1))) (hV : finrank ℂ V = m)
    (hW : finrank ℂ W = 1) (hComp : ∀ M ∈ S, ∀ v ∈ V, M *ᵥ v ∈ W) :
    ∃ c : Mat (m + 1) ≃ₐ[ℂ] Mat (m + 1),
      IsIrrSub (S.map c.toAlgHom.toLinearMap) ∧ IsBlkZero (S.map c.toAlgHom.toLinearMap) := by
  have hDisj : V ⊓ W = ⊥ := by_contra fun hne => by
    have hWleV : W ≤ V := (Submodule.eq_of_le_of_finrank_eq (inf_le_right : V ⊓ W ≤ W)
      (by have := Nat.pos_of_ne_zero fun h0 => hne (Submodule.finrank_eq_zero.mp h0)
          have := (finrank_mono (inf_le_right : V ⊓ W ≤ W)).trans hW.le; omega)) ▸ inf_le_left
    rcases hIrr V (fun M hM v hv => hWleV (hComp M hM v hv)) with h | h
    · rw [h] at hV; simp [finrank_bot] at hV; omega
    · rw [h] at hV; simp [finrank_top] at hV
  let bV := Module.finBasisOfFinrankEq ℂ V hV; let bW := Module.finBasisOfFinrankEq ℂ W hW
  let cols : Fin (m + 1) → Vec (m + 1) :=
    Fin.snoc (α := fun _ => Vec (m + 1)) (fun i => (bV i : Vec (m + 1))) (bW 0 : Vec (m + 1))
  let R : Mat (m + 1) := Matrix.of fun r c => cols c r
  have hRunit : IsUnit R := linearIndependent_col_iff_isUnit.mp <| by
    change LinearIndependent ℂ cols; rw [Fintype.linearIndependent_iff]; intro c hc
    rw [Fin.sum_univ_castSucc] at hc; simp only [cols, Fin.snoc_castSucc, Fin.snoc_last] at hc
    have hMem : c (Fin.last m) • (bW 0 : Vec (m + 1)) ∈ V ⊓ W :=
      ⟨by rw [eq_neg_of_add_eq_zero_right hc, ← Finset.sum_neg_distrib]
          exact Submodule.sum_mem _ fun i _ => by
            rw [← neg_smul]; exact V.smul_mem _ (bV i).property,
        W.smul_mem _ (bW 0).property⟩
    have hlast : c (Fin.last m) = 0 :=
      (smul_eq_zero.mp ((Submodule.mem_bot (R := ℂ)).mp (hDisj ▸ hMem))).resolve_right
        fun h0 => bW.ne_zero 0 (Subtype.ext h0)
    exact Fin.lastCases hlast (Fintype.linearIndependent_iff.mp
      (bV.linearIndependent.map' V.subtype (Submodule.ker_subtype V)) (fun i => c i.castSucc)
      (by rwa [hlast, zero_smul, add_zero] at hc))
  obtain ⟨u, hu⟩ := hRunit; let c := conjAlgEquiv u
  refine ⟨c, fun U hU => ?_, ?_⟩
  · have hinj : Function.Injective (u : Mat (m + 1)).mulVecLin := fun _ _ hEq => by
      simpa [mulVec_mulVec] using congrArg ((↑u⁻¹ : Mat (m + 1)) *ᵥ ·) hEq
    rcases hIrr (U.map (u : Mat (m + 1)).mulVecLin) (fun M hM _ ⟨v, hv, hEq⟩ =>
        hEq ▸ mem_map.mpr ⟨c M *ᵥ v, hU _ (mem_map_of_mem hM) v hv, by
          simp [c, conjAlgEquiv, mulVec_mulVec, mul_assoc]⟩) with h | h
    · exact Or.inl ((Submodule.eq_bot_iff _).mpr fun v hv => hinj (by
        simpa using (Submodule.mem_bot (R := ℂ)).mp (h ▸ mem_map_of_mem hv)))
    · exact Or.inr <| eq_top_iff.mpr fun v _ => by
        obtain ⟨w, hw, hEq⟩ := mem_map.mp (h ▸ Submodule.mem_top :
          (u : Mat (m + 1)) *ᵥ v ∈ U.map (u : Mat (m + 1)).mulVecLin)
        rwa [← hinj hEq]
  · have hspW : Submodule.span ℂ {(bW 0 : Vec (m + 1))} = W := Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (bW 0).property))
      (by rw [finrank_span_singleton (fun h => bW.ne_zero 0 (Subtype.ext h)), hW])
    rintro _ ⟨A, hA, rfl⟩ i j
    have hRj : (u : Mat (m + 1)) *ᵥ Pi.single j.castSucc 1 = (bV j : Vec (m + 1)) :=
      funext fun r => by rw [hu]; simp [R, cols, Function.swap]
    have hRlast : (u : Mat (m + 1)) *ᵥ Pi.single (Fin.last m) 1 = (bW 0 : Vec (m + 1)) :=
      funext fun r => by rw [hu]; simp [R, cols, Function.swap]
    obtain ⟨t, ht⟩ :=
      Submodule.mem_span_singleton.mp (hspW.symm ▸ hComp A hA _ (hRj ▸ (bV j).property))
    have hcol : c A *ᵥ Pi.single j.castSucc 1 = t • Pi.single (Fin.last m) 1 := by
      change ((↑u⁻¹ : Mat (m + 1)) * A * (u : Mat (m + 1))) *ᵥ Pi.single j.castSucc 1 = _
      rw [mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, ← ht, ← hRlast, mulVec_smul,
        mulVec_mulVec, Units.inv_mul, one_mulVec]
    simpa [mulVec_single_one, Pi.single_eq_of_ne (Fin.castSucc_ne_last i)] using
      congrFun hcol i.castSucc

/-- **Invertible square for irreducible `(d - 1, 1)`-compressed subspaces (`d ≥ 3`).**
Source: arXiv:1708.00029, Thm. 4.1; `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem exists_isUnit_mem_sq_of_compressed_pred_one {d : ℕ} (hd : 3 ≤ d)
    (S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))
    (hIrr : ∀ U : Submodule ℂ (Fin d → ℂ),
      (∀ M ∈ S, ∀ v ∈ U, M *ᵥ v ∈ U) → U = ⊥ ∨ U = ⊤)
    (V W : Submodule ℂ (Fin d → ℂ)) (hV : finrank ℂ V = d - 1) (hW : finrank ℂ W = 1)
    (hComp : ∀ M ∈ S, ∀ v ∈ V, M *ᵥ v ∈ W) :
    ∃ G ∈ (S * S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)), IsUnit G := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  obtain ⟨c, hS₀Irr, hBlk⟩ := compressed_similarity_std (by omega) hIrr V W hV hW hComp
  obtain ⟨G, hG, hGu⟩ := compressed_std_exists_isUnit_mem_sq (by omega) hS₀Irr hBlk
  obtain ⟨G₀, hG₀, rfl⟩ := mem_map.mp ((Submodule.map_mul S S c.toAlgHom).symm ▸ hG)
  exact ⟨G₀, hG₀, by simpa using hGu.map c.symm.toRingHom⟩

/-- **Subspace-product expansion for irreducible `(d - 1, 1)`-compressed subspaces (`d ≥ 3`).**
Source: arXiv:1708.00029, Thm. 4.1; `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem finrank_le_finrank_mul_add_mul_of_compressed_pred_one {d : ℕ} (hd : 3 ≤ d)
    (S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))
    (hIrr : ∀ U : Submodule ℂ (Fin d → ℂ),
      (∀ M ∈ S, ∀ v ∈ U, M *ᵥ v ∈ U) → U = ⊥ ∨ U = ⊤)
    (V W : Submodule ℂ (Fin d → ℂ)) (hV : finrank ℂ V = d - 1) (hW : finrank ℂ W = 1)
    (hComp : ∀ M ∈ S, ∀ v ∈ V, M *ᵥ v ∈ W)
    {K : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)} (hKS : K ≤ S) :
    finrank ℂ K ≤ finrank ℂ (S * K + K * S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  obtain ⟨c, hS₀Irr, hBlk⟩ := compressed_similarity_std (by omega) hIrr V W hV hW hComp
  rw [(Submodule.equivMapOfInjective c.toAlgHom.toLinearMap c.injective K).finrank_eq,
    (Submodule.equivMapOfInjective c.toAlgHom.toLinearMap c.injective (S * K + K * S)).finrank_eq,
    show (S * K + K * S).map c.toAlgHom.toLinearMap = _ by
      rw [Submodule.add_eq_sup, Submodule.map_sup, Submodule.map_mul, Submodule.map_mul,
        ← Submodule.add_eq_sup]]
  exact compressed_std_finrank_le_mul_add_mul (by omega) hS₀Irr hBlk (Submodule.map_mono hKS)

end Matrix
end SingleBlockExpansion

/-! ## Section 2: Projection invariance for Kraus families -/

namespace Channel

/-- If an orthogonal projection `P` satisfies `(1 - P) * 𝔼_K(P) * (1 - P) = 0`, then every Kraus
operator `K i` leaves the range of `P` invariant: `(1 - P) * K i * P = 0`. -/
theorem lower_eq_zero_of_proj_invariant {ι : Type*} [Fintype ι] {D : ℕ}
    (K : ι → Matrix (Fin D) (Fin D) ℂ) {P : Matrix (Fin D) (Fin D) ℂ}
    (hPh : Pᴴ = P) (hPsq : P * P = P)
    (hInv : (1 - P) * Kraus.mapLM K P * (1 - P) = 0) : ∀ i, (1 - P) * K i * P = 0 :=
  Matrix.eq_zero_of_sum_mul_conjTranspose_eq_zero (fun m => (1 - P) * K m * P) <| by
    rw [Finset.sum_congr rfl fun m _ => show ((1 - P) * K m * P) * ((1 - P) * K m * P)ᴴ =
        (1 - P) * (K m * P * (K m)ᴴ) * (1 - P) by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_one, hPh]; simp only [mul_assoc]; rw [← mul_assoc P P, hPsq],
      ← Matrix.sum_mul, ← Matrix.mul_sum]; exact hInv

end Channel
