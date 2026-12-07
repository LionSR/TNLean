/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.FundamentalTheorem.Refinement.QuarticAllSingularRankTwo
import TNLean.MPS.FundamentalTheorem.Refinement.QuarticAllSingularSmallU
import TNLean.MPS.FundamentalTheorem.Refinement.QuarticWordExpansion

/-!
# Word expansion for `D = 4` four-dimensional Koszul subspaces

Proves `Matrix.HasWordExpansion` for Class III (4-dimensional Koszul subspaces in `M_4(ℂ)`) feeding
the unconditional `D = 4` and multi-4-block Theorem 4.1 proofs for
de las Cuevas--Cirac--Schuch--Pérez-García, arXiv:1708.00029, Theorem 4.1, lines 715--818:

1. `Matrix.koszul_rigidity_fin_four`: for every 3-dimensional subspace `V₃ ≤ ℂ^4`, the annihilator
   `{w | ∀ v ∈ V₃, φ(w) v = 0}` has dimension at most `1`.
2. `Matrix.finrank_le_mul_of_isKoszulSubspace`: every subspace `K ≤ S` satisfies
   `dim K ≤ dim (S * K)` (hence `dim K ≤ dim (S * K + K * S)`).
3. `Matrix.exists_isUnit_mem_sq_of_isKoszulSubspace`: `S * S` contains an invertible matrix via
   the Master Rank-3 Invertible-Square Lemma.
4. `Matrix.hasWordExpansion_of_isKoszulSubspace`: full `q = 2` `HasWordExpansion` for every
   irreducible non-`(3, 1)`-compressed 4-dimensional Koszul subspace.

**Scope restriction (Class III `D = 4` word expansion):** Handles the 4-dimensional Koszul branch
of the `M_4(ℂ)` all-singular classification; see
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

open Module (finrank)
open Submodule (finrank_mono mul_mem_mul)
open LinearMap (ker range mem_ker)
open scoped Matrix BigOperators Pointwise

namespace Matrix

private abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℂ
private abbrev Vec4 := Fin 4 → ℂ
private abbrev Vec3 := Fin 3 → ℂ

private theorem finrank_map_add_finrank_inf_ker' {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] (f : V →ₗ[ℂ] W)
    (M : Submodule ℂ V) :
    finrank ℂ (M.map f) + finrank ℂ (M ⊓ ker f : Submodule ℂ V) = finrank ℂ M := by
  have hEq : (ker (f.comp M.subtype)).map M.subtype = M ⊓ ker f := by
    ext x; simp [mem_ker, Submodule.mem_inf]; tauto
  rw [← hEq, Submodule.finrank_map_subtype_eq,
    ← show range (f.comp M.subtype) = M.map f by rw [LinearMap.range_comp, M.range_subtype]]
  exact LinearMap.finrank_range_add_finrank_ker _

private theorem mul_le_mul_left' {S A B : Submodule ℂ Mat4} (h : A ≤ B) : S * A ≤ S * B :=
  Submodule.mul_le.mpr fun _ hm _ ha => mul_mem_mul hm (h ha)

private theorem exists_t_det_add_smul_and_lin_ne_zero (A B : Matrix (Fin 3) (Fin 3) ℂ)
    (hA : A.det ≠ 0) (a b : ℂ) (hb : a ≠ 0 ∨ b ≠ 0) :
    ∃ t : ℂ, (A + t • B).det ≠ 0 ∧ a + t * b ≠ 0 := by
  let P : Matrix (Fin 3) (Fin 3) (Polynomial ℂ) :=
    Matrix.of fun i j => Polynomial.C (A i j) + Polynomial.C (B i j) * Polynomial.X
  have hPeval (t : ℂ) : P.det.eval t = (A + t • B).det := by
    have h := (Polynomial.evalRingHom t).map_det P
    have hmap : (Polynomial.evalRingHom t).mapMatrix P = A + t • B := Matrix.ext fun i j => by
      simp [P]; ring
    rw [hmap] at h; exact h
  have hPne : P.det ≠ 0 := fun h0 =>
    hA (by have := hPeval 0; rw [h0] at this; simpa using this.symm)
  let q : Polynomial ℂ := Polynomial.C a + Polynomial.C b * Polynomial.X
  have hqne : q ≠ 0 := fun h0 => by
    have hc0 : a = 0 := by
      have := congrArg (fun f : Polynomial ℂ => f.coeff 0) h0; simpa [q] using this
    have hc1 : b = 0 := by
      have := congrArg (fun f : Polynomial ℂ => f.coeff 1) h0; simpa [q] using this
    exact hb.elim (· hc0) (· hc1)
  obtain ⟨t, ht⟩ := exists_forall_eval_ne_zero Finset.univ ![P.det, q]
    (fun i _ => by fin_cases i <;> [exact hPne; exact hqne])
  refine ⟨t, fun h0 => ht 0 (Finset.mem_univ 0) (by simpa [hPeval t] using h0),
    fun h0 => ht 1 (Finset.mem_univ 1) ?_⟩
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, q, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  linear_combination h0

private theorem mul_span_singleton_mulVec_eq_zero {S : Submodule ℂ Mat4} {A : Mat4}
    {v : Vec4} (hv : A *ᵥ v = 0) {Z : Mat4} (hZ : Z ∈ (S * (ℂ ∙ A) : Submodule ℂ Mat4)) :
    Z *ᵥ v = 0 := by
  let ann : Submodule ℂ Mat4 :=
    ⟨⟨⟨{Z | Z *ᵥ v = 0}, fun {a b} ha hb => by
        change (a + b) *ᵥ v = 0; rw [Matrix.add_mulVec, ha, hb, add_zero]⟩,
      Matrix.zero_mulVec v⟩, fun c {Z} hZ => by
        change (c • Z) *ᵥ v = 0; rw [Matrix.smul_mulVec, hZ, smul_zero]⟩
  have hle : (S * (ℂ ∙ A) : Submodule ℂ Mat4) ≤ ann := Submodule.mul_le.mpr fun X _ Y hY => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hY
    change (X * (c • A)) *ᵥ v = 0
    rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, hv, smul_zero, Matrix.mulVec_zero]
  exact hle hZ

private theorem finrank_range_ge_three_of_submatrix_det_ne_zero {M : Mat4}
    {r c : Fin 3 → Fin 4} (hdet : (M.submatrix r c).det ≠ 0) :
    3 ≤ finrank ℂ (range M.mulVecLin) := by
  let pr : Vec4 →ₗ[ℂ] Vec3 := ⟨⟨fun v i => v (r i), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hTop : (range M.mulVecLin).map pr = ⊤ := eq_top_iff.mpr fun v _ => by
    obtain ⟨⟨B, Bi, hBBi, _⟩, hBeq⟩ :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
    have hB : B = M.submatrix r c := hBeq
    let z : Vec3 := Bi *ᵥ v
    refine ⟨M *ᵥ (∑ j : Fin 3, z j • Pi.single (c j) 1), ⟨_, rfl⟩, funext fun i => ?_⟩
    change (M *ᵥ (∑ j : Fin 3, z j • Pi.single (c j) 1)) (r i) = v i
    rw [Matrix.mulVec_sum]
    have hEq' : (∑ j : Fin 3, (M *ᵥ (z j • Pi.single (c j) (1 : ℂ)))) (r i) = (B *ᵥ z) i := by
      simp only [Finset.sum_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec_single_one, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun j _ => by rw [hB]; simp [Matrix.submatrix_apply, mul_comm]
    rw [hEq', show B *ᵥ z = v by simp [z, Matrix.mulVec_mulVec, hBBi]]
  have h3 : 3 = finrank ℂ ((range M.mulVecLin).map pr) := by
    rw [hTop, finrank_top, Module.finrank_fin_fun]
  exact h3.le.trans (Submodule.finrank_map_le _ _)

private theorem koszul_skew {S : Submodule ℂ Mat4} (φ : Vec4 ≃ₗ[ℂ] S)
    (hφ : ∀ v : Vec4, (φ v : Mat4) *ᵥ v = 0) (u v : Vec4) :
    (φ u : Mat4) *ᵥ v = -((φ v : Mat4) *ᵥ u) := by
  have h := hφ (u + v)
  rw [map_add, Submodule.coe_add, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_add,
    hφ u, hφ v, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

private theorem koszul_exists_rank_three {S : Submodule ℂ Mat4}
    (hIrr : ∀ W : Submodule ℂ Vec4, (∀ M ∈ S, ∀ v ∈ W, M *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hNo31 : ¬ ∃ V W : Submodule ℂ Vec4, finrank ℂ V = 3 ∧ finrank ℂ W = 1 ∧
      ∀ M ∈ S, ∀ v ∈ V, M *ᵥ v ∈ W)
    (φ : Vec4 ≃ₗ[ℂ] S) (hφ : ∀ v : Vec4, (φ v : Mat4) *ᵥ v = 0) :
    ∃ x₀ : Vec4, finrank ℂ (range (φ x₀ : Mat4).mulVecLin) = 3 := by
  by_contra hNo3; push Not at hNo3
  have hLe2 : ∀ M ∈ S, finrank ℂ (range M.mulVecLin) ≤ 2 := fun M hM => by
    have h4 : finrank ℂ (range M.mulVecLin) ≤ 4 := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (range M.mulVecLin)
    let x := φ.symm ⟨M, hM⟩
    have hMx : (φ x : Mat4) = M := congrArg Subtype.val (φ.apply_symm_apply ⟨M, hM⟩)
    have hne4 : finrank ℂ (range M.mulVecLin) ≠ 4 := fun h4' => by
      by_cases hx0 : x = 0
      · rw [← hMx, hx0, map_zero, Submodule.coe_zero, Matrix.mulVecLin_zero,
          LinearMap.range_zero, finrank_bot] at h4'; omega
      · have hr := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
        rw [h4', Module.finrank_fin_fun] at hr
        have hker0 : ker M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
        exact hx0 ((Submodule.mem_bot (R := ℂ)).mp
          (hker0 ▸ mem_ker.mpr (by rw [← hMx]; exact hφ x)))
    have hne3 : finrank ℂ (range M.mulVecLin) ≠ 3 := hMx ▸ hNo3 x
    omega
  exact hNo31 (allSingular_rank_le_two_compressed_three_one_fin_four S
    (no_right_ker_of_irreducible (by omega) hIrr)
    (no_left_ker_of_irreducible (by omega) hIrr) hLe2)

/-- **Koszul rigidity in `M_4(ℂ)`**: for an irreducible 4-dimensional Koszul subspace
`φ : ℂ^4 ≃ₗ[ℂ] S` and any 3-dimensional subspace `V₃ ≤ ℂ^4`, the annihilator
`{w | ∀ v ∈ V₃, φ(w) v = 0}` has dimension at most `1`. -/
theorem koszul_rigidity_fin_four {S : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ)}
    (hIrr : ∀ W : Submodule ℂ (Fin 4 → ℂ), (∀ M ∈ S, ∀ v ∈ W, M *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (φ : (Fin 4 → ℂ) ≃ₗ[ℂ] S) (hφ : ∀ v : Fin 4 → ℂ, (φ v : Matrix (Fin 4) (Fin 4) ℂ) *ᵥ v = 0)
    (V₃ : Submodule ℂ (Fin 4 → ℂ)) (hV₃ : finrank ℂ V₃ = 3) :
    finrank ℂ (⟨⟨⟨{w : Fin 4 → ℂ | ∀ v ∈ V₃, (φ w : Matrix (Fin 4) (Fin 4) ℂ) *ᵥ v = 0},
      fun ha hb v hv => by
        rw [map_add, Submodule.coe_add, Matrix.add_mulVec, ha v hv, hb v hv, add_zero]⟩,
      fun _ _ => by simp⟩,
      fun c _ hw v hv => by
        rw [map_smul, SetLike.val_smul, Matrix.smul_mulVec, hw v hv, smul_zero]⟩ :
      Submodule ℂ (Fin 4 → ℂ)) ≤ 1 := by
  let W : Submodule ℂ Vec4 :=
    ⟨⟨⟨{w : Vec4 | ∀ v ∈ V₃, (φ w : Mat4) *ᵥ v = 0},
      fun ha hb v hv => by
        rw [map_add, Submodule.coe_add, Matrix.add_mulVec, ha v hv, hb v hv, add_zero]⟩,
      fun _ _ => by simp⟩,
      fun c _ hw v hv => by
        rw [map_smul, SetLike.val_smul, Matrix.smul_mulVec, hw v hv, smul_zero]⟩
  change finrank ℂ W ≤ 1
  have hSkew := koszul_skew φ hφ
  by_contra hgt; push Not at hgt
  have hWleV : W ≤ V₃ := fun e he => by_contra fun heNot => by
    have hsp : V₃ ⊔ (ℂ ∙ e) = ⊤ := Submodule.eq_top_of_finrank_eq (by
      have hdisj : V₃ ⊓ (ℂ ∙ e) = ⊥ := (Submodule.eq_bot_iff _).mpr fun x ⟨hxV, hxE⟩ => by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxE
        by_cases hc : c = 0
        · simp [hc]
        · exfalso; refine heNot (by
            have := V₃.smul_mem c⁻¹ hxV; rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this)
      have hs := Submodule.finrank_sup_add_finrank_inf_eq V₃ (ℂ ∙ e)
      have he0 : e ≠ 0 := fun h0 => heNot (h0 ▸ V₃.zero_mem)
      rw [hdisj, finrank_bot, add_zero, hV₃, finrank_span_singleton he0] at hs
      rw [Module.finrank_fin_fun]; omega)
    have hφe0 : (φ e : Mat4) = 0 := Matrix.ext fun i j => by
      have hmem : Pi.single j (1 : ℂ) ∈ V₃ ⊔ (ℂ ∙ e) := hsp ▸ Submodule.mem_top
      rw [Submodule.mem_sup] at hmem
      obtain ⟨v, hv, _, hce, hEq⟩ := hmem
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hce
      have h1 : (φ e : Mat4) *ᵥ (v + c • e) = 0 := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, he v hv, hφ e, smul_zero, add_zero]
      rw [hEq] at h1; simpa [Matrix.mulVec_single_one] using congrFun h1 i
    have heEq : e = 0 := φ.injective (Subtype.ext (by simp [hφe0]))
    exact heNot (heEq.symm ▸ V₃.zero_mem)
  have hWle3 : finrank ℂ W ≤ 3 := (finrank_mono hWleV).trans hV₃.le
  rcases (by omega : finrank ℂ W = 2 ∨ finrank ℂ W = 3) with hW2 | hW3
  · have hWneV : W ≠ V₃ := fun hEq => by rw [hEq, hV₃] at hW2; omega
    obtain ⟨v, hvV, hvNotW⟩ : ∃ v ∈ V₃, v ∉ W := by
      by_contra h; push Not at h; exact hWneV (le_antisymm hWleV h)
    have hVsp : W ⊔ (ℂ ∙ v) = V₃ := Submodule.eq_of_le_of_finrank_eq
      (sup_le hWleV (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvV))) (by
        have hdisj : W ⊓ (ℂ ∙ v) = ⊥ := (Submodule.eq_bot_iff _).mpr fun x ⟨hxW, hxV⟩ => by
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxV
          by_cases hc : c = 0
          · simp [hc]
          · exfalso; refine hvNotW (by
              have := W.smul_mem c⁻¹ hxW; rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this)
        have hs := Submodule.finrank_sup_add_finrank_inf_eq W (ℂ ∙ v)
        have hv0 : v ≠ 0 := fun h0 => hvNotW (h0 ▸ W.zero_mem)
        rw [hdisj, finrank_bot, add_zero, hW2, finrank_span_singleton hv0] at hs
        rw [hV₃]; exact hs)
    refine hvNotW fun u hu => ?_
    rw [← hVsp, Submodule.mem_sup] at hu
    obtain ⟨w, hwW, _, hcv, rfl⟩ := hu
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hcv
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hSkew v w, hwW v hvV, neg_zero, hφ v,
      smul_zero, add_zero]
  · have hWeqV : W = V₃ := Submodule.eq_of_le_of_finrank_eq hWleV (hW3.trans hV₃.symm)
    have hVneTop : V₃ ≠ ⊤ := fun ht => by rw [ht, finrank_top, Module.finrank_fin_fun] at hV₃; omega
    obtain ⟨e, heNot⟩ : ∃ e : Vec4, e ∉ V₃ := by
      by_contra h; push Not at h; exact hVneTop (eq_top_iff.mpr fun x _ => h x)
    have hsp : V₃ ⊔ (ℂ ∙ e) = ⊤ := Submodule.eq_top_of_finrank_eq (by
      have hdisj : V₃ ⊓ (ℂ ∙ e) = ⊥ := (Submodule.eq_bot_iff _).mpr fun x ⟨hxV, hxE⟩ => by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxE
        by_cases hc : c = 0
        · simp [hc]
        · exfalso; refine heNot (by
            have := V₃.smul_mem c⁻¹ hxV; rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this)
      have hs := Submodule.finrank_sup_add_finrank_inf_eq V₃ (ℂ ∙ e)
      have he0 : e ≠ 0 := fun h0 => heNot (h0 ▸ V₃.zero_mem)
      rw [hdisj, finrank_bot, add_zero, hV₃, finrank_span_singleton he0] at hs
      rw [Module.finrank_fin_fun]; omega)
    have hRngLe : ∀ M ∈ S, ∀ y : Vec4, M *ᵥ y ∈ range (φ e : Mat4).mulVecLin := fun M hM y => by
      obtain ⟨x, hx⟩ : ∃ x : Vec4, (φ x : Mat4) = M := ⟨φ.symm ⟨M, hM⟩, congrArg Subtype.val
        (φ.apply_symm_apply ⟨M, hM⟩)⟩
      rw [← hx]
      have hx' : x ∈ V₃ ⊔ (ℂ ∙ e) := hsp ▸ Submodule.mem_top
      have hy' : y ∈ V₃ ⊔ (ℂ ∙ e) := hsp ▸ Submodule.mem_top
      rw [Submodule.mem_sup] at hx' hy'
      obtain ⟨x₀, hx₀, _, hcx, rfl⟩ := hx'; obtain ⟨lam, rfl⟩ := Submodule.mem_span_singleton.mp hcx
      obtain ⟨y₀, hy₀, _, hcy, rfl⟩ := hy'; obtain ⟨mu, rfl⟩ := Submodule.mem_span_singleton.mp hcy
      have hx₀W : x₀ ∈ W := hWeqV.symm ▸ hx₀
      refine ⟨lam • y₀ - mu • x₀, ?_⟩
      change (φ e : Mat4) *ᵥ (lam • y₀ - mu • x₀) = (φ (x₀ + lam • e) : Mat4) *ᵥ (y₀ + mu • e)
      rw [map_add, map_smul, Submodule.coe_add, SetLike.val_smul, Matrix.add_mulVec,
        Matrix.mulVec_add, Matrix.mulVec_add, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.mulVec_smul, Matrix.mulVec_smul, hx₀W y₀ hy₀, hφ e,
        hSkew x₀ e, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul]
      simp only [smul_zero, add_zero, zero_add, smul_neg]
      abel
    have hRngNeTop : range (φ e : Mat4).mulVecLin ≠ ⊤ := fun ht => by
      have hker : finrank ℂ (ker (φ e : Mat4).mulVecLin) = 0 := by
        have hr := LinearMap.finrank_range_add_finrank_ker (φ e : Mat4).mulVecLin
        rw [ht, finrank_top, Module.finrank_fin_fun] at hr; omega
      have he0 : e = 0 := (Submodule.mem_bot (R := ℂ)).mp
        (Submodule.finrank_eq_zero.mp hker ▸ mem_ker.mpr (hφ e))
      exact heNot (he0 ▸ V₃.zero_mem)
    obtain ⟨ψ, hψne, hψker⟩ :=
      (range (φ e : Mat4).mulVecLin).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hRngNeTop)
    let y : Vec4 := fun i => ψ (Pi.single i 1)
    have hψdot (w : Vec4) : w ⬝ᵥ y = ψ w := by
      conv_rhs => rw [show w = ∑ i : Fin 4, w i • Pi.single i (1 : ℂ) from
        funext fun k => by simp [Finset.sum_apply, Pi.single_apply]]
      rw [map_sum]; simp [dotProduct, y, smul_eq_mul]
    have hy0 : y = 0 := no_left_ker_of_irreducible (by omega) hIrr y fun M hM => funext fun j => by
      have h1 : (M *ᵥ Pi.single j 1) ⬝ᵥ y = 0 := by
        rw [hψdot]; exact mem_ker.mp (hψker (hRngLe M hM (Pi.single j 1)))
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        dotProduct_single, mul_one] at h1
      exact h1
    exact hψne <| LinearMap.ext fun w => by simp [← hψdot w, hy0]

/-- Step-2 left expansion `dim K ≤ dim (S * K)` for every subspace `K ≤ S` of an irreducible,
non-`(3, 1)`-compressed 4-dimensional Koszul subspace `S ≤ M_4(ℂ)`. -/
theorem finrank_le_mul_of_isKoszulSubspace
    (S : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (hIrr : ∀ W : Submodule ℂ (Fin 4 → ℂ), (∀ M ∈ S, ∀ v ∈ W, M *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hNo31 : ¬ ∃ V W : Submodule ℂ (Fin 4 → ℂ), finrank ℂ V = 3 ∧ finrank ℂ W = 1 ∧
      ∀ M ∈ S, ∀ v ∈ V, M *ᵥ v ∈ W)
    (hKosz : IsKoszulSubspace S)
    {K : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ)} (hKS : K ≤ S) :
    finrank ℂ K ≤ finrank ℂ (S * K : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ)) := by
  obtain ⟨φ, hφ⟩ := hKosz
  have hNoR := no_right_ker_of_irreducible (by omega) hIrr
  have hSkew := koszul_skew φ hφ
  have hRigid := koszul_rigidity_fin_four hIrr φ hφ
  have hRk3Ex := koszul_exists_rank_three hIrr hNo31 φ hφ
  have hSA_ge_rank2 (A : Mat4) (hA2 : 2 ≤ finrank ℂ (range A.mulVecLin)) :
      2 ≤ finrank ℂ ((S * (ℂ ∙ A) : Submodule ℂ Mat4)) := by
    let f : Vec4 →ₗ[ℂ] Mat4 :=
      ⟨⟨fun w => (φ w : Mat4) * A, fun _ _ => by simp [Matrix.add_mul]⟩,
       fun _ _ => by simp⟩
    have hfLe : range f ≤ S * (ℂ ∙ A) := by
      rintro _ ⟨w, rfl⟩; exact mul_mem_mul (φ w).2 (Submodule.mem_span_singleton_self A)
    suffices hker : finrank ℂ (ker f) ≤ 2 by
      have hr := LinearMap.finrank_range_add_finrank_ker f
      rw [Module.finrank_fin_fun] at hr
      exact (by omega : 2 ≤ finrank ℂ (range f)).trans (finrank_mono hfLe)
    by_contra hgt; push Not at hgt
    obtain ⟨V₃, hV₃le, hV₃⟩ : ∃ V₃ ≤ ker f, finrank ℂ V₃ = 3 := by
      let bK := Module.finBasisOfFinrankEq ℂ (ker f) rfl
      have h3le : 3 ≤ finrank ℂ (ker f) := by omega
      let V₃ : Submodule ℂ Vec4 := Submodule.span ℂ
        (Set.range fun j : Fin 3 => (bK ⟨j.1, by omega⟩ : Vec4))
      have hli : LinearIndependent ℂ (fun j : Fin 3 => (bK ⟨j.1, by omega⟩ : Vec4)) :=
        (bK.linearIndependent.map' (ker f).subtype (Submodule.ker_subtype _)).comp
          (fun j : Fin 3 => ⟨j.1, by omega⟩) (fun _ _ h => Fin.ext (by simpa using h))
      exact ⟨V₃, Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact (bK _).2), by
        rw [finrank_span_eq_card hli, Fintype.card_fin]⟩
    have hRngIn : range A.mulVecLin ≤ ⟨⟨⟨{w : Vec4 | ∀ v ∈ V₃, (φ w : Mat4) *ᵥ v = 0},
        fun ha hb v hv => by rw [map_add, Submodule.coe_add, Matrix.add_mulVec, ha v hv, hb v hv,
          add_zero]⟩, fun _ _ => by simp⟩,
        fun c _ hw v hv => by rw [map_smul, SetLike.val_smul, Matrix.smul_mulVec, hw v hv,
          smul_zero]⟩ := by
      rintro _ ⟨x, rfl⟩ w hw
      rw [Matrix.mulVecLin_apply, hSkew (A *ᵥ x) w, Matrix.mulVec_mulVec]
      have h0 : ((φ w : Mat4) * A) = 0 := mem_ker.mp (hV₃le hw)
      simp [h0]
    have := hA2.trans ((finrank_mono hRngIn).trans (hRigid V₃ hV₃)); omega
  have hSA_ge_rank3 (A : Mat4) (hA3 : finrank ℂ (range A.mulVecLin) = 3) :
      3 ≤ finrank ℂ ((S * (ℂ ∙ A) : Submodule ℂ Mat4)) := by
    let f : Vec4 →ₗ[ℂ] Mat4 :=
      ⟨⟨fun w => (φ w : Mat4) * A, fun _ _ => by simp [Matrix.add_mul]⟩,
       fun _ _ => by simp⟩
    have hfLe : range f ≤ S * (ℂ ∙ A) := by
      rintro _ ⟨w, rfl⟩; exact mul_mem_mul (φ w).2 (Submodule.mem_span_singleton_self A)
    have hkerLe : ker f ≤ ⟨⟨⟨{w : Vec4 | ∀ v ∈ range A.mulVecLin, (φ w : Mat4) *ᵥ v = 0},
        fun ha hb v hv => by rw [map_add, Submodule.coe_add, Matrix.add_mulVec, ha v hv, hb v hv,
          add_zero]⟩, fun _ _ => by simp⟩,
        fun c _ hw v hv => by rw [map_smul, SetLike.val_smul, Matrix.smul_mulVec, hw v hv,
          smul_zero]⟩ := by
      rintro w hw _ ⟨x, rfl⟩
      have hfw : (φ w : Mat4) * A = 0 := mem_ker.mp hw
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hfw, Matrix.zero_mulVec]
    have hker1 : finrank ℂ (ker f) ≤ 1 := (finrank_mono hkerLe).trans (hRigid _ hA3)
    have hr := LinearMap.finrank_range_add_finrank_ker f
    rw [Module.finrank_fin_fun] at hr
    exact (by omega : 3 ≤ finrank ℂ (range f)).trans (finrank_mono hfLe)
  have hKle4 : finrank ℂ K ≤ 4 := by
    have hS4 : finrank ℂ S = 4 := by rw [← φ.finrank_eq, Module.finrank_fin_fun]
    exact (finrank_mono hKS).trans hS4.le
  have hSA_pos (A : Mat4) (hA0 : A ≠ 0) : 1 ≤ finrank ℂ ((S * (ℂ ∙ A) : Submodule ℂ Mat4)) := by
    obtain ⟨v, hv⟩ : ∃ v : Vec4, A *ᵥ v ≠ 0 := by
      by_contra h; push Not at h; exact hA0 (Matrix.ext fun i j => by
        simpa [Matrix.mulVec_single_one] using congrFun (h (Pi.single j 1)) i)
    obtain ⟨M, hMS, hMAv⟩ : ∃ M ∈ S, M *ᵥ (A *ᵥ v) ≠ 0 := by
      by_contra h; push Not at h; exact hv (hNoR _ h)
    refine Nat.pos_of_ne_zero fun h0 => hMAv ?_
    have hMA0 : M * A = 0 := (Submodule.mem_bot (R := ℂ)).mp
      (Submodule.finrank_eq_zero.mp h0 ▸ mul_mem_mul hMS (Submodule.mem_span_singleton_self A))
    rw [Matrix.mulVec_mulVec, hMA0, Matrix.zero_mulVec]
  rcases (by omega : finrank ℂ K = 0 ∨ finrank ℂ K = 1 ∨ finrank ℂ K = 2 ∨
      finrank ℂ K = 3 ∨ finrank ℂ K = 4) with h0 | h1 | h2 | h3 | h4
  · omega
  · obtain ⟨A, hAK, hA0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := K) fun hb => by
      rw [hb, finrank_bot] at h1; omega
    exact h1.le.trans ((hSA_pos A hA0).trans (finrank_mono (mul_le_mul_left'
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hAK)))))
  · by_cases hEx2 : ∃ A ∈ K, 2 ≤ finrank ℂ ((S * (ℂ ∙ A) : Submodule ℂ Mat4))
    · obtain ⟨A, hAK, hA2⟩ := hEx2
      exact h2.le.trans (hA2.trans (finrank_mono (mul_le_mul_left'
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hAK)))))
    · push Not at hEx2
      let bK := Module.finBasisOfFinrankEq ℂ K h2
      let A₁ : Mat4 := (bK 0).1; let A₂ : Mat4 := (bK 1).1
      have hA₁0 : A₁ ≠ 0 := fun h => bK.ne_zero 0 (Subtype.ext h)
      have hA₂0 : A₂ ≠ 0 := fun h => bK.ne_zero 1 (Subtype.ext h)
      have hS1_dim : finrank ℂ (S * (ℂ ∙ A₁) : Submodule ℂ Mat4) = 1 :=
        le_antisymm (Nat.lt_succ_iff.mp (hEx2 A₁ (bK 0).2)) (hSA_pos A₁ hA₁0)
      have hS2_dim : finrank ℂ (S * (ℂ ∙ A₂) : Submodule ℂ Mat4) = 1 :=
        le_antisymm (Nat.lt_succ_iff.mp (hEx2 A₂ (bK 1).2)) (hSA_pos A₂ hA₂0)
      have hNe : (S * (ℂ ∙ A₁) : Submodule ℂ Mat4) ≠ S * (ℂ ∙ A₂) := fun hEq => by
        have hRk1 : finrank ℂ (range A₁.mulVecLin) = 1 := by
          have hle1 : finrank ℂ (range A₁.mulVecLin) ≤ 1 := by
            by_contra hgt; push Not at hgt
            have := hSA_ge_rank2 A₁ hgt; omega
          have hpos : 0 < finrank ℂ (range A₁.mulVecLin) := Nat.pos_of_ne_zero fun h0 =>
            hA₁0 (Matrix.ext fun i j => by
              have h : A₁ *ᵥ Pi.single j (1 : ℂ) ∈ range A₁.mulVecLin := ⟨Pi.single j 1, rfl⟩
              rw [Submodule.finrank_eq_zero.mp h0, Submodule.mem_bot] at h
              simpa [Matrix.mulVec_single_one] using congrFun h i)
          omega
        have hKer3 : finrank ℂ (ker A₁.mulVecLin) = 3 := by
          have hr := LinearMap.finrank_range_add_finrank_ker A₁.mulVecLin
          rw [hRk1, Module.finrank_fin_fun] at hr; omega
        have hKerLe : ker A₁.mulVecLin ≤ ker A₂.mulVecLin := fun v hv =>
          hNoR (A₂ *ᵥ v) fun M hM => by
          have hMem : M * A₂ ∈ S * (ℂ ∙ A₁) :=
            hEq ▸ mul_mem_mul hM (Submodule.mem_span_singleton_self A₂)
          rw [Matrix.mulVec_mulVec]
          exact mul_span_singleton_mulVec_eq_zero (mem_ker.mp hv) hMem
        let u₁ := φ.symm ⟨A₁, hKS (bK 0).2⟩; let u₂ := φ.symm ⟨A₂, hKS (bK 1).2⟩
        have hWle : Submodule.span ℂ {u₁, u₂} ≤
            ⟨⟨⟨{w : Vec4 | ∀ v ∈ ker A₁.mulVecLin, (φ w : Mat4) *ᵥ v = 0},
              fun ha hb v hv => by rw [map_add, Submodule.coe_add, Matrix.add_mulVec, ha v hv,
                hb v hv, add_zero]⟩, fun _ _ => by simp⟩,
              fun c _ hw v hv => by rw [map_smul, SetLike.val_smul, Matrix.smul_mulVec, hw v hv,
                smul_zero]⟩ := Submodule.span_le.mpr (Set.pair_subset_iff.mpr
          ⟨fun v hv => by rw [show (φ u₁ : Mat4) = A₁ from congrArg Subtype.val
              (φ.apply_symm_apply _)]; exact mem_ker.mp hv,
           fun v hv => by rw [show (φ u₂ : Mat4) = A₂ from congrArg Subtype.val
              (φ.apply_symm_apply _)]; exact mem_ker.mp (hKerLe hv)⟩)
        have hli : LinearIndependent ℂ ![u₁, u₂] := Fintype.linearIndependent_iff.mpr fun c hc => by
          have h1 : c 0 • A₁ + c 1 • A₂ = 0 := by
            have h := congrArg (fun z => (φ z : Mat4)) hc
            simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
              map_add, map_smul, map_zero, Submodule.coe_add,
              SetLike.val_smul, Submodule.coe_zero] at h
            rwa [show (φ u₁ : Mat4) = A₁ from congrArg Subtype.val (φ.apply_symm_apply _),
              show (φ u₂ : Mat4) = A₂ from congrArg Subtype.val (φ.apply_symm_apply _)] at h
          exact Fintype.linearIndependent_iff.mp
            (bK.linearIndependent.map' K.subtype (Submodule.ker_subtype K)) c
            (by simpa [Fin.sum_univ_two, A₁, A₂] using h1)
        have h2le : 2 ≤ finrank ℂ (Submodule.span ℂ {u₁, u₂}) := by
          rw [show ({u₁, u₂} : Set Vec4) = Set.range ![u₁, u₂] by ext x; simp [or_comm],
            finrank_span_eq_card hli, Fintype.card_fin]
        have := h2le.trans ((finrank_mono hWle).trans (hRigid _ hKer3)); omega
      have hDisj : (S * (ℂ ∙ A₁) ⊓ S * (ℂ ∙ A₂) : Submodule ℂ Mat4) = ⊥ := by
        by_contra hbot
        have hpos : 0 < finrank ℂ (S * (ℂ ∙ A₁) ⊓ S * (ℂ ∙ A₂) : Submodule ℂ Mat4) :=
          Nat.pos_of_ne_zero fun h0 => hbot (Submodule.finrank_eq_zero.mp h0)
        have hle1 : finrank ℂ (S * (ℂ ∙ A₁) ⊓ S * (ℂ ∙ A₂) : Submodule ℂ Mat4) ≤ 1 :=
          (finrank_mono inf_le_left).trans hS1_dim.le
        have hEqDim1 : finrank ℂ (S * (ℂ ∙ A₁) ⊓ S * (ℂ ∙ A₂) : Submodule ℂ Mat4) =
            finrank ℂ (S * (ℂ ∙ A₁) : Submodule ℂ Mat4) := by rw [hS1_dim]; omega
        have hEqDim2 : finrank ℂ (S * (ℂ ∙ A₁) ⊓ S * (ℂ ∙ A₂) : Submodule ℂ Mat4) =
            finrank ℂ (S * (ℂ ∙ A₂) : Submodule ℂ Mat4) := by rw [hS2_dim]; omega
        have heq1 : (S * (ℂ ∙ A₁) ⊓ S * (ℂ ∙ A₂) : Submodule ℂ Mat4) = S * (ℂ ∙ A₁) :=
          Submodule.eq_of_le_of_finrank_eq inf_le_left hEqDim1
        have heq2 : (S * (ℂ ∙ A₁) ⊓ S * (ℂ ∙ A₂) : Submodule ℂ Mat4) = S * (ℂ ∙ A₂) :=
          Submodule.eq_of_le_of_finrank_eq inf_le_right hEqDim2
        exact hNe (heq1.symm.trans heq2)
      have hSupLe : (S * (ℂ ∙ A₁) ⊔ S * (ℂ ∙ A₂) : Submodule ℂ Mat4) ≤ S * K := sup_le
        (mul_le_mul_left' (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (bK 0).2)))
        (mul_le_mul_left' (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (bK 1).2)))
      have hs := Submodule.finrank_sup_add_finrank_inf_eq
        (S * (ℂ ∙ A₁) : Submodule ℂ Mat4) (S * (ℂ ∙ A₂) : Submodule ℂ Mat4)
      rw [hDisj, finrank_bot, add_zero, hS1_dim, hS2_dim] at hs
      have h2leSup : finrank ℂ K ≤ finrank ℂ (S * (ℂ ∙ A₁) ⊔ S * (ℂ ∙ A₂) : Submodule ℂ Mat4) := by
        rw [h2, hs]
      exact h2leSup.trans (finrank_mono hSupLe)
  · by_cases hEx3 : ∃ A ∈ K, finrank ℂ (range A.mulVecLin) = 3
    · obtain ⟨A, hAK, hA3⟩ := hEx3
      exact h3.le.trans ((hSA_ge_rank3 A hA3).trans (finrank_mono (mul_le_mul_left'
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hAK)))))
    · let U₃ : Submodule ℂ Vec4 := (K.comap S.subtype).map φ.symm.toLinearMap
      have hU₃ : finrank ℂ U₃ = 3 := by
        have h1 : finrank ℂ (K.comap S.subtype) = 3 := by
          have := (Submodule.equivMapOfInjective S.subtype Subtype.val_injective
            (K.comap S.subtype)).finrank_eq
          rw [Submodule.map_comap_eq, S.range_subtype, inf_eq_right.mpr hKS] at this
          exact this.trans h3
        rw [← h1]; exact (Submodule.equivMapOfInjective _ φ.symm.injective _).symm.finrank_eq
      by_cases hEx2 : ∃ A ∈ K, 2 ≤ finrank ℂ (range A.mulVecLin)
      · obtain ⟨A₁, hA₁K, hA₁2⟩ := hEx2
        have hSA1 : 2 ≤ finrank ℂ ((S * (ℂ ∙ A₁) : Submodule ℂ Mat4)) := hSA_ge_rank2 A₁ hA₁2
        have hSA1le : (S * (ℂ ∙ A₁) : Submodule ℂ Mat4) ≤ S * K :=
          mul_le_mul_left' (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hA₁K))
        by_cases h3ge : 3 ≤ finrank ℂ ((S * (ℂ ∙ A₁) : Submodule ℂ Mat4))
        · exact h3.le.trans (h3ge.trans (finrank_mono hSA1le))
        · have hA₁rk2 : finrank ℂ (range A₁.mulVecLin) = 2 := by
            have hle4 : finrank ℂ (range A₁.mulVecLin) ≤ 4 := by
              simpa [Module.finrank_fin_fun] using Submodule.finrank_le (range A₁.mulVecLin)
            have hne3 : finrank ℂ (range A₁.mulVecLin) ≠ 3 := fun h => hEx3 ⟨A₁, hA₁K, h⟩
            have hne4 : finrank ℂ (range A₁.mulVecLin) ≠ 4 := fun h4 => by
              let x := φ.symm ⟨A₁, hKS hA₁K⟩
              have hMx : (φ x : Mat4) = A₁ := congrArg Subtype.val (φ.apply_symm_apply _)
              by_cases hx0 : x = 0
              · rw [← hMx, hx0, map_zero, Submodule.coe_zero, Matrix.mulVecLin_zero,
                  LinearMap.range_zero, finrank_bot] at h4; omega
              · have hr := LinearMap.finrank_range_add_finrank_ker A₁.mulVecLin
                rw [h4, Module.finrank_fin_fun] at hr
                have hker0 : ker A₁.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
                exact hx0 ((Submodule.mem_bot (R := ℂ)).mp
                  (hker0 ▸ mem_ker.mpr (by rw [← hMx]; exact hφ x)))
            omega
          have hKer2 : finrank ℂ (ker A₁.mulVecLin) = 2 := by
            have hr := LinearMap.finrank_range_add_finrank_ker A₁.mulVecLin
            rw [hA₁rk2, Module.finrank_fin_fun] at hr; omega
          obtain ⟨A₂, hA₂K, y, hyKer, hA₂y⟩ :
              ∃ A₂ ∈ K, ∃ y ∈ ker A₁.mulVecLin, A₂ *ᵥ y ≠ 0 := by
            by_contra hAll; push Not at hAll
            have hKerLe : ker A₁.mulVecLin ≤ ⟨⟨⟨{w : Vec4 | ∀ u ∈ U₃, (φ w : Mat4) *ᵥ u = 0},
                fun ha hb v hv => by rw [map_add, Submodule.coe_add, Matrix.add_mulVec, ha v hv,
                  hb v hv, add_zero]⟩, fun _ _ => by simp⟩,
                fun c _ hw v hv => by rw [map_smul, SetLike.val_smul, Matrix.smul_mulVec, hw v hv,
                  smul_zero]⟩ := by
              rintro w hw _ ⟨⟨A, hAS⟩, hAK, rfl⟩
              rw [hSkew w _, LinearEquiv.coe_coe, show (φ (φ.symm ⟨A, hAS⟩) : Mat4) = A from
                congrArg Subtype.val (φ.apply_symm_apply _), hAll A hAK w hw, neg_zero]
            have := (hKer2.symm.le.trans (finrank_mono hKerLe)).trans (hRigid U₃ hU₃); omega
          obtain ⟨M, hMS, hMA₂y⟩ : ∃ M ∈ S, M *ᵥ (A₂ *ᵥ y) ≠ 0 := by
            by_contra h; push Not at h; exact hA₂y (hNoR _ h)
          have hNotMem : M * A₂ ∉ (S * (ℂ ∙ A₁) : Submodule ℂ Mat4) := fun hMem => hMA₂y <| by
            rw [Matrix.mulVec_mulVec]
            exact mul_span_singleton_mulVec_eq_zero (mem_ker.mp hyKer) hMem
          have hLt : (S * (ℂ ∙ A₁) : Submodule ℂ Mat4) < S * K := lt_of_le_of_ne hSA1le fun hEq =>
            hNotMem (hEq ▸ mul_mem_mul hMS hA₂K)
          have := Submodule.finrank_lt_finrank_of_lt hLt; omega
      · push Not at hEx2
        have hRkLe1 : ∀ A ∈ K, finrank ℂ (range A.mulVecLin) ≤ 1 := fun A hA =>
          Nat.lt_succ_iff.mp (by have := hEx2 A hA; omega)
        rcases allSingular_rank_le_one_fin_four K hRkLe1 with ⟨a, ha0, hImg⟩ | ⟨V₃, hV₃, hKer⟩
        · exfalso
          refine hNo31 ⟨U₃, ℂ ∙ a, hU₃, finrank_span_singleton ha0,
            fun M hM _ ⟨⟨A, hAS⟩, hAK, hEq⟩ => ?_⟩
          rw [← hEq]
          let x := φ.symm ⟨M, hM⟩
          have hMx : (φ x : Mat4) = M := congrArg Subtype.val (φ.apply_symm_apply _)
          rw [← hMx, hSkew x _, LinearEquiv.coe_coe, show (φ (φ.symm ⟨A, hAS⟩) : Mat4) = A from
            congrArg Subtype.val (φ.apply_symm_apply _)]
          exact (ℂ ∙ a).neg_mem (hImg A hAK ⟨x, rfl⟩)
        · exfalso
          have hU₃le : U₃ ≤ ⟨⟨⟨{w : Vec4 | ∀ v ∈ V₃, (φ w : Mat4) *ᵥ v = 0},
              fun ha hb v hv => by rw [map_add, Submodule.coe_add, Matrix.add_mulVec, ha v hv,
                hb v hv, add_zero]⟩, fun _ _ => by simp⟩,
              fun c _ hw v hv => by rw [map_smul, SetLike.val_smul, Matrix.smul_mulVec, hw v hv,
                smul_zero]⟩ := by
            rintro _ ⟨⟨A, hAS⟩, hAK, rfl⟩ v hv
            rw [LinearEquiv.coe_coe, show (φ (φ.symm ⟨A, hAS⟩) : Mat4) = A from
              congrArg Subtype.val (φ.apply_symm_apply _)]
            exact hKer A hAK v hv
          have := (hU₃.symm.le.trans (finrank_mono hU₃le)).trans (hRigid V₃ hV₃); omega
  · have hKeqS : K = S := Submodule.eq_of_le_of_finrank_eq hKS (by
      rw [h4, ← φ.finrank_eq, Module.finrank_fin_fun])
    rw [hKeqS]
    obtain ⟨u₁, hu₁3⟩ := hRk3Ex
    let A₁ : Mat4 := (φ u₁).1
    have hSA1 : 3 ≤ finrank ℂ ((S * (ℂ ∙ A₁) : Submodule ℂ Mat4)) := hSA_ge_rank3 A₁ hu₁3
    have hSA1le : (S * (ℂ ∙ A₁) : Submodule ℂ Mat4) ≤ S * S :=
      mul_le_mul_left' (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (φ u₁).2))
    have hu₁0 : u₁ ≠ 0 := fun h0 => by
      rw [h0, map_zero, Submodule.coe_zero, Matrix.mulVecLin_zero, LinearMap.range_zero,
        finrank_bot] at hu₁3; omega
    obtain ⟨A₂, hA₂S, hA₂u⟩ : ∃ A₂ ∈ S, A₂ *ᵥ u₁ ≠ 0 := by
      by_contra h; push Not at h; exact hu₁0 (hNoR u₁ h)
    obtain ⟨M, hMS, hMA₂u⟩ : ∃ M ∈ S, M *ᵥ (A₂ *ᵥ u₁) ≠ 0 := by
      by_contra h; push Not at h; exact hA₂u (hNoR _ h)
    have hNotMem : M * A₂ ∉ (S * (ℂ ∙ A₁) : Submodule ℂ Mat4) := fun hMem => hMA₂u <| by
      rw [Matrix.mulVec_mulVec]
      exact mul_span_singleton_mulVec_eq_zero (hφ u₁) hMem
    have hLt : (S * (ℂ ∙ A₁) : Submodule ℂ Mat4) < S * S := lt_of_le_of_ne hSA1le fun hEq =>
      hNotMem (hEq ▸ mul_mem_mul hMS hA₂S)
    have hS4 : finrank ℂ S = 4 := by rw [← φ.finrank_eq, Module.finrank_fin_fun]
    have := Submodule.finrank_lt_finrank_of_lt hLt; omega

/-- Every irreducible, non-`(3, 1)`-compressed 4-dimensional Koszul subspace `S ≤ M_4(ℂ)` contains
an invertible matrix in `S * S`. -/
theorem exists_isUnit_mem_sq_of_isKoszulSubspace
    (S : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (hIrr : ∀ W : Submodule ℂ (Fin 4 → ℂ), (∀ M ∈ S, ∀ v ∈ W, M *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hNo31 : ¬ ∃ V W : Submodule ℂ (Fin 4 → ℂ), finrank ℂ V = 3 ∧ finrank ℂ W = 1 ∧
      ∀ M ∈ S, ∀ v ∈ V, M *ᵥ v ∈ W)
    (hKosz : IsKoszulSubspace S) :
    ∃ G ∈ (S * S : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ)), IsUnit G := by
  obtain ⟨φ, hφ⟩ := hKosz
  have hNoL := no_left_ker_of_irreducible (by omega) hIrr
  have hSkew := koszul_skew φ hφ
  obtain ⟨x₀, hx₀3⟩ := koszul_exists_rank_three hIrr hNo31 φ hφ
  let V₀ := range (φ x₀ : Mat4).mulVecLin
  obtain ⟨w, hw3, hwNotV₀⟩ : ∃ w : Vec4, finrank ℂ (range (φ w : Mat4).mulVecLin) = 3 ∧ w ∉ V₀ := by
    by_cases hx₀Not : x₀ ∉ V₀
    · exact ⟨x₀, hx₀3, hx₀Not⟩
    · have hV₀ne : V₀ ≠ ⊤ := fun ht => by
        change finrank ℂ V₀ = 3 at hx₀3
        rw [ht, finrank_top, Module.finrank_fin_fun] at hx₀3; omega
      obtain ⟨u, huNot⟩ : ∃ u : Vec4, u ∉ V₀ := by
        by_contra h; push Not at h; exact hV₀ne (eq_top_iff.mpr fun z _ => h z)
      obtain ⟨r, c, hdet0⟩ := exists_submatrix_three_det_ne_zero_of_rank_three hx₀3
      obtain ⟨t₀, hSubDet', ht0ne'⟩ := exists_t_det_add_smul_and_lin_ne_zero
        ((φ x₀ : Mat4).submatrix r c) ((φ u : Mat4).submatrix r c) hdet0 0 1 (Or.inr one_ne_zero)
      have ht0ne : t₀ ≠ 0 := by simpa using ht0ne'
      have hwNot : x₀ + t₀ • u ∉ V₀ := fun hMem => huNot (by
        have h1 := V₀.sub_mem hMem (not_not.mp hx₀Not)
        rw [add_sub_cancel_left] at h1
        have h2 := V₀.smul_mem t₀⁻¹ h1
        rwa [smul_smul, inv_mul_cancel₀ ht0ne, one_smul] at h2)
      have hSubDet : ((φ (x₀ + t₀ • u) : Mat4).submatrix r c).det ≠ 0 := by
        have hEq : (φ (x₀ + t₀ • u) : Mat4).submatrix r c =
            (φ x₀ : Mat4).submatrix r c + t₀ • (φ u : Mat4).submatrix r c :=
          Matrix.ext fun i j => by simp
        rwa [hEq]
      have hGe3 := finrank_range_ge_three_of_submatrix_det_ne_zero hSubDet
      have hNe4 : finrank ℂ (range (φ (x₀ + t₀ • u) : Mat4).mulVecLin) ≠ 4 := fun h4 => by
        have hw0 : x₀ + t₀ • u ≠ 0 := fun h0 => hwNot (h0 ▸ V₀.zero_mem)
        have hr := LinearMap.finrank_range_add_finrank_ker (φ (x₀ + t₀ • u) : Mat4).mulVecLin
        rw [h4, Module.finrank_fin_fun] at hr
        have hker0 : ker (φ (x₀ + t₀ • u) : Mat4).mulVecLin = ⊥ :=
          Submodule.finrank_eq_zero.mp (by omega)
        exact hw0 ((Submodule.mem_bot (R := ℂ)).mp (hker0 ▸ mem_ker.mpr (hφ (x₀ + t₀ • u))))
      have hLe4 : finrank ℂ (range (φ (x₀ + t₀ • u) : Mat4).mulVecLin) ≤ 4 := by
        simpa [Module.finrank_fin_fun] using
          Submodule.finrank_le (range (φ (x₀ + t₀ • u) : Mat4).mulVecLin)
      exact ⟨x₀ + t₀ • u, by omega, hwNot⟩
  let A : Mat4 := (φ w).1
  have hw0 : w ≠ 0 := fun h0 => hwNotV₀ (h0 ▸ V₀.zero_mem)
  have hKerA : ker A.mulVecLin = ℂ ∙ w := (Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (mem_ker.mpr (hφ w)))) (by
      have hr := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
      rw [hw3, Module.finrank_fin_fun] at hr; rw [finrank_span_singleton hw0]; omega)).symm
  have hAX0_rk : finrank ℂ (range (A * (φ x₀ : Mat4)).mulVecLin) = 3 := by
    have hDisj : V₀ ⊓ ker A.mulVecLin = ⊥ := (Submodule.eq_bot_iff _).mpr fun v ⟨hv0, hvk⟩ => by
      have hvk' : v ∈ ℂ ∙ w := hKerA ▸ hvk
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hvk'
      by_cases hc : c = 0
      · simp [hc]
      · exfalso; refine hwNotV₀ (by
          have := V₀.smul_mem c⁻¹ hv0; rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this)
    rw [Matrix.mulVecLin_mul, LinearMap.range_comp]
    have hrn := finrank_map_add_finrank_inf_ker' A.mulVecLin V₀
    change finrank ℂ V₀ = 3 at hx₀3
    rw [hDisj, finrank_bot, add_zero, hx₀3] at hrn; exact hrn
  obtain ⟨y₀, hy₀0, hy₀A⟩ : ∃ y₀ : Vec4, y₀ ≠ 0 ∧ Aᵀ *ᵥ y₀ = 0 := by
    have hDetA : A.det = 0 := by
      by_contra hne
      obtain ⟨⟨A', Ai, _, hAiA⟩, hEq⟩ :=
        (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hne)
      have hAiA' : Ai * (φ w : Mat4) = 1 := by
        change Ai * A = 1; rw [← show A' = A from hEq]; exact hAiA
      exact hw0 (by simpa [Matrix.mulVec_mulVec, hAiA'] using congrArg (Ai *ᵥ ·) (hφ w))
    exact Matrix.exists_mulVec_eq_zero_iff.mpr (by rwa [Matrix.det_transpose])
  obtain ⟨B₀, hB₀S, hl₀0⟩ : ∃ B₀ ∈ S, B₀ᵀ *ᵥ y₀ ≠ 0 := by
    by_contra h; push Not at h; exact hy₀0 (hNoL y₀ h)
  let l₀ : Vec4 := B₀ᵀ *ᵥ y₀
  obtain ⟨x₁, j₁, hx₁⟩ : ∃ x₁ : Vec4, ∃ j₁ : Fin 4, ((φ x₁ : Mat4)ᵀ *ᵥ l₀) j₁ ≠ 0 := by
    by_contra h; push Not at h
    exact hl₀0 (hNoL l₀ fun M hM => funext fun j => by
      let u := φ.symm ⟨M, hM⟩
      have hMu : (φ u : Mat4) = M := congrArg Subtype.val (φ.apply_symm_apply _)
      rw [← hMu]; exact h u j)
  obtain ⟨r, c, hdetAX0⟩ := exists_submatrix_three_det_ne_zero_of_rank_three hAX0_rk
  obtain ⟨t₀, hSubDet', hlX'⟩ := exists_t_det_add_smul_and_lin_ne_zero
    ((A * (φ x₀ : Mat4)).submatrix r c) ((A * (φ x₁ : Mat4)).submatrix r c) hdetAX0
    (((φ x₀ : Mat4)ᵀ *ᵥ l₀) j₁) (((φ x₁ : Mat4)ᵀ *ᵥ l₀) j₁) (Or.inr hx₁)
  let x : Vec4 := x₀ + t₀ • x₁
  let X : Mat4 := (φ x).1
  have hSubDet : ((A * X).submatrix r c).det ≠ 0 := by
    have hEq : (A * X).submatrix r c =
        (A * (φ x₀ : Mat4)).submatrix r c + t₀ • (A * (φ x₁ : Mat4)).submatrix r c :=
      Matrix.ext fun i j => by simp [X, x, Matrix.mul_add]
    rwa [hEq]
  have hAX_rk : finrank ℂ (range (A * X).mulVecLin) = 3 := by
    have hGe3 := finrank_range_ge_three_of_submatrix_det_ne_zero hSubDet
    have hLe3 : finrank ℂ (range (A * X).mulVecLin) ≤ 3 := by
      have hsub : range (A * X).mulVecLin ≤ range A.mulVecLin := by
        rintro _ ⟨v, rfl⟩; exact ⟨X *ᵥ v, by simp [Matrix.mulVec_mulVec]⟩
      exact (finrank_mono hsub).trans hw3.le
    omega
  have hx0 : x ≠ 0 := fun h0 => by
    have : A * X = 0 := by simp [X, h0]
    rw [this, Matrix.mulVecLin_zero, LinearMap.range_zero, finrank_bot] at hAX_rk; omega
  have hlX : (Xᵀ *ᵥ l₀) j₁ ≠ 0 := by
    have hEq : (Xᵀ *ᵥ l₀) j₁ = ((φ x₀ : Mat4)ᵀ *ᵥ l₀) j₁ + t₀ * ((φ x₁ : Mat4)ᵀ *ᵥ l₀) j₁ := by
      simp [X, x, Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mulVec,
        Matrix.smul_mulVec]
    rwa [hEq]
  let y : Vec4 := Pi.single j₁ 1
  let Y : Mat4 := (φ y).1
  have hPair : y₀ ⬝ᵥ ((B₀ * Y) *ᵥ x) ≠ 0 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    change l₀ ⬝ᵥ ((φ y : Mat4) *ᵥ x) ≠ 0
    rw [hSkew y x, dotProduct_neg, neg_ne_zero]
    change l₀ ⬝ᵥ (X *ᵥ Pi.single j₁ 1) ≠ 0
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_single, mul_one]
    exact hlX
  exact exists_isUnit_mem_sq_of_rank_three_mul S (φ w).2 (φ x).2 hB₀S (φ y).2 hAX_rk
    (by rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec, hy₀A, Matrix.mulVec_zero])
    (by rw [← Matrix.mulVec_mulVec, hφ x, Matrix.mulVec_zero]) hPair

/-- **Class III (`IsKoszulSubspace`) word expansion**: every irreducible, non-`(3, 1)`-compressed
4-dimensional Koszul subspace `S ⊆ M_4(ℂ)` satisfies `HasWordExpansion S`. -/
theorem hasWordExpansion_of_isKoszulSubspace
    (S : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (hIrr : ∀ W : Submodule ℂ (Fin 4 → ℂ), (∀ M ∈ S, ∀ v ∈ W, M *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hNo31 : ¬ ∃ V W : Submodule ℂ (Fin 4 → ℂ), finrank ℂ V = 3 ∧ finrank ℂ W = 1 ∧
      ∀ M ∈ S, ∀ v ∈ V, M *ᵥ v ∈ W)
    (hKosz : IsKoszulSubspace S) :
    HasWordExpansion S := by
  obtain ⟨G, hGsq, hGu⟩ := exists_isUnit_mem_sq_of_isKoszulSubspace S hIrr hNo31 hKosz
  refine hasWordExpansion_of_unit_mem_pow (q := 2) (by norm_num)
    (by rwa [pow_two]) hGu fun m hm hle K hKS => ?_
  rcases (by omega : m = 1 ∨ m = 2) with rfl | rfl
  · rw [wordExpand_one]
  · rw [wordExpand_two]
    exact (finrank_le_mul_of_isKoszulSubspace S hIrr hNo31 hKosz hKS).trans
      (finrank_mono le_sup_left)

end Matrix
