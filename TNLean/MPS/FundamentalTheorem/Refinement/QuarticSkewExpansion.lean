/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.FundamentalTheorem.Refinement.QuarticAllSingularSmallU
import TNLean.MPS.FundamentalTheorem.Refinement.QuarticWordExpansion

/-!
# Word expansion for `D = 4` surjective row-bordered `Skew_3(ℂ)` subspaces

Proves `Matrix.HasWordExpansion` for Class II (surjective row-bordered `Skew_3(ℂ)` subspaces in
`M_4(ℂ)`) feeding the unconditional `D = 4` and multi-4-block Theorem 4.1 proofs for
de las Cuevas--Cirac--Schuch--Pérez-García, arXiv:1708.00029, Theorem 4.1, lines 715--818:

1. `Matrix.rowSpace_expansion_fin_four`: row-space expansion `dim V ≤ dim (V · S₀)` for
   irreducible subspaces of `M_4(ℂ)` that are neither `(2, 1)`-compressed nor transposed
   `(2, 1)`-compressed.
2. `Matrix.finrank_le_mul_add_mul_of_borderedSkew_std`: step-2 expansion
   `dim K ≤ dim (S₀ * K + K * S₀)` for normalized row-bordered `Skew_3(ℂ)` subspaces.
3. `Matrix.exists_isUnit_mem_sq_of_borderedSkew_std`: existence of an invertible matrix in
   `S₀ * S₀` via the Master Rank-3 Invertible-Square Lemma.
4. `Matrix.hasWordExpansion_of_isRowBorderedSkewThree`: full `q = 2` `HasWordExpansion` for all
   irreducible non-`(2, 1)`/non-`(2, 1)ᵀ`-compressed `IsRowBorderedSkewThree` subspaces.

**Scope restriction (Class II `D = 4` word expansion):** Handles the surjective row-bordered
`Skew_3(ℂ)` branch of the `M_4(ℂ)` all-singular classification; see
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

open Module (finrank)
open Submodule (finrank_mono mem_map mem_map_of_mem mul_mem_mul mem_sup_left mem_sup_right)
open LinearMap (ker range mem_ker)
open scoped Matrix BigOperators Pointwise

namespace Matrix

private abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℂ
private abbrev Vec4 := Fin 4 → ℂ
private abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℂ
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

private theorem exists_forall_poly3_ne_zero {n : ℕ}
    (coeffs : Fin n → ℂ × ℂ × ℂ × ℂ)
    (hne : ∀ i : Fin n, (coeffs i).1 ≠ 0 ∨ (coeffs i).2.1 ≠ 0 ∨
      (coeffs i).2.2.1 ≠ 0 ∨ (coeffs i).2.2.2 ≠ 0) :
    ∃ t : ℂ, ∀ i : Fin n,
      (coeffs i).1 + (coeffs i).2.1 * t + (coeffs i).2.2.1 * t ^ 2 +
        (coeffs i).2.2.2 * t ^ 3 ≠ 0 := by
  let p : Fin n → Polynomial ℂ := fun i =>
    Polynomial.C (coeffs i).1 + Polynomial.C (coeffs i).2.1 * Polynomial.X +
    Polynomial.C (coeffs i).2.2.1 * Polynomial.X ^ 2 +
    Polynomial.C (coeffs i).2.2.2 * Polynomial.X ^ 3
  have hp : ∀ i ∈ (Finset.univ : Finset (Fin n)), p i ≠ 0 := fun i _ h0 => by
    have hc (k : ℕ) : (p i).coeff k = 0 := by rw [h0, Polynomial.coeff_zero]
    rcases hne i with h | h | h | h
    · exact h (by simpa [p] using hc 0)
    · exact h (by simpa [p] using hc 1)
    · exact h (by simpa [p] using hc 2)
    · exact h (by simpa [p] using hc 3)
  obtain ⟨t, ht⟩ := exists_forall_eval_ne_zero Finset.univ p hp
  exact ⟨t, fun i => by simpa [p] using ht i (Finset.mem_univ i)⟩

private def cross3 (a b : Vec3) : Vec3 :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

private def cross3RightLM (x : Vec3) : Vec3 →ₗ[ℂ] Vec3 :=
  ⟨⟨fun k => cross3 k x, fun _ _ => funext fun i => by fin_cases i <;> simp [cross3] <;> ring⟩,
   fun _ _ => funext fun i => by fin_cases i <;> simp [cross3] <;> ring⟩

private theorem cross3_eq_zero_iff {a b : Vec3} (ha : a ≠ 0) :
    cross3 a b = 0 ↔ ∃ c : ℂ, b = c • a := by
  constructor
  · intro h
    have h0 : a 1 * b 2 - a 2 * b 1 = 0 := congrFun h 0
    have h1 : a 2 * b 0 - a 0 * b 2 = 0 := congrFun h 1
    have h2 : a 0 * b 1 - a 1 * b 0 = 0 := congrFun h 2
    obtain ⟨k, hka⟩ : ∃ k : Fin 3, a k ≠ 0 := by
      by_contra h0'; push Not at h0'; exact ha (funext h0')
    refine ⟨b k / a k, funext fun i => mul_left_cancel₀ hka ?_⟩
    change a k * b i = a k * (b k / a k * a i)
    rw [← mul_assoc, mul_div_cancel₀ _ hka]
    fin_cases k <;> fin_cases i <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk];
       first | linear_combination | linear_combination h0 | linear_combination -h0
             | linear_combination h1 | linear_combination -h1
             | linear_combination h2 | linear_combination -h2)
  · rintro ⟨c, rfl⟩; ext i; fin_cases i <;> simp [cross3] <;> ring

private theorem finrank_range_cross3RightLM {x : Vec3} (hx : x ≠ 0) :
    finrank ℂ (range (cross3RightLM x)) = 2 := by
  have hker : ker (cross3RightLM x) = ℂ ∙ x := by
    ext k; simp only [mem_ker, Submodule.mem_span_singleton]
    have hflip : cross3 k x = -cross3 x k := funext fun i => by
      fin_cases i <;> simp [cross3] <;> ring
    change cross3 k x = 0 ↔ _
    rw [hflip, neg_eq_zero, cross3_eq_zero_iff hx]
    exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩
  have hr := LinearMap.finrank_range_add_finrank_ker (cross3RightLM x)
  rw [hker, finrank_span_singleton hx, Module.finrank_fin_fun] at hr
  omega

private theorem range_cross3_right_eq_perp {a : Vec3} (ha : a ≠ 0) :
    ∀ w : Vec3, (∀ b : Vec3, cross3 a b ⬝ᵥ w = 0) → ∃ c : ℂ, w = c • a := fun w hw => by
  have h0 : cross3 a w = 0 := funext fun i => by
    have hi := hw (Pi.single i 1)
    fin_cases i <;> (simp [cross3, dotProduct, Fin.sum_univ_three] at hi ⊢; linear_combination -hi)
  exact (cross3_eq_zero_iff ha).mp h0

private def skewKLM (Rinv : Mat4) : Mat4 →ₗ[ℂ] Vec3 :=
  ⟨⟨fun M => ![(Rinv * M) 2 1, (Rinv * M) 0 2, (Rinv * M) 1 0], fun _ _ => funext fun i => by
    fin_cases i <;> simp [Matrix.mul_add]⟩, fun _ _ => funext fun i => by fin_cases i <;> simp⟩

private theorem skew_diag_zero {Rinv M : Mat4}
    (hForm : (∀ i : Fin 3, (Rinv * M) i.castSucc 3 = 0) ∧
      (∀ i j : Fin 3, (Rinv * M) j.castSucc i.castSucc = -(Rinv * M) i.castSucc j.castSucc))
    (i : Fin 3) : (Rinv * M) i.castSucc i.castSucc = 0 :=
  (mul_eq_zero.mp (show (2 : ℂ) * (Rinv * M) i.castSucc i.castSucc = 0 by
    have h := hForm.2 i i; linear_combination h)).resolve_left two_ne_zero

private theorem skew_entries {Rinv M : Mat4}
    (hForm : (∀ i : Fin 3, (Rinv * M) i.castSucc 3 = 0) ∧
      (∀ i j : Fin 3, (Rinv * M) j.castSucc i.castSucc = -(Rinv * M) i.castSucc j.castSucc)) :
    (Rinv * M) 0 0 = 0 ∧ (Rinv * M) 1 1 = 0 ∧ (Rinv * M) 2 2 = 0 ∧
    (Rinv * M) 0 1 = -(Rinv * M) 1 0 ∧ (Rinv * M) 1 2 = -(Rinv * M) 2 1 ∧
    (Rinv * M) 2 0 = -(Rinv * M) 0 2 ∧
    (Rinv * M) 0 3 = 0 ∧ (Rinv * M) 1 3 = 0 ∧ (Rinv * M) 2 3 = 0 :=
  ⟨skew_diag_zero hForm 0, skew_diag_zero hForm 1, skew_diag_zero hForm 2,
   hForm.2 1 0, hForm.2 2 1, hForm.2 0 2, hForm.1 0, hForm.1 1, hForm.1 2⟩

private theorem skew_rinv_mulVec {Rinv M : Mat4}
    (hForm : (∀ i : Fin 3, (Rinv * M) i.castSucc 3 = 0) ∧
      (∀ i j : Fin 3, (Rinv * M) j.castSucc i.castSucc = -(Rinv * M) i.castSucc j.castSucc))
    (v : Vec4) (i : Fin 3) :
    ((Rinv * M) *ᵥ v) i.castSucc = cross3 (skewKLM Rinv M) (fun j => v j.castSucc) i := by
  obtain ⟨h00, h11, h22, h01, h12, h20, h03, h13, h23⟩ := skew_entries hForm
  fin_cases i <;>
    (simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, cross3, skewKLM, LinearMap.coe_mk,
      AddHom.coe_mk, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.castSucc_zero,
      Fin.castSucc_one, Fin.reduceCastSucc, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, h00, h11, h22, h01, h12, h20,
      h03, h13, h23]; ring)

private theorem skew_transpose_mulVec_top3 {Rinv M : Mat4}
    (hForm : (∀ i : Fin 3, (Rinv * M) i.castSucc 3 = 0) ∧
      (∀ i j : Fin 3, (Rinv * M) j.castSucc i.castSucc = -(Rinv * M) i.castSucc j.castSucc))
    (u : Vec3) :
    Mᵀ *ᵥ (Rinvᵀ *ᵥ ![u 0, u 1, u 2, 0]) =
      ![cross3 u (skewKLM Rinv M) 0, cross3 u (skewKLM Rinv M) 1,
        cross3 u (skewKLM Rinv M) 2, 0] := by
  rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul]
  obtain ⟨h00, h11, h22, h01, h12, h20, h03, h13, h23⟩ := skew_entries hForm
  ext j; fin_cases j <;>
    (simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_four, cross3,
      skewKLM, LinearMap.coe_mk, AddHom.coe_mk, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, h00, h11, h22, h01, h12, h20, h03, h13, h23]; ring)

private theorem skew_kLM_surj {S₀ : Submodule ℂ Mat4} {Rinv : Mat4}
    (hSurj : ∀ K : Mat3, Kᵀ = -K →
      ∃ M ∈ S₀, ∀ i j : Fin 3, (Rinv * M) i.castSucc j.castSucc = K i j) :
    S₀.map (skewKLM Rinv) = ⊤ := eq_top_iff.mpr fun v _ => by
  let Km : Mat3 := Matrix.of ![![0, -v 2, v 1], ![v 2, 0, -v 0], ![-v 1, v 0, 0]]
  obtain ⟨M, hMS, hMK⟩ :=
    hSurj Km (Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> simp [Km])
  refine ⟨M, hMS, funext fun i => ?_⟩
  fin_cases i
  · simpa [skewKLM, Km] using hMK 2 1
  · simpa [skewKLM, Km] using hMK 0 2
  · simpa [skewKLM, Km] using hMK 1 0

private theorem borderedSkew_ker_dim_one {S₀ : Submodule ℂ Mat4} {R Rinv : Mat4}
    (hRRi : R * Rinv = 1)
    (hForm : ∀ M ∈ S₀, (∀ i : Fin 3, (Rinv * M) i.castSucc 3 = 0) ∧
      (∀ i j : Fin 3, (Rinv * M) j.castSucc i.castSucc = -(Rinv * M) i.castSucc j.castSucc))
    {M : Mat4} (hM : M ∈ S₀)
    (hk : (![(Rinv * M) 2 1, (Rinv * M) 0 2, (Rinv * M) 1 0] : Vec3) ≠ 0)
    (hl : (Rinv * M) 3 3 ≠ 0) :
    let kM : Vec3 := ![(Rinv * M) 2 1, (Rinv * M) 0 2, (Rinv * M) 1 0]
    let rM : Vec3 := fun j => (Rinv * M) 3 j.castSucc
    let lamM : ℂ := (Rinv * M) 3 3
    let x₀ : Vec4 := ![lamM * kM 0, lamM * kM 1, lamM * kM 2, -(rM ⬝ᵥ kM)]
    x₀ ≠ 0 ∧ M *ᵥ x₀ = 0 ∧
    (∀ z : Vec4, M *ᵥ z = 0 → ∃ c : ℂ, z = c • x₀) ∧
    finrank ℂ (range M.mulVecLin) = 3 := by
  intro kM rM lamM x₀
  have hRinvMulVec (v : Vec4) (i : Fin 3) :
      ((Rinv * M) *ᵥ v) i.castSucc = cross3 kM (fun j => v j.castSucc) i :=
    skew_rinv_mulVec (hForm M hM) v i
  have hx₀0 : x₀ ≠ 0 := fun h0 => hk (funext fun i => (mul_eq_zero.mp (by
    have hi := congrFun h0 i.castSucc
    fin_cases i <;> simpa [x₀, kM, lamM] using hi)).resolve_left hl)
  have hMx₀ : M *ᵥ x₀ = 0 := by
    suffices h : (Rinv * M) *ᵥ x₀ = 0 by
      simpa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hRRi] using congrArg (R *ᵥ ·) h
    ext i; refine Fin.lastCases ?_ (fun a => ?_) i
    · change ((Rinv * M) *ᵥ x₀) 3 = 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, x₀, rM, lamM,
        Fin.sum_univ_three, Fin.isValue, Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    · rw [hRinvMulVec x₀ a]
      have htop : (fun j : Fin 3 => x₀ j.castSucc) = lamM • kM := funext fun j => by
        fin_cases j <;> simp [x₀]
      rw [htop]
      exact congrFun ((cross3_eq_zero_iff hk).mpr ⟨lamM, rfl⟩) a
  have hKerSub : ∀ z : Vec4, M *ᵥ z = 0 → ∃ c : ℂ, z = c • x₀ := fun z hz => by
    have hRz : (Rinv * M) *ᵥ z = 0 := by rw [← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero]
    have hcr : cross3 kM (fun j => z j.castSucc) = 0 := funext fun a => by
      rw [← hRinvMulVec z a]; exact congrFun hRz a.castSucc
    obtain ⟨t, ht⟩ := (cross3_eq_zero_iff hk).mp hcr
    have h3 : (rM ⬝ᵥ fun j => z j.castSucc) + lamM * z 3 = 0 := by
      have h := congrFun hRz 3
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, rM, lamM,
        Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, add_assoc] using h
    rw [ht, dotProduct_smul, smul_eq_mul] at h3
    have hl' : lamM ≠ 0 := hl
    have hz0 : z 0 = t * kM 0 := congrFun ht 0
    have hz1 : z 1 = t * kM 1 := congrFun ht 1
    have hz2 : z 2 = t * kM 2 := congrFun ht 2
    refine ⟨t / lamM, funext fun i => ?_⟩
    fin_cases i
    · change z 0 = t / lamM * (lamM * kM 0); rw [hz0]; field_simp [hl']
    · change z 1 = t / lamM * (lamM * kM 1); rw [hz1]; field_simp [hl']
    · change z 2 = t / lamM * (lamM * kM 2); rw [hz2]; field_simp [hl']
    · change z 3 = t / lamM * -(rM ⬝ᵥ kM)
      have hz3 : lamM * z 3 = -(t * (rM ⬝ᵥ kM)) := by linear_combination h3
      exact mul_left_cancel₀ hl' (by rw [hz3]; field_simp [hl'])
  have hRk3 : finrank ℂ (range M.mulVecLin) = 3 := by
    have hkerEq : ker M.mulVecLin = ℂ ∙ x₀ := by
      ext z; simp only [mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
      exact ⟨fun hz => by obtain ⟨c, hc⟩ := hKerSub z hz; exact ⟨c, hc.symm⟩,
        fun ⟨c, hc⟩ => by rw [← hc, Matrix.mulVec_smul, hMx₀, smul_zero]⟩
    have hr := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [hkerEq, finrank_span_singleton hx₀0, Module.finrank_fin_fun] at hr; omega
  exact ⟨hx₀0, hMx₀, hKerSub, hRk3⟩

/-- **Row-space expansion in `M_4(ℂ)`**: for any irreducible subspace `S₀ ≤ M_4(ℂ)` that is neither
`(2, 1)`-compressed nor transposed `(2, 1)`-compressed, every subspace `V ≤ ℂ^4` expands under
transpose action: `dim V ≤ dim (⨆ M ∈ S₀, Mᵀ(V))`. -/
theorem rowSpace_expansion_fin_four {S₀ : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ)}
    (hIrr : ∀ W : Submodule ℂ (Fin 4 → ℂ), (∀ M ∈ S₀, ∀ v ∈ W, M *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hNo21 : ¬ ∃ V W : Submodule ℂ (Fin 4 → ℂ), finrank ℂ V = 2 ∧ finrank ℂ W = 1 ∧
      ∀ M ∈ S₀, ∀ v ∈ V, M *ᵥ v ∈ W)
    (hNo21T : ¬ ∃ V W : Submodule ℂ (Fin 4 → ℂ), finrank ℂ V = 2 ∧ finrank ℂ W = 1 ∧
      ∀ M ∈ S₀, ∀ v ∈ V, Mᵀ *ᵥ v ∈ W)
    (V : Submodule ℂ (Fin 4 → ℂ)) :
    finrank ℂ V ≤ finrank ℂ (⨆ M ∈ S₀, V.map Mᵀ.mulVecLin : Submodule ℂ (Fin 4 → ℂ)) := by
  let VS : Submodule ℂ Vec4 := ⨆ M ∈ S₀, V.map Mᵀ.mulVecLin
  change finrank ℂ V ≤ finrank ℂ VS
  have hVle4 : finrank ℂ V ≤ 4 := by simpa [Module.finrank_fin_fun] using Submodule.finrank_le V
  have hMemVS : ∀ M ∈ S₀, ∀ v ∈ V, Mᵀ *ᵥ v ∈ VS := fun M hM v hv =>
    Submodule.mem_iSup_of_mem M (Submodule.mem_iSup_of_mem hM (mem_map_of_mem hv))
  have hExtend (U : Submodule ℂ Vec4) (k : ℕ) (hk : finrank ℂ U ≤ k) (hk4 : k ≤ 4) :
      ∃ U' : Submodule ℂ Vec4, U ≤ U' ∧ finrank ℂ U' = k := by
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl U
    have hCdim : finrank ℂ U + finrank ℂ C = 4 := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_add_eq_of_isCompl hC
    let bC := Module.finBasisOfFinrankEq ℂ C rfl
    let f : Fin (k - finrank ℂ U) → Vec4 := fun j => (bC ⟨j.1, by omega⟩ : Vec4)
    have hli : LinearIndependent ℂ f :=
      (bC.linearIndependent.map' C.subtype (Submodule.ker_subtype C)).comp
        (fun j : Fin (k - finrank ℂ U) => ⟨j.1, by omega⟩) (fun _ _ h => Fin.ext (by simpa using h))
    have hDisj : U ⊓ Submodule.span ℂ (Set.range f) = ⊥ := le_bot_iff.mp
      ((inf_le_inf_left U (Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact (bC _).2))).trans
        hC.inf_eq_bot.le)
    refine ⟨U ⊔ Submodule.span ℂ (Set.range f), le_sup_left, ?_⟩
    have hs := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span ℂ (Set.range f))
    rw [hDisj, finrank_bot, add_zero, finrank_span_eq_card hli, Fintype.card_fin] at hs; omega
  rcases (by omega : finrank ℂ V = 0 ∨ finrank ℂ V = 1 ∨ finrank ℂ V = 2 ∨
      finrank ℂ V = 3 ∨ finrank ℂ V = 4) with h0 | h1 | h2 | h3 | h4
  · omega
  · obtain ⟨y, hyV, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := V) fun hb => by
      rw [hb, finrank_bot] at h1; omega
    obtain ⟨M, hMS, hMy⟩ : ∃ M ∈ S₀, Mᵀ *ᵥ y ≠ 0 := by
      by_contra h; push Not at h; exact hy0 (no_left_ker_of_irreducible (by omega) hIrr y h)
    have hpos : 0 < finrank ℂ VS := Nat.pos_of_ne_zero fun h0' =>
      hMy ((Submodule.mem_bot (R := ℂ)).mp (Submodule.finrank_eq_zero.mp h0' ▸ hMemVS M hMS y hyV))
    omega
  · by_contra hlt; push Not at hlt
    obtain ⟨W1, hVSW, hW1⟩ := hExtend VS 1 (by omega) (by omega)
    exact hNo21T ⟨V, W1, h2, hW1, fun M hM v hv => hVSW (hMemVS M hM v hv)⟩
  · by_contra hlt; push Not at hlt
    obtain ⟨W2, hVSW, hW2⟩ := hExtend VS 2 (by omega) (by omega)
    let ann (U : Submodule ℂ Vec4) : Submodule ℂ Vec4 :=
      ⟨⟨⟨{x | ∀ y ∈ U, y ⬝ᵥ x = 0},
        fun ha hb y hy => by rw [dotProduct_add, ha y hy, hb y hy, add_zero]⟩,
        fun _ _ => dotProduct_zero _⟩,
        fun c _ hx y hy => by rw [dotProduct_smul, hx y hy, smul_zero]⟩
    have hAnnW2 : finrank ℂ (ann W2) = 2 := by
      have h := finrank_dotProduct_annihilator_add W2
      change finrank ℂ (ann W2) + finrank ℂ W2 = 4 at h; rw [hW2] at h; omega
    have hAnnV : finrank ℂ (ann V) = 1 := by
      have h := finrank_dotProduct_annihilator_add V
      change finrank ℂ (ann V) + finrank ℂ V = 4 at h; rw [h3] at h; omega
    refine hNo21 ⟨ann W2, ann V, hAnnW2, hAnnV, fun M hM x hx y hy => ?_⟩
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    exact hx (Mᵀ *ᵥ y) (hVSW (hMemVS M hM y hy))
  · by_contra hlt; push Not at hlt
    have hVtop : V = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact h4)
    have hVSne : VS ≠ ⊤ := fun ht => by rw [ht, finrank_top, Module.finrank_fin_fun] at hlt; omega
    obtain ⟨φ, hφne, hφker⟩ := VS.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hVSne)
    let x : Vec4 := fun i => φ (Pi.single i 1)
    have hφdot (w : Vec4) : w ⬝ᵥ x = φ w := by
      conv_rhs => rw [show w = ∑ i : Fin 4, w i • Pi.single i (1 : ℂ) from
        funext fun k => by simp [Finset.sum_apply, Pi.single_apply]]
      rw [map_sum]; simp [dotProduct, x, smul_eq_mul]
    have hx0 : x = 0 := no_right_ker_of_irreducible (by omega) hIrr x fun M hM => funext fun i => by
      have h1 : (Mᵀ *ᵥ Pi.single i 1) ⬝ᵥ x = 0 := by
        rw [hφdot]; exact mem_ker.mp (hφker (hMemVS M hM _ (hVtop ▸ Submodule.mem_top)))
      rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, single_dotProduct, one_mul] at h1
      exact h1
    exact hφne <| LinearMap.ext fun w => by simp [← hφdot w, hx0]

/-- Step-2 word expansion `dim K ≤ dim (S₀ * K + K * S₀)` for a normalized surjective row-bordered
`Skew_3(ℂ)` subspace `S₀ ≤ M_4(ℂ)`. -/
theorem finrank_le_mul_add_mul_of_borderedSkew_std
    (S₀ : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (R Rinv : Matrix (Fin 4) (Fin 4) ℂ) (hRRi : R * Rinv = 1)
    (hIrr : ∀ W : Submodule ℂ (Fin 4 → ℂ), (∀ M ∈ S₀, ∀ v ∈ W, M *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hNo21 : ¬ ∃ V W : Submodule ℂ (Fin 4 → ℂ), finrank ℂ V = 2 ∧ finrank ℂ W = 1 ∧
      ∀ M ∈ S₀, ∀ v ∈ V, M *ᵥ v ∈ W)
    (hNo21T : ¬ ∃ V W : Submodule ℂ (Fin 4 → ℂ), finrank ℂ V = 2 ∧ finrank ℂ W = 1 ∧
      ∀ M ∈ S₀, ∀ v ∈ V, Mᵀ *ᵥ v ∈ W)
    (hForm : ∀ M ∈ S₀, (∀ i : Fin 3, (Rinv * M) i.castSucc 3 = 0) ∧
      (∀ i j : Fin 3, (Rinv * M) j.castSucc i.castSucc = -(Rinv * M) i.castSucc j.castSucc))
    (hSurj : ∀ K : Matrix (Fin 3) (Fin 3) ℂ, Kᵀ = -K →
      ∃ M ∈ S₀, ∀ i j : Fin 3, (Rinv * M) i.castSucc j.castSucc = K i j)
    (hLam : ∃ M ∈ S₀, (Rinv * M) 3 3 ≠ 0)
    {K : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ)} (hKS : K ≤ S₀) :
    finrank ℂ K ≤ finrank ℂ (S₀ * K + K * S₀ : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ)) := by
  let kLM : Mat4 →ₗ[ℂ] Vec3 := skewKLM Rinv
  let lamLM : Mat4 →ₗ[ℂ] ℂ :=
    ⟨⟨fun M => (Rinv * M) 3 3, fun _ _ => by simp [Matrix.mul_add]⟩, fun _ _ => by simp⟩
  let botRow : Mat4 →ₗ[ℂ] Vec4 :=
    ⟨⟨fun M j => (Rinv * M) 3 j, fun _ _ => funext fun _ => by simp [Matrix.mul_add]⟩,
     fun _ _ => funext fun _ => by simp⟩
  let piTop : Mat4 →ₗ[ℂ] Matrix (Fin 3) (Fin 4) ℂ :=
    ⟨⟨fun Z => Matrix.of fun i j => (Rinv * Z) i.castSucc j,
      fun _ _ => Matrix.ext fun _ _ => by simp [Matrix.mul_add]⟩,
     fun _ _ => Matrix.ext fun _ _ => by simp⟩
  have hRinvMulVec {M : Mat4} (hM : M ∈ S₀) (v : Vec4) (i : Fin 3) :
      ((Rinv * M) *ᵥ v) i.castSucc = cross3 (kLM M) (fun j => v j.castSucc) i :=
    skew_rinv_mulVec (hForm M hM) v i
  have hPiTopMul {M N : Mat4} (hM : M ∈ S₀) (i : Fin 3) (j : Fin 4) :
      piTop (M * N) i j = cross3 (kLM M) (fun r => N r.castSucc j) i := by
    change (Rinv * (M * N)) i.castSucc j = _
    rw [← Matrix.mul_assoc]
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using hRinvMulVec hM (fun r => N r j) i
  have hkSurj : S₀.map kLM = ⊤ := skew_kLM_surj hSurj
  let T : Submodule ℂ Mat4 := S₀ * K + K * S₀
  let Kbot : Submodule ℂ Mat4 := K ⊓ ker kLM
  have hKrn := finrank_map_add_finrank_inf_ker' kLM K
  have hTrn := finrank_map_add_finrank_inf_ker' piTop T
  have hBotLe : finrank ℂ Kbot ≤ finrank ℂ (T ⊓ ker piTop : Submodule ℂ Mat4) := by
    have hInjBot : Function.Injective (botRow.comp Kbot.subtype) := fun A B hEq => Subtype.ext <| by
      have hSub : Rinv * (A.1 - B.1) = 0 := Matrix.ext fun i j => by
        rw [Matrix.mul_sub, Matrix.sub_apply, Matrix.zero_apply]
        refine Fin.lastCases ?_ (fun a => ?_) i
        · exact sub_eq_zero.mpr (congrFun hEq j)
        · refine Fin.lastCases ?_ (fun b => ?_) j
          · change (Rinv * A.1) a.castSucc 3 - (Rinv * B.1) a.castSucc 3 = 0
            rw [(hForm A.1 (hKS A.2.1)).1 a, (hForm B.1 (hKS B.2.1)).1 a, sub_self]
          · have hZ : ∀ M ∈ S₀, kLM M = 0 → (Rinv * M) a.castSucc b.castSucc = 0 :=
              fun M hM hk0 => by
              obtain ⟨h00, h11, h22, h01, h12, h20, _, _, _⟩ := skew_entries (hForm M hM)
              have c0 : (Rinv * M) 2 1 = 0 := congrFun hk0 0
              have c1 : (Rinv * M) 0 2 = 0 := congrFun hk0 1
              have c2 : (Rinv * M) 1 0 = 0 := congrFun hk0 2
              fin_cases a <;> fin_cases b <;> simp [h00, h11, h22, h01, h12, h20, c0, c1, c2]
            rw [hZ A.1 (hKS A.2.1) (mem_ker.mp A.2.2), hZ B.1 (hKS B.2.1) (mem_ker.mp B.2.2),
              sub_self]
      have h0 := congrArg (R * ·) hSub
      rw [← Matrix.mul_assoc, hRRi, Matrix.one_mul, Matrix.mul_zero] at h0
      exact sub_eq_zero.mp h0
    have hVSle : (⨆ M ∈ S₀, (Kbot.map botRow).map Mᵀ.mulVecLin) ≤
        (T ⊓ ker piTop : Submodule ℂ Mat4).map botRow := iSup₂_le fun M hM => by
      rintro _ ⟨_, ⟨N, hNK, rfl⟩, rfl⟩
      have hNM_T : N * M ∈ T := mem_sup_right (mul_mem_mul hNK.1 hM)
      have hNM_ker : N * M ∈ ker piTop := mem_ker.mpr <| Matrix.ext fun i j => by
        rw [hPiTopMul (hKS hNK.1) i j, mem_ker.mp hNK.2]
        fin_cases i <;> simp [cross3]
      refine ⟨N * M, ⟨hNM_T, hNM_ker⟩, funext fun j => ?_⟩
      change (Rinv * (N * M)) 3 j = (Mᵀ *ᵥ botRow N) j
      rw [← Matrix.mul_assoc, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun l _ => by simp [botRow, mul_comm]
    calc finrank ℂ Kbot
        = finrank ℂ (Kbot.map botRow) := by
            rw [← show range (botRow.comp Kbot.subtype) = Kbot.map botRow by
              rw [LinearMap.range_comp, Kbot.range_subtype],
              LinearMap.finrank_range_of_inj hInjBot]
      _ ≤ finrank ℂ (⨆ M ∈ S₀, (Kbot.map botRow).map Mᵀ.mulVecLin : Submodule ℂ Vec4) :=
            rowSpace_expansion_fin_four hIrr hNo21 hNo21T (Kbot.map botRow)
      _ ≤ finrank ℂ ((T ⊓ ker piTop : Submodule ℂ Mat4).map botRow) := finrank_mono hVSle
      _ ≤ finrank ℂ (T ⊓ ker piTop : Submodule ℂ Mat4) := Submodule.finrank_map_le _ _
  have hRkLe3 : finrank ℂ (K.map kLM) ≤ 3 := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le (K.map kLM)
  have hTopLe : finrank ℂ (K.map kLM) ≤ finrank ℂ (T.map piTop) := by
    rcases (by omega : finrank ℂ (K.map kLM) = 0 ∨
        (1 ≤ finrank ℂ (K.map kLM) ∧ finrank ℂ (K.map kLM) ≤ 2) ∨
        finrank ℂ (K.map kLM) = 3) with h0 | ⟨h1, h2⟩ | h3
    · omega
    · obtain ⟨_, ⟨A, hAK, rfl⟩, hkA⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (p := K.map kLM) fun hb => by rw [hb, finrank_bot] at h1; omega
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin 4, (fun r : Fin 3 => A r.castSucc j₀) ≠ 0 := by
        by_contra hAll; push Not at hAll
        have hA0 (j : Fin 4) : A 0 j = 0 := congrFun (hAll j) 0
        have hA1 (j : Fin 4) : A 1 j = 0 := congrFun (hAll j) 1
        have hA2 (j : Fin 4) : A 2 j = 0 := congrFun (hAll j) 2
        have hARk1 : finrank ℂ (range A.mulVecLin) ≤ 1 := by
          refine (finrank_mono (show range A.mulVecLin ≤ ℂ ∙ (Pi.single 3 (1 : ℂ) : Vec4) by
            rintro _ ⟨v, rfl⟩
            refine Submodule.mem_span_singleton.mpr ⟨(A *ᵥ v) 3, funext fun i => ?_⟩
            fin_cases i
            · simp [Matrix.mulVec, dotProduct, hA0]
            · simp [Matrix.mulVec, dotProduct, hA1]
            · simp [Matrix.mulVec, dotProduct, hA2]
            · simp)).trans (by rw [finrank_span_singleton (fun h =>
                (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h 3))])
        have hRA_rk : finrank ℂ (range (Rinv * A).mulVecLin) ≤ 1 := by
          rw [Matrix.mulVecLin_mul, LinearMap.range_comp]
          exact (Submodule.finrank_map_le _ _).trans hARk1
        let proj3 : Vec4 →ₗ[ℂ] Vec3 := ⟨⟨fun v i => v i.castSucc, fun _ _ => rfl⟩, fun _ _ => rfl⟩
        have h2le : 2 ≤ finrank ℂ ((range (Rinv * A).mulVecLin).map proj3) := by
          have hle : range (cross3RightLM (kLM A)) ≤ (range (Rinv * A).mulVecLin).map proj3 := by
            rintro _ ⟨v, rfl⟩
            refine ⟨(Rinv * A) *ᵥ ![-v 0, -v 1, -v 2, 0], ⟨_, rfl⟩, funext fun i => ?_⟩
            change ((Rinv * A) *ᵥ ![-v 0, -v 1, -v 2, 0]) i.castSucc = cross3 v (kLM A) i
            rw [hRinvMulVec (hKS hAK)]; fin_cases i <;> simp [cross3] <;> ring
          rw [← finrank_range_cross3RightLM hkA]; exact finrank_mono hle
        have := h2le.trans ((Submodule.finrank_map_le _ _).trans hRA_rk); omega
      let x₀ : Vec3 := fun r => A r.castSucc j₀
      let colj : Matrix (Fin 3) (Fin 4) ℂ →ₗ[ℂ] Vec3 :=
        ⟨⟨fun Z i => Z i j₀, fun _ _ => rfl⟩, fun _ _ => rfl⟩
      have hSurjCross : range (cross3RightLM x₀) ≤ (T.map piTop).map colj := by
        rintro _ ⟨k, rfl⟩
        obtain ⟨M, hMS, hMk⟩ := mem_map.mp (hkSurj ▸ Submodule.mem_top : k ∈ S₀.map kLM)
        refine ⟨piTop (M * A), mem_map_of_mem (mem_sup_left (mul_mem_mul hMS hAK)),
          funext fun i => ?_⟩
        change piTop (M * A) i j₀ = cross3 k x₀ i
        rw [hPiTopMul hMS i j₀, hMk]
      calc finrank ℂ (K.map kLM) ≤ 2 := h2
        _ = finrank ℂ (range (cross3RightLM x₀)) := (finrank_range_cross3RightLM hj₀).symm
        _ ≤ finrank ℂ ((T.map piTop).map colj) := finrank_mono hSurjCross
        _ ≤ finrank ℂ (T.map piTop) := Submodule.finrank_map_le _ _
    · have hKtop : K.map kLM = ⊤ := Submodule.eq_top_of_finrank_eq (by
        rw [Module.finrank_fin_fun]; exact h3)
      obtain ⟨Mlam, hMlamS, hMlamNz⟩ := hLam
      obtain ⟨Mk, hMkS, hMknz⟩ := mem_map.mp (hkSurj ▸ Submodule.mem_top : ![1, 0, 0] ∈ S₀.map kLM)
      obtain ⟨t₀, ht₀⟩ : ∃ t : ℂ, kLM (Mk + t • Mlam) ≠ 0 ∧ lamLM (Mk + t • Mlam) ≠ 0 := by
        obtain ⟨t, ht⟩ := exists_forall_poly3_ne_zero
          ![(kLM Mk 0, kLM Mlam 0, 0, 0), (lamLM Mk, lamLM Mlam, 0, 0)]
          (fun i => by
            fin_cases i <;> [exact Or.inl (by simp [hMknz]); exact Or.inr (Or.inl hMlamNz)])
        refine ⟨t, fun h0 => ?_, fun h0 => ?_⟩
        · have h := congrFun h0 0; simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, Pi.zero_apply] at h
          exact ht 0 (by simpa [mul_comm] using h)
        · simp only [map_add, map_smul, smul_eq_mul] at h0
          exact ht 1 (by simpa [mul_comm] using h0)
      let M₀ := Mk + t₀ • Mlam
      have hM₀S : M₀ ∈ S₀ := S₀.add_mem hMkS (S₀.smul_mem t₀ hMlamS)
      have hM₀rk : finrank ℂ (range M₀.mulVecLin) = 3 :=
        (borderedSkew_ker_dim_one hRRi hForm hM₀S ht₀.1 ht₀.2).2.2.2
      let f : Vec3 →ₗ[ℂ] Matrix (Fin 3) (Fin 4) ℂ :=
        ⟨⟨fun k => Matrix.of fun i j => cross3 k (fun r => M₀ r.castSucc j) i,
          fun _ _ => Matrix.ext fun i j => by fin_cases i <;> simp [cross3] <;> ring⟩,
         fun _ _ => Matrix.ext fun i j => by fin_cases i <;> simp [cross3] <;> ring⟩
      have hfInj : Function.Injective f := (LinearMap.ker_eq_bot).mp <|
        (Submodule.eq_bot_iff _).mpr fun k hk => by_contra fun hk0 => by
          have hfk0 : f k = 0 := mem_ker.mp hk
          have hColProp : ∀ j : Fin 4, ∃ c : ℂ, (fun r : Fin 3 => M₀ r.castSucc j) = c • k :=
            fun j => (cross3_eq_zero_iff hk0).mp (funext fun i => congrFun (congrFun hfk0 i) j)
          let proj3 : Vec4 →ₗ[ℂ] Vec3 := ⟨⟨fun v i => v i.castSucc, fun _ _ => rfl⟩, fun _ _ => rfl⟩
          have hRngLe : (range M₀.mulVecLin).map proj3 ≤ ℂ ∙ k := by
            rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
            choose c hc using hColProp
            refine Submodule.mem_span_singleton.mpr ⟨∑ j : Fin 4, v j * c j, funext fun i => ?_⟩
            change (∑ j : Fin 4, v j * c j) * k i = (M₀ *ᵥ v) i.castSucc
            symm
            simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ => by
              have := congrFun (hc j) i; simp only [Pi.smul_apply, smul_eq_mul] at this
              rw [this]; ring
          have hrn := finrank_map_add_finrank_inf_ker' proj3 (range M₀.mulVecLin)
          rw [hM₀rk] at hrn
          have hKerLe : finrank ℂ ((range M₀.mulVecLin) ⊓ ker proj3 : Submodule ℂ Vec4) ≤ 1 := by
            have h1 : finrank ℂ (ker proj3) = 1 := by
              have hr := LinearMap.finrank_range_add_finrank_ker proj3
              rw [LinearMap.range_eq_top.mpr (fun (w : Vec3) => ⟨![w 0, w 1, w 2, 0],
                funext fun i => by fin_cases i <;> rfl⟩), finrank_top, Module.finrank_fin_fun,
                Module.finrank_fin_fun] at hr; omega
            exact (finrank_mono inf_le_right).trans h1.le
          have hMapLe : finrank ℂ ((range M₀.mulVecLin).map proj3) ≤ 1 :=
            (finrank_mono hRngLe).trans (by rw [finrank_span_singleton hk0])
          omega
      have hfLe : range f ≤ T.map piTop := by
        rintro _ ⟨k, rfl⟩
        obtain ⟨A, hAK, hAk⟩ := mem_map.mp (hKtop ▸ Submodule.mem_top : k ∈ K.map kLM)
        refine ⟨A * M₀, mem_sup_right (mul_mem_mul hAK hM₀S), Matrix.ext fun i j => ?_⟩
        change piTop (A * M₀) i j = cross3 k (fun r => M₀ r.castSucc j) i
        rw [hPiTopMul (hKS hAK) i j, hAk]
      calc finrank ℂ (K.map kLM) = 3 := h3
        _ = finrank ℂ (range f) := by
            rw [LinearMap.finrank_range_of_inj hfInj, Module.finrank_fin_fun]
        _ ≤ finrank ℂ (T.map piTop) := finrank_mono hfLe
  have hKeq : finrank ℂ K = finrank ℂ (K.map kLM) + finrank ℂ Kbot := hKrn.symm
  have hTeq : finrank ℂ T =
      finrank ℂ (T.map piTop) + finrank ℂ (T ⊓ ker piTop : Submodule ℂ Mat4) := hTrn.symm
  change finrank ℂ K ≤ finrank ℂ T; rw [hKeq, hTeq]; omega

/-- Every normalized surjective row-bordered `Skew_3(ℂ)` subspace `S₀ ≤ M_4(ℂ)` contains an
invertible matrix in `S₀ * S₀`. -/
theorem exists_isUnit_mem_sq_of_borderedSkew_std
    (S₀ : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (R Rinv : Matrix (Fin 4) (Fin 4) ℂ) (hRRi : R * Rinv = 1) (hRiR : Rinv * R = 1)
    (hForm : ∀ M ∈ S₀, (∀ i : Fin 3, (Rinv * M) i.castSucc 3 = 0) ∧
      (∀ i j : Fin 3, (Rinv * M) j.castSucc i.castSucc = -(Rinv * M) i.castSucc j.castSucc))
    (hSurj : ∀ K : Matrix (Fin 3) (Fin 3) ℂ, Kᵀ = -K →
      ∃ M ∈ S₀, ∀ i j : Fin 3, (Rinv * M) i.castSucc j.castSucc = K i j)
    (hLam : ∃ M ∈ S₀, (Rinv * M) 3 3 ≠ 0) :
    ∃ G ∈ (S₀ * S₀ : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ)), IsUnit G := by
  by_contra hAllSing; push Not at hAllSing
  let kLM : Mat4 →ₗ[ℂ] Vec3 := skewKLM Rinv
  let lamLM : Mat4 →ₗ[ℂ] ℂ :=
    ⟨⟨fun M => (Rinv * M) 3 3, fun _ _ => by simp [Matrix.mul_add]⟩, fun _ _ => by simp⟩
  let rLM : Mat4 →ₗ[ℂ] Vec3 :=
    ⟨⟨fun M j => (Rinv * M) 3 j.castSucc, fun _ _ => funext fun _ => by simp [Matrix.mul_add]⟩,
     fun _ _ => funext fun _ => by simp⟩
  have hRinvMulVec {M : Mat4} (hM : M ∈ S₀) (v : Vec4) (i : Fin 3) :
      ((Rinv * M) *ᵥ v) i.castSucc = cross3 (kLM M) (fun j => v j.castSucc) i :=
    skew_rinv_mulVec (hForm M hM) v i
  have hkSurj : S₀.map kLM = ⊤ := skew_kLM_surj hSurj
  let x0Of (M : Mat4) : Vec4 :=
    ![lamLM M * kLM M 0, lamLM M * kLM M 1, lamLM M * kLM M 2, -(rLM M ⬝ᵥ kLM M)]
  let y0Of (M : Mat4) : Vec4 := Rinvᵀ *ᵥ ![kLM M 0, kLM M 1, kLM M 2, 0]
  have hy0_ker {M : Mat4} (hM : M ∈ S₀) : Mᵀ *ᵥ y0Of M = 0 := by
    change Mᵀ *ᵥ (Rinvᵀ *ᵥ ![kLM M 0, kLM M 1, kLM M 2, 0]) = 0
    rw [skew_transpose_mulVec_top3 (hForm M hM)]
    ext j; fin_cases j <;> simp [cross3, kLM] <;> ring
  have hy0_ne {M : Mat4} (hk : kLM M ≠ 0) : y0Of M ≠ 0 := fun h0 => by
    have h1 := congrArg (Rᵀ *ᵥ ·) h0
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hRiR, Matrix.transpose_one,
      Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact hk (funext fun i => by
      have hi := congrFun h1 i.castSucc; fin_cases i <;> simpa using hi)
  obtain ⟨Mlam, hMlamS, hMlamNz⟩ := hLam
  have hexB (j : Fin 3) : ∃ B ∈ S₀, kLM B = Pi.single j 1 :=
    mem_map.mp (hkSurj ▸ Submodule.mem_top)
  choose B hBS hBk using hexB
  let detC (t : ℂ) : ℂ :=
    (Matrix.of fun i j : Fin 3 => (kLM (Mlam + t • B j)) i).det
  let d2 : ℂ := kLM Mlam 0 + kLM Mlam 1 + kLM Mlam 2
  have hdEq (t : ℂ) : detC t = 0 + 0 * t + d2 * t ^ 2 + 1 * t ^ 3 := by
    simp only [detC, d2, Matrix.det_fin_three, Matrix.of_apply, map_add, map_smul, hBk,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Fin.reduceEq, ↓reduceIte,
      mul_one, mul_zero, add_zero]
    ring
  obtain ⟨t₂, ht₂⟩ := exists_forall_poly3_ne_zero
    ![(lamLM Mlam, lamLM (B 0), 0, 0), (lamLM Mlam, lamLM (B 1), 0, 0),
      (lamLM Mlam, lamLM (B 2), 0, 0), (0, 0, d2, 1)]
    (fun i => by fin_cases i <;> [exact Or.inl hMlamNz; exact Or.inl hMlamNz;
      exact Or.inl hMlamNz; exact Or.inr (Or.inr (Or.inr one_ne_zero))])
  let C (j : Fin 3) : Mat4 := Mlam + t₂ • B j
  have hCS (j : Fin 3) : C j ∈ S₀ := S₀.add_mem hMlamS (S₀.smul_mem t₂ (hBS j))
  have hClam (j : Fin 3) : lamLM (C j) ≠ 0 := fun h0 => by
    have hj : lamLM Mlam + lamLM (B j) * t₂ ≠ 0 := by
      have h := ht₂ j.castSucc
      fin_cases j <;> simpa using h
    simp only [C, map_add, map_smul, smul_eq_mul] at h0
    exact hj (by linear_combination h0)
  have hCkLI : LinearIndependent ℂ (fun j : Fin 3 => kLM (C j)) :=
    Matrix.linearIndependent_col_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr fun h0 => by
        have h3 := ht₂ 3; simp only [Matrix.cons_val_three, Matrix.head_cons,
          Matrix.tail_cons] at h3
        exact h3 (by rw [← hdEq]; exact h0)))
  have hCkNe (j : Fin 3) : kLM (C j) ≠ 0 := hCkLI.ne_zero j
  obtain ⟨iX, iA, hXAne⟩ : ∃ iX iA : Fin 3, y0Of (C iX) ⬝ᵥ x0Of (C iA) ≠ 0 := by
    by_contra hAll0; push Not at hAll0
    have hTop0 (iA : Fin 3) (r : Fin 3) : (Rinv *ᵥ x0Of (C iA)) r.castSucc = 0 := by
      have hSpan : Submodule.span ℂ (Set.range fun j : Fin 3 => kLM (C j)) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by
          rw [finrank_span_eq_card hCkLI, Fintype.card_fin, Module.finrank_fin_fun])
      have he : Pi.single r (1 : ℂ) ∈ Submodule.span ℂ (Set.range fun j : Fin 3 => kLM (C j)) :=
        hSpan ▸ Submodule.mem_top
      rw [Submodule.mem_span_range_iff_exists_fun] at he
      obtain ⟨c, hc⟩ := he
      have hDot (j : Fin 3) :
          kLM (C j) ⬝ᵥ (fun a : Fin 3 => (Rinv *ᵥ x0Of (C iA)) a.castSucc) = 0 := by
        have h := hAll0 j iA
        change (Rinvᵀ *ᵥ ![kLM (C j) 0, kLM (C j) 1, kLM (C j) 2, 0]) ⬝ᵥ x0Of (C iA) = 0 at h
        rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec] at h
        simpa [dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, Fin.castSucc_zero,
          Fin.castSucc_one, Fin.reduceCastSucc] using h
      have h1 : (Pi.single r (1 : ℂ) : Vec3) ⬝ᵥ
          (fun a => (Rinv *ᵥ x0Of (C iA)) a.castSucc) = 0 := by
        rw [← hc, sum_dotProduct]
        exact Finset.sum_eq_zero fun j _ => by rw [smul_dotProduct, hDot j, smul_zero]
      simpa [single_dotProduct] using h1
    let uR : Vec3 := fun a => R a.castSucc 3
    have hMemU (iA : Fin 3) : kLM (C iA) ∈ ℂ ∙ uR := by
      let α := (Rinv *ᵥ x0Of (C iA)) 3
      have hRx : Rinv *ᵥ x0Of (C iA) = α • Pi.single 3 1 := funext fun i =>
        Fin.lastCases (by simp [α]) (fun r => by
          have hr3 : r.castSucc ≠ (3 : Fin 4) := Fin.castSucc_ne_last r
          simpa [Pi.single_apply, hr3] using hTop0 iA r) i
      have hxEq : x0Of (C iA) = α • (R *ᵥ Pi.single 3 1) := by
        have h := congrArg (R *ᵥ ·) hRx
        rwa [Matrix.mulVec_mulVec, hRRi, Matrix.one_mulVec, Matrix.mulVec_smul] at h
      refine Submodule.mem_span_singleton.mpr ⟨α / lamLM (C iA), funext fun a => ?_⟩
      have ha := congrFun hxEq a.castSucc
      have hl := hClam iA
      have h1 : lamLM (C iA) * kLM (C iA) a = α * uR a := by
        fin_cases a <;> simpa [x0Of, uR, Matrix.mulVec_single_one] using ha
      exact mul_left_cancel₀ hl (by
        change lamLM (C iA) * (α / lamLM (C iA) * uR a) = lamLM (C iA) * kLM (C iA) a
        rw [h1, ← mul_assoc, mul_div_cancel₀ _ hl])
    have hdim : finrank ℂ (Submodule.span ℂ (Set.range fun j : Fin 3 => kLM (C j))) ≤ 1 :=
      (finrank_mono (Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hMemU j))).trans
        (by simpa using finrank_span_le_card ({uR} : Set Vec3))
    rw [finrank_span_eq_card hCkLI, Fintype.card_fin] at hdim; omega
  let X : Mat4 := C iX; let A₁ : Mat4 := C iA
  obtain ⟨jB, hjB⟩ : ∃ jB : Fin 3, ¬ ∃ c : ℂ, kLM (C jB) = c • kLM A₁ := by
    by_contra h; push Not at h
    have hdim : finrank ℂ (Submodule.span ℂ (Set.range fun j : Fin 3 => kLM (C j))) ≤ 1 := by
      refine (finrank_mono (Submodule.span_le.mpr ?_)).trans
        (by rw [finrank_span_singleton (hCkNe iA)])
      rintro _ ⟨j, rfl⟩; obtain ⟨c, hc⟩ := h j; exact Submodule.mem_span_singleton.mpr ⟨c, hc.symm⟩
    rw [finrank_span_eq_card hCkLI, Fintype.card_fin] at hdim; omega
  let Ab : Mat4 := C jB
  let f0 : ℂ := y0Of X ⬝ᵥ x0Of A₁
  let f1 : ℂ := y0Of X ⬝ᵥ
    ![lamLM A₁ * kLM Ab 0 + lamLM Ab * kLM A₁ 0, lamLM A₁ * kLM Ab 1 + lamLM Ab * kLM A₁ 1,
      lamLM A₁ * kLM Ab 2 + lamLM Ab * kLM A₁ 2, -(rLM A₁ ⬝ᵥ kLM Ab + rLM Ab ⬝ᵥ kLM A₁)]
  let f2 : ℂ := y0Of X ⬝ᵥ x0Of Ab
  have hfEq (t : ℂ) : y0Of X ⬝ᵥ x0Of (A₁ + t • Ab) = f0 + f1 * t + f2 * t ^ 2 := by
    simp only [f0, f1, f2, x0Of, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, map_add,
      map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  have hf0_ne : f0 ≠ 0 := hXAne
  obtain ⟨t₃, ht₃⟩ := exists_forall_poly3_ne_zero
    ![(0, 1, 0, 0), (lamLM A₁, lamLM Ab, 0, 0), (f0, f1, f2, 0)]
    (fun i => by fin_cases i <;> [exact Or.inr (Or.inl one_ne_zero);
      exact Or.inl (hClam iA); exact Or.inl hf0_ne])
  have ht3_ne : t₃ ≠ 0 := fun h0 => ht₃ 0 (by simp [h0])
  let A₂ : Mat4 := A₁ + t₃ • Ab
  have hA₂S : A₂ ∈ S₀ := S₀.add_mem (hCS iA) (S₀.smul_mem t₃ (hCS jB))
  have hA₂lam : lamLM A₂ ≠ 0 := fun h0 => by
    have h1 : lamLM A₁ + lamLM Ab * t₃ ≠ 0 := by simpa using ht₃ 1
    simp only [A₂, map_add, map_smul, smul_eq_mul] at h0
    exact h1 (by linear_combination h0)
  have hA₂dot : y0Of X ⬝ᵥ x0Of A₂ ≠ 0 := fun h0 => by
    have h2 : f0 + f1 * t₃ + f2 * t₃ ^ 2 ≠ 0 := by simpa using ht₃ 2
    have heq := hfEq t₃; rw [h0] at heq
    exact h2 (by linear_combination -heq)
  have hA12_not_par : ∀ c : ℂ, kLM A₂ ≠ c • kLM A₁ := fun c hc => hjB ⟨(c - 1) / t₃, by
    have h1 : t₃ • kLM Ab = (c - 1) • kLM A₁ := by
      simp only [A₂, map_add, map_smul] at hc
      rw [sub_smul, one_smul]; exact eq_sub_of_add_eq' hc
    have h2 := congrArg (t₃⁻¹ • ·) h1
    rw [smul_smul, inv_mul_cancel₀ ht3_ne, one_smul, smul_smul] at h2
    simpa [div_eq_inv_mul] using h2⟩
  have hA₂k : kLM A₂ ≠ 0 := fun h0 => hA12_not_par 0 (by simpa using h0)
  have hTopPar (A : Mat4) (hAS : A ∈ S₀) (hAk : kLM A ≠ 0) (hAlam : lamLM A ≠ 0)
      (hAdot : y0Of X ⬝ᵥ x0Of A ≠ 0) (Y : Mat4) (hYS : Y ∈ S₀) :
      ∃ c : ℂ, (fun i : Fin 3 => (Y *ᵥ x0Of X) i.castSucc) = c • kLM A := by
    have hAXrk : finrank ℂ (range (A * X).mulVecLin) = 3 := by
      have hX3 := (borderedSkew_ker_dim_one hRRi hForm (hCS iX) (hCkNe iX) (hClam iX)).2.2.2
      have hAker := (borderedSkew_ker_dim_one hRRi hForm hAS hAk hAlam).2.2.1
      have hDisj : range X.mulVecLin ⊓ ker A.mulVecLin = ⊥ :=
        (Submodule.eq_bot_iff _).mpr fun v ⟨⟨u, hu⟩, hv⟩ => by
          obtain ⟨c, rfl⟩ := hAker v hv
          have hc0 : c = 0 := (mul_eq_zero.mp (by
            have h := congrArg (y0Of X ⬝ᵥ ·) hu
            rw [Matrix.mulVecLin_apply, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
              hy0_ker (hCS iX), zero_dotProduct, dotProduct_smul, smul_eq_mul] at h
            exact h.symm)).resolve_right hAdot
          simp [hc0]
      rw [Matrix.mulVecLin_mul, LinearMap.range_comp]
      have hrn := finrank_map_add_finrank_inf_ker' A.mulVecLin (range X.mulVecLin)
      rw [hDisj, finrank_bot, add_zero, hX3] at hrn; exact hrn
    have hKill (B : Mat4) (hBS : B ∈ S₀) : y0Of A ⬝ᵥ ((B * Y) *ᵥ x0Of X) = 0 := by
      by_contra hne
      have hXinfo := borderedSkew_ker_dim_one hRRi hForm (hCS iX) (hCkNe iX) (hClam iX)
      have hXx : C iX *ᵥ x0Of X = 0 := hXinfo.2.1
      obtain ⟨G, hGsq, hGu⟩ := exists_isUnit_mem_sq_of_rank_three_mul S₀ hAS (hCS iX) hBS hYS hAXrk
        (by rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec, hy0_ker hAS, Matrix.mulVec_zero])
        (by rw [← Matrix.mulVec_mulVec, hXx, Matrix.mulVec_zero]) hne
      exact hAllSing G hGsq hGu
    refine range_cross3_right_eq_perp hAk _ fun b => ?_
    obtain ⟨B, hBS, hBkEq⟩ := mem_map.mp (hkSurj ▸ Submodule.mem_top : b ∈ S₀.map kLM)
    have h := hKill B hBS
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose] at h
    have hBy : Bᵀ *ᵥ y0Of A = ![cross3 (kLM A) b 0, cross3 (kLM A) b 1, cross3 (kLM A) b 2, 0] := by
      change Bᵀ *ᵥ (Rinvᵀ *ᵥ ![kLM A 0, kLM A 1, kLM A 2, 0]) = _
      rw [skew_transpose_mulVec_top3 (hForm B hBS), show skewKLM Rinv B = b from hBkEq]
    rw [hBy] at h
    simpa [dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, Fin.castSucc_zero,
      Fin.castSucc_one, Fin.reduceCastSucc] using h
  have hTop0All (Y : Mat4) (hYS : Y ∈ S₀) :
      (fun i : Fin 3 => (Y *ᵥ x0Of X) i.castSucc) = 0 := by
    obtain ⟨c1, hc1⟩ := hTopPar A₁ (hCS iA) (hCkNe iA) (hClam iA) hXAne Y hYS
    obtain ⟨c2, hc2⟩ := hTopPar A₂ hA₂S hA₂k hA₂lam hA₂dot Y hYS
    by_cases hc20 : c2 = 0
    · rw [hc2, hc20, zero_smul]
    · exfalso; refine hA12_not_par (c1 / c2) ?_
      have h := hc2.symm.trans hc1
      have h' := congrArg (c2⁻¹ • ·) h
      rw [smul_smul, inv_mul_cancel₀ hc20, one_smul, smul_smul] at h'
      simpa [div_eq_inv_mul] using h'
  let L : Vec4 →ₗ[ℂ] Vec3 :=
    ⟨⟨fun v i => (R *ᵥ v) i.castSucc, fun _ _ => funext fun _ => by simp [Matrix.mulVec_add]⟩,
     fun _ _ => funext fun _ => by simp [Matrix.mulVec_smul]⟩
  have hLtop : range L = ⊤ := eq_top_iff.mpr fun w _ =>
    ⟨Rinv *ᵥ ![w 0, w 1, w 2, 0], funext fun i => by
      change (R *ᵥ (Rinv *ᵥ ![w 0, w 1, w 2, 0])) i.castSucc = w i
      rw [Matrix.mulVec_mulVec, hRRi, Matrix.one_mulVec]; fin_cases i <;> rfl⟩
  have hKerL1 : finrank ℂ (ker L) = 1 := by
    have hr := LinearMap.finrank_range_add_finrank_ker L
    rw [hLtop, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hr; omega
  let proj3 : Vec4 →ₗ[ℂ] Vec3 := ⟨⟨fun v i => v i.castSucc, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have h2le : 2 ≤ finrank ℂ ((ker L).map proj3) := by
    have hle : range (cross3RightLM (kLM X)) ≤ (ker L).map proj3 := by
      rintro _ ⟨k, rfl⟩
      obtain ⟨Y, hYS, hYk⟩ := mem_map.mp (hkSurj ▸ Submodule.mem_top :
        (lamLM X)⁻¹ • k ∈ S₀.map kLM)
      refine ⟨(Rinv * Y) *ᵥ x0Of X, mem_ker.mpr (funext fun i => by
        change (R *ᵥ ((Rinv * Y) *ᵥ x0Of X)) i.castSucc = 0
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hRRi, Matrix.one_mul]
        exact congrFun (hTop0All Y hYS) i), funext fun i => ?_⟩
      change ((Rinv * Y) *ᵥ x0Of X) i.castSucc = cross3 k (kLM X) i
      rw [hRinvMulVec hYS (x0Of X) i]
      have hlX : (Rinv * X) 3 3 ≠ 0 := hClam iX
      fin_cases i <;>
        (simp only [cross3, x0Of, hYk, lamLM, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply,
          smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.castSucc_zero,
          Fin.castSucc_one, Fin.reduceCastSucc, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons];
         field_simp [hlX])
    rw [← finrank_range_cross3RightLM (hCkNe iX)]; exact finrank_mono hle
  have := h2le.trans ((Submodule.finrank_map_le _ _).trans hKerL1.le); omega

/-- **Class II (`IsRowBorderedSkewThree`) word expansion**: every irreducible subspace `S ⊆ M_4(ℂ)`
that is neither `(2, 1)`-compressed nor transposed `(2, 1)`-compressed and satisfies
`IsRowBorderedSkewThree S` satisfies `HasWordExpansion S`. -/
theorem hasWordExpansion_of_isRowBorderedSkewThree
    (S : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (hIrr : ∀ W : Submodule ℂ (Fin 4 → ℂ), (∀ M ∈ S, ∀ v ∈ W, M *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hNo21 : ¬ ∃ V W : Submodule ℂ (Fin 4 → ℂ), finrank ℂ V = 2 ∧ finrank ℂ W = 1 ∧
      ∀ M ∈ S, ∀ v ∈ V, M *ᵥ v ∈ W)
    (hNo21T : ¬ ∃ V W : Submodule ℂ (Fin 4 → ℂ), finrank ℂ V = 2 ∧ finrank ℂ W = 1 ∧
      ∀ M ∈ S, ∀ v ∈ V, Mᵀ *ᵥ v ∈ W)
    (hSkew : IsRowBorderedSkewThree S) :
    HasWordExpansion S := by
  obtain ⟨P, Q, hP, hQ, hForm, hSurj, hLam⟩ := hSkew
  obtain ⟨uQ, rfl⟩ := hQ
  let Qm : Mat4 := (uQ : Mat4); let Qinv : Mat4 := (↑uQ⁻¹ : Mat4)
  have hQQi : Qm * Qinv = 1 := uQ.mul_inv; have hQiQ : Qinv * Qm = 1 := uQ.inv_mul
  let c : Mat4 ≃ₐ[ℂ] Mat4 := AlgEquiv.ofLinearEquiv
    ⟨⟨⟨fun M => Qinv * M * Qm, fun _ _ => by simp [mul_add, add_mul]⟩, fun _ _ => by simp⟩,
     fun M => Qm * M * Qinv,
     fun M => by simp [Matrix.mul_assoc, ← Matrix.mul_assoc Qm Qinv, hQQi],
     fun M => by simp [Matrix.mul_assoc, ← Matrix.mul_assoc Qinv Qm, hQiQ]⟩
    (by simp [hQiQ]) (fun A B => by
      calc Qinv * (A * B) * Qm = Qinv * A * (Qm * Qinv) * B * Qm := by simp [hQQi, Matrix.mul_assoc]
        _ = (Qinv * A * Qm) * (Qinv * B * Qm) := by simp [Matrix.mul_assoc])
  refine hasWordExpansion_of_algEquiv c ?_
  let S₀ := S.map c.toAlgHom.toLinearMap
  obtain ⟨⟨Rinv, R, hRiR, hRRi⟩, hReq⟩ := hP.mul uQ.isUnit
  have hinjQ : Function.Injective Qm.mulVecLin := fun _ _ e => by
    simpa [Matrix.mulVec_mulVec, hQiQ] using congrArg (Qinv *ᵥ ·) e
  have hQconj (M : Mat4) (v : Vec4) : Qm *ᵥ (c M *ᵥ v) = M *ᵥ (Qm *ᵥ v) := by
    change Qm *ᵥ ((Qinv * M * Qm) *ᵥ v) = M *ᵥ (Qm *ᵥ v)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQQi,
      Matrix.one_mul]
  have hIrr₀ : ∀ W : Submodule ℂ Vec4, (∀ M ∈ S₀, ∀ v ∈ W, M *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤ :=
    fun W hW => by
      rcases hIrr (W.map Qm.mulVecLin) (fun M hM _ ⟨v, hv, hEq⟩ =>
          hEq ▸ mem_map.mpr ⟨c M *ᵥ v, hW _ (mem_map_of_mem hM) v hv, hQconj M v⟩) with h | h
      · exact Or.inl ((Submodule.eq_bot_iff _).mpr fun v hv => hinjQ (by
          simpa using (Submodule.mem_bot (R := ℂ)).mp (h ▸ mem_map_of_mem hv)))
      · exact Or.inr <| eq_top_iff.mpr fun v _ => by
          obtain ⟨w, hw, hEq⟩ := mem_map.mp (h ▸ Submodule.mem_top : Qm *ᵥ v ∈ W.map Qm.mulVecLin)
          rwa [← hinjQ hEq]
  have hNo21₀ : ¬ ∃ V W : Submodule ℂ Vec4, finrank ℂ V = 2 ∧ finrank ℂ W = 1 ∧
      ∀ M ∈ S₀, ∀ v ∈ V, M *ᵥ v ∈ W := fun ⟨V, W, hV, hW, hVW⟩ =>
    hNo21 ⟨V.map Qm.mulVecLin, W.map Qm.mulVecLin,
      (Submodule.equivMapOfInjective _ hinjQ V).symm.finrank_eq.trans hV,
      (Submodule.equivMapOfInjective _ hinjQ W).symm.finrank_eq.trans hW,
      fun M hM _ ⟨v, hv, hEq⟩ =>
        hEq ▸ mem_map.mpr ⟨c M *ᵥ v, hVW _ (mem_map_of_mem hM) v hv, hQconj M v⟩⟩
  have hNo21T₀ : ¬ ∃ V W : Submodule ℂ Vec4, finrank ℂ V = 2 ∧ finrank ℂ W = 1 ∧
      ∀ M ∈ S₀, ∀ v ∈ V, Mᵀ *ᵥ v ∈ W := fun ⟨V, W, hV, hW, hVW⟩ => by
    have hinj : Function.Injective Qinvᵀ.mulVecLin := fun x y e => by
      have h := congrArg (Qmᵀ *ᵥ ·) e
      change Qmᵀ *ᵥ (Qinvᵀ *ᵥ x) = Qmᵀ *ᵥ (Qinvᵀ *ᵥ y) at h
      rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hQiQ,
        Matrix.transpose_one, Matrix.one_mulVec, Matrix.one_mulVec] at h
    refine hNo21T ⟨V.map Qinvᵀ.mulVecLin, W.map Qinvᵀ.mulVecLin,
      (Submodule.equivMapOfInjective _ hinj V).symm.finrank_eq.trans hV,
      (Submodule.equivMapOfInjective _ hinj W).symm.finrank_eq.trans hW,
      fun M hM _ ⟨v, hv, hEq⟩ =>
        hEq ▸ mem_map.mpr ⟨(c M)ᵀ *ᵥ v, hVW _ (mem_map_of_mem hM) v hv, ?_⟩⟩
    change Qinvᵀ *ᵥ ((Qinv * M * Qm)ᵀ *ᵥ v) = Mᵀ *ᵥ (Qinvᵀ *ᵥ v)
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul, hQQi,
      Matrix.transpose_one, Matrix.one_mul]
  have hMulEq (M : Mat4) : Rinv * c M = P * M * Qm := by
    change Rinv * (Qinv * M * Qm) = P * M * Qm
    rw [show Rinv = P * Qm from hReq, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_assoc P Qm Qinv, hQQi, Matrix.mul_one]
  have hForm₀ : ∀ M ∈ S₀, (∀ i : Fin 3, (Rinv * M) i.castSucc 3 = 0) ∧
      (∀ i j : Fin 3, (Rinv * M) j.castSucc i.castSucc = -(Rinv * M) i.castSucc j.castSucc) := by
    rintro _ ⟨M, hM, rfl⟩
    change (∀ i : Fin 3, (Rinv * c M) i.castSucc 3 = 0) ∧
      (∀ i j : Fin 3, (Rinv * c M) j.castSucc i.castSucc = -(Rinv * c M) i.castSucc j.castSucc)
    rw [hMulEq]; exact hForm M hM
  have hSurj₀ : ∀ K : Mat3, Kᵀ = -K →
      ∃ M ∈ S₀, ∀ i j : Fin 3, (Rinv * M) i.castSucc j.castSucc = K i j := fun K hK => by
    obtain ⟨M, hM, hEq⟩ := hSurj K hK
    exact ⟨c M, mem_map_of_mem hM, by rw [hMulEq]; exact hEq⟩
  have hLam₀ : ∃ M ∈ S₀, (Rinv * M) 3 3 ≠ 0 := by
    obtain ⟨M, hM, hne⟩ := hLam
    exact ⟨c M, mem_map_of_mem hM, by rw [hMulEq]; exact hne⟩
  obtain ⟨G, hGsq, hGu⟩ :=
    exists_isUnit_mem_sq_of_borderedSkew_std S₀ R Rinv hRRi hRiR hForm₀ hSurj₀ hLam₀
  refine hasWordExpansion_of_unit_mem_pow (q := 2) (by norm_num)
    (by rwa [pow_two]) hGu fun m hm hle K hKS => ?_
  rcases (by omega : m = 1 ∨ m = 2) with rfl | rfl
  · rw [wordExpand_one]
  · rw [wordExpand_two]
    exact finrank_le_mul_add_mul_of_borderedSkew_std S₀ R Rinv hRRi hIrr₀ hNo21₀ hNo21T₀
      hForm₀ hSurj₀ hLam₀ hKS

end Matrix
