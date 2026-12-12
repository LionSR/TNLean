/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import Mathlib.Algebra.Algebra.Operations
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import QICLean.Kraus.ChoiRankSpan
import QICLean.Kraus.IrreducibleAction
import QICLean.Kraus.WordSpan
import TNLean.MPS.FundamentalTheorem.Periodic.IrreducibleFormII
import TNLean.MPS.FundamentalTheorem.Refinement.DivisibleOfRefinable
import TNLean.MPS.FundamentalTheorem.Refinement.RootChannelRankRefinement
import TNLean.MPS.FundamentalTheorem.Refinement.RootIrreducibility

/-!
# Unconditional root-rank bound and Theorem 4.1 equivalence for irreducible qutrit tensors

Proves the unconditional qutrit (`D = 3`) root-rank inequality and the resulting unconditional
converse and full equivalence of arXiv:1708.00029, Theorem 4.1, lines 812--818, for irreducible
qutrit channels and single-block irreducible-form-II tensors, without unitality, invertibility,
or root-rank hypotheses.

**Scope restriction (irreducible qutrit targets):** Resolves the root-selection step of
arXiv:1708.00029, Theorem 4.1, lines 812--818, unconditionally for irreducible qutrit (`D = 3`)
targets. Singular nonunital targets for `D ≥ 4` and multi-block reducible targets at `D ≥ 3`
remain open; see `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

open MPTensor
open scoped Matrix BigOperators Pointwise

section QutritAllSingular
namespace Matrix

private abbrev QutritMat := Matrix (Fin 3) (Fin 3) ℂ
private abbrev QutritVec := Fin 3 → ℂ
private abbrev AllSingularCase (S : Submodule ℂ QutritMat) : Prop :=
  (∃ x : QutritVec, x ≠ 0 ∧ ∀ M ∈ S, M *ᵥ x = 0) ∨
  (∃ y : QutritVec, y ≠ 0 ∧ ∀ M ∈ S, Mᵀ *ᵥ y = 0) ∨
  (∃ V W : Submodule ℂ QutritVec, Module.finrank ℂ V = 2 ∧ Module.finrank ℂ W = 1 ∧
    ∀ M ∈ S, ∀ v ∈ V, M *ᵥ v ∈ W) ∨
  (∃ P Q : QutritMat, IsUnit P ∧ IsUnit Q ∧ ∀ K : QutritMat, Kᵀ = -K ↔ ∃ M ∈ S, P * M * Q = K)

/-! ## Elementary helpers -/

private def lrMap (P Q : QutritMat) : QutritMat →ₗ[ℂ] QutritMat :=
  ⟨⟨fun M => P * M * Q, fun _ _ => by simp [Matrix.mul_add, Matrix.add_mul]⟩, fun _ _ => by simp⟩
private def ent (S : Submodule ℂ QutritMat) (i j : Fin 3) : S →ₗ[ℂ] ℂ :=
  ⟨⟨fun B => B.val i j, fun _ _ => rfl⟩, fun _ _ => rfl⟩
private def uMap (S : Submodule ℂ QutritMat) : S →ₗ[ℂ] (Fin 2 → ℂ) :=
  ⟨⟨fun B i => B.val i.castSucc 2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
private def vMap (S : Submodule ℂ QutritMat) : S →ₗ[ℂ] (Fin 2 → ℂ) :=
  ⟨⟨fun B i => B.val 2 i.castSucc, fun _ _ => rfl⟩, fun _ _ => rfl⟩
private def colMat (v₀ v₁ v₂ : QutritVec) : QutritMat := Matrix.of fun i j => ![v₀, v₁, v₂] j i
private theorem single_ne_zero (i : Fin 3) : (Pi.single i (1 : ℂ) : QutritVec) ≠ 0 := fun h =>
  (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h i)
private theorem eq_zero_of_two_mul {z : ℂ} (h : 2 * z = 0) : z = 0 :=
  (mul_eq_zero.mp h).resolve_left two_ne_zero
private theorem isUnit_iff_det_ne_zero' {M : QutritMat} : IsUnit M ↔ M.det ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
private theorem mulVecLin_inj_of_left_inv {M Mi : QutritMat} (h : Mi * M = 1) :
    Function.Injective M.mulVecLin := fun _ _ hEq => by
  simpa [Matrix.mulVec_mulVec, h] using congrArg (Mi *ᵥ ·) hEq
private theorem eq_sum_single (X : QutritMat) :
    X = ∑ i : Fin 3, ∑ j : Fin 3, X i j • Matrix.single i j (1 : ℂ) := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [Matrix.sum_apply, Fin.sum_univ_three, Matrix.single_apply]
private theorem finrank_pos_of_ne_bot {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {W : Submodule ℂ V} (h : W ≠ ⊥) : 0 < Module.finrank ℂ W :=
  Nat.pos_of_ne_zero fun h0 => h (Submodule.finrank_eq_zero.mp h0)
private theorem span_eq_of_finrank_one {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {W : Submodule ℂ V} (hW : Module.finrank ℂ W = 1)
    {v : V} (hv : v ∈ W) (hv0 : v ≠ 0) : Submodule.span ℂ {v} = W :=
  Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv))
    (by rw [finrank_span_singleton hv0, hW])
private theorem finBasis_pair_li {U : Submodule ℂ QutritVec} {hU : Module.finrank ℂ U = 2} :
    let b := Module.finBasisOfFinrankEq ℂ U hU
    LinearIndependent ℂ ![(b 0 : QutritVec), (b 1 : QutritVec)] := by
  intro b; convert b.linearIndependent.map' U.subtype (Submodule.ker_subtype _) using 1
  ext i; fin_cases i <;> rfl
private theorem isUnit_colMat_of_li_disjoint {V₂ W₁ : Submodule ℂ QutritVec}
    (hDisj : V₂ ⊓ W₁ = ⊥) {v₀ v₁ w : QutritVec} (hv₀ : v₀ ∈ V₂) (hv₁ : v₁ ∈ V₂)
    (hli : LinearIndependent ℂ ![v₀, v₁]) (hw : w ∈ W₁) (hw0 : w ≠ 0) :
    IsUnit (colMat v₀ v₁ w) := Matrix.linearIndependent_col_iff_isUnit.mp <| by
  change LinearIndependent ℂ ![v₀, v₁, w]; rw [Fintype.linearIndependent_iff]; intro c hc
  have hsum : c 0 • v₀ + c 1 • v₁ + c 2 • w = 0 := by simpa [Fin.sum_univ_three, add_assoc] using hc
  have hc2 : c 2 = 0 := (smul_eq_zero.mp ((Submodule.mem_bot (R := ℂ)).mp (hDisj ▸
    (⟨by rw [show c 2 • w = (-c 0) • v₀ + (-c 1) • v₁ by
           rw [eq_neg_of_add_eq_zero_right hsum]; module]
         exact V₂.add_mem (V₂.smul_mem _ hv₀) (V₂.smul_mem _ hv₁),
      W₁.smul_mem _ hw⟩ : c 2 • w ∈ V₂ ⊓ W₁)))).resolve_right hw0
  have hV := Fintype.linearIndependent_iff.mp hli ![c 0, c 1]
    (by simpa [Fin.sum_univ_two, hc2] using hsum)
  intro i; fin_cases i <;> first | exact hV 0 | exact hV 1 | exact hc2
private theorem mul_three_lin_force_third {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f g h : V →ₗ[ℂ] ℂ) (hZ : ∀ v, f v * g v * h v = 0)
    (hx : ∃ x, f x ≠ 0) (hy : ∃ y, g y ≠ 0) : ∀ z, h z = 0 := by
  obtain ⟨x, hx0⟩ := hx; obtain ⟨y, hy0⟩ := hy
  obtain ⟨w, hw1, hw2⟩ : ∃ w, f w ≠ 0 ∧ g w ≠ 0 := by
    by_cases h1 : g x ≠ 0; · exact ⟨x, hx0, h1⟩
    by_cases h2 : f y ≠ 0; · exact ⟨y, h2, hy0⟩
    push Not at h1 h2; exact ⟨x + y, by simp [h2, hx0], by simp [h1, hy0]⟩
  have hw3 : h w = 0 := (mul_eq_zero.mp (hZ w)).resolve_left (mul_ne_zero hw1 hw2)
  intro z; by_contra hz0
  have h2 (t : ℂ) (ht : t ≠ 0) : f w + t * f z = 0 ∨ g w + t * g z = 0 := by
    have h0 := hZ (w + t • z); simp only [map_add, map_smul, smul_eq_mul, hw3, zero_add] at h0
    exact mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right (mul_ne_zero ht hz0))
  rcases h2 1 one_ne_zero with h1 | h1 <;> rcases h2 2 two_ne_zero with h2' | h2'
  · exact hw1 (by linear_combination 2 * h1 - h2')
  · exact (h2 3 (by norm_num)).elim
      (fun h3 => hw1 (eq_zero_of_two_mul (by linear_combination 3 * h1 - h3)))
      (fun h3 => hw2 (by linear_combination 3 * h2' - 2 * h3))
  · exact (h2 3 (by norm_num)).elim
      (fun h3 => hw1 (by linear_combination 3 * h2' - 2 * h3))
      (fun h3 => hw2 (eq_zero_of_two_mul (by linear_combination 3 * h1 - h3)))
  · exact hw2 (by linear_combination 2 * h1 - h2')
private theorem exists_dual_vec_of_ne_top {W : Submodule ℂ (Fin 2 → ℂ)} (h : W ≠ ⊤) :
    ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ w ∈ W, a * w 0 + b * w 1 = 0 := by
  obtain ⟨φ, hφne, hφker⟩ := W.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr h)
  have hφeval (w : Fin 2 → ℂ) : φ w = φ ![1, 0] * w 0 + φ ![0, 1] * w 1 := by
    conv_lhs => rw [show w = w 0 • ![1, 0] + w 1 • ![0, 1] by ext i; fin_cases i <;> simp]
    rw [map_add, map_smul, map_smul]; simp [mul_comm]
  refine ⟨φ ![1, 0], φ ![0, 1], by_contra fun hab => ?_, fun w hw => by
    rw [← hφeval]; exact LinearMap.mem_ker.mp (hφker hw)⟩
  push Not at hab; exact hφne (LinearMap.ext fun w => by simp [hφeval w, hab.1, hab.2])

/-! ## Rank-one branch and rank-two normal form -/

private theorem allSingular_rank_le_one (S : Submodule ℂ QutritMat)
    (hRank : ∀ M ∈ S, Module.finrank ℂ (LinearMap.range M.mulVecLin) ≤ 1) :
    (∃ x : QutritVec, x ≠ 0 ∧ ∀ M ∈ S, M *ᵥ x = 0) ∨
    (∃ y : QutritVec, y ≠ 0 ∧ ∀ M ∈ S, Mᵀ *ᵥ y = 0) := by
  by_cases hBot : S = ⊥
  · exact Or.inl ⟨Pi.single 0 1, single_ne_zero 0, fun M hM => by
      rw [show M = 0 from (Submodule.mem_bot (R := ℂ)).mp (hBot ▸ hM), Matrix.zero_mulVec]⟩
  have hSp {M : QutritMat} (hM : M ∈ S) {u : QutritVec} (hu : M *ᵥ u ≠ 0) :
      Submodule.span ℂ {M *ᵥ u} = LinearMap.range M.mulVecLin :=
    span_eq_of_finrank_one (le_antisymm (hRank M hM) (finrank_pos_of_ne_bot fun h =>
      hu ((Submodule.mem_bot (R := ℂ)).mp (h ▸ ⟨u, rfl⟩)))) ⟨u, rfl⟩ hu
  obtain ⟨A, hAS, hAne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hBot
  obtain ⟨w, haw⟩ : ∃ w : QutritVec, A *ᵥ w ≠ 0 := by_contra fun h => hAne <| by
    push Not at h; ext i j; simpa [Matrix.mulVec_single_one] using congrFun (h (Pi.single j 1)) i
  set a : QutritVec := A *ᵥ w
  by_cases hImg : ∀ B ∈ S, LinearMap.range B.mulVecLin ≤ Submodule.span ℂ {a}
  · right; obtain ⟨y, hy0, hya⟩ : ∃ y : QutritVec, y ≠ 0 ∧ y ⬝ᵥ a = 0 := by
      by_cases h0 : a 0 = 0
      · exact ⟨![1, 0, 0], fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h 0),
          by simp [dotProduct, Fin.sum_univ_three, h0]⟩
      · exact ⟨![-a 1, a 0, 0], fun h => h0 (by simpa using congrFun h 1),
          by simp [dotProduct, Fin.sum_univ_three]; ring⟩
    exact ⟨y, hy0, fun B hB => by
      ext j; rw [show (Bᵀ *ᵥ y) j = y ⬝ᵥ (B *ᵥ Pi.single j 1) by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_single, mul_one]]
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hImg B hB ⟨Pi.single j 1, rfl⟩)
      rw [← show c • a = B *ᵥ Pi.single j 1 from hc, dotProduct_smul, hya, smul_zero]; rfl⟩
  · left; push Not at hImg; obtain ⟨B₀, hB₀S, hB₀Img⟩ := hImg
    have hKer (B : QutritMat) (hBS : B ∈ S) (hBI : ¬ LinearMap.range B.mulVecLin ≤ ℂ ∙ a) :
        LinearMap.ker A.mulVecLin ≤ LinearMap.ker B.mulVecLin := by
      obtain ⟨v, hbv⟩ : ∃ v : QutritVec, B *ᵥ v ∉ ℂ ∙ a := by_contra fun h =>
        hBI fun _ ⟨v, hv⟩ => by push Not at h; exact hv ▸ h v
      have hBsp := hSp hBS fun h => hbv (h ▸ Submodule.zero_mem _)
      intro x hxA; rw [LinearMap.mem_ker] at hxA ⊢; by_contra hBx
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (by rw [hBsp]; exact ⟨x, rfl⟩)
      obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp (by rw [hBsp]; exact ⟨w, rfl⟩)
      change c • (B *ᵥ v) = B *ᵥ x at hc; change d • (B *ᵥ v) = B *ᵥ w at hd
      have hu1 : (A + B) *ᵥ x = c • (B *ᵥ v) := by
        rw [Matrix.add_mulVec, show A *ᵥ x = 0 from hxA, zero_add]; exact hc.symm
      have hABsp := hSp (S.add_mem hAS hBS) (u := x) (hu1 ▸ smul_ne_zero
        (fun h0 => hBx (by change B *ᵥ x = 0; rw [← hc, h0, zero_smul]))
        fun h => hbv (h ▸ Submodule.zero_mem _))
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (by
        rw [hABsp]; exact ⟨w, show (A + B) *ᵥ w = a + d • (B *ᵥ v) by rw [Matrix.add_mulVec, ← hd]⟩)
      rw [hu1, smul_smul] at ht
      have ha : a = (t * c - d) • (B *ᵥ v) := by rw [sub_smul]; exact eq_sub_of_add_eq ht.symm
      exact hbv (Submodule.mem_span_singleton.mpr ⟨(t * c - d)⁻¹, by
        rw [ha, smul_smul, inv_mul_cancel₀ fun h0 => haw (by rw [ha, h0, zero_smul]), one_smul]⟩)
    obtain ⟨x, hxK, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := LinearMap.ker A.mulVecLin)
      fun hbot => by
        have hrk := LinearMap.finrank_range_add_finrank_ker A.mulVecLin; have := hRank A hAS
        rw [hbot, finrank_bot, Module.finrank_fin_fun] at hrk; omega
    refine ⟨x, hx0, fun C hCS => ?_⟩
    by_cases hC : LinearMap.range C.mulVecLin ≤ ℂ ∙ a
    · have hBC : ¬ LinearMap.range (B₀ + C).mulVecLin ≤ ℂ ∙ a := fun hle => hB₀Img fun _ ⟨v, hv⟩ =>
        hv ▸ (show B₀.mulVecLin v = (B₀ + C) *ᵥ v - C *ᵥ v by simp [Matrix.add_mulVec]) ▸
          Submodule.sub_mem _ (hle ⟨v, rfl⟩) (hC ⟨v, rfl⟩)
      have h1 : B₀ *ᵥ x = 0 := LinearMap.mem_ker.mp (hKer B₀ hB₀S hB₀Img hxK)
      have h2 : (B₀ + C) *ᵥ x = 0 := LinearMap.mem_ker.mp (hKer _ (S.add_mem hB₀S hCS) hBC hxK)
      rwa [Matrix.add_mulVec, h1, zero_add] at h2
    · exact LinearMap.mem_ker.mp (hKer C hCS hC hxK)

private theorem exists_units_mul_eq_diag110 {A : QutritMat}
    (hRank : Module.finrank ℂ (LinearMap.range A.mulVecLin) = 2) :
    ∃ P Q : QutritMat, IsUnit P ∧ IsUnit Q ∧ P * A * Q = Matrix.diagonal ![1, 1, 0] := by
  have hK1 : Module.finrank ℂ (LinearMap.ker A.mulVecLin) = 1 := by
    have hr := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [Module.finrank_fin_fun] at hr; omega
  obtain ⟨U, hKU⟩ := Submodule.exists_isCompl (LinearMap.ker A.mulVecLin)
  have hU2 : Module.finrank ℂ U = 2 := by
    have := Submodule.finrank_add_eq_of_isCompl hKU; rw [Module.finrank_fin_fun] at this; omega
  let bU := Module.finBasisOfFinrankEq ℂ U hU2
  let bK := Module.finBasisOfFinrankEq ℂ (LinearMap.ker A.mulVecLin) hK1
  have hUli : LinearIndependent ℂ ![(bU 0 : QutritVec), (bU 1 : QutritVec)] := finBasis_pair_li
  have hQ := isUnit_colMat_of_li_disjoint hKU.symm.inf_eq_bot (bU 0).property (bU 1).property
    hUli (bK 0).property fun h => bK.ne_zero 0 (Subtype.ext h)
  have hAli : LinearIndependent ℂ ![A *ᵥ (bU 0 : QutritVec), A *ᵥ (bU 1 : QutritVec)] :=
    Fintype.linearIndependent_iff.mpr fun c hc => Fintype.linearIndependent_iff.mp hUli c (by
      simpa [Fin.sum_univ_two] using (Submodule.mem_bot (R := ℂ)).mp (hKU.inf_eq_bot ▸
        (⟨LinearMap.mem_ker.mpr (by
            simpa [Fin.sum_univ_two, Matrix.mulVec_add, Matrix.mulVec_smul] using hc),
          U.add_mem (U.smul_mem _ (bU 0).property) (U.smul_mem _ (bU 1).property)⟩ :
          c 0 • (bU 0 : QutritVec) + c 1 • (bU 1 : QutritVec) ∈ LinearMap.ker A.mulVecLin ⊓ U)))
  obtain ⟨W, hRW⟩ := Submodule.exists_isCompl (LinearMap.range A.mulVecLin)
  obtain ⟨p₂, hp₂W, hp₂0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := W) fun hbot => by
    have := Submodule.finrank_add_eq_of_isCompl hRW
    rw [hbot, finrank_bot, Module.finrank_fin_fun] at this; omega
  obtain ⟨⟨P₀, P₀i, hP₀P₀i, hP₀iP₀⟩, hP₀eq⟩ := isUnit_colMat_of_li_disjoint hRW.inf_eq_bot
    ⟨_, rfl⟩ ⟨_, rfl⟩ hAli hp₂W hp₂0
  change P₀ = colMat (A *ᵥ (bU 0 : QutritVec)) (A *ᵥ (bU 1 : QutritVec)) p₂ at hP₀eq
  refine ⟨P₀i, _, ⟨⟨P₀i, P₀, hP₀iP₀, hP₀P₀i⟩, rfl⟩, hQ, ?_⟩
  rw [Matrix.mul_assoc, show A * colMat (bU 0 : QutritVec) (bU 1 : QutritVec) (bK 0 : QutritVec) =
      P₀ * Matrix.diagonal ![1, 1, 0] by
    ext i j; rw [Matrix.mul_diagonal]; fin_cases j <;> first
      | (simp [hP₀eq, colMat, Matrix.mul_apply, Matrix.mulVec, dotProduct]; done)
      | (have hk : (A *ᵥ (bK 0 : QutritVec)) i = 0 :=
           congrFun (LinearMap.mem_ker.mp (bK 0).property) i
         simpa [colMat, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hk),
    ← Matrix.mul_assoc, hP₀iP₀, Matrix.one_mul]

/-! ## All-singular classification on `M_3(ℂ)` -/

private theorem allSingular_pullback {S : Submodule ℂ QutritMat} {P Q : QutritMat}
    (hP : IsUnit P) (hQ : IsUnit Q) (hClass : AllSingularCase (S.map (lrMap P Q))) :
    AllSingularCase S := by
  obtain ⟨⟨P, Pi, hPPi, hPiP⟩, rfl⟩ := hP; obtain ⟨⟨Q, Qi, hQQi, hQiQ⟩, rfl⟩ := hQ
  change (∃ x, _) ∨ _ at hClass ⊢
  rcases hClass with ⟨x, hx0, hx⟩ | ⟨y, hy0, hy⟩ | ⟨V, W, hV, hW, hVW⟩ | ⟨P₁, Q₁, hP₁, hQ₁, hSk⟩
  · refine Or.inl ⟨Q *ᵥ x, fun h => hx0 (by
      simpa [Matrix.mulVec_mulVec, hQiQ] using congrArg (Qi *ᵥ ·) h), fun M hM => by
      have h1 := congrArg (Pi *ᵥ ·) (hx (P * M * Q) (Submodule.mem_map.mpr ⟨M, hM, rfl⟩))
      simpa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hPiP] using h1⟩
  · refine Or.inr (Or.inl ⟨Pᵀ *ᵥ y, fun h => hy0 (by
      simpa [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hPPi] using congrArg (Piᵀ *ᵥ ·) h),
      fun M hM => by
      have h1 := congrArg (Qiᵀ *ᵥ ·) (hy (P * M * Q) (Submodule.mem_map.mpr ⟨M, hM, rfl⟩))
      rwa [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mulVec_mulVec, Matrix.mulVec_zero,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul, hQQi,
        Matrix.transpose_one, Matrix.one_mul, ← Matrix.mulVec_mulVec] at h1⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨V.map Q.mulVecLin, W.map Pi.mulVecLin,
      (Submodule.equivMapOfInjective _ (mulVecLin_inj_of_left_inv hQiQ) V).symm.finrank_eq.trans hV,
      (Submodule.equivMapOfInjective _ (mulVecLin_inj_of_left_inv hPPi) W).symm.finrank_eq.trans hW,
      fun M hM _ ⟨v, hv, hEq⟩ => hEq ▸ Submodule.mem_map.mpr ⟨(P * M * Q) *ᵥ v,
        hVW _ (Submodule.mem_map.mpr ⟨M, hM, rfl⟩) v hv, by
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPiP, Matrix.one_mul]⟩⟩))
  · refine Or.inr (Or.inr (Or.inr ⟨P₁ * P, Q * Q₁, hP₁.mul ⟨⟨P, Pi, hPPi, hPiP⟩, rfl⟩,
      IsUnit.mul ⟨⟨Q, Qi, hQQi, hQiQ⟩, rfl⟩ hQ₁,
      fun K => (hSk K).trans ⟨fun ⟨_, ⟨M, hM, rfl⟩, hEq⟩ => ⟨M, hM, ?_⟩,
        fun ⟨M, hM, hEq⟩ => ⟨lrMap P Q M, ⟨M, hM, rfl⟩, ?_⟩⟩⟩)) <;>
      (rw [← hEq]; simp only [lrMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_assoc])

private theorem allSingular_with_diag110 (S : Submodule ℂ QutritMat)
    (hE : Matrix.diagonal ![1, 1, 0] ∈ S) (hDet : ∀ M ∈ S, M.det = 0) : AllSingularCase S := by
  let E : QutritMat := Matrix.diagonal ![1, 1, 0]
  have hBasic (B : QutritMat) (hB : B ∈ S) : B 2 2 = 0 ∧ B 2 0 * B 0 2 + B 2 1 * B 1 2 = 0 ∧
      B 2 0 * B 0 1 * B 1 2 - B 2 0 * B 1 1 * B 0 2 -
        B 2 1 * B 0 0 * B 1 2 + B 2 1 * B 1 0 * B 0 2 = 0 := by
    have h0 := hDet B hB; have h1 := hDet (E + B) (S.add_mem hE hB)
    have hm1 := hDet ((-1 : ℂ) • E + B) (S.add_mem (S.smul_mem (-1) hE) hB)
    rw [Matrix.det_fin_three] at h0 h1 hm1
    simp only [E, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Fin.reduceEq, ↓reduceIte, zero_add, mul_zero] at h1 hm1
    have hc : B 2 2 = 0 := eq_zero_of_two_mul (by linear_combination h1 + hm1 - 2 * h0)
    have hdot : B 2 0 * B 0 2 + B 2 1 * B 1 2 = 0 :=
      eq_zero_of_two_mul (by linear_combination -(h1 - hm1 - 2 * (B 0 0 + B 1 1) * hc))
    exact ⟨hc, hdot, by linear_combination h0 - (B 0 0 * B 1 1 - B 0 1 * B 1 0) * hc⟩
  have hPolar (B₁ B₂ : QutritMat) (h1 : B₁ ∈ S) (h2 : B₂ ∈ S) :
      B₁ 2 0 * B₂ 0 2 + B₁ 2 1 * B₂ 1 2 + B₂ 2 0 * B₁ 0 2 + B₂ 2 1 * B₁ 1 2 = 0 := by
    have h12 := (hBasic (B₁ + B₂) (S.add_mem h1 h2)).2.1; simp only [Matrix.add_apply] at h12
    linear_combination h12 - (hBasic B₁ h1).2.1 - (hBasic B₂ h2).2.1
  by_cases hU0 : LinearMap.range (uMap S) = ⊥
  · exact Or.inl ⟨Pi.single 2 1, single_ne_zero 2, fun B hB => by
      have hu : uMap S ⟨B, hB⟩ = 0 := (Submodule.mem_bot (R := ℂ)).mp (hU0 ▸ ⟨⟨B, hB⟩, rfl⟩)
      ext i; rw [Matrix.mulVec_single_one]; fin_cases i <;>
        first | exact congrFun hu 0 | exact congrFun hu 1 | exact (hBasic B hB).1⟩
  by_cases hV0 : LinearMap.range (vMap S) = ⊥
  · exact Or.inr (Or.inl ⟨Pi.single 2 1, single_ne_zero 2, fun B hB => by
      have hv : vMap S ⟨B, hB⟩ = 0 := (Submodule.mem_bot (R := ℂ)).mp (hV0 ▸ ⟨⟨B, hB⟩, rfl⟩)
      ext j; rw [Matrix.mulVec_single_one]; change B 2 j = 0; fin_cases j <;>
        first | exact congrFun hv 0 | exact congrFun hv 1 | exact (hBasic B hB).1⟩)
  have hUle2 : Module.finrank ℂ (LinearMap.range (uMap S)) ≤ 2 := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range (uMap S))
  by_cases hU1 : Module.finrank ℂ (LinearMap.range (uMap S)) = 1
  · obtain ⟨_, ⟨B₀, rfl⟩, hB₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU0
    obtain ⟨_, ⟨Bv, rfl⟩, hBvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV0
    have hUspan := span_eq_of_finrank_one hU1 ⟨B₀, rfl⟩ hB₀ne
    let u₀ : ℂ := B₀.val 0 2; let u₁ : ℂ := B₀.val 1 2
    obtain ⟨s₀, s₁, hδ⟩ : ∃ s₀ s₁ : ℂ, s₀ * u₀ + s₁ * u₁ ≠ 0 := by
      by_cases h0 : u₀ = 0
      · exact ⟨0, 1, by simpa [h0] using fun h1 => hB₀ne (by ext i; fin_cases i <;> assumption)⟩
      · exact ⟨1, 0, by simpa using h0⟩
    have hUmult (B : S) : ∃ c : ℂ, B.val 0 2 = c * u₀ ∧ B.val 1 2 = c * u₁ := by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (by rw [hUspan]; exact ⟨B, rfl⟩)
      exact ⟨c, (congrFun hc 0).symm, (congrFun hc 1).symm⟩
    have hvOrtho (B : S) : B.val 2 0 * u₀ + B.val 2 1 * u₁ = 0 := by
      obtain ⟨c, h0, h1⟩ := hUmult B
      by_cases hc0 : c = 0
      · have hp := hPolar B₀.val B.val B₀.property B.property
        simp only [h0, h1, hc0] at hp; linear_combination hp
      · have hd := (hBasic B.val B.property).2.1; rw [h0, h1] at hd
        exact (mul_eq_zero.mp (show c * (B.val 2 0 * u₀ + B.val 2 1 * u₁) = 0 by
          linear_combination hd)).resolve_left hc0
    let P₂ : QutritMat := ![![s₀, s₁, 0], ![-u₁, u₀, 0], ![0, 0, 1]]
    let Q₂ : QutritMat := ![![u₀, -s₁, 0], ![u₁, s₀, 0], ![0, 0, 1]]
    have hP₂ : IsUnit P₂ := isUnit_iff_det_ne_zero'.mpr
      (by rwa [show P₂.det = s₀ * u₀ + s₁ * u₁ by rw [Matrix.det_fin_three]; simp [P₂]])
    have hQ₂ : IsUnit Q₂ := isUnit_iff_det_ne_zero'.mpr
      (by rwa [show Q₂.det = s₀ * u₀ + s₁ * u₁ by rw [Matrix.det_fin_three]; simp [Q₂]; ring])
    have hEnt (B : QutritMat) : (P₂ * B * Q₂) 2 2 = B 2 2 ∧
        (P₂ * B * Q₂) 0 2 = s₀ * B 0 2 + s₁ * B 1 2 ∧ (P₂ * B * Q₂) 1 2 = -u₁ * B 0 2 + u₀ * B 1 2 ∧
        (P₂ * B * Q₂) 2 0 = B 2 0 * u₀ + B 2 1 * u₁ ∧
        (P₂ * B * Q₂) 2 1 = -(B 2 0 * s₁) + B 2 1 * s₀ := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
        (simp only [Matrix.mul_apply, Fin.sum_univ_three]; simp [P₂, Q₂])
    let S' : Submodule ℂ QutritMat := S.map (lrMap P₂ Q₂)
    have hS'zero (M : QutritMat) (hM : M ∈ S') : M 2 2 = 0 ∧ M 1 2 = 0 ∧ M 2 0 = 0 := by
      obtain ⟨B, hBS, rfl⟩ := Submodule.mem_map.mp hM; obtain ⟨c, h0, h1⟩ := hUmult ⟨B, hBS⟩
      obtain ⟨e22, _, e12, e20, _⟩ := hEnt B
      refine ⟨e22.trans (hBasic B hBS).1, ?_, e20.trans (hvOrtho ⟨B, hBS⟩)⟩
      change B 0 2 = c * u₀ at h0; change B 1 2 = c * u₁ at h1
      rw [show lrMap P₂ Q₂ B 1 2 = -u₁ * B 0 2 + u₀ * B 1 2 from e12, h0, h1]; ring
    have hM10 (M : S') : M.val 1 0 = 0 := mul_three_lin_force_third (ent S' 0 2) (ent S' 2 1)
      (ent S' 1 0) (fun M => by
        obtain ⟨B, hBS, hEq⟩ := Submodule.mem_map.mp M.property
        obtain ⟨h22, h12, h20⟩ := hS'zero M.val M.property
        have hdet : M.val.det = 0 := by rw [← hEq]; simp [lrMap, Matrix.det_mul, hDet B hBS]
        rw [Matrix.det_fin_three, h22, h12, h20] at hdet
        change M.val 0 2 * M.val 2 1 * M.val 1 0 = 0
        linear_combination hdet)
      ⟨⟨P₂ * B₀.val * Q₂, ⟨B₀.val, B₀.property, rfl⟩⟩, by
        change (P₂ * B₀.val * Q₂) 0 2 ≠ 0; rw [(hEnt B₀.val).2.1]; exact hδ⟩
      ⟨⟨P₂ * Bv.val * Q₂, ⟨Bv.val, Bv.property, rfl⟩⟩, fun h0 => by
        change (P₂ * Bv.val * Q₂) 2 1 = 0 at h0; rw [(hEnt Bv.val).2.2.2.2] at h0
        have hvo := hvOrtho Bv
        exact hBvne (by ext i; fin_cases i <;> first
          | exact (mul_eq_zero.mp (show (s₀ * u₀ + s₁ * u₁) * Bv.val 2 0 = 0 by
              linear_combination s₀ * hvo - u₁ * h0)).resolve_left hδ
          | exact (mul_eq_zero.mp (show (s₀ * u₀ + s₁ * u₁) * Bv.val 2 1 = 0 by
              linear_combination s₁ * hvo + u₀ * h0)).resolve_left hδ)⟩ M
    let pr : QutritVec →ₗ[ℂ] ℂ := LinearMap.proj 1
    refine allSingular_pullback hP₂ hQ₂ (Or.inr (Or.inr (Or.inl ⟨LinearMap.ker pr,
      Submodule.span ℂ {(Pi.single (0 : Fin 3) (1 : ℂ) : QutritVec)}, ?_,
      finrank_span_singleton (single_ne_zero 0), fun M hM v hv => ?_⟩)))
    · have hr := LinearMap.finrank_range_add_finrank_ker pr
      rw [LinearMap.range_eq_top.mpr fun c => ⟨Pi.single 1 c, by simp [pr]⟩,
        finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hr; omega
    · obtain ⟨h22, h12, h20⟩ := hS'zero M hM
      have h10 : M 1 0 = 0 := hM10 ⟨M, hM⟩; have hv1 : v 1 = 0 := LinearMap.mem_ker.mp hv
      exact Submodule.mem_span_singleton.mpr ⟨M 0 0 * v 0 + M 0 2 * v 2, by ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hv1, h10, h12, h20, h22]⟩
  · have hUtop : LinearMap.range (uMap S) = ⊤ := Submodule.eq_top_of_finrank_eq (by
      have := finrank_pos_of_ne_bot hU0; rw [Module.finrank_fin_fun]; omega)
    obtain ⟨⟨A₀, hA₀S⟩, hA₀u⟩ := (LinearMap.range_eq_top.mp hUtop) ![1, 0]
    obtain ⟨⟨A₁, hA₁S⟩, hA₁u⟩ := (LinearMap.range_eq_top.mp hUtop) ![0, 1]
    have hA₀02 : A₀ 0 2 = 1 := congrFun hA₀u 0; have hA₀12 : A₀ 1 2 = 0 := congrFun hA₀u 1
    have hA₁02 : A₁ 0 2 = 0 := congrFun hA₁u 0; have hA₁12 : A₁ 1 2 = 1 := congrFun hA₁u 1
    let κ : ℂ := A₀ 2 1
    have hA₀20 : A₀ 2 0 = 0 := by simpa [hA₀02, hA₀12] using (hBasic A₀ hA₀S).2.1
    have hA₁21 : A₁ 2 1 = 0 := by simpa [hA₁02, hA₁12] using (hBasic A₁ hA₁S).2.1
    have hA₁20 : A₁ 2 0 = -κ := by
      have h := hPolar A₀ A₁ hA₀S hA₁S; simp only [hA₀02, hA₀12, hA₁02, hA₁12] at h
      linear_combination h
    have hvFormula (B : QutritMat) (hB : B ∈ S) : B 2 0 = -κ * B 1 2 ∧ B 2 1 = κ * B 0 2 := by
      have hp0 := hPolar B A₀ hB hA₀S; have hp1 := hPolar B A₁ hB hA₁S
      simp only [hA₀02, hA₀12, hA₀20, hA₁02, hA₁12, hA₁20, hA₁21] at hp0 hp1
      exact ⟨by linear_combination hp0, by linear_combination hp1⟩
    have hκ : κ ≠ 0 := fun h0 => hV0 ((Submodule.eq_bot_iff _).mpr fun _ ⟨⟨B, hB⟩, hEq⟩ => by
      obtain ⟨hv0, hv1⟩ := hvFormula B hB; rw [← hEq]; ext i; fin_cases i
      · change B 2 0 = 0; simp [hv0, h0]
      · change B 2 1 = 0; simp [hv1, h0])
    have hCubic (B : QutritMat) (hB : B ∈ S) :
        B 1 0 * (B 0 2) ^ 2 + (B 1 1 - B 0 0) * B 0 2 * B 1 2 - B 0 1 * (B 1 2) ^ 2 = 0 := by
      have hd := (hBasic B hB).2.2; obtain ⟨hv0, hv1⟩ := hvFormula B hB; rw [hv0, hv1] at hd
      exact (mul_eq_zero.mp (show κ * (B 1 0 * (B 0 2) ^ 2 + (B 1 1 - B 0 0) * B 0 2 * B 1 2 -
        B 0 1 * (B 1 2) ^ 2) = 0 by linear_combination hd)).resolve_left hκ
    let M₀ : QutritMat := A₀ - (A₀ 0 0) • E; let M₁ : QutritMat := A₁ - (A₁ 1 1) • E
    have hM₀S : M₀ ∈ S := S.sub_mem hA₀S (S.smul_mem _ hE)
    have hM₁S : M₁ ∈ S := S.sub_mem hA₁S (S.smul_mem _ hE)
    have hM₀u : M₀ 0 2 = 1 ∧ M₀ 1 2 = 0 ∧ M₀ 0 0 = 0 := by simp [M₀, E, hA₀02, hA₀12]
    have hM₁u : M₁ 0 2 = 0 ∧ M₁ 1 2 = 1 ∧ M₁ 1 1 = 0 := by simp [M₁, E, hA₁02, hA₁12]
    have hKerAndGen (K : QutritMat) (hKS : K ∈ S) (hK02 : K 0 2 = 0) (hK12 : K 1 2 = 0) :
        (K 1 0 = 0 ∧ K 0 1 = 0 ∧ K 1 1 = K 0 0) ∧
        (M₀ 1 0 = 0 ∧ M₁ 0 1 = 0 ∧ M₁ 1 0 + M₀ 1 1 = 0 ∧ -M₁ 0 0 - M₀ 0 1 = 0) := by
      have ev (s t : ℂ) : (K 1 0 + s * M₀ 1 0 + t * M₁ 1 0) * s ^ 2 +
          ((K 1 1 - K 0 0) + s * M₀ 1 1 + t * (-M₁ 0 0)) * s * t -
          (K 0 1 + s * M₀ 0 1 + t * M₁ 0 1) * t ^ 2 = 0 := by
        have h := hCubic (K + s • M₀ + t • M₁)
          (S.add_mem (S.add_mem hKS (S.smul_mem s hM₀S)) (S.smul_mem t hM₁S))
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hK02, hK12, hM₀u.1, hM₀u.2.1,
          hM₀u.2.2, hM₁u.1, hM₁u.2.1, hM₁u.2.2] at h; linear_combination h
      have hK10 : K 1 0 = 0 := eq_zero_of_two_mul (by linear_combination ev 1 0 + ev (-1) 0)
      have hM010 : M₀ 1 0 = 0 := eq_zero_of_two_mul (by linear_combination ev 1 0 - ev (-1) 0)
      have hK01 : K 0 1 = 0 := eq_zero_of_two_mul (by linear_combination -(ev 0 1 + ev 0 (-1)))
      have hM101 : M₁ 0 1 = 0 := eq_zero_of_two_mul (by linear_combination -(ev 0 1 - ev 0 (-1)))
      have hC1 : M₁ 1 0 + M₀ 1 1 = 0 := eq_zero_of_two_mul (by
        linear_combination ev 1 1 + ev (-1) 1 - 2 * hK10 + 2 * hK01 + 2 * hM101)
      have hC2 : -M₁ 0 0 - M₀ 0 1 = 0 := eq_zero_of_two_mul (by
        linear_combination ev 1 1 + ev 1 (-1) - 2 * hK10 - 2 * hM010 + 2 * hK01)
      exact ⟨⟨hK10, hK01, by linear_combination ev 1 1 - hK10 - hM010 - hC1 - hC2 + hK01 + hM101⟩,
        ⟨hM010, hM101, hC1, hC2⟩⟩
    obtain ⟨_, hM010, hM101, hC1, hC2⟩ := hKerAndGen 0 S.zero_mem rfl rfl
    let p : ℂ := M₁ 1 0; let q : ℂ := M₁ 0 0
    have hM₀_eq : M₀ = ![![0, -q, 1], ![0, -p, 0], ![0, κ, 0]] := by
      obtain ⟨hv0, hv1⟩ := hvFormula M₀ hM₀S; have h01 : M₀ 0 1 = -q := by linear_combination -hC2
      have h11 : M₀ 1 1 = -p := (by linear_combination hC1)
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [hM₀u.1, hM₀u.2.1, hM₀u.2.2, hM010, h01, h11, hv0, hv1, (hBasic M₀ hM₀S).1]
    have hM₁_eq : M₁ = ![![q, 0, 0], ![p, 0, 1], ![-κ, 0, 0]] := by
      obtain ⟨hv0, hv1⟩ := hvFormula M₁ hM₁S; ext i j; fin_cases i <;> fin_cases j <;>
        simp [hM₁u.1, hM₁u.2.1, hM₁u.2.2, hM101, hv0, hv1, (hBasic M₁ hM₁S).1, p, q]
    let P₁ : QutritMat := ![![0, 1, p * κ⁻¹], ![-1, 0, -(q * κ⁻¹)], ![0, 0, κ⁻¹]]
    have hP₁ : IsUnit P₁ := isUnit_iff_det_ne_zero'.mpr
      (by rw [show P₁.det = κ⁻¹ by rw [Matrix.det_fin_three]; simp [P₁]]; exact inv_ne_zero hκ)
    have hLinComb (a b c : ℂ) :
        P₁ * (a • E + b • M₀ + c • M₁) = ![![0, a, c], ![-a, 0, -b], ![-c, b, 0]] := by
      simp only [Matrix.mul_add, Matrix.mul_smul]; ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
        Fin.sum_univ_three]; rw [hM₀_eq, hM₁_eq]
      fin_cases i <;> fin_cases j <;> simp [P₁, E, mul_assoc, inv_mul_cancel₀ hκ]
    refine Or.inr (Or.inr (Or.inr ⟨P₁, 1, hP₁, isUnit_one, fun K => ⟨fun hK => ?_, ?_⟩⟩))
    · have hdiag (i : Fin 3) : K i i = 0 := eq_zero_of_two_mul (by
        have h := congrFun (congrFun hK i) i
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at h; linear_combination h)
      have hoff (i j : Fin 3) : K j i = -K i j := congrFun (congrFun hK i) j
      refine ⟨K 0 1 • E + (-K 1 2) • M₀ + K 0 2 • M₁,
        S.add_mem (S.add_mem (S.smul_mem _ hE) (S.smul_mem _ hM₀S)) (S.smul_mem _ hM₁S), ?_⟩
      rw [Matrix.mul_one, hLinComb]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [hdiag 0, hdiag 1, hdiag 2, hoff 0 1, hoff 0 2, hoff 1 2]
    · rintro ⟨B, hBS, rfl⟩; let K₀ : QutritMat := B - B 0 2 • M₀ - B 1 2 • M₁
      have hK₀S : K₀ ∈ S := S.sub_mem (S.sub_mem hBS (S.smul_mem _ hM₀S)) (S.smul_mem _ hM₁S)
      have hK₀u : K₀ 0 2 = 0 ∧ K₀ 1 2 = 0 := by simp [K₀, hM₀u.1, hM₀u.2.1, hM₁u.1, hM₁u.2.1]
      obtain ⟨⟨h10, h01, h11⟩, _⟩ := hKerAndGen K₀ hK₀S hK₀u.1 hK₀u.2
      obtain ⟨hv0, hv1⟩ := hvFormula K₀ hK₀S
      have hBeq : B = K₀ 0 0 • E + B 0 2 • M₀ + B 1 2 • M₁ := by
        rw [show K₀ 0 0 • E = K₀ by ext i j; fin_cases i <;> fin_cases j <;>
          simp [E, h10, h01, h11, hv0, hv1, hK₀u.1, hK₀u.2, (hBasic K₀ hK₀S).1]]
        ext i j; simp only [K₀, Matrix.sub_apply, Matrix.add_apply]; ring
      ext i j; simp only [Matrix.transpose_apply, Matrix.neg_apply]
      rw [hBeq, Matrix.mul_one, hLinComb]; fin_cases i <;> fin_cases j <;> simp

/-- **Dieudonné / Atkinson--Lloyd classification of all-singular subspaces of `M_3(ℂ)`.**
Every complex subspace `S ⊆ M_3(ℂ)` of singular matrices has a nonzero common right kernel,
a nonzero common left kernel, a `(2, 1)`-compression, or is left-right equivalent to `Skew_3(ℂ)`.
Source context: `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem allSingular_classification_fin_three
    (S : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ)) (hDet : ∀ M ∈ S, M.det = 0) :
    (∃ x : Fin 3 → ℂ, x ≠ 0 ∧ ∀ M ∈ S, M *ᵥ x = 0) ∨
    (∃ y : Fin 3 → ℂ, y ≠ 0 ∧ ∀ M ∈ S, Mᵀ *ᵥ y = 0) ∨
    (∃ V W : Submodule ℂ (Fin 3 → ℂ),
      Module.finrank ℂ V = 2 ∧ Module.finrank ℂ W = 1 ∧ ∀ M ∈ S, ∀ v ∈ V, M *ᵥ v ∈ W) ∨
    (∃ P Q : Matrix (Fin 3) (Fin 3) ℂ, IsUnit P ∧ IsUnit Q ∧
      ∀ K : Matrix (Fin 3) (Fin 3) ℂ, Kᵀ = -K ↔ ∃ M ∈ S, P * M * Q = K) := by
  by_cases hAllLe1 : ∀ M ∈ S, Module.finrank ℂ (LinearMap.range M.mulVecLin) ≤ 1
  · exact (allSingular_rank_le_one S hAllLe1).elim Or.inl (Or.inr ∘ Or.inl)
  · push Not at hAllLe1; obtain ⟨A, hAS, hAgt1⟩ := hAllLe1
    have hA2 : Module.finrank ℂ (LinearMap.range A.mulVecLin) = 2 := by
      obtain ⟨v, hv0, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (hDet A hAS)
      have := finrank_pos_of_ne_bot (W := LinearMap.ker A.mulVecLin) fun hbot =>
        hv0 ((Submodule.mem_bot (R := ℂ)).mp (hbot ▸ LinearMap.mem_ker.mpr hAv))
      have := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
      rw [Module.finrank_fin_fun] at this; omega
    obtain ⟨P, Q, hP, hQ, hPAQ⟩ := exists_units_mul_eq_diag110 hA2
    exact allSingular_pullback hP hQ (allSingular_with_diag110 (S.map (lrMap P Q))
      ⟨A, hAS, hPAQ⟩ (by rintro _ ⟨M, hM, rfl⟩; simp [lrMap, Matrix.det_mul, hDet M hM]))

/-! ## Skew-symmetric square surjectivity -/

/-- If `S ⊆ M_3(ℂ)` is left-right equivalent to `Skew_3(ℂ)`, then `S * S = ⊤`.
Source context: `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem mul_self_eq_top_of_equiv_skew_fin_three
    {S : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ)}
    {P Q : Matrix (Fin 3) (Fin 3) ℂ} (hP : IsUnit P) (hQ : IsUnit Q)
    (hSkew : ∀ K : Matrix (Fin 3) (Fin 3) ℂ, Kᵀ = -K ↔ ∃ M ∈ S, P * M * Q = K) : S * S = ⊤ := by
  obtain ⟨⟨P, Pi, hPPi, hPiP⟩, rfl⟩ := hP; obtain ⟨⟨Q, Qi, hQQi, hQiQ⟩, rfl⟩ := hQ
  change ∀ K, Kᵀ = -K ↔ ∃ M ∈ S, P * M * Q = K at hSkew; by_contra hne
  obtain ⟨φ, hφne, hKer⟩ := (S * S).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hne)
  let C₀ : QutritMat := Matrix.of fun i j => φ (Matrix.single j i 1)
  have hφeq (X : QutritMat) : φ X = (C₀ * X).trace := by
    conv_lhs => rw [eq_sum_single X]
    simp only [map_sum, map_smul, smul_eq_mul, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      C₀, Matrix.of_apply]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hSkewSingle (a b : Fin 3) : (Matrix.single a b (1 : ℂ) - Matrix.single b a 1)ᵀ =
      -(Matrix.single a b 1 - Matrix.single b a 1) := by
    ext x y; simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.sub_apply,
      Matrix.single_apply, and_comm]; ring
  let R : QutritMat := Qi * Pi; let Ri : QutritMat := P * Q; let C : QutritMat := Qi * C₀ * Pi
  have hRRi : R * Ri = 1 := by
    rw [show R * Ri = Qi * (Pi * P) * Q by simp [R, Ri, Matrix.mul_assoc], hPiP]
    rw [Matrix.mul_one, hQiQ]
  have hRiR : Ri * R = 1 := by
    rw [show Ri * R = P * (Q * Qi) * Pi by simp [R, Ri, Matrix.mul_assoc], hQQi]
    rw [Matrix.mul_one, hPPi]
  have hMemS {K : QutritMat} (hK : Kᵀ = -K) : Pi * K * Qi ∈ S := by
    obtain ⟨M, hMS, hEq⟩ := (hSkew K).mp hK
    rwa [show Pi * K * Qi = M by rw [← hEq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPiP,
      Matrix.one_mul, Matrix.mul_assoc, hQQi, Matrix.mul_one]]
  let D : QutritMat := C * Riᵀ; have hAnti (B : QutritMat) (hB : Bᵀ = -B) : B * D + Dᵀ * B = 0 := by
    have hs : (R * B * C)ᵀ = R * B * C := by
      ext i j; let A : QutritMat := Matrix.single j i 1 - Matrix.single i j 1
      have h0 : (C₀ * ((Pi * A * Qi) * (Pi * B * Qi))).trace = 0 := by
        rw [← hφeq]; exact LinearMap.mem_ker.mp
          (hKer (Submodule.mul_mem_mul (hMemS (hSkewSingle j i)) (hMemS hB)))
      rw [show (C₀ * ((Pi * A * Qi) * (Pi * B * Qi))).trace = ((R * B * C) * A).trace by
            rw [show C₀ * ((Pi * A * Qi) * (Pi * B * Qi)) = (C₀ * Pi * A) * (Qi * Pi * B * Qi) by
              simp [Matrix.mul_assoc], Matrix.trace_mul_comm]; simp [R, C, Matrix.mul_assoc],
        show ((R * B * C) * A).trace = (R * B * C) i j - (R * B * C) j i by
          fin_cases i <;> fin_cases j <;> simp [A, Matrix.trace, Matrix.diag, Matrix.mul_apply,
            Fin.sum_univ_three, Matrix.single_apply] <;> ring] at h0
      simpa [Matrix.transpose_apply] using (sub_eq_zero.mp h0).symm
    simp only [Matrix.transpose_mul, hB, Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc] at hs
    have h1 := congrArg (fun M => Ri * M * Riᵀ) hs
    have hRT : Rᵀ * Riᵀ = 1 := by rw [← Matrix.transpose_mul, hRiR, Matrix.transpose_one]
    rw [show Ri * -(Cᵀ * B * Rᵀ) * Riᵀ = -(Dᵀ * B) by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, hRT, Matrix.mul_one, D,
            Matrix.transpose_mul, Matrix.transpose_transpose],
        show Ri * (R * B * C) * Riᵀ = B * D by
          rw [show Ri * (R * B * C) * Riᵀ = (Ri * R) * B * (C * Riᵀ) by simp [Matrix.mul_assoc],
            hRiR, Matrix.one_mul]] at h1
    exact add_eq_zero_iff_eq_neg.mpr h1.symm
  have hE (a b r s : Fin 3) := congrFun (congrFun (hAnti _ (hSkewSingle a b)) r) s
  have e01_20 := hE 0 1 2 0; have e01_21 := hE 0 1 2 1; have e01_01 := hE 0 1 0 1
  have e02_10 := hE 0 2 1 0; have e02_12 := hE 0 2 1 2; have e02_02 := hE 0 2 0 2
  have e12_01 := hE 1 2 0 1; have e12_02 := hE 1 2 0 2; have e12_12 := hE 1 2 1 2
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.single_apply,
    Matrix.transpose_apply, Matrix.zero_apply, Fin.sum_univ_three, Fin.isValue, Fin.reduceEq,
    ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, sub_zero, zero_sub,
    true_and, and_false, false_and, mul_neg]
    at e01_20 e01_21 e01_01 e02_10 e02_12 e02_02 e12_01 e12_02 e12_12
  have hD0 : D = 0 := by
    have hd00 : D 0 0 = 0 := eq_zero_of_two_mul (by linear_combination e01_01 + e02_02 - e12_12)
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.zero_apply] <;>
      first | (rw [hd00]) | linear_combination e02_12 | linear_combination e01_21
            | linear_combination e12_02 | linear_combination e01_01 - hd00
            | linear_combination -e01_20 | linear_combination -e12_01
            | linear_combination -e02_10 | linear_combination e02_02 - hd00
  have hC0 : C = 0 := by
    simpa [D, Matrix.mul_assoc, ← Matrix.transpose_mul, hRRi] using congrArg (· * Rᵀ) hD0
  have hC₀0 : C₀ = 0 := by
    rw [show C₀ = Q * C * P by simp only [C, ← Matrix.mul_assoc]; rw [hQQi, Matrix.one_mul,
      Matrix.mul_assoc, hPiP, Matrix.mul_one], hC0, Matrix.mul_zero, Matrix.zero_mul]
  exact hφne (LinearMap.ext fun X => by rw [hφeq X, hC₀0, Matrix.zero_mul, Matrix.trace_zero]; rfl)

/-! ## Irreducible qutrit word-span inequality -/

private theorem no_right_kernel_of_irreducible (S : Submodule ℂ QutritMat)
    (hIrr : ∀ W : Submodule ℂ QutritVec, (∀ M ∈ S, ∀ v ∈ W, M *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) :
    ∀ x : QutritVec, (∀ M ∈ S, M *ᵥ x = 0) → x = 0 := fun x hx => by
  let N : Submodule ℂ QutritVec :=
    { carrier := {v | ∀ M ∈ S, M *ᵥ v = 0}, zero_mem' := fun M _ => Matrix.mulVec_zero M
      add_mem' := fun ha hb M hM => by simp [Matrix.mulVec_add, ha M hM, hb M hM]
      smul_mem' := fun c _ ha M hM => by simp [Matrix.mulVec_smul, ha M hM] }
  rcases hIrr N (fun M hM _ hv _ _ => by rw [hv M hM, Matrix.mulVec_zero]) with hbot | htop
  · exact (Submodule.mem_bot (R := ℂ)).mp (hbot ▸ hx)
  · let L : Submodule ℂ QutritVec := Submodule.span ℂ {(Pi.single (0 : Fin 3) (1 : ℂ) : QutritVec)}
    have h1 : Module.finrank ℂ L = 1 := finrank_span_singleton (single_ne_zero 0)
    rcases hIrr L (fun M hM v _ => by
      rw [(htop ▸ Submodule.mem_top : v ∈ N) M hM]; exact L.zero_mem) with hL | hL <;>
      (rw [hL] at h1; simp [finrank_bot, finrank_top] at h1)

private theorem no_left_kernel_of_irreducible (S : Submodule ℂ QutritMat)
    (hIrr : ∀ W : Submodule ℂ QutritVec, (∀ M ∈ S, ∀ v ∈ W, M *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) :
    ∀ y : QutritVec, (∀ M ∈ S, Mᵀ *ᵥ y = 0) → y = 0 := fun y hy => by_contra fun hyne => by
  let f : QutritVec →ₗ[ℂ] ℂ := ⟨⟨(y ⬝ᵥ ·), dotProduct_add y⟩, fun c v => dotProduct_smul c y v⟩
  rcases hIrr (LinearMap.ker f) (fun M hM v _ => by
    rw [LinearMap.mem_ker]; change y ⬝ᵥ (M *ᵥ v) = 0
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hy M hM, zero_dotProduct]) with
    hbot | htop
  · have hrk := LinearMap.finrank_range_add_finrank_ker f
    have : Module.finrank ℂ (LinearMap.range f) ≤ 1 := by
      simpa using Submodule.finrank_le (LinearMap.range f)
    rw [hbot, finrank_bot, Module.finrank_fin_fun] at hrk; omega
  · apply hyne; ext i; simpa [f] using LinearMap.mem_ker.mp
      (htop ▸ Submodule.mem_top : Pi.single i (1 : ℂ) ∈ LinearMap.ker f)

private theorem compression_std_sq_finrank_and_unit (S₀ : Submodule ℂ QutritMat)
    (hS₀Irr : ∀ W : Submodule ℂ QutritVec, (∀ M ∈ S₀, ∀ v ∈ W, M *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hBlock : ∀ M ∈ S₀, M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = 0) :
    Module.finrank ℂ S₀ ≤ Module.finrank ℂ (S₀ * S₀ : Submodule ℂ QutritMat) ∧
      ∃ G ∈ S₀ * S₀, IsUnit G := by
  have hUtop : LinearMap.range (uMap S₀) = ⊤ := by_contra fun hne => by
    obtain ⟨a, b, hab, h0⟩ := exists_dual_vec_of_ne_top hne
    have hy := no_left_kernel_of_irreducible S₀ hS₀Irr ![a, b, 0] fun M hM => by
      obtain ⟨h00, h01, h10, h11⟩ := hBlock M hM
      have hM0 : a * M 0 2 + b * M 1 2 = 0 := h0 _ ⟨⟨M, hM⟩, rfl⟩; ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h00, h01, h10, h11]
      linear_combination hM0
    exact hab.elim (fun h => h (congrFun hy 0)) (fun h => h (congrFun hy 1))
  have hVtop : LinearMap.range (vMap S₀) = ⊤ := by_contra fun hne => by
    obtain ⟨a, b, hab, h0⟩ := exists_dual_vec_of_ne_top hne
    have hx := no_right_kernel_of_irreducible S₀ hS₀Irr ![a, b, 0] fun M hM => by
      obtain ⟨h00, h01, h10, h11⟩ := hBlock M hM
      have hM0 : a * M 2 0 + b * M 2 1 = 0 := h0 _ ⟨⟨M, hM⟩, rfl⟩; ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h00, h01, h10, h11]
      linear_combination hM0
    exact hab.elim (fun h => h (congrFun hx 0)) (fun h => h (congrFun hx 1))
  obtain ⟨⟨A₀, hA₀⟩, hA₀u⟩ := (LinearMap.range_eq_top.mp hUtop) ![1, 0]
  obtain ⟨⟨A₁, hA₁⟩, hA₁u⟩ := (LinearMap.range_eq_top.mp hUtop) ![0, 1]
  obtain ⟨⟨B₀, hB₀⟩, hB₀v⟩ := (LinearMap.range_eq_top.mp hVtop) ![1, 0]
  obtain ⟨⟨B₁, hB₁⟩, hB₁v⟩ := (LinearMap.range_eq_top.mp hVtop) ![0, 1]
  have hA₀02 : A₀ 0 2 = 1 := congrFun hA₀u 0; have hA₀12 : A₀ 1 2 = 0 := congrFun hA₀u 1
  have hA₁02 : A₁ 0 2 = 0 := congrFun hA₁u 0; have hA₁12 : A₁ 1 2 = 1 := congrFun hA₁u 1
  have hB₀20 : B₀ 2 0 = 1 := congrFun hB₀v 0; have hB₀21 : B₀ 2 1 = 0 := congrFun hB₀v 1
  have hB₁20 : B₁ 2 0 = 0 := congrFun hB₁v 0; have hB₁21 : B₁ 2 1 = 1 := congrFun hB₁v 1
  obtain ⟨a00, a01, a10, a11⟩ := hBlock A₀ hA₀; obtain ⟨b00, b01, b10, b11⟩ := hBlock A₁ hA₁
  obtain ⟨c00, c01, c10, c11⟩ := hBlock B₀ hB₀; obtain ⟨d00, d01, d10, d11⟩ := hBlock B₁ hB₁
  let g5 : Fin 5 → QutritMat := ![Matrix.single 0 2 1, Matrix.single 1 2 1, Matrix.single 2 0 1,
    Matrix.single 2 1 1, Matrix.single 2 2 1]
  let U5 : Submodule ℂ QutritMat := Submodule.span ℂ (Set.range g5)
  have hS₀leU5 : S₀ ≤ U5 := fun M hM => by
    obtain ⟨m00, m01, m10, m11⟩ := hBlock M hM
    rw [show M = M 0 2 • g5 0 + M 1 2 • g5 1 + M 2 0 • g5 2 + M 2 1 • g5 3 + M 2 2 • g5 4 by
      ext i j; fin_cases i <;> fin_cases j <;> simp [g5, m00, m01, m10, m11]]
    (repeat' apply U5.add_mem); all_goals exact U5.smul_mem _ (Submodule.subset_span ⟨_, rfl⟩)
  have hU5le5 : Module.finrank ℂ U5 ≤ 5 := (finrank_span_le_card _).trans
    (by rw [Set.toFinset_range]; exact Finset.card_image_le.trans (by simp))
  let q4 : Fin 4 → QutritMat := ![A₀ * B₀, A₀ * B₁, A₁ * B₀, A₁ * B₁]
  have hSqge4 : 4 ≤ Module.finrank ℂ (S₀ * S₀ : Submodule ℂ QutritMat) := by
    have hli : LinearIndependent ℂ q4 := Fintype.linearIndependent_iff.mpr fun c hc => by
      have hev (r s : Fin 3) := congrFun (congrFun hc r) s; intro i; fin_cases i <;>
        [have h := hev 0 0; have h := hev 0 1; have h := hev 1 0; have h := hev 1 1] <;>
        simpa [Fin.sum_univ_four, q4, Matrix.mul_apply, Fin.sum_univ_three,
          a00, a01, a10, a11, b00, b01, b10, b11, c00, c01, c10, c11, d00, d01, d10, d11,
          hA₀02, hA₀12, hA₁02, hA₁12, hB₀20, hB₀21, hB₁20, hB₁21] using h
    refine (by rw [finrank_span_eq_card hli, Fintype.card_fin] :
      4 = Module.finrank ℂ (Submodule.span ℂ (Set.range q4))) ▸ Submodule.finrank_mono
      (Submodule.span_le.mpr fun _ ⟨i, hi⟩ => hi ▸ by fin_cases i <;> first
        | exact Submodule.mul_mem_mul hA₀ hB₀ | exact Submodule.mul_mem_mul hA₀ hB₁
        | exact Submodule.mul_mem_mul hA₁ hB₀ | exact Submodule.mul_mem_mul hA₁ hB₁)
  refine ⟨?_, ?_⟩
  · by_cases hle4 : Module.finrank ℂ S₀ ≤ 4; · omega
    have hS₀eq := Submodule.eq_of_le_of_finrank_eq hS₀leU5
      (by have := Submodule.finrank_mono hS₀leU5; omega)
    have hTop : (S₀ * S₀ : Submodule ℂ QutritMat) = ⊤ := eq_top_iff.mpr fun X _ => by
      rw [eq_sum_single X]
      refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      rw [show Matrix.single i j (1 : ℂ) = Matrix.single i 2 1 * Matrix.single 2 j 1 by
        ext a b; fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Matrix.single_apply]]
      refine Submodule.mul_mem_mul (hS₀eq ▸ Submodule.subset_span ?_)
        (hS₀eq ▸ Submodule.subset_span ?_)
      · fin_cases i <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨4, rfl⟩]
      · fin_cases j <;> [exact ⟨2, rfl⟩; exact ⟨3, rfl⟩; exact ⟨4, rfl⟩]
    rw [hTop, finrank_top]; have : Module.finrank ℂ QutritMat = 9 := by simp [Module.finrank_matrix]
    have := Submodule.finrank_mono hS₀leU5; omega
  · by_contra! hNoUnit
    have hDetSq {P} (hP : P ∈ S₀ * S₀) : P.det = 0 :=
      not_ne_iff.mp (isUnit_iff_det_ne_zero'.not.mp (hNoUnit P hP))
    let H₀ : QutritMat := A₀ * B₀ + A₁ * B₁; have hH₀S : H₀ ∈ S₀ * S₀ :=
      (S₀ * S₀).add_mem (Submodule.mul_mem_mul hA₀ hB₀) (Submodule.mul_mem_mul hA₁ hB₁)
    obtain ⟨h00, h01, h10, h11, h02, h12, h20, h21⟩ : H₀ 0 0 = 1 ∧ H₀ 0 1 = 0 ∧ H₀ 1 0 = 0 ∧
        H₀ 1 1 = 1 ∧ H₀ 0 2 = B₀ 2 2 ∧ H₀ 1 2 = B₁ 2 2 ∧ H₀ 2 0 = A₀ 2 2 ∧ H₀ 2 1 = A₁ 2 2 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [H₀, Matrix.mul_apply, Fin.sum_univ_three,
        a00, a01, a10, a11, b00, b01, b10, b11, c00, c01, c10, c11, d00, d01, d10, d11,
        hA₀02, hA₀12, hA₁02, hA₁12, hB₀20, hB₀21, hB₁20, hB₁21]
    have hH22 : H₀ 2 2 = A₀ 2 2 * B₀ 2 2 + A₁ 2 2 * B₁ 2 2 := by
      have h := hDetSq hH₀S; rw [Matrix.det_fin_three, h00, h01, h10, h11, h02, h12, h20, h21] at h
      linear_combination h
    have hLin (Z : QutritMat) (hZ : Z ∈ S₀ * S₀) : Z 2 2 - A₀ 2 2 * Z 0 2 - A₁ 2 2 * Z 1 2 -
        B₀ 2 2 * Z 2 0 - B₁ 2 2 * Z 2 1 + A₀ 2 2 * B₀ 2 2 * Z 0 0 + A₀ 2 2 * B₁ 2 2 * Z 0 1 +
        A₁ 2 2 * B₀ 2 2 * Z 1 0 + A₁ 2 2 * B₁ 2 2 * Z 1 1 = 0 := by
      have h0 := hDetSq hZ; have hp := hDetSq ((S₀ * S₀).add_mem hH₀S hZ)
      have hm := hDetSq ((S₀ * S₀).add_mem ((S₀ * S₀).smul_mem (-1 : ℂ) hH₀S) hZ)
      rw [Matrix.det_fin_three] at h0 hp hm
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, h00, h01, h10, h11, h02, h12,
        h20, h21, hH22] at hp hm
      exact eq_zero_of_two_mul (by linear_combination hp + hm - 2 * h0)
    have e00 := hLin _ (Submodule.mul_mem_mul hB₀ hA₀)
    have e01 := hLin _ (Submodule.mul_mem_mul hB₀ hA₁)
    have e11 := hLin _ (Submodule.mul_mem_mul hB₁ hA₁)
    simp only [Matrix.mul_apply, Fin.sum_univ_three, a00, a01, a10, a11, b00, b01, b10, b11, c00,
      c01, c10, c11, d00, d01, d10, d11, hA₀02, hA₀12, hA₁02, hA₁12, hB₀20, hB₀21, hB₁20, hB₁21]
      at e00 e01 e11
    have hβ10 : A₁ 2 2 - B₀ 2 2 * A₁ 2 0 - B₁ 2 2 * A₁ 2 1 = 0 :=
      (mul_eq_zero.mp (show (B₀ 2 2 - A₀ 2 2 * B₀ 0 2 - A₁ 2 2 * B₀ 1 2) *
        (A₁ 2 2 - B₀ 2 2 * A₁ 2 0 - B₁ 2 2 * A₁ 2 1) = 0 by linear_combination e01)).resolve_left
        fun h0 => one_ne_zero (by linear_combination e00 -
          (A₀ 2 2 - B₀ 2 2 * A₀ 2 0 - B₁ 2 2 * A₀ 2 1) * h0)
    exact one_ne_zero (by linear_combination e11 -
      (B₁ 2 2 - A₀ 2 2 * B₁ 0 2 - A₁ 2 2 * B₁ 1 2) * hβ10)

private theorem compression_sq_finrank_and_unit (S : Submodule ℂ QutritMat)
    (hIrr : ∀ W : Submodule ℂ QutritVec, (∀ M ∈ S, ∀ v ∈ W, M *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (V₂ W₁ : Submodule ℂ QutritVec) (hV₂ : Module.finrank ℂ V₂ = 2)
    (hW₁ : Module.finrank ℂ W₁ = 1) (hComp : ∀ M ∈ S, ∀ v ∈ V₂, M *ᵥ v ∈ W₁) :
    Module.finrank ℂ S ≤ Module.finrank ℂ (S * S : Submodule ℂ QutritMat) ∧
      ∃ G ∈ S * S, IsUnit G := by
  have hDisj : V₂ ⊓ W₁ = ⊥ := by_contra fun hne => by
    have hWleV : W₁ ≤ V₂ := (Submodule.eq_of_le_of_finrank_eq (inf_le_right : V₂ ⊓ W₁ ≤ W₁)
      (by have := finrank_pos_of_ne_bot hne
          have := (Submodule.finrank_mono (inf_le_right : V₂ ⊓ W₁ ≤ W₁)).trans hW₁.le; omega)) ▸
      inf_le_left
    rcases hIrr V₂ (fun M hM v hv => hWleV (hComp M hM v hv)) with h | h <;>
      (rw [h] at hV₂; simp [finrank_bot, finrank_top] at hV₂)
  let bV := Module.finBasisOfFinrankEq ℂ V₂ hV₂; let bW := Module.finBasisOfFinrankEq ℂ W₁ hW₁
  obtain ⟨⟨R, Ri, hRRi, hRiR⟩, hReq⟩ :=
    isUnit_colMat_of_li_disjoint hDisj (bV 0).property (bV 1).property finBasis_pair_li
      (bW 0).property fun h => bW.ne_zero 0 (Subtype.ext h)
  change R = colMat (bV 0 : QutritVec) (bV 1 : QutritVec) (bW 0 : QutritVec) at hReq
  let cMap := lrMap Ri R; have hcMul (A B : QutritMat) : cMap (A * B) = cMap A * cMap B := by
    simp only [cMap, lrMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc R, hRRi, Matrix.one_mul]
  have hcInj : Function.Injective cMap := fun _ _ h => by
    have h1 := congrArg (fun M => R * M * Ri) h
    simp only [cMap, lrMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_assoc, hRRi,
      Matrix.mul_one] at h1; simpa [← Matrix.mul_assoc, hRRi] using h1
  let S₀ : Submodule ℂ QutritMat := S.map cMap
  have hS₀Sq : S₀ * S₀ = (S * S).map cMap := le_antisymm
    (Submodule.mul_le.mpr fun _ ⟨A, hA, hAeq⟩ _ ⟨B, hB, hBeq⟩ =>
      ⟨A * B, Submodule.mul_mem_mul hA hB, by rw [← hAeq, ← hBeq, hcMul]⟩)
    (fun _ ⟨X, hX, hXeq⟩ => hXeq ▸ Submodule.mul_induction_on hX (fun A hA B hB =>
      hcMul A B ▸ Submodule.mul_mem_mul ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩)
      fun _ _ hx hy => map_add cMap _ _ ▸ (S₀ * S₀).add_mem hx hy)
  have hS₀Irr : ∀ W : Submodule ℂ QutritVec,
      (∀ M ∈ S₀, ∀ v ∈ W, M *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤ := fun W hW => by
    have hinj := mulVecLin_inj_of_left_inv hRiR
    rcases hIrr (W.map R.mulVecLin) (fun M hM _ ⟨v, hv, hEq⟩ => hEq ▸ Submodule.mem_map.mpr
      ⟨cMap M *ᵥ v, hW _ (Submodule.mem_map.mpr ⟨M, hM, rfl⟩) v hv, by
        simp only [cMap, lrMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply,
          Matrix.mulVec_mulVec]
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hRRi, Matrix.one_mul]⟩) with hbot | htop
    · exact Or.inl ((Submodule.eq_bot_iff _).mpr fun v hv => hinj (by
        simpa using (Submodule.mem_bot (R := ℂ)).mp (hbot ▸ Submodule.mem_map.mpr ⟨v, hv, rfl⟩)))
    · refine Or.inr (eq_top_iff.mpr fun v _ => ?_)
      obtain ⟨w, hw, hEq⟩ := Submodule.mem_map.mp
        (htop ▸ Submodule.mem_top : R *ᵥ v ∈ W.map R.mulVecLin); rwa [← hinj hEq]
  have hBlock : ∀ M ∈ S₀, M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = 0 := by
    have hspW := span_eq_of_finrank_one hW₁ (bW 0).property fun h => bW.ne_zero 0 (Subtype.ext h)
    rintro _ ⟨A, hA, rfl⟩
    have hcol (k : Fin 2) : (cMap A *ᵥ Pi.single k.castSucc 1) 0 = 0 ∧
        (cMap A *ᵥ Pi.single k.castSucc 1) 1 = 0 := by
      have hRk : R *ᵥ Pi.single k.castSucc 1 = (bV k : QutritVec) := by
        rw [hReq, Matrix.mulVec_single_one]; fin_cases k <;> rfl
      obtain ⟨c, hc⟩ :=
        Submodule.mem_span_singleton.mp (hspW.symm ▸ hComp A hA _ (hRk ▸ (bV k).property))
      rw [show cMap A *ᵥ Pi.single k.castSucc 1 = c • Pi.single 2 1 by
        change (Ri * A * R) *ᵥ Pi.single k.castSucc 1 = _
        have hR2 : R *ᵥ Pi.single 2 1 = (bW 0 : QutritVec) := by
          rw [hReq, Matrix.mulVec_single_one]; rfl
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hc, ← hR2,
          Matrix.mulVec_smul, Matrix.mulVec_mulVec, hRiR, Matrix.one_mulVec]]; simp
    have h0 := hcol 0; have h1 := hcol 1
    simp only [Matrix.mulVec_single_one] at h0 h1; exact ⟨h0.1, h1.1, h0.2, h1.2⟩
  obtain ⟨hDim, G, hGS₀, hGunit⟩ := compression_std_sq_finrank_and_unit S₀ hS₀Irr hBlock
  have h1 := (Submodule.equivMapOfInjective cMap hcInj S).finrank_eq
  have h2 := (Submodule.equivMapOfInjective cMap hcInj (S * S)).finrank_eq
  obtain ⟨G₀, hG₀, rfl⟩ := Submodule.mem_map.mp (hS₀Sq ▸ hGS₀)
  refine ⟨by rw [h1, h2, ← hS₀Sq]; exact hDim, G₀, hG₀,
    isUnit_iff_det_ne_zero'.mpr fun h0 => isUnit_iff_det_ne_zero'.mp hGunit ?_⟩
  change (Ri * G₀ * R).det = 0; simp [Matrix.det_mul, h0]

private theorem finrank_le_pow_of_unit_mem_pow {S : Submodule ℂ QutritMat} {k m : ℕ}
    (hm : m ≠ 0) {X : QutritMat} (hX : X ∈ S ^ k) (hUnit : IsUnit X) :
    Module.finrank ℂ (S ^ m : Submodule ℂ QutritMat) ≤
      Module.finrank ℂ (S ^ (k + m) : Submodule ℂ QutritMat) :=
  (Submodule.equivMapOfInjective (LinearMap.mulLeft ℂ X)
    (fun _ _ h => hUnit.mul_right_injective (by simpa only [LinearMap.mulLeft_apply] using h))
    (S ^ m)).finrank_eq.le.trans <| Submodule.finrank_mono <| by
      rintro _ ⟨Y, hY, rfl⟩; rw [Submodule.pow_add S hm]; exact Submodule.mul_mem_mul hX hY

private theorem finrank_le_pow_of_sq_le_and_unit {S : Submodule ℂ QutritMat}
    (h2 : Module.finrank ℂ S ≤ Module.finrank ℂ (S * S : Submodule ℂ QutritMat))
    {G : QutritMat} (hG : G ∈ S * S) (hUnit : IsUnit G) {p : ℕ} (hp : 0 < p) :
    Module.finrank ℂ S ≤ Module.finrank ℂ (S ^ p : Submodule ℂ QutritMat) := by
  have hSq : S ^ 2 = S * S := by rw [Submodule.pow_succ, Submodule.pow_one]
  have hPow2 (m : ℕ) : (S ^ 2) ^ m = S ^ (2 * m) := Nat.rec (by simp) (fun m ih => by
    rw [Submodule.pow_succ, ih, show 2 * (m + 1) = 2 * m + 2 by omega,
      Submodule.pow_add S (by norm_num)]) m
  rcases Nat.even_or_odd p with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hstep := finrank_le_pow_of_unit_mem_pow (S := S) (k := 2 * m) (m := 2) (by norm_num)
      (hPow2 m ▸ Submodule.pow_mem_pow _ (hSq ▸ hG) m) (hUnit.pow m)
    rw [show 2 * m + 2 = (m + 1) + (m + 1) by omega, hSq] at hstep; exact h2.trans hstep
  · have hstep := finrank_le_pow_of_unit_mem_pow (S := S) (k := 2 * k) (m := 1) one_ne_zero
      (hPow2 k ▸ Submodule.pow_mem_pow _ (hSq ▸ hG) k) (hUnit.pow k)
    rwa [Submodule.pow_one] at hstep

/-- **Irreducible qutrit square-growth and invertible-square lemma.**
If `S ⊆ M_3(ℂ)` acts irreducibly on `ℂ³`, then `dim S ≤ dim (S * S)` and `S * S` contains an
invertible matrix. Source: arXiv:1708.00029, Thm. 4.1, lines 812--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem exists_isUnit_mem_sq_and_finrank_le_sq_of_irreducible_fin_three
    (S : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ))
    (hIrr : ∀ W : Submodule ℂ (Fin 3 → ℂ), (∀ M ∈ S, ∀ v ∈ W, M *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) :
    Module.finrank ℂ S ≤ Module.finrank ℂ (S * S : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ)) ∧
      ∃ G ∈ (S * S : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ)), IsUnit G := by
  by_cases hUnit : ∃ X ∈ S, IsUnit X
  · obtain ⟨X, hX, hXu⟩ := hUnit
    have hstep := finrank_le_pow_of_unit_mem_pow (S := S) (k := 1) (m := 1) one_ne_zero
      (by simpa using hX) hXu
    rw [Submodule.pow_one, show (1 : ℕ) + 1 = 2 from rfl, Submodule.pow_succ, Submodule.pow_one]
      at hstep
    exact ⟨hstep, X * X, Submodule.mul_mem_mul hX hX, hXu.mul hXu⟩
  · push Not at hUnit
    rcases allSingular_classification_fin_three S (fun M hM =>
      not_ne_iff.mp (isUnit_iff_det_ne_zero'.not.mp (hUnit M hM))) with
      ⟨x, hx0, hx⟩ | ⟨y, hy0, hy⟩ | ⟨V₂, W₁, hV₂, hW₁, hComp⟩ | ⟨P, Q, hP, hQ, hSk⟩
    · exact False.elim (hx0 (no_right_kernel_of_irreducible S hIrr x hx))
    · exact False.elim (hy0 (no_left_kernel_of_irreducible S hIrr y hy))
    · exact compression_sq_finrank_and_unit S hIrr V₂ W₁ hV₂ hW₁ hComp
    · have hTop : S * S = ⊤ := mul_self_eq_top_of_equiv_skew_fin_three hP hQ hSk
      exact ⟨by rw [hTop]; exact Submodule.finrank_mono le_top, 1, hTop ▸ Submodule.mem_top,
        isUnit_one⟩

/-- **Unconditional qutrit irreducible word-span inequality.**
If `S ⊆ M_3(ℂ)` acts irreducibly on `ℂ³`, then `dim S ≤ dim S^p` for every `p > 0`.
Source: arXiv:1708.00029, Thm. 4.1, lines 812--818;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem finrank_le_pow_of_irreducible_fin_three
    (S : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ))
    (hIrr : ∀ W : Submodule ℂ (Fin 3 → ℂ), (∀ M ∈ S, ∀ v ∈ W, M *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    {p : ℕ} (hp : 0 < p) :
    Module.finrank ℂ S ≤ Module.finrank ℂ (S ^ p : Submodule ℂ (Matrix (Fin 3) (Fin 3) ℂ)) :=
  let ⟨h2, _, hG, hGu⟩ := exists_isUnit_mem_sq_and_finrank_le_sq_of_irreducible_fin_three S hIrr
  finrank_le_pow_of_sq_le_and_unit h2 hG hGu hp

end Matrix
end QutritAllSingular

section QutritChannelAndMPS

/-! ## Qutrit channel Choi-rank inequality and unconditional Theorem 4.1 equivalence -/

private theorem wordSpan_eq_pow {ι : Type*} (K : ι → Matrix (Fin 3) (Fin 3) ℂ) (p : ℕ) :
    Kraus.wordSpan K p = (Kraus.wordSpan K 1) ^ p :=
  Nat.rec (by rw [Submodule.pow_zero, Kraus.wordSpan_zero, Submodule.one_eq_span])
    (fun _ ih => by rw [Kraus.wordSpan_succ, Submodule.pow_succ, ih]) p

namespace Channel

/-- **Unconditional qutrit irreducible Choi-rank inequality.**
Every irreducible CP endomorphism `F` of `M_3(ℂ)` satisfies `choiRank F ≤ choiRank (F ^ p)` for
`p > 0`. Source: arXiv:1708.00029, Thm. 4.1, lines 812--818; `dccsp17_root_kraus_rank_thm41.tex`. -/
theorem choiRank_le_pow_of_irreducible_fin_three {F : Module.End ℂ (Matrix (Fin 3) (Fin 3) ℂ)}
    (hF : IsCPMap F) (hIrr : IsIrreducibleMap F) {p : ℕ} (hp : 0 < p) :
    choiRank F ≤ choiRank (F ^ p) := by
  obtain ⟨K, hK⟩ := Channel.hasKrausCard_choiRank_of_cp hF
  have hMap : Kraus.mapLM K = F := LinearMap.ext fun X => (hK X).symm
  have hAct := Kraus.isIrreducibleAction_of_isIrreducibleFamily K
    (Kraus.isIrreducibleFamily_of_isIrreducibleMap_mapLM K (hMap.symm ▸ hIrr))
  calc choiRank F = choiRank (Kraus.mapLM K) := congrArg choiRank hMap.symm
    _ = Module.finrank ℂ (Kraus.wordSpan K 1) := choiRank_mapLM_eq_finrank_wordSpan_one K
    _ ≤ Module.finrank ℂ (Kraus.wordSpan K p) := by
        rw [wordSpan_eq_pow K p]
        exact Matrix.finrank_le_pow_of_irreducible_fin_three (Kraus.wordSpan K 1) (fun W hW =>
          hAct W fun i v hv => hW (K i)
            (by rw [Kraus.wordSpan_one]; exact Submodule.subset_span ⟨i, rfl⟩) v hv) hp
    _ = choiRank (F ^ p) := by
        rw [← Kraus.wordSpan_block_one, ← choiRank_mapLM_eq_finrank_wordSpan_one]
        exact (congrArg choiRank (Kraus.transferMap_block K p)).trans
          (congrArg (fun T => choiRank (T ^ p)) hMap)

/-- **Unconditional qutrit root Choi-rank inequality from an irreducible power.**
If `F` is CP on `M_3(ℂ)` and `F ^ p` is irreducible (`p > 0`), then `choiRank F ≤ choiRank (F ^ p)`.
Source: arXiv:1708.00029, Thm. 4.1, lines 812--818; `dccsp17_root_kraus_rank_thm41.tex`. -/
theorem choiRank_le_pow_of_irreducible_pow_fin_three {F : Module.End ℂ (Matrix (Fin 3) (Fin 3) ℂ)}
    (hF : IsCPMap F) {p : ℕ} (hp : 0 < p) (hIrrPow : IsIrreducibleMap (F ^ p)) :
    choiRank F ≤ choiRank (F ^ p) := by
  obtain ⟨K, hK⟩ := Channel.hasKrausCard_choiRank_of_cp hF
  have hMap : Kraus.mapLM K = F := LinearMap.ext fun X => (hK X).symm
  have hPow : Kraus.mapLM (Kraus.block K p) = F ^ p :=
    (Kraus.transferMap_block K p).trans (congrArg (· ^ p) hMap)
  exact choiRank_le_pow_of_irreducible_fin_three hF
    (hMap ▸ Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily K
      (MPSTensor.isIrreducibleFamily_of_block K p
        (Kraus.isIrreducibleFamily_of_isIrreducibleMap_mapLM _ (hPow.symm ▸ hIrrPow)))) hp

end Channel

namespace MPSTensor

/-- Every completely positive `p`-th root of an irreducible qutrit tensor's transfer map
gives a `p`-refinement unconditionally. Source: arXiv:1708.00029, Thm. 4.1, lines 812--818. -/
theorem isPRefinable_of_cp_root_of_irreducible_fin_three
    {d p : ℕ} (B : MPSTensor d 3) (hp : 0 < p) (hIrr : IsIrreducibleMap (Kraus.transferMap B))
    {F : Module.End ℂ (Matrix (Fin 3) (Fin 3) ℂ)} (hF : IsCPMap F)
    (hpow : Kraus.transferMap B = F ^ p) : IsPRefinable B p :=
  isPRefinable_of_cp_root_choiRank_le_transferMap B hp hF hpow
    (hpow ▸ Channel.choiRank_le_pow_of_irreducible_pow_fin_three hF hp (hpow ▸ hIrr))

/-- **Unconditional qutrit converse of Theorem 4.1 for irreducible transfer maps.**
Channel `p`-divisibility implies `p`-refinability for every irreducible qutrit tensor.
Source: arXiv:1708.00029, Thm. 4.1, lines 812--818; `dccsp17_root_kraus_rank_thm41.tex`. -/
theorem isPRefinable_of_isPDivisibleChannel_of_irreducible_fin_three
    {d p : ℕ} (B : MPSTensor d 3) (hp : 0 < p) (hIrr : IsIrreducibleMap (Kraus.transferMap B))
    (hDiv : IsPDivisibleChannel (Kraus.transferMap B) p) : IsPRefinable B p :=
  let ⟨_, hF, hpow⟩ := hDiv; isPRefinable_of_cp_root_of_irreducible_fin_three B hp hIrr hF.cp hpow

/-- **Single-block forward direction of Theorem 4.1 for periodic tensors.**
If a left-canonical periodic tensor `B` is `p`-refinable (`p > 0`), then its transfer map is a
`p`-divisible channel. Source: arXiv:1708.00029, Thm. 4.1, lines 715--818. -/
theorem isPDivisibleChannel_of_isPRefinable_of_isPeriodic
    {d D m p : ℕ} (B : MPSTensor d D) (hPer : IsPeriodic m B) (hp : 0 < p)
    (hRef : IsPRefinable B p) : IsPDivisibleChannel (Kraus.transferMap B) p := by classical
  let B₁ : MPSTensor d (∑ _ : Fin 1, D) := MPTensor.toTensorFromBlocks (fun _ : Fin 1 => (1 : ℂ))
    (fun _ : Fin 1 => B)
  obtain ⟨R', hR'LC, hR'pow⟩ := exists_isLeftCanonical_transferMap_eq_pow_of_isPRefinable
    (fun _ : Fin 1 => B) (fun _ : Fin 1 => (1 : ℂ)) (fun _ => by simp)
    (fun _ : Fin 1 => m) (fun _ => hPer) hp (by
      obtain ⟨A, W, hW, hcoeff⟩ := hRef
      refine ⟨A, W, hW, fun N τ => (hcoeff N τ).trans (Finset.sum_congr rfl fun σ _ => ?_)⟩
      congr 1; change mpv B σ = mpv B₁ σ
      rw [show mpv B₁ σ = ∑ _ : Fin 1, (1 : ℂ) ^ N * mpv B σ from
        mpv_toTensorFromBlocks_eq_sum _ _ σ]; simp)
  let V : Matrix (Fin (∑ _ : Fin 1, D)) (Fin D) ℂ := MPSTensor.blockInclusion (fun _ => D) 0
  have hVhV : (Vᴴ * V : Matrix (Fin D) (Fin D) ℂ) = 1 :=
    MPSTensor.blockInclusion_conjTranspose_mul_self _ _
  have hVVh : (V * Vᴴ : Matrix (Fin (∑ _ : Fin 1, D)) (Fin (∑ _ : Fin 1, D)) ℂ) = 1 :=
    (Matrix.mul_eq_one_comm_of_card_eq _ _ ℂ (A := Vᴴ) (B := V) (by simp)).mp hVhV
  have hConjT (T : MPSTensor d (∑ _ : Fin 1, D)) (X : Matrix (Fin D) (Fin D) ℂ) :
      Kraus.transferMap (fun i => Vᴴ * T i * V) X = Vᴴ * Kraus.transferMap T (V * X * Vᴴ) * V := by
    simp only [Kraus.transferMap_apply, Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  let R : MPSTensor d D := fun i => Vᴴ * R' i * V; have hRLC : IsLeftCanonical R := by
    unfold IsLeftCanonical Kraus.IsTP at hR'LC ⊢
    rw [show ∑ i, (R i)ᴴ * R i = Vᴴ * (∑ i, (R' i)ᴴ * R' i) * V by
      rw [Matrix.mul_sum, Matrix.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
      simp only [R, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc V Vᴴ, hVVh, Matrix.one_mul], hR'LC, Matrix.mul_one, hVhV]
  have hBeq : B = fun i => Vᴴ * B₁ i * V := funext fun i => by
    have hBi : B₁ i * V = V * B i := by simpa only [B₁, one_smul] using
      MPSTensor.toTensorFromBlocks_mul_blockInclusion (fun _ : Fin 1 => (1 : ℂ)) (fun _ => B) 0 i
    rw [Matrix.mul_assoc, hBi, ← Matrix.mul_assoc, hVhV, Matrix.one_mul]
  have hRConj (n : ℕ) (X : Matrix (Fin D) (Fin D) ℂ) :
      ((Kraus.transferMap R) ^ n) X = Vᴴ * (((Kraus.transferMap R') ^ n) (V * X * Vᴴ)) * V :=
    Nat.rec (by simp only [pow_zero, one_apply_eq_self, ← Matrix.mul_assoc]
                rw [hVhV, Matrix.one_mul, Matrix.mul_assoc, hVhV, Matrix.mul_one])
      (fun n ih => by
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, hConjT R']
        congr 3; simp only [← Matrix.mul_assoc]
        rw [hVVh, Matrix.one_mul, Matrix.mul_assoc, hVVh, Matrix.mul_one]) n
  exact ⟨Kraus.transferMap R, Kraus.isChannel_mapLM R hRLC, LinearMap.ext fun X => by
    conv_lhs => rw [hBeq]
    rw [hConjT B₁ X, hR'pow, hRConj p X]⟩

/-- **Unconditional qutrit Theorem 4.1 equivalence (periodic form).**
For every left-canonical periodic qutrit tensor `B` and `p > 0`, `𝔼_B` is `p`-divisible iff `B`
is `p`-refinable. Source: arXiv:1708.00029, Thm. 4.1, lines 715--818. -/
theorem isPDivisibleChannel_iff_isPRefinable_of_isPeriodic_fin_three
    {d m p : ℕ} (B : MPSTensor d 3) (hPer : IsPeriodic m B) (hp : 0 < p) :
    IsPDivisibleChannel (Kraus.transferMap B) p ↔ IsPRefinable B p :=
  ⟨isPRefinable_of_isPDivisibleChannel_of_irreducible_fin_three B hp
      (Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily B hPer.irreducible),
    isPDivisibleChannel_of_isPRefinable_of_isPeriodic B hPer hp⟩

/-- **Unconditional qutrit Theorem 4.1 equivalence (single-block irreducible form II).**
Every single-block irreducible-form-II qutrit tensor `B` satisfies
`IsPDivisibleChannel (Kraus.transferMap B) p ↔ IsPRefinable B p` unconditionally for `p > 0`.
Source: arXiv:1708.00029, Thm. 4.1, lines 715--818. -/
theorem isPDivisibleChannel_iff_isPRefinable_of_isIrreducibleFormIIBlock_fin_three
    {d p : ℕ} (B : MPSTensor d 3) (hB : IsIrreducibleFormIIBlock B) (hp : 0 < p) :
    IsPDivisibleChannel (Kraus.transferMap B) p ↔ IsPRefinable B p :=
  let ⟨_, hPer⟩ := hB.exists_isPeriodic
  isPDivisibleChannel_iff_isPRefinable_of_isPeriodic_fin_three B hPer hp

end MPSTensor
end QutritChannelAndMPS
