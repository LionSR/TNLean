/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.Fusion.RepS3SU24NIMRep
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionLocalOcneanuRigidity

/-!
# Exact single-orbit Ocneanu rigidity and varying-bond phase invariance for `Rep(S₃)`

Proves exact single-orbit rigidity (`exists_singleBlockLSymbolGaugeEquiv_repS3Canonical`),
local Ocneanu rigidity (`locallyRigidSingleBlockLSymbols_repS3`), and unconditional varying-bond
pointwise-normal exact-MPS phase invariance (`actionLMatrixGaugeEquiv_endpoints_repS3`,
`IsSameFusionMPOPointwiseExactMPSPhaseWithF.actionLMatrixGaugeEquiv_repS3`) for multiplicity-`2`
single-block `Rep(S₃)` (`m = ![1, 2, 1]`, the unique single-block `ℤ₁` phase with `π · s = 2 s`).

**Scope restriction (`Rep(S₃)` single-block phase and interior exact MPS ground lines):** Rigidity
here is proved for single-block `Rep(S₃)` (`m = ![1, 2, 1]`, fixed `repS3FSymbols`); arbitrary
higher-multiplicity fusion categories and beyond-MPS gapped paths remain open.
See `docs/paper-gaps/glm23_mpo_symmetric_mps_scope.tex`.

Source: GLM23, `arXiv:2203.12563v3`, §§3, 5, `sec:examples` (`Rep(S₃)`, lines 554–605, 1933–1941).
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

noncomputable section

open Filter Topology ManyBody MPOTensor MPSTensor MPTensor
open scoped BigOperators Matrix ComplexOrder MatrixOrder Kronecker

namespace MPSTensor.MPOSymmetry

/-! ### Exact rational `Rep(S₃)` `F`-symbols and canonical `L`-symbol -/
section RepS3Defs

private def repS3FSymbolNum (a b c e v f : Fin 3) : ℤ :=
  match a.val, b.val, c.val, e.val, v.val, f.val with
  | 1, 1, 1, 1, 0, 0 | 1, 1, 1, 1, 0, 1 | 1, 1, 1, 1, 2, 0 => 1
  | 1, 1, 1, 1, 0, 2 | 1, 1, 1, 1, 2, 1 | 1, 1, 1, 1, 2, 2 => -1
  | 1, 1, 1, 1, 1, 1 => 0
  | 1, 1, 1, 2, 1, 1 | 1, 1, 2, 0, 2, 1 | 1, 1, 2, 1, 1, 1 | 1, 1, 2, 2, 0, 1
  | 1, 2, 1, 0, 1, 1 | 1, 2, 1, 2, 1, 1 | 2, 1, 1, 1, 1, 1 => -2
  | _, _, _, _, _, _ => 2

/-- Exact rational `Rep(S₃)` fusion `F`-symbols on `repS3Fusion` (`0 = 1`, `1 = π`, `2 = ψ`),
with `F^{π,π,π}_π` in `½ℤ` and all other allowed entries in `{±1}`.
Source: GLM23, `arXiv:2203.12563v3`, §`sec:examples` (`Rep(S₃)`, lines 1933–1941). -/
def repS3FSymbols : FusionFSymbols repS3Fusion :=
  fun a b c e q t ↦ (repS3FSymbolNum a b c e q.1 t.1 : ℂ) / 2

private def repS3CanInt (a b : Fin 3) (i j : ℕ) (c : Fin 3) (k : ℕ) : ℤ :=
  match a.val, b.val, c.val, i, j, k with
  | 0, 0, 0, 0, 0, 0 | 0, 1, 1, 0, 0, 0 | 0, 1, 1, 0, 1, 1 | 0, 2, 2, 0, 0, 0
  | 1, 0, 1, 0, 0, 0 | 1, 0, 1, 1, 0, 1 | 2, 0, 2, 0, 0, 0 | 2, 2, 0, 0, 0, 0
  | 2, 1, 1, 0, 0, 0 | 1, 2, 1, 0, 0, 0 | 1, 1, 0, 0, 1, 0 | 1, 1, 0, 1, 0, 0
  | 1, 1, 2, 0, 1, 0 | 1, 1, 1, 1, 1, 0 | 1, 1, 1, 0, 0, 1 => 1
  | 2, 1, 1, 0, 1, 1 | 1, 2, 1, 1, 0, 1 | 1, 1, 2, 1, 0, 0 => -1
  | _, _, _, _, _, _ => 0

private def repS3CanInv2Int (a b c : Fin 3) (k i j : ℕ) : ℤ :=
  match a.val, b.val, c.val, k, i, j with
  | 1, 1, 0, 0, 0, 1 | 1, 1, 0, 0, 1, 0 | 1, 1, 2, 0, 0, 1 => 1
  | 1, 1, 2, 0, 1, 0 => -1
  | 1, 1, 1, 0, 1, 1 | 1, 1, 1, 1, 0, 0 => 2
  | _, _, _, _, _, _ => 2 * repS3CanInt a b i j c k

/-- Canonical `{-1, 0, 1}`-valued single-block action `L`-symbol for the unique single-block
`Rep(S₃)` action (`m = ![1, 2, 1]`, `ℤ₁` phase with `π · s = 2 s`).
Source: GLM23, `arXiv:2203.12563v3`, §`sec:examples` (`Rep(S₃)`, lines 1939–1940). -/
def repS3CanonicalLSymbol : SingleBlockLSymbols repS3Fusion ![1, 2, 1] :=
  fun a b p q ↦ (repS3CanInt a b p.2.1.val p.2.2.val q.1 q.2.1.val : ℂ)

private abbrev repS3M (a : Fin 3) : ℕ := (![1, 2, 1] : Fin 3 → ℕ) a
private def repS3FusionB (a b c : Fin 3) : Bool := 0 < repS3Fusion a b c
private def repS3LMCheckInt (a b : Fin 3) (i₁ j₁ i₂ j₂ : Fin 2) : ℤ :=
  let t (v : Fin 3) (k : Fin 2) : ℤ := if decide (k.val < repS3M v) && repS3FusionB a b v then
    repS3CanInt a b i₁.val j₁.val v k.val * repS3CanInv2Int a b v k.val i₂.val j₂.val else 0
  (t 0 0 + t 0 1) + (t 1 0 + t 1 1) + (t 2 0 + t 2 1)
private def repS3MLCheckInt (a b c₁ c₂ : Fin 3) (k₁ k₂ : Fin 2) : ℤ :=
  let t (i j : Fin 2) : ℤ := if decide (i.val < repS3M a) && decide (j.val < repS3M b) then
    repS3CanInv2Int a b c₁ k₁.val i.val j.val * repS3CanInt a b i.val j.val c₂ k₂.val else 0
  (t 0 0 + t 0 1) + (t 1 0 + t 1 1)
private def repS3PentLHSInt (a b c e f : Fin 3) (i j k l' : Fin 2) : ℤ :=
  let t (v : Fin 3) (n : Fin 2) : ℤ :=
    if decide (n.val < repS3M v) && (repS3FusionB a b v && repS3FusionB v c e) then
      repS3CanInt a b i.val j.val v n.val * repS3CanInt v c n.val k.val e l'.val *
        repS3FSymbolNum a b c e v f else 0
  (t 0 0 + t 0 1) + (t 1 0 + t 1 1) + (t 2 0 + t 2 1)
private def repS3PentRHSInt (a b c e f : Fin 3) (i j k l' : Fin 2) : ℤ :=
  let t (l : Fin 2) : ℤ := if decide (l.val < repS3M f) then
    repS3CanInt b c j.val k.val f l.val * repS3CanInt a f i.val l.val e l'.val else 0
  2 * (t 0 + t 1)
private theorem repS3LMCheckInt_spec :
    ∀ (a b : Fin 3) (i₁ j₁ i₂ j₂ : Fin 2), i₁.val < repS3M a → j₁.val < repS3M b →
      i₂.val < repS3M a → j₂.val < repS3M b →
      repS3LMCheckInt a b i₁ j₁ i₂ j₂ = if i₁ = i₂ ∧ j₁ = j₂ then 2 else 0 := by decide
private theorem repS3MLCheckInt_spec :
    ∀ (a b c₁ c₂ : Fin 3) (k₁ k₂ : Fin 2), k₁.val < repS3M c₁ → k₂.val < repS3M c₂ →
      repS3FusionB a b c₁ = true → repS3FusionB a b c₂ = true →
      repS3MLCheckInt a b c₁ c₂ k₁ k₂ = if c₁ = c₂ ∧ k₁ = k₂ then 2 else 0 := by decide
private def repS3PentAllOk : Bool :=
  (List.finRange 3).all fun a ↦ (List.finRange 3).all fun b ↦ (List.finRange 3).all fun c ↦
  (List.finRange 3).all fun e ↦ (List.finRange 3).all fun f ↦
    !(repS3FusionB b c f && repS3FusionB a f e) ||
    (List.finRange 2).all fun i ↦ !decide (i.val < repS3M a) ||
    (List.finRange 2).all fun j ↦ !decide (j.val < repS3M b) ||
    (List.finRange 2).all fun k ↦ !decide (k.val < repS3M c) ||
    (List.finRange 2).all fun l' ↦ !decide (l'.val < repS3M e) ||
      decide (repS3PentLHSInt a b c e f i j k l' = repS3PentRHSInt a b c e f i j k l')
private theorem repS3PentInt_spec (a b c e f : Fin 3) (i j k l' : Fin 2)
    (hi : i.val < repS3M a) (hj : j.val < repS3M b) (hk : k.val < repS3M c)
    (hl' : l'.val < repS3M e) (hbc : repS3FusionB b c f = true)
    (haf : repS3FusionB a f e = true) :
    repS3PentLHSInt a b c e f i j k l' = repS3PentRHSInt a b c e f i j k l' := by
  have h : repS3PentAllOk = true := by decide
  simp only [repS3PentAllOk, List.all_eq_true, List.mem_finRange, forall_true_left,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at h
  exact ((((((h a b c e f).resolve_left (by simp [hbc, haf]) i).resolve_left (not_not.mpr hi)
    j).resolve_left (not_not.mpr hj) k).resolve_left (not_not.mpr hk) l').resolve_left
    (not_not.mpr hl'))
private theorem repS3M_le_two : ∀ a : Fin 3, repS3M a ≤ 2 := by decide
private theorem repS3M_pos : ∀ a : Fin 3, 0 < repS3M a := by decide
private theorem fin3_eq : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
private theorem fin2_eq : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
private theorem repS3Fusion_le_one (a b c : Fin 3) : repS3Fusion a b c ≤ 1 := by
  have h : ((List.finRange 3).all fun a ↦ (List.finRange 3).all fun b ↦
      (List.finRange 3).all fun c ↦ decide (repS3Fusion a b c ≤ 1)) = true := by decide
  simp only [List.all_eq_true, List.mem_finRange, forall_true_left, decide_eq_true_eq] at h
  exact h a b c
private theorem sum_fin_mult {α : Type*} [AddCommMonoid α] (a : Fin 3) (g : ℕ → α) :
    (∑ k : Fin (repS3M a), g k.val) = g 0 + if 1 < repS3M a then g 1 else 0 := by
  rcases fin3_eq a with rfl | rfl | rfl <;>
    first | (change (∑ k : Fin 1, g k.val) = _; simp [repS3M])
          | (change (∑ k : Fin 2, g k.val) = _; simp [repS3M, Fin.sum_univ_two])
private theorem sum_fin_fusion_pos {α : Type*} [AddCommMonoid α] (a b c : Fin 3)
    (h : 0 < repS3Fusion a b c) (g : Fin (repS3Fusion a b c) → α) :
    (∑ μ : Fin (repS3Fusion a b c), g μ) = g ⟨0, h⟩ :=
  Finset.sum_eq_single (⟨0, h⟩ : Fin (repS3Fusion a b c))
    (fun μ _ hμ ↦ (hμ (by ext; have := repS3Fusion_le_one a b c; have := μ.isLt; omega)).elim)
    (fun hm ↦ (hm (Finset.mem_univ _)).elim)
private theorem sum_fin_fusion_const {α : Type*} [AddCommMonoid α] (a b c : Fin 3) (x : α) :
    (∑ _μ : Fin (repS3Fusion a b c), x) = if repS3FusionB a b c then x else 0 := by
  by_cases h : 0 < repS3Fusion a b c
  · rw [sum_fin_fusion_pos a b c h]; simp [repS3FusionB, h]
  · simp only [repS3FusionB, h, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact Finset.sum_eq_zero fun μ _ ↦ (h (Nat.lt_of_le_of_lt (Nat.zero_le _) μ.isLt)).elim
private theorem fusionB_of_fin {a b c : Fin 3} (μ : Fin (repS3Fusion a b c)) :
    repS3FusionB a b c = true := by
  simp [repS3FusionB, Nat.lt_of_le_of_lt (Nat.zero_le _) μ.isLt]
private abbrev toFin2 {a : Fin 3} (i : Fin (repS3M a)) : Fin 2 :=
  ⟨i.val, lt_of_lt_of_le i.isLt (repS3M_le_two a)⟩
private theorem sum_fin_mult_int_bool2 (a : Fin 3) (P Q : Bool) (g : ℕ → ℤ) :
    (∑ k : Fin (repS3M a), if P then (if Q then (g k.val : ℂ) else 0) else 0) =
      ((if decide ((0 : Fin 2).val < repS3M a) && (P && Q) then g 0 else 0 : ℤ) +
       (if decide ((1 : Fin 2).val < repS3M a) && (P && Q) then g 1 else 0 : ℤ) : ℂ) := by
  rw [sum_fin_mult a (fun kv ↦ if P then (if Q then (g kv : ℂ) else 0) else 0)]
  have h0 := repS3M_pos a; by_cases h1 : 1 < repS3M a <;> cases P <;> cases Q <;> simp [h0, h1]
private theorem sum_fin_mult_int_double (a b : Fin 3) (g : ℕ → ℕ → ℤ) :
    (∑ i : Fin (repS3M a), ∑ j : Fin (repS3M b), (g i.val j.val : ℂ)) =
      let t (iv jv : Fin 2) : ℤ := if decide (iv.val < repS3M a) && decide (jv.val < repS3M b)
        then g iv.val jv.val else 0
      (((t 0 0 + t 0 1) + (t 1 0 + t 1 1) : ℤ) : ℂ) := by
  simp_rw [fun iv ↦ sum_fin_mult b (fun jv ↦ (g iv jv : ℂ))]
  rw [sum_fin_mult a (fun iv ↦ (g iv 0 : ℂ) + if 1 < repS3M b then (g iv 1 : ℂ) else 0)]
  have ha0 := repS3M_pos a; have hb0 := repS3M_pos b
  by_cases ha1 : 1 < repS3M a <;> by_cases hb1 : 1 < repS3M b <;> simp [ha0, hb0, ha1, hb1]
private theorem div_two_ite_eq {P Q : Prop} [Decidable P] [Decidable Q] (hPQ : P ↔ Q) :
    ((if P then (2 : ℤ) else 0 : ℤ) : ℂ) / 2 = if Q then 1 else 0 := by
  by_cases h : P <;> [simp [h, hPQ.mp h]; simp [h, mt hPQ.mpr h]]

/-- `repS3CanonicalLSymbol` is invertible on every two-operator block `(a, b)`. -/
theorem isInvertibleSingleBlockLSymbol_repS3Canonical :
    IsInvertibleSingleBlockLSymbol repS3CanonicalLSymbol := by
  intro a b
  let M : Matrix
      (FusionActionMultiplicity repS3Fusion (fun c (_ _ : Fin 1) ↦ repS3M c) a b 0 0)
      (SequentialActionMultiplicity (fun c (_ _ : Fin 1) ↦ repS3M c) a b 0 0) ℂ :=
    fun q p ↦ (repS3CanInv2Int a b q.1 q.2.1.val p.2.1.val p.2.2.val : ℂ) / 2
  refine ⟨M, ?_, ?_⟩
  · ext ⟨z₁, i₁, j₁⟩ ⟨z₂, i₂, j₂⟩
    obtain rfl : z₁ = 0 := Fin.eq_zero z₁; obtain rfl : z₂ = 0 := Fin.eq_zero z₂
    let g (v : Fin 3) (kv : ℕ) :=
      repS3CanInt a b i₁.val j₁.val v kv * repS3CanInv2Int a b v kv i₂.val j₂.val
    rw [Matrix.mul_apply, Fintype.sum_sigma, Matrix.one_apply]
    simp only [Fintype.sum_prod_type, repS3CanonicalLSymbol, M, ← mul_div_assoc,
      ← Finset.sum_div, ← Int.cast_mul, sum_fin_fusion_const]
    have h1 (v : Fin 3) := by
      simpa only [Bool.and_true, ite_true] using sum_fin_mult_int_bool2 v (repS3FusionB a b v)
        true (g v)
    rw [Fin.sum_univ_three, h1 0, h1 1, h1 2]; simp only [← Int.cast_add]
    change (repS3LMCheckInt a b (toFin2 i₁) (toFin2 j₁) (toFin2 i₂) (toFin2 j₂) : ℂ) / 2 = _
    rw [repS3LMCheckInt_spec a b (toFin2 i₁) (toFin2 j₁) (toFin2 i₂) (toFin2 j₂)
      i₁.isLt j₁.isLt i₂.isLt j₂.isLt]
    exact div_two_ite_eq (by
      simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and, Prod.mk.injEq, Fin.ext_iff])
  · ext ⟨c₁, k₁, μ₁⟩ ⟨c₂, k₂, μ₂⟩
    rw [Matrix.mul_apply, Fintype.sum_sigma, Matrix.one_apply]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_one, repS3CanonicalLSymbol, M,
      div_mul_eq_mul_div, ← Finset.sum_div, ← Int.cast_mul]
    rw [sum_fin_mult_int_double a b (fun iv jv ↦
      repS3CanInv2Int a b c₁ k₁.val iv jv * repS3CanInt a b iv jv c₂ k₂.val)]
    change (repS3MLCheckInt a b c₁ c₂ (toFin2 k₁) (toFin2 k₂) : ℂ) / 2 = _
    rw [repS3MLCheckInt_spec a b c₁ c₂ (toFin2 k₁) (toFin2 k₂) k₁.isLt k₂.isLt
      (fusionB_of_fin μ₁) (fusionB_of_fin μ₂)]
    refine div_two_ite_eq ⟨?_, fun h ↦ by cases h; exact ⟨rfl, rfl⟩⟩
    rintro ⟨rfl, hfk⟩; obtain rfl : k₁ = k₂ := Fin.ext (congrArg (fun x : Fin 2 ↦ x.val) hfk)
    obtain rfl : μ₁ = μ₂ := by
      ext; have := repS3Fusion_le_one a b c₁; have := μ₁.isLt; have := μ₂.isLt; omega
    rfl

/-- `repS3CanonicalLSymbol` solves `SingleBlockCoupledPentagon repS3FSymbols`. -/
theorem singleBlockCoupledPentagon_repS3Canonical :
    SingleBlockCoupledPentagon repS3FSymbols repS3CanonicalLSymbol := by
  intro a b c e f i j k l' μ ν
  let g (v : Fin 3) (nv : ℕ) :=
    repS3CanInt a b i.val j.val v nv * repS3CanInt v c nv k.val e l'.val *
      repS3FSymbolNum a b c e v f
  have hLHS : (∑ v : Fin 3, ∑ n : Fin (repS3M v), ∑ η : Fin (repS3Fusion a b v),
      ∑ χ' : Fin (repS3Fusion v c e), repS3CanonicalLSymbol a b ⟨0, i, j⟩ ⟨v, n, η⟩ *
        repS3CanonicalLSymbol v c ⟨0, n, k⟩ ⟨e, l', χ'⟩ *
        repS3FSymbols a b c e ⟨v, η, χ'⟩ ⟨f, μ, ν⟩) =
      (repS3PentLHSInt a b c e f (toFin2 i) (toFin2 j) (toFin2 k) (toFin2 l') : ℂ) / 2 := by
    simp only [repS3CanonicalLSymbol, repS3FSymbols, ← mul_div_assoc, ← Finset.sum_div,
      ← Int.cast_mul, sum_fin_fusion_const]
    congr 1; rw [Fin.sum_univ_three,
      sum_fin_mult_int_bool2 0 (repS3FusionB a b 0) (repS3FusionB 0 c e) (g 0),
      sum_fin_mult_int_bool2 1 (repS3FusionB a b 1) (repS3FusionB 1 c e) (g 1),
      sum_fin_mult_int_bool2 2 (repS3FusionB a b 2) (repS3FusionB 2 c e) (g 2)]
    simp only [repS3PentLHSInt, Int.cast_add]; rfl
  rw [hLHS, repS3PentInt_spec a b c e f (toFin2 i) (toFin2 j) (toFin2 k) (toFin2 l')
    i.isLt j.isLt k.isLt l'.isLt (fusionB_of_fin μ) (fusionB_of_fin ν)]
  simp only [repS3CanonicalLSymbol, repS3PentRHSInt, Int.cast_mul, Int.cast_ofNat, Int.cast_add]
  rw [mul_div_cancel_left₀ _ two_ne_zero, sum_fin_mult f (fun lv ↦
    (repS3CanInt b c j.val k.val f lv : ℂ) * (repS3CanInt a f i.val lv e l'.val : ℂ))]
  have h0 := repS3M_pos f; by_cases h1 : 1 < repS3M f <;> simp [h0, h1]

/-- `repS3CanonicalLSymbol` belongs to `SingleBlockCoupledPentagonLocus repS3FSymbols`. -/
theorem repS3CanonicalLSymbol_mem_coupledPentagonLocus :
    repS3CanonicalLSymbol ∈ SingleBlockCoupledPentagonLocus repS3FSymbols :=
  ⟨isInvertibleSingleBlockLSymbol_repS3Canonical, singleBlockCoupledPentagon_repS3Canonical⟩

end RepS3Defs

/-! ### Exact single-orbit rigidity for multiplicity-`2` `Rep(S₃)` -/

section RepS3SingleOrbit

private def i0 : Fin (repS3M 0) := ⟨0, by decide⟩
private def i2 : Fin (repS3M 2) := ⟨0, by decide⟩
private def i1 (x : Fin 2) : Fin (repS3M 1) := ⟨x.val, x.isLt⟩
private abbrev f0 (a b c : Fin 3) (h : 0 < repS3Fusion a b c := by exact Nat.one_pos) :
    Fin (repS3Fusion a b c) := ⟨0, h⟩
private abbrev gM {n : ℕ} (g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ := g.val
private abbrev gI {n : ℕ} (g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ := (g⁻¹ : GL (Fin n) ℂ).val
private def sgn2 (i : Fin 2) : ℂ := if i = 0 then 1 else -1
private theorem sgn2_zero : sgn2 0 = 1 := rfl
private theorem sgn2_one : sgn2 1 = -1 := rfl
private theorem sgn2_ne_zero (x : Fin 2) : sgn2 x ≠ 0 := by
  rcases fin2_eq x with rfl | rfl <;> norm_num [sgn2]
private def diagPM : Matrix (Fin 2) (Fin 2) ℂ := fun i j ↦ if i = j then sgn2 i else 0
private theorem diagPM_transpose : diagPMᵀ = diagPM := by
  ext i j; rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;> simp [diagPM]
private theorem sum_mul_diagPM (f : Fin 2 → ℂ) (j : Fin 2) :
    (∑ l : Fin 2, f l * diagPM l j) = f j * sgn2 j := by
  rcases fin2_eq j with rfl | rfl <;> simp [diagPM, sgn2]
private theorem sum_diagPM_mul (j : Fin 2) (f : Fin 2 → ℂ) :
    (∑ l : Fin 2, diagPM j l * f l) = sgn2 j * f j := by
  rcases fin2_eq j with rfl | rfl <;> simp [diagPM, sgn2]
private theorem diagPM_mul_apply (A : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    (diagPM * A) i j = sgn2 i * A i j := sum_diagPM_mul i (fun l ↦ A l j)
private theorem mul_diagPM_apply (A : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    (A * diagPM) i j = A i j * sgn2 j := sum_mul_diagPM (fun l ↦ A i l) j
private theorem eq_i0 (x : Fin (repS3M 0)) : x = i0 := Fin.ext (Nat.lt_one_iff.mp x.isLt)
private theorem eq_i2 (x : Fin (repS3M 2)) : x = i2 := Fin.ext (Nat.lt_one_iff.mp x.isLt)
private theorem sum_m0 {α : Type*} [AddCommMonoid α] (g : Fin (repS3M 0) → α) :
    (∑ x : Fin (repS3M 0), g x) = g i0 :=
  Finset.sum_eq_single i0 (fun x _ h ↦ (h (eq_i0 x)).elim) (fun h ↦ (h (Finset.mem_univ _)).elim)
private theorem sum_m2 {α : Type*} [AddCommMonoid α] (g : Fin (repS3M 2) → α) :
    (∑ x : Fin (repS3M 2), g x) = g i2 :=
  Finset.sum_eq_single i2 (fun x _ h ↦ (h (eq_i2 x)).elim) (fun h ↦ (h (Finset.mem_univ _)).elim)
private theorem repS3Fusion_zero_left_zero (c v : Fin 3) (h : v ≠ c) : repS3Fusion 0 c v = 0 := by
  rcases fin3_eq c with rfl | rfl | rfl <;> rcases fin3_eq v with rfl | rfl | rfl <;>
    first | exact (h rfl).elim | decide
private theorem repS3Fusion_zero_right_zero (a v : Fin 3) (h : v ≠ a) : repS3Fusion a 0 v = 0 := by
  rcases fin3_eq a with rfl | rfl | rfl <;> rcases fin3_eq v with rfl | rfl | rfl <;>
    first | exact (h rfl).elim | decide
private theorem repS3Fusion_two_two_zero (v : Fin 3) (h : v ≠ 0) : repS3Fusion 2 2 v = 0 := by
  rcases fin3_eq v with rfl | rfl | rfl <;> first | exact (h rfl).elim | decide
private theorem repS3_fusion_eq_of_zero {a b c c₀ : Fin 3}
    (huniq : ∀ v : Fin 3, v ≠ c₀ → repS3Fusion a b v = 0) (μ : Fin (repS3Fusion a b c)) : c = c₀ :=
  by_contra fun hne ↦ Nat.not_lt_zero μ.val (lt_of_lt_of_eq μ.isLt (huniq c hne))
private theorem repS3_fusion_fin_eq {a b c : Fin 3} (h : 0 < repS3Fusion a b c)
    (μ : Fin (repS3Fusion a b c)) : μ = ⟨0, h⟩ :=
  Fin.ext (by have := repS3Fusion_le_one a b c; have := μ.isLt; omega)
private def repS3P (L : SingleBlockLSymbols repS3Fusion ![1, 2, 1]) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun j n ↦ L 2 1 ⟨0, i2, i1 j⟩ ⟨1, i1 n, f0 2 1 1⟩
private def repS3Q (L : SingleBlockLSymbols repS3Fusion ![1, 2, 1]) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i n ↦ L 1 2 ⟨0, i1 i, i2⟩ ⟨1, i1 n, f0 1 2 1⟩
private def repS3B0 (L : SingleBlockLSymbols repS3Fusion ![1, 2, 1]) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j ↦ L 1 1 ⟨0, i1 i, i1 j⟩ ⟨0, i0, f0 1 1 0⟩
private def repS3B2 (L : SingleBlockLSymbols repS3Fusion ![1, 2, 1]) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j ↦ L 1 1 ⟨0, i1 i, i1 j⟩ ⟨2, i2, f0 1 1 2⟩
private def repS3T (L : SingleBlockLSymbols repS3Fusion ![1, 2, 1]) (l : Fin 2) :
    Matrix (Fin 2) (Fin 2) ℂ := fun i j ↦ L 1 1 ⟨0, i1 i, i1 j⟩ ⟨1, i1 l, f0 1 1 1⟩
private def scalarGL' {n : ℕ} (w : ℂ) (hw : w ≠ 0) : GL (Fin n) ℂ :=
  ⟨w • 1, w⁻¹ • 1, by simp [hw], by simp [hw]⟩
private def diag2GL (d₀ d₁ : ℂ) (hd₀ : d₀ ≠ 0) (hd₁ : d₁ ≠ 0) : GL (Fin 2) ℂ :=
  ⟨Matrix.diagonal ![d₀, d₁], Matrix.diagonal ![d₀⁻¹, d₁⁻¹],
    by ext i j; rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
        simp [Matrix.mul_apply, hd₀, hd₁],
    by ext i j; rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
        simp [Matrix.mul_apply, hd₀, hd₁]⟩
private def mkRepS3Gauge (g0 : GL (Fin 1) ℂ) (g1 : GL (Fin 2) ℂ) (g2 : GL (Fin 1) ℂ) :
    ∀ a : Fin 3, GL (Fin (repS3M a)) ℂ | 0 => g0 | 1 => g1 | 2 => g2
private theorem repS3_pent_at {L : SingleBlockLSymbols repS3Fusion ![1, 2, 1]}
    (hPent : SingleBlockCoupledPentagon repS3FSymbols L) (a b c e f v : Fin 3)
    (i : Fin (repS3M a)) (j : Fin (repS3M b)) (k : Fin (repS3M c)) (l' : Fin (repS3M e))
    (s : ℤ) (hF : repS3FSymbolNum a b c e v f = 2 * s := by decide)
    (hbc : 0 < repS3Fusion b c f := by decide) (haf : 0 < repS3Fusion a f e := by decide)
    (hab : 0 < repS3Fusion a b v := by decide) (hvc : 0 < repS3Fusion v c e := by decide)
    (huniq : ∀ v' : Fin 3, v' ≠ v →
      repS3Fusion a b v' = 0 ∨ repS3Fusion v' c e = 0 := by decide) :
    (∑ n : Fin (repS3M v), L a b ⟨0, i, j⟩ ⟨v, n, ⟨0, hab⟩⟩ *
        L v c ⟨0, n, k⟩ ⟨e, l', ⟨0, hvc⟩⟩) * (s : ℂ) =
    ∑ l : Fin (repS3M f), L b c ⟨0, j, k⟩ ⟨f, l, ⟨0, hbc⟩⟩ *
      L a f ⟨0, i, l⟩ ⟨e, l', ⟨0, haf⟩⟩ := by
  have h := hPent a b c e f i j k l' ⟨0, hbc⟩ ⟨0, haf⟩
  rw [Finset.sum_eq_single v] at h
  · have hF' : (repS3FSymbolNum a b c e v f : ℂ) / 2 = (s : ℂ) := by rw [hF]; push_cast; ring
    rw [← h, ← hF', Finset.sum_mul]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [sum_fin_fusion_pos a b v hab, sum_fin_fusion_pos v c e hvc]; rfl
  · intro v' _ hv'; refine Finset.sum_eq_zero fun _ _ ↦ ?_
    rcases huniq v' hv' with h0 | h0
    · exact Finset.sum_eq_zero fun η _ ↦ by rw [h0] at η; exact Fin.elim0 η
    · exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun χ' _ ↦ by
        rw [h0] at χ'; exact Fin.elim0 χ'
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private theorem repS3_single_channel_inv {L : SingleBlockLSymbols repS3Fusion ![1, 2, 1]}
    (hInv : IsInvertibleSingleBlockLSymbol L) (a b c : Fin 3) (hc : 0 < repS3Fusion a b c)
    (huniq : ∀ v : Fin 3, v ≠ c → repS3Fusion a b v = 0) :
    ∃ M : Matrix (Fin (repS3M c)) (Fin (repS3M a) × Fin (repS3M b)) ℂ, ∀ p₁ p₂,
      (∑ l : Fin (repS3M c), L a b ⟨0, p₁.1, p₁.2⟩ ⟨c, l, ⟨0, hc⟩⟩ * M l p₂) =
        if p₁ = p₂ then 1 else 0 := by
  obtain ⟨Minv, hLM, _⟩ := hInv a b
  refine ⟨fun l p ↦ Minv ⟨c, l, ⟨0, hc⟩⟩ ⟨0, p.1, p.2⟩, fun p₁ p₂ ↦ ?_⟩
  have h := congrFun (congrFun hLM ⟨0, p₁.1, p₁.2⟩) ⟨0, p₂.1, p₂.2⟩
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single c] at h
  · rw [Fintype.sum_prod_type] at h; simp_rw [sum_fin_fusion_pos a b c hc] at h
    rw [h, Matrix.one_apply]; by_cases hp : p₁ = p₂
    · subst hp; simp
    · simp [hp, show (⟨0, p₁.1, p₁.2⟩ : SequentialActionMultiplicity
        (fun d (_ _ : Fin 1) ↦ repS3M d) a b 0 0) ≠ ⟨0, p₂.1, p₂.2⟩ from
          fun h' ↦ hp (by cases p₁; cases p₂; simpa using h')]
  · exact fun v _ hv ↦ by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun μ _ ↦ by
        rw [huniq v hv] at μ; exact Fin.elim0 μ
  · exact fun hm ↦ (hm (Finset.mem_univ _)).elim

private theorem repS3_unit_blocks_scalar {L : SingleBlockLSymbols repS3Fusion ![1, 2, 1]}
    (hL : L ∈ SingleBlockCoupledPentagonLocus repS3FSymbols) :
    let c₀₀ : ℂ := L 0 0 ⟨0, i0, i0⟩ ⟨0, i0, f0 0 0 0⟩
    c₀₀ ≠ 0 ∧
    (∀ (c : Fin 3) (k l' : Fin (repS3M c)) (μ : Fin (repS3Fusion 0 c c)),
      L 0 c ⟨0, i0, k⟩ ⟨c, l', μ⟩ = if k = l' then c₀₀ else 0) ∧
    (∀ (a : Fin 3) (i l' : Fin (repS3M a)) (μ : Fin (repS3Fusion a 0 a)),
      L a 0 ⟨0, i, i0⟩ ⟨a, l', μ⟩ = if i = l' then c₀₀ else 0) := by
  intro c₀₀
  have hIdem {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℂ)
      (hUV : ∀ x y, (∑ l, U x l * V l y) = if x = y then 1 else 0)
      (hUU : ∀ x y, (∑ l, U x l * U l y) = c₀₀ * U x y) (x y : Fin n) :
      U x y = if x = y then c₀₀ else 0 := by
    have h1 : U * V = 1 := by ext i j; simpa [Matrix.mul_apply, Matrix.one_apply] using hUV i j
    have h2 : U * U = c₀₀ • U := by ext i j; simpa [Matrix.mul_apply] using hUU i j
    have h3 : U = c₀₀ • 1 := by
      rw [← Matrix.mul_one U, ← h1, ← Matrix.mul_assoc, h2, Matrix.smul_mul, h1]
    simpa [Matrix.one_apply] using congrFun (congrFun h3 x) y
  have hc₀₀ : c₀₀ ≠ 0 := by
    obtain ⟨M, hM⟩ := repS3_single_channel_inv hL.1 0 0 0 (by decide) (repS3Fusion_zero_left_zero 0)
    have h := hM (i0, i0) (i0, i0); rw [sum_m0] at h; simp only [↓reduceIte] at h
    exact left_ne_zero_of_mul_eq_one h
  refine ⟨hc₀₀, fun c ↦ ?_, fun a ↦ ?_⟩
  · have hhc : 0 < repS3Fusion 0 c c := by rcases fin3_eq c with rfl | rfl | rfl <;> decide
    obtain ⟨Minv, hMinv⟩ := repS3_single_channel_inv hL.1 0 c c hhc (repS3Fusion_zero_left_zero c)
    intro k l' μ; rw [repS3_fusion_fin_eq hhc μ]
    exact hIdem (fun k l ↦ L 0 c ⟨0, i0, k⟩ ⟨c, l, ⟨0, hhc⟩⟩) (fun l k ↦ Minv l (i0, k))
      (fun k₁ k₂ ↦ by simpa only [Prod.mk.injEq, true_and] using hMinv (i0, k₁) (i0, k₂))
      (fun k l' ↦ by
        have h := repS3_pent_at hL.2 0 0 c c c 0 i0 i0 k l' 1
          (by rcases fin3_eq c with rfl | rfl | rfl <;> decide) hhc hhc (by decide) hhc
          (fun v hv ↦ Or.inl (repS3Fusion_zero_left_zero 0 v hv))
        rw [sum_m0, Int.cast_one, mul_one] at h; exact h.symm) k l'
  · have hha : 0 < repS3Fusion a 0 a := by rcases fin3_eq a with rfl | rfl | rfl <;> decide
    obtain ⟨Minv, hMinv⟩ := repS3_single_channel_inv hL.1 a 0 a hha (repS3Fusion_zero_right_zero a)
    intro i l' μ; rw [repS3_fusion_fin_eq hha μ]
    exact hIdem (fun i l ↦ L a 0 ⟨0, i, i0⟩ ⟨a, l, ⟨0, hha⟩⟩) (fun l i ↦ Minv l (i, i0))
      (fun i₁ i₂ ↦ by simpa only [Prod.mk.injEq, and_true] using hMinv (i₁, i0) (i₂, i0))
      (fun i l' ↦ by
        have h := repS3_pent_at hL.2 a 0 0 a 0 a i i0 i0 l' 1
          (by rcases fin3_eq a with rfl | rfl | rfl <;> decide) (by decide) hha hha hha
          (fun v hv ↦ Or.inl (repS3Fusion_zero_right_zero a v hv))
        rw [sum_m0, Int.cast_one, mul_one] at h; exact h) i l'

private def IsUnitNormalized (L : SingleBlockLSymbols repS3Fusion ![1, 2, 1]) : Prop :=
  (∀ (c : Fin 3) (k l' : Fin (repS3M c)) (μ : Fin (repS3Fusion 0 c c)),
    L 0 c ⟨0, i0, k⟩ ⟨c, l', μ⟩ = if k = l' then 1 else 0) ∧
  (∀ (a : Fin 3) (i l' : Fin (repS3M a)) (μ : Fin (repS3Fusion a 0 a)),
    L a 0 ⟨0, i, i0⟩ ⟨a, l', μ⟩ = if i = l' then 1 else 0)

private theorem regauge_unit_blocks {L : SingleBlockLSymbols repS3Fusion ![1, 2, 1]} {c₀ : ℂ}
    (hL0 : ∀ (c : Fin 3) (k l' : Fin (repS3M c)) (μ : Fin (repS3Fusion 0 c c)),
      L 0 c ⟨0, i0, k⟩ ⟨c, l', μ⟩ = if k = l' then c₀ else 0)
    (hR0 : ∀ (a : Fin 3) (i l' : Fin (repS3M a)) (μ : Fin (repS3Fusion a 0 a)),
      L a 0 ⟨0, i, i0⟩ ⟨a, l', μ⟩ = if i = l' then c₀ else 0)
    (g0 : ℂ) (hg0 : g0 ≠ 0) (g1 : GL (Fin 2) ℂ) (g2 : GL (Fin 1) ℂ) :
    let G := mkRepS3Gauge (scalarGL' g0 hg0) g1 g2
    (∀ (c : Fin 3) (k l' : Fin (repS3M c)) (μ : Fin (repS3Fusion 0 c c)),
      regaugeSingleBlockLSymbols G L 0 c ⟨0, i0, k⟩ ⟨c, l', μ⟩ =
        if k = l' then g0 * c₀ else 0) ∧
    (∀ (a : Fin 3) (i l' : Fin (repS3M a)) (μ : Fin (repS3Fusion a 0 a)),
      regaugeSingleBlockLSymbols G L a 0 ⟨0, i, i0⟩ ⟨a, l', μ⟩ =
        if i = l' then g0 * c₀ else 0) := by
  intro G
  have hG0 : gM (G 0) i0 i0 = g0 := by change (g0 • (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 0 = g0; simp
  have hfin (c : Fin 3) (k l' : Fin (repS3M c)) :
      (g0 * c₀) * (∑ x, gM (G c) k x * gI (G c) x l') = if k = l' then g0 * c₀ else 0 := by
    have h1 : gM (G c) * gI (G c) = 1 := by simp [gM, gI]
    have h2 : (∑ x, gM (G c) k x * gI (G c) x l') = if k = l' then 1 else 0 := by
      simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun h1 k) l'
    rw [h2]; split_ifs <;> simp
  refine ⟨fun c k l' μ ↦ ?_, fun a i l' μ ↦ ?_⟩
  · change ∑ i', ∑ j', ∑ k', gM (G 0) i0 i' * gM (G c) k j' * gI (G c) k' l' *
      L 0 c ⟨0, i', j'⟩ ⟨c, k', μ⟩ = _
    simp only [sum_m0, hG0, hL0 c _ _ μ, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]; rw [← hfin c k l', Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · change ∑ i', ∑ j', ∑ k', gM (G a) i i' * gM (G 0) i0 j' * gI (G a) k' l' *
      L a 0 ⟨0, i', j'⟩ ⟨a, k', μ⟩ = _
    simp only [sum_m0, hG0, hR0 a _ _ μ, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]; rw [← hfin a i l', Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private theorem isUnitNormalized_regauge_one0 {L : SingleBlockLSymbols repS3Fusion ![1, 2, 1]}
    (hNorm : IsUnitNormalized L) (g1 : GL (Fin 2) ℂ) (g2 : GL (Fin 1) ℂ) :
    IsUnitNormalized (regaugeSingleBlockLSymbols (mkRepS3Gauge 1 g1 g2) L) := by
  have h := regauge_unit_blocks hNorm.1 hNorm.2 1 one_ne_zero g1 g2
  rw [show scalarGL' (n := 1) (1 : ℂ) one_ne_zero = 1 by ext i j; simp [scalarGL']] at h
  simpa only [IsUnitNormalized, one_mul] using h
private theorem exists_gauge_unit_and_psi2_norm {L : SingleBlockLSymbols repS3Fusion ![1, 2, 1]}
    (hL : L ∈ SingleBlockCoupledPentagonLocus repS3FSymbols) :
    ∃ L₂ ∈ SingleBlockCoupledPentagonLocus repS3FSymbols, SingleBlockLSymbolGaugeEquiv L₂ L ∧
      IsUnitNormalized L₂ ∧ L₂ 2 2 ⟨0, i2, i2⟩ ⟨0, i0, f0 2 2 0⟩ = 1 := by
  obtain ⟨hc₀₀, hleft, hright⟩ := repS3_unit_blocks_scalar hL
  let c₀₀ := L 0 0 ⟨0, i0, i0⟩ ⟨0, i0, f0 0 0 0⟩
  let G₁ := mkRepS3Gauge (scalarGL' c₀₀⁻¹ (inv_ne_zero hc₀₀)) 1 1
  let L₁ := regaugeSingleBlockLSymbols G₁ L
  have hL₁ : L₁ ∈ SingleBlockCoupledPentagonLocus repS3FSymbols :=
    coupledPentagon_regauge_invariant repS3FSymbols G₁ L hL
  have hNorm₁ : IsUnitNormalized L₁ := by
    simpa only [IsUnitNormalized, L₁, G₁, c₀₀, inv_mul_cancel₀ hc₀₀] using
      regauge_unit_blocks hleft hright c₀₀⁻¹ (inv_ne_zero hc₀₀) 1 1
  let α := L₁ 2 2 ⟨0, i2, i2⟩ ⟨0, i0, f0 2 2 0⟩
  have hα : α ≠ 0 := by
    obtain ⟨M, hM⟩ := repS3_single_channel_inv hL₁.1 2 2 0 (by decide) repS3Fusion_two_two_zero
    have h1 := hM (i2, i2) (i2, i2); rw [sum_m0] at h1; simp only [↓reduceIte] at h1
    exact left_ne_zero_of_mul_eq_one h1
  let g₂ := Complex.exp (Complex.log α⁻¹ / 2); have hg₂_ne : g₂ ≠ 0 := Complex.exp_ne_zero _
  let G₂ := mkRepS3Gauge 1 1 (scalarGL' g₂ hg₂_ne)
  refine ⟨regaugeSingleBlockLSymbols G₂ L₁,
    coupledPentagon_regauge_invariant repS3FSymbols G₂ L₁ hL₁,
    SingleBlockLSymbolGaugeEquiv.trans ⟨G₂, rfl⟩ ⟨G₁, rfl⟩,
    isUnitNormalized_regauge_one0 hNorm₁ 1 (scalarGL' g₂ hg₂_ne), ?_⟩
  change ∑ i', ∑ j', ∑ k', gM (G₂ 2) i2 i' * gM (G₂ 2) i2 j' * gI (G₂ 0) k' i0 *
    L₁ 2 2 ⟨0, i', j'⟩ ⟨0, k', f0 2 2 0⟩ = 1
  rw [sum_m2, sum_m2, sum_m0]
  change (g₂ • (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 0 *
    (g₂ • (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 0 * (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 * α = 1
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, g₂]
  rw [← Complex.exp_add, add_halves, Complex.exp_log (inv_ne_zero hα), inv_mul_cancel₀ hα]

private theorem repS3_matrix_relations {L : SingleBlockLSymbols repS3Fusion ![1, 2, 1]}
    (hL : L ∈ SingleBlockCoupledPentagonLocus repS3FSymbols) (hNorm : IsUnitNormalized L)
    (h22 : L 2 2 ⟨0, i2, i2⟩ ⟨0, i0, f0 2 2 0⟩ = 1) :
    repS3P L * repS3P L = 1 ∧ repS3Q L * repS3Q L = 1 ∧
    repS3P L * repS3Q L = repS3Q L * repS3P L ∧
    repS3P L * repS3B0 L = repS3B2 L ∧ repS3B0 L * (repS3Q L)ᵀ = -repS3B2 L ∧
    repS3Q L * repS3B0 L = -(repS3B0 L * (repS3P L)ᵀ) ∧
    (∀ j k l' : Fin 2, -((repS3P L * repS3T L l') j k) =
      ∑ l : Fin 2, repS3T L l j k * repS3P L l l') ∧
    (∀ i k l' : Fin 2, (repS3Q L * repS3T L l') i k =
      ∑ l : Fin 2, repS3P L k l * repS3T L l' i l) ∧
    (∀ i j l' : Fin 2, -(∑ n : Fin 2, repS3T L n i j * repS3Q L n l') =
      ∑ l : Fin 2, repS3Q L j l * repS3T L l' i l) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext k l'; rw [Matrix.mul_apply, Matrix.one_apply]
    have h := repS3_pent_at hL.2 2 2 1 1 1 0 i2 i2 (i1 k) (i1 l') 1
    rw [sum_m0, h22, hNorm.1 1 (i1 k) (i1 l') (f0 0 1 1), Int.cast_one, one_mul, mul_one] at h
    exact h.symm.trans (by simp [i1, Fin.ext_iff])
  · ext i l'; rw [Matrix.mul_apply, Matrix.one_apply]
    have h := repS3_pent_at hL.2 1 2 2 1 0 1 (i1 i) i2 i2 (i1 l') 1
    rw [sum_m0, h22, hNorm.2 1 (i1 i) (i1 l') (f0 1 0 1), Int.cast_one, mul_one, one_mul] at h
    exact h.trans (by simp [i1, Fin.ext_iff])
  · ext j l'; have h := repS3_pent_at hL.2 2 1 2 1 1 1 i2 (i1 j) i2 (i1 l') 1
    rw [Int.cast_one, mul_one] at h; exact h
  · ext j k; have h := repS3_pent_at hL.2 2 1 1 0 2 1 i2 (i1 j) (i1 k) i0 1
    rw [sum_m2, h22, Int.cast_one, mul_one, mul_one] at h; exact h
  · ext i j; have h := repS3_pent_at hL.2 1 1 2 0 1 2 (i1 i) (i1 j) i2 i0 (-1)
    rw [sum_m2, h22, Int.cast_neg, Int.cast_one, mul_one, mul_neg_one] at h
    exact (Finset.sum_congr rfl fun l _ ↦ mul_comm _ _).trans h.symm
  · ext i k; have h := repS3_pent_at hL.2 1 2 1 0 1 1 (i1 i) i2 (i1 k) i0 (-1)
    rw [Int.cast_neg, Int.cast_one, mul_neg_one] at h
    exact neg_eq_iff_eq_neg.mp (h.trans (Finset.sum_congr rfl fun l _ ↦ mul_comm _ _))
  · intro j k l'; have h := repS3_pent_at hL.2 2 1 1 1 1 1 i2 (i1 j) (i1 k) (i1 l') (-1)
    rw [Int.cast_neg, Int.cast_one, mul_neg_one] at h; exact h
  · intro i k l'; have h := repS3_pent_at hL.2 1 2 1 1 1 1 (i1 i) i2 (i1 k) (i1 l') 1
    rw [Int.cast_one, mul_one] at h; exact h
  · intro i j l'; have h := repS3_pent_at hL.2 1 1 2 1 1 1 (i1 i) (i1 j) i2 (i1 l') (-1)
    rw [Int.cast_neg, Int.cast_one, mul_neg_one] at h; exact h

private theorem repS3_11_col_ne_smul {L : SingleBlockLSymbols repS3Fusion ![1, 2, 1]}
    (hInv : IsInvertibleSingleBlockLSymbol L)
    (q₁ q₂ : FusionActionMultiplicity repS3Fusion (fun a (_ _ : Fin 1) ↦ repS3M a) 1 1 0 0)
    (c : ℂ) (hne : q₁ ≠ q₂) (hEq : ∀ i j : Fin 2, L 1 1 ⟨0, i1 i, i1 j⟩ q₁ =
      c * L 1 1 ⟨0, i1 i, i1 j⟩ q₂) : False := by
  obtain ⟨M, _, hML⟩ := hInv 1 1
  have h1 := congrFun (congrFun hML q₁) q₁; have h0 := congrFun (congrFun hML q₁) q₂
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
  rw [Matrix.mul_apply, Matrix.one_apply_ne hne] at h0
  have hsum : (∑ p, M q₁ p * L 1 1 p q₁) = c * ∑ p, M q₁ p * L 1 1 p q₂ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ⟨z, i, j⟩ _ ↦ ?_
    obtain rfl : z = 0 := Fin.eq_zero z
    have h : L 1 1 ⟨0, i, j⟩ q₁ = c * L 1 1 ⟨0, i, j⟩ q₂ := hEq ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
    rw [h]; ring
  rw [hsum, h0, mul_zero] at h1; exact zero_ne_one h1
private theorem repS3_B2_ne_smul_B0 {L : SingleBlockLSymbols repS3Fusion ![1, 2, 1]}
    (hInv : IsInvertibleSingleBlockLSymbol L) (c : ℂ) (hEq : repS3B2 L = c • repS3B0 L) :
    False := repS3_11_col_ne_smul hInv ⟨2, i2, f0 1 1 2⟩ ⟨0, i0, f0 1 1 0⟩ c (by decide)
  fun i j ↦ congrFun (congrFun hEq i) j
private theorem repS3_T_col_ne_zero {L : SingleBlockLSymbols repS3Fusion ![1, 2, 1]}
    (hInv : IsInvertibleSingleBlockLSymbol L) (l : Fin 2) (hZero : repS3T L l = 0) : False :=
  repS3_11_col_ne_smul hInv ⟨1, i1 l, f0 1 1 1⟩ ⟨0, i0, f0 1 1 0⟩ 0 (fun h ↦ by cases h)
    fun i j ↦ (congrFun (congrFun hZero i) j).trans (by simp)

private theorem exists_diag_involution_gl2 (P : Matrix (Fin 2) (Fin 2) ℂ)
    (hP2 : P * P = 1) (hP1 : P ≠ 1) (hPm1 : P ≠ -1) :
    ∃ S : GL (Fin 2) ℂ, gM S * P * gI S = diagPM := by
  obtain ⟨i₀, j₀, hj₀⟩ : ∃ i₀ j₀ : Fin 2, (P + 1) i₀ j₀ ≠ 0 := by
    by_contra! h; exact hPm1 (eq_neg_of_add_eq_zero_left (by ext i j; exact h i j))
  obtain ⟨i₁, j₁, hj₁⟩ : ∃ i₁ j₁ : Fin 2, (P - 1) i₁ j₁ ≠ 0 := by
    by_contra! h; exact hP1 (sub_eq_zero.mp (by ext i j; exact h i j))
  let v₀ : Fin 2 → ℂ := fun i ↦ (P + 1) i j₀; let v₁ : Fin 2 → ℂ := fun i ↦ (P - 1) i j₁
  have hv₀ : P *ᵥ v₀ = v₀ := by
    ext i; have hm : P * (P + 1) = P + 1 := by rw [Matrix.mul_add, hP2, Matrix.mul_one, add_comm]
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, v₀] using congrFun (congrFun hm i) j₀
  have hv₁ : P *ᵥ v₁ = -v₁ := by
    ext i; have hm : P * (P - 1) = -(P - 1) := by rw [Matrix.mul_sub, hP2, Matrix.mul_one, neg_sub]
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, v₁] using congrFun (congrFun hm i) j₁
  let M : Matrix (Fin 2) (Fin 2) ℂ := fun i k ↦ if k = 0 then v₀ i else v₁ i
  have hdet : M.det ≠ 0 := by
    intro h0; rw [Matrix.det_fin_two] at h0
    have h0' : v₀ 0 * v₁ 1 - v₁ 0 * v₀ 1 = 0 := by simpa [M] using h0
    have hdep : v₁ i₁ • v₀ = v₀ i₁ • v₁ := by
      ext i; simp only [Pi.smul_apply, smul_eq_mul]
      rcases fin2_eq i₁ with rfl | rfl <;> rcases fin2_eq i with rfl | rfl
      · ring
      · linear_combination -h0'
      · linear_combination h0'
      · ring
    have hPdep := congrArg (P *ᵥ ·) hdep
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hv₀, hv₁, smul_neg, ← hdep] at hPdep
    have h1 := congrFun hPdep i₀; simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at h1
    exact hj₁ ((mul_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h1 :
      (2 * v₁ i₁) * v₀ i₀ = 0)).resolve_right hj₀)).resolve_left two_ne_zero)
  let Mgl : GL (Fin 2) ℂ := Matrix.GeneralLinearGroup.mkOfDetNeZero M hdet
  refine ⟨Mgl⁻¹, ?_⟩
  have hPM : P * M = M * diagPM := by
    ext i k; rw [mul_diagPM_apply, Matrix.mul_apply, Fin.sum_univ_two]
    rcases fin2_eq k with rfl | rfl
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, M, sgn2] using congrFun hv₀ i
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, M, sgn2] using congrFun hv₁ i
  have hMinv : gM Mgl⁻¹ * M = 1 := Units.inv_mul Mgl
  rw [show gI Mgl⁻¹ = M by simp [gI, Mgl], Matrix.mul_assoc, hPM, ← Matrix.mul_assoc, hMinv,
    Matrix.one_mul]

private def diagScale (d₀ d₁ : ℂ) (a : Fin 3) (i : Fin (repS3M a)) : ℂ :=
  if a = 1 then (if i.val = 0 then d₀ else d₁) else 1

private theorem regauge_diag2_entry {L : SingleBlockLSymbols repS3Fusion ![1, 2, 1]}
    (d₀ d₁ : ℂ) (hd₀ : d₀ ≠ 0) (hd₁ : d₁ ≠ 0) (a b c : Fin 3)
    (i : Fin (repS3M a)) (j : Fin (repS3M b)) (k : Fin (repS3M c))
    (μ : Fin (repS3Fusion a b c)) :
    regaugeSingleBlockLSymbols (mkRepS3Gauge 1 (diag2GL d₀ d₁ hd₀ hd₁) 1) L
      a b ⟨0, i, j⟩ ⟨c, k, μ⟩ =
    diagScale d₀ d₁ a i * diagScale d₀ d₁ b j * (diagScale d₀ d₁ c k)⁻¹ *
      L a b ⟨0, i, j⟩ ⟨c, k, μ⟩ := by
  let G := mkRepS3Gauge 1 (diag2GL d₀ d₁ hd₀ hd₁) 1
  have hG (x : Fin 3) (r s : Fin (repS3M x)) :
      (gM (G x) r s = if r = s then diagScale d₀ d₁ x r else 0) ∧
      (gI (G x) r s = if r = s then (diagScale d₀ d₁ x s)⁻¹ else 0) := by
    rcases fin3_eq x with rfl | rfl | rfl
    · rw [eq_i0 r, eq_i0 s]; simp only [↓reduceIte]
      exact ⟨rfl, by change (1 : ℂ) = 1⁻¹; rw [inv_one]⟩
    · refine ⟨?_, ?_⟩
      · change (Matrix.diagonal ![d₀, d₁]) r s = _
        rcases fin2_eq r with rfl | rfl <;> rcases fin2_eq s with rfl | rfl <;> simp [diagScale]
      · change (Matrix.diagonal ![d₀⁻¹, d₁⁻¹]) r s = _
        rcases fin2_eq r with rfl | rfl <;> rcases fin2_eq s with rfl | rfl <;> simp [diagScale]
    · rw [eq_i2 r, eq_i2 s]; simp only [↓reduceIte]
      exact ⟨rfl, by change (1 : ℂ) = 1⁻¹; rw [inv_one]⟩
  change ∑ i', ∑ j', ∑ k', gM (G a) i i' * gM (G b) j j' * gI (G c) k' k *
    L a b ⟨0, i', j'⟩ ⟨c, k', μ⟩ = _
  simp only [fun x r s ↦ (hG x r s).1, fun x r s ↦ (hG x r s).2, ite_mul, zero_mul, mul_ite,
    mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem diag2_mat_eq_smul_diagPM {Q : Matrix (Fin 2) (Fin 2) ℂ} (c : ℂ)
    (h01 : Q 0 1 = 0) (h10 : Q 1 0 = 0) (h00 : Q 0 0 = c) (h11 : Q 1 1 = -c) :
    Q = c • diagPM := by
  ext x y; rcases fin2_eq x with rfl | rfl <;> rcases fin2_eq y with rfl | rfl <;>
    simp [diagPM, sgn2, h01, h10, h00, h11]

/-- If the multiplicity-two matrix `P` of a normalized coupled-pentagon solution is
`diag(1, -1)`, then so is `Q`. -/
private theorem repS3Q_eq_diagPM {L : SingleBlockLSymbols repS3Fusion ![1, 2, 1]}
    (hL : L ∈ SingleBlockCoupledPentagonLocus repS3FSymbols) (hNorm : IsUnitNormalized L)
    (h22 : L 2 2 ⟨0, i2, i2⟩ ⟨0, i0, f0 2 2 0⟩ = 1) (hP : repS3P L = diagPM) :
    repS3Q L = diagPM := by
  obtain ⟨_, hQ2, hPQ, _, hB0Q, _, hT1, hT2, hT3⟩ := repS3_matrix_relations hL hNorm h22
  have hQ_off : repS3Q L 0 1 = 0 ∧ repS3Q L 1 0 = 0 := by
    have h01 := congrFun (congrFun hPQ 0) 1; have h10 := congrFun (congrFun hPQ 1) 0
    rw [hP, diagPM_mul_apply, mul_diagPM_apply, sgn2_zero, sgn2_one] at h01 h10
    exact ⟨by linear_combination h01 / 2, by linear_combination -h10 / 2⟩
  have hQ_sq : repS3Q L 0 0 * repS3Q L 0 0 = 1 ∧ repS3Q L 1 1 * repS3Q L 1 1 = 1 := by
    have h00 := congrFun (congrFun hQ2 0) 0; have h11 := congrFun (congrFun hQ2 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hQ_off.1, hQ_off.2, mul_zero,
      add_zero, zero_add, Matrix.one_apply_eq] at h00 h11; exact ⟨h00, h11⟩
  have hQ_ne_diag : repS3Q L 0 0 ≠ repS3Q L 1 1 := fun heq ↦
    repS3_B2_ne_smul_B0 hL.1 (-repS3Q L 0 0) (by
      have hQsc : repS3Q L = repS3Q L 0 0 • 1 := by
        ext x y; rcases fin2_eq x with rfl | rfl <;> rcases fin2_eq y with rfl | rfl <;>
          simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_one, mul_zero,
            ↓reduceIte, zero_ne_one, one_ne_zero, hQ_off.1, hQ_off.2, heq]
      rw [hQsc, Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_smul,
        Matrix.mul_one] at hB0Q
      rw [neg_smul]; exact (neg_neg _).symm.trans (congrArg Neg.neg hB0Q.symm))
  have hQ11_eq : repS3Q L 1 1 = -repS3Q L 0 0 := eq_neg_of_add_eq_zero_left
    ((mul_eq_zero.mp (by linear_combination hQ_sq.2 - hQ_sq.1 :
      (repS3Q L 1 1 - repS3Q L 0 0) * (repS3Q L 1 1 + repS3Q L 0 0) = 0)).resolve_left
      (sub_ne_zero.mpr hQ_ne_diag.symm))
  rcases mul_eq_zero.mp (by linear_combination hQ_sq.1 :
      (repS3Q L 0 0 - 1) * (repS3Q L 0 0 + 1) = 0) with hq1 | hqm1
  · have hq1' := sub_eq_zero.mp hq1
    simpa only [one_smul] using
      diag2_mat_eq_smul_diagPM 1 hQ_off.1 hQ_off.2 hq1' (by rw [hQ11_eq, hq1'])
  · exfalso; have hqm1' := eq_neg_of_add_eq_zero_left hqm1
    have hQneg : repS3Q L = -diagPM := by
      simpa only [neg_one_smul] using
        diag2_mat_eq_smul_diagPM (-1) hQ_off.1 hQ_off.2 hqm1' (by rw [hQ11_eq, hqm1'])
    apply repS3_T_col_ne_zero hL.1 0; ext i j; change repS3T L 0 i j = 0
    have e1 := hT1 i j 0; have e2 := hT2 i j 0; have e3 := hT3 i j 0
    rw [hP, diagPM_mul_apply, sum_mul_diagPM] at e1
    rw [hP, hQneg, Matrix.neg_mul, Matrix.neg_apply, diagPM_mul_apply,
      sum_diagPM_mul] at e2
    rw [hQneg] at e3; simp only [Matrix.neg_apply, mul_neg, neg_mul, Finset.sum_neg_distrib,
      neg_neg, sum_mul_diagPM, sum_diagPM_mul] at e3
    rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl
    · rw [sgn2_zero] at e1; linear_combination -e1 / 2
    · rw [sgn2_zero] at e1; linear_combination -e1 / 2
    · rw [sgn2_zero] at e3; linear_combination e3 / 2
    · rw [sgn2_one] at e2; linear_combination e2 / 2

/-- When `P = Q = diag(1, -1)`, the only entries of the trivalent tensor `T` that can be
nonzero are `T 0 1 1` and `T 1 0 0`. -/
private theorem repS3T_eq_zero {L : SingleBlockLSymbols repS3Fusion ![1, 2, 1]}
    (hL : L ∈ SingleBlockCoupledPentagonLocus repS3FSymbols) (hNorm : IsUnitNormalized L)
    (h22 : L 2 2 ⟨0, i2, i2⟩ ⟨0, i0, f0 2 2 0⟩ = 1) (hP : repS3P L = diagPM)
    (hQ : repS3Q L = diagPM) (l i j : Fin 2) (h0 : ¬(l = 0 ∧ i = 1 ∧ j = 1))
    (h1 : ¬(l = 1 ∧ i = 0 ∧ j = 0)) : repS3T L l i j = 0 := by
  obtain ⟨_, _, _, _, _, _, hT1, hT2, _⟩ := repS3_matrix_relations hL hNorm h22
  have e1 := hT1 i j l; have e2 := hT2 i j l
  rw [hP, diagPM_mul_apply, sum_mul_diagPM] at e1
  rw [hP, hQ, diagPM_mul_apply, sum_diagPM_mul] at e2
  by_cases hil : i = l
  · subst hil; exact (mul_eq_zero.mp (by linear_combination -e1 / 2 :
      sgn2 i * repS3T L i i j = 0)).resolve_left (sgn2_ne_zero i)
  · by_cases hij : i = j
    · rcases fin2_eq l with rfl | rfl <;> rcases fin2_eq i with rfl | rfl <;> subst hij
      · exact (hil rfl).elim
      · exact (h0 ⟨rfl, rfl, rfl⟩).elim
      · exact (h1 ⟨rfl, rfl, rfl⟩).elim
      · exact (hil rfl).elim
    · have hs : sgn2 j = -sgn2 i := by
        rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
          first | exact (hij rfl).elim | rw [sgn2_zero, sgn2_one, neg_neg]
                | rw [sgn2_zero, sgn2_one]
      rw [hs] at e2; exact (mul_eq_zero.mp (by linear_combination e2 / 2 :
        sgn2 i * repS3T L l i j = 0)).resolve_left (sgn2_ne_zero i)

/-- **Exact single-orbit rigidity for multiplicity-`2` `Rep(S₃)`:** every invertible single-block
`L`-symbol on `m = ![1, 2, 1]` satisfying `SingleBlockCoupledPentagon repS3FSymbols` is gauge
equivalent to `repS3CanonicalLSymbol`.
Source: GLM23, `arXiv:2203.12563v3`, §§3, 5, `sec:examples` (`Rep(S₃)`, lines 554–605). -/
theorem exists_singleBlockLSymbolGaugeEquiv_repS3Canonical
    {L : SingleBlockLSymbols repS3Fusion ![1, 2, 1]}
    (hL : L ∈ SingleBlockCoupledPentagonLocus repS3FSymbols) :
    SingleBlockLSymbolGaugeEquiv L repS3CanonicalLSymbol := by
  obtain ⟨L₂, hL₂, hEq₂, hNorm₂, h22₂⟩ := exists_gauge_unit_and_psi2_norm hL
  obtain ⟨hP2, _, _, hPB0₂, _, _, _, _, _⟩ := repS3_matrix_relations hL₂ hNorm₂ h22₂
  obtain ⟨S, hSPS⟩ := exists_diag_involution_gl2 (repS3P L₂) hP2
    (fun h1 ↦ repS3_B2_ne_smul_B0 hL₂.1 1 (by rw [← hPB0₂, h1, Matrix.one_mul, one_smul]))
    (fun hm1 ↦ repS3_B2_ne_smul_B0 hL₂.1 (-1)
      (by rw [← hPB0₂, hm1, Matrix.neg_mul, Matrix.one_mul, neg_one_smul]))
  let G₃ := mkRepS3Gauge 1 S 1; let L₃ := regaugeSingleBlockLSymbols G₃ L₂
  have hL₃ : L₃ ∈ SingleBlockCoupledPentagonLocus repS3FSymbols :=
    coupledPentagon_regauge_invariant repS3FSymbols G₃ L₂ hL₂
  have hNorm₃ : IsUnitNormalized L₃ := isUnitNormalized_regauge_one0 hNorm₂ S 1
  have h22₃ : L₃ 2 2 ⟨0, i2, i2⟩ ⟨0, i0, f0 2 2 0⟩ = 1 := by
    change ∑ x, ∑ y, ∑ z, gM (G₃ 2) i2 x * gM (G₃ 2) i2 y * gI (G₃ 0) z i0 *
      L₂ 2 2 ⟨0, x, y⟩ ⟨0, z, f0 2 2 0⟩ = 1
    rw [sum_m2, sum_m2, sum_m0]
    change (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 * (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 *
      (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 * L₂ 2 2 ⟨0, i2, i2⟩ ⟨0, i0, f0 2 2 0⟩ = 1
    rw [h22₂, Matrix.one_apply_eq]; ring
  have hP₃_diag : repS3P L₃ = diagPM := by
    rw [← hSPS]; ext j n
    change ∑ x, ∑ j', ∑ n', gM (G₃ 2) i2 x * gM (G₃ 1) (i1 j) j' * gI (G₃ 1) n' (i1 n) *
      L₂ 2 1 ⟨0, x, j'⟩ ⟨1, n', f0 2 1 1⟩ = _
    rw [sum_m2]
    change ∑ j' : Fin 2, ∑ n' : Fin 2, (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 * gM S j j' *
        gI S n' n * repS3P L₂ j' n' =
      ∑ n' : Fin 2, (∑ j' : Fin 2, gM S j j' * repS3P L₂ j' n') * gI S n' n
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun n' _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j' _ ↦ by rw [Matrix.one_apply_eq]; ring
  obtain ⟨_, _, _, hPB0, _, hQB0, _, _, _⟩ := repS3_matrix_relations hL₃ hNorm₃ h22₃
  have hQ_eq_P : repS3Q L₃ = diagPM := repS3Q_eq_diagPM hL₃ hNorm₃ h22₃ hP₃_diag
  have hT_zero := repS3T_eq_zero hL₃ hNorm₃ h22₃ hP₃_diag hQ_eq_P
  let t₀ : ℂ := repS3T L₃ 0 1 1; let t₁ : ℂ := repS3T L₃ 1 0 0
  have ht₀_ne : t₀ ≠ 0 := fun hz ↦ repS3_T_col_ne_zero hL₃.1 0 (by
    ext i j; by_cases h : i = 1 ∧ j = 1
    · rcases h with ⟨rfl, rfl⟩; exact hz
    · exact hT_zero 0 i j (fun ⟨_, hi, hj⟩ ↦ h ⟨hi, hj⟩) (fun h ↦ by cases h.1))
  have ht₁_ne : t₁ ≠ 0 := fun hz ↦ repS3_T_col_ne_zero hL₃.1 1 (by
    ext i j; by_cases h : i = 0 ∧ j = 0
    · rcases h with ⟨rfl, rfl⟩; exact hz
    · exact hT_zero 1 i j (fun h ↦ by cases h.1) (fun ⟨_, hi, hj⟩ ↦ h ⟨hi, hj⟩))
  have hB0_diag : repS3B0 L₃ 0 0 = 0 ∧ repS3B0 L₃ 1 1 = 0 := by
    have h00 := congrFun (congrFun hQB0 0) 0; have h11 := congrFun (congrFun hQB0 1) 1
    simp only [hP₃_diag, hQ_eq_P, diagPM_transpose, diagPM_mul_apply, Matrix.neg_apply,
      mul_diagPM_apply, sgn2_zero, sgn2_one] at h00 h11
    exact ⟨by linear_combination h00 / 2, by linear_combination -h11 / 2⟩
  have hB2_apply (i j : Fin 2) : repS3B2 L₃ i j = sgn2 i * repS3B0 L₃ i j := by
    have h := congrFun (congrFun hPB0 i) j; rw [hP₃_diag, diagPM_mul_apply] at h; exact h.symm
  have h1111 (i j k l' : Fin 2) :
      repS3B0 L₃ i j * (if k = l' then 1 else 0) * (1 / 2 : ℂ) +
        repS3B2 L₃ i j * repS3P L₃ k l' * (-(1 / 2) : ℂ) =
      ∑ l : Fin 2, repS3T L₃ l j k * repS3T L₃ l' i l := by
    have h := hL₃.2 1 1 1 1 1 (i1 i) (i1 j) (i1 k) (i1 l') (f0 1 1 1) (f0 1 1 1)
    rw [Fin.sum_univ_three, sum_m0, sum_m2, sum_fin_fusion_pos 1 1 0 (by decide),
      sum_fin_fusion_pos 0 1 1 (by decide), sum_fin_fusion_pos 1 1 2 (by decide),
      sum_fin_fusion_pos 2 1 1 (by decide), hNorm₃.1 1 (i1 k) (i1 l') (f0 0 1 1)] at h
    have hv1 : (∑ n : Fin (repS3M 1), ∑ η : Fin (repS3Fusion 1 1 1),
        ∑ χ' : Fin (repS3Fusion 1 1 1), L₃ 1 1 ⟨0, i1 i, i1 j⟩ ⟨1, n, η⟩ *
          L₃ 1 1 ⟨0, n, i1 k⟩ ⟨1, i1 l', χ'⟩ *
          repS3FSymbols 1 1 1 1 ⟨1, η, χ'⟩ ⟨1, f0 1 1 1, f0 1 1 1⟩) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
        change _ * ((repS3FSymbolNum 1 1 1 1 1 1 : ℂ) / 2) = 0
        rw [show repS3FSymbolNum 1 1 1 1 1 1 = 0 from rfl, Int.cast_zero, zero_div, mul_zero]
    rw [hv1, add_zero, show repS3FSymbols 1 1 1 1 ⟨0, f0 1 1 0, f0 0 1 1⟩
        ⟨1, f0 1 1 1, f0 1 1 1⟩ = 1 / 2 by
          change (repS3FSymbolNum 1 1 1 1 0 1 : ℂ) / 2 = _; norm_num [repS3FSymbolNum],
      show repS3FSymbols 1 1 1 1 ⟨2, f0 1 1 2, f0 2 1 1⟩ ⟨1, f0 1 1 1, f0 1 1 1⟩ = -(1 / 2) by
        change (repS3FSymbolNum 1 1 1 1 2 1 : ℂ) / 2 = _; norm_num [repS3FSymbolNum]] at h
    have hkl : (i1 k = i1 l') ↔ (k = l') := ⟨fun e ↦ Fin.ext (congrArg Fin.val e), congrArg i1⟩
    simp only [hkl] at h; exact h
  have hb01 : repS3B0 L₃ 0 1 = t₀ * t₁ := by
    have h := h1111 0 1 1 1
    rw [hB2_apply, hP₃_diag, Fin.sum_univ_two, hT_zero 1 1 1 (by decide) (by decide)] at h
    simp only [diagPM, ↓reduceIte, sgn2_zero, sgn2_one, one_mul, zero_mul, add_zero] at h
    dsimp only [t₀, t₁]; linear_combination h
  have hb10 : repS3B0 L₃ 1 0 = t₀ * t₁ := by
    have h := h1111 1 0 0 0
    rw [hB2_apply, hP₃_diag, Fin.sum_univ_two, hT_zero 0 0 0 (by decide) (by decide)] at h
    simp only [diagPM, ↓reduceIte, sgn2_zero, sgn2_one, zero_mul, zero_add] at h
    dsimp only [t₀, t₁]; linear_combination h
  let w : ℂ := (t₀ ^ 2 * t₁)⁻¹
  have hw_ne : w ≠ 0 := inv_ne_zero (mul_ne_zero (pow_ne_zero 2 ht₀_ne) ht₁_ne)
  let d₁ : ℂ := Complex.exp (Complex.log w / 3); have hd₁_ne : d₁ ≠ 0 := Complex.exp_ne_zero _
  have hd₁_cube : d₁ ^ 3 * t₀ ^ 2 * t₁ = 1 := by
    have h3 : d₁ ^ 3 = w := by
      dsimp only [d₁]; rw [← Complex.exp_natCast_mul]; push_cast
      rw [mul_div_cancel₀ _ (by norm_num : (3 : ℂ) ≠ 0), Complex.exp_log hw_ne]
    rw [h3, mul_assoc, inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero 2 ht₀_ne) ht₁_ne)]
  let d₀ : ℂ := d₁ ^ 2 * t₀; have hd₀_ne : d₀ ≠ 0 := mul_ne_zero (pow_ne_zero 2 hd₁_ne) ht₀_ne
  have hd01 : d₀ * d₁ * (t₀ * t₁) = 1 := by dsimp only [d₀]; linear_combination hd₁_cube
  have hd10 : d₁ * d₀ * (t₀ * t₁) = 1 := by dsimp only [d₀]; linear_combination hd₁_cube
  have hd001 : d₀ * d₀ * d₁⁻¹ * t₁ = 1 := by
    dsimp only [d₀]; field_simp [hd₁_ne]; linear_combination hd₁_cube
  have hd110 : d₁ * d₁ * d₀⁻¹ * t₀ = 1 := by dsimp only [d₀]; field_simp [hd₀_ne, hd₁_ne, ht₀_ne]
  let G₄ := mkRepS3Gauge 1 (diag2GL d₀ d₁ hd₀_ne hd₁_ne) 1
  have hL₄_eq : regaugeSingleBlockLSymbols G₄ L₃ = repS3CanonicalLSymbol := by
    have hNorm₄ := isUnitNormalized_regauge_one0 hNorm₃ (diag2GL d₀ d₁ hd₀_ne hd₁_ne) 1
    have hd := regauge_diag2_entry (L := L₃) d₀ d₁ hd₀_ne hd₁_ne
    have hds0 : diagScale d₀ d₁ 0 i0 = 1 := rfl; have hds2 : diagScale d₀ d₁ 2 i2 = 1 := rfl
    have hds10 : diagScale d₀ d₁ 1 (0 : Fin 2) = d₀ := rfl
    have hds11 : diagScale d₀ d₁ 1 (1 : Fin 2) = d₁ := rfl; have hv2 : (2 : Fin 3).val = 2 := rfl
    funext a b; ext ⟨z, i, j⟩ ⟨c, k, μ⟩; obtain rfl : z = 0 := Fin.eq_zero z
    rcases fin3_eq a with rfl | rfl | rfl
    · have hc : c = b := repS3_fusion_eq_of_zero (repS3Fusion_zero_left_zero b) μ
      subst c; rw [eq_i0 i, hNorm₄.1 b j k μ]
      rcases fin3_eq b with rfl | rfl | rfl
      · rw [eq_i0 j, eq_i0 k]; simp only [↓reduceIte]; exact Int.cast_one.symm
      · change (if j = k then (1 : ℂ) else 0) = (repS3CanInt 0 1 0 j.val 1 k.val : ℂ)
        rcases fin2_eq j with rfl | rfl <;> rcases fin2_eq k with rfl | rfl <;>
          (simp only [repS3CanInt, Fin.val_zero, Fin.val_one, Int.cast_zero, Int.cast_one];
           split_ifs with h <;> first | rfl | exact (h rfl).elim | exact (by cases h))
      · rw [eq_i2 j, eq_i2 k]; simp only [↓reduceIte]; exact Int.cast_one.symm
    · rcases fin3_eq b with rfl | rfl | rfl
      · obtain rfl : c = 1 := repS3_fusion_eq_of_zero (repS3Fusion_zero_right_zero 1) μ
        rw [eq_i0 j, hNorm₄.2 1 i k μ]
        change (if i = k then (1 : ℂ) else 0) = (repS3CanInt 1 0 i.val 0 1 k.val : ℂ)
        rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq k with rfl | rfl <;>
          (simp only [repS3CanInt, Fin.val_zero, Fin.val_one, Int.cast_zero, Int.cast_one];
           split_ifs with h <;> first | rfl | exact (h rfl).elim | exact (by cases h))
      · rcases fin3_eq c with rfl | rfl | rfl
        · rw [hd 1 1 0 i j k μ, eq_i0 k, repS3_fusion_fin_eq (by decide) μ]
          change diagScale d₀ d₁ 1 i * diagScale d₀ d₁ 1 j * (diagScale d₀ d₁ 0 i0)⁻¹ *
            repS3B0 L₃ i j = (repS3CanInt 1 1 i.val j.val 0 0 : ℂ)
          rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
            simp only [hds0, hds10, hds11, inv_one, mul_one, hB0_diag.1, hB0_diag.2, hb01, hb10,
              hd01, hd10, mul_zero, repS3CanInt, Fin.val_zero, Fin.val_one, Int.cast_zero,
              Int.cast_one]
        · rw [hd 1 1 1 i j k μ, repS3_fusion_fin_eq (by decide) μ]
          change diagScale d₀ d₁ 1 i * diagScale d₀ d₁ 1 j * (diagScale d₀ d₁ 1 k)⁻¹ *
            repS3T L₃ k i j = (repS3CanInt 1 1 i.val j.val 1 k.val : ℂ)
          have h000 := hT_zero 0 0 0 (by decide) (by decide)
          have h001 := hT_zero 0 0 1 (by decide) (by decide)
          have h101 := hT_zero 1 0 1 (by decide) (by decide)
          have h010 := hT_zero 0 1 0 (by decide) (by decide)
          have h110 := hT_zero 1 1 0 (by decide) (by decide)
          have h111 := hT_zero 1 1 1 (by decide) (by decide)
          have ht₁ : repS3T L₃ 1 0 0 = t₁ := rfl; have ht₀ : repS3T L₃ 0 1 1 = t₀ := rfl
          rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
            rcases fin2_eq k with rfl | rfl <;>
            simp only [hds10, hds11, h000, h001, h101, h010, h110, h111, ht₁, ht₀, hd001, hd110,
              mul_zero, repS3CanInt,
              Fin.val_zero, Fin.val_one, Int.cast_zero, Int.cast_one]
        · rw [hd 1 1 2 i j k μ, eq_i2 k, repS3_fusion_fin_eq (by decide) μ]
          change diagScale d₀ d₁ 1 i * diagScale d₀ d₁ 1 j * (diagScale d₀ d₁ 2 i2)⁻¹ *
            repS3B2 L₃ i j = (repS3CanInt 1 1 i.val j.val 2 0 : ℂ)
          rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
            simp only [hds2, hds10, hds11, hB2_apply, sgn2_zero, sgn2_one, inv_one, mul_one,
              one_mul, neg_one_mul, mul_neg, hB0_diag.1, hB0_diag.2, hb01, hb10, hd01, hd10,
              mul_zero, repS3CanInt, Fin.val_zero, Fin.val_one, hv2, Int.cast_zero,
              Int.cast_one, Int.cast_neg]
      · obtain rfl : c = 1 := repS3_fusion_eq_of_zero (c₀ := 1) (by decide) μ
        rw [hd 1 2 1 i j k μ, eq_i2 j, repS3_fusion_fin_eq (by decide) μ]
        change diagScale d₀ d₁ 1 i * diagScale d₀ d₁ 2 i2 * (diagScale d₀ d₁ 1 k)⁻¹ *
          repS3Q L₃ i k = (repS3CanInt 1 2 i.val 0 1 k.val : ℂ)
        rw [hQ_eq_P]; rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq k with rfl | rfl <;>
          simp only [hds2, hds10, hds11, diagPM, sgn2_zero, sgn2_one, mul_one, mul_neg, mul_zero,
            mul_inv_cancel₀ hd₀_ne, mul_inv_cancel₀ hd₁_ne, ↓reduceIte, zero_ne_one, one_ne_zero,
            repS3CanInt, Fin.val_zero, Fin.val_one, hv2, Int.cast_zero, Int.cast_one, Int.cast_neg]
    · rcases fin3_eq b with rfl | rfl | rfl
      · obtain rfl : c = 2 := repS3_fusion_eq_of_zero (repS3Fusion_zero_right_zero 2) μ
        rw [eq_i2 i, eq_i0 j, eq_i2 k, hNorm₄.2 2 i2 i2 μ]
        simp only [↓reduceIte]; exact Int.cast_one.symm
      · obtain rfl : c = 1 := repS3_fusion_eq_of_zero (c₀ := 1) (by decide) μ
        rw [hd 2 1 1 i j k μ, eq_i2 i, repS3_fusion_fin_eq (by decide) μ]
        change diagScale d₀ d₁ 2 i2 * diagScale d₀ d₁ 1 j * (diagScale d₀ d₁ 1 k)⁻¹ *
          repS3P L₃ j k = (repS3CanInt 2 1 0 j.val 1 k.val : ℂ)
        rw [hP₃_diag]; rcases fin2_eq j with rfl | rfl <;> rcases fin2_eq k with rfl | rfl <;>
          simp only [hds2, hds10, hds11, diagPM, sgn2_zero, sgn2_one, one_mul, mul_one, mul_neg,
            mul_zero, mul_inv_cancel₀ hd₀_ne, mul_inv_cancel₀ hd₁_ne, ↓reduceIte, zero_ne_one,
            one_ne_zero, repS3CanInt, Fin.val_zero, Fin.val_one, hv2, Int.cast_zero, Int.cast_one,
            Int.cast_neg]
      · obtain rfl : c = 0 := repS3_fusion_eq_of_zero repS3Fusion_two_two_zero μ
        rw [hd 2 2 0 i j k μ, eq_i2 i, eq_i2 j, eq_i0 k, repS3_fusion_fin_eq (by decide) μ,
          h22₃, hds0, hds2, inv_one, mul_one, mul_one, mul_one]; exact Int.cast_one.symm
  exact ((SingleBlockLSymbolGaugeEquiv.trans ⟨G₄, hL₄_eq.symm⟩
    (SingleBlockLSymbolGaugeEquiv.trans ⟨G₃, rfl⟩ hEq₂)).symm)
end RepS3SingleOrbit

/-! ### Local Ocneanu rigidity and unconditional varying-bond phase invariance for `Rep(S₃)` -/
section RepS3PhaseInvariance

/-- **Local Ocneanu rigidity for multiplicity-`2` `Rep(S₃)`:** `SingleBlockCoupledPentagonLocus
(m := ![1, 2, 1]) repS3FSymbols` is a single `GL(1) × GL(2) × GL(1)` orbit and hence satisfies
`LocallyRigidSingleBlockLSymbols` with the trivial open neighbourhood `Set.univ`.
Source: GLM23, `arXiv:2203.12563v3`, §5, `sec:examples` (`Rep(S₃)`, lines 1551, 1939–1940). -/
theorem locallyRigidSingleBlockLSymbols_repS3 :
    LocallyRigidSingleBlockLSymbols
      (SingleBlockCoupledPentagonLocus (m := ![1, 2, 1]) repS3FSymbols) :=
  ⟨coupledPentagon_regauge_invariant repS3FSymbols, fun _ hL ↦
    ⟨Set.univ, isOpen_univ, trivial, fun _ ⟨hL', _⟩ ↦
      (exists_singleBlockLSymbolGaugeEquiv_repS3Canonical hL').trans
        (exists_singleBlockLSymbolGaugeEquiv_repS3Canonical hL).symm⟩⟩

/-- **Unconditional varying-bond `ActionLMatrixGaugeEquiv` invariance for multiplicity-`2`
`Rep(S₃)`** along any `FusionPointwiseNormalMPSGroundPath` satisfying `repS3FSymbols`.
Source: GLM23, `arXiv:2203.12563v3`, §5, `sec:examples` (`Rep(S₃)`, lines 1551, 1939–1940). -/
theorem actionLMatrixGaugeEquiv_endpoints_repS3
    {d₀ d₁ D₀ D₁ d : ℕ} [NeZero D₀] [NeZero D₁] {χ₀ χ₁ χ : Fin 3 → ℕ} (hχ : ∀ a, 0 < χ a)
    {A₀ : MPSTensor d₀ D₀} {A₁ : MPSTensor d₁ D₁}
    {O₀ : ∀ a : Fin 3, MPOTensor d₀ (χ₀ a)} {O₁ : ∀ a : Fin 3, MPOTensor d₁ (χ₁ a)}
    {WF₀ : ∀ a b c, Fin (repS3Fusion a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ}
    {WF₁ : ∀ a b c, Fin (repS3Fusion a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ}
    {O : ∀ a : Fin 3, MPOTensor d (χ a)}
    (VF : ∀ a b c, Fin (repS3Fusion a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
    (WF : ∀ a b c, Fin (repS3Fusion a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (hF : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin 3) × Fin (repS3Fusion a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2))
    (hFmove : SatisfiesFusionSynthesisFMove WF repS3FSymbols)
    {E₀ : Matrix (Fin d) (Fin d₀) ℂ} {E₁ : Matrix (Fin d) (Fin d₁) ℂ}
    (emb₀ : MultiBlockFusionEndpointEmbedding (fun _ : Fin 1 ↦ A₀) O₀ WF₀ O WF E₀)
    (emb₁ : MultiBlockFusionEndpointEmbedding (fun _ : Fin 1 ↦ A₁) O₁ WF₁ O WF E₁)
    {h₀ h₁ : MPOTensor.ChainOperator d 2} {P : MPOSymmetricGappedPath O h₀ h₁}
    (Q : FusionPointwiseNormalMPSGroundPath P) (hA₀ : Kraus.IsNormal A₀) (hA₁ : Kraus.IsNormal A₁)
    (hEnd₀ : IsUniqueGroundLine h₀ (rotatePhysical E₀ A₀))
    (hEnd₁ : IsUniqueGroundLine h₁ (rotatePhysical E₁ A₁))
    {VA₀ : ∀ a, Fin (![1, 2, 1] a) → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ}
    {WA₀ : ∀ a, Fin (![1, 2, 1] a) → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ}
    {VA₁ : ∀ a, Fin (![1, 2, 1] a) → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ}
    {WA₁ : ∀ a, Fin (![1, 2, 1] a) → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ}
    (hAct₀ : ∀ a, IsBiorthogonalDecomposition (actTensor (O₀ a) A₀)
      (fun _ : Fin (![1, 2, 1] a) ↦ A₀) (VA₀ a) (WA₀ a))
    (hAct₁ : ∀ a, IsBiorthogonalDecomposition (actTensor (O₁ a) A₁)
      (fun _ : Fin (![1, 2, 1] a) ↦ A₁) (VA₁ a) (WA₁ a)) :
    ActionLMatrixGaugeEquiv (D₀ := fun _ : Fin 1 ↦ D₀) (D₁ := fun _ : Fin 1 ↦ D₁)
      (M := fun a _ _ ↦ (![1, 2, 1] : Fin 3 → ℕ) a)
      WF₀ (fun a _ _ ↦ VA₀ a) (fun a _ _ ↦ WA₀ a)
      WF₁ (fun a _ _ ↦ VA₁ a) (fun a _ _ ↦ WA₁ a) :=
  Q.actionLMatrixGaugeEquiv_embedded_endpoints_of_locallyRigid hχ VF WF hF emb₀ emb₁
    hA₀ hA₁ hEnd₀ hEnd₁ hAct₀ hAct₁
    (realizedSingleBlockLSymbols_subset_coupledPentagon VF WF hF hFmove)
    locallyRigidSingleBlockLSymbols_repS3

/-- **Unconditional necessity of `ActionLMatrixGaugeEquiv` for `Rep(S₃)` fixed-`F` pointwise
exact-MPS phases** (`m = ![1, 2, 1]`).
Source: GLM23, `arXiv:2203.12563v3`, §5, `sec:examples` (`Rep(S₃)`, lines 1551, 1939–1940). -/
theorem IsSameFusionMPOPointwiseExactMPSPhaseWithF.actionLMatrixGaugeEquiv_repS3
    {d₀ d₁ D₀ D₁ : ℕ} [NeZero D₀] [NeZero D₁] {χ₀ χ₁ : Fin 3 → ℕ}
    {A₀ : MPSTensor d₀ D₀} {A₁ : MPSTensor d₁ D₁}
    {O₀ : ∀ a : Fin 3, MPOTensor d₀ (χ₀ a)} {O₁ : ∀ a : Fin 3, MPOTensor d₁ (χ₁ a)}
    {WF₀ : ∀ a b c, Fin (repS3Fusion a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ}
    {WF₁ : ∀ a b c, Fin (repS3Fusion a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ}
    {VA₀ : ∀ a, Fin (![1, 2, 1] a) → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ}
    {WA₀ : ∀ a, Fin (![1, 2, 1] a) → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ}
    {VA₁ : ∀ a, Fin (![1, 2, 1] a) → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ}
    {WA₁ : ∀ a, Fin (![1, 2, 1] a) → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ}
    (hInj₀ : Kraus.IsInjective A₀) (hInj₁ : Kraus.IsInjective A₁)
    (hAct₀ : ∀ a, IsBiorthogonalDecomposition (actTensor (O₀ a) A₀)
      (fun _ : Fin (![1, 2, 1] a) ↦ A₀) (VA₀ a) (WA₀ a))
    (hAct₁ : ∀ a, IsBiorthogonalDecomposition (actTensor (O₁ a) A₁)
      (fun _ : Fin (![1, 2, 1] a) ↦ A₁) (VA₁ a) (WA₁ a))
    (hPhase : IsSameFusionMPOPointwiseExactMPSPhaseWithF repS3FSymbols A₀ A₁ O₀ O₁ WF₀ WF₁) :
    ActionLMatrixGaugeEquiv (D₀ := fun _ : Fin 1 ↦ D₀) (D₁ := fun _ : Fin 1 ↦ D₁)
      (M := fun a _ _ ↦ (![1, 2, 1] : Fin 3 → ℕ) a)
      WF₀ (fun a _ _ ↦ VA₀ a) (fun a _ _ ↦ WA₀ a) WF₁ (fun a _ _ ↦ VA₁ a) (fun a _ _ ↦ WA₁ a) :=
  hPhase.actionLMatrixGaugeEquiv_of_locallyRigid hInj₀ hInj₁ hAct₀ hAct₁
    locallyRigidSingleBlockLSymbols_repS3

end RepS3PhaseInvariance

end MPSTensor.MPOSymmetry
