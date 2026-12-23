/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionMultiBlockFrobeniusReciprocity

/-!
# Unit-channel scalars, multi-block zigzag identity, and pivotal matrix

Establishes the unit-channel scalar reduction, zigzag identity, and pivotal matrix factorization
on the entire coupled-pentagon locus `MultiBlockCoupledPentagonLocus F` of every fusion ring
`MPOTensor.IsFusionRing Nf e dual` with identity unit-channel action
`M e x y = if x = y then 1 else 0` and arbitrary `F : FusionFSymbols Nf` (no unitarity,
normalization, or pentagon assumed):

1. `exists_multiBlockMult_pos_of_isFusionRing`: every `(a, t)` admits some `z` with `0 < M a z t`.
2. `exists_multiBlockUnitScalars`: from `MultiBlockCoupledPentagon F L` at `(e, e, a)` and
   `(a, e, e)`, `L^{e,a}_{x,y} = λ_y c_L(a) I` and `L^{a,e}_{x,y} = λ_x c_R(a) I` with
   `λ_x = L^{e,e}_{x,x} ≠ 0` and `c_L(a), c_R(a) ≠ 0`.
3. `exists_multiBlockZigzag_gamma`: from `K_L * L_R = F` at `(a*, a, a*)`,
   `C_{a,y,x} (B_{a*,x,y})ᵀ = (λ_x / λ_y) γ_a I` with block-independent `γ_a ≠ 0` and `γ_e = 1`.
4. `MultiBlockWeakHopfData`, `pivotalMat`,
   `canonicalMultiBlockCointegralWeight_eq_pivotalMat` (`\widetilde U_{a,x,t} = γ_a⁻¹ G_{a,x,t}`),
   `sum_trace_pivotalMat` (`∑_x Tr(G_{a,x,t}) = γ_{a*}⁻¹`), and
   `canonicalMultiBlockGlobalDim_eq_sum_gamma` (`λ_t(L) = ∑_a γ_a⁻¹ γ_{a*}⁻¹`).

Source: Etingof–Nikshych–Ostrik 2005, *Ann. of Math.* 162, Thm. 2.3;
Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, §3 (`coupledpent`, lines 517–605).
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

noncomputable section

open MPOTensor
open scoped BigOperators Matrix

namespace MPSTensor.MPOSymmetry

-- `simp` would otherwise search for a nonemptiness instance of every index type it meets.
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero

local macro:70 lhs:term:70 " *ₘ " rhs:term:71 : term =>
  `(@HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid $lhs $rhs)

/-! ### Unit-channel scalars and zigzag identity -/

section UnitScalarsAndZigzag

variable {r s : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
  {M : Fin r → Fin s → Fin s → ℕ} {e : Fin r} {dual : Fin r → Fin r}

private def mbUnitIdx (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0) (z : Fin s) :
    Fin (M e z z) := ⟨0, by rw [hMe]; simp⟩

private theorem eq_mbUnitIdx (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    (z : Fin s) (u : Fin (M e z z)) : u = mbUnitIdx hMe z :=
  Fin.ext (by have := u.isLt; have h1 : M e z z = 1 := (by simp [hMe]); omega)

private theorem eq_of_fin_M_unit (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {x y : Fin s} (u : Fin (M e x y)) : x = y := by
  by_contra hne
  have h0 : M e x y = 0 := by rw [hMe]; simp [hne]
  exact absurd u.isLt (by omega)

private def mbμUnitLeft (hN : IsFusionRing Nf e dual) (a : Fin r) : Fin (Nf e a a) :=
  ⟨0, by rw [hN.unit_left]; simp⟩

private def mbμUnitRight (hN : IsFusionRing Nf e dual) (a : Fin r) : Fin (Nf a e a) :=
  ⟨0, by rw [hN.unit_right]; simp⟩

private def mbμDual (hN : IsFusionRing Nf e dual) (a : Fin r) : Fin (Nf a (dual a) e) :=
  ⟨0, by rw [hN.apply_unit]; simp⟩

private def mbμDual' (hN : IsFusionRing Nf e dual) (a : Fin r) : Fin (Nf (dual a) a e) :=
  ⟨0, by rw [hN.apply_unit, hN.dual_dual]; simp⟩

private theorem eq_of_fin_Nf_left (hN : IsFusionRing Nf e dual) {a v : Fin r}
    (μ : Fin (Nf e a v)) : v = a := by
  by_contra hne
  have h0 : Nf e a v = 0 := by rw [(hN.isFusionUnit a v).1]; simp [hne]
  exact absurd μ.isLt (by omega)

private theorem eq_of_fin_Nf_right (hN : IsFusionRing Nf e dual) {a v : Fin r}
    (μ : Fin (Nf a e v)) : v = a := by
  by_contra hne
  have h0 : Nf a e v = 0 := by rw [(hN.isFusionUnit a v).2]; simp [hne]
  exact absurd μ.isLt (by omega)

private theorem eq_mbμUnitLeft (hN : IsFusionRing Nf e dual) (a : Fin r) (μ : Fin (Nf e a a)) :
    μ = mbμUnitLeft hN a :=
  Fin.ext (by have := μ.isLt; have := hN.unit_left a; omega)

private theorem eq_mbμUnitRight (hN : IsFusionRing Nf e dual) (a : Fin r) (μ : Fin (Nf a e a)) :
    μ = mbμUnitRight hN a :=
  Fin.ext (by have := μ.isLt; have := hN.unit_right a; omega)

/-- For every fusion ring label `a` and MPS block `t`, an invertible multi-block `L`-symbol forces
some intermediate block `z` with `0 < M a z t` (from `M(a) M(a*) ≥ I`). -/
theorem exists_multiBlockMult_pos_of_isFusionRing (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {L : MultiBlockLSymbols Nf M} (hInv : IsInvertibleMultiBlockLSymbol L)
    (a : Fin r) (t : Fin s) : ∃ z : Fin s, 0 < M a z t := by
  have hcard := card_multiBlockFusionAction_eq_seq_of_isInvertible hInv a (dual a) t t
  have hpos : 0 < ∑ z : Fin s, M a z t * M (dual a) t z := by
    rw [← hcard]
    have hge := Finset.single_le_sum (f := fun c ↦ M c t t * Nf a (dual a) c)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ e)
    rw [hMe, hN.apply_unit] at hge; simp at hge; omega
  obtain ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  exact ⟨z, Nat.pos_of_ne_zero (left_ne_zero_of_mul hz)⟩

/-- Unit-channel scalar reduction from `MultiBlockCoupledPentagon F L` at `(e, e, a)` and
`(a, e, e)`: with `lam x = L^{e,e}_{x,x} ≠ 0`, every left and right unit block is scalar,
`L^{e,a}_{x,y} = lam y * cL a • I` and `L^{a,e}_{x,y} = lam x * cR a • I` with
`cL a, cR a ≠ 0`. -/
theorem exists_multiBlockUnitScalars (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0) (t₀ : Fin s)
    {F : FusionFSymbols Nf} {L : MultiBlockLSymbols Nf M} {K : MultiBlockLSymbolInv Nf M}
    (hLK : ∀ a b x y, L a b x y *ₘ K a b x y = 1)
    (hKL : ∀ a b x y, K a b x y *ₘ L a b x y = 1)
    (hPent : MultiBlockCoupledPentagon F L) :
    ∃ (lam : Fin s → ℂ) (cL cR : Fin r → ℂ),
      (∀ x, lam x ≠ 0) ∧ (∀ a, cL a ≠ 0) ∧ (∀ a, cR a ≠ 0) ∧
      (∀ a x y (k l : Fin (M a x y)),
        L e a x y ⟨y, mbUnitIdx hMe y, k⟩ ⟨a, l, mbμUnitLeft hN a⟩ =
          if k = l then lam y * cL a else 0) ∧
      (∀ a x y (k l : Fin (M a x y)),
        K e a x y ⟨a, k, mbμUnitLeft hN a⟩ ⟨y, mbUnitIdx hMe y, l⟩ =
          if k = l then (lam y * cL a)⁻¹ else 0) ∧
      (∀ a x y (i l : Fin (M a x y)),
        L a e x y ⟨x, i, mbUnitIdx hMe x⟩ ⟨a, l, mbμUnitRight hN a⟩ =
          if i = l then lam x * cR a else 0) ∧
      (∀ a x y (i l : Fin (M a x y)),
        K a e x y ⟨a, i, mbμUnitRight hN a⟩ ⟨x, l, mbUnitIdx hMe x⟩ =
          if i = l then (lam x * cR a)⁻¹ else 0) := by
  have hInv : IsInvertibleMultiBlockLSymbol L :=
    fun a b x y ↦ ⟨K a b x y, hLK a b x y, hKL a b x y⟩
  let lam : Fin s → ℂ := fun x ↦
    L e e x x ⟨x, mbUnitIdx hMe x, mbUnitIdx hMe x⟩ ⟨e, mbUnitIdx hMe x, mbμUnitLeft hN e⟩
  have hlam : ∀ x, lam x ≠ 0 := fun x ↦ by
    have h := congrFun (congrFun (hLK e e x x) ⟨x, mbUnitIdx hMe x, mbUnitIdx hMe x⟩)
      ⟨x, mbUnitIdx hMe x, mbUnitIdx hMe x⟩
    simp only [Matrix.mul_apply, Matrix.one_apply_eq, Fintype.sum_sigma, Fintype.sum_prod_type] at h
    rw [Finset.sum_eq_single e (fun v _ hv ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun μ _ ↦ (hv (eq_of_fin_Nf_left hN μ)).elim) (by simp),
      Finset.sum_eq_single (mbUnitIdx hMe x) (fun u _ hu ↦ (hu (eq_mbUnitIdx hMe x u)).elim)
        (by simp),
      Finset.sum_eq_single (mbμUnitLeft hN e) (fun μ _ hμ ↦ (hμ (eq_mbμUnitLeft hN e μ)).elim)
        (by simp)] at h
    exact left_ne_zero_of_mul_eq_one h
  let cL : Fin r → ℂ := fun a ↦
    F e e a a ⟨e, mbμUnitLeft hN e, mbμUnitLeft hN a⟩ ⟨a, mbμUnitLeft hN a, mbμUnitLeft hN a⟩
  let fR : Fin r → ℂ := fun a ↦
    F a e e a ⟨a, mbμUnitRight hN a, mbμUnitRight hN a⟩ ⟨e, mbμUnitLeft hN e, mbμUnitRight hN a⟩
  let EL : ∀ a x y, Matrix (Fin (M a x y)) (Fin (M a x y)) ℂ :=
    fun a x y k l ↦ L e a x y ⟨y, mbUnitIdx hMe y, k⟩ ⟨a, l, mbμUnitLeft hN a⟩
  let KL : ∀ a x y, Matrix (Fin (M a x y)) (Fin (M a x y)) ℂ :=
    fun a x y k l ↦ K e a x y ⟨a, k, mbμUnitLeft hN a⟩ ⟨y, mbUnitIdx hMe y, l⟩
  let ER : ∀ a x y, Matrix (Fin (M a x y)) (Fin (M a x y)) ℂ :=
    fun a x y i l ↦ L a e x y ⟨x, i, mbUnitIdx hMe x⟩ ⟨a, l, mbμUnitRight hN a⟩
  let KR : ∀ a x y, Matrix (Fin (M a x y)) (Fin (M a x y)) ℂ :=
    fun a x y i l ↦ K a e x y ⟨a, i, mbμUnitRight hN a⟩ ⟨x, l, mbUnitIdx hMe x⟩
  have hEL : ∀ a x y, EL a x y = (lam y * cL a) • 1 ∧ EL a x y * KL a x y = 1 := fun a x y ↦ by
    have h1 : EL a x y * KL a x y = 1 := by
      ext k l; have h := congrFun (congrFun (hLK e a x y) ⟨y, mbUnitIdx hMe y, k⟩)
        ⟨y, mbUnitIdx hMe y, l⟩
      simp only [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sigma, Fintype.sum_prod_type] at h
      rw [Finset.sum_eq_single a (fun v _ hv ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun μ _ ↦ (hv (eq_of_fin_Nf_left hN μ)).elim) (by simp)] at h
      rw [Matrix.mul_apply, Matrix.one_apply]
      refine Eq.trans ?_ (by simpa [Sigma.mk.inj_iff, Prod.mk.injEq] using h)
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.sum_eq_single (mbμUnitLeft hN a) (fun μ _ hμ ↦ (hμ (eq_mbμUnitLeft hN a μ)).elim)
        (by simp)]
    have h2 : KL a x y * EL a x y = 1 := by
      ext k l; have h := congrFun (congrFun (hKL e a x y) ⟨a, k, mbμUnitLeft hN a⟩)
        ⟨a, l, mbμUnitLeft hN a⟩
      simp only [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sigma, Fintype.sum_prod_type] at h
      rw [Finset.sum_eq_single y (fun z _ hz ↦ Finset.sum_eq_zero fun u _ ↦
            (hz (eq_of_fin_M_unit hMe u)).elim) (by simp),
        Finset.sum_eq_single (mbUnitIdx hMe y) (fun u _ hu ↦ (hu (eq_mbUnitIdx hMe y u)).elim)
          (by simp)] at h
      rw [Matrix.mul_apply, Matrix.one_apply]
      simpa [KL, EL, Sigma.mk.inj_iff, Prod.mk.injEq] using h
    have hSq : EL a x y * EL a x y = (lam y * cL a) • EL a x y := by
      ext k l
      have hP := hPent e e a a a x y y y (mbUnitIdx hMe y) (mbUnitIdx hMe y) k l
        (mbμUnitLeft hN a) (mbμUnitLeft hN a)
      rw [Finset.sum_eq_single e (fun v _ hv ↦ Finset.sum_eq_zero fun _ _ ↦
            Finset.sum_eq_zero fun η _ ↦ (hv (eq_of_fin_Nf_left hN η)).elim) (by simp),
        Finset.sum_eq_single (mbUnitIdx hMe y) (fun u _ hu ↦ (hu (eq_mbUnitIdx hMe y u)).elim)
          (by simp),
        Finset.sum_eq_single (mbμUnitLeft hN e) (fun η _ hη ↦ (hη (eq_mbμUnitLeft hN e η)).elim)
          (by simp),
        Finset.sum_eq_single (mbμUnitLeft hN a) (fun χ _ hχ ↦ (hχ (eq_mbμUnitLeft hN a χ)).elim)
          (by simp)] at hP
      rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]; dsimp only [EL, lam, cL]
      rw [← hP]; ring
    exact ⟨by rw [← Matrix.one_mul (EL a x y), ← h2, Matrix.mul_assoc, hSq, Matrix.mul_smul, h2],
      h1⟩
  have hcL : ∀ a, cL a ≠ 0 := fun a h0 ↦ by
    obtain ⟨z, hz⟩ := exists_multiBlockMult_pos_of_isFusionRing hN hMe hInv a t₀
    obtain ⟨hE, hEK⟩ := hEL a z t₀
    have h1 := congrFun (congrFun hEK ⟨0, hz⟩) ⟨0, hz⟩
    rw [hE, h0, mul_zero, zero_smul, Matrix.zero_mul] at h1; simp at h1
  have hER_raw : ∀ a x y, fR a • ER a x y = lam x • 1 ∧ ER a x y * KR a x y = 1 := fun a x y ↦ by
    have h1 : ER a x y * KR a x y = 1 := by
      ext i l; have h := congrFun (congrFun (hLK a e x y) ⟨x, i, mbUnitIdx hMe x⟩)
        ⟨x, l, mbUnitIdx hMe x⟩
      simp only [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sigma, Fintype.sum_prod_type] at h
      rw [Finset.sum_eq_single a (fun v _ hv ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun μ _ ↦ (hv (eq_of_fin_Nf_right hN μ)).elim) (by simp)] at h
      rw [Matrix.mul_apply, Matrix.one_apply]
      refine Eq.trans ?_ (by simpa [Sigma.mk.inj_iff, Prod.mk.injEq] using h)
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.sum_eq_single (mbμUnitRight hN a) (fun μ _ hμ ↦ (hμ (eq_mbμUnitRight hN a μ)).elim)
        (by simp)]
    have h2 : KR a x y * ER a x y = 1 := by
      ext i l; have h := congrFun (congrFun (hKL a e x y) ⟨a, i, mbμUnitRight hN a⟩)
        ⟨a, l, mbμUnitRight hN a⟩
      simp only [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sigma, Fintype.sum_prod_type] at h
      rw [Finset.sum_eq_single x (fun z _ hz ↦ Finset.sum_eq_zero fun _ _ ↦
            Finset.sum_eq_zero fun u _ ↦ (hz (eq_of_fin_M_unit hMe u).symm).elim) (by simp)] at h
      rw [Matrix.mul_apply, Matrix.one_apply]
      refine Eq.trans ?_ (by simpa [Sigma.mk.inj_iff, Prod.mk.injEq] using h)
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.sum_eq_single (mbUnitIdx hMe x) (fun u _ hu ↦ (hu (eq_mbUnitIdx hMe x u)).elim)
        (by simp)]
    have hSq : fR a • (ER a x y * ER a x y) = lam x • ER a x y := by
      ext i l
      have hP := hPent a e e a e x y x x i (mbUnitIdx hMe x) (mbUnitIdx hMe x) l
        (mbμUnitLeft hN e) (mbμUnitRight hN a)
      rw [Finset.sum_eq_single a (fun v _ hv ↦ Finset.sum_eq_zero fun _ _ ↦
            Finset.sum_eq_zero fun η _ ↦ (hv (eq_of_fin_Nf_right hN η)).elim) (by simp),
        Finset.sum_eq_single (mbUnitIdx hMe x) (fun u _ hu ↦ (hu (eq_mbUnitIdx hMe x u)).elim)
          (by simp)] at hP
      have hinner : ∀ n : Fin (M a x y),
          (∑ η : Fin (Nf a e a), ∑ χ : Fin (Nf a e a),
            L a e x y ⟨x, i, mbUnitIdx hMe x⟩ ⟨a, n, η⟩ *
              L a e x y ⟨x, n, mbUnitIdx hMe x⟩ ⟨a, l, χ⟩ *
              F a e e a ⟨a, η, χ⟩ ⟨e, mbμUnitLeft hN e, mbμUnitRight hN a⟩) =
          ER a x y i n * ER a x y n l * fR a := fun n ↦ by
        rw [Finset.sum_eq_single (mbμUnitRight hN a)
              (fun η _ hη ↦ (hη (eq_mbμUnitRight hN a η)).elim) (by simp),
          Finset.sum_eq_single (mbμUnitRight hN a)
              (fun χ _ hχ ↦ (hχ (eq_mbμUnitRight hN a χ)).elim) (by simp)]
      simp_rw [hinner] at hP
      rw [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum, Matrix.smul_apply,
        smul_eq_mul]
      calc _ = ∑ n, ER a x y i n * ER a x y n l * fR a := Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = _ := by rw [hP]
    exact ⟨by
      have h := congrArg (KR a x y * ·) hSq
      rw [Matrix.mul_smul, ← Matrix.mul_assoc, h2, Matrix.one_mul, Matrix.mul_smul, h2] at h
      exact h, h1⟩
  have hfR : ∀ a, fR a ≠ 0 := fun a h0 ↦ by
    obtain ⟨z, hz⟩ := exists_multiBlockMult_pos_of_isFusionRing hN hMe hInv a t₀
    have h1 := congrFun (congrFun (hER_raw a z t₀).1 ⟨0, hz⟩) ⟨0, hz⟩
    rw [h0, zero_smul] at h1; simp only [Matrix.zero_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one] at h1; exact hlam z h1.symm
  let cR : Fin r → ℂ := fun a ↦ (fR a)⁻¹
  have hcR : ∀ a, cR a ≠ 0 := fun a ↦ inv_ne_zero (hfR a)
  have hER : ∀ a x y, ER a x y = (lam x * cR a) • 1 := fun a x y ↦ by
    have h := congrArg (cR a • ·) (hER_raw a x y).1
    rw [smul_smul, inv_mul_cancel₀ (hfR a), one_smul, smul_smul, mul_comm] at h; exact h
  refine ⟨lam, cL, cR, hlam, hcL, hcR, ?_, ?_, ?_, ?_⟩
  · intro a x y k l
    simpa [EL, Matrix.smul_apply, Matrix.one_apply] using congrFun (congrFun (hEL a x y).1 k) l
  · intro a x y k l
    have h := (hEL a x y).2; rw [(hEL a x y).1, Matrix.smul_mul, Matrix.one_mul] at h
    have hinv : KL a x y = (lam y * cL a)⁻¹ • 1 := by
      have h' := congrArg ((lam y * cL a)⁻¹ • ·) h
      rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero (hlam y) (hcL a)), one_smul] at h'
    simpa [KL, Matrix.smul_apply, Matrix.one_apply] using congrFun (congrFun hinv k) l
  · intro a x y i l
    simpa [ER, Matrix.smul_apply, Matrix.one_apply] using congrFun (congrFun (hER a x y) i) l
  · intro a x y i l
    have h := (hER_raw a x y).2; rw [hER a x y, Matrix.smul_mul, Matrix.one_mul] at h
    have hinv : KR a x y = (lam x * cR a)⁻¹ • 1 := by
      have h' := congrArg ((lam x * cR a)⁻¹ • ·) h
      rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero (hlam x) (hcR a)), one_smul] at h'
    simpa [KR, Matrix.smul_apply, Matrix.one_apply] using congrFun (congrFun hinv i) l

/-- Reindexing identity expressing `B_{a*, x, v}` directly as a `K^{a*, a}_{x, x}` entry. -/
theorem multiBlockPairB_dual_eq_K (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    (K : MultiBlockLSymbolInv Nf M) (a : Fin r) (x v : Fin s)
    (j : Fin (M (dual a) v x)) (m : Fin (M a x v)) :
    multiBlockPairB hN hMe K (dual a) x v (multiBlockDualCast hN a x v m) j =
      K (dual a) a x x ⟨e, ⟨0, by rw [hMe]; simp⟩,
        ⟨0, by rw [hN.apply_unit, hN.dual_dual]; simp⟩⟩ ⟨v, j, m⟩ := by
  have haux : ∀ (a' : Fin r) (ha : a' = a) (ν : Fin (Nf (dual a) a' e)) (m' : Fin (M a' x v)),
      K (dual a) a' x x ⟨e, ⟨0, by rw [hMe]; simp⟩, ν⟩ ⟨v, j, m'⟩ =
        K (dual a) a x x ⟨e, ⟨0, by rw [hMe]; simp⟩,
          ⟨0, by rw [hN.apply_unit, hN.dual_dual]; simp⟩⟩
        ⟨v, j, finCongr (congrArg (fun d ↦ M d x v) ha) m'⟩ := by
    intro a' ha; subst ha; intro ν m'
    have hν : ν = ⟨0, by rw [hN.apply_unit, hN.dual_dual]; simp⟩ := Fin.ext (by
      have h1 : Nf (dual a') a' e = 1 := by rw [hN.apply_unit, hN.dual_dual]; simp
      have := ν.isLt; omega)
    subst hν; rfl
  simpa [multiBlockDualCast, multiBlockPairB] using
    haux (dual (dual a)) (hN.dual_dual a) ⟨0, by rw [hN.apply_unit]; simp⟩
      (multiBlockDualCast hN a x v m)

/-- **Multi-block zigzag identity:** evaluating `K_L * L_R = F` at `(a*, a, a*)` on `v = e, f = e`
yields block-independent scalars `γ_a ≠ 0` (`γ_e = 1`) such that
`C_{a,y,x} (B_{a*,x,y})ᵀ = (lam x / lam y) γ_a • I`. -/
theorem exists_multiBlockZigzag_gamma (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0) (t₀ : Fin s)
    {F : FusionFSymbols Nf} {L : MultiBlockLSymbols Nf M} {K : MultiBlockLSymbolInv Nf M}
    (hLK : ∀ a b x y, L a b x y *ₘ K a b x y = 1)
    (hKL : ∀ a b x y, K a b x y *ₘ L a b x y = 1)
    (hPent : MultiBlockCoupledPentagon F L)
    (lam : Fin s → ℂ) (cL cR : Fin r → ℂ)
    (hlam : ∀ x, lam x ≠ 0) (hcL : ∀ a, cL a ≠ 0) (hcR : ∀ a, cR a ≠ 0)
    (hKL_u : ∀ a x y (k l : Fin (M a x y)),
      K e a x y ⟨a, k, mbμUnitLeft hN a⟩ ⟨y, mbUnitIdx hMe y, l⟩ =
        if k = l then (lam y * cL a)⁻¹ else 0)
    (hLR_u : ∀ a x y (i l : Fin (M a x y)),
      L a e x y ⟨x, i, mbUnitIdx hMe x⟩ ⟨a, l, mbμUnitRight hN a⟩ =
        if i = l then lam x * cR a else 0) :
    ∃ γ : Fin r → ℂ, (∀ a, γ a ≠ 0) ∧ γ e = 1 ∧
      ∀ (a : Fin r) (x y : Fin s) (i₁ i₂ : Fin (M a x y)),
        (∑ j : Fin (M (dual a) y x),
          multiBlockPairC hN hMe L a y x i₁ j *
            multiBlockPairB hN hMe K (dual a) x y (multiBlockDualCast hN a x y i₂) j) =
          if i₁ = i₂ then lam x * (lam y)⁻¹ * γ a else 0 := by
  have hL : L ∈ MultiBlockCoupledPentagonLocus F :=
    ⟨fun a b x y ↦ ⟨K a b x y, hLK a b x y, hKL a b x y⟩, hPent⟩
  let γ : Fin r → ℂ := fun a ↦
    cL (dual a) * (cR (dual a))⁻¹ *
      F (dual a) a (dual a) (dual a)
        ⟨e, mbμDual' hN a, mbμUnitLeft hN (dual a)⟩
        ⟨e, mbμDual hN a, mbμUnitRight hN (dual a)⟩
  have hBT_C : ∀ (a : Fin r) (x y : Fin s) (l₁ l₂ : Fin (M (dual a) y x)),
      (∑ i : Fin (M a x y),
        multiBlockPairB hN hMe K (dual a) x y (multiBlockDualCast hN a x y i) l₂ *
          multiBlockPairC hN hMe L a y x i l₁) =
      if l₁ = l₂ then lam x * (lam y)⁻¹ * γ a else 0 := by
    intro a x y l₁ l₂
    let b := dual a
    have hLCI_RC : multiBlockLeftComposeInv K b a b y x *ₘ multiBlockRightCompose L b a b y x =
        multiBlockFBlock (M := M) F b a b y x := by
      rw [← (multiBlockCoupledPentagon_iff_leftCompose_mul_fBlock F L).mp hPent b a b y x,
        ← Matrix.mul_assoc, multiBlockLeftCompose_inv_mul hKL, Matrix.one_mul]
    let qL : FusionLeftMultiplicity Nf b a b b := ⟨e, mbμDual' hN a, mbμUnitLeft hN b⟩
    let qR : FusionRightMultiplicity Nf b a b b := ⟨e, mbμDual hN a, mbμUnitRight hN b⟩
    have h := congrFun (congrFun hLCI_RC ⟨b, l₁, qL⟩) ⟨b, l₂, qR⟩
    simp only [Matrix.mul_apply, multiBlockLeftComposeInv, multiBlockRightCompose,
      multiBlockFBlock, Fintype.sum_sigma, Fintype.sum_prod_type, ↓reduceDIte, qL, qR] at h
    rw [Finset.sum_eq_single y (fun z _ hz ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
            mul_eq_zero_of_right _ (Finset.sum_eq_zero fun u _ ↦
              (hz (eq_of_fin_M_unit hMe u).symm).elim)) (by simp),
      Finset.sum_eq_single x (fun w _ hw ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
            mul_eq_zero_of_left (Finset.sum_eq_zero fun u _ ↦
              (hw (eq_of_fin_M_unit hMe u)).elim) _) (by simp)] at h
    have hterm : ∀ (i : Fin (M b y x)) (j : Fin (M a x y)) (k : Fin (M b y x)),
        (∑ n : Fin (M e x x), K e b y x ⟨b, l₁, mbμUnitLeft hN b⟩ ⟨x, n, k⟩ *
          K b a x x ⟨e, n, mbμDual' hN a⟩ ⟨y, i, j⟩) *
        (∑ l : Fin (M e y y), L a b y y ⟨x, j, k⟩ ⟨e, l, mbμDual hN a⟩ *
          L b e y x ⟨y, i, l⟩ ⟨b, l₂, mbμUnitRight hN b⟩) =
        ((if l₁ = k then (lam x * cL b)⁻¹ else 0) *
          multiBlockPairB hN hMe K b x y (multiBlockDualCast hN a x y j) i) *
        (multiBlockPairC hN hMe L a y x j k *
          (if i = l₂ then lam y * cR b else 0)) := fun i j k ↦ by
      rw [Finset.sum_eq_single (mbUnitIdx hMe x) (fun u _ hu ↦ (hu (eq_mbUnitIdx hMe x u)).elim)
            (by simp),
        Finset.sum_eq_single (mbUnitIdx hMe y) (fun u _ hu ↦ (hu (eq_mbUnitIdx hMe y u)).elim)
            (by simp), hKL_u b y x l₁ k, hLR_u b y x i l₂]
      have hBcast : K b a x x ⟨e, mbUnitIdx hMe x, mbμDual' hN a⟩ ⟨y, i, j⟩ =
          multiBlockPairB hN hMe K b x y (multiBlockDualCast hN a x y j) i :=
        (multiBlockPairB_dual_eq_K hN hMe K a x y i j).symm
      rw [hBcast]; rfl
    simp_rw [hterm] at h
    rw [Finset.sum_eq_single l₂ (fun i _ hi ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ by simp [hi]) (by simp)] at h
    have hcollapse : (∑ j : Fin (M a x y), ∑ k : Fin (M b y x),
        ((if l₁ = k then (lam x * cL b)⁻¹ else 0) *
          multiBlockPairB hN hMe K b x y (multiBlockDualCast hN a x y j) l₂) *
        (multiBlockPairC hN hMe L a y x j k * (if l₂ = l₂ then lam y * cR b else 0))) =
        ((lam x * cL b)⁻¹ * (lam y * cR b)) *
          ∑ j : Fin (M a x y),
            multiBlockPairB hN hMe K b x y (multiBlockDualCast hN a x y j) l₂ *
              multiBlockPairC hN hMe L a y x j l₁ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single l₁ (fun k _ hk ↦ by simp [Ne.symm hk]) (by simp)]
      simp only [↓reduceIte]; ring
    rw [hcollapse] at h
    have hfac : ((lam x * cL b)⁻¹ * (lam y * cR b))⁻¹ =
        lam x * (lam y)⁻¹ * (cL b * (cR b)⁻¹) := by
      field_simp [hlam x, hlam y, hcL b, hcR b]
    have hmul := congrArg (((lam x * cL b)⁻¹ * (lam y * cR b))⁻¹ * ·) h
    rw [← mul_assoc, inv_mul_cancel₀ (mul_ne_zero (inv_ne_zero (mul_ne_zero (hlam x) (hcL b)))
      (mul_ne_zero (hlam y) (hcR b))), one_mul, hfac] at hmul
    rw [hmul]; by_cases hl : l₁ = l₂
    · subst hl; simp only [↓reduceIte, γ, b]; ring
    · simp [hl]
  have hC_BT : ∀ (a : Fin r) (x y : Fin s) (i₁ i₂ : Fin (M a x y)),
      (∑ j : Fin (M (dual a) y x),
        multiBlockPairC hN hMe L a y x i₁ j *
          multiBlockPairB hN hMe K (dual a) x y (multiBlockDualCast hN a x y i₂) j) =
      if i₁ = i₂ then lam x * (lam y)⁻¹ * γ a else 0 := by
    intro a x y i₁ i₂
    let Cmat := multiBlockPairC hN hMe L a y x
    let BT : Matrix (Fin (M (dual a) y x)) (Fin (M a x y)) ℂ :=
      fun j i ↦ multiBlockPairB hN hMe K (dual a) x y (multiBlockDualCast hN a x y i) j
    obtain ⟨Ci, hCCi, _⟩ := exists_multiBlockPairC_inv hN hMe hL a y x
    have h1 : BT *ₘ Cmat = (lam x * (lam y)⁻¹ * γ a) • 1 := Matrix.ext fun l₂ l₁ ↦ by
      simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, eq_comm] using
        hBT_C a x y l₁ l₂
    have h2 : Cmat *ₘ BT = (lam x * (lam y)⁻¹ * γ a) • 1 := by
      calc Cmat *ₘ BT = Cmat *ₘ ((BT *ₘ Cmat) *ₘ Ci) := by
            rw [Matrix.mul_assoc BT, hCCi, Matrix.mul_one]
        _ = (lam x * (lam y)⁻¹ * γ a) • (Cmat *ₘ Ci) := by
            rw [h1, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
        _ = (lam x * (lam y)⁻¹ * γ a) • 1 := by rw [hCCi]
    have h2' := congrFun (congrFun h2 i₁) i₂
    rw [Matrix.mul_apply] at h2'
    simpa [Matrix.smul_apply, Matrix.one_apply, Cmat, BT] using h2'
  have hγ_ne : ∀ a, γ a ≠ 0 := fun a h0 ↦ by
    obtain ⟨z, hz⟩ := exists_multiBlockMult_pos_of_isFusionRing hN hMe hL.1 a t₀
    obtain ⟨Ci, _, hCiC⟩ := exists_multiBlockPairC_inv hN hMe hL a t₀ z
    obtain ⟨Bi, hBBi, _⟩ := exists_multiBlockPairB_inv hN hMe hLK hKL hPent (dual a) z t₀
    let BT : Matrix (Fin (M (dual a) t₀ z)) (Fin (M a z t₀)) ℂ :=
      fun j i ↦ multiBlockPairB hN hMe K (dual a) z t₀ (multiBlockDualCast hN a z t₀ i) j
    have hzero : multiBlockPairC hN hMe L a t₀ z *ₘ BT = 0 := Matrix.ext fun i₁ i₂ ↦ by
      rw [Matrix.mul_apply]; simpa [BT, h0] using hC_BT a z t₀ i₁ i₂
    have hBT0 : BT = 0 := by
      have h := congrArg (Ci *ₘ ·) hzero
      rwa [← Matrix.mul_assoc, hCiC, Matrix.one_mul, Matrix.mul_zero] at h
    have hB0 : multiBlockPairB hN hMe K (dual a) z t₀ = 0 := Matrix.ext fun i' j ↦ by
      have hi := congrFun (congrFun hBT0 j) ((multiBlockDualCast hN a z t₀).symm i')
      simpa [BT] using hi
    have h1 := congrFun (congrFun hBBi ((multiBlockDualCast hN a z t₀) ⟨0, hz⟩))
      ((multiBlockDualCast hN a z t₀) ⟨0, hz⟩)
    rw [hB0, Matrix.zero_mul] at h1; simp at h1
  have hγe : γ e = 1 := by
    have h1 := hC_BT e t₀ t₀ (mbUnitIdx hMe t₀) (mbUnitIdx hMe t₀)
    have hMde : M (dual e) t₀ t₀ = 1 := by rw [hN.dual_unit, hMe]; simp
    let je : Fin (M (dual e) t₀ t₀) := ⟨0, by omega⟩
    have hje : ∀ j : Fin (M (dual e) t₀ t₀), j = je := fun j ↦ Fin.ext (by have := j.isLt; omega)
    rw [Finset.sum_eq_single je (fun j _ hj ↦ (hj (hje j)).elim) (by simp)] at h1
    simp only [↓reduceIte, mul_inv_cancel₀ (hlam t₀), one_mul] at h1
    have hKL_e := congrFun (congrFun (hKL e (dual e) t₀ t₀)
      ⟨e, mbUnitIdx hMe t₀, mbμDual hN e⟩) ⟨e, mbUnitIdx hMe t₀, mbμDual hN e⟩
    simp only [Matrix.mul_apply, Matrix.one_apply_eq, Fintype.sum_sigma, Fintype.sum_prod_type]
      at hKL_e
    rw [Finset.sum_eq_single t₀ (fun z _ hz ↦ Finset.sum_eq_zero fun i _ ↦
          (hz (eq_of_fin_M_unit hMe i)).elim) (by simp),
      Finset.sum_eq_single (mbUnitIdx hMe t₀) (fun i _ hi ↦ (hi (eq_mbUnitIdx hMe t₀ i)).elim)
        (by simp),
      Finset.sum_eq_single je (fun j _ hj ↦ (hj (hje j)).elim) (by simp)] at hKL_e
    have hBeq : multiBlockPairB hN hMe K (dual e) t₀ t₀
        (multiBlockDualCast hN e t₀ t₀ (mbUnitIdx hMe t₀)) je =
        multiBlockPairB hN hMe K e t₀ t₀ je (mbUnitIdx hMe t₀) := by
      have hde : ∀ (e' : Fin r) (he : e' = e) (i' : Fin (M (dual e') t₀ t₀))
          (j' : Fin (M e' t₀ t₀)),
          multiBlockPairB hN hMe K e' t₀ t₀ i' j' =
            multiBlockPairB hN hMe K e t₀ t₀
              (finCongr (congrArg (fun d ↦ M (dual d) t₀ t₀) he) i')
              (finCongr (congrArg (fun d ↦ M d t₀ t₀) he) j') := by rintro _ rfl _ _; rfl
      rw [hde (dual e) hN.dual_unit]
      exact congrArg₂ (multiBlockPairB hN hMe K e t₀ t₀)
        (Fin.ext (by simp [multiBlockDualCast, mbUnitIdx, je]))
        (Fin.ext (by simp [je, mbUnitIdx]))
    rw [hBeq] at h1
    calc γ e = multiBlockPairC hN hMe L e t₀ t₀ (mbUnitIdx hMe t₀) je *
            multiBlockPairB hN hMe K e t₀ t₀ je (mbUnitIdx hMe t₀) := h1.symm
      _ = 1 := by rw [mul_comm]; exact hKL_e
  exact ⟨γ, hγ_ne, hγe, hC_BT⟩

end UnitScalarsAndZigzag

/-! ### Bundled weak-Hopf data, pivotal matrix, and global dimension formula -/

/-- Bundled weak-Hopf algebra, pairing-block, unit-scalar, and zigzag data for a coupled-pentagon
solution `L ∈ MultiBlockCoupledPentagonLocus F` on a fusion ring with `t₀ : Fin s`. -/
structure MultiBlockWeakHopfData {r s : ℕ} (Nf : Fin r → Fin r → Fin r → ℕ)
    (M : Fin r → Fin s → Fin s → ℕ) (e : Fin r) (dual : Fin r → Fin r)
    (F : FusionFSymbols Nf) (L : MultiBlockLSymbols Nf M) (K : MultiBlockLSymbolInv Nf M) where
  hN : IsFusionRing Nf e dual
  hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0
  t₀ : Fin s
  hLK : ∀ a b x y, L a b x y *ₘ K a b x y = 1
  hKL : ∀ a b x y, K a b x y *ₘ L a b x y = 1
  hPent : MultiBlockCoupledPentagon F L
  Ci : ∀ a x z, Matrix (Fin (M (dual a) x z)) (Fin (M a z x)) ℂ
  hCCi : ∀ a x z, multiBlockPairC hN hMe L a x z *ₘ Ci a x z = 1
  hCiC : ∀ a x z, Ci a x z *ₘ multiBlockPairC hN hMe L a x z = 1
  Bi : ∀ a x z, Matrix (Fin (M a z x)) (Fin (M (dual a) x z)) ℂ
  hBBi : ∀ a x z, multiBlockPairB hN hMe K a x z *ₘ Bi a x z = 1
  hBiB : ∀ a x z, Bi a x z *ₘ multiBlockPairB hN hMe K a x z = 1
  lam : Fin s → ℂ
  cL : Fin r → ℂ
  cR : Fin r → ℂ
  hlam : ∀ x, lam x ≠ 0
  hcL : ∀ a, cL a ≠ 0
  hcR : ∀ a, cR a ≠ 0
  hLL_u : ∀ a x y (k l : Fin (M a x y)),
    L e a x y ⟨y, ⟨0, by rw [hMe]; simp⟩, k⟩ ⟨a, l, ⟨0, by rw [hN.unit_left]; simp⟩⟩ =
      if k = l then lam y * cL a else 0
  hKL_u : ∀ a x y (k l : Fin (M a x y)),
    K e a x y ⟨a, k, ⟨0, by rw [hN.unit_left]; simp⟩⟩ ⟨y, ⟨0, by rw [hMe]; simp⟩, l⟩ =
      if k = l then (lam y * cL a)⁻¹ else 0
  hLR_u : ∀ a x y (i l : Fin (M a x y)),
    L a e x y ⟨x, i, ⟨0, by rw [hMe]; simp⟩⟩ ⟨a, l, ⟨0, by rw [hN.unit_right]; simp⟩⟩ =
      if i = l then lam x * cR a else 0
  hKR_u : ∀ a x y (i l : Fin (M a x y)),
    K a e x y ⟨a, i, ⟨0, by rw [hN.unit_right]; simp⟩⟩ ⟨x, l, ⟨0, by rw [hMe]; simp⟩⟩ =
      if i = l then (lam x * cR a)⁻¹ else 0
  γ : Fin r → ℂ
  hγ : ∀ a, γ a ≠ 0
  hγe : γ e = 1
  hZigzag : ∀ a x y (i₁ i₂ : Fin (M a x y)),
    (∑ j : Fin (M (dual a) y x),
      multiBlockPairC hN hMe L a y x i₁ j *
        multiBlockPairB hN hMe K (dual a) x y (multiBlockDualCast hN a x y i₂) j) =
      if i₁ = i₂ then lam x * (lam y)⁻¹ * γ a else 0

/-- Construct `MultiBlockWeakHopfData` for any `L ∈ MultiBlockCoupledPentagonLocus F` and
`t₀ : Fin s`. -/
theorem exists_multiBlockWeakHopfData {r s : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    {M : Fin r → Fin s → Fin s → ℕ} {e : Fin r} {dual : Fin r → Fin r}
    (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0) (t₀ : Fin s)
    {F : FusionFSymbols Nf} {L : MultiBlockLSymbols Nf M}
    (hL : L ∈ MultiBlockCoupledPentagonLocus F) :
    ∃ K : MultiBlockLSymbolInv Nf M, Nonempty (MultiBlockWeakHopfData Nf M e dual F L K) := by
  choose K hLK hKL using hL.1
  choose Ci hCCi hCiC using fun a x z ↦ exists_multiBlockPairC_inv hN hMe hL a x z
  choose Bi hBBi hBiB using fun a x z ↦ exists_multiBlockPairB_inv hN hMe hLK hKL hL.2 a x z
  obtain ⟨lam, cL, cR, hlam, hcL, hcR, hLL_u, hKL_u, hLR_u, hKR_u⟩ :=
    exists_multiBlockUnitScalars hN hMe t₀ hLK hKL hL.2
  obtain ⟨γ, hγ, hγe, hZig⟩ :=
    exists_multiBlockZigzag_gamma hN hMe t₀ hLK hKL hL.2 lam cL cR hlam hcL hcR hKL_u hLR_u
  exact ⟨K, ⟨⟨hN, hMe, t₀, hLK, hKL, hL.2, Ci, hCCi, hCiC, Bi, hBBi, hBiB, lam, cL, cR, hlam,
    hcL, hcR, hLL_u, hKL_u, hLR_u, hKR_u, γ, hγ, hγe, hZig⟩⟩⟩

namespace MultiBlockWeakHopfData

variable {r s : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}
  {e : Fin r} {dual : Fin r → Fin r} {F : FusionFSymbols Nf}
  {L : MultiBlockLSymbols Nf M} {K : MultiBlockLSymbolInv Nf M}

/-- Membership in `MultiBlockCoupledPentagonLocus F`. -/
theorem mem_locus (hd : MultiBlockWeakHopfData Nf M e dual F L K) :
    L ∈ MultiBlockCoupledPentagonLocus F :=
  ⟨fun a b x y ↦ ⟨K a b x y, hd.hLK a b x y, hd.hKL a b x y⟩, hd.hPent⟩

/-- Reindexed dual pairing matrix `C_{a*, x, y}` with columns in `Fin (M a x y)`. -/
def pairCDual (hd : MultiBlockWeakHopfData Nf M e dual F L K) (a : Fin r) (x y : Fin s) :
    Matrix (Fin (M (dual a) y x)) (Fin (M a x y)) ℂ :=
  fun j i ↦ multiBlockPairC hd.hN hd.hMe L (dual a) x y j (multiBlockDualCast hd.hN a x y i)

/-- Reindexed inverse dual pairing matrix `C_{a*, x, y}⁻¹` with rows in `Fin (M a x y)`. -/
def pairCDualInv (hd : MultiBlockWeakHopfData Nf M e dual F L K) (a : Fin r) (x y : Fin s) :
    Matrix (Fin (M a x y)) (Fin (M (dual a) y x)) ℂ :=
  fun i j ↦ hd.Ci (dual a) x y (multiBlockDualCast hd.hN a x y i) j

theorem pairCDual_mul_inv (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (a : Fin r) (x y : Fin s) : hd.pairCDual a x y *ₘ hd.pairCDualInv a x y = 1 :=
  Matrix.ext fun j₁ j₂ ↦ by
    rw [Matrix.mul_apply]
    exact (Equiv.sum_comp (multiBlockDualCast hd.hN a x y) (fun t ↦
      multiBlockPairC hd.hN hd.hMe L (dual a) x y j₁ t * hd.Ci (dual a) x y t j₂)).trans
      (by simpa [Matrix.mul_apply] using congrFun (congrFun (hd.hCCi (dual a) x y) j₁) j₂)

theorem pairCDualInv_mul (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (a : Fin r) (x y : Fin s) : hd.pairCDualInv a x y *ₘ hd.pairCDual a x y = 1 :=
  Matrix.ext fun i₁ i₂ ↦ by
    simpa [pairCDual, pairCDualInv, Matrix.mul_apply, Matrix.one_apply,
      (multiBlockDualCast hd.hN a x y).injective.eq_iff] using
      congrFun (congrFun (hd.hCiC (dual a) x y) (multiBlockDualCast hd.hN a x y i₁))
        (multiBlockDualCast hd.hN a x y i₂)

/-- Reindexed dual right pairing matrix `B_{a*, x, y}` with rows in `Fin (M a x y)`. -/
def pairBDual (hd : MultiBlockWeakHopfData Nf M e dual F L K) (a : Fin r) (x y : Fin s) :
    Matrix (Fin (M a x y)) (Fin (M (dual a) y x)) ℂ :=
  fun i j ↦ multiBlockPairB hd.hN hd.hMe K (dual a) x y (multiBlockDualCast hd.hN a x y i) j

/-- Explicit zigzag relation `B_{a*, x, y} = (λ_x / λ_y) γ_a (C_{a, y, x}⁻¹)ᵀ`. -/
theorem pairBDual_eq_smul_Ci_transpose (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (a : Fin r) (x y : Fin s) :
    hd.pairBDual a x y = (hd.lam x * (hd.lam y)⁻¹ * hd.γ a) • (hd.Ci a y x)ᵀ := by
  have h1 : multiBlockPairC hd.hN hd.hMe L a y x *ₘ (hd.pairBDual a x y)ᵀ =
      (hd.lam x * (hd.lam y)⁻¹ * hd.γ a) • 1 := Matrix.ext fun i₁ i₂ ↦ by
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      pairBDual] using hd.hZigzag a x y i₁ i₂
  have h2 : (hd.pairBDual a x y)ᵀ = (hd.lam x * (hd.lam y)⁻¹ * hd.γ a) • hd.Ci a y x := by
    calc (hd.pairBDual a x y)ᵀ
        = hd.Ci a y x *ₘ (multiBlockPairC hd.hN hd.hMe L a y x *ₘ (hd.pairBDual a x y)ᵀ) := by
          rw [← Matrix.mul_assoc, hd.hCiC a y x, Matrix.one_mul]
      _ = _ := by rw [h1, Matrix.mul_smul, Matrix.mul_one]
  simpa [Matrix.transpose_smul, Matrix.transpose_transpose] using congrArg Matrix.transpose h2

/-- Direct dual formula `B_{a, y, x} = (λ_y / λ_x) γ_{a*} (C_{a*, x, y}⁻¹)ᵀ`. -/
theorem pairB_eq_smul_pairCDualInv_transpose (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (a : Fin r) (x y : Fin s) :
    multiBlockPairB hd.hN hd.hMe K a y x =
      (hd.lam y * (hd.lam x)⁻¹ * hd.γ (dual a)) • (hd.pairCDualInv a x y)ᵀ := by
  ext j i
  have haux : ∀ (a' : Fin r) (ha : a' = a) (j' : Fin (M (dual a') y x)) (i' : Fin (M a' x y)),
      multiBlockPairB hd.hN hd.hMe K a' y x j' i' =
        multiBlockPairB hd.hN hd.hMe K a y x
          (finCongr (congrArg (fun d ↦ M (dual d) y x) ha) j')
          (finCongr (congrArg (fun d ↦ M d x y) ha) i') := by rintro _ rfl _ _; rfl
  have h1 := congrFun (congrFun (hd.pairBDual_eq_smul_Ci_transpose (dual a) y x) j)
    (multiBlockDualCast hd.hN a x y i)
  dsimp only [pairBDual] at h1
  rw [haux (dual (dual a)) (hd.hN.dual_dual a)] at h1
  simpa [pairCDualInv, multiBlockDualCast, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]
    using h1

/-- Pivotal conjugation matrix `G_{a, x, y} = (λ_y / λ_x) C_{a, y, x} (C_{a*, x, y}⁻¹)ᵀ`. -/
def pivotalMat (hd : MultiBlockWeakHopfData Nf M e dual F L K) (a : Fin r) (x y : Fin s) :
    Matrix (Fin (M a x y)) (Fin (M a x y)) ℂ :=
  (hd.lam y * (hd.lam x)⁻¹) • (multiBlockPairC hd.hN hd.hMe L a y x *ₘ (hd.pairCDualInv a x y)ᵀ)

/-- Inverse pivotal matrix `G_{a, x, y}⁻¹ = (λ_x / λ_y) (C_{a*, x, y})ᵀ C_{a, y, x}⁻¹`. -/
def pivotalMatInv (hd : MultiBlockWeakHopfData Nf M e dual F L K) (a : Fin r) (x y : Fin s) :
    Matrix (Fin (M a x y)) (Fin (M a x y)) ℂ :=
  (hd.lam x * (hd.lam y)⁻¹) • ((hd.pairCDual a x y)ᵀ *ₘ hd.Ci a y x)

theorem pivotalMat_mul_inv (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (a : Fin r) (x y : Fin s) : hd.pivotalMat a x y * hd.pivotalMatInv a x y = 1 := by
  dsimp only [pivotalMat, pivotalMatInv]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    show hd.lam y * (hd.lam x)⁻¹ * (hd.lam x * (hd.lam y)⁻¹) = 1 by
      field_simp [hd.hlam x, hd.hlam y], one_smul]
  calc multiBlockPairC hd.hN hd.hMe L a y x *ₘ (hd.pairCDualInv a x y)ᵀ *ₘ
          ((hd.pairCDual a x y)ᵀ *ₘ hd.Ci a y x)
      = multiBlockPairC hd.hN hd.hMe L a y x *ₘ
          (((hd.pairCDual a x y *ₘ hd.pairCDualInv a x y)ᵀ) *ₘ hd.Ci a y x) := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hd.pairCDual_mul_inv, Matrix.transpose_one, Matrix.one_mul, hd.hCCi]

theorem pivotalMatInv_mul (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (a : Fin r) (x y : Fin s) : hd.pivotalMatInv a x y * hd.pivotalMat a x y = 1 := by
  dsimp only [pivotalMat, pivotalMatInv]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    show hd.lam x * (hd.lam y)⁻¹ * (hd.lam y * (hd.lam x)⁻¹) = 1 by
      field_simp [hd.hlam x, hd.hlam y], one_smul]
  calc (hd.pairCDual a x y)ᵀ *ₘ hd.Ci a y x *ₘ
          (multiBlockPairC hd.hN hd.hMe L a y x *ₘ (hd.pairCDualInv a x y)ᵀ)
      = (hd.pairCDual a x y)ᵀ *ₘ
          ((hd.Ci a y x *ₘ multiBlockPairC hd.hN hd.hMe L a y x) *ₘ (hd.pairCDualInv a x y)ᵀ) := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [hd.hCiC, Matrix.one_mul, ← Matrix.transpose_mul, hd.pairCDualInv_mul,
          Matrix.transpose_one]

/-- Exact identification of `canonicalMultiBlockCointegralWeight` with `γ_a⁻¹ • G_{a, x, t}`. -/
theorem canonicalMultiBlockCointegralWeight_eq_pivotalMat
    (hd : MultiBlockWeakHopfData Nf M e dual F L K) (a : Fin r) (x t : Fin s) :
    canonicalMultiBlockCointegralWeight hd.hN hd.hMe L a x t =
      (hd.γ a)⁻¹ • hd.pivotalMat a x t := by
  have hGram : canonicalMultiBlockGram hd.hN hd.hMe L a x t =
      hd.γ a • hd.pivotalMatInv a x t := by
    ext j₁ j₂
    have hK := canonicalMultiBlockInv_eq hd.hLK hd.hKL
    simp only [canonicalMultiBlockGram, hK, pivotalMatInv, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hB := congrFun (congrFun (hd.pairBDual_eq_smul_Ci_transpose a x t) j₂) i
    simp only [pairBDual, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul] at hB
    rw [hB]; dsimp only [pairCDual]; ring
  refine Matrix.inv_eq_right_inv ?_
  rw [hGram, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (hd.hγ a), one_smul,
    hd.pivotalMatInv_mul]

/-- Exact block-summed pivotal trace: `∑_x Tr(G_{a, x, t}) = γ_{a*}⁻¹`. -/
theorem sum_trace_pivotalMat (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (a : Fin r) (t : Fin s) :
    (∑ x : Fin s, (hd.pivotalMat a x t).trace) = (hd.γ (dual a))⁻¹ := by
  have h1 : (∑ x : Fin s, ∑ i : Fin (M a x t), ∑ j : Fin (M (dual a) t x),
      multiBlockPairB hd.hN hd.hMe K a t x j i * multiBlockPairC hd.hN hd.hMe L a t x i j) = 1 := by
    simpa [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sigma, Fintype.sum_prod_type,
      multiBlockPairB, multiBlockPairC] using congrFun (congrFun (hd.hKL a (dual a) t t)
        ⟨e, ⟨0, by rw [hd.hMe]; simp⟩, ⟨0, by rw [hd.hN.apply_unit]; simp⟩⟩)
        ⟨e, ⟨0, by rw [hd.hMe]; simp⟩, ⟨0, by rw [hd.hN.apply_unit]; simp⟩⟩
  have htr : ∀ x : Fin s,
      (∑ i : Fin (M a x t), ∑ j : Fin (M (dual a) t x),
        multiBlockPairB hd.hN hd.hMe K a t x j i * multiBlockPairC hd.hN hd.hMe L a t x i j) =
      hd.γ (dual a) * (hd.pivotalMat a x t).trace := fun x ↦ by
    simp only [hd.pairB_eq_smul_pairCDualInv_transpose a x t, pivotalMat, Matrix.trace,
      Matrix.diag_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [htr, ← Finset.mul_sum] at h1
  exact mul_left_cancel₀ (hd.hγ (dual a)) (h1.trans (mul_inv_cancel₀ (hd.hγ (dual a))).symm)

/-- Exact `t`-independent formula `λ_t(L) = ∑_a γ_a⁻¹ γ_{a*}⁻¹` for every `t : Fin s`. -/
theorem canonicalMultiBlockGlobalDim_eq_sum_gamma (hd : MultiBlockWeakHopfData Nf M e dual F L K)
    (t : Fin s) :
    canonicalMultiBlockGlobalDim hd.hN hd.hMe L t =
      ∑ a : Fin r, (hd.γ a)⁻¹ * (hd.γ (dual a))⁻¹ := by
  unfold canonicalMultiBlockGlobalDim
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp_rw [hd.canonicalMultiBlockCointegralWeight_eq_pivotalMat a _ t, Matrix.trace_smul,
    smul_eq_mul, ← Finset.mul_sum, hd.sum_trace_pivotalMat]

end MultiBlockWeakHopfData
end MPSTensor.MPOSymmetry
