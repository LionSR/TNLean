/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionHopfAntipode

/-!
# Coalgebra anti-homomorphism, dual convolution, and explicit cointegrals on fusion rings

Develops the dual Hopf-algebraic machinery on `SingleBlockBlockAlg m` from `SingleBlockHopfData`
(`FusionHopfAntipode`) needed for the Larson–Radford trace collapse in `FusionHopfCointegral`:

1. `trace_mul_trace_pow_pred_of_pow_eq_one`: Weyl unitarian trick proving
   `0 ≤ (tr(h) * tr(h^(k-1))).re` whenever `h ^ k = 1` (`0 < k`).
2. `SingleBlockHopfData.antipodeInvLM` & `SingleBlockHopfData.coprod_antipode`:
   two-sided inverse `S⁻¹(X)_a = g_a⁻¹ S(X)_a g_a` and coalgebra anti-homomorphism
   `Δ_L(S(X)) = (S ⊗ S)(τ(Δ_L(X)))`, yielding dual convolution anti-multiplicativity
   `(f * g) ∘ S = (g ∘ S) * (f ∘ S)`.
3. `SingleBlockHopfData.leftCoint`, `rightCoint`, `thetaL`: explicit left and right cointegrals
   `λ(X) = ∑_a γ_a⁻¹ tr(g_a X_a)` and `ρ = λ ∘ S`, injective Fourier map
   `θ_L(f) = (id ⊗ f)Δ(Λ)` (`θ_L(λ) = 1`, `θ_L(ρ)_a = γ_{a*} γ_a⁻¹ g_a²`), cointegral
   uniqueness, and unimodularity `leftCoint_eq_rightCoint` (`λ = ρ`).

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, §3; Larson–Radford 1988,
*Amer. J. Math.* 110, §2.
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

noncomputable section

open MPOTensor MPSTensor MPTensor
open scoped BigOperators Matrix Kronecker

namespace MPSTensor.MPOSymmetry

local macro:70 lhs:term:70 " *ₘ " rhs:term:71 : term =>
  `(@HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid $lhs $rhs)

section WeylAndBasisTrace

/-- Coordinate functional `X ↦ (X_a)_{i,j}` as a `ℂ`-linear map on `SingleBlockBlockAlg m`. -/
def singleBlockDualCoordLM {r : ℕ} {m : Fin r → ℕ} (p : SingleBlockIdx m) :
    SingleBlockBlockAlg m →ₗ[ℂ] ℂ where
  toFun := singleBlockDual p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem singleBlockDualCoordLM_apply {r : ℕ} {m : Fin r → ℕ} (p : SingleBlockIdx m)
    (X : SingleBlockBlockAlg m) :
    singleBlockDualCoordLM p X = singleBlockDual p X := rfl

/-- Every nonzero complex number has a `k`-th root for `0 < k`. -/
theorem exists_pow_eq_of_ne_zero {c : ℂ} (hc : c ≠ 0) {k : ℕ} (hk : 0 < k) :
    ∃ α : ℂ, α ≠ 0 ∧ α ^ k = c := by
  refine ⟨Complex.exp (Complex.log c / k), Complex.exp_ne_zero _, ?_⟩
  rw [← Complex.exp_natCast_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hk.ne'),
    Complex.exp_log hc]

/-- **Weyl unitarian trick:** any complex matrix `h` with `h ^ k = 1` (`0 < k`) is similar to a
unitary matrix, hence satisfies `0 ≤ (tr(h) * tr(h^(k-1))).re`. -/
theorem trace_mul_trace_pow_pred_of_pow_eq_one {n k : ℕ} (hk : 0 < k)
    (h : Matrix (Fin n) (Fin n) ℂ) (hpow : h ^ k = 1) :
    0 ≤ (h.trace * (h ^ (k - 1)).trace).re := by
  have : NeZero k := ⟨hk.ne'⟩
  let H : Matrix (Fin n) (Fin n) ℂ := ∑ t : Fin k, (h ^ t.val)ᴴ * h ^ t.val
  have hHinj : Function.Injective (Matrix.toLin' H) :=
    (injective_iff_map_eq_zero _).mpr fun v hv ↦ by
      have hterm : ∀ t : Fin k, (dotProduct (star v) (((h ^ t.val)ᴴ * h ^ t.val) *ᵥ v)).re =
          ∑ i, ‖((h ^ t.val) *ᵥ v) i‖ ^ 2 := fun t ↦ by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
          star_star]; simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
      have h0 : ∑ t : Fin k, ∑ i, ‖((h ^ t.val) *ᵥ v) i‖ ^ 2 = 0 := by
        have hre : (dotProduct (star v) (H *ᵥ v)).re = 0 := by
          rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply] at hv; rw [hv, dotProduct_zero,
                                                                       Complex.zero_re]
        simpa only [H, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum, hterm] using hre
      have hz0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        sq_nonneg _)).mp h0 ⟨0, hk⟩ (Finset.mem_univ _)
      ext i; simpa [pow_zero, Matrix.one_mulVec] using
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hz0 i (Finset.mem_univ i)
  let eH := LinearEquiv.ofBijective (Matrix.toLin' H)
    ⟨hHinj, LinearMap.injective_iff_surjective.mp hHinj⟩
  let Hi : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix' eH.symm.toLinearMap
  have hHiH : Hi * H = 1 := Matrix.toLin'.injective (by
    simp only [Hi, Matrix.toLin'_apply', Matrix.mulVecLin_mul, Matrix.mulVecLin_one,
      LinearMap.mulVecLin_toMatrix']
    exact LinearMap.ext eH.symm_apply_apply)
  have hHHi : H * Hi = 1 := Matrix.toLin'.injective (by
    simp only [Hi, Matrix.toLin'_apply', Matrix.mulVecLin_mul, Matrix.mulVecLin_one,
      LinearMap.mulVecLin_toMatrix']
    exact LinearMap.ext eH.apply_symm_apply)
  have hHconj : hᴴ * H * h = H := by
    simp only [H, Matrix.mul_sum, Matrix.sum_mul]
    have hstep : ∀ t : Fin k, hᴴ * ((h ^ t.val)ᴴ * h ^ t.val) * h =
        (h ^ ((t + 1 : Fin k).val))ᴴ * h ^ ((t + 1 : Fin k).val) := fun t ↦ by
      have hpow_step : h ^ t.val * h = h ^ ((t + 1 : Fin k).val) := by
        rw [← pow_succ, show (t + 1 : Fin k).val = (t.val + 1) % k by
          change (t.val + 1 % k) % k = _; exact Nat.add_mod_mod _ _ _]
        by_cases hlt : t.val + 1 < k
        · rw [Nat.mod_eq_of_lt hlt]
        · have heq : t.val + 1 = k := by omega
          rw [heq, Nat.mod_self, hpow, pow_zero]
      rw [← hpow_step, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    simp_rw [hstep]
    exact Equiv.sum_comp (Equiv.addRight (1 : Fin k)) (fun t : Fin k ↦ (h ^ t.val)ᴴ * h ^ t.val)
  have hHh : H * h = (h ^ (k - 1))ᴴ * H := by
    have h1 : (h ^ (k - 1))ᴴ * hᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, ← pow_succ', Nat.sub_add_cancel hk, hpow,
        Matrix.conjTranspose_one]
    calc H * h = (h ^ (k - 1))ᴴ * (hᴴ * H * h) := by
          simp only [← Matrix.mul_assoc, h1, Matrix.one_mul]
      _ = (h ^ (k - 1))ᴴ * H := by rw [hHconj]
  have htr : h.trace = star ((h ^ (k - 1)).trace) := by
    calc h.trace = (Hi * (H * h)).trace := by rw [← Matrix.mul_assoc, hHiH, Matrix.one_mul]
      _ = (H * Hi * (h ^ (k - 1))ᴴ).trace := by
          rw [hHh, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
      _ = star ((h ^ (k - 1)).trace) := by rw [hHHi, Matrix.one_mul, Matrix.trace_conjTranspose]
  rw [htr, RCLike.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  exact sq_nonneg _

end WeylAndBasisTrace

/-! ### Coalgebra anti-homomorphism, dual convolution, and explicit cointegrals -/

namespace SingleBlockHopfData

variable {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
  {e : Fin r} {dual : Fin r → Fin r} {F : FusionFSymbols Nf}
  {L : SingleBlockLSymbols Nf m} {K : SingleBlockLSymbolInv Nf m}

/-- Basis-level coassociativity of `coprodCoeff`. -/
theorem coprodCoeff_coassoc (hd : SingleBlockHopfData Nf m e dual F L K)
    (X : SingleBlockBlockAlg m) (p q w : SingleBlockIdx m) :
    (∑ u : SingleBlockIdx m, hd.coprodCoeff X u w * hd.coprodCoeff (singleBlockUnit u) p q) =
      ∑ v : SingleBlockIdx m, hd.coprodCoeff X p v * hd.coprodCoeff (singleBlockUnit v) q w := by
  have hco := congrFun (congrFun (congrFun (congrFun (congrFun
    (singleBlockCoprod_coassoc hd.hLK hd.hKL hd.hPent X) p.1) q.1) w.1)
    (p.2.1, q.2.1, w.2.1)) (p.2.2, q.2.2, w.2.2)
  have hunit : ∀ x y v n n' i i' j j',
      singleBlockCoprod L K (singleBlockUnit ⟨v, n, n'⟩) x y ⟨0, i, j⟩ ⟨0, i', j'⟩ =
        ∑ η : Fin (Nf x y v),
          L x y ⟨0, i, j⟩ ⟨v, n, η⟩ * K x y ⟨v, n', η⟩ ⟨0, i', j'⟩ := by
    intro x y v n n' i i' j j'
    rw [singleBlockCoprod_apply, Finset.sum_eq_single v
      (fun _ _ hc ↦ by simp [singleBlockUnit, hc]) (by simp)]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_eq_single n (fun _ _ h ↦ by simp [singleBlockUnit, h]) (by simp),
      Finset.sum_eq_single n' (fun _ _ h ↦ by simp [singleBlockUnit, h]) (by simp)]
    simp [singleBlockUnit]
  have hL : (∑ u, hd.coprodCoeff X u w * hd.coprodCoeff (singleBlockUnit u) p q) =
      singleBlockCoprodLeft L K (singleBlockCoprod L K X) p.1 q.1 w.1
        (p.2.1, q.2.1, w.2.1) (p.2.2, q.2.2, w.2.2) := by
    rw [Fintype.sum_sigma]; simp only [Fintype.sum_prod_type, coprodCoeff, hunit, Finset.mul_sum,
      singleBlockCoprodLeft]
    refine Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans
      (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring))
  have hR : (∑ v, hd.coprodCoeff X p v * hd.coprodCoeff (singleBlockUnit v) q w) =
      singleBlockCoprodRight L K (singleBlockCoprod L K X) p.1 q.1 w.1
        (p.2.1, q.2.1, w.2.1) (p.2.2, q.2.2, w.2.2) := by
    rw [Fintype.sum_sigma]; simp only [Fintype.sum_prod_type, coprodCoeff, hunit, Finset.mul_sum,
      singleBlockCoprodRight]
    refine Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans
      (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring))
  rw [hL, hR]; exact hco

/-- Coproduct coefficients of the algebra unit `1`. -/
theorem coprodCoeff_one (hd : SingleBlockHopfData Nf m e dual F L K)
    (p q : SingleBlockIdx m) :
    hd.coprodCoeff 1 p q = singleBlockDual p 1 * singleBlockDual q 1 := by
  have h1 : singleBlockCoprod L K (1 : SingleBlockBlockAlg m) p.1 q.1 = 1 := by
    rw [singleBlockCoprod, singleBlockFusDiag_one, Matrix.mul_one, hd.hLK]
  simp only [coprodCoeff, h1, Matrix.one_apply, Sigma.mk.inj_iff, heq_eq_eq, true_and,
    Prod.mk.injEq, singleBlockDual, Pi.one_apply]
  by_cases h1 : p.2.1 = p.2.2 <;> by_cases h2 : q.2.1 = q.2.2 <;> simp [h1, h2]

/-- The antipode preserves `1`. -/
theorem antipode_one (hd : SingleBlockHopfData Nf m e dual F L K) :
    hd.antipodeLM 1 = 1 := funext fun a ↦ by simp [antipodeLM, hd.hCCi a]

/-- The antipode fixes the two-sided integral `Λ`. -/
theorem antipode_integral (hd : SingleBlockHopfData Nf m e dual F L K) :
    hd.antipodeLM (singleBlockIntegral e m) = singleBlockIntegral e m := funext fun a ↦ by
  by_cases ha : a = e
  · subst ha; simp [antipodeLM, singleBlockIntegral, hd.hN.dual_unit, hd.hCCi a]
  · have hda : dual a ≠ e := fun h ↦ ha (by rw [← hd.hN.dual_dual a, h, hd.hN.dual_unit])
    simp [antipodeLM, singleBlockIntegral, ha, hda]

/-- Explicit two-sided inverse `S⁻¹(X)_a = g_a⁻¹ S(X)_a g_a` of `antipodeLM`. -/
def antipodeInvLM (hd : SingleBlockHopfData Nf m e dual F L K) :
    Module.End ℂ (SingleBlockBlockAlg m) where
  toFun X a := hd.gMatInv a * hd.antipodeLM X a * hd.gMat a
  map_add' _ _ := funext fun _ ↦ by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := funext fun _ ↦ by simp

theorem antipodeInv_comp_antipode (hd : SingleBlockHopfData Nf m e dual F L K)
    (X : SingleBlockBlockAlg m) : hd.antipodeInvLM (hd.antipodeLM X) = X := funext fun a ↦ by
  change hd.gMatInv a * hd.antipodeLM (hd.antipodeLM X) a * hd.gMat a = X a
  rw [hd.antipode_sq X a, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hd.gMatInv_mul_gMat,
    Matrix.one_mul, Matrix.mul_assoc, hd.gMatInv_mul_gMat, Matrix.mul_one]

theorem antipode_comp_antipodeInv (hd : SingleBlockHopfData Nf m e dual F L K)
    (X : SingleBlockBlockAlg m) : hd.antipodeLM (hd.antipodeInvLM X) = X := by
  let Z : SingleBlockBlockAlg m := fun a ↦ hd.gMatInv a * X a * hd.gMat a
  have hS2Z : hd.antipodeLM (hd.antipodeLM Z) = X := funext fun a ↦ by
    rw [hd.antipode_sq Z a]; dsimp only [Z]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hd.gMat_mul_gMatInv, Matrix.one_mul,
      Matrix.mul_assoc, hd.gMat_mul_gMatInv, Matrix.mul_one]
  have hSinv : hd.antipodeInvLM X = hd.antipodeLM Z := funext fun a ↦ by
    change hd.gMatInv a * hd.antipodeLM X a * hd.gMat a = hd.antipodeLM Z a
    rw [← hS2Z, hd.antipode_sq (hd.antipodeLM Z) a, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hd.gMatInv_mul_gMat, Matrix.one_mul, Matrix.mul_assoc, hd.gMatInv_mul_gMat, Matrix.mul_one]
  rw [hSinv, hS2Z]

/-- **Coalgebra anti-homomorphism property of the antipode:**
`Δ_L(S(X)) = (S ⊗ S)(τ(Δ_L(X)))`. -/
theorem coprod_antipode (hd : SingleBlockHopfData Nf m e dual F L K) (X : SingleBlockBlockAlg m) :
    singleBlockCoprod L K (hd.antipodeLM X) =
      ∑ p, ∑ q, hd.coprodCoeff X p q •
        singleBlockSeqKron (hd.antipodeLM (singleBlockUnit q))
          (hd.antipodeLM (singleBlockUnit p)) := by
  let c := hd.coprodCoeff; let eU := singleBlockUnit (m := m); let S := hd.antipodeLM
  let Δ := singleBlockCoprod L K
  let conv : (SingleBlockBlockAlg m → SingleBlockPairAlg m) →
      (SingleBlockBlockAlg m → SingleBlockPairAlg m) →
      SingleBlockBlockAlg m → SingleBlockPairAlg m :=
    fun f g Y a b ↦ ∑ p, ∑ q, c Y p q • (f (eU p) a b * g (eU q) a b)
  let idC : SingleBlockBlockAlg m → SingleBlockPairAlg m :=
    fun Y _ _ ↦ singleBlockCounit e hd.hm Y • (1 : Matrix _ _ ℂ)
  let F1 : SingleBlockBlockAlg m → SingleBlockPairAlg m := fun Y ↦ Δ (S Y)
  let F2 : SingleBlockBlockAlg m → SingleBlockPairAlg m :=
    fun Y ↦ ∑ p, ∑ q, c Y p q • singleBlockSeqKron (S (eU q)) (S (eU p))
  have hstep1 : ∀ f g h Y, conv (conv f g) h Y = conv f (conv g h) Y := fun f g h Y ↦
    funext fun a ↦ funext fun b ↦ by
      have hL : conv (conv f g) h Y a b = ∑ p, ∑ q, ∑ w, (∑ u, c Y u w * c (eU u) p q) •
          (f (eU p) a b * g (eU q) a b * h (eU w) a b) := by
        simp only [conv, Matrix.sum_mul, Matrix.smul_mul, Finset.smul_sum, smul_smul]
        rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
          (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm), Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
          (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
            (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_smul.symm))
      have hR : conv f (conv g h) Y a b = ∑ p, ∑ q, ∑ w, (∑ v, c Y p v * c (eU v) q w) •
          (f (eU p) a b * g (eU q) a b * h (eU w) a b) := by
        simp only [conv, Matrix.mul_sum, Matrix.mul_smul, Finset.smul_sum, smul_smul,
          Matrix.mul_assoc]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
          (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
            (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_smul.symm))
      rw [hL, hR]; exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
        Finset.sum_congr rfl fun w _ ↦ by rw [hd.coprodCoeff_coassoc Y p q w]
  have hΔF1 : ∀ Y, conv Δ F1 Y = idC Y := fun Y ↦ funext fun a ↦ funext fun b ↦ by
    have h1 : conv Δ F1 Y a b =
        (singleBlockCoprodLM L K (∑ p, ∑ q, c Y p q • (eU p * S (eU q)))) a b := by
      simp only [conv, F1, map_sum, Finset.sum_apply, map_smul, Pi.smul_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        congrArg _ (singleBlockCoprod_mul hd.hKL _ _ a b).symm
    rw [h1, hd.antipode_right_axiom Y, map_smul, Pi.smul_apply]
    change singleBlockCounit e hd.hm Y • (L a b *ₘ singleBlockFusDiag Nf 1 a b *ₘ K a b) = _
    rw [singleBlockFusDiag_one, Matrix.mul_one, hd.hLK a b]
  have hF2Δ : ∀ Y, conv F2 Δ Y = idC Y := fun Y ↦ funext fun a ↦ funext fun b ↦ by
    let sk := fun (U V : SingleBlockBlockAlg m) ↦ singleBlockSeqKron U V a b
    have hKS1 : ∀ U V (α : ℂ), α • sk U V = sk (α • U) V :=
      fun _ _ _ ↦ Matrix.ext fun _ _ ↦ by simp [sk, singleBlockSeqKron, mul_assoc]
    have hKS2 : ∀ U V (α : ℂ), α • sk U V = sk U (α • V) :=
      fun _ _ _ ↦ Matrix.ext fun _ _ ↦ by simp [sk, singleBlockSeqKron, mul_left_comm]
    have hKSum1 : ∀ (f : SingleBlockIdx m → SingleBlockBlockAlg m) V,
        (∑ x, sk (f x) V) = sk (∑ x, f x) V := fun _ _ ↦
      Matrix.ext fun ⟨_, _, _⟩ ⟨_, _, _⟩ ↦ by
        simp [sk, singleBlockSeqKron, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
    have hKSum2 : ∀ U (f : SingleBlockIdx m → SingleBlockBlockAlg m),
        (∑ x, sk U (f x)) = sk U (∑ x, f x) := fun _ _ ↦
      Matrix.ext fun ⟨_, _, _⟩ ⟨_, _, _⟩ ↦ by
        simp [sk, singleBlockSeqKron, Matrix.sum_apply, Finset.sum_apply, Finset.mul_sum]
    have hstepA : conv F2 Δ Y a b = ∑ p, ∑ w, c Y p w • ∑ q, ∑ v, c (eU w) q v •
        (sk (S (eU q)) (S (eU p)) * Δ (eU v) a b) := by
      simp only [conv, F2, Finset.sum_apply, Pi.smul_apply, Matrix.sum_mul, Matrix.smul_mul,
        Finset.smul_sum, smul_smul, sk]; rw [Finset.sum_comm]
      have hre : ∀ v, (∑ u, ∑ p, ∑ q, (c Y u v * c (eU u) p q) •
          (sk (S (eU q)) (S (eU p)) * Δ (eU v) a b)) =
          ∑ p, ∑ w, ∑ q, (c Y p w * c (eU w) q v) •
            (sk (S (eU q)) (S (eU p)) * Δ (eU v) a b) := fun v ↦ by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm.trans ?_
        exact (Finset.sum_congr rfl fun q _ ↦ by
          rw [← Finset.sum_smul, hd.coprodCoeff_coassoc Y p q v, Finset.sum_smul]).trans
          Finset.sum_comm
      dsimp only [sk] at hre; simp_rw [hre]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)
    have hstepB : ∀ p w,
        (∑ q, ∑ v, c (eU w) q v • (sk (S (eU q)) (S (eU p)) * Δ (eU v) a b)) =
        sk 1 (S (eU p) * eU w) := fun p w ↦ by
      have hmul : ∀ q v, sk (S (eU q)) (S (eU p)) * Δ (eU v) a b =
          ∑ r, ∑ s, c (eU v) r s • sk (S (eU q) * eU r) (S (eU p) * eU s) := fun q v ↦ by
        change singleBlockSeqKron (S (eU q)) (S (eU p)) a b * singleBlockCoprod L K (eU v) a b = _
        rw [hd.coprod_eq_sum_seqKron (eU v) a b]
        simp only [Matrix.mul_sum, Matrix.mul_smul, singleBlockSeqKron_mul]; rfl
      simp_rw [hmul, Finset.smul_sum, smul_smul]
      have h1 : ∀ q, (∑ v, ∑ r, ∑ s, (c (eU w) q v * c (eU v) r s) •
            sk (S (eU q) * eU r) (S (eU p) * eU s)) =
          ∑ s, ∑ r, ∑ z, (c (eU w) z s * c (eU z) q r) •
            sk (S (eU q) * eU r) (S (eU p) * eU s) := fun q ↦ by
        rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm.trans
          (Finset.sum_congr rfl fun r _ ↦ by
            rw [← Finset.sum_smul, ← hd.coprodCoeff_coassoc (eU w) q r s, Finset.sum_smul])
      have hre' : (∑ q, ∑ v, ∑ r, ∑ s, (c (eU w) q v * c (eU v) r s) •
          sk (S (eU q) * eU r) (S (eU p) * eU s)) = ∑ s, ∑ z, c (eU w) z s •
            sk (∑ q, ∑ r, c (eU z) q r • (S (eU q) * eU r)) (S (eU p) * eU s) := by
        simp_rw [h1]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          simp_rw [← hKSum1, ← hKS1, Finset.smul_sum, smul_smul]
      rw [hre']
      have hleft : ∀ z, (∑ q, ∑ r, c (eU z) q r • (S (eU q) * eU r)) =
          singleBlockCounit e hd.hm (eU z) • 1 := fun z ↦ hd.antipode_left_axiom (eU z)
      simp_rw [hleft, ← hKS1, smul_smul, ← Finset.sum_smul]
      have hsc : ∀ s, (∑ z, c (eU w) z s * singleBlockCounit e hd.hm (eU z)) =
          if w = s then 1 else 0 := fun s ↦ by
        rw [← singleBlockDual_singleBlockUnit s w, ← hd.coprodCoeff_counit_left (eU w) s]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      simp only [hsc, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
    rw [hstepA]; simp_rw [hstepB, hKS2, hKSum2]
    have hleftY : (∑ p, ∑ w, c Y p w • (S (eU p) * eU w)) =
        singleBlockCounit e hd.hm Y • 1 := hd.antipode_left_axiom Y
    rw [hleftY, ← hKS2, show sk 1 1 = 1 from singleBlockSeqKron_one a b]
  have hF1_idL : ∀ Y, conv idC F1 Y = F1 Y := fun Y ↦ funext fun a ↦ funext fun b ↦ by
    simp only [conv, idC, Matrix.smul_mul, Matrix.one_mul, smul_smul]
    calc _ = ∑ q, singleBlockDual q Y • F1 (eU q) a b := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [← hd.coprodCoeff_counit_left Y q, Finset.sum_smul]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]
      _ = F1 Y a b := by
          have h := congrFun (congrFun (singleBlockLinearMap_apply_eq_sum
            ((singleBlockCoprodLM L K).comp S) Y) a) b
          simpa [F1, singleBlockCoprodLM, Finset.sum_apply] using h.symm
  have hF2_idR : ∀ Y, conv F2 idC Y = F2 Y := fun Y ↦ funext fun a ↦ funext fun b ↦ by
    simp only [conv, idC, Matrix.mul_smul, Matrix.mul_one, smul_smul]
    calc _ = ∑ p, singleBlockDual p Y • F2 (eU p) a b :=
          Finset.sum_congr rfl fun p _ ↦ by
            rw [← Finset.sum_smul, hd.coprodCoeff_counit_right Y p]
      _ = F2 Y a b := by
          simp only [F2, Finset.sum_apply, Pi.smul_apply, Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm.trans
            (Finset.sum_congr rfl fun v _ ↦ by
              rw [← Finset.sum_smul, ← hd.coprodCoeff_eq_sum Y u v])
  calc F1 X = conv idC F1 X := (hF1_idL X).symm
    _ = conv (conv F2 Δ) F1 X := by rw [← funext hF2Δ]
    _ = conv F2 (conv Δ F1) X := hstep1 F2 Δ F1 X
    _ = conv F2 idC X := by rw [funext hΔF1]
    _ = F2 X := hF2_idR X

/-- Convolution product `(f * g)(X) = (f ⊗ g)(Δ_L(X))` in the dual algebra `A*`. -/
def convDual (hd : SingleBlockHopfData Nf m e dual F L K)
    (f g : SingleBlockBlockAlg m →ₗ[ℂ] ℂ) : SingleBlockBlockAlg m →ₗ[ℂ] ℂ where
  toFun X := ∑ p, ∑ q, hd.coprodCoeff X p q * f (singleBlockUnit p) * g (singleBlockUnit q)
  map_add' X Y := by
    have hadd : ∀ p q, hd.coprodCoeff (X + Y) p q =
        hd.coprodCoeff X p q + hd.coprodCoeff Y p q := fun p q ↦
      congrFun (congrFun (congrFun (congrFun ((singleBlockCoprodLM L K).map_add X Y) p.1) q.1)
        ⟨0, p.2.1, q.2.1⟩) ⟨0, p.2.2, q.2.2⟩
    simp_rw [hadd, add_mul, Finset.sum_add_distrib]
  map_smul' α X := by
    have hsm : ∀ p q, hd.coprodCoeff (α • X) p q = α * hd.coprodCoeff X p q := fun p q ↦
      congrFun (congrFun (congrFun (congrFun ((singleBlockCoprodLM L K).map_smul α X) p.1) q.1)
        ⟨0, p.2.1, q.2.1⟩) ⟨0, p.2.2, q.2.2⟩
    simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [hsm]; ring

theorem convDual_assoc (hd : SingleBlockHopfData Nf m e dual F L K)
    (f g h : SingleBlockBlockAlg m →ₗ[ℂ] ℂ) :
    hd.convDual (hd.convDual f g) h = hd.convDual f (hd.convDual g h) := LinearMap.ext fun X ↦ by
  let c := hd.coprodCoeff; let eU := singleBlockUnit (m := m)
  have hL : hd.convDual (hd.convDual f g) h X = ∑ p, ∑ q, ∑ w,
      (∑ u, c X u w * c (eU u) p q) * f (eU p) * g (eU q) * h (eU w) := by
    simp only [convDual, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm), Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring))
  have hR : hd.convDual f (hd.convDual g h) X = ∑ p, ∑ q, ∑ w,
      (∑ v, c X p v * c (eU v) q w) * f (eU p) * g (eU q) * h (eU w) := by
    simp only [convDual, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring))
  rw [hL, hR]; exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
    Finset.sum_congr rfl fun w _ ↦ by rw [hd.coprodCoeff_coassoc X p q w]

/-- Anti-multiplicativity of the dual antipode: `(f * g)(S X) = ((g ∘ S) * (f ∘ S))(X)`. -/
theorem convDual_antipode (hd : SingleBlockHopfData Nf m e dual F L K)
    (f g : SingleBlockBlockAlg m →ₗ[ℂ] ℂ) (X : SingleBlockBlockAlg m) :
    hd.convDual f g (hd.antipodeLM X) =
      hd.convDual (g.comp hd.antipodeLM) (f.comp hd.antipodeLM) X := by
  have hcoeff : ∀ p q, hd.coprodCoeff (hd.antipodeLM X) p q =
      ∑ u, ∑ v, hd.coprodCoeff X u v * singleBlockDual p (hd.antipodeLM (singleBlockUnit v)) *
        singleBlockDual q (hd.antipodeLM (singleBlockUnit u)) := fun p q ↦ by
    have h := congrFun (congrFun (congrFun (congrFun (hd.coprod_antipode X) p.1) q.1)
      ⟨0, p.2.1, q.2.1⟩) ⟨0, p.2.2, q.2.2⟩
    simpa [coprodCoeff, Finset.sum_apply, Matrix.sum_apply, singleBlockSeqKron,
      singleBlockDual, mul_assoc] using h
  simp only [convDual, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply]
  simp_rw [hcoeff, Finset.sum_mul]; rw [Finset.sum_comm]
  have h1 : ∀ q, (∑ p, ∑ u, ∑ v,
        hd.coprodCoeff X u v * singleBlockDual p (hd.antipodeLM (singleBlockUnit v)) *
          singleBlockDual q (hd.antipodeLM (singleBlockUnit u)) *
          f (singleBlockUnit p) * g (singleBlockUnit q)) =
      ∑ u, ∑ v, hd.coprodCoeff X u v * singleBlockDual q (hd.antipodeLM (singleBlockUnit u)) *
        f (hd.antipodeLM (singleBlockUnit v)) * g (singleBlockUnit q) := fun q ↦ by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm.trans
      (Finset.sum_congr rfl fun v _ ↦ ?_)
    rw [singleBlockLinearMap_apply_eq_sum f (hd.antipodeLM (singleBlockUnit v))]
    simp only [smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [h1]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦
    Finset.sum_comm.trans (Finset.sum_congr rfl fun v _ ↦ ?_)
  rw [singleBlockLinearMap_apply_eq_sum g (hd.antipodeLM (singleBlockUnit u))]
  simp only [smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem convDual_antipode_sq (hd : SingleBlockHopfData Nf m e dual F L K)
    (f g : SingleBlockBlockAlg m →ₗ[ℂ] ℂ) (X : SingleBlockBlockAlg m) :
    hd.convDual f g (hd.antipodeLM (hd.antipodeLM X)) =
      hd.convDual (f.comp (hd.antipodeLM.comp hd.antipodeLM))
        (g.comp (hd.antipodeLM.comp hd.antipodeLM)) X := by
  rw [hd.convDual_antipode, hd.convDual_antipode]; rfl

/-- Explicit left cointegral `λ(X) = ∑_a γ_a⁻¹ tr(g_a X_a)`. -/
def leftCoint (hd : SingleBlockHopfData Nf m e dual F L K) :
    SingleBlockBlockAlg m →ₗ[ℂ] ℂ where
  toFun X := ∑ a : Fin r, (hd.γ a)⁻¹ * (hd.gMat a * X a).trace
  map_add' _ _ := by simp [Matrix.trace_add, mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply, Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Explicit right cointegral `ρ(X) = ∑_a γ_{a*}⁻¹ tr(g_a⁻¹ X_a)`. -/
def rightCoint (hd : SingleBlockHopfData Nf m e dual F L K) :
    SingleBlockBlockAlg m →ₗ[ℂ] ℂ where
  toFun X := ∑ a : Fin r, (hd.γ (dual a))⁻¹ * (hd.gMatInv a * X a).trace
  map_add' _ _ := by simp [Matrix.trace_add, mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply, Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Relation `ρ = λ ∘ S` between the explicit right and left cointegrals. -/
theorem rightCoint_eq_leftCoint_comp_antipode (hd : SingleBlockHopfData Nf m e dual F L K) :
    hd.rightCoint = hd.leftCoint.comp hd.antipodeLM := LinearMap.ext fun X ↦ by
  change (∑ b, (hd.γ (dual b))⁻¹ * (hd.gMatInv b * X b).trace) =
    ∑ a, (hd.γ a)⁻¹ * (hd.gMat a * hd.antipodeLM X a).trace
  let dPerm : Equiv.Perm (Fin r) := ⟨dual, dual, hd.hN.dual_dual, hd.hN.dual_dual⟩
  conv_rhs => rw [← Equiv.sum_comp dPerm]
  refine Finset.sum_congr rfl fun b _ ↦ congrArg _ ?_
  change (hd.gMatInv b * X b).trace = (hd.gMat (dual b) * hd.antipodeLM X (dual b)).trace
  have htr : (hd.gMat (dual b) * hd.antipodeLM X (dual b)).trace =
      ((hd.pairCDualInv (dual b))ᵀ *ₘ singleBlockPairC hd.hN hd.hm L (dual b) *ₘ
        (X (dual (dual b)))ᵀ).trace := by
    change (singleBlockPairC hd.hN hd.hm L (dual b) *ₘ (hd.pairCDualInv (dual b))ᵀ *ₘ
      (singleBlockPairC hd.hN hd.hm L (dual b) *ₘ (X (dual (dual b)))ᵀ *ₘ
        hd.Ci (dual b))).trace = _
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc (hd.Ci (dual b)) (singleBlockPairC hd.hN hd.hm L (dual b)),
      hd.hCiC (dual b), Matrix.one_mul, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  rw [htr, Matrix.trace, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [← (singleBlockDualCast hd.hN b).sum_comp]
  have h1 : ∀ i, (∑ k, (hd.gMatInv b) i k * X b k i) =
      ∑ k, ∑ j, hd.Ci b j k * hd.pairCDual b j i * X b k i := fun i ↦ by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [gMatInv, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : ∀ i, (∑ x, ∑ j, hd.pairCDualInv (dual b) j (singleBlockDualCast hd.hN b i) *
        singleBlockPairC hd.hN hd.hm L (dual b) j x *
        X (dual (dual b)) (singleBlockDualCast hd.hN b i) x) =
      ∑ k, ∑ j, hd.Ci b j i * hd.pairCDual b j k * X b i k := fun i ↦ by
    rw [← (singleBlockDualCast hd.hN b).sum_comp]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pairCDualInv, hd.Ci_dual_dual b j i, hd.blockAlg_cast_dual X b i k]; rfl
  simp_rw [h1, h2]; exact Finset.sum_comm

private theorem gMat_dual_transpose_mul_pairCDualInv_transpose
    (hd : SingleBlockHopfData Nf m e dual F L K) (a : Fin r) :
    (hd.gMat (dual a))ᵀ *ₘ (hd.pairCDualInv a)ᵀ = hd.Ci a := Matrix.ext fun j' i ↦ by
  simp only [gMat, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_apply,
    Matrix.transpose_apply, pairCDualInv]
  calc _ = ∑ u, ∑ j, hd.Ci (dual (dual a)) (singleBlockDualCast hd.hN (dual a) j') u *
          (hd.Ci (dual a) (singleBlockDualCast hd.hN a i) j *
            singleBlockPairC hd.hN hd.hm L (dual a) j u) := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ u, hd.Ci (dual (dual a)) (singleBlockDualCast hd.hN (dual a) j') u *
          (if singleBlockDualCast hd.hN a i = u then 1 else 0) := by
          refine Finset.sum_congr rfl fun u _ ↦ by
            rw [← Finset.mul_sum]; congr 1
            simpa [Matrix.mul_apply, Matrix.one_apply] using
              congrFun (congrFun (hd.hCiC (dual a)) (singleBlockDualCast hd.hN a i)) u
    _ = hd.Ci a j' i := by simp [Finset.sum_ite_eq, hd.Ci_dual_dual a j' i]

/-- Left Fourier transform `θ_L(f) = (id ⊗ f)(Δ_L(Λ))` from `A*` to `A`. -/
def thetaL (hd : SingleBlockHopfData Nf m e dual F L K)
    (f : SingleBlockBlockAlg m →ₗ[ℂ] ℂ) : SingleBlockBlockAlg m :=
  fun a i i' ↦
    ∑ q, hd.coprodCoeff (singleBlockIntegral e m) ⟨a, i, i'⟩ q * f (singleBlockUnit q)

private def matF (f : SingleBlockBlockAlg m →ₗ[ℂ] ℂ) (a : Fin r) :
    Matrix (Fin (m a)) (Fin (m a)) ℂ := fun j j' ↦ f (singleBlockUnit ⟨a, j, j'⟩)

private theorem thetaL_eq_mul (hd : SingleBlockHopfData Nf m e dual F L K)
    (f : SingleBlockBlockAlg m →ₗ[ℂ] ℂ) (a : Fin r) :
    hd.thetaL f a = hd.γ (dual a) •
      (singleBlockPairC hd.hN hd.hm L a *ₘ matF f (dual a) *ₘ (hd.pairCDualInv a)ᵀ) :=
  Matrix.ext fun i i' ↦ by
    simp only [thetaL, coprodCoeff, Fintype.sum_sigma, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (dual a) (fun _ _ hb ↦ by
      simp [singleBlockCoprod_integral_apply hd.hN hd.hm hd.hme L K, hb]) (by simp)]
    simp only [singleBlockCoprod_integral_apply hd.hN hd.hm hd.hme L K, ↓reduceDIte,
      hd.pairB_eq_smul_pairCDualInv, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.transpose_apply, matF, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem thetaL_injective (hd : SingleBlockHopfData Nf m e dual F L K) :
    Function.Injective hd.thetaL := fun f g hfg ↦ by
  have hmat : ∀ a, matF f (dual a) = matF g (dual a) := fun a ↦ by
    have ha := congrFun hfg a; rw [hd.thetaL_eq_mul, hd.thetaL_eq_mul] at ha
    have ha' := smul_right_injective _ (hd.hγ (dual a)) ha
    have hL := congrArg (fun M ↦ hd.Ci a *ₘ M *ₘ (hd.pairCDual a)ᵀ) ha'
    simp only [← Matrix.mul_assoc, hd.hCiC a, Matrix.one_mul] at hL
    simpa [Matrix.mul_assoc, ← Matrix.transpose_mul, hd.pairCDual_mul_inv a,
      Matrix.transpose_one] using hL
  refine LinearMap.ext fun X ↦ by
    rw [singleBlockLinearMap_apply_eq_sum f X, singleBlockLinearMap_apply_eq_sum g X]
    refine Finset.sum_congr rfl fun ⟨a, j, j'⟩ _ ↦ congrArg (_ • ·) ?_
    have h := congrFun (congrFun (hmat (dual a)) (singleBlockDualCast hd.hN a j))
      (singleBlockDualCast hd.hN a j')
    exact (by rintro _ rfl h'; exact h' : ∀ (a' : Fin r) (ha : a' = a),
      f (singleBlockUnit ⟨a', finCongr (congrArg m ha.symm) j,
        finCongr (congrArg m ha.symm) j'⟩) =
      g (singleBlockUnit ⟨a', finCongr (congrArg m ha.symm) j,
        finCongr (congrArg m ha.symm) j'⟩) →
      f (singleBlockUnit ⟨a, j, j'⟩) = g (singleBlockUnit ⟨a, j, j'⟩))
      (dual (dual a)) (hd.hN.dual_dual a) h

private theorem trace_mul_singleBlockUnit {a : Fin r} (M : Matrix (Fin (m a)) (Fin (m a)) ℂ)
    (j j' : Fin (m a)) : (M * singleBlockUnit ⟨a, j, j'⟩ a).trace = Mᵀ j j' := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, singleBlockUnit_apply_eq_ite,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single j' (fun _ _ hu ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hu])
    (by simp), Finset.sum_eq_single j (fun _ _ hv ↦ by simp [Ne.symm hv]) (by simp)]; simp

/-- Fourier inversion formula `∑_q c^Λ_{p,q} λ(Y E_q) = (S Y)_p`. -/
theorem thetaL_leftCoint_mul (hd : SingleBlockHopfData Nf m e dual F L K)
    (Y : SingleBlockBlockAlg m) (p : SingleBlockIdx m) :
    ∑ q, hd.coprodCoeff (singleBlockIntegral e m) p q * hd.leftCoint (Y * singleBlockUnit q) =
      singleBlockDual p (hd.antipodeLM Y) := by
  let fY : SingleBlockBlockAlg m →ₗ[ℂ] ℂ :=
    { toFun := fun X ↦ hd.leftCoint (Y * X)
      map_add' := fun _ _ ↦ by rw [mul_add, map_add]
      map_smul' := fun _ _ ↦ by rw [mul_smul_comm, map_smul]; rfl }
  change hd.thetaL fY p.1 p.2.1 p.2.2 = hd.antipodeLM Y p.1 p.2.1 p.2.2
  suffices h : hd.thetaL fY p.1 = hd.antipodeLM Y p.1 by rw [h]
  rw [hd.thetaL_eq_mul fY p.1]
  have hmat : matF fY (dual p.1) = (hd.γ (dual p.1))⁻¹ •
      (hd.gMat (dual p.1) * Y (dual p.1))ᵀ := Matrix.ext fun j j' ↦ by
    simp only [matF, fY, LinearMap.coe_mk, AddHom.coe_mk, leftCoint, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (dual p.1) (fun b _ hb ↦ by
      have : Y b * singleBlockUnit ⟨dual p.1, j, j'⟩ b = 0 := by
        ext u v; simp [Matrix.mul_apply, singleBlockUnit_apply_eq_ite, Ne.symm hb]
      simp [this]) (by simp), Pi.mul_apply, ← Matrix.mul_assoc, trace_mul_singleBlockUnit]
  rw [hmat, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ (hd.hγ (dual p.1)),
    one_smul, Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    hd.gMat_dual_transpose_mul_pairCDualInv_transpose p.1, ← Matrix.mul_assoc]; rfl

theorem thetaL_leftCoint (hd : SingleBlockHopfData Nf m e dual F L K) :
    hd.thetaL hd.leftCoint = 1 := funext fun a ↦ Matrix.ext fun i i' ↦ by
  simpa [thetaL, singleBlockDual, hd.antipode_one] using hd.thetaL_leftCoint_mul 1 ⟨a, i, i'⟩

/-- Modular element formula `θ_L(ρ)_a = (γ_{a*} γ_a⁻¹) • g_a²`. -/
theorem thetaL_rightCoint (hd : SingleBlockHopfData Nf m e dual F L K) (a : Fin r) :
    hd.thetaL hd.rightCoint a =
      (hd.γ (dual a) * (hd.γ a)⁻¹) • (hd.gMat a * hd.gMat a) := by
  rw [hd.thetaL_eq_mul hd.rightCoint a]
  have hmat : matF hd.rightCoint (dual a) = (hd.γ a)⁻¹ • (hd.gMatInv (dual a))ᵀ :=
    Matrix.ext fun j j' ↦ by
      simp only [matF, rightCoint, LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single (dual a) (fun b _ hb ↦ by
        have : hd.gMatInv b * singleBlockUnit ⟨dual a, j, j'⟩ b = 0 := by
          ext u v; simp [Matrix.mul_apply, singleBlockUnit_apply_eq_ite, Ne.symm hb]
        simp [this]) (by simp), hd.hN.dual_dual a, trace_mul_singleBlockUnit]
  have hgiT : (hd.gMatInv (dual a))ᵀ =
      (hd.pairCDualInv a)ᵀ *ₘ singleBlockPairC hd.hN hd.hm L a := by
    have h1 := congrArg
      (fun M ↦ (hd.gMatInv (dual a))ᵀ *ₘ M *ₘ singleBlockPairC hd.hN hd.hm L a)
      (hd.gMat_dual_transpose_mul_pairCDualInv_transpose a)
    have hL : (hd.gMatInv (dual a))ᵀ *ₘ (hd.gMat (dual a))ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hd.gMat_mul_gMatInv, Matrix.transpose_one]
    rw [← Matrix.mul_assoc (hd.gMatInv (dual a))ᵀ, hL, Matrix.one_mul, Matrix.mul_assoc,
      hd.hCiC a, Matrix.mul_one] at h1
    exact h1.symm
  rw [hmat, hgiT, Matrix.mul_smul, Matrix.smul_mul, smul_smul, gMat]; simp only [Matrix.mul_assoc]

/-- Left-cointegral invariance `f * λ = f(1) • λ`. -/
theorem leftCoint_isLeft (hd : SingleBlockHopfData Nf m e dual F L K)
    (f : SingleBlockBlockAlg m →ₗ[ℂ] ℂ) :
    hd.convDual f hd.leftCoint = f 1 • hd.leftCoint := hd.thetaL_injective <| funext fun a ↦
  Matrix.ext fun i i' ↦ by
    let p : SingleBlockIdx m := ⟨a, i, i'⟩
    have hR : hd.thetaL (f 1 • hd.leftCoint) a i i' = f 1 * singleBlockDual p 1 := by
      have := congrFun (congrFun (congrFun hd.thetaL_leftCoint a) i) i'
      simp only [thetaL, LinearMap.smul_apply, smul_eq_mul, singleBlockDual] at this ⊢
      rw [← this, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hR]; simp only [thetaL, convDual, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
    have h1 : (∑ q, ∑ u, ∑ v, hd.coprodCoeff (singleBlockIntegral e m) p q *
          (hd.coprodCoeff (singleBlockUnit q) u v * f (singleBlockUnit u) *
            hd.leftCoint (singleBlockUnit v))) =
        ∑ u, ∑ w, hd.coprodCoeff (singleBlockUnit w) p u * f (singleBlockUnit u) *
          singleBlockDual w (hd.thetaL hd.leftCoint) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_comm]
      have h2 : ∀ v, (∑ q, hd.coprodCoeff (singleBlockIntegral e m) p q *
            (hd.coprodCoeff (singleBlockUnit q) u v * f (singleBlockUnit u) *
              hd.leftCoint (singleBlockUnit v))) =
          ∑ w, hd.coprodCoeff (singleBlockIntegral e m) w v *
            hd.coprodCoeff (singleBlockUnit w) p u * f (singleBlockUnit u) *
            hd.leftCoint (singleBlockUnit v) := fun v ↦ by
        simp_rw [← mul_assoc, ← Finset.sum_mul, ← hd.coprodCoeff_coassoc _ p u v]
      simp_rw [h2]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp only [thetaL, singleBlockDual, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, hd.thetaL_leftCoint]
    have h3 : ∀ u, (∑ w, hd.coprodCoeff (singleBlockUnit w) p u * f (singleBlockUnit u) *
        singleBlockDual w 1) = hd.coprodCoeff 1 p u * f (singleBlockUnit u) := fun u ↦ by
      rw [hd.coprodCoeff_eq_sum 1 p u, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [h3, hd.coprodCoeff_one]
    rw [singleBlockLinearMap_apply_eq_sum f 1]
    simp only [smul_eq_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Right-cointegral invariance `ρ * g = g(1) • ρ`. -/
theorem rightCoint_isRight (hd : SingleBlockHopfData Nf m e dual F L K)
    (g : SingleBlockBlockAlg m →ₗ[ℂ] ℂ) :
    hd.convDual hd.rightCoint g = g 1 • hd.rightCoint := LinearMap.ext fun X ↦ by
  let f := g.comp hd.antipodeInvLM
  have hfS : f.comp hd.antipodeLM = g := LinearMap.ext fun Y ↦ by
    simp [f, hd.antipodeInv_comp_antipode]
  have h1 : hd.convDual hd.rightCoint g X = hd.convDual f hd.leftCoint (hd.antipodeLM X) := by
    rw [hd.convDual_antipode, hfS, ← hd.rightCoint_eq_leftCoint_comp_antipode]
  rw [h1, hd.leftCoint_isLeft f, LinearMap.smul_apply, smul_eq_mul]
  have hSinv1 : hd.antipodeInvLM 1 = 1 := by
    conv_lhs => rw [← hd.antipode_one]
    exact hd.antipodeInv_comp_antipode 1
  simp [f, hSinv1, hd.rightCoint_eq_leftCoint_comp_antipode]

/-- Uniqueness of left cointegrals up to scalar multiple: `φ = φ(Λ) • λ`. -/
theorem eq_smul_leftCoint (hd : SingleBlockHopfData Nf m e dual F L K)
    (φ : SingleBlockBlockAlg m →ₗ[ℂ] ℂ) (hφ : ∀ f, hd.convDual f φ = f 1 • φ) :
    φ = φ (singleBlockIntegral e m) • hd.leftCoint := hd.thetaL_injective <| funext fun a ↦
  Matrix.ext fun i i' ↦ by
    have hL : hd.thetaL φ a i i' =
        hd.convDual (singleBlockDualCoordLM ⟨a, i, i'⟩) φ (singleBlockIntegral e m) := by
      simp only [thetaL, convDual, LinearMap.coe_mk, AddHom.coe_mk, singleBlockDualCoordLM_apply,
        singleBlockDual_singleBlockUnit, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
      rw [Finset.sum_comm]; simp
    have hR : hd.thetaL (φ (singleBlockIntegral e m) • hd.leftCoint) a i i' =
        φ (singleBlockIntegral e m) * singleBlockDual ⟨a, i, i'⟩ 1 := by
      have := congrFun (congrFun (congrFun hd.thetaL_leftCoint a) i) i'
      simp only [thetaL, LinearMap.smul_apply, smul_eq_mul, singleBlockDual] at this ⊢
      rw [← this, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hL, hφ, hR]; simp [mul_comm]

/-- Uniqueness of right cointegrals up to scalar multiple: `ψ = ψ(Λ) • ρ`. -/
theorem eq_smul_rightCoint (hd : SingleBlockHopfData Nf m e dual F L K)
    (ψ : SingleBlockBlockAlg m →ₗ[ℂ] ℂ) (hψ : ∀ g, hd.convDual ψ g = g 1 • ψ) :
    ψ = ψ (singleBlockIntegral e m) • hd.rightCoint := by
  let φ := ψ.comp hd.antipodeInvLM
  have hφ : ∀ f, hd.convDual f φ = f 1 • φ := fun f ↦ LinearMap.ext fun X ↦ by
    have hcomp : φ.comp hd.antipodeLM = ψ := LinearMap.ext fun Y ↦ by
      simp [φ, hd.antipodeInv_comp_antipode]
    have h1 := hd.convDual_antipode f φ (hd.antipodeInvLM X)
    rw [hd.antipode_comp_antipodeInv, hcomp, hψ (f.comp hd.antipodeLM)] at h1
    simpa [φ, hd.antipode_one] using h1
  have hEq := hd.eq_smul_leftCoint φ hφ
  have hSinvΛ : hd.antipodeInvLM (singleBlockIntegral e m) = singleBlockIntegral e m := by
    conv_lhs => rw [← hd.antipode_integral]
    exact hd.antipodeInv_comp_antipode _
  refine LinearMap.ext fun X ↦ ?_
  have h2 := congrArg (fun u : SingleBlockBlockAlg m →ₗ[ℂ] ℂ ↦ u (hd.antipodeLM X)) hEq
  simpa [φ, hSinvΛ, hd.antipodeInv_comp_antipode,
    hd.rightCoint_eq_leftCoint_comp_antipode] using h2

/-- **Unimodularity:** the explicit left and right cointegrals coincide (`λ = ρ`), via finiteness
of powers of the group-like modular element `a₀ = θ_L(ρ)` and Weyl unitarian positivity
`0 ≤ Re(γ_a⁻¹ γ_{a*}⁻¹)`. -/
theorem leftCoint_eq_rightCoint (hd : SingleBlockHopfData Nf m e dual F L K) :
    hd.leftCoint = hd.rightCoint := by
  let a0 : SingleBlockBlockAlg m := hd.thetaL hd.rightCoint
  have hρΛ : hd.rightCoint (singleBlockIntegral e m) = 1 := by
    rw [hd.rightCoint_eq_leftCoint_comp_antipode, LinearMap.comp_apply, hd.antipode_integral]
    simp only [leftCoint, LinearMap.coe_mk, AddHom.coe_mk, singleBlockIntegral]
    rw [Finset.sum_eq_single e (fun c _ hc ↦ by simp [hc]) (by simp)]
    obtain ⟨hge, _, hγe⟩ := hd.gMat_unit_and_gamma_unit; simp [hge, hγe, hd.hme]
  have hfρ : ∀ f, hd.convDual f hd.rightCoint = f a0 • hd.rightCoint := fun f ↦ by
    have h := hd.eq_smul_rightCoint (hd.convDual f hd.rightCoint) fun g ↦ by
      rw [hd.convDual_assoc, hd.rightCoint_isRight]; refine LinearMap.ext fun X ↦ ?_
      simp only [convDual, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hev : hd.convDual f hd.rightCoint (singleBlockIntegral e m) = f a0 := by
      rw [singleBlockLinearMap_apply_eq_sum f a0]
      simp only [convDual, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, a0, thetaL,
        singleBlockDual, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rwa [hev] at h
  have hgp1 : ∀ p q, hd.coprodCoeff a0 p q = singleBlockDual p a0 * singleBlockDual q a0 := by
    intro p q
    have h2 : hd.convDual (hd.convDual (singleBlockDualCoordLM p) (singleBlockDualCoordLM q))
        hd.rightCoint (singleBlockIntegral e m) = hd.coprodCoeff a0 p q := by
      rw [hfρ, LinearMap.smul_apply, hρΛ, smul_eq_mul, mul_one]
      simp only [convDual, LinearMap.coe_mk, AddHom.coe_mk, singleBlockDualCoordLM_apply,
        singleBlockDual_singleBlockUnit, mul_ite, mul_one, mul_zero]; rw [Finset.sum_comm]; simp
    have h3 : hd.convDual (singleBlockDualCoordLM p)
        (hd.convDual (singleBlockDualCoordLM q) hd.rightCoint) (singleBlockIntegral e m) =
        singleBlockDual p a0 * singleBlockDual q a0 := by
      rw [hfρ (singleBlockDualCoordLM q)]
      have hsm : hd.convDual (singleBlockDualCoordLM p)
          (singleBlockDualCoordLM q a0 • hd.rightCoint) =
          singleBlockDualCoordLM q a0 •
            hd.convDual (singleBlockDualCoordLM p) hd.rightCoint := LinearMap.ext fun X ↦ by
        simp only [convDual, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsm, hfρ (singleBlockDualCoordLM p), LinearMap.smul_apply, LinearMap.smul_apply, hρΛ]
      simp [mul_comm]
    rw [← h2, hd.convDual_assoc, h3]
  have hgp_pow : ∀ k : ℕ, ∀ a b,
      singleBlockCoprod L K (a0 ^ k) a b = singleBlockSeqKron (a0 ^ k) (a0 ^ k) a b := by
    have hgp_one : ∀ a b,
        singleBlockCoprod L K a0 a b = singleBlockSeqKron a0 a0 a b := fun a b ↦
      Matrix.ext fun ⟨z₁, i, j⟩ ⟨z₂, i', j'⟩ ↦ by
        obtain rfl := Fin.eq_zero z₁; obtain rfl := Fin.eq_zero z₂
        simpa [coprodCoeff, singleBlockSeqKron, singleBlockDual] using
          hgp1 ⟨a, i, i'⟩ ⟨b, j, j'⟩
    intro k; induction k with
    | zero => intro a b; rw [pow_zero, singleBlockCoprod, singleBlockFusDiag_one, Matrix.mul_one,
        hd.hLK, singleBlockSeqKron_one]
    | succ k ih => intro a b; rw [pow_succ, singleBlockCoprod_mul hd.hKL, ih, hgp_one,
        singleBlockSeqKron_mul]
  have hgp_coeff : ∀ k p q,
      hd.coprodCoeff (a0 ^ k) p q = singleBlockDual p (a0 ^ k) * singleBlockDual q (a0 ^ k) :=
    fun k p q ↦ by
      simpa [coprodCoeff, singleBlockSeqKron, singleBlockDual] using
        congrFun (congrFun (hgp_pow k p.1 q.1) ⟨0, p.2.1, q.2.1⟩) ⟨0, p.2.2, q.2.2⟩
  let a0Inv : SingleBlockBlockAlg m :=
    fun a ↦ (hd.γ a * (hd.γ (dual a))⁻¹) • (hd.gMatInv a * hd.gMatInv a)
  have hinv_pow : ∀ k : ℕ, a0 ^ k * a0Inv ^ k = 1 := by
    have ha0_mul : a0 * a0Inv = 1 := funext fun a ↦ by
      change hd.thetaL hd.rightCoint a * _ = 1
      rw [hd.thetaL_rightCoint a, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        show hd.γ (dual a) * (hd.γ a)⁻¹ * (hd.γ a * (hd.γ (dual a))⁻¹) = 1 by
          field_simp [hd.hγ a, hd.hγ (dual a)], one_smul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (hd.gMat a) (hd.gMatInv a), hd.gMat_mul_gMatInv, Matrix.one_mul,
        hd.gMat_mul_gMatInv]
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      calc a0 ^ (k + 1) * a0Inv ^ (k + 1) = a0 ^ k * (a0 * a0Inv) * a0Inv ^ k := by
            rw [pow_succ, pow_succ']; simp only [mul_assoc]
        _ = 1 := by rw [ha0_mul, mul_one, ih]
  have hli : ∀ n (S : Finset ℕ), S.card = n →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → a0 ^ i ≠ a0 ^ j) →
      ∀ c : ℕ → ℂ, (∑ i ∈ S, c i • a0 ^ i) = 0 → ∀ i ∈ S, c i = 0 := by
    intro n; induction n with
    | zero => intro S hc _ _ _ i hi; exact absurd (Finset.card_eq_zero.mp hc ▸ hi) (by simp)
    | succ n ih =>
      intro S hcard hdist c hsum i hi
      by_cases hother : ∃ j ∈ S, j ≠ i ∧ c j ≠ 0
      · obtain ⟨j, hjS, hji, _⟩ := hother
        obtain ⟨p, hp⟩ : ∃ p : SingleBlockIdx m,
            singleBlockDual p (a0 ^ j) ≠ singleBlockDual p (a0 ^ i) := by
          by_contra hall; push Not at hall
          exact hdist j hjS i hi hji (funext fun a ↦ Matrix.ext fun u v ↦ hall ⟨a, u, v⟩)
        let sl : SingleBlockBlockAlg m →ₗ[ℂ] SingleBlockBlockAlg m :=
          { toFun := fun X ↦ ∑ q, hd.coprodCoeff X p q • singleBlockUnit q
            map_add' := fun X Y ↦ by
              simp_rw [show ∀ q, hd.coprodCoeff (X + Y) p q =
                hd.coprodCoeff X p q + hd.coprodCoeff Y p q from fun q ↦ congrFun (congrFun
                  (congrFun (congrFun ((singleBlockCoprodLM L K).map_add X Y) p.1) q.1)
                  ⟨0, p.2.1, q.2.1⟩) ⟨0, p.2.2, q.2.2⟩, add_smul, Finset.sum_add_distrib]
            map_smul' := fun α X ↦ by
              simp only [RingHom.id_apply, Finset.smul_sum, smul_smul,
                show ∀ q, hd.coprodCoeff (α • X) p q = α * hd.coprodCoeff X p q from fun q ↦
                  congrFun (congrFun (congrFun (congrFun ((singleBlockCoprodLM L K).map_smul α X)
                    p.1) q.1) ⟨0, p.2.1, q.2.1⟩) ⟨0, p.2.2, q.2.2⟩] }
        have hsl : ∀ k, sl (a0 ^ k) = singleBlockDual p (a0 ^ k) • a0 ^ k := fun k ↦ by
          simp only [sl, LinearMap.coe_mk, AddHom.coe_mk, hgp_coeff, mul_smul, ← Finset.smul_sum]
          congr 1; exact (singleBlockLinearMap_apply_eq_sum LinearMap.id (a0 ^ k)).symm
        have hsum' : ∑ k ∈ S.erase j,
            (c k * (singleBlockDual p (a0 ^ k) - singleBlockDual p (a0 ^ j))) • a0 ^ k = 0 := by
          have hs1 : ∑ k ∈ S, (c k * singleBlockDual p (a0 ^ k)) • a0 ^ k = 0 := by
            have := congrArg sl hsum; rw [map_zero, map_sum] at this
            simpa [map_smul, hsl, smul_smul] using this
          have hs2 := congrArg (singleBlockDual p (a0 ^ j) • ·) hsum
          rw [smul_zero, Finset.smul_sum] at hs2
          have hsub : (∑ k ∈ S, (c k * singleBlockDual p (a0 ^ k)) • a0 ^ k) -
              (∑ k ∈ S, singleBlockDual p (a0 ^ j) • (c k • a0 ^ k)) = 0 := by
            rw [hs1, hs2, sub_self]
          rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ hjS] at hsub
          simpa [smul_smul, sub_smul, mul_sub, mul_comm] using hsub
        have hzero := ih (S.erase j) (by rw [Finset.card_erase_of_mem hjS, hcard]; omega)
          (fun u hu v hv ↦ hdist u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv))
          _ hsum' i (Finset.mem_erase.mpr ⟨hji.symm, hi⟩)
        exact (mul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr hp.symm)
      · push Not at hother
        rw [Finset.sum_eq_single i (fun j hj hji ↦ by rw [hother j hj hji, zero_smul])
          (fun h ↦ (h hi).elim)] at hsum
        refine (smul_eq_zero.mp hsum).resolve_right fun hk ↦ ?_
        have h1 := hinv_pow i; rw [hk, zero_mul] at h1
        simpa using congrFun (congrFun (congrFun h1 e) (singleBlockUnitIdx e hd.hm))
          (singleBlockUnitIdx e hd.hm)
  obtain ⟨N, hNpos, ha0N⟩ : ∃ N : ℕ, 0 < N ∧ a0 ^ N = 1 := by
    let M := Fintype.card (SingleBlockIdx m)
    have hnot_inj : ¬ Function.Injective (fun k : Fin (M + 1) ↦ a0 ^ k.val) := fun hinj ↦ by
      have hlin : LinearIndependent ℂ (fun k : Fin (M + 1) ↦ a0 ^ k.val) :=
        Fintype.linearIndependent_iff.mpr fun g hg k ↦ by
          let c : ℕ → ℂ := fun t ↦ if h : t < M + 1 then g ⟨t, h⟩ else 0
          have hsum : ∑ t ∈ Finset.range (M + 1), c t • a0 ^ t = 0 := by
            rw [Finset.sum_range]
            exact (Finset.sum_congr rfl fun x _ ↦ by
              simp [c, Nat.le_of_lt_succ x.isLt]).trans hg
          have hzero := hli (M + 1) (Finset.range (M + 1)) (Finset.card_range _)
            (fun u hu v hv huv hEq ↦ huv (congrArg Fin.val (hinj
              (a₁ := ⟨u, Finset.mem_range.mp hu⟩)
              (a₂ := ⟨v, Finset.mem_range.mp hv⟩) hEq)))
            c hsum k.val (Finset.mem_range.mpr k.isLt)
          simpa [c, Nat.le_of_lt_succ k.isLt] using hzero
      have hcard := hlin.fintype_card_le_finrank
      rw [Fintype.card_fin, Module.finrank_eq_card_basis (singleBlockBlockBasis m)] at hcard; omega
    obtain ⟨u, v, huv_eq, huv_ne⟩ := Function.not_injective_iff.mp hnot_inj
    obtain ⟨i, j, hij, heq⟩ : ∃ i j : ℕ, i < j ∧ a0 ^ i = a0 ^ j := by
      rcases Nat.lt_or_gt.mp (Fin.val_ne_of_ne huv_ne) with h | h
      · exact ⟨u.val, v.val, h, huv_eq⟩
      · exact ⟨v.val, u.val, h, huv_eq.symm⟩
    refine ⟨j - i, Nat.sub_pos_of_lt hij, ?_⟩
    have hmul : a0 ^ (j - i) * a0 ^ i = a0 ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hij.le, heq]
    calc a0 ^ (j - i) = (a0 ^ (j - i) * a0 ^ i) * a0Inv ^ i := by
          rw [mul_assoc, hinv_pow i, mul_one]
      _ = 1 := by rw [hmul, hinv_pow i]
  have hre_nonneg : ∀ a : Fin r, 0 ≤ ((hd.γ a)⁻¹ * (hd.γ (dual a))⁻¹).re := fun a ↦ by
    have haN : ((hd.γ (dual a) * (hd.γ a)⁻¹) ^ N) • (hd.gMat a) ^ (2 * N) = 1 := by
      have h := congrFun ha0N a; change (hd.thetaL hd.rightCoint a) ^ N = 1 at h
      rwa [hd.thetaL_rightCoint a, smul_pow, ← pow_two, ← pow_mul] at h
    obtain ⟨α, hα0, hα⟩ := exists_pow_eq_of_ne_zero
      (pow_ne_zero N (mul_ne_zero (hd.hγ (dual a)) (inv_ne_zero (hd.hγ a))))
      (by omega : 0 < 2 * N)
    let hM : Matrix (Fin (m a)) (Fin (m a)) ℂ := α • hd.gMat a
    have hMpow : hM ^ (2 * N) = 1 := by rw [smul_pow, hα, haN]
    have hMpred : hM ^ (2 * N - 1) = α⁻¹ • hd.gMatInv a := by
      have hinv : (α⁻¹ • hd.gMatInv a) * hM = 1 := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hα0, one_smul,
          hd.gMatInv_mul_gMat]
      calc hM ^ (2 * N - 1) = ((α⁻¹ • hd.gMatInv a) * hM) * hM ^ (2 * N - 1) := by
            rw [hinv, Matrix.one_mul]
        _ = α⁻¹ • hd.gMatInv a := by
            rw [Matrix.mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega), hMpow,
              Matrix.mul_one]
    have hpos := trace_mul_trace_pow_pred_of_pow_eq_one (by omega : 0 < 2 * N) hM hMpow
    rw [hMpred, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
      hd.trace_gMat, hd.trace_gMatInv] at hpos
    have hsimp : (α * (hd.γ (dual a))⁻¹) * (α⁻¹ * (hd.γ a)⁻¹) =
        (hd.γ a)⁻¹ * (hd.γ (dual a))⁻¹ := by field_simp [hα0]
    rwa [hsimp] at hpos
  have hlam1_ne0 : hd.leftCoint 1 ≠ 0 := by
    have hlam1 : hd.leftCoint 1 = ∑ a, (hd.γ a)⁻¹ * (hd.γ (dual a))⁻¹ := by
      simp [leftCoint, hd.trace_gMat]
    have hre_ge1 : (1 : ℝ) ≤ (hd.leftCoint 1).re := by
      rw [hlam1, Complex.re_sum]
      have he1 : ((hd.γ e)⁻¹ * (hd.γ (dual e))⁻¹).re = 1 := by
        obtain ⟨_, _, hγe⟩ := hd.gMat_unit_and_gamma_unit; simp [hd.hN.dual_unit, hγe]
      rw [← he1]; exact Finset.single_le_sum (fun a _ ↦ hre_nonneg a) (Finset.mem_univ e)
    intro h0; rw [h0, Complex.zero_re] at hre_ge1; linarith
  have hrho1_eq : hd.rightCoint 1 = hd.leftCoint 1 := by
    rw [hd.rightCoint_eq_leftCoint_comp_antipode, LinearMap.comp_apply, hd.antipode_one]
  have hboth : hd.rightCoint 1 • hd.leftCoint = hd.leftCoint 1 • hd.rightCoint :=
    (hd.leftCoint_isLeft hd.rightCoint).symm.trans (hd.rightCoint_isRight hd.leftCoint)
  rw [hrho1_eq] at hboth; exact smul_right_injective _ hlam1_ne0 hboth

end SingleBlockHopfData

end MPSTensor.MPOSymmetry
