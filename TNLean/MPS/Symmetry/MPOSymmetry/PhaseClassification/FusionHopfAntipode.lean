/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionUnconditionalPhaseClassification

/-!
# Hopf-algebra antipode for single-block fusion-ring coupled pentagon solutions

Constructs the Hopf-algebraic antipode on `SingleBlockBlockAlg m = ∏_a M_{m_a}(ℂ)` for every
fusion ring `MPOTensor.IsFusionRing Nf e dual`, positive multiplicities `∀ a, 0 < m a`, arbitrary
fusion `F`-symbols `F : FusionFSymbols Nf` (no unitarity/normalization), and arbitrary invertible
`L` solving `SingleBlockCoupledPentagon F L` (no unitarity/unitarizability):

1. `exists_singleBlockPairC_inv`: pairing blocks `C_a` from `Δ_L(Λ)_{a,a*} = C_a ⊗ B_a` are
   invertible via coassociativity, idempotent trace-rank bounds, and right Frobenius reciprocity.
2. `exists_singleBlockZigzag_gamma`: `LCI * RC = FB` at `(a*, a, a*)` gives `C_a B'_a = γ_a • 1`.
3. `SingleBlockHopfData`: explicit antipode `S(X)_a = C_a (X_{a*})ᵀ C_a⁻¹`, pivotal conjugation
   `S²(X)_a = g_a X_a g_a⁻¹` with `tr(g_a) = γ_{a*}⁻¹` and `tr(g_a⁻¹) = γ_a⁻¹`,
   and both Hopf antipode axioms.

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, §3 (`coupledpent`, lines 517–562);
Larson–Radford 1988, *Amer. J. Math.* 110, §2.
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

section MatrixIdempotents

/-- The trace of an idempotent complex matrix equals the rank of its column space. -/
theorem trace_eq_finrank_range_of_mul_self {X : Type*} [Fintype X] [DecidableEq X]
    {M : Matrix X X ℂ} (hM : M * M = M) :
    M.trace = (Module.finrank ℂ (LinearMap.range (Matrix.toLin' M)) : ℂ) := by
  have hid : IsIdempotentElem (Matrix.toLin' M) := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, Matrix.toLin'_apply', ← Matrix.mulVecLin_mul, hM]
  rw [← (LinearMap.IsIdempotentElem.isProj_range _ hid).trace,
    LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ X),
    LinearMap.toMatrix_eq_toMatrix', Matrix.toLin'_apply', Matrix.toMatrix'_mulVecLin]

private theorem eq_smul_one_of_commute_all {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (hcomm : ∀ X : Matrix (Fin n) (Fin n) ℂ, X * M = M * X) :
    ∃ c : ℂ, M = c • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  by_cases hn : n = 0
  · subst hn; exact ⟨0, by ext i; exact i.elim0⟩
  · let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    refine ⟨M i0 i0, Matrix.ext fun i j ↦ ?_⟩
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simpa [Matrix.mul_apply, Matrix.single] using
        (congrFun (congrFun (hcomm (Matrix.single i i0 (1 : ℂ))) i) i0).symm
    · simpa [Matrix.mul_apply, Matrix.single, hij] using
        (congrFun (congrFun (hcomm (Matrix.single i i (1 : ℂ))) i) j)

private theorem exists_idempotent_proj_range {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℂ) :
    ∃ Q : Matrix (Fin m) (Fin m) ℂ,
      Q * Q = Q ∧ Q.trace = (Module.finrank ℂ (LinearMap.range (Matrix.toLin' C)) : ℂ) ∧
      ∃ U : Matrix (Fin n) (Fin m) ℂ, C *ₘ U = Q := by
  let W := LinearMap.range (Matrix.toLin' C); obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
  let p : (Fin m → ℂ) →ₗ[ℂ] (Fin m → ℂ) :=
    W.subtype.comp (Submodule.projectionOnto W W' hW')
  have hp2 : p.comp p = p := LinearMap.ext fun v ↦ by simp [p]
  have hrange : LinearMap.range p = W :=
    le_antisymm (fun _ ⟨v, hv⟩ ↦ hv ▸ (Submodule.projectionOnto W W' hW' v).property) fun w hw ↦
      ⟨w, by
        have h := congrArg Subtype.val (Submodule.projectionOnto_apply_left hW' ⟨w, hw⟩)
        simpa [p] using h⟩
  let Q := LinearMap.toMatrix' p; have hQ2 : Q * Q = Q := by rw [← LinearMap.toMatrix'_comp, hp2]
  have hcol : ∀ j : Fin m, ∃ u : Fin n → ℂ, C *ᵥ u = fun i ↦ Q i j := fun j ↦ by
    obtain ⟨u, hu⟩ : p (Pi.single j 1) ∈ W := hrange ▸ ⟨Pi.single j 1, rfl⟩
    exact ⟨u, funext fun i ↦ by
      simpa [Q, LinearMap.toMatrix'_apply, Matrix.toLin'_apply',
             Matrix.mulVecLin_apply] using congrFun hu i⟩
  choose u hu using hcol
  exact ⟨Q, hQ2, by rw [trace_eq_finrank_range_of_mul_self hQ2,
    Matrix.toLin'_apply', LinearMap.mulVecLin_toMatrix', hrange],
    fun k j ↦ u j k, Matrix.ext fun i j ↦ congrFun (hu j) i⟩

end MatrixIdempotents

section HopfPairingDefs

variable {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
  {e : Fin r} {dual : Fin r → Fin r}

private local instance instFintypeLeftTree (Nf : Fin r → Fin r → Fin r → ℕ)
    (m : Fin r → ℕ) (a b c : Fin r) : Fintype (SingleBlockLeftTree Nf m a b c) :=
  @Sigma.instFintype _ _ (fun _ ↦ @instFintypeProd _ _ _ inferInstance) inferInstance

private local instance instFintypeRightTree (Nf : Fin r → Fin r → Fin r → ℕ)
    (m : Fin r → ℕ) (a b c : Fin r) : Fintype (SingleBlockRightTree Nf m a b c) :=
  @Sigma.instFintype _ _ (fun _ ↦ @instFintypeProd _ _ _ inferInstance) inferInstance

/-- Index type for matrix-unit basis elements of `SingleBlockBlockAlg m`. -/
abbrev SingleBlockIdx (m : Fin r → ℕ) := (a : Fin r) × (Fin (m a) × Fin (m a))

instance instFintypeSingleBlockIdx (m : Fin r → ℕ) : Fintype (SingleBlockIdx m) :=
  @Sigma.instFintype _ _ (fun _ ↦ @instFintypeProd _ _ _ inferInstance) inferInstance

/-- Matrix-unit basis element `E_{a,i,j}` in `SingleBlockBlockAlg m`. -/
def singleBlockUnit (p : SingleBlockIdx m) : SingleBlockBlockAlg m :=
  fun c u v ↦ if h : c = p.1 then if u = h ▸ p.2.1 ∧ v = h ▸ p.2.2 then 1 else 0 else 0

/-- Dual coordinate functional `X ↦ (X_a)_{i,j}` on `SingleBlockBlockAlg m`. -/
def singleBlockDual (p : SingleBlockIdx m) (X : SingleBlockBlockAlg m) : ℂ := X p.1 p.2.1 p.2.2

theorem singleBlockUnit_apply_eq_ite (p : SingleBlockIdx m) (a : Fin r) (i j : Fin (m a)) :
    singleBlockUnit p a i j = if p = ⟨a, i, j⟩ then 1 else 0 := by
  rcases p with ⟨b, u, v⟩; by_cases h : a = b
  · subst h; simp only [singleBlockUnit, ↓reduceDIte, Sigma.mk.inj_iff, heq_eq_eq, true_and,
      Prod.mk.injEq]
    by_cases h1 : i = u <;> by_cases h2 : j = v <;> simp [h1, h2, eq_comm]
  · simp [singleBlockUnit, h, Ne.symm h]

theorem singleBlockDual_singleBlockUnit (p q : SingleBlockIdx m) :
    singleBlockDual p (singleBlockUnit q) = if q = p then 1 else 0 := by
  rcases p with ⟨a, i, j⟩; exact singleBlockUnit_apply_eq_ite q a i j

/-- Standard matrix-unit basis of `SingleBlockBlockAlg m`. -/
def singleBlockBlockBasis (m : Fin r → ℕ) :
    Module.Basis (SingleBlockIdx m) ℂ (SingleBlockBlockAlg m) :=
  Module.Basis.ofEquivFun
    { toFun := fun X p ↦ singleBlockDual p X, invFun := fun c a i j ↦ c ⟨a, i, j⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

theorem singleBlockBlockBasis_apply (p : SingleBlockIdx m) :
    singleBlockBlockBasis m p = singleBlockUnit p := by
  funext c; ext u v
  rw [singleBlockUnit_apply_eq_ite, singleBlockBlockBasis, Module.Basis.coe_ofEquivFun]
  change Pi.single (M := fun _ ↦ ℂ) p (1 : ℂ) ⟨c, u, v⟩ =
    if p = ⟨c, u, v⟩ then 1 else 0
  rw [Pi.single_apply]; by_cases h : (⟨c, u, v⟩ : SingleBlockIdx m) = p
  · subst h; simp
  · simp [h, Ne.symm h]

theorem singleBlockLinearMap_apply_eq_sum {W : Type*} [AddCommGroup W] [Module ℂ W]
    (f : SingleBlockBlockAlg m →ₗ[ℂ] W) (X : SingleBlockBlockAlg m) :
    f X = ∑ p : SingleBlockIdx m, singleBlockDual p X • f (singleBlockUnit p) := by
  have hX : X = ∑ p : SingleBlockIdx m, singleBlockDual p X • singleBlockUnit p := by
    have h := ((singleBlockBlockBasis m).sum_repr X).symm
    simp_rw [singleBlockBlockBasis_apply] at h
    simp only [singleBlockBlockBasis, Module.Basis.ofEquivFun_repr_apply] at h; exact h
  conv_lhs => rw [hX]
  rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ map_smul f _ _

/-- Unique index in `Fin (m e)` when `0 < m e`. -/
def singleBlockUnitIdx (e : Fin r) (hm : ∀ a, 0 < m a) : Fin (m e) := ⟨0, hm e⟩

private theorem eq_unitIdx (hm : ∀ a, 0 < m a) (hme : m e = 1) (x : Fin (m e)) :
    x = singleBlockUnitIdx e hm := Fin.ext (by have := x.isLt; omega)

/-- Counit `ε(X) = (X_e)_{0,0}` on `SingleBlockBlockAlg m`. -/
def singleBlockCounit (e : Fin r) (hm : ∀ a, 0 < m a) (X : SingleBlockBlockAlg m) : ℂ :=
  X e (singleBlockUnitIdx e hm) (singleBlockUnitIdx e hm)

/-- Central two-sided integral `Λ_c = δ_{c,e} • 1` in `SingleBlockBlockAlg m`. -/
def singleBlockIntegral (e : Fin r) (m : Fin r → ℕ) : SingleBlockBlockAlg m :=
  fun c ↦ if c = e then 1 else 0

private def μDual (hN : MPOTensor.IsFusionRing Nf e dual) (a : Fin r) : Fin (Nf a (dual a) e) :=
  ⟨0, by rw [hN.apply_unit]; simp⟩

private def μDual' (hN : MPOTensor.IsFusionRing Nf e dual) (a : Fin r) : Fin (Nf (dual a) a e) :=
  ⟨0, by rw [hN.apply_unit, hN.dual_dual]; simp⟩

/-- Left pairing block `(C_a)_{i,j} = L^{a,a*}_{(0,i,j),(e,0,0)}`. -/
def singleBlockPairC (hN : MPOTensor.IsFusionRing Nf e dual) (hm : ∀ a, 0 < m a)
    (L : SingleBlockLSymbols Nf m) (a : Fin r) : Matrix (Fin (m a)) (Fin (m (dual a))) ℂ :=
  fun i j ↦ L a (dual a) ⟨0, i, j⟩ ⟨e, singleBlockUnitIdx e hm, μDual hN a⟩

/-- Right pairing block `(B_a)_{i,j} = K^{a,a*}_{(e,0,0),(0,i,j)}`. -/
def singleBlockPairB (hN : MPOTensor.IsFusionRing Nf e dual) (hm : ∀ a, 0 < m a)
    (K : SingleBlockLSymbolInv Nf m) (a : Fin r) : Matrix (Fin (m a)) (Fin (m (dual a))) ℂ :=
  fun i j ↦ K a (dual a) ⟨e, singleBlockUnitIdx e hm, μDual hN a⟩ ⟨0, i, j⟩

/-- Dual pairing block `(B'_a)_{j,i} = K^{a*,a}_{(e,0,0),(0,j,i)}`. -/
def singleBlockPairB' (hN : MPOTensor.IsFusionRing Nf e dual) (hm : ∀ a, 0 < m a)
    (K : SingleBlockLSymbolInv Nf m) (a : Fin r) : Matrix (Fin (m (dual a))) (Fin (m a)) ℂ :=
  fun j i ↦ K (dual a) a ⟨e, singleBlockUnitIdx e hm, μDual' hN a⟩ ⟨0, j, i⟩

/-- Index cast `Fin (m a) ≃ Fin (m (dual (dual a)))` induced by `dual (dual a) = a`. -/
def singleBlockDualCast (hN : MPOTensor.IsFusionRing Nf e dual) (a : Fin r) :
    Fin (m a) ≃ Fin (m (dual (dual a))) := finCongr (congrArg m (hN.dual_dual a).symm)

private theorem pairB'_eq_pairB_dual (hN : MPOTensor.IsFusionRing Nf e dual) (hm : ∀ a, 0 < m a)
    (K : SingleBlockLSymbolInv Nf m) (a : Fin r) (j : Fin (m (dual a))) (i : Fin (m a)) :
    singleBlockPairB' hN hm K a j i =
      singleBlockPairB hN hm K (dual a) j (singleBlockDualCast hN a i) := by
  have h : ∀ (a' : Fin r) (ha : a' = a) (μ : Fin (Nf (dual a) a' e)) (i' : Fin (m a')),
      K (dual a) a' ⟨e, singleBlockUnitIdx e hm, μ⟩ ⟨0, j, i'⟩ =
        singleBlockPairB' hN hm K a j (finCongr (congrArg m ha) i') := by
    intro a' ha; subst ha; intro μ i'
    have hμ : μ = μDual' hN a' := Fin.ext (by
      have h1 : Nf (dual a') a' e = 1 := by rw [hN.apply_unit, hN.dual_dual]; simp
      have := μ.isLt; simp [μDual']; omega)
    subst hμ; rfl
  have h1 := h (dual (dual a)) (hN.dual_dual a) (μDual hN (dual a)) (singleBlockDualCast hN a i)
  have h2 : finCongr (congrArg m (hN.dual_dual a)) (singleBlockDualCast hN a i) = i := by
    simp [singleBlockDualCast]
  rw [h2] at h1; exact h1.symm

/-- Entrywise rank-one factorization `Δ_L(Λ)_{a,b} = δ_{b,a*} C_a ⊗ B_a`. -/
theorem singleBlockCoprod_integral_apply (hN : MPOTensor.IsFusionRing Nf e dual)
    (hm : ∀ a, 0 < m a) (hme : m e = 1) (L : SingleBlockLSymbols Nf m)
    (K : SingleBlockLSymbolInv Nf m) (a b : Fin r) (i i' : Fin (m a)) (j j' : Fin (m b)) :
    singleBlockCoprod L K (singleBlockIntegral e m) a b ⟨0, i, j⟩ ⟨0, i', j'⟩ =
      if h : b = dual a then
        singleBlockPairC hN hm L a i (h ▸ j) * singleBlockPairB hN hm K a i' (h ▸ j')
      else 0 := by
  rw [singleBlockCoprod_apply, Finset.sum_eq_single e
    (fun c _ hc ↦ by simp [singleBlockIntegral, hc]) (by simp)]
  by_cases hbd : b = dual a
  · subst hbd; simp only [↓reduceDIte, singleBlockIntegral, ↓reduceIte, Matrix.one_apply]
    have hμ0 : ∀ μ : Fin (Nf a (dual a) e), μ = μDual hN a := fun μ ↦ Fin.ext (by
      have h1 : Nf a (dual a) e = 1 := by rw [hN.apply_unit]; simp
      have := μ.isLt; simp [μDual]; omega)
    rw [Finset.sum_eq_single (μDual hN a) (fun μ _ hμ ↦ (hμ (hμ0 μ)).elim) (by simp),
      Finset.sum_eq_single (singleBlockUnitIdx e hm)
        (fun _ _ hx ↦ (hx (eq_unitIdx hm hme _)).elim) (by simp),
      Finset.sum_eq_single (singleBlockUnitIdx e hm)
        (fun _ _ hx ↦ (hx (eq_unitIdx hm hme _)).elim) (by simp)]
    simp [singleBlockPairC, singleBlockPairB]
  · simp only [hbd, ↓reduceDIte]
    have h0 : Nf a b e = 0 := by rw [hN.apply_unit]; simp [hbd]
    exact Finset.sum_eq_zero fun μ _ ↦ absurd μ.isLt (by omega)

private theorem sum_pairB_mul_pairC (hN : MPOTensor.IsFusionRing Nf e dual) (hm : ∀ a, 0 < m a)
    {L : SingleBlockLSymbols Nf m} {K : SingleBlockLSymbolInv Nf m}
    (hKL : ∀ a b, K a b *ₘ L a b = 1) (a : Fin r) :
    ∑ i : Fin (m a), ∑ j : Fin (m (dual a)),
      singleBlockPairB hN hm K a i j * singleBlockPairC hN hm L a i j = 1 := by
  simpa [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sigma, Fin.sum_univ_one,
    Fintype.sum_prod_type, singleBlockPairB, singleBlockPairC] using
    congrFun (congrFun (hKL a (dual a)) ⟨e, singleBlockUnitIdx e hm, μDual hN a⟩)
      ⟨e, singleBlockUnitIdx e hm, μDual hN a⟩

/-- Multiplicativity of `singleBlockCoprod L K`. -/
theorem singleBlockCoprod_mul {L : SingleBlockLSymbols Nf m} {K : SingleBlockLSymbolInv Nf m}
    (hKL : ∀ a b, K a b *ₘ L a b = 1) (X Y : SingleBlockBlockAlg m) (a b : Fin r) :
    singleBlockCoprod L K (X * Y) a b =
      singleBlockCoprod L K X a b * singleBlockCoprod L K Y a b := by
  simp only [singleBlockCoprod, singleBlockFusDiag_mul]
  calc L a b *ₘ (singleBlockFusDiag Nf X a b *ₘ singleBlockFusDiag Nf Y a b) *ₘ K a b
      = L a b *ₘ (singleBlockFusDiag Nf X a b *ₘ ((K a b *ₘ L a b) *ₘ
          singleBlockFusDiag Nf Y a b)) *ₘ K a b := by rw [hKL a b, Matrix.one_mul]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- The single-block coproduct `Δ_{L,K}` as a `ℂ`-linear map. -/
def singleBlockCoprodLM (L : SingleBlockLSymbols Nf m) (K : SingleBlockLSymbolInv Nf m) :
    SingleBlockBlockAlg m →ₗ[ℂ] SingleBlockPairAlg m where
  toFun := singleBlockCoprod L K
  map_add' _ _ := funext fun _ ↦ funext fun _ ↦
    Matrix.ext fun ⟨z₁, _, _⟩ ⟨z₂, _, _⟩ ↦ by
      obtain rfl := Fin.eq_zero z₁; obtain rfl := Fin.eq_zero z₂
      simp [singleBlockCoprod_apply, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := funext fun _ ↦ funext fun _ ↦
    Matrix.ext fun ⟨z₁, _, _⟩ ⟨z₂, _, _⟩ ↦ by
      obtain rfl := Fin.eq_zero z₁; obtain rfl := Fin.eq_zero z₂
      simp only [Pi.smul_apply, Matrix.smul_apply, RingHom.id_apply, smul_eq_mul,
        singleBlockCoprod_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### Automatic pairing-block invertibility and zigzag identity -/

/-- **Automatic invertibility of pairing blocks:** every pairing matrix `singleBlockPairC hN hm L a`
is invertible under `SingleBlockCoupledPentagon F L` on a fusion ring with positive `m`. -/
theorem exists_singleBlockPairC_inv (hN : MPOTensor.IsFusionRing Nf e dual)
    (hm : ∀ a, 0 < m a) (hme : m e = 1) (hdual_m : ∀ a, m (dual a) = m a)
    {F : FusionFSymbols Nf} {L : SingleBlockLSymbols Nf m} {K : SingleBlockLSymbolInv Nf m}
    (hLK : ∀ a b, L a b *ₘ K a b = 1) (hKL : ∀ a b, K a b *ₘ L a b = 1)
    (hPent : SingleBlockCoupledPentagon F L) :
    ∀ a : Fin r, ∃ Ci : Matrix (Fin (m (dual a))) (Fin (m a)) ℂ,
      singleBlockPairC hN hm L a *ₘ Ci = 1 ∧ Ci *ₘ singleBlockPairC hN hm L a = 1 := by
  let pC := singleBlockPairC hN hm L; let pB := singleBlockPairB hN hm K
  let Δ := singleBlockCoprod L K
  let W : ∀ a, Submodule ℂ (Fin (m a) → ℂ) :=
    fun a ↦ LinearMap.range (Matrix.toLin' (pC a))
  let rk : Fin r → ℕ := fun a ↦ Module.finrank ℂ (W a)
  have hBnz : ∀ d, ∃ p : Fin (m d) × Fin (m (dual d)), pB d p.1 p.2 ≠ 0 := fun d ↦ by
    by_contra h; push Not at h
    have h1 := sum_pairB_mul_pairC hN hm hKL d; simp [pB, fun i j ↦ h (i, j)] at h1
  have hrk_e : rk e = 1 := by
    have hne : W e ≠ ⊥ := fun hbot ↦ by
      have hC0 : pC e = 0 := Matrix.ext fun i j ↦ by
        have hmem : pC e *ᵥ Pi.single j (1 : ℂ) ∈ W e := ⟨Pi.single j 1, rfl⟩
        rw [hbot, Submodule.mem_bot] at hmem
        simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun hmem i
      have h1 := sum_pairB_mul_pairC hN hm hKL e; simp [pC] at hC0; simp [hC0] at h1
    have hpos : 0 < rk e := Nat.pos_of_ne_zero fun h0 ↦ hne (Submodule.finrank_eq_zero.mp h0)
    have hle : rk e ≤ m e := by simpa [Module.finrank_pi] using Submodule.finrank_le (W e)
    omega
  choose Q hQ2 hQtr U hCU using fun d ↦ exists_idempotent_proj_range (pC d)
  choose p0 hp0 using hBnz
  let Y : ∀ d, Fin (m (dual d)) → SingleBlockBlockAlg m := fun d k v n n' ↦
    if h : v = d then pC d (h ▸ n) k * pB d (h ▸ n') (p0 d).2 else 0
  let Z : ∀ d, Fin (m (dual d)) → SingleBlockBlockAlg m := fun d k v n' t ↦
    if h : v = d then
      if h ▸ n' = (p0 d).1 then (pB d (p0 d).1 (p0 d).2)⁻¹ * U d k (h ▸ t) else 0
    else 0
  have hQ_decomp : Q = ∑ d, ∑ k, Y d k * Z d k := funext fun v ↦ Matrix.ext fun n t ↦ by
    simp only [Finset.sum_apply, Matrix.sum_apply, Pi.mul_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single v (fun _ _ hd ↦ by simp [Y, Ne.symm hd]) (by simp)]
    have hin : ∀ k, (∑ n', Y v k v n n' * Z v k v n' t) = pC v n k * U v k t := fun k ↦ by
      rw [Finset.sum_eq_single (p0 v).1 (fun _ _ hn' ↦ by simp [Z, hn']) (by simp)]
      simp only [Y, Z, ↓reduceDIte, ↓reduceIte]
      rw [mul_assoc, ← mul_assoc (pB v (p0 v).1 (p0 v).2), mul_inv_cancel₀ (hp0 v), one_mul]
    simp_rw [hin]; simpa [Matrix.mul_apply] using (congrFun (congrFun (hCU v) n) t).symm
  have hY_mem : ∀ a b d k j i' j',
      (fun i ↦ Δ (Y d k) a b ⟨0, i, j⟩ ⟨0, i', j'⟩) ∈ W a := fun a b d k j i' j' ↦ by
    refine ⟨fun l ↦ ∑ μ : Fin (Nf b (dual d) (dual a)), ∑ l' : Fin (m (dual a)),
      L b (dual d) ⟨0, j, k⟩ ⟨dual a, l, μ⟩ * pB a i' l' *
        K b (dual d) ⟨dual a, l', μ⟩ ⟨0, j', (p0 d).2⟩, funext fun i ↦ ?_⟩
    have hcoi := congrFun (congrFun (congrFun (congrFun (congrFun
      (singleBlockCoprod_coassoc hLK hKL hPent (singleBlockIntegral e m)) a) b) (dual d))
      (i, j, k)) (i', j', (p0 d).2)
    have hL : singleBlockCoprodLeft L K (Δ (singleBlockIntegral e m)) a b (dual d)
        (i, j, k) (i', j', (p0 d).2) = Δ (Y d k) a b ⟨0, i, j⟩ ⟨0, i', j'⟩ := by
      dsimp only [Δ]; rw [singleBlockCoprod_apply, singleBlockCoprodLeft,
        Finset.sum_eq_single d (fun _ _ hv ↦ by
          simp [singleBlockCoprod_integral_apply hN hm hme L K,
            hN.dual_injective.eq_iff, Ne.symm hv]) (by simp),
        Finset.sum_eq_single d (fun _ _ hv ↦ by simp [Y, hv]) (by simp)]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by
          rw [singleBlockCoprod_integral_apply hN hm hme L K]; simp [Y, pC, pB]
    have hR : singleBlockCoprodRight L K (Δ (singleBlockIntegral e m)) a b (dual d)
        (i, j, k) (i', j', (p0 d).2) = ∑ l, pC a i l * (∑ μ, ∑ l',
          L b (dual d) ⟨0, j, k⟩ ⟨dual a, l, μ⟩ * pB a i' l' *
            K b (dual d) ⟨dual a, l', μ⟩ ⟨0, j', (p0 d).2⟩) := by
      rw [singleBlockCoprodRight, Finset.sum_eq_single (dual a)
        (fun _ _ hf ↦ by simp [Δ, singleBlockCoprod_integral_apply hN hm hme L K, hf]) (by simp)]
      simp only [Δ, singleBlockCoprod_integral_apply hN hm hme L K, ↓reduceDIte]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [pC, pB]; ring
    rw [hL, hR] at hcoi; simpa [Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec,
                                dotProduct] using hcoi.symm
  have hineq : ∀ a b, ∑ d, Nf a b d * rk d ≤ rk a * m b := fun a b ↦ by
    let P := Δ Q a b
    have hP2 : P * P = P := by
      rw [← singleBlockCoprod_mul hKL Q Q a b]; congr 1; funext d; exact hQ2 d
    have hPtr : P.trace = ∑ d, (Nf a b d : ℂ) * (rk d : ℂ) := by
      have hcyc : P.trace = (singleBlockFusDiag Nf Q a b).trace := by
        rw [show P = L a b *ₘ singleBlockFusDiag Nf Q a b *ₘ K a b from rfl,
          Matrix.trace_mul_comm, ← Matrix.mul_assoc, hKL a b, Matrix.one_mul]
      rw [hcyc]; simp only [Matrix.trace, Matrix.diag, singleBlockFusDiag, ↓reduceDIte,
        ↓reduceIte, Fintype.sum_sigma, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [← hQtr d, Matrix.trace]; simp only [Matrix.diag_apply, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    let Φ : (Fin (m b) → W a) →ₗ[ℂ]
        (SequentialActionMultiplicity (fun c (_ _ : Fin 1) ↦ m c) a b 0 0 → ℂ) :=
      { toFun := fun f q ↦ (f q.2.2).val q.2.1
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hleΦ : LinearMap.range (Matrix.toLin' P) ≤ LinearMap.range Φ := by
      rintro _ ⟨x, rfl⟩
      have hPsum : P = ∑ d, ∑ k, Δ (Y d k) a b * Δ (Z d k) a b := by
        change (singleBlockCoprodLM L K Q) a b = _
        rw [hQ_decomp, map_sum]; simp only [Finset.sum_apply, map_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          singleBlockCoprod_mul hKL _ _ a b
      have hmem : ∀ j, (fun i ↦ (Matrix.toLin' P x) ⟨0, i, j⟩) ∈ W a := fun j ↦ by
        have hvec : (fun i ↦ (Matrix.toLin' P x) ⟨0, i, j⟩) =
            ∑ d, ∑ k, ∑ i', ∑ j', ((Δ (Z d k) a b *ᵥ x) ⟨0, i', j'⟩) •
              (fun i ↦ Δ (Y d k) a b ⟨0, i, j⟩ ⟨0, i', j'⟩) := by
          ext i; rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply, hPsum, Matrix.sum_mulVec,
                     Finset.sum_apply]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [Matrix.sum_mulVec, Finset.sum_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Matrix.mulVec_mulVec]; simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma,
            Fin.sum_univ_one, Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        rw [hvec]; exact Submodule.sum_mem _ fun _ _ ↦ Submodule.sum_mem _ fun _ _ ↦
          Submodule.sum_mem _ fun _ _ ↦ Submodule.sum_mem _ fun _ _ ↦
            Submodule.smul_mem _ _ (hY_mem _ _ _ _ _ _ _)
      exact ⟨fun j ↦ ⟨fun i ↦ (Matrix.toLin' P x) ⟨0, i, j⟩, hmem j⟩,
        funext fun ⟨z, _, _⟩ ↦ by obtain rfl := Fin.eq_zero z; rfl⟩
    have hcast : ((∑ d, Nf a b d * rk d : ℕ) : ℂ) =
        (Module.finrank ℂ (LinearMap.range (Matrix.toLin' P)) : ℂ) := by
      rw [← trace_eq_finrank_range_of_mul_self hP2, hPtr]; push_cast; rfl
    rw [Nat.cast_injective (R := ℂ) hcast]
    exact (Submodule.finrank_mono hleΦ).trans ((LinearMap.finrank_range_le Φ).trans
      (by rw [Module.finrank_pi_fintype]
          simpa [rk, Finset.sum_const] using (mul_comm (m b) (rk a)).le))
  have hInv : IsInvertibleSingleBlockLSymbol L := fun a b ↦ ⟨K a b, hLK a b, hKL a b⟩
  have hEq : ∀ a b, ∑ d, Nf a b d * rk d = rk a * m b := fun a b ↦ by
    have hsum_eq : (∑ a', m a' * ∑ d, Nf a' b d * rk d) = ∑ a', m a' * (rk a' * m b) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ ↦ ?_
      calc ∑ a', m a' * (Nf a' b d * rk d)
          = (∑ a', m a' * Nf d (dual b) a') * rk d := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a' _ ↦ by
              rw [hN.frobenius_right a' b d]; ring
        _ = m d * (rk d * m b) := by
            rw [card_fusionAction_eq_mul_of_isInvertible hInv d (dual b), hdual_m b]; ring
    exact Nat.eq_of_mul_eq_mul_left (hm a) ((Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
      (fun a' _ ↦ Nat.mul_le_mul_left (m a') (hineq a' b))).mp hsum_eq a (Finset.mem_univ a))
  intro a
  have hrk_a : rk a = m a := by
    have h := hEq e a
    rw [Finset.sum_eq_single a (fun d _ hd ↦ by simp [(hN.isFusionUnit a d).1, hd])
      (by simp), hN.unit_left a, one_mul, hrk_e, one_mul] at h; exact h
  have hsurj : Function.Surjective (Matrix.toLin' (pC a)) := LinearMap.range_eq_top.mp
    (Submodule.eq_top_of_finrank_eq (by simpa [W, rk, Module.finrank_pi] using hrk_a))
  let eM := LinearEquiv.ofBijective (Matrix.toLin' (pC a))
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hdual_m a])).mpr hsurj,
      hsurj⟩
  refine ⟨LinearMap.toMatrix' eM.symm.toLinearMap,
    Matrix.toLin'.injective (by
      simp only [Matrix.toLin'_apply', Matrix.mulVecLin_mul, Matrix.mulVecLin_one,
        LinearMap.mulVecLin_toMatrix']
      exact LinearMap.ext eM.apply_symm_apply),
    Matrix.toLin'.injective (by
      simp only [Matrix.toLin'_apply', Matrix.mulVecLin_mul, Matrix.mulVecLin_one,
        LinearMap.mulVecLin_toMatrix']
      exact LinearMap.ext eM.symm_apply_apply)⟩

private theorem exists_unit_scalars (hN : MPOTensor.IsFusionRing Nf e dual)
    (hm : ∀ a, 0 < m a) (hme : m e = 1) {F : FusionFSymbols Nf} {L : SingleBlockLSymbols Nf m}
    {K : SingleBlockLSymbolInv Nf m} (hLK : ∀ a b, L a b *ₘ K a b = 1)
    (hKL : ∀ a b, K a b *ₘ L a b = 1) (hPent : SingleBlockCoupledPentagon F L) (a : Fin r) :
    let μea : Fin (Nf e a a) := ⟨0, by rw [(hN.isFusionUnit a a).1]; simp⟩
    let μae : Fin (Nf a e a) := ⟨0, by rw [(hN.isFusionUnit a a).2]; simp⟩
    (∃ α : ℂ, α ≠ 0 ∧ ∀ p q,
      K e a ⟨a, p, μea⟩ ⟨0, singleBlockUnitIdx e hm, q⟩ =
        (α • (1 : Matrix _ _ ℂ)) p q) ∧
    (∃ β : ℂ, β ≠ 0 ∧ ∀ p q,
      L a e ⟨0, p, singleBlockUnitIdx e hm⟩ ⟨a, q, μae⟩ =
        (β • (1 : Matrix _ _ ℂ)) p q) := by
  intro μea μae; let ie := singleBlockUnitIdx e hm
  let EL : Matrix (Fin (m a)) (Fin (m a)) ℂ := fun p q ↦ L e a ⟨0, ie, p⟩ ⟨a, q, μea⟩
  let KL : Matrix (Fin (m a)) (Fin (m a)) ℂ := fun p q ↦ K e a ⟨a, p, μea⟩ ⟨0, ie, q⟩
  let ER : Matrix (Fin (m a)) (Fin (m a)) ℂ := fun p q ↦ L a e ⟨0, p, ie⟩ ⟨a, q, μae⟩
  let KR : Matrix (Fin (m a)) (Fin (m a)) ℂ := fun p q ↦ K a e ⟨a, p, μae⟩ ⟨0, q, ie⟩
  have hKLEL : KL * EL = 1 := Matrix.ext fun p q ↦ by
    have h := congrFun (congrFun (hKL e a) ⟨a, p, μea⟩) ⟨a, q, μea⟩
    simp only [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sigma, Fin.sum_univ_one,
      Fintype.sum_prod_type] at h
    rw [Finset.sum_eq_single ie (fun _ _ hx ↦ (hx (eq_unitIdx hm hme _)).elim) (by simp)] at h
    rw [Matrix.mul_apply, Matrix.one_apply]; simpa [KL, EL] using h
  have hKRER : KR * ER = 1 := Matrix.ext fun p q ↦ by
    have h := congrFun (congrFun (hKL a e) ⟨a, p, μae⟩) ⟨a, q, μae⟩
    simp only [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sigma, Fin.sum_univ_one,
      Fintype.sum_prod_type] at h
    have h1 : ∀ j, (∑ y : Fin (m e), K a e ⟨a, p, μae⟩ ⟨0, j, y⟩ *
        L a e ⟨0, j, y⟩ ⟨a, q, μae⟩) = KR p j * ER j q := fun j ↦
      Finset.sum_eq_single ie (fun _ _ hx ↦ (hx (eq_unitIdx hm hme _)).elim) (by simp)
    simp_rw [h1] at h; rw [Matrix.mul_apply, Matrix.one_apply]; simpa [KR, ER] using h
  have hconjL : ∀ X, EL * X * KL = X := fun X ↦ Matrix.ext fun k k' ↦ by
    have hc := singleBlockCoprod_counit_left hN.isFusionUnit hme ie hLK hKL hPent
      (fun c ↦ if h : c = a then h ▸ X else 0) a k k'
    rw [singleBlockCoprod_apply, Finset.sum_eq_single a (fun v _ hv ↦
      Finset.sum_eq_zero fun μ _ ↦ by
        have : Nf e a v = 0 := by rw [(hN.isFusionUnit a v).1]; simp [hv]
        exact absurd μ.isLt (by omega)) (by simp),
      Finset.sum_eq_single μea (fun μ _ hμ ↦ (hμ (Fin.ext (by
        have : Nf e a a = 1 := by simp [(hN.isFusionUnit a a).1]
        have := μ.isLt; simp [μea]; omega))).elim) (by simp)] at hc
    simp only [↓reduceDIte] at hc; rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Finset.sum_mul]; exact Finset.sum_comm.trans hc
  have hconjR : ∀ X, ER * X * KR = X := fun X ↦ Matrix.ext fun i i' ↦ by
    have hc := singleBlockCoprod_counit_right hN.isFusionUnit hme ie hLK hKL hPent
      (fun c ↦ if h : c = a then h ▸ X else 0) a i i'
    rw [singleBlockCoprod_apply, Finset.sum_eq_single a (fun v _ hv ↦
      Finset.sum_eq_zero fun μ _ ↦ by
        have : Nf a e v = 0 := by rw [(hN.isFusionUnit a v).2]; simp [hv]
        exact absurd μ.isLt (by omega)) (by simp),
      Finset.sum_eq_single μae (fun μ _ hμ ↦ (hμ (Fin.ext (by
        have : Nf a e a = 1 := by simp [(hN.isFusionUnit a a).2]
        have := μ.isLt; simp [μae]; omega))).elim) (by simp)] at hc
    simp only [↓reduceDIte] at hc; rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Finset.sum_mul]; exact Finset.sum_comm.trans hc
  obtain ⟨α, hα⟩ := eq_smul_one_of_commute_all KL fun X ↦ by
    conv_rhs => rw [← hconjL X]; simp [← Matrix.mul_assoc, hKLEL]
  obtain ⟨β, hβ⟩ := eq_smul_one_of_commute_all ER fun X ↦ by
    conv_lhs => rw [← hconjR X]; simp [Matrix.mul_assoc, hKRER]
  refine ⟨⟨α, fun h0 ↦ ?_, fun p q ↦ congrFun (congrFun hα p) q⟩,
    ⟨β, fun h0 ↦ ?_, fun p q ↦ congrFun (congrFun hβ p) q⟩⟩
  · rw [hα, h0, zero_smul, Matrix.zero_mul] at hKLEL
    simpa using congrFun (congrFun hKLEL ⟨0, hm a⟩) ⟨0, hm a⟩
  · rw [hβ, h0, zero_smul, Matrix.mul_zero] at hKRER
    simpa using congrFun (congrFun hKRER ⟨0, hm a⟩) ⟨0, hm a⟩

/-- **Zigzag identity:** for every sector `a`, evaluating `LCI * RC = FB` at `(a*, a, a*)` yields a
nonzero scalar `γ` such that `C_a B'_a = γ • 1`. -/
theorem exists_singleBlockZigzag_gamma (hN : MPOTensor.IsFusionRing Nf e dual)
    (hm : ∀ a, 0 < m a) (hme : m e = 1) {F : FusionFSymbols Nf} {L : SingleBlockLSymbols Nf m}
    {K : SingleBlockLSymbolInv Nf m} (hLK : ∀ a b, L a b *ₘ K a b = 1)
    (hKL : ∀ a b, K a b *ₘ L a b = 1) (hPent : SingleBlockCoupledPentagon F L)
    (Ci : ∀ a, Matrix (Fin (m (dual a))) (Fin (m a)) ℂ)
    (hCCi : ∀ a, singleBlockPairC hN hm L a *ₘ Ci a = 1) (a : Fin r) :
    ∃ γ : ℂ, γ ≠ 0 ∧
      singleBlockPairC hN hm L a *ₘ singleBlockPairB' hN hm K a = γ • 1 := by
  let b := dual a; let pC := singleBlockPairC hN hm L a; let pB' := singleBlockPairB' hN hm K a
  let μeb : Fin (Nf e b b) := ⟨0, by rw [(hN.isFusionUnit b b).1]; simp⟩
  let μbe : Fin (Nf b e b) := ⟨0, by rw [(hN.isFusionUnit b b).2]; simp⟩
  obtain ⟨⟨α, hα0, hα⟩, ⟨β, hβ0, hβ⟩⟩ :=
    exists_unit_scalars hN hm hme hLK hKL hPent b
  have hLCI_RC : singleBlockLeftComposeInv K b a b *ₘ singleBlockRightCompose L b a b =
      singleBlockFBlock (m := m) F b a b := by
    rw [← (singleBlockCoupledPentagon_iff_leftCompose_mul_fBlock F L).mp hPent b a b,
      ← Matrix.mul_assoc, singleBlockLeftCompose_inv_mul hKL, Matrix.one_mul]
  let qL : FusionLeftMultiplicity Nf b a b b := ⟨e, μDual' hN a, μeb⟩
  let qR : FusionRightMultiplicity Nf b a b b := ⟨e, μDual hN a, μbe⟩
  let γ : ℂ := (α * β)⁻¹ * F b a b b qL qR
  have hB'C : pB' *ₘ pC = γ • 1 := Matrix.ext fun j'' j' ↦ by
    have h := congrFun (congrFun hLCI_RC ⟨b, j', qL⟩) ⟨b, j'', qR⟩
    simp only [Matrix.mul_apply, singleBlockLeftComposeInv, singleBlockRightCompose,
      singleBlockFBlock, Fintype.sum_prod_type, ↓reduceDIte, qL, qR] at h
    have h1 : ∀ j i k,
        (∑ n, K e b ⟨b, j', μeb⟩ ⟨0, n, k⟩ *
          K b a ⟨e, n, μDual' hN a⟩ ⟨0, j, i⟩) *
        (∑ l, L a b ⟨0, i, k⟩ ⟨e, l, μDual hN a⟩ *
          L b e ⟨0, j, l⟩ ⟨b, j'', μbe⟩) =
        ((α • (1 : Matrix _ _ ℂ)) j' k * pB' j i) *
          (pC i k * (β • (1 : Matrix _ _ ℂ)) j j'') := fun j i k ↦ by
      rw [Finset.sum_eq_single (singleBlockUnitIdx e hm)
          (fun _ _ hx ↦ (hx (eq_unitIdx hm hme _)).elim) (by simp),
        Finset.sum_eq_single (singleBlockUnitIdx e hm)
          (fun _ _ hx ↦ (hx (eq_unitIdx hm hme _)).elim) (by simp), hα j' k, hβ j j'']; rfl
    simp_rw [h1] at h
    rw [Finset.sum_eq_single j'' (fun _ _ hj ↦ by simp [Matrix.one_apply, hj]) (by simp)] at h
    have h2 : (∑ i, ∑ k, ((α • (1 : Matrix _ _ ℂ)) j' k * pB' j'' i) *
        (pC i k * (β • (1 : Matrix _ _ ℂ)) j'' j'')) = (α * β) * (pB' *ₘ pC) j'' j' := by
      rw [Matrix.mul_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single j' (fun _ _ hk ↦ by simp [Ne.symm hk]) (by simp)]
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]; ring
    rw [h2] at h; have h3 := congrArg ((α * β)⁻¹ * ·) h
    rw [← mul_assoc, inv_mul_cancel₀ (mul_ne_zero hα0 hβ0), one_mul] at h3
    rw [h3]; by_cases hj : j'' = j'
    · subst hj; simp [γ, qL, qR]
    · simp [hj, Ne.symm hj]
  have hB' : pB' = γ • Ci a := by
    rw [← Matrix.mul_one pB', ← hCCi a, ← Matrix.mul_assoc, hB'C, Matrix.smul_mul,
      Matrix.one_mul]
  have hγ0 : γ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_smul] at hB'
    have h1 := sum_pairB_mul_pairC hN hm hKL (dual a)
    have hBz : ∀ j i', singleBlockPairB hN hm K (dual a) j i' = 0 := fun j i' ↦ by
      have h2 := pairB'_eq_pairB_dual hN hm K a j ((singleBlockDualCast hN a).symm i')
      rw [Equiv.apply_symm_apply] at h2; rw [← h2]; exact congrFun (congrFun hB' j) _
    simp [hBz] at h1
  exact ⟨γ, hγ0, by rw [show singleBlockPairB' hN hm K a = pB' from rfl, hB', Matrix.mul_smul,
    hCCi a]⟩

end HopfPairingDefs

/-! ### Explicit Hopf antipode, pivotal element, and antipode axioms -/

/-- Bundled Hopf-algebraic pairing and zigzag data for a positive-multiplicity coupled pentagon
solution on a fusion ring. -/
structure SingleBlockHopfData {r : ℕ} (Nf : Fin r → Fin r → Fin r → ℕ) (m : Fin r → ℕ)
    (e : Fin r) (dual : Fin r → Fin r) (F : FusionFSymbols Nf)
    (L : SingleBlockLSymbols Nf m) (K : SingleBlockLSymbolInv Nf m) where
  hN : MPOTensor.IsFusionRing Nf e dual
  hm : ∀ a, 0 < m a
  hme : m e = 1
  hdual_m : ∀ a, m (dual a) = m a
  hLK : ∀ a b, L a b *ₘ K a b = 1
  hKL : ∀ a b, K a b *ₘ L a b = 1
  hPent : SingleBlockCoupledPentagon F L
  Ci : ∀ a : Fin r, Matrix (Fin (m (dual a))) (Fin (m a)) ℂ
  hCCi : ∀ a, singleBlockPairC hN hm L a *ₘ Ci a = 1
  hCiC : ∀ a, Ci a *ₘ singleBlockPairC hN hm L a = 1
  γ : Fin r → ℂ
  hγ : ∀ a, γ a ≠ 0
  hCB' : ∀ a, singleBlockPairC hN hm L a *ₘ singleBlockPairB' hN hm K a = γ a • 1

namespace SingleBlockHopfData

variable {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
  {e : Fin r} {dual : Fin r → Fin r} {F : FusionFSymbols Nf}
  {L : SingleBlockLSymbols Nf m} {K : SingleBlockLSymbolInv Nf m}

/-- Coproduct structure coefficients `c^X_{p,q}` in the matrix-unit basis. -/
def coprodCoeff (_hd : SingleBlockHopfData Nf m e dual F L K) (X : SingleBlockBlockAlg m)
    (p q : SingleBlockIdx m) : ℂ :=
  singleBlockCoprod L K X p.1 q.1 ⟨0, p.2.1, q.2.1⟩ ⟨0, p.2.2, q.2.2⟩

theorem coprodCoeff_eq_sum (hd : SingleBlockHopfData Nf m e dual F L K)
    (X : SingleBlockBlockAlg m) (p q : SingleBlockIdx m) :
    hd.coprodCoeff X p q =
      ∑ t : SingleBlockIdx m, singleBlockDual t X * hd.coprodCoeff (singleBlockUnit t) p q := by
  have h := congrFun (congrFun (congrFun (congrFun
    (singleBlockLinearMap_apply_eq_sum (singleBlockCoprodLM L K) X) p.1) q.1)
    ⟨0, p.2.1, q.2.1⟩) ⟨0, p.2.2, q.2.2⟩
  simpa [coprodCoeff, singleBlockCoprodLM, Finset.sum_apply, Matrix.sum_apply,
    Matrix.smul_apply] using h

theorem coprod_eq_sum_seqKron (hd : SingleBlockHopfData Nf m e dual F L K)
    (X : SingleBlockBlockAlg m) (a b : Fin r) :
    singleBlockCoprod L K X a b =
      ∑ p : SingleBlockIdx m, ∑ q : SingleBlockIdx m,
        hd.coprodCoeff X p q •
          singleBlockSeqKron (singleBlockUnit p) (singleBlockUnit q) a b := by
  ext ⟨z₁, i, j⟩ ⟨z₂, i', j'⟩
  obtain rfl := Fin.eq_zero z₁; obtain rfl := Fin.eq_zero z₂
  simp [Matrix.sum_apply, singleBlockSeqKron, singleBlockUnit_apply_eq_ite, coprodCoeff]

theorem coprodCoeff_counit_left (hd : SingleBlockHopfData Nf m e dual F L K)
    (X : SingleBlockBlockAlg m) (q : SingleBlockIdx m) :
    ∑ p : SingleBlockIdx m, singleBlockCounit e hd.hm (singleBlockUnit p) *
      hd.coprodCoeff X p q = singleBlockDual q X := by
  simp only [singleBlockCounit, singleBlockUnit_apply_eq_ite, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, coprodCoeff, singleBlockDual]
  exact singleBlockCoprod_counit_left hd.hN.isFusionUnit hd.hme (singleBlockUnitIdx e hd.hm)
    hd.hLK hd.hKL hd.hPent X q.1 q.2.1 q.2.2

theorem coprodCoeff_counit_right (hd : SingleBlockHopfData Nf m e dual F L K)
    (X : SingleBlockBlockAlg m) (p : SingleBlockIdx m) :
    ∑ q : SingleBlockIdx m, hd.coprodCoeff X p q *
      singleBlockCounit e hd.hm (singleBlockUnit q) = singleBlockDual p X := by
  simp only [singleBlockCounit, singleBlockUnit_apply_eq_ite, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, coprodCoeff, singleBlockDual]
  exact singleBlockCoprod_counit_right hd.hN.isFusionUnit hd.hme (singleBlockUnitIdx e hd.hm)
    hd.hLK hd.hKL hd.hPent X p.1 p.2.1 p.2.2

/-- Dual pairing matrix `C_{a*}` reindexed to `Fin (m (dual a)) × Fin (m a)`. -/
def pairCDual (hd : SingleBlockHopfData Nf m e dual F L K) (a : Fin r) :
    Matrix (Fin (m (dual a))) (Fin (m a)) ℂ :=
  fun j i ↦ singleBlockPairC hd.hN hd.hm L (dual a) j (singleBlockDualCast hd.hN a i)

/-- Inverse dual pairing matrix `C_{a*}⁻¹` reindexed to `Fin (m a) × Fin (m (dual a))`. -/
def pairCDualInv (hd : SingleBlockHopfData Nf m e dual F L K) (a : Fin r) :
    Matrix (Fin (m a)) (Fin (m (dual a))) ℂ :=
  fun i j ↦ hd.Ci (dual a) (singleBlockDualCast hd.hN a i) j

theorem pairCDual_mul_inv (hd : SingleBlockHopfData Nf m e dual F L K) (a : Fin r) :
    hd.pairCDual a *ₘ hd.pairCDualInv a = 1 := Matrix.ext fun j j' ↦ by
  rw [Matrix.mul_apply]
  exact (Equiv.sum_comp (singleBlockDualCast hd.hN a) (fun t ↦
    singleBlockPairC hd.hN hd.hm L (dual a) j t * hd.Ci (dual a) t j')).trans
      (by simpa [Matrix.mul_apply] using congrFun (congrFun (hd.hCCi (dual a)) j) j')

theorem pairCDualInv_mul (hd : SingleBlockHopfData Nf m e dual F L K) (a : Fin r) :
    hd.pairCDualInv a *ₘ hd.pairCDual a = 1 := Matrix.ext fun i i' ↦ by
  simpa [pairCDual, pairCDualInv, Matrix.mul_apply, Matrix.one_apply,
    (singleBlockDualCast hd.hN a).injective.eq_iff] using
    congrFun (congrFun (hd.hCiC (dual a)) (singleBlockDualCast hd.hN a i))
      (singleBlockDualCast hd.hN a i')

theorem pairB'_eq_smul_Ci (hd : SingleBlockHopfData Nf m e dual F L K) (a : Fin r) :
    singleBlockPairB' hd.hN hd.hm K a = hd.γ a • hd.Ci a := by
  rw [← Matrix.one_mul (singleBlockPairB' hd.hN hd.hm K a), ← hd.hCiC a, Matrix.mul_assoc,
    hd.hCB' a, Matrix.mul_smul, Matrix.mul_one]

private theorem dual_dual_fn_cast (hd : SingleBlockHopfData Nf m e dual F L K)
    (f : ∀ x : Fin r, Fin (m x) → Fin (m (dual x)) → ℂ) (a : Fin r)
    (i : Fin (m a)) (j : Fin (m (dual a))) :
    f (dual (dual a)) (singleBlockDualCast hd.hN a i)
      (singleBlockDualCast hd.hN (dual a) j) = f a i j := by
  have haux : ∀ (a' : Fin r) (ha' : a' = a) (i' : Fin (m a')) (j' : Fin (m (dual a'))),
      f a' i' j' = f a (finCongr (congrArg m ha') i')
        (finCongr (congrArg (fun x ↦ m (dual x)) ha') j') := by rintro _ rfl _ _; rfl
  simpa [singleBlockDualCast] using haux (dual (dual a)) (hd.hN.dual_dual a)
    (singleBlockDualCast hd.hN a i) (singleBlockDualCast hd.hN (dual a) j)

theorem pairB_eq_smul_pairCDualInv (hd : SingleBlockHopfData Nf m e dual F L K) (a : Fin r) :
    singleBlockPairB hd.hN hd.hm K a = hd.γ (dual a) • hd.pairCDualInv a :=
  Matrix.ext fun i j ↦ by
    have h1 := pairB'_eq_pairB_dual hd.hN hd.hm K (dual a) (singleBlockDualCast hd.hN a i) j
    have h2 := congrFun
      (congrFun (hd.pairB'_eq_smul_Ci (dual a)) (singleBlockDualCast hd.hN a i)) j
    rw [← hd.dual_dual_fn_cast (singleBlockPairB hd.hN hd.hm K) a i j, ← h1]
    simpa [pairCDualInv, Matrix.smul_apply, smul_eq_mul] using h2

theorem Ci_dual_dual (hd : SingleBlockHopfData Nf m e dual F L K) (a : Fin r)
    (j : Fin (m (dual a))) (i : Fin (m a)) :
    hd.Ci (dual (dual a)) (singleBlockDualCast hd.hN (dual a) j)
      (singleBlockDualCast hd.hN a i) = hd.Ci a j i :=
  hd.dual_dual_fn_cast (fun x u v ↦ hd.Ci x v u) a i j

/-- Pivotal conjugation matrix `g_a = C_a (C_{a*}⁻¹)ᵀ` for `S²(X)_a = g_a X_a g_a⁻¹`. -/
def gMat (hd : SingleBlockHopfData Nf m e dual F L K) (a : Fin r) :
    Matrix (Fin (m a)) (Fin (m a)) ℂ :=
  singleBlockPairC hd.hN hd.hm L a *ₘ (hd.pairCDualInv a)ᵀ

/-- Inverse pivotal conjugation matrix `g_a⁻¹ = C_{a*}ᵀ C_a⁻¹`. -/
def gMatInv (hd : SingleBlockHopfData Nf m e dual F L K) (a : Fin r) :
    Matrix (Fin (m a)) (Fin (m a)) ℂ := (hd.pairCDual a)ᵀ *ₘ hd.Ci a

theorem gMat_mul_gMatInv (hd : SingleBlockHopfData Nf m e dual F L K) (a : Fin r) :
    hd.gMat a * hd.gMatInv a = 1 := by
  simp only [gMat, gMatInv, Matrix.mul_assoc, ← Matrix.transpose_mul,
    ← Matrix.mul_assoc (hd.pairCDualInv a)ᵀ, hd.pairCDual_mul_inv, Matrix.transpose_one,
    Matrix.one_mul, hd.hCCi]

theorem gMatInv_mul_gMat (hd : SingleBlockHopfData Nf m e dual F L K) (a : Fin r) :
    hd.gMatInv a * hd.gMat a = 1 := by
  simp only [gMat, gMatInv, Matrix.mul_assoc, ← Matrix.mul_assoc (hd.Ci a), hd.hCiC,
    Matrix.one_mul, ← Matrix.transpose_mul, hd.pairCDualInv_mul, Matrix.transpose_one]

theorem trace_gMat (hd : SingleBlockHopfData Nf m e dual F L K) (a : Fin r) :
    (hd.gMat a).trace = (hd.γ (dual a))⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← sum_pairB_mul_pairC hd.hN hd.hm hd.hKL a, gMat, Matrix.trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [hd.pairB_eq_smul_pairCDualInv a]; simp only [Matrix.smul_apply, smul_eq_mul]; ring

theorem trace_gMatInv (hd : SingleBlockHopfData Nf m e dual F L K) (a : Fin r) :
    (hd.gMatInv a).trace = (hd.γ a)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← sum_pairB_mul_pairC hd.hN hd.hm hd.hKL (dual a), gMatInv, Matrix.trace, Finset.mul_sum,
    Finset.sum_comm, ← (singleBlockDualCast hd.hN a).sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← pairB'_eq_pairB_dual hd.hN hd.hm K a j i, hd.pairB'_eq_smul_Ci a]
  simp only [pairCDual, Matrix.smul_apply, smul_eq_mul]; ring

theorem gMat_unit_and_gamma_unit (hd : SingleBlockHopfData Nf m e dual F L K) :
    hd.gMat e = 1 ∧ hd.gMatInv e = 1 ∧ hd.γ e = 1 := by
  have hge : hd.gMat e = 1 := Matrix.ext fun i k ↦ by
    rw [eq_unitIdx hd.hm hd.hme i, eq_unitIdx hd.hm hd.hme k, Matrix.one_apply_eq]
    have haux : ∀ (b : Fin r) (hb : b = e) (u : Fin (m (dual b))) (v : Fin (m b)),
        hd.Ci b u v = hd.Ci e (finCongr (congrArg (fun x ↦ m (dual x)) hb) u)
          (finCongr (congrArg m hb) v) := by rintro _ rfl _ _; rfl
    have h1 := congrFun (congrFun (hd.hCCi e) (singleBlockUnitIdx e hd.hm))
      (singleBlockUnitIdx e hd.hm)
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    rw [gMat, Matrix.mul_apply, ← h1]; refine Finset.sum_congr rfl fun j _ ↦ congrArg _ ?_
    rw [Matrix.transpose_apply, pairCDualInv, haux (dual e) hd.hN.dual_unit]
    have hme := hd.hme; have hmd : m (dual e) = 1 := by rw [hd.hdual_m e, hme]
    congr 1 <;> exact Fin.ext (by have := j.isLt; have := (singleBlockUnitIdx e hd.hm).isLt; omega)
  have hgi : hd.gMatInv e = 1 := by
    calc hd.gMatInv e = hd.gMat e * hd.gMatInv e := by rw [hge, Matrix.one_mul]
      _ = 1 := hd.gMat_mul_gMatInv e
  exact ⟨hge, hgi, inv_injective (by
    rw [← hd.trace_gMatInv e, hgi, Matrix.trace_one, Fintype.card_fin, hd.hme, Nat.cast_one,
      inv_one])⟩

/-- Explicit Hopf antipode `S(X)_a = C_a (X_{a*})ᵀ C_a⁻¹`. -/
def antipodeLM (hd : SingleBlockHopfData Nf m e dual F L K) :
    Module.End ℂ (SingleBlockBlockAlg m) where
  toFun X a := singleBlockPairC hd.hN hd.hm L a *ₘ (X (dual a))ᵀ *ₘ hd.Ci a
  map_add' _ _ := funext fun _ ↦ by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := funext fun _ ↦ by simp [Matrix.mul_smul, Matrix.smul_mul]

theorem blockAlg_cast_dual (hd : SingleBlockHopfData Nf m e dual F L K)
    (X : SingleBlockBlockAlg m) (a : Fin r) (i j : Fin (m a)) :
    X (dual (dual a)) (singleBlockDualCast hd.hN a i)
      (singleBlockDualCast hd.hN a j) = X a i j := by
  have haux : ∀ (a' : Fin r) (ha : a' = a) (x y : Fin (m a)),
      X a' (finCongr (congrArg m ha.symm) x) (finCongr (congrArg m ha.symm) y) = X a x y := by
    rintro _ rfl _ _; rfl
  exact haux (dual (dual a)) (hd.hN.dual_dual a) i j

theorem antipode_dual_transpose (hd : SingleBlockHopfData Nf m e dual F L K)
    (X : SingleBlockBlockAlg m) (a : Fin r) :
    (hd.antipodeLM X (dual a))ᵀ = (hd.pairCDualInv a)ᵀ *ₘ X a *ₘ (hd.pairCDual a)ᵀ :=
  Matrix.ext fun u v ↦ by
    simp only [antipodeLM, LinearMap.coe_mk, AddHom.coe_mk, Matrix.transpose_apply,
      Matrix.mul_apply, pairCDualInv, pairCDual, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    rw [← (singleBlockDualCast hd.hN a).sum_comp]; refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
    rw [← (singleBlockDualCast hd.hN a).sum_comp]; refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
    rw [hd.blockAlg_cast_dual X a i₀ j₀]; ring

private theorem antipodeLM_unit (hd : SingleBlockHopfData Nf m e dual F L K)
    (q : SingleBlockIdx m) (a : Fin r) (i k : Fin (m a)) :
    hd.antipodeLM (singleBlockUnit q) a i k =
      if h : q.1 = dual a then
        singleBlockPairC hd.hN hd.hm L a i (h ▸ q.2.2) * hd.Ci a (h ▸ q.2.1) k
      else 0 := by
  rcases q with ⟨b, j', j⟩
  simp only [antipodeLM, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply, Matrix.transpose_apply]
  by_cases h : b = dual a
  · subst h; simp only [↓reduceDIte]
    rw [Finset.sum_eq_single j' (fun _ _ hx ↦ by simp [singleBlockUnit, hx]) (by simp),
      Finset.sum_eq_single j (fun _ _ hx ↦ by simp [singleBlockUnit, hx]) (by simp)]
    simp [singleBlockUnit]
  · simp [singleBlockUnit, h, Ne.symm h]

/-- Squared antipode formula `S²(X)_a = g_a X_a g_a⁻¹`. -/
theorem antipode_sq (hd : SingleBlockHopfData Nf m e dual F L K)
    (X : SingleBlockBlockAlg m) (a : Fin r) :
    hd.antipodeLM (hd.antipodeLM X) a = hd.gMat a * X a * hd.gMatInv a := by
  change singleBlockPairC hd.hN hd.hm L a *ₘ (hd.antipodeLM X (dual a))ᵀ *ₘ hd.Ci a = _
  rw [hd.antipode_dual_transpose X a, gMat, gMatInv]; simp only [Matrix.mul_assoc]

/-- **Right antipode axiom:** `∑ X_(1) S(X_(2)) = ε(X) • 1`. -/
theorem antipode_right_axiom (hd : SingleBlockHopfData Nf m e dual F L K)
    (X : SingleBlockBlockAlg m) :
    (∑ p, ∑ q, hd.coprodCoeff X p q •
        (singleBlockUnit p * hd.antipodeLM (singleBlockUnit q))) =
      singleBlockCounit e hd.hm X • 1 := funext fun a ↦ Matrix.ext fun i i'' ↦ by
  let ie := singleBlockUnitIdx e hd.hm; let pC := singleBlockPairC hd.hN hd.hm L a
  simp only [Finset.sum_apply, Matrix.sum_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
    Pi.mul_apply, Matrix.mul_apply, singleBlockUnit_apply_eq_ite, hd.antipodeLM_unit]
  have h1 : (∑ p : SingleBlockIdx m, ∑ q : SingleBlockIdx m, hd.coprodCoeff X p q *
      ∑ k', (if p = ⟨a, i, k'⟩ then (1 : ℂ) else 0) *
        if h : q.1 = dual a then pC k' (h ▸ q.2.2) * hd.Ci a (h ▸ q.2.1) i'' else 0) =
      ∑ j', (L a (dual a) *ₘ singleBlockFusDiag Nf X a (dual a))
        ⟨0, i, j'⟩ ⟨e, ie, μDual hd.hN a⟩ * hd.Ci a j' i'' := by
    have hmul : singleBlockCoprod L K X a (dual a) *ₘ L a (dual a) =
        L a (dual a) *ₘ singleBlockFusDiag Nf X a (dual a) := by
      rw [singleBlockCoprod, Matrix.mul_assoc, hd.hKL, Matrix.mul_one]
    rw [← hmul]; simp only [Finset.mul_sum, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    have hq : ∀ q : SingleBlockIdx m, (∑ p : SingleBlockIdx m, ∑ k' : Fin (m a),
        if p = ⟨a, i, k'⟩ then hd.coprodCoeff X p q *
          (if h : q.1 = dual a then
            pC k' (h ▸ q.2.2) * hd.Ci a (h ▸ q.2.1) i'' else 0) else 0) =
        ∑ k' : Fin (m a), hd.coprodCoeff X ⟨a, i, k'⟩ q *
          (if h : q.1 = dual a then pC k' (h ▸ q.2.2) * hd.Ci a (h ▸ q.2.1) i'' else 0) :=
      fun _ ↦ Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ by simp)
    simp_rw [hq]; rw [Fintype.sum_sigma, Finset.sum_eq_single (dual a)
      (fun _ _ hb ↦ by simp [hb]) (by simp)]
    simp only [↓reduceDIte, Fintype.sum_prod_type, Matrix.mul_apply, Fintype.sum_sigma,
      Fin.sum_univ_one, Finset.sum_mul, coprodCoeff, pC, singleBlockPairC, ie]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
  rw [h1]
  have hent : ∀ j', (L a (dual a) *ₘ singleBlockFusDiag Nf X a (dual a))
      ⟨0, i, j'⟩ ⟨e, ie, μDual hd.hN a⟩ =
      singleBlockCounit e hd.hm X * pC i j' := fun j' ↦ by
    rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single e
      (fun _ _ hc ↦ by simp [singleBlockFusDiag, hc]) (by simp)]
    simp only [Fintype.sum_prod_type, singleBlockFusDiag, ↓reduceDIte]
    rw [Finset.sum_eq_single ie (fun _ _ ht ↦ (ht (eq_unitIdx hd.hm hd.hme _)).elim) (by simp),
      Finset.sum_eq_single (μDual hd.hN a) (fun _ _ hμ ↦ by simp [hμ]) (by simp)]
    simp [singleBlockCounit, pC, singleBlockPairC, ie, mul_comm]
  simp_rw [hent, mul_assoc, ← Finset.mul_sum]
  have hcc := congrFun (congrFun (hd.hCCi a) i) i''; rw [Matrix.mul_apply] at hcc; simp [pC, hcc]

/-- **Left antipode axiom:** `∑ S(X_(1)) X_(2) = ε(X) • 1`. -/
theorem antipode_left_axiom (hd : SingleBlockHopfData Nf m e dual F L K)
    (X : SingleBlockBlockAlg m) :
    (∑ p, ∑ q, hd.coprodCoeff X p q •
        (hd.antipodeLM (singleBlockUnit p) * singleBlockUnit q)) =
      singleBlockCounit e hd.hm X • 1 := funext fun a ↦ Matrix.ext fun i i'' ↦ by
  let ie := singleBlockUnitIdx e hd.hm; let pC := singleBlockPairC hd.hN hd.hm L a
  let pB' := singleBlockPairB' hd.hN hd.hm K a
  simp only [Finset.sum_apply, Matrix.sum_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
    Pi.mul_apply, Matrix.mul_apply, singleBlockUnit_apply_eq_ite, hd.antipodeLM_unit]
  have hCiB : ∀ j' k, hd.Ci a j' k = (hd.γ a)⁻¹ * pB' j' k := fun j' k ↦ by
    rw [show pB' = singleBlockPairB' hd.hN hd.hm K a from rfl, hd.pairB'_eq_smul_Ci a]
    simp [inv_mul_cancel_left₀ (hd.hγ a)]
  have h1 : (∑ p : SingleBlockIdx m, ∑ q : SingleBlockIdx m, hd.coprodCoeff X p q *
      ∑ k', (if h : p.1 = dual a then pC i (h ▸ p.2.2) * hd.Ci a (h ▸ p.2.1) k' else 0) *
        if q = ⟨a, k', i''⟩ then (1 : ℂ) else 0) =
      (hd.γ a)⁻¹ * ∑ j, pC i j * (singleBlockFusDiag Nf X (dual a) a *ₘ K (dual a) a)
        ⟨e, ie, μDual' hd.hN a⟩ ⟨0, j, i''⟩ := by
    have hmul : K (dual a) a *ₘ singleBlockCoprod L K X (dual a) a =
        singleBlockFusDiag Nf X (dual a) a *ₘ K (dual a) a := by
      rw [singleBlockCoprod, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hd.hKL, Matrix.one_mul]
    rw [← hmul]; simp only [Finset.mul_sum, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fintype.sum_sigma,
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (dual a) (fun _ _ hb ↦ by simp [hb]) (by simp)]
    simp only [↓reduceDIte, Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_one,
      Fintype.sum_prod_type, Finset.mul_sum, coprodCoeff, hCiB, pB', singleBlockPairB', ie]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1]
  have hent : ∀ j, (singleBlockFusDiag Nf X (dual a) a *ₘ K (dual a) a)
      ⟨e, ie, μDual' hd.hN a⟩ ⟨0, j, i''⟩ =
      singleBlockCounit e hd.hm X * pB' j i'' := fun j ↦ by
    rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single e
      (fun _ _ hc ↦ by simp [singleBlockFusDiag, Ne.symm hc]) (by simp)]
    simp only [Fintype.sum_prod_type, singleBlockFusDiag, ↓reduceDIte]
    rw [Finset.sum_eq_single ie (fun _ _ ht ↦ (ht (eq_unitIdx hd.hm hd.hme _)).elim) (by simp),
      Finset.sum_eq_single (μDual' hd.hN a) (fun _ _ hμ ↦ by simp [Ne.symm hμ]) (by simp)]
    simp [singleBlockCounit, pB', singleBlockPairB', ie]
  simp_rw [hent]
  have hfin : (hd.γ a)⁻¹ * ∑ j, pC i j * (singleBlockCounit e hd.hm X * pB' j i'') =
      singleBlockCounit e hd.hm X * ((hd.γ a)⁻¹ * (pC *ₘ pB') i i'') := by
    rw [Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfin, show pC *ₘ pB' = hd.γ a • 1 from hd.hCB' a]
  simp [inv_mul_cancel_left₀ (hd.hγ a)]

end SingleBlockHopfData

end MPSTensor.MPOSymmetry
