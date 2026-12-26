/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.NormalBlocks.Conjugation
public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.Intertwiner
public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.StringEnds
public import Mathlib.Dynamics.BirkhoffSum.NormedSpace
import QICLean.Analysis.Norm.RootChannel
import QICLean.Channel.Irreducible.CollatzWielandt
import QICLean.Channel.KrausMap.KrausMap
import QICLean.Kraus.IrreducibleAction

/-!
# The zigzag constants of the constituents

Let `V` be an operator tensor with string ends `(X, Y, κ, κ')`, for example a product of two
irreducible tensors, and let `c` be an irreducible diagonal block of `V` with string ends
`(X_c, Y_c, κ_c, κ_c')`. There are intertwiners `T` from the bond of `c` to the bond of `V` and `R`
back,

`Y V^p T = Y T c^p`,  `R V^p X = c^p R X`,

and numbers `s, x > 0` with `T† Y T = s Y_c` and `R X R† = x X_c`. Inserting them into the zigzag
identity of `V` gives `κ s = x κ_c`. The same intertwiners, conjugated, serve the adjoint tensor,
whence `κ' s = x κ_c'`. The quotient `κ / κ'` is therefore the same for `V` and for each of its
constituents.

## Main results

* `MPOTensor.StringEnds.κ_mul_κ'_eq`: `κ κ_c' = κ' κ_c` for each irreducible block `c` of `V`.
-/

@[expose] public section

open MPTensor MPSTensor Filter Topology Matrix

open scoped Matrix Kronecker ComplexOrder

namespace MPOTensor

variable {d D D' : ℕ}

/-! ### Fixed points of power-bounded maps -/

/-- A power-bounded orbit has a fixed point in the closure of its averages: every linear map that is
constant on the orbit takes the same value there. -/
theorem _root_.LinearMap.exists_fixed_of_bounded_orbit {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [AddCommGroup F] [Module ℂ F]
    (Φ : Module.End ℂ E) (x : E) {C : ℝ} (hC : ∀ n, ‖(Φ ^ n) x‖ ≤ C) (ℓ : E →ₗ[ℂ] F) (z : F)
    (hℓ : ∀ n, ℓ ((Φ ^ n) x) = z) : ∃ y, Φ y = y ∧ ℓ y = z := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have horb : ∀ n, Φ^[n] x = (Φ ^ n) x := fun n => (pow_apply_eq_iterate Φ n x).symm
  set a : ℕ → E := fun n => birkhoffAverage ℂ Φ _root_.id (n + 1) x with ha
  have ha' : ∀ n, a n = ((n + 1 : ℕ) : ℂ)⁻¹ • ∑ k ∈ Finset.range (n + 1), (Φ ^ k) x := fun n => by
    simp only [ha, birkhoffAverage, birkhoffSum, id, horb]
  have hbd : ∀ n, a n ∈ Metric.closedBall (0 : E) C := fun n => by
    rw [mem_closedBall_zero_iff, ha', norm_smul, norm_inv, Complex.norm_natCast,
      inv_mul_le_iff₀ (by positivity)]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => hC k).trans (le_of_eq ?_))
    simp
  obtain ⟨y, -, φ, hφ, hy⟩ := (isCompact_closedBall (0 : E) C).tendsto_subseq hbd
  have hΦ : Continuous Φ := Φ.continuous_of_finiteDimensional
  refine ⟨y, ?_, ?_⟩
  · have h1 := tendsto_birkhoffAverage_apply_sub_birkhoffAverage ℂ (f := Φ)
      (x := fun _ : ℕ => x) (g := _root_.id) (u := _root_.id) (F := atTop)
      (isBounded_iff_forall_norm_le.2 ⟨C, by
        rintro _ ⟨⟨n, _⟩, rfl⟩; simpa [horb] using hC n⟩) tendsto_id
    have h2 := (h1.comp (tendsto_add_atTop_nat 1)).comp hφ.tendsto_atTop
    have h3 : Tendsto (fun n => Φ (a (φ n)) - a (φ n)) atTop (𝓝 (Φ y - y)) :=
      ((hΦ.tendsto y).comp hy).sub hy
    refine sub_eq_zero.1 (tendsto_nhds_unique h3 (h2.congr fun n => ?_))
    simp only [Function.comp_apply, ha]
    congr 1
    simp only [birkhoffAverage, birkhoffSum, id, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
  · have hker : ∀ n, a n - x ∈ LinearMap.ker ℓ := fun n => by
      have hx : ℓ x = z := by simpa using hℓ 0
      rw [LinearMap.mem_ker, map_sub, ha', map_smul, map_sum, hx]
      simp only [hℓ, Finset.sum_const, Finset.card_range]
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (by positivity), one_smul,
        sub_self]
    have hmem : y - x ∈ LinearMap.ker ℓ :=
      (Submodule.isClosed_of_finiteDimensional _).mem_of_tendsto (hy.sub_const x)
        (Eventually.of_forall fun n => hker _)
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at hmem
    simpa [hmem] using hℓ 0

/-! ### Operators with boundary matrices -/

theorem kronecker_one_mul_openOp_mul_apply {m n' : Type*}
    (V : MPOTensor d D) (M : Matrix m (Fin D) ℂ)
    (N : Matrix (Fin D) n' ℂ) (n : ℕ) (a : m) (b : n') (σ τ : Fin n → Fin d) :
    ((M ⊗ₖ 1) * openOp V n * (N ⊗ₖ 1) : Matrix (m × (Fin n → Fin d)) (n' × (Fin n → Fin d)) ℂ)
      (a, σ) (b, τ) = (M * Kraus.evalWord V (List.ofFn fun k => (σ k, τ k)) * N) a b := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    openOp, Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The sum over words of `V_w N c_w†` is a partial trace. -/
theorem sum_evalWord_mul_mul_apply (V : MPOTensor d D) (c : MPOTensor d D')
    (N : Matrix (Fin D) (Fin D') ℂ) (n : ℕ) (a : Fin D) (b : Fin D') :
    (∑ w : Fin n → Fin d × Fin d, Kraus.evalWord V (List.ofFn w) * N *
      (Kraus.evalWord c (List.ofFn w))ᴴ) a b =
      ∑ σ, (openOp V n * (N ⊗ₖ (1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)) * (openOp c n)ᴴ)
        (a, σ) (b, σ) := by
  rw [Matrix.sum_apply,
    ← (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin d) fun _ => Fin d).symm.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    openOp, Matrix.of_apply, Matrix.conjTranspose_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  rfl

/-- **The zigzag constants of intertwined tensors.** -/
theorem IsZigzag.mul_eq_mul {V : MPOTensor d D} {c : MPOTensor d D'}
    {X Y : Matrix (Fin D) (Fin D) ℂ} {X' Y' : Matrix (Fin D') (Fin D') ℂ} {κ κ' s x : ℂ}
    (hV : IsZigzag V X Y κ) (hc : IsZigzag c X' Y' κ') (hadm : c.IsAdmissible)
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (hY' : Y'.PosDef)
    {T : Matrix (Fin D) (Fin D') ℂ} {R : Matrix (Fin D') (Fin D) ℂ}
    (hT : ∀ w, Y * Kraus.evalWord V w * T = Y * T * Kraus.evalWord c w)
    (hR : ∀ w, R * Kraus.evalWord V w * X = Kraus.evalWord c w * R * X)
    (hTR : Tᴴ * Y = Y' * R) (hs : Tᴴ * Y * T = s • Y') (hx : R * X * Rᴴ = x • X') :
    κ * s = x * κ' := by
  obtain ⟨k₁, h₁⟩ := hV
  obtain ⟨k₂, h₂⟩ := hc
  set n := max k₁ k₂
  set v := openOp V n
  set u := openOp c n
  let I : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ := 1
  have hTY : Y * T = Rᴴ * Y' := by
    have h := congrArg Matrix.conjTranspose hTR
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hY.eq, hY'.isHermitian.eq] at h
  have e1 : (Y ⊗ₖ I) * v * (T ⊗ₖ I) = (Y ⊗ₖ I) * (T ⊗ₖ I) * u := by
    ext ⟨a, σ⟩ ⟨b, τ⟩
    have h := kronecker_one_mul_openOp_mul_apply c (Y * T) 1 n a b σ τ
    rw [Matrix.one_kronecker_one, Matrix.mul_one, Matrix.mul_one, ← hT,
      ← kronecker_one_mul_openOp_mul_apply] at h
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    exact h.symm
  have e2 : (R ⊗ₖ I) * v * (X ⊗ₖ I) = u * (R ⊗ₖ I) * (X ⊗ₖ I) := by
    ext ⟨a, σ⟩ ⟨b, τ⟩
    have h := kronecker_one_mul_openOp_mul_apply c 1 (R * X) n a b σ τ
    rw [Matrix.one_kronecker_one, Matrix.one_mul, Matrix.one_mul, ← Matrix.mul_assoc, ← hR,
      ← kronecker_one_mul_openOp_mul_apply] at h
    rw [Matrix.mul_assoc u, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    exact h.symm
  have hz : v * (X ⊗ₖ I) * vᴴ * (Y ⊗ₖ I) * v = κ • v := h₁ n (le_max_left _ _)
  have hz' : u * (X' ⊗ₖ I) * uᴴ * (Y' ⊗ₖ I) * u = κ' • u := h₂ n (le_max_right _ _)
  have hk : ∀ {l m k : Type} [Fintype m] (M : Matrix l m ℂ) (N : Matrix m k ℂ),
      (M ⊗ₖ I) * (N ⊗ₖ I) = (M * N) ⊗ₖ I := fun M N => by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hI : ∀ {l m : Type} (M : Matrix l m ℂ), (M ⊗ₖ I)ᴴ = Mᴴ ⊗ₖ I := fun M => by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  have f1 : (Tᴴ ⊗ₖ I) * (Y ⊗ₖ I) = (Y' ⊗ₖ I) * (R ⊗ₖ I) := by rw [hk, hk, hTR]
  have f3 : (Tᴴ ⊗ₖ I) * (Y ⊗ₖ I) * (T ⊗ₖ I) = s • (Y' ⊗ₖ I) := by
    rw [hk, hk, hs, Matrix.smul_kronecker]
  have f4 : (R ⊗ₖ I) * (X ⊗ₖ I) * (Rᴴ ⊗ₖ I) = x • (X' ⊗ₖ I) := by
    rw [hk, hk, hx, Matrix.smul_kronecker]
  have f2 : (Y ⊗ₖ I) * (T ⊗ₖ I) = (Rᴴ ⊗ₖ I) * (Y' ⊗ₖ I) := by rw [hk, hk, hTY]
  have f5 : (R ⊗ₖ I) * (X ⊗ₖ I) * vᴴ * (Rᴴ ⊗ₖ I) = x • ((X' ⊗ₖ I) * uᴴ) := by
    have h := congrArg Matrix.conjTranspose e2
    simp only [Matrix.conjTranspose_mul, hI, hX.eq] at h
    calc _ = (R ⊗ₖ I) * ((X ⊗ₖ I) * (vᴴ * (Rᴴ ⊗ₖ I))) := by simp only [Matrix.mul_assoc]
      _ = (R ⊗ₖ I) * (X ⊗ₖ I) * (Rᴴ ⊗ₖ I) * uᴴ := by rw [h]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [f4, Matrix.smul_mul]
  have key : (κ * s) • ((Y' ⊗ₖ I) * u) = (x * κ') • ((Y' ⊗ₖ I) * u) := by
    calc (κ * s) • ((Y' ⊗ₖ I) * u)
        = κ • ((Tᴴ ⊗ₖ I) * ((Y ⊗ₖ I) * (T ⊗ₖ I) * u)) := by
          rw [mul_smul, ← Matrix.smul_mul, ← f3]; simp only [Matrix.mul_assoc]
      _ = (Tᴴ ⊗ₖ I) * (Y ⊗ₖ I) * (κ • v) * (T ⊗ₖ I) := by
          rw [← e1]; simp only [Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul]
      _ = (Y' ⊗ₖ I) * ((R ⊗ₖ I) * v * (X ⊗ₖ I)) * vᴴ * ((Y ⊗ₖ I) * v * (T ⊗ₖ I)) := by
          rw [← hz, f1]; simp only [Matrix.mul_assoc]
      _ = (Y' ⊗ₖ I) * u * ((R ⊗ₖ I) * (X ⊗ₖ I) * vᴴ * (Rᴴ ⊗ₖ I)) * (Y' ⊗ₖ I) * u := by
          rw [e1, e2, f2]; simp only [Matrix.mul_assoc]
      _ = x • ((Y' ⊗ₖ I) * (u * (X' ⊗ₖ I) * uᴴ * (Y' ⊗ₖ I) * u)) := by
          rw [f5]; simp only [Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul]
      _ = _ := by rw [hz', Matrix.mul_smul, smul_smul]
  by_contra hne
  have h0 : (Y' ⊗ₖ I) * u = 0 := by
    rw [← sub_eq_zero, ← sub_smul] at key
    exact (smul_eq_zero.1 key).resolve_left (sub_ne_zero.2 hne)
  have hu : u = 0 := by
    have hdet := (Matrix.isUnit_iff_isUnit_det (Y' ⊗ₖ I)).1 (hY'.kronecker Matrix.PosDef.one).isUnit
    rw [← Matrix.nonsing_inv_mul_cancel_left _ u hdet, h0, Matrix.mul_zero]
  obtain ⟨w, hw, hw0⟩ := exists_length_eq_and_evalWord_ne_zero hadm n
  refine hw0 (Matrix.ext fun a b => ?_)
  have h := congrFun₂ hu (a, fun l => (w[l]'(by simp [hw])).1) (b, fun l => (w[l]'(by simp [hw])).2)
  simp only [u, openOp, Matrix.of_apply] at h
  rw [show w = List.ofFn fun l : Fin n => w[l]'(by simp [hw]) from
    List.ext_getElem (by simp [hw]) (by simp)]
  exact h

/-! ### Irreducible tensors -/

theorem _root_.MPTensor.IsAdmissible.mapStar {α : Type*} {c : MPTensor α (Fin D')}
    (hc : c.IsAdmissible) : (MPSTensor.mapStar c).IsAdmissible := by
  refine ⟨(Kraus.isIrreducibleAction_iff_isIrreducibleFamily _).2
    ((Kraus.isIrreducibleAction_iff_isIrreducibleFamily _).1 hc.isIrreducibleAction).mapStar, ?_⟩
  obtain ⟨p, hp⟩ := hc.exists_ne_zero
  exact ⟨p, fun h => hp (by simpa using congrArg conjMat h)⟩

theorem _root_.MPTensor.IsAdmissible.conjTranspose {α : Type*} {c : MPTensor α (Fin D')}
    (hc : c.IsAdmissible) : IsAdmissible fun p => (c p)ᴴ :=
  hc.mapStar.transpose

theorem _root_.MPTensor.IsAdmissible.physicalAdjointTensor {c : MPOTensor d D'}
    (hc : c.IsAdmissible) : IsAdmissible (physicalAdjointTensor c) := by
  refine ⟨fun W hW => hc.mapStar.isIrreducibleAction W fun p v hv => hW (p.2, p.1) v hv, ?_⟩
  obtain ⟨p, hp⟩ := hc.mapStar.exists_ne_zero
  exact ⟨(p.2, p.1), hp⟩

/-- The Hermitian fixed points of an irreducible family are the real multiples of a positive
definite one. -/
theorem exists_eq_smul_of_sum_eq {ι : Type*} [Fintype ι] {c : MPTensor ι (Fin D')}
    (hc : c.IsAdmissible) {δ : ℝ} (hδ : 0 ≤ δ)
    {X H : Matrix (Fin D') (Fin D') ℂ} (hX : X.PosDef)
    (hcX : ∑ p, c p * X * (c p)ᴴ = (δ : ℂ) • X) (hH : H.IsHermitian)
    (hcH : ∑ p, c p * H * (c p)ᴴ = (δ : ℂ) • H) : ∃ s : ℝ, H = (s : ℂ) • X := by
  have : NeZero D' := ⟨(dim_pos_of_exists_ne_zero hc.exists_ne_zero).ne'⟩
  obtain ⟨s, hs⟩ := isHermitian_eigenvector_eq_smul_of_irreducible_positive (Kraus.mapLM c)
    (Kraus.isPositiveMap_mapLM c) (Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily c
      ((Kraus.isIrreducibleAction_iff_isIrreducibleFamily c).1 hc.isIrreducibleAction))
    hδ hX hcX hH hcH
  refine ⟨s.re, ?_⟩
  have h : (star s - s) • X = 0 := by
    rw [sub_smul, ← hs, sub_eq_zero]
    calc _ = Hᴴ := by rw [hs, Matrix.conjTranspose_smul, hX.isHermitian.eq]
      _ = H := hH
  have hX0 : X ≠ 0 := fun h0 => by
    have := hX.trace_pos
    simp [h0] at this
  rw [Complex.conj_eq_iff_re.1 (sub_eq_zero.1 ((smul_eq_zero.1 h).resolve_right hX0))]
  exact hs

/-! ### Existence of the intertwiners -/

open scoped Matrix.Norms.L2Operator in
theorem IsBounded.exists_norm_sum_evalWord_le {V : MPOTensor d D} {c : MPOTensor d D'}
    (hV : IsBounded V) (hc : IsBounded c) (N : Matrix (Fin D) (Fin D') ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n a b, ‖(∑ w : Fin n → Fin d × Fin d, Kraus.evalWord V (List.ofFn w) * N *
      (Kraus.evalWord c (List.ofFn w))ᴴ) a b‖ ≤ C * (d : ℝ) ^ n := by
  obtain ⟨v, hv⟩ := hV
  obtain ⟨u, hu⟩ := hc
  have hv0 := (norm_nonneg _).trans (hv 0)
  have hu0 := (norm_nonneg _).trans (hu 0)
  refine ⟨v * ‖N‖ * u, by positivity, fun n a b => ?_⟩
  have h : ‖openOp V n * (N ⊗ₖ (1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)) * (openOp c n)ᴴ‖ ≤
      v * ‖N‖ * u := by
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose]
    exact mul_le_mul ((Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul (hv n) (Matrix.l2_opNorm_kronecker_one_le N) (norm_nonneg _) hv0)) (hu n)
      (norm_nonneg _) (by positivity)
  rw [sum_evalWord_mul_mul_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun σ _ =>
    (Matrix.norm_apply_le_l2_opNorm _ _ _).trans h).trans (le_of_eq ?_))
  simp [mul_comm]

/-- The mixed map `N ↦ d⁻¹ ∑_p V^p N (c^p)†`. -/
noncomputable def mixedMap (V : MPOTensor d D) (c : MPOTensor d D') :
    Module.End ℂ (Matrix (Fin D) (Fin D') ℂ) where
  toFun N := (d : ℂ)⁻¹ • ∑ p, V p * N * (c p)ᴴ
  map_add' _ _ := by simp [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' r _ := by simp [← Finset.smul_sum, smul_comm r]

theorem mixedMap_apply (V : MPOTensor d D) (c : MPOTensor d D') (N : Matrix (Fin D) (Fin D') ℂ) :
    mixedMap V c N = (d : ℂ)⁻¹ • ∑ p, V p * N * (c p)ᴴ := rfl

theorem mixedMap_pow_apply (V : MPOTensor d D) (c : MPOTensor d D') (n : ℕ)
    (N : Matrix (Fin D) (Fin D') ℂ) : (mixedMap V c ^ n) N = ((d : ℂ)⁻¹) ^ n •
      ∑ w : Fin n → Fin d × Fin d, Kraus.evalWord V (List.ofFn w) * N *
        (Kraus.evalWord c (List.ofFn w))ᴴ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul,
      ← (Fin.consEquiv fun _ => Fin d × Fin d).sum_comp,
      Fintype.sum_prod_type (γ := Matrix _ _ ℂ), mixedMap_apply, pow_succ, mul_smul]
    refine congrArg _ (congrArg _ ?_)
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp [Fin.consEquiv, Kraus.evalWord_cons, Matrix.mul_assoc]

open scoped Matrix.Norms.Elementwise in
/-- **Existence of intertwiners.** -/
theorem exists_intertwiner [NeZero d] {V : MPOTensor d D} {c : MPOTensor d D'}
    (hadm : c.IsAdmissible) {L : Matrix (Fin D') (Fin D) ℂ} {R₀ : Matrix (Fin D) (Fin D') ℂ}
    (hc : ∀ w, L * Kraus.evalWord V w * R₀ = Kraus.evalWord c w)
    (hbV : IsBounded V) (hbc : IsBounded c)
    {X Y : Matrix (Fin D) (Fin D) ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (hVX : ∑ p, V p * X * (V p)ᴴ = (d : ℂ) • X) (hVY : ∑ p, (V p)ᴴ * Y * V p = (d : ℂ) • Y)
    {X' Y' : Matrix (Fin D') (Fin D') ℂ} (hX' : X'.PosDef) (hY' : Y'.PosDef)
    (hcX : ∑ p, c p * X' * (c p)ᴴ = (d : ℂ) • X') (hcY : ∑ p, (c p)ᴴ * Y' * c p = (d : ℂ) • Y') :
    ∃ (T : Matrix (Fin D) (Fin D') ℂ) (R : Matrix (Fin D') (Fin D) ℂ) (s x : ℝ),
      (∀ w, Y * Kraus.evalWord V w * T = Y * T * Kraus.evalWord c w) ∧
      (∀ w, R * Kraus.evalWord V w * X = Kraus.evalWord c w * R * X) ∧
      Tᴴ * Y = Y' * R ∧ Tᴴ * Y * T = (s : ℂ) • Y' ∧ R * X * Rᴴ = (x : ℂ) • X' ∧
      L * T = 1 ∧ ∀ n, ∑ w : Fin n → Fin d × Fin d, Kraus.evalWord V (List.ofFn w) * (T * X') *
        (Kraus.evalWord c (List.ofFn w))ᴴ = (d : ℂ) ^ n • (T * X') := by
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have hd0 : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_neZero d
  have hdet := (Matrix.isUnit_iff_isUnit_det X').1 hX'.isUnit
  -- a fixed point of the mixed map
  obtain ⟨C, hC0, hC⟩ := hbV.exists_norm_sum_evalWord_le hbc (R₀ * X')
  obtain ⟨N, hN, hLN⟩ := (mixedMap V c).exists_fixed_of_bounded_orbit (R₀ * X') (C := C)
    (fun n => by
      refine (Matrix.norm_le_iff hC0).2 fun a b => ?_
      rw [mixedMap_pow_apply, Matrix.smul_apply, norm_smul, norm_pow, norm_inv,
        Complex.norm_natCast, inv_pow, inv_mul_le_iff₀ (by positivity), mul_comm]
      exact hC n a b)
    { toFun := fun N => L * N
      map_add' := Matrix.mul_add L
      map_smul' := fun r N => Matrix.mul_smul L r N } X' (fun n => by
      change L * (mixedMap V c ^ n) (R₀ * X') = X'
      have h : (mixedMap c c ^ n) X' = X' := by
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [pow_succ, mul_apply_eq_comp, mixedMap_apply, hcX, smul_smul, inv_mul_cancel₀ hd,
            one_smul, ih]
      rw [mixedMap_pow_apply] at h ⊢
      conv_rhs => rw [← h]
      rw [Matrix.mul_smul, Matrix.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← hc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc])
  obtain ⟨T, rfl⟩ : ∃ T, N = T * X' := ⟨N * X'⁻¹, by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]⟩
  have hpow : ∀ n, ∑ w : Fin n → Fin d × Fin d, Kraus.evalWord V (List.ofFn w) * (T * X') *
      (Kraus.evalWord c (List.ofFn w))ᴴ = (d : ℂ) ^ n • (T * X') := fun n => by
    have h : (mixedMap V c ^ n) (T * X') = T * X' := by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ, mul_apply_eq_comp, hN, ih]
    rw [mixedMap_pow_apply] at h
    conv_rhs => rw [← h, smul_smul, ← mul_pow, mul_inv_cancel₀ hd, one_pow, one_smul]
  have hLT : L * T = 1 := by
    have h : L * T * X' = X' := by rw [Matrix.mul_assoc]; exact hLN
    rw [← Matrix.mul_nonsing_inv_cancel_right X' (L * T) hdet, h, Matrix.mul_nonsing_inv _ hdet]
  have hT1 : ∑ p, V p * (T * X') * (c p)ᴴ = (d : ℂ) • (T * X') := by
    conv_rhs => rw [← hN, mixedMap_apply]
    rw [smul_smul, mul_inv_cancel₀ hd, one_smul]
  have hδ : star (d : ℂ) = d := by simp
  obtain ⟨h1, h2⟩ := hY.mul_mul_eq_of_sum_eq hδ hVY hX' hcX hT1
  -- the dual intertwiner
  have hdet' := (Matrix.isUnit_iff_isUnit_det Y').1 hY'.isUnit
  obtain ⟨R, hR⟩ : ∃ R, Tᴴ * Y = Y' * R := ⟨Y'⁻¹ * (Tᴴ * Y), by
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ hdet']⟩
  have hTY : Rᴴ * Y' = Y * T := by
    have h := congrArg Matrix.conjTranspose hR
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hY.isHermitian.eq, hY'.isHermitian.eq] at h
    exact h.symm
  obtain ⟨h3, h4⟩ := hX.mul_mul_eq_of_sum_eq (U := fun p => (V p)ᴴ) (u := fun p => (c p)ᴴ) hδ
    (by simpa only [Matrix.conjTranspose_conjTranspose] using hVX) hY'
    (by simpa only [Matrix.conjTranspose_conjTranspose] using hcY) (T := Rᴴ) (by
      simp only [Matrix.conjTranspose_conjTranspose, hTY]
      rw [← Matrix.smul_mul, ← hVY, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Matrix.mul_assoc]
      rw [← h1])
  simp only [Matrix.conjTranspose_conjTranspose] at h4
  obtain ⟨s, hs⟩ := exists_eq_smul_of_sum_eq hadm.conjTranspose hd0.le hY'
    (by simpa only [Matrix.conjTranspose_conjTranspose, Complex.ofReal_natCast] using hcY)
    (H := Tᴴ * Y * T) (hY.conjTranspose_mul_mul_same T).isHermitian
    (by simpa only [Matrix.conjTranspose_conjTranspose, Complex.ofReal_natCast] using h2)
  obtain ⟨x, hx⟩ := exists_eq_smul_of_sum_eq hadm hd0.le hX' (by simpa using hcX)
    (H := R * X * Rᴴ) (hX.mul_mul_conjTranspose_same R).isHermitian (by simpa using h4)
  refine ⟨T, R, s, x, hY.mul_evalWord_mul_eq hVY h1, fun w => ?_, hR, hs, hx, hLT, hpow⟩
  have h5 := hX.mul_evalWord_mul_eq (U := fun p => (V p)ᴴ) (u := fun p => (c p)ᴴ) (δ := (d : ℂ))
    (by simpa only [Matrix.conjTranspose_conjTranspose] using hVX) h3 w.reverse
  have h6 := congrArg Matrix.conjTranspose h5
  simp only [← Kraus.evalWord_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hX.isHermitian.eq] at h6
  simpa only [Matrix.mul_assoc] using h6

/-! ### Constituents -/

/-- The words of the adjoint tensor. -/
theorem evalWord_physicalAdjointTensor_eq_conjMat (V : MPOTensor d D) (w : List (Fin d × Fin d)) :
    Kraus.evalWord (physicalAdjointTensor V) w =
      conjMat (Kraus.evalWord V (w.map Prod.swap)) := by
  induction w with
  | nil => ext a b; simp [Matrix.one_apply, apply_ite]
  | cons p w ih =>
    rw [Kraus.evalWord_cons, ih, List.map_cons, Kraus.evalWord_cons, conjMat_mul]
    rfl

/-- **The zigzag constants of the constituents.** Let `c` be an irreducible block of `V`, both with
string ends. Then `κ κ_c' = κ' κ_c`: the quotient `κ / κ'` is the same for all constituents. -/
theorem StringEnds.κ_mul_κ'_eq [NeZero d] {V : MPOTensor d D} {c : MPOTensor d D'}
    (S : StringEnds V) (S' : StringEnds c) (hadm : c.IsAdmissible) (hκ : S.κ ≠ 0)
    (hcX : ∑ p, c p * S'.X * (c p)ᴴ = (d : ℂ) • S'.X)
    (hcY : ∑ p, (c p)ᴴ * S'.Y * c p = (d : ℂ) • S'.Y)
    {L : Matrix (Fin D') (Fin D) ℂ} {R₀ : Matrix (Fin D) (Fin D') ℂ}
    (hc : ∀ w, L * Kraus.evalWord V w * R₀ = Kraus.evalWord c w) :
    S.κ * S'.κ' = S.κ' * S'.κ := by
  obtain ⟨X, Y, hX, hY, hVX, hVY, hz, hz'⟩ := S.exists_fixed
  obtain ⟨T, R, s, x, hT, hR, hTR, hs, hx, hLT, hsum⟩ := exists_intertwiner hadm hc S.isBounded
    S'.isBounded hX hY hVX hVY S'.posDef_X S'.posDef_Y hcX hcY
  have h1 : S.κ * s = x * S'.κ := hz.mul_eq_mul S'.zigzag hadm hX.isHermitian hY.isHermitian
    S'.posDef_Y hT hR hTR hs hx
  have h2 : S.κ' * s = x * S'.κ' := by
    refine hz'.mul_eq_mul S'.zigzag' hadm.physicalAdjointTensor (T := conjMat T) (R := conjMat R)
      ?_ ?_ S'.posDef_Y.conjMat (fun w => ?_) (fun w => ?_) ?_ ?_ ?_
    · rw [Matrix.IsHermitian, ← conjMat_conjTranspose, hX.isHermitian.eq]
    · rw [Matrix.IsHermitian, ← conjMat_conjTranspose, hY.isHermitian.eq]
    · simp only [evalWord_physicalAdjointTensor_eq_conjMat, ← conjMat_mul, hT]
    · simp only [evalWord_physicalAdjointTensor_eq_conjMat, ← conjMat_mul, hR]
    · simp only [← conjMat_conjTranspose, ← conjMat_mul, hTR]
    · simp only [← conjMat_conjTranspose, ← conjMat_mul, hs, conjMat_smul_ofReal]
    · simp only [← conjMat_conjTranspose, ← conjMat_mul, hx, conjMat_smul_ofReal]
  -- the factor `s` does not vanish
  have hs0 : (s : ℂ) ≠ 0 := by
    intro h0
    have hYT : Y * T = 0 := by
      refine hY.mul_eq_zero_of_sum_trace_eq_zero (ι := Unit) Matrix.PosDef.one (fun _ => T) ?_ ()
      rw [Fintype.sum_unique, Matrix.mul_one, Matrix.mul_assoc, Matrix.trace_mul_comm, hs, h0,
        zero_smul, Matrix.trace_zero]
    obtain ⟨k, hk⟩ := hz
    let I : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ := 1
    -- the long words of `V` vanish on `T`
    have h3 : (Y ⊗ₖ I) * openOp V k * (T ⊗ₖ I) = 0 := by
      ext ⟨a, σ⟩ ⟨b, τ⟩
      rw [kronecker_one_mul_openOp_mul_apply, hT, hYT, Matrix.zero_mul]
      rfl
    have h4 : openOp V k * (T ⊗ₖ I) = 0 := by
      suffices h : S.κ • (openOp V k * (T ⊗ₖ I)) = 0 from (smul_eq_zero.1 h).resolve_left hκ
      rw [← Matrix.smul_mul, ← hk k le_rfl, Matrix.mul_assoc, Matrix.mul_assoc (openGram V X k),
        ← Matrix.mul_assoc (Y ⊗ₖ I), h3, Matrix.mul_zero]
    have h5 : ∀ w : Fin k → Fin d × Fin d, Kraus.evalWord V (List.ofFn w) * T = 0 := fun w => by
      ext a b
      have h := kronecker_one_mul_openOp_mul_apply V 1 T k a b (fun l => (w l).1) fun l => (w l).2
      rw [Matrix.one_kronecker_one, Matrix.one_mul, Matrix.one_mul, h4] at h
      exact h.symm
    have h6 := hsum k
    simp only [← Matrix.mul_assoc, h5, Matrix.zero_mul, Finset.sum_const_zero] at h6
    have h7 : T * S'.X = 0 := (smul_eq_zero.1 h6.symm).resolve_left
      (pow_ne_zero k (by exact_mod_cast NeZero.ne d))
    have h8 : T = 0 := by
      rw [← Matrix.mul_nonsing_inv_cancel_right S'.X T
        ((Matrix.isUnit_iff_isUnit_det _).1 S'.posDef_X.isUnit), h7, Matrix.zero_mul]
    have : NeZero D' := ⟨(dim_pos_of_exists_ne_zero hadm.exists_ne_zero).ne'⟩
    rw [h8, Matrix.mul_zero] at hLT
    exact zero_ne_one hLT
  refine mul_right_cancel₀ hs0 ?_
  linear_combination S'.κ' * h1 - S'.κ * h2

end MPOTensor
