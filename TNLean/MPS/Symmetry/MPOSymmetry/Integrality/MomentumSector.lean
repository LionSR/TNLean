/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.TranslationFusion

/-!
# Momentum sectors of a symmetry whose fusion involves translations

On a chain of length `L` let `ζ ^ L = 1` and let `P_ζ = L⁻¹ ∑_k ζ^{-k} T^k` be the projection onto
the momentum sector `T = ζ`. In this sector translations act as the phase `ζ`, so the operators
`Q_a = O_a P_ζ` represent the fusion algebra at the phase `ζ`. A spectral projection `p` of its
Casimir element therefore acts as an idempotent, whose rank `∑_a p_{ae} tr Q_a` is a natural
number, and `L d ^ (-L)` times this rank tends to `p_{ee}`.

A field endomorphism `σ` of `ℂ` that fixes the entries of the tensors sends the sector `ζ` to the
sector `σ ζ` and preserves both ranks, that of the operator on the chain and that of `p` in the
regular representation. An eigenvalue `f` of the Casimir element at `ζ` is therefore close to the
eigenvalue `σ f` at `σ ζ`, although `σ` is not continuous.

## Main definitions

* `MPOTensor.momentumProjection`.
* `MPOTensor.traceDefect`.

## Main results

* `MPOTensor.IsMPOFusionUpToTranslation.momentum_mul`.
* `MPOTensor.IsMPOFusionUpToTranslation.norm_trace_momentum_sub_le`.
* `MPOTensor.casimirProjection_phaseMatrix_map`.
* `MPOTensor.IsMPOFusionUpToTranslation.norm_inv_sub_inv_le`.
-/

@[expose] public section

open MPTensor MPSTensor Filter Topology Polynomial

open scoped Matrix ComplexConjugate

namespace MPOTensor

/-! ### The momentum projection -/

private theorem sum_centeredShifts {M : Type*} [AddCommMonoid M] (L : ℕ) (g : ℤ → M) :
    ∑ k ∈ centeredShifts L, g k = ∑ j ∈ Finset.range L, g (-(L / 2 : ℕ) + j) := by
  refine (Finset.sum_nbij' (fun j : ℕ => (-(L / 2 : ℕ) + j : ℤ)) (fun k => (k + (L / 2 : ℕ)).toNat)
    ?_ ?_ ?_ ?_ fun _ _ => rfl).symm <;>
  · simp only [centeredShifts, Finset.mem_Ico, Finset.mem_range]
    intros
    lia

theorem card_centeredShifts (L : ℕ) : (centeredShifts L).card = L := by
  have := sum_centeredShifts L fun _ => 1
  simpa using this

theorem zero_mem_centeredShifts {L : ℕ} (hL : 0 < L) : (0 : ℤ) ∈ centeredShifts L := by
  simp only [centeredShifts, Finset.mem_Ico]
  lia

/-- The projection `L⁻¹ ∑_k ζ^{-k} T^k` onto the momentum sector `T = ζ`. -/
noncomputable def momentumProjection (d L : ℕ) (ζ : Circle) :
    Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ :=
  (L : ℂ)⁻¹ • ∑ k ∈ centeredShifts L, ((ζ ^ (-k) : Circle) : ℂ) • translation d L k

variable {d L : ℕ} {ζ : Circle}

/-- Translations act as powers of `ζ` in the momentum sector. -/
theorem translation_mul_momentumProjection (hζ : ζ ^ L = 1) (k : ℤ) :
    translation d L k * momentumProjection d L ζ =
      ((ζ ^ k : Circle) : ℂ) • momentumProjection d L ζ := by
  have h1 : translation d L 1 * momentumProjection d L ζ = (ζ : ℂ) • momentumProjection d L ζ := by
    let g : ℤ → Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ := fun k =>
      ((ζ ^ (-k) : Circle) : ℂ) • translation d L k
    have hg : ∀ k, translation d L 1 * g k = (ζ : ℂ) • g (k + 1) := fun k => by
      simp only [g, Matrix.mul_smul, smul_smul, ← translation_add, add_comm 1 k, ← Circle.coe_mul,
        ← zpow_one_add]
      congr 3
      ring
    have hper : ∀ k, g (k + L) = g k := fun k => by
      simp only [g, translation_add, translation_length, zpow_add, zpow_neg, zpow_natCast, hζ,
        mul_one]
    have hsum : ∑ k ∈ centeredShifts L, g (k + 1) = ∑ k ∈ centeredShifts L, g k := by
      rw [sum_centeredShifts, sum_centeredShifts, ← sub_eq_zero, ← Finset.sum_sub_distrib]
      have := Finset.sum_range_sub (fun j : ℕ => g (-(L / 2 : ℕ) + j)) L
      rw [hper, Nat.cast_zero, add_zero, sub_self] at this
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using this
    change translation d L 1 * ((L : ℂ)⁻¹ • ∑ k ∈ centeredShifts L, g k) =
      (ζ : ℂ) • ((L : ℂ)⁻¹ • ∑ k ∈ centeredShifts L, g k)
    rw [Matrix.mul_smul, Finset.mul_sum, Finset.sum_congr rfl fun k _ => hg k, ← Finset.smul_sum,
      hsum, smul_comm]
  have h2 : translation d L (-1) * momentumProjection d L ζ =
      ((ζ⁻¹ : Circle) : ℂ) • momentumProjection d L ζ := by
    have h := congrArg (fun M => ((ζ⁻¹ : Circle) : ℂ) • (translation d L (-1) * M)) h1
    simp only [← Matrix.mul_assoc, translation_neg_mul_self, Matrix.one_mul, Matrix.mul_smul,
      smul_smul, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_smul] at h
    exact h.symm
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [translation_add, Matrix.mul_assoc, h1, Matrix.mul_smul, ih, smul_smul, ← Circle.coe_mul,
      zpow_add_one, mul_comm]
  | pred k ih =>
    rw [sub_eq_add_neg, translation_add, Matrix.mul_assoc, h2, Matrix.mul_smul, ih, smul_smul,
      ← Circle.coe_mul, ← sub_eq_add_neg, zpow_sub_one, mul_comm]

theorem momentumProjection_mul_self (hL : 0 < L) (hζ : ζ ^ L = 1) :
    momentumProjection d L ζ * momentumProjection d L ζ = momentumProjection d L ζ := by
  conv_lhs => enter [1]; rw [momentumProjection]
  rw [Matrix.smul_mul, Finset.sum_mul, Finset.sum_congr rfl fun k _ => by
    rw [Matrix.smul_mul, translation_mul_momentumProjection hζ, smul_smul, ← Circle.coe_mul,
      ← zpow_add, neg_add_cancel, zpow_zero, Circle.coe_one, one_smul],
    Finset.sum_const, card_centeredShifts, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast hL.ne'), one_smul]

theorem mpo_mul_momentumProjection_comm {D : ℕ} (A : MPOTensor d D) :
    mpo A L * momentumProjection d L ζ = momentumProjection d L ζ * mpo A L := by
  simp only [momentumProjection, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul,
    translation_mul_mpo_comm]

theorem trace_mpo_mul_momentumProjection {D : ℕ} (A : MPOTensor d D) :
    (mpo A L * momentumProjection d L ζ).trace =
      (L : ℂ)⁻¹ * ∑ k ∈ centeredShifts L, ((ζ ^ (-k) : Circle) : ℂ) *
        (translation d L k * mpo A L).trace := by
  simp only [momentumProjection, Matrix.mul_smul, Finset.mul_sum, Matrix.trace_smul,
    Matrix.trace_sum, smul_eq_mul, translation_mul_mpo_comm]

/-! ### Representation of the fusion algebra in a momentum sector -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {χ : ι → ℕ}

/-- The sum over the labels and the translations of the chain of the distances of
`d ^ (-L) tr (T^k O_a)` from its limit. -/
noncomputable def traceDefect (O : ∀ a, MPOTensor d (χ a)) (e : ι) (L : ℕ) : ℝ :=
  ∑ a, ∑ k ∈ centeredShifts L,
    ‖(translation d L k * mpo (O a) L).trace / (d : ℂ) ^ L - if a = e ∧ k = 0 then 1 else 0‖

namespace IsMPOFusionUpToTranslation

variable {O : ∀ a, MPOTensor d (χ a)} {N : ι → ι → ι → ℕ} {e : ι}
  {dual : ι → ι} {s : ∀ a b c, Fin (N a b c) → ℤ} {r : ι → ℤ}

theorem tendsto_traceDefect (h : IsMPOFusionUpToTranslation O N e dual s r) (hd : 1 < d) :
    Tendsto (traceDefect O e) atTop (𝓝 0) := by
  have := tendsto_finsetSum Finset.univ fun a _ =>
    tendsto_sum_norm_trace_translation_mul_mpo_sub hd (h.isAdmissible a)
      (fun L hL => h.sum_norm_sq_mpo_le a hL)
      (l := fun k => if a = e ∧ k = 0 then 1 else 0)
      (summable_of_ne_finset_zero (s := {0}) fun k hk => by simp_all)
      (h.tendsto_trace_div hd a)
  rw [Finset.sum_const_zero] at this
  exact this

/-- The operators `O_a P_ζ` represent the fusion algebra at the phase `ζ`. -/
theorem momentum_mul (h : IsMPOFusionUpToTranslation O N e dual s r) (hL : 0 < L)
    (hζ : ζ ^ L = 1) (a b : ι) :
    mpo (O a) L * momentumProjection d L ζ * (mpo (O b) L * momentumProjection d L ζ) =
      ∑ c, phaseMatrix s ζ a c b • (mpo (O c) L * momentumProjection d L ζ) := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ (mpo (O b) L), ← mpo_mul_momentumProjection_comm,
    Matrix.mul_assoc, momentumProjection_mul_self hL hζ, ← Matrix.mul_assoc,
    h.mpo_mul_mpo a b L hL]
  simp only [Finset.sum_mul, translation_mul_mpo_comm, Matrix.mul_assoc,
    translation_mul_momentumProjection hζ, Matrix.mul_smul, phaseMatrix, Matrix.of_apply,
    Finset.sum_smul]

omit [Fintype ι] in
/-- In a momentum sector, `L d ^ (-L) tr (O_a P_ζ)` is close to `δ_{ae}`. -/
theorem norm_trace_momentum_sub_le [NeZero d] (hL : 0 < L) (a : ι) :
    ‖(L : ℂ) / (d : ℂ) ^ L * (mpo (O a) L * momentumProjection d L ζ).trace -
      if a = e then 1 else 0‖ ≤ ∑ k ∈ centeredShifts L,
        ‖(translation d L k * mpo (O a) L).trace / (d : ℂ) ^ L -
          if a = e ∧ k = 0 then 1 else 0‖ := by
  have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have h1 : (if a = e then (1 : ℂ) else 0) = ∑ k ∈ centeredShifts L,
      ((ζ ^ (-k) : Circle) : ℂ) * if a = e ∧ k = 0 then 1 else 0 := by
    rw [Finset.sum_eq_single_of_mem 0 (zero_mem_centeredShifts hL) fun k _ hk => by simp [hk]]
    simp
  rw [trace_mpo_mul_momentumProjection, h1, ← mul_assoc, div_mul_eq_mul_div, mul_inv_cancel₀ hL0,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => le_of_eq ?_)
  rw [mul_left_comm, ← mul_sub, norm_mul, Circle.norm_coe, one_mul, one_div_mul_eq_div]

end IsMPOFusionUpToTranslation

/-! ### Field endomorphisms -/

section Conjugation

variable {N : ι → ι → ι → ℕ} {s : ∀ a b c, Fin (N a b c) → ℤ} {σ : ℂ →+* ℂ} {ζ' : Circle}

private theorem map_circle_zpow (hσ : σ ζ = ζ') (k : ℤ) :
    σ ((ζ ^ k : Circle) : ℂ) = ((ζ' ^ k : Circle) : ℂ) := by
  rw [Circle.coe_zpow, Circle.coe_zpow, map_zpow₀, hσ]

omit [Fintype ι] [DecidableEq ι] in
theorem phaseMatrix_map (hσ : σ ζ = ζ') (a : ι) :
    (phaseMatrix s ζ a).map σ = phaseMatrix s ζ' a := by
  ext c b
  simp only [phaseMatrix, Matrix.map_apply, Matrix.of_apply, map_sum, map_circle_zpow hσ]

omit [DecidableEq ι] in
theorem casimir_phaseMatrix_map (hσ : σ ζ = ζ') :
    (casimir (phaseMatrix s ζ)).map σ = casimir (phaseMatrix s ζ') := by
  classical
  have hstar : ∀ a, ((phaseMatrix s ζ a)ᴴ).map σ = (phaseMatrix s ζ' a)ᴴ := fun a => by
    ext c b
    simp only [phaseMatrix, Matrix.map_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      star_sum, map_sum, Complex.star_def, ← Circle.coe_inv_eq_conj, ← zpow_neg,
      map_circle_zpow hσ]
  rw [casimir, ← RingHom.mapMatrix_apply, map_sum]
  simp only [map_mul, RingHom.mapMatrix_apply, phaseMatrix_map hσ, hstar]
  rfl

theorem map_mem_casimirNodes (hσ : σ ζ = ζ') {f : ℂ} (hf : f ∈ casimirNodes (phaseMatrix s ζ)) :
    σ f ∈ casimirNodes (phaseMatrix s ζ') := by
  rw [mem_casimirNodes] at hf ⊢
  rw [← casimir_phaseMatrix_map hσ, Matrix.charpoly_map]
  exact IsRoot.map (f := σ) hf

/-- A field endomorphism sends spectral projections at `ζ` to spectral projections at `σ ζ`. -/
theorem casimirProjection_phaseMatrix_map (hσ : σ ζ = ζ') {f : ℂ} :
    (casimirProjection (phaseMatrix s ζ) f).map σ = casimirProjection (phaseMatrix s ζ') (σ f) := by
  have hroots : ∀ y ∈ casimirNodes (phaseMatrix s ζ'),
      ∃ x ∈ casimirNodes (phaseMatrix s ζ), σ x = y := fun y hy => by
    rw [casimirNodes, ← casimir_phaseMatrix_map hσ, Matrix.charpoly_map, Multiset.mem_toFinset,
      (IsAlgClosed.splits _).roots_map] at hy
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
    exact ⟨x, Multiset.mem_toFinset.2 hx, rfl⟩
  have hmap : ∀ p : ℂ[X], (aeval (casimir (phaseMatrix s ζ)) p).map σ =
      aeval (casimir (phaseMatrix s ζ')) (p.map σ) := fun p => by
    rw [← RingHom.mapMatrix_apply, aeval_def, hom_eval₂, aeval_def, eval₂_map,
      RingHom.mapMatrix_apply, casimir_phaseMatrix_map hσ]
    congr 1
    ext x i j
    simp [Matrix.algebraMap_matrix_apply, apply_ite σ]
  rw [casimirProjection, hmap, casimirProjection]
  refine aeval_casimir_eq_of_eval_eq fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := hroots y hy
  rw [eval_map_apply, eval_basis hx, eval_basis hy]
  by_cases hxf : x = f
  · simp [hxf]
  · simp [hxf, σ.injective.ne hxf]

theorem trace_translation_mul_mpo_map {D : ℕ} {A : MPOTensor d D}
    (hA : ∀ p i j, σ (A p i j) = A p i j) (k : ℤ) (L : ℕ) :
    σ (translation d L k * mpo A L).trace = (translation d L k * mpo A L).trace := by
  have hw : ∀ w, (Kraus.evalWord A w).map σ = Kraus.evalWord A w := fun w => by
    induction w with
    | nil => simp [Kraus.evalWord, Matrix.map_one]
    | cons p w ih =>
      rw [Kraus.evalWord_cons, Matrix.map_mul, ih, show (A p).map σ = A p from
        Matrix.ext fun i j => hA p i j]
  have hmpo : (mpo A L).map σ = mpo A L := by
    ext a b
    rw [Matrix.map_apply, mpo_apply_eq_trace_kraus_evalWord]
    conv_rhs => rw [← hw]
    simp only [Matrix.trace, Matrix.diag_apply, map_sum, Matrix.map_apply]
  have hT : (translation d L k).map σ = translation d L k := by
    ext a b
    simp [translation, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, apply_ite σ]
  conv_rhs => rw [← hmpo, ← hT, ← Matrix.map_mul]
  simp only [Matrix.trace, Matrix.diag_apply, map_sum, Matrix.map_apply]

end Conjugation

/-- **Conjugate momentum sectors.** Let `σ` be a field endomorphism of `ℂ` that fixes the entries
of the tensors and sends `ζ` to `ζ'`, where `ζ ^ L = 1`. For every eigenvalue `f` of the Casimir
element at `ζ` there is an eigenvalue `f'` at `ζ'` with `|1 / f - 1 / f'| ≤ 2 δ_L`, where `δ_L`
is the defect of the traces at length `L`. -/
theorem IsMPOFusionUpToTranslation.norm_inv_sub_inv_le {O : ∀ a, MPOTensor d (χ a)}
    {N : ι → ι → ι → ℕ} {e : ι} {dual : ι → ι} {s : ∀ a b c, Fin (N a b c) → ℤ} {r : ι → ℤ}
    (h : IsMPOFusionUpToTranslation O N e dual s r) (hd : 1 < d) (hL : 0 < L) (hζ : ζ ^ L = 1)
    {σ : ℂ →+* ℂ} (hO : ∀ a p i j, σ (O a p i j) = O a p i j) {ζ' : Circle} (hσ : σ ζ = ζ') {f : ℂ}
    (hf : f ∈ casimirNodes (phaseMatrix s ζ)) :
    ∃ f' ∈ casimirNodes (phaseMatrix s ζ'), ‖f⁻¹ - f'⁻¹‖ ≤ 2 * traceDefect O e L := by
  have : NeZero d := ⟨by lia⟩
  have hR := h.isRegularFamily_phaseMatrix hd ζ
  have hf' := map_mem_casimirNodes (s := s) hσ hf
  have hpp : (casimirProjection (phaseMatrix s ζ) f).map σ =
      casimirProjection (phaseMatrix s ζ') (σ f) := casimirProjection_phaseMatrix_map hσ
  have hζ' : ζ' ^ L = 1 := by
    have := congrArg (fun z : Circle => σ z) hζ
    simp only [Circle.coe_pow, map_pow, hσ, Circle.coe_one, map_one] at this
    exact Circle.ext (by simpa using this)
  -- the rank of the projection in the regular representation
  obtain ⟨m, hm0, hm⟩ := exists_nat_eq_trace_casimirProjection hf
  have hm' : (casimirProjection (phaseMatrix s ζ') (σ f)).trace = m := by
    rw [← hpp, ← map_natCast σ, ← hm]
    simp only [Matrix.trace, Matrix.diag_apply, map_sum, Matrix.map_apply]
  rw [hR.trace_casimirProjection] at hm
  rw [(h.isRegularFamily_phaseMatrix hd ζ').trace_casimirProjection] at hm'
  -- the rank of the projection in the momentum sector
  obtain ⟨k, hk⟩ := hR.exists_nat_eq_sum_trace
    (Q := fun a => mpo (O a) L * momentumProjection d L ζ) (h.momentum_mul hL hζ)
    (hR.casimirProjection_mem f) casimirProjection_mul_self
  have hk' : ∑ a, casimirProjection (phaseMatrix s ζ') (σ f) a e *
      (mpo (O a) L * momentumProjection d L ζ').trace = k := by
    have h1 := congrArg σ hk
    rw [map_sum, map_natCast] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, trace_mpo_mul_momentumProjection, trace_mpo_mul_momentumProjection, ← hpp]
    simp only [map_mul, map_inv₀, map_natCast, map_sum, map_circle_zpow hσ,
      trace_translation_mul_mpo_map (hO a)]
    rfl
  -- both ranks determine the coefficient of the unit up to the defect of the traces
  have hest : ∀ {ζ : Circle} {f : ℂ}, f ∈ casimirNodes (phaseMatrix s ζ) →
      ∑ a, casimirProjection (phaseMatrix s ζ) f a e *
        (mpo (O a) L * momentumProjection d L ζ).trace = k →
      ‖(L : ℂ) / (d : ℂ) ^ L * k - casimirProjection (phaseMatrix s ζ) f e e‖ ≤
        traceDefect O e L := fun {ζ f} hf hk => by
    have h1 : casimirProjection (phaseMatrix s ζ) f e e =
        ∑ a, casimirProjection (phaseMatrix s ζ) f a e * if a = e then 1 else 0 := by simp
    rw [h1, ← hk, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [mul_left_comm, ← mul_sub, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (norm_casimirProjection_apply_le_one hf a e)).trans (norm_trace_momentum_sub_le hL a)
  have h1 := hest hf hk
  have h2 := hest hf' hk'
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm0
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm0
  have hinv : ∀ {f z : ℂ}, f * z = m → z = m * f⁻¹ := fun {f z} h => by
    have hf0 : f ≠ 0 := fun h0 => hmC (by rw [← h, h0, zero_mul])
    rw [← h]; field_simp
  refine ⟨σ f, hf', ?_⟩
  calc ‖f⁻¹ - (σ f)⁻¹‖ ≤ m * ‖f⁻¹ - (σ f)⁻¹‖ := le_mul_of_one_le_left (norm_nonneg _) hm1
    _ = ‖casimirProjection (phaseMatrix s ζ) f e e -
          casimirProjection (phaseMatrix s ζ') (σ f) e e‖ := by
        rw [hinv hm, hinv hm', ← mul_sub, norm_mul, Complex.norm_natCast]
    _ ≤ _ := by
        rw [← dist_eq_norm, two_mul]
        refine (dist_triangle_left _ _ ((L : ℂ) / (d : ℂ) ^ L * k)).trans ?_
        rw [dist_eq_norm, dist_eq_norm]
        exact add_le_add h1 h2

end MPOTensor
