/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.Anomaly.LSymbolSpectralReduction
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.ActionLMatrixGaugeEquiv

/-!
# Multiplicity-`m` spectral fixed-point bases and single-block `L`-symbol gauge algebra

Spectral and algebraic prerequisites for varying-bond pointwise-normal exact-MPS phase invariance
under general finite fusion-category MPO symmetries with arbitrary fusion multiplicities
`N_{ab}^c ∈ ℕ` and arbitrary single-block action multiplicities `m_a ∈ ℕ`:

1. **Multiplicity-`m` mixed transfer spectrum and length-one upgrade:**
   `mpo_mulVec_mpv_eq_nat_smul_of_forall_ge_two` upgrades periodic eigenvalue symmetry
   `O_a^(N) ψ_A = m_a ψ_A` from `N ≥ 2` to all `N ≥ 1`;
   `exists_nat_eq_of_mpo_mulVec_mpv_eq_smul_ge_two` extracts integrality directly from `N ≥ 2`;
   `mixedMapLM_actTensor_charpoly_rootMultiplicity_eq_mul` shows that the rectangular mixed
   transfer operator `Kraus.mixedMapLM (actTensor T A) A` multiplies every nonzero
   characteristic-polynomial root multiplicity of `Kraus.mapLM A` by `m`.
2. **Semisimple multiplicity-`m` fixed-point basis continuity:**
   `tendsto_regauged_fixedBasis_of_semisimpleEigenvalue_one` and
   `tendsto_regauged_fixedBasis_matrix_entrywise` generalize the rank-one perturbation continuity
   argument of `MixedTransferSpectrum` to an arbitrary semisimple eigenvalue `1` of multiplicity
   `m`; `exists_dual_rightFixedBasis_of_leftFixedBasis` produces the dual right fixed basis of
   `Kraus.mixedMapLM P Q` from `m` linearly independent left fixed points of `mixedAdjMapLM P Q`.
3. **Single-block `L`-symbol gauge equivalence and transport:**
   `SingleBlockLSymbols`, `singleBlockActionLMatrix`, `regaugeSingleBlockLSymbols`, and
   `SingleBlockLSymbolGaugeEquiv` package single-block `ActionLMatrixGaugeEquiv` with reflexivity,
   symmetry, transitivity, action-regauging laws, and verbatim `GaugePhaseEquiv` transport
   (`exists_exact_action_lMatrix_eq_of_gaugePhaseEquiv`).

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, Sections 3 and 5 (lines 517–605 and
1551); Schuch–Pérez-García–Cirac, `arXiv:1010.3732`, Section II.F.2.
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

noncomputable section

open Filter Topology ManyBody MPOTensor MPSTensor MPTensor
open TNLean.MPS.MixedTransferSpectrum TNLean.MPS.LSymbolSpectralReduction
open scoped BigOperators Matrix ComplexOrder MatrixOrder Kronecker

namespace MPSTensor.MPOSymmetry

-- `simp` would otherwise search for a nonemptiness instance of every index type it meets.
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero

/-! ### Multiplicity-`m` mixed transfer spectrum and length-one upgrade -/

section MultiplicitySpectrum

private theorem trace_pow_blockDiagonal_const {D m k : ℕ} (M : Matrix (Fin D) (Fin D) ℂ) :
    Matrix.trace ((Matrix.blockDiagonal (fun _ : Fin m ↦ M)) ^ k) =
      (m : ℂ) * Matrix.trace (M ^ k) := by
  have hpow : (Matrix.blockDiagonal (fun _ : Fin m ↦ M)) ^ k =
      Matrix.blockDiagonal (fun _ : Fin m ↦ M ^ k) := by
    induction k with
    | zero =>
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      simp only [pow_zero, Matrix.blockDiagonal_apply, Matrix.one_apply, Prod.mk.injEq]
      split_ifs <;> simp_all
    | succ n ih =>
      rw [pow_succ, pow_succ, ih, Matrix.blockDiagonal_mul]
  rw [hpow, Matrix.trace_blockDiagonal]
  simp

private theorem charpoly_blockDiagonal_const {D m : ℕ} (M : Matrix (Fin D) (Fin D) ℂ) :
    (Matrix.blockDiagonal (fun _ : Fin m ↦ M)).charpoly = M.charpoly ^ m := by
  classical
  have hdet : ∀ (n : ℕ) (B : Matrix (Fin D) (Fin D) (Polynomial ℂ)),
      (Matrix.blockDiagonal (fun _ : Fin n ↦ B)).det = B.det ^ n := fun n B ↦ by
    rw [Matrix.det_blockDiagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcm : (Matrix.blockDiagonal (fun _ : Fin m ↦ M)).charmatrix =
      Matrix.blockDiagonal (fun _ : Fin m ↦ M.charmatrix) := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    by_cases hj : j₁ = j₂
    · subst hj
      by_cases hi : i₁ = i₂
      · subst hi; simp [Matrix.charmatrix, Matrix.blockDiagonal_apply]
      · simp [Matrix.charmatrix, Matrix.blockDiagonal_apply, hi]
    · simp [Matrix.charmatrix, Matrix.blockDiagonal_apply, hj]
  rw [Matrix.charpoly, Matrix.charpoly, hcm, hdet]

private theorem rootMultiplicity_pow_eq {p : Polynomial ℂ} (hp : p ≠ 0) (z : ℂ) (m : ℕ) :
    (p ^ m).rootMultiplicity z = m * p.rootMultiplicity z := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hp) hp), ih]
    ring

/-- Periodic symmetry `mpo T N *ᵥ mpv A = (m : ℂ) • mpv A` for all ring lengths `N ≥ 2`
automatically upgrades to all positive lengths `N ≥ 1`, including `N = 1`.
Source context: GLM23, `arXiv:2203.12563v3`, lines 567–568. -/
theorem mpo_mulVec_mpv_eq_nat_smul_of_forall_ge_two {α : Type*} [Fintype α] {D₁ D : ℕ}
    (T : MPTensor (α × α) (Fin D₁)) (A : MPTensor α (Fin D)) (m : ℕ)
    (hge : ∀ N : ℕ, 2 ≤ N →
      mpo T N *ᵥ (fun τ : Fin N → α ↦ mpv A τ) = (m : ℂ) • fun σ ↦ mpv A σ) :
    ∀ N : ℕ, 0 < N →
      mpo T N *ᵥ (fun τ : Fin N → α ↦ mpv A τ) = (m : ℂ) • fun σ ↦ mpv A σ := by
  intro N hN
  by_cases h2 : 2 ≤ N
  · exact hge N h2
  · have hN1 : N = 1 := by omega
    subst hN1
    ext σ
    rw [congrFun (mpo_mulVec_mpv T A 1) σ]
    let a : α := σ 0
    have hconst : ∀ k : ℕ, 2 ≤ k →
        Matrix.trace ((actTensor T A a) ^ k) =
          Matrix.trace ((Matrix.blockDiagonal (fun _ : Fin m ↦ A a)) ^ k) := fun k hk ↦ by
      have hvec := congrFun (hge k hk) (fun _ : Fin k ↦ a)
      rw [congrFun (mpo_mulVec_mpv T A k) (fun _ : Fin k ↦ a)] at hvec
      rw [trace_pow_blockDiagonal_const]
      simpa only [mpv, coeff, List.ofFn_const, Kraus.evalWord_replicate, Pi.smul_apply,
        smul_eq_mul] using hvec
    have htr := trace_eq_of_forall_trace_pow_eq_ge_two
      (actTensor T A a) (Matrix.blockDiagonal (fun _ : Fin m ↦ A a)) hconst
    rw [Matrix.trace_blockDiagonal] at htr
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htr
    have hσ : σ = fun _ : Fin 1 ↦ a := funext fun i ↦ by fin_cases i; rfl
    rw [hσ]
    simpa only [mpv, coeff, List.ofFn_succ, List.ofFn_zero, Kraus.evalWord_cons, Kraus.evalWord_nil,
      Matrix.mul_one, Pi.smul_apply, smul_eq_mul] using htr

/-- When `T` scales the periodic matrix product vectors of `A` by a natural number `m` at all
ring lengths `N ≥ 2`, the rectangular mixed transfer operator `Kraus.mixedMapLM (actTensor T A) A`
has `m` times the characteristic-polynomial multiplicity of `Kraus.mapLM A` at every nonzero
eigenvalue `z ≠ 0`. -/
theorem mixedMapLM_actTensor_charpoly_rootMultiplicity_eq_mul
    {α : Type*} [Fintype α] {D₁ D : ℕ} [NeZero D₁] [NeZero D]
    (T : MPTensor (α × α) (Fin D₁)) (A : MPTensor α (Fin D)) (m : ℕ)
    (hge : ∀ N : ℕ, 2 ≤ N →
      mpo T N *ᵥ (fun τ : Fin N → α ↦ mpv A τ) = (m : ℂ) • fun σ ↦ mpv A σ)
    {z : ℂ} (hz : z ≠ 0) :
    (Kraus.mixedMapLM (actTensor T A) A).charpoly.rootMultiplicity z =
      m * (Kraus.mapLM A).charpoly.rootMultiplicity z := by
  classical
  let b₁ := Matrix.stdBasis ℂ (Fin (D₁ * D)) (Fin D)
  let b₂ := Matrix.stdBasis ℂ (Fin D) (Fin D)
  let M₁ := LinearMap.toMatrixAlgEquiv b₁ (Kraus.mixedMapLM (actTensor T A) A)
  let M₂ := LinearMap.toMatrixAlgEquiv b₂ (Kraus.mapLM A)
  let e₂ : (Fin D × Fin D) ≃ Fin (D * D) := finProdFinEquiv
  let M₂' : Matrix (Fin (D * D)) (Fin (D * D)) ℂ := M₂.submatrix e₂.symm e₂.symm
  have hchar₁ : (Kraus.mixedMapLM (actTensor T A) A).charpoly = M₁.charpoly :=
    (LinearMap.charpoly_toMatrix _ b₁).symm
  have hchar₂ : (Kraus.mapLM A).charpoly = M₂'.charpoly := by
    rw [← LinearMap.charpoly_toMatrix _ b₂]
    exact (Matrix.charpoly_reindex e₂ M₂).symm
  have hpow' : ∀ k : ℕ, M₂' ^ k = (M₂ ^ k).submatrix e₂.symm e₂.symm := fun k ↦ by
    induction k with
    | zero => ext i j; simp [M₂', Matrix.one_apply]
    | succ n ih =>
      rw [pow_succ, pow_succ, ih]
      exact Matrix.submatrix_mul_equiv (M₂ ^ n) M₂ e₂.symm e₂.symm e₂.symm
  have htr_eq : ∀ k : ℕ, 2 ≤ k →
      Matrix.trace (M₁ ^ k) =
        Matrix.trace ((Matrix.blockDiagonal (fun _ : Fin m ↦ M₂')) ^ k) := fun k hk ↦ by
    rw [trace_pow_blockDiagonal_const]
    have htrM₂' : Matrix.trace (M₂' ^ k) = Matrix.trace (M₂ ^ k) := by
      rw [hpow' k]; exact Matrix.trace_submatrix_equiv e₂.symm (M₂ ^ k)
    have htr₁ : Matrix.trace (M₁ ^ k) =
        LinearMap.trace ℂ (Matrix (Fin (D₁ * D)) (Fin D) ℂ)
          ((Kraus.mixedMapLM (actTensor T A) A) ^ k) := by
      rw [← map_pow (LinearMap.toMatrixAlgEquiv b₁), LinearMap.trace_eq_matrix_trace ℂ b₁]; rfl
    have htr₂ : Matrix.trace (M₂ ^ k) =
        LinearMap.trace ℂ (Matrix (Fin D) (Fin D) ℂ) ((Kraus.mapLM A) ^ k) := by
      rw [← map_pow (LinearMap.toMatrixAlgEquiv b₂), LinearMap.trace_eq_matrix_trace ℂ b₂]; rfl
    have htrA : LinearMap.trace ℂ (Matrix (Fin D) (Fin D) ℂ) ((Kraus.mapLM A) ^ k) =
        mpvOverlap A A k := by
      simpa only [Kraus.mixedMapLM_self] using trace_mixedMapLM_rect_pow_eq_mpvOverlap A A k
    rw [htrM₂', htr₁, htr₂, trace_mixedMapLM_rect_pow_eq_mpvOverlap, htrA]
    simp only [mpvOverlap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← congrFun (mpo_mulVec_mpv T A k) σ, congrFun (hge k hk) σ]
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hmult := charpoly_rootMultiplicity_eq_of_forall_trace_pow_eq_ge_two M₁
    (Matrix.blockDiagonal (fun _ : Fin m ↦ M₂')) htr_eq z hz
  rw [hchar₁, hchar₂, hmult, charpoly_blockDiagonal_const,
    rootMultiplicity_pow_eq (Matrix.charpoly_monic M₂').ne_zero]

private theorem trace_pow_eq_sum_finset_rootMultiplicity {p : Type*} [Fintype p] [DecidableEq p]
    (N : Matrix p p ℂ) (S : Finset ℂ) (h0S : (0 : ℂ) ∉ S)
    (hsub : ∀ z ∈ N.charpoly.roots.toFinset, z ≠ 0 → z ∈ S) {k : ℕ} (hk : 0 < k) :
    Matrix.trace (N ^ k) = ∑ z ∈ S, (N.charpoly.rootMultiplicity z : ℂ) * z ^ k := by
  classical
  rw [trace_pow_eq_sum_charpoly_roots N hk]
  have aux : ∀ s : Multiset ℂ, (s.map (fun z ↦ z ^ k)).sum =
      ∑ z ∈ s.toFinset, (s.count z : ℂ) * z ^ k := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, ih]
      by_cases ha : a ∈ s
      · have hfin : (a ::ₘ s).toFinset = s.toFinset := by
          ext x; simp only [Multiset.mem_toFinset, Multiset.mem_cons]
          exact ⟨fun h ↦ h.elim (fun h' ↦ h' ▸ ha) id, Or.inr⟩
        rw [hfin, ← Finset.add_sum_erase _ _ (Multiset.mem_toFinset.mpr ha),
          ← Finset.add_sum_erase _ _ (Multiset.mem_toFinset.mpr ha)]
        have hrest : ∑ x ∈ s.toFinset.erase a, ((a ::ₘ s).count x : ℂ) * x ^ k =
            ∑ x ∈ s.toFinset.erase a, (s.count x : ℂ) * x ^ k :=
          Finset.sum_congr rfl fun x hx ↦ by
            rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hx)]
        rw [hrest, Multiset.count_cons_self, Nat.cast_add, Nat.cast_one]; ring
      · have hfin : (a ::ₘ s).toFinset = insert a s.toFinset := by ext x; simp
        rw [hfin, Finset.sum_insert (by simp [ha]), Multiset.count_cons_self,
          Multiset.count_eq_zero.mpr ha, Nat.zero_add, Nat.cast_one, one_mul]
        congr 1
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [Multiset.count_cons_of_ne (by rintro rfl; exact ha (Multiset.mem_toFinset.mp hx))]
  rw [aux N.charpoly.roots]
  have h0erase : ∑ z ∈ N.charpoly.roots.toFinset, (N.charpoly.roots.count z : ℂ) * z ^ k =
      ∑ z ∈ N.charpoly.roots.toFinset.erase 0, (N.charpoly.rootMultiplicity z : ℂ) * z ^ k := by
    rw [← Finset.sum_congr rfl (fun z _ ↦ by rw [Polynomial.count_roots])]
    by_cases h0 : (0 : ℂ) ∈ N.charpoly.roots.toFinset
    · rw [← Finset.add_sum_erase _ _ h0, zero_pow hk.ne', mul_zero, zero_add]
    · rw [Finset.erase_eq_of_notMem h0]
  rw [h0erase]
  refine Finset.sum_subset (fun z hz ↦ hsub z (Finset.mem_of_mem_erase hz)
    (Finset.ne_of_mem_erase hz)) fun z hzS hz ↦ ?_
  have hz0 : z ≠ 0 := fun h0 ↦ h0S (h0 ▸ hzS)
  have hnot : z ∉ N.charpoly.roots := fun hmem ↦
    hz (Finset.mem_erase.mpr ⟨hz0, Multiset.mem_toFinset.mpr hmem⟩)
  have hmult0 : N.charpoly.rootMultiplicity z = 0 :=
    Polynomial.rootMultiplicity_eq_zero_iff.mpr
      (fun hr ↦ absurd ((Polynomial.mem_roots N.charpoly_monic.ne_zero).mpr hr) hnot)
  simp [hmult0]

/-- If `Kraus.mapLM A` has simple eigenvalue `1` and `mpo T N *ᵥ mpv A = c • mpv A` for all
ring lengths `N ≥ 2` with `c : ℂ`, then `c` is a nonnegative integer equal to the algebraic
multiplicity of eigenvalue `1` in `Kraus.mixedMapLM (actTensor T A) A`. -/
theorem exists_nat_eq_of_mpo_mulVec_mpv_eq_smul_ge_two
    {α : Type*} [Fintype α] {D₁ D : ℕ} [NeZero D₁] [NeZero D]
    (T : MPTensor (α × α) (Fin D₁)) (A : MPTensor α (Fin D))
    (hSimple : (Kraus.mapLM A).charpoly.rootMultiplicity 1 = 1)
    (c : ℂ)
    (hge : ∀ N : ℕ, 2 ≤ N →
      mpo T N *ᵥ (fun τ : Fin N → α ↦ mpv A τ) = c • fun σ ↦ mpv A σ) :
    ∃ m : ℕ, c = (m : ℂ) := by
  classical
  let b₁ := Matrix.stdBasis ℂ (Fin (D₁ * D)) (Fin D)
  let b₂ := Matrix.stdBasis ℂ (Fin D) (Fin D)
  let M₁ := LinearMap.toMatrixAlgEquiv b₁ (Kraus.mixedMapLM (actTensor T A) A)
  let M₂ := LinearMap.toMatrixAlgEquiv b₂ (Kraus.mapLM A)
  have hchar₂ : M₂.charpoly = (Kraus.mapLM A).charpoly :=
    LinearMap.charpoly_toMatrix _ b₂
  have htr : ∀ k : ℕ, 2 ≤ k → Matrix.trace (M₁ ^ k) = c * Matrix.trace (M₂ ^ k) := fun k hk ↦ by
    have htr₁ : Matrix.trace (M₁ ^ k) =
        LinearMap.trace ℂ (Matrix (Fin (D₁ * D)) (Fin D) ℂ)
          ((Kraus.mixedMapLM (actTensor T A) A) ^ k) := by
      rw [← map_pow (LinearMap.toMatrixAlgEquiv b₁), LinearMap.trace_eq_matrix_trace ℂ b₁]; rfl
    have htr₂ : Matrix.trace (M₂ ^ k) =
        LinearMap.trace ℂ (Matrix (Fin D) (Fin D) ℂ) ((Kraus.mapLM A) ^ k) := by
      rw [← map_pow (LinearMap.toMatrixAlgEquiv b₂), LinearMap.trace_eq_matrix_trace ℂ b₂]; rfl
    have htrA : LinearMap.trace ℂ (Matrix (Fin D) (Fin D) ℂ) ((Kraus.mapLM A) ^ k) =
        mpvOverlap A A k := by
      simpa only [Kraus.mixedMapLM_self] using trace_mixedMapLM_rect_pow_eq_mpvOverlap A A k
    rw [htr₁, htr₂, trace_mixedMapLM_rect_pow_eq_mpvOverlap, htrA]
    simp only [mpvOverlap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← congrFun (mpo_mulVec_mpv T A k) σ, congrFun (hge k hk) σ]
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  let S : Finset ℂ := (M₁.charpoly.roots.toFinset ∪ M₂.charpoly.roots.toFinset).erase 0
  have h0S : (0 : ℂ) ∉ S := Finset.notMem_erase 0 _
  have h1M₂ : (1 : ℂ) ∈ M₂.charpoly.roots := by
    rw [Polynomial.mem_roots M₂.charpoly_monic.ne_zero,
      ← Polynomial.rootMultiplicity_pos M₂.charpoly_monic.ne_zero, hchar₂, hSimple]
    exact Nat.zero_lt_one
  have h1S : (1 : ℂ) ∈ S :=
    Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_union_right _ (Multiset.mem_toFinset.mpr h1M₂)⟩
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let v : Fin S.card → ℂ := fun i ↦ (e i).val
  have hv_inj : Function.Injective v := fun i j hij ↦ e.injective (Subtype.ext hij)
  let coef : Fin S.card → ℂ := fun i ↦
    ((M₁.charpoly.rootMultiplicity (v i) : ℂ) - c * M₂.charpoly.rootMultiplicity (v i)) * (v i) ^ 2
  have hvm : Matrix.vecMul coef (Matrix.vandermonde v) = 0 := by
    ext j
    simp only [Matrix.vecMul, dotProduct, Matrix.vandermonde_apply, Pi.zero_apply, coef]
    have hpow : ∀ i : Fin S.card,
        ((M₁.charpoly.rootMultiplicity (v i) : ℂ) - c * M₂.charpoly.rootMultiplicity (v i)) *
          (v i) ^ 2 * (v i) ^ j.val =
        (M₁.charpoly.rootMultiplicity (v i) : ℂ) * (v i) ^ (j.val + 2) -
          c * ((M₂.charpoly.rootMultiplicity (v i) : ℂ) * (v i) ^ (j.val + 2)) := fun i ↦ by
      rw [pow_add]; ring
    simp_rw [hpow, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h1eq : ∑ i : Fin S.card, (M₁.charpoly.rootMultiplicity (v i) : ℂ) * (v i) ^ (j.val + 2) =
        ∑ z ∈ S, (M₁.charpoly.rootMultiplicity z : ℂ) * z ^ (j.val + 2) :=
      (Fintype.sum_equiv e _ (fun x : S ↦
        (M₁.charpoly.rootMultiplicity x.val : ℂ) * x.val ^ (j.val + 2)) (fun _ ↦ rfl)).trans
        (Finset.sum_coe_sort S (fun z ↦ (M₁.charpoly.rootMultiplicity z : ℂ) * z ^ (j.val + 2)))
    have h2eq : ∑ i : Fin S.card, (M₂.charpoly.rootMultiplicity (v i) : ℂ) * (v i) ^ (j.val + 2) =
        ∑ z ∈ S, (M₂.charpoly.rootMultiplicity z : ℂ) * z ^ (j.val + 2) :=
      (Fintype.sum_equiv e _ (fun x : S ↦
        (M₂.charpoly.rootMultiplicity x.val : ℂ) * x.val ^ (j.val + 2)) (fun _ ↦ rfl)).trans
        (Finset.sum_coe_sort S (fun z ↦ (M₂.charpoly.rootMultiplicity z : ℂ) * z ^ (j.val + 2)))
    rw [h1eq, h2eq,
      ← trace_pow_eq_sum_finset_rootMultiplicity M₁ S h0S
        (fun z hz hz0 ↦ Finset.mem_erase.mpr ⟨hz0, Finset.mem_union_left _ hz⟩) (by omega),
      ← trace_pow_eq_sum_finset_rootMultiplicity M₂ S h0S
        (fun z hz hz0 ↦ Finset.mem_erase.mpr ⟨hz0, Finset.mem_union_right _ hz⟩) (by omega),
      htr (j.val + 2) (by omega), sub_self]
  have hcoef0 := Matrix.eq_zero_of_vecMul_eq_zero
    (Matrix.det_vandermonde_ne_zero_iff.mpr hv_inj) hvm
  let i1 := e.symm ⟨1, h1S⟩
  have hci1 : coef i1 = 0 := congrFun hcoef0 i1
  have hv1 : v i1 = 1 := by simp [v, i1]
  dsimp only [coef] at hci1
  rw [hv1, hchar₂, hSimple] at hci1
  simp only [one_pow, mul_one, Nat.cast_one, sub_eq_zero] at hci1
  exact ⟨M₁.charpoly.rootMultiplicity 1, hci1.symm⟩

end MultiplicitySpectrum

/-! ### Semisimple multiplicity-`m` fixed-point basis continuity -/

section SemisimpleFixedBasis

private theorem linearIndependent_of_dual_pairing {V : Type*} [AddCommGroup V] [Module ℂ V]
    {m : ℕ} (w : Fin m → V) (φ : Fin m → (V →ₗ[ℂ] ℂ))
    (hpair : ∀ μ ν, φ μ (w ν) = if μ = ν then 1 else 0) :
    LinearIndependent ℂ w := by
  rw [Fintype.linearIndependent_iff]
  intro g hg μ
  have h := congrArg (φ μ) hg
  rw [map_sum, map_zero] at h
  simpa [map_smul, smul_eq_mul, hpair] using h

/-- **Continuity of a semisimple multiplicity-`m` fixed-point basis:** along a convergent sequence
of finite-dimensional operators `M n → M₀` whose limit has algebraic multiplicity `m` at
eigenvalue `1` with dual fixed bases `(w₀, φ₀)`, any sequence of linearly independent fixed bases
`w n` of `M n` has eventually invertible pairing matrix `C(n)_{μν} = φ_{0,μ}(w_{n,ν})`, and the
`C(n)⁻¹`-regauged basis `∑ ν, (C n)⁻¹ ν μ • w n ν` converges to `w₀ μ`. -/
theorem tendsto_regauged_fixedBasis_of_semisimpleEigenvalue_one
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {m : ℕ}
    (M : ℕ → V →L[ℂ] V) (M₀ : V →L[ℂ] V) (hM : Tendsto M atTop (𝓝 M₀))
    (hMult : (M₀ : V →ₗ[ℂ] V).charpoly.rootMultiplicity 1 = m)
    (w₀ : Fin m → V) (hM₀w₀ : ∀ μ, M₀ (w₀ μ) = w₀ μ)
    (φ₀ : Fin m → (V →L[ℂ] ℂ))
    (hφ₀M₀ : ∀ μ, (φ₀ μ : V →ₗ[ℂ] ℂ).comp (M₀ : V →ₗ[ℂ] V) = (φ₀ μ : V →ₗ[ℂ] ℂ))
    (hpair : ∀ μ ν, φ₀ μ (w₀ ν) = if μ = ν then 1 else 0)
    (w : ℕ → Fin m → V) (hw_li : ∀ n, LinearIndependent ℂ (w n))
    (hw_fix : ∀ n μ, M n (w n μ) = w n μ) :
    let C : ℕ → Matrix (Fin m) (Fin m) ℂ := fun n μ ν ↦ φ₀ μ (w n ν)
    (∀ᶠ n in atTop, IsUnit (C n)) ∧
      ∀ μ : Fin m, Tendsto (fun n ↦ ∑ ν : Fin m, (C n)⁻¹ ν μ • w n ν) atTop (𝓝 (w₀ μ)) := by
  classical
  intro C
  let P : V →L[ℂ] V := ∑ μ : Fin m, (φ₀ μ).smulRight (w₀ μ)
  let S : (V →L[ℂ] V) → (V →L[ℂ] V) := fun L ↦ ContinuousLinearMap.id ℂ V - L + P
  have hw₀_li : LinearIndependent ℂ w₀ :=
    linearIndependent_of_dual_pairing w₀ (fun μ ↦ (φ₀ μ : V →ₗ[ℂ] ℂ)) hpair
  have hspan_eq : Submodule.span ℂ (Set.range w₀) =
      Module.End.maxGenEigenspace (M₀ : V →ₗ[ℂ] V) 1 := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨μ, rfl⟩
      refine Module.End.eigenspace_le_maxGenEigenspace
        (Module.End.mem_eigenspace_iff.mpr ?_)
      rw [one_smul]; exact hM₀w₀ μ
    · rw [finrank_span_eq_card hw₀_li, Fintype.card_fin, LinearMap.finrank_maxGenEigenspace_eq,
        hMult]
  have hP_apply : ∀ x : V, P x = ∑ μ : Fin m, φ₀ μ x • w₀ μ := fun x ↦ by simp [P]
  have hS₀_inj : Function.Injective (S M₀) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hx' : x - M₀ x + ∑ μ : Fin m, φ₀ μ x • w₀ μ = 0 := by
      simpa only [S, FunLike.coe_add, FunLike.coe_sub,
        ContinuousLinearMap.id_apply, Pi.add_apply, Pi.sub_apply, hP_apply] using hx
    have hφx : ∀ ν : Fin m, φ₀ ν x = 0 := fun ν ↦ by
      have h1 := congrArg (φ₀ ν) hx'
      rw [map_add, map_sub, map_sum, map_zero,
        show φ₀ ν (M₀ x) = φ₀ ν x from DFunLike.congr_fun (hφ₀M₀ ν) x, sub_self, zero_add] at h1
      simpa [map_smul, smul_eq_mul, hpair] using h1
    have hMx : (M₀ : V →ₗ[ℂ] V) x = x := by
      simp only [hφx, zero_smul, Finset.sum_const_zero, add_zero, sub_eq_zero] at hx'
      exact hx'.symm
    have hx_mem : x ∈ Submodule.span ℂ (Set.range w₀) := by
      rw [hspan_eq]
      exact Module.End.eigenspace_le_maxGenEigenspace
        (Module.End.mem_eigenspace_iff.mpr (by rw [one_smul]; exact hMx))
    obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hx_mem
    have hg0 : ∀ ν : Fin m, g ν = 0 := fun ν ↦ by
      have h := hφx ν; rw [map_sum] at h; simpa [map_smul, smul_eq_mul, hpair] using h
    simp [hg0]
  have hS₀_bij : Function.Bijective (S M₀ : V →ₗ[ℂ] V) :=
    ⟨hS₀_inj, LinearMap.injective_iff_surjective.mp hS₀_inj⟩
  let e₀ : V ≃L[ℂ] V :=
    (LinearEquiv.ofBijective (S M₀ : V →ₗ[ℂ] V) hS₀_bij).toContinuousLinearEquiv
  let u₀ : (V →L[ℂ] V)ˣ :=
    ⟨e₀.toContinuousLinearMap, e₀.symm.toContinuousLinearMap,
      by ext x; exact e₀.apply_symm_apply x, by ext x; exact e₀.symm_apply_apply x⟩
  have hu₀_val : (u₀ : V →L[ℂ] V) = S M₀ := rfl
  have hS_tendsto : Tendsto (fun n ↦ S (M n)) atTop (𝓝 (S M₀)) :=
    ((continuous_const.sub continuous_id).add continuous_const).continuousAt.tendsto.comp hM
  have hev_unit : ∀ᶠ n in atTop, IsUnit (S (M n)) :=
    (Units.isOpen.mem_nhds ⟨u₀, hu₀_val⟩) |> hS_tendsto.eventually
  have hS_w : ∀ n ν, S (M n) (w n ν) = ∑ μ : Fin m, C n μ ν • w₀ μ := fun n ν ↦ by
    change w n ν - M n (w n ν) + P (w n ν) = _
    rw [hw_fix n ν, sub_self, zero_add, hP_apply]
  have hS₀_w₀ : ∀ μ, S M₀ (w₀ μ) = w₀ μ := fun μ ↦ by
    change w₀ μ - M₀ (w₀ μ) + P (w₀ μ) = w₀ μ
    rw [hM₀w₀ μ, sub_self, zero_add, hP_apply]; simp [hpair]
  have hinv_tendsto : Tendsto (fun n ↦ Ring.inverse (S (M n))) atTop
      (𝓝 (Ring.inverse (S M₀))) :=
    (by rw [← hu₀_val]; exact NormedRing.inverse_continuousAt u₀ : ContinuousAt Ring.inverse _
      ).tendsto.comp hS_tendsto
  have hev_C : ∀ᶠ n in atTop, IsUnit (C n) := by
    filter_upwards [hev_unit] with n hn
    obtain ⟨u, hu⟩ := hn
    have hinj : Function.Injective (Matrix.toLin' (C n)) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hu0 : (u : V →L[ℂ] V) (∑ ν : Fin m, v ν • w n ν) = 0 := by
        rw [map_sum]
        simp_rw [map_smul, hu, hS_w, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun μ _ ↦ ?_
        rw [← Finset.sum_smul]
        have hμ : ∑ ν : Fin m, v ν * C n μ ν = 0 := by
          have h0 := congrFun hv μ
          rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
            Pi.zero_apply] at h0
          simpa only [mul_comm] using h0
        rw [hμ, zero_smul]
      have hsum0 : ∑ ν : Fin m, v ν • w n ν = 0 := by
        calc ∑ ν, v ν • w n ν
            = ((u⁻¹ * u : (V →L[ℂ] V)ˣ) : V →L[ℂ] V) (∑ ν, v ν • w n ν) := by simp
          _ = ((u⁻¹ : (V →L[ℂ] V)ˣ) : V →L[ℂ] V) ((u : V →L[ℂ] V) (∑ ν, v ν • w n ν)) := rfl
          _ = 0 := by rw [hu0, map_zero]
      exact funext fun ν ↦ Fintype.linearIndependent_iff.mp (hw_li n) v hsum0 ν
    let linEquiv := LinearEquiv.ofBijective (Matrix.toLin' (C n))
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    refine ⟨⟨C n, LinearMap.toMatrix' linEquiv.symm.toLinearMap, ?_, ?_⟩, rfl⟩
    · apply Matrix.toLin'.injective
      exact LinearMap.ext fun v ↦ by
        simp only [Matrix.toLin'_apply', Matrix.mulVecLin_mul, LinearMap.comp_apply,
          Matrix.mulVecLin_one, LinearMap.id_apply, LinearMap.mulVecLin_toMatrix']
        exact linEquiv.apply_symm_apply v
    · apply Matrix.toLin'.injective
      exact LinearMap.ext fun v ↦ by
        simp only [Matrix.toLin'_apply', Matrix.mulVecLin_mul, LinearMap.comp_apply,
          Matrix.mulVecLin_one, LinearMap.id_apply, LinearMap.mulVecLin_toMatrix']
        exact linEquiv.symm_apply_apply v
  refine ⟨hev_C, fun μ ↦ ?_⟩
  have hinv_w₀ : Tendsto (fun n ↦ Ring.inverse (S (M n)) (w₀ μ)) atTop
      (𝓝 (Ring.inverse (S M₀) (w₀ μ))) :=
    (ContinuousLinearMap.apply ℂ V (w₀ μ)).continuous.continuousAt.tendsto.comp hinv_tendsto
  have hlim_eq : Ring.inverse (S M₀) (w₀ μ) = w₀ μ := by
    rw [← hu₀_val, Ring.inverse_unit]
    calc ((u₀⁻¹ : (V →L[ℂ] V)ˣ) : V →L[ℂ] V) (w₀ μ)
        = ((u₀⁻¹ : (V →L[ℂ] V)ˣ) : V →L[ℂ] V) ((u₀ : V →L[ℂ] V) (w₀ μ)) := by
            rw [hu₀_val, hS₀_w₀ μ]
      _ = ((u₀⁻¹ * u₀ : (V →L[ℂ] V)ˣ) : V →L[ℂ] V) (w₀ μ) := rfl
      _ = w₀ μ := by simp
  rw [hlim_eq] at hinv_w₀
  refine hinv_w₀.congr' ?_
  filter_upwards [hev_unit, hev_C] with n hn hCn
  obtain ⟨u, hu⟩ := hn
  rw [← hu, Ring.inverse_unit]
  have hCmul : C n * (C n)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (C n) ((Matrix.isUnit_iff_isUnit_det _).mp hCn)
  have hu_sum : (u : V →L[ℂ] V) (∑ ν : Fin m, (C n)⁻¹ ν μ • w n ν) = w₀ μ := by
    rw [map_sum]
    simp_rw [map_smul, hu, hS_w, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    calc ∑ α : Fin m, ∑ ν : Fin m, ((C n)⁻¹ ν μ * C n α ν) • w₀ α
        = ∑ α : Fin m, (∑ ν : Fin m, C n α ν * (C n)⁻¹ ν μ) • w₀ α :=
            Finset.sum_congr rfl fun α _ ↦ by
              rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun ν _ ↦ by rw [mul_comm]
      _ = ∑ α : Fin m, (if α = μ then (1 : ℂ) else 0) • w₀ α :=
            Finset.sum_congr rfl fun α _ ↦ by
              simpa only [Matrix.mul_apply, Matrix.one_apply] using
                congrArg (· • w₀ α) (congrFun (congrFun hCmul α) μ)
      _ = w₀ μ := by simp
  calc ((u⁻¹ : (V →L[ℂ] V)ˣ) : V →L[ℂ] V) (w₀ μ)
      = ((u⁻¹ : (V →L[ℂ] V)ˣ) : V →L[ℂ] V)
          ((u : V →L[ℂ] V) (∑ ν : Fin m, (C n)⁻¹ ν μ • w n ν)) := by rw [hu_sum]
    _ = ((u⁻¹ * u : (V →L[ℂ] V)ˣ) : V →L[ℂ] V) (∑ ν : Fin m, (C n)⁻¹ ν μ • w n ν) := rfl
    _ = ∑ ν : Fin m, (C n)⁻¹ ν μ • w n ν := by simp

open scoped Matrix.Norms.Frobenius in
/-- Matrix entrywise version of `tendsto_regauged_fixedBasis_of_semisimpleEigenvalue_one`. -/
theorem tendsto_regauged_fixedBasis_matrix_entrywise
    {p q : Type*} [Finite p] [Finite q] {m : ℕ}
    (M : ℕ → Matrix p q ℂ →ₗ[ℂ] Matrix p q ℂ) (M₀ : Matrix p q ℂ →ₗ[ℂ] Matrix p q ℂ)
    (hM : ∀ (X : Matrix p q ℂ) (i : p) (j : q),
      Tendsto (fun k ↦ M k X i j) atTop (𝓝 (M₀ X i j)))
    (hMult : M₀.charpoly.rootMultiplicity 1 = m)
    (w₀ : Fin m → Matrix p q ℂ) (hM₀w₀ : ∀ μ, M₀ (w₀ μ) = w₀ μ)
    (φ₀ : Fin m → (Matrix p q ℂ →ₗ[ℂ] ℂ))
    (hφ₀M₀ : ∀ μ, (φ₀ μ).comp M₀ = φ₀ μ)
    (hpair : ∀ μ ν, φ₀ μ (w₀ ν) = if μ = ν then 1 else 0)
    (w : ℕ → Fin m → Matrix p q ℂ) (hw_li : ∀ n, LinearIndependent ℂ (w n))
    (hw_fix : ∀ n μ, M n (w n μ) = w n μ) :
    let C : ℕ → Matrix (Fin m) (Fin m) ℂ := fun n μ ν ↦ φ₀ μ (w n ν)
    (∀ᶠ n in atTop, IsUnit (C n)) ∧
      ∀ μ : Fin m, ∀ i j,
        Tendsto (fun n ↦ (∑ ν : Fin m, (C n)⁻¹ ν μ • w n ν) i j) atTop (𝓝 (w₀ μ i j)) := by
  classical
  let _ : Fintype p := Fintype.ofFinite p
  let _ : Fintype q := Fintype.ofFinite q
  let E : p → q → p → q → (Matrix p q ℂ →L[ℂ] Matrix p q ℂ) := fun r s i j ↦
    ({ toFun := fun X ↦ X r s • Matrix.single i j (1 : ℂ)
       map_add' := fun X Y ↦ by simp [add_smul]
       map_smul' := fun c X ↦ by simp } :
      Matrix p q ℂ →ₗ[ℂ] Matrix p q ℂ).toContinuousLinearMap
  have hclm_eq : ∀ T : Matrix p q ℂ →ₗ[ℂ] Matrix p q ℂ,
      T.toContinuousLinearMap =
        ∑ r : p, ∑ s : q, ∑ i : p, ∑ j : q,
          T (Matrix.single r s (1 : ℂ)) i j • E r s i j := fun T ↦ by
    ext X i₀ j₀
    have hX : X = ∑ r : p, ∑ s : q, X r s • Matrix.single r s (1 : ℂ) := by
      ext a b; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
    conv_lhs => rw [hX]
    simp only [LinearMap.coe_toContinuousLinearMap', map_sum, map_smul,
      FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, E]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    simp [Matrix.single_apply, ite_and, mul_comm]
  have hMc : Tendsto (fun k ↦ (M k).toContinuousLinearMap) atTop (𝓝 M₀.toContinuousLinearMap) := by
    have ht : Tendsto (fun k ↦ ∑ r : p, ∑ s : q, ∑ i : p, ∑ j : q,
        M k (Matrix.single r s (1 : ℂ)) i j • E r s i j)
        atTop (𝓝 (∑ r : p, ∑ s : q, ∑ i : p, ∑ j : q,
          M₀ (Matrix.single r s (1 : ℂ)) i j • E r s i j)) :=
      tendsto_finsetSum _ fun r _ ↦ tendsto_finsetSum _ fun s _ ↦
        tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦
          (hM (Matrix.single r s (1 : ℂ)) i j).smul_const _
    simpa only [← hclm_eq] using ht
  have hres := tendsto_regauged_fixedBasis_of_semisimpleEigenvalue_one
    (fun k ↦ (M k).toContinuousLinearMap) M₀.toContinuousLinearMap hMc hMult
    w₀ hM₀w₀ (fun μ ↦ (φ₀ μ).toContinuousLinearMap) hφ₀M₀ hpair w hw_li hw_fix
  refine ⟨hres.1, fun μ i j ↦ ?_⟩
  let ev : Matrix p q ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun X ↦ X i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact (ev.continuous_of_finiteDimensional.tendsto (w₀ μ)).comp (hres.2 μ)

private theorem finrank_ker_eq_of_trace_dual {α : Type*} [Fintype α] {D₁ D₂ : ℕ}
    (P : MPTensor α (Fin D₁)) (Q : MPTensor α (Fin D₂)) :
    Module.finrank ℂ (LinearMap.ker (LinearMap.id - Kraus.mixedMapLM P Q)) =
      Module.finrank ℂ (LinearMap.ker (LinearMap.id - mixedAdjMapLM P Q)) := by
  classical
  let T := (LinearMap.id : Matrix (Fin D₁) (Fin D₂) ℂ →ₗ[ℂ] _) - Kraus.mixedMapLM P Q
  let Tadj := (LinearMap.id : Matrix (Fin D₂) (Fin D₁) ℂ →ₗ[ℂ] _) - mixedAdjMapLM P Q
  let b₁ := Matrix.stdBasis ℂ (Fin D₁) (Fin D₂)
  let b₂ := (Matrix.stdBasis ℂ (Fin D₂) (Fin D₁)).reindex (Equiv.prodComm (Fin D₂) (Fin D₁))
  have hmatT : LinearMap.toMatrix b₂ b₂ Tadj = (LinearMap.toMatrix b₁ b₁ T)ᵀ := by
    ext ⟨r, s⟩ ⟨p, q⟩
    have htr : Matrix.trace (Matrix.single q p (1 : ℂ) * T (Matrix.single r s (1 : ℂ))) =
        Matrix.trace (Tadj (Matrix.single q p (1 : ℂ)) * Matrix.single r s (1 : ℂ)) := by
      change Matrix.trace (Matrix.single q p (1 : ℂ) *
          (Matrix.single r s (1 : ℂ) - Kraus.mixedMapLM P Q (Matrix.single r s (1 : ℂ)))) =
        Matrix.trace ((Matrix.single q p (1 : ℂ) - mixedAdjMapLM P Q (Matrix.single q p (1 : ℂ))) *
          Matrix.single r s (1 : ℂ))
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_sub, trace_mul_mixedMapLM]
    have hL : Matrix.trace (Matrix.single q p (1 : ℂ) * T (Matrix.single r s (1 : ℂ))) =
        (T (Matrix.single r s (1 : ℂ))) p q := by
      rw [Matrix.trace_mul_comm, Matrix.trace_mul_single]; simp
    have hR : Matrix.trace (Tadj (Matrix.single q p (1 : ℂ)) * Matrix.single r s (1 : ℂ)) =
        (Tadj (Matrix.single q p (1 : ℂ))) s r := by
      rw [Matrix.trace_mul_single]; simp
    have hM₁ : LinearMap.toMatrix b₁ b₁ T (p, q) (r, s) =
        (T (Matrix.single r s (1 : ℂ))) p q := by
      rw [LinearMap.toMatrix_apply, Matrix.stdBasis_eq_single]
      simp [b₁, Matrix.stdBasis]
    have hM₂ : LinearMap.toMatrix b₂ b₂ Tadj (r, s) (p, q) =
        (Tadj (Matrix.single q p (1 : ℂ))) s r := by
      rw [LinearMap.toMatrix_apply]
      simp only [b₂, Module.Basis.reindex_apply, Module.Basis.repr_reindex_apply,
        Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.stdBasis_eq_single]
      simp [Matrix.stdBasis]
    rw [Matrix.transpose_apply, hM₁, hM₂, ← hL, ← hR, htr]
  have hfin_range : Module.finrank ℂ (LinearMap.range T) =
      Module.finrank ℂ (LinearMap.range Tadj) := by
    have h1 := Matrix.rank_eq_finrank_range_toLin (LinearMap.toMatrix b₁ b₁ T) b₁ b₁
    have h2 := Matrix.rank_eq_finrank_range_toLin (LinearMap.toMatrix b₂ b₂ Tadj) b₂ b₂
    rw [Matrix.toLin_toMatrix] at h1 h2
    rw [← h1, ← h2, hmatT, Matrix.rank_transpose]
  have h1 := LinearMap.finrank_range_add_finrank_ker T
  have h2 := LinearMap.finrank_range_add_finrank_ker Tadj
  have hdim : Module.finrank ℂ (Matrix (Fin D₁) (Fin D₂) ℂ) =
      Module.finrank ℂ (Matrix (Fin D₂) (Fin D₁) ℂ) := by
    simp [Module.finrank_matrix, mul_comm]
  change Module.finrank ℂ (LinearMap.ker T) = Module.finrank ℂ (LinearMap.ker Tadj)
  omega

/-- Given a rectangular mixed transfer operator `M = Kraus.mixedMapLM P Q` with
`M.charpoly.rootMultiplicity 1 = m` and `m` linearly independent fixed points `Lsupp` of its
trace-dual `mixedAdjMapLM P Q`, eigenvalue `1` is semisimple and there exists a unique dual right
fixed basis `w₀` of `M` satisfying `trace (Lsupp μ * w₀ ν) = δ_{μν}`. -/
theorem exists_dual_rightFixedBasis_of_leftFixedBasis {α : Type*} [Fintype α] {D₁ D₂ m : ℕ}
    (P : MPTensor α (Fin D₁)) (Q : MPTensor α (Fin D₂))
    (hMult : (Kraus.mixedMapLM P Q).charpoly.rootMultiplicity 1 = m)
    (Lsupp : Fin m → Matrix (Fin D₂) (Fin D₁) ℂ)
    (hLfix : ∀ μ, mixedAdjMapLM P Q (Lsupp μ) = Lsupp μ)
    (hLli : LinearIndependent ℂ Lsupp) :
    ∃ w₀ : Fin m → Matrix (Fin D₁) (Fin D₂) ℂ,
      (∀ μ, Kraus.mixedMapLM P Q (w₀ μ) = w₀ μ) ∧
      (∀ μ ν, Matrix.trace (Lsupp μ * w₀ ν) = if μ = ν then 1 else 0) := by
  classical
  let M := Kraus.mixedMapLM P Q
  let Madj := mixedAdjMapLM P Q
  let T : Matrix (Fin D₁) (Fin D₂) ℂ →ₗ[ℂ] Matrix (Fin D₁) (Fin D₂) ℂ := LinearMap.id - M
  let Tadj : Matrix (Fin D₂) (Fin D₁) ℂ →ₗ[ℂ] Matrix (Fin D₂) (Fin D₁) ℂ := LinearMap.id - Madj
  have hAdjMult : Madj.charpoly.rootMultiplicity 1 = m := by
    rw [mixedAdjMapLM_charpoly_eq, hMult]
  have hfin_kerTadj : Module.finrank ℂ (LinearMap.ker Tadj) = m := by
    have hle₁ : Submodule.span ℂ (Set.range Lsupp) ≤ LinearMap.ker Tadj := by
      rw [Submodule.span_le]
      rintro _ ⟨μ, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      change Lsupp μ - Madj (Lsupp μ) = 0; rw [hLfix μ, sub_self]
    have hle₂ : LinearMap.ker Tadj ≤ Module.End.maxGenEigenspace Madj 1 := fun Y hY ↦
      Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.mpr (by
        rw [one_smul]; exact (sub_eq_zero.mp (show Y - Madj Y = 0 from hY)).symm))
    have h1 := Submodule.finrank_mono hle₁
    have h2 := Submodule.finrank_mono hle₂
    rw [finrank_span_eq_card hLli, Fintype.card_fin] at h1
    rw [LinearMap.finrank_maxGenEigenspace_eq, hAdjMult] at h2
    omega
  have hfin_kerT : Module.finrank ℂ (LinearMap.ker T) = m :=
    (finrank_ker_eq_of_trace_dual P Q).trans hfin_kerTadj
  have hkerT_gen : LinearMap.ker T = Module.End.maxGenEigenspace M 1 :=
    Submodule.eq_of_le_of_finrank_eq
      (fun X hX ↦ Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.mpr (by
        rw [one_smul]; exact (sub_eq_zero.mp (show X - M X = 0 from hX)).symm)))
      (by rw [hfin_kerT, LinearMap.finrank_maxGenEigenspace_eq, hMult])
  let Φall : Matrix (Fin D₁) (Fin D₂) ℂ →ₗ[ℂ] (Fin m → ℂ) :=
    { toFun := fun X μ ↦ Matrix.trace (Lsupp μ * X)
      map_add' := fun X Y ↦ funext fun μ ↦ by rw [Matrix.mul_add, Matrix.trace_add]; rfl
      map_smul' := fun c X ↦ funext fun μ ↦ by rw [Matrix.mul_smul, Matrix.trace_smul]; rfl }
  have hrange_le_kerΦ : LinearMap.range T ≤ LinearMap.ker Φall := by
    rintro _ ⟨X, rfl⟩
    rw [LinearMap.mem_ker]
    ext μ
    change Matrix.trace (Lsupp μ * (X - M X)) = 0
    rw [Matrix.mul_sub, Matrix.trace_sub, trace_mul_mixedMapLM, hLfix μ, sub_self]
  -- Surjectivity of `Φall` via the invertible Gram matrix `G_{μν} = tr(Lsupp μ * Lsupp νᴴ)`.
  let Gram : Matrix (Fin m) (Fin m) ℂ := fun μ ν ↦ Matrix.trace (Lsupp μ * (Lsupp ν)ᴴ)
  have hGram_inj : Function.Injective (Matrix.toLin' Gram) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    let Z : Matrix (Fin D₂) (Fin D₁) ℂ := ∑ μ, star (v μ) • Lsupp μ
    have htr0 : Matrix.trace (Z * Zᴴ) = 0 := by
      have hZadj : Zᴴ = ∑ ν, v ν • (Lsupp ν)ᴴ := by
        simp only [Z, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, star_star]
      calc Matrix.trace (Z * Zᴴ)
          = ∑ μ, star (v μ) * ∑ ν, Gram μ ν * v ν := by
            rw [hZadj]
            simp only [Z, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
              Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Gram, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ by ring
        _ = ∑ μ, star (v μ) * 0 := Finset.sum_congr rfl fun μ _ ↦ by
            have hμ := congrFun hv μ
            rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
              Pi.zero_apply] at hμ
            rw [hμ]
        _ = 0 := by simp
    have hZ0 : Z = 0 := by
      have hsq : ∑ i, ∑ j, ‖Z i j‖ ^ 2 = 0 := by
        have hre := congrArg Complex.re htr0
        simpa only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Complex.re_sum, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
          Complex.normSq_apply, Complex.norm_mul_self_eq_normSq, pow_two, mul_neg,
          sub_neg_eq_add, Complex.zero_re] using hre
      ext i j
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        sq_nonneg _)).mp hsq i (Finset.mem_univ i)
      have hij := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hi j
        (Finset.mem_univ j)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hij)
    exact funext fun μ ↦
      star_eq_zero.mp (Fintype.linearIndependent_iff.mp hLli (fun i ↦ star (v i)) hZ0 μ)
  have hΦall_surj : Function.Surjective Φall := fun y ↦ by
    obtain ⟨c, hc⟩ := (LinearMap.injective_iff_surjective.mp hGram_inj) y
    refine ⟨∑ ν, c ν • (Lsupp ν)ᴴ, funext fun μ ↦ ?_⟩
    change Matrix.trace (Lsupp μ * ∑ ν, c ν • (Lsupp ν)ᴴ) = y μ
    simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
    have hμ := congrFun hc μ
    rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] at hμ
    simpa only [Gram, mul_comm] using hμ
  have hrange_eq_kerΦ : LinearMap.range T = LinearMap.ker Φall := by
    refine Submodule.eq_of_le_of_finrank_eq hrange_le_kerΦ ?_
    have h1 := LinearMap.finrank_range_add_finrank_ker T
    have h2 := LinearMap.finrank_range_add_finrank_ker Φall
    have h3 : Module.finrank ℂ (LinearMap.range Φall) = m := by
      rw [LinearMap.range_eq_top.mpr hΦall_surj, finrank_top, Module.finrank_fin_fun]
    omega
  -- `ker T ∩ range T = ⊥` since `ker T = maxGenEigenspace M 1`, so `Φall|_{ker T}` is bijective.
  let Φker : LinearMap.ker T →ₗ[ℂ] (Fin m → ℂ) := Φall.domRestrict (LinearMap.ker T)
  have hΦker_inj : Function.Injective Φker := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨X, hX⟩ hΦX
    apply Subtype.ext
    have hXrange : X ∈ LinearMap.range T := by rw [hrange_eq_kerΦ]; exact hΦX
    obtain ⟨Y, rfl⟩ := hXrange
    have hYgen : Y ∈ Module.End.maxGenEigenspace M 1 := by
      rw [Module.End.mem_maxGenEigenspace]
      refine ⟨2, ?_⟩
      have hMsub : M - (1 : ℂ) • (1 : Module.End ℂ _) = -T := by
        rw [one_smul]; ext Z i j; change M Z i j - Z i j = -(Z i j - M Z i j); ring
      rw [hMsub, pow_two, mul_apply_eq_comp, LinearMap.neg_apply, LinearMap.neg_apply, map_neg,
        neg_neg]
      exact hX
    rw [← hkerT_gen] at hYgen
    exact hYgen
  have hΦker_bij : Function.Bijective Φker := by
    have hdim : Module.finrank ℂ (LinearMap.ker T) = Module.finrank ℂ (Fin m → ℂ) := by
      rw [hfin_kerT, Module.finrank_fin_fun]
    exact ⟨hΦker_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hΦker_inj⟩
  let e := LinearEquiv.ofBijective Φker hΦker_bij
  refine ⟨fun ν ↦ (e.symm (Pi.single ν (1 : ℂ))).val, fun ν ↦ ?_, fun μ ν ↦ ?_⟩
  · have hmem : (e.symm (Pi.single ν (1 : ℂ))).val ∈ LinearMap.ker T := (e.symm _).property
    exact (sub_eq_zero.mp (show _ - M _ = 0 from hmem)).symm
  · have h1 := congrFun (e.apply_symm_apply (Pi.single (M := fun _ : Fin m ↦ ℂ) ν (1 : ℂ))) μ
    change Matrix.trace (Lsupp μ * (e.symm (Pi.single ν (1 : ℂ))).val) =
      Pi.single (M := fun _ : Fin m ↦ ℂ) ν (1 : ℂ) μ at h1
    exact h1.trans (by simp [Pi.single_apply])

end SemisimpleFixedBasis

/-! ### Single-block `L`-symbol gauge equivalence and normal uniqueness -/

section SingleBlockLSymbols

/-- The ambient finite-dimensional complex space of single-block action `L`-symbol families for
fusion multiplicities `Nf` and single-block action multiplicities `m`. -/
abbrev SingleBlockLSymbols {r : ℕ} (Nf : Fin r → Fin r → Fin r → ℕ) (m : Fin r → ℕ) :=
  ∀ a b : Fin r,
    Matrix (SequentialActionMultiplicity (fun c (_ _ : Fin 1) ↦ m c) a b 0 0)
      (FusionActionMultiplicity Nf (fun c (_ _ : Fin 1) ↦ m c) a b 0 0) ℂ

/-- Extract the single-block `L`-symbol family of exact fusion synthesis maps `WF` and exact
single-block action maps `(VA, WA)`. -/
def singleBlockActionLMatrix {r D : ℕ} {χ : Fin r → ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    {m : Fin r → ℕ}
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (VA : ∀ a, Fin (m a) → Matrix (Fin D) (Fin (χ a * D)) ℂ)
    (WA : ∀ a, Fin (m a) → Matrix (Fin (χ a * D)) (Fin D) ℂ) :
    SingleBlockLSymbols Nf m :=
  fun a b ↦ actionLMatrix (D := fun _ : Fin 1 ↦ D) (M := fun c _ _ ↦ m c)
    WF (fun c _ _ ↦ VA c) (fun c _ _ ↦ WA c) a b 0 0

/-- The `GL`-invariant set of single-block action `L`-symbols realized by positive-dimensional
normal MPS tensors carrying exact biorthogonal action decompositions under `O` of multiplicity `m`.
Source: GLM23, `arXiv:2203.12563v3`, §§3 and 5. -/
def RealizedSingleBlockLSymbols {r d : ℕ} {χ : Fin r → ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ}
    (O : ∀ a : Fin r, MPOTensor d (χ a))
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (m : Fin r → ℕ) : Set (SingleBlockLSymbols Nf m) :=
  { L | ∃ (D : ℕ) (_ : 0 < D) (A : MPSTensor d D)
      (VA : ∀ a, Fin (m a) → Matrix (Fin D) (Fin (χ a * D)) ℂ)
      (WA : ∀ a, Fin (m a) → Matrix (Fin (χ a * D)) (Fin D) ℂ),
      Kraus.IsNormal A ∧
      (∀ a, IsBiorthogonalDecomposition (actTensor (O a) A) (fun _ : Fin (m a) ↦ A)
        (VA a) (WA a)) ∧
      L = singleBlockActionLMatrix WF VA WA }

/-- Action of an invertible single-block multiplicity gauge `G : ∀ a, GL (Fin (m a)) ℂ` on
`SingleBlockLSymbols Nf m`. Source: GLM23, `arXiv:2203.12563v3`, lines 593–605. -/
def regaugeSingleBlockLSymbols {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    (G : ∀ a : Fin r, GL (Fin (m a)) ℂ) (L : SingleBlockLSymbols Nf m) :
    SingleBlockLSymbols Nf m :=
  fun a b p q ↦
    ∑ i' : Fin (m a), ∑ j' : Fin (m b), ∑ k' : Fin (m q.1),
      ((G a : Matrix _ _ ℂ) p.2.1 i') * ((G b : Matrix _ _ ℂ) p.2.2 j') *
        (((G q.1)⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) k' q.2.1 *
        L a b ⟨0, i', j'⟩ ⟨q.1, k', q.2.2⟩

/-- Single-block action-multiplicity gauge equivalence between two `SingleBlockLSymbols Nf m`
families. Source: GLM23, `arXiv:2203.12563v3`, lines 593–605. -/
def SingleBlockLSymbolGaugeEquiv {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    (L₀ L₁ : SingleBlockLSymbols Nf m) : Prop :=
  ∃ G : ∀ a : Fin r, GL (Fin (m a)) ℂ, L₀ = regaugeSingleBlockLSymbols G L₁

private theorem regaugeSingleBlockLSymbols_one {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    {m : Fin r → ℕ} (L : SingleBlockLSymbols Nf m) :
    regaugeSingleBlockLSymbols (fun _ ↦ 1) L = L := by
  funext a b
  ext ⟨z, i, j⟩ ⟨c, k, μ⟩
  obtain rfl : z = 0 := Fin.eq_zero z
  simp [regaugeSingleBlockLSymbols, Matrix.one_apply]

private theorem regaugeSingleBlockLSymbols_mul {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    {m : Fin r → ℕ} (G H : ∀ a : Fin r, GL (Fin (m a)) ℂ) (L : SingleBlockLSymbols Nf m) :
    regaugeSingleBlockLSymbols G (regaugeSingleBlockLSymbols H L) =
      regaugeSingleBlockLSymbols (fun a ↦ G a * H a) L := by
  funext a b
  ext ⟨z, i, j⟩ ⟨c, k, μ⟩
  obtain rfl : z = 0 := Fin.eq_zero z
  dsimp only at i j k ⊢
  simp only [regaugeSingleBlockLSymbols, mul_inv_rev, Units.val_mul, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]
  have hord : ∀ {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
      (f : α → β → γ → α → β → γ → ℂ),
      (∑ i', ∑ j', ∑ k', ∑ i'', ∑ j'', ∑ k'', f i'' j'' k'' i' j' k') =
        ∑ i'', ∑ j'', ∑ k'', ∑ i', ∑ j', ∑ k', f i'' j'' k'' i' j' k' := by
    intro α β γ _ _ _ f
    calc (∑ i', ∑ j', ∑ k', ∑ i'', ∑ j'', ∑ k'', f i'' j'' k'' i' j' k')
        = ∑ q : α × β × γ, ∑ p : α × β × γ, f p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 := by
            simp only [Fintype.sum_prod_type]
      _ = ∑ p : α × β × γ, ∑ q : α × β × γ, f p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 := Finset.sum_comm
      _ = _ := by simp only [Fintype.sum_prod_type]
  have h3 : ∀ {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
      (g : α → β → γ → ℂ),
      (∑ i', ∑ j', ∑ k', g i' j' k') = ∑ k', ∑ j', ∑ i', g i' j' k' := by
    intro α β γ _ _ _ g
    calc (∑ i', ∑ j', ∑ k', g i' j' k')
        = ∑ p : α × β × γ, g p.1 p.2.1 p.2.2 := by simp only [Fintype.sum_prod_type]
      _ = ∑ q : γ × β × α, g q.2.2 q.2.1 q.1 :=
          Fintype.sum_equiv ⟨fun ⟨x, y, z⟩ ↦ (z, y, x), fun ⟨z, y, x⟩ ↦ (x, y, z),
            fun _ ↦ rfl, fun _ ↦ rfl⟩ _ _ fun _ ↦ rfl
      _ = _ := by simp only [Fintype.sum_prod_type]
  refine (hord (α := Fin (m a)) (β := Fin (m b)) (γ := Fin (m c)) _).trans ?_
  refine Finset.sum_congr rfl fun i'' _ ↦ Finset.sum_congr rfl fun j'' _ ↦
    Finset.sum_congr rfl fun k'' _ ↦ ?_
  rw [h3]
  refine Finset.sum_congr rfl fun k' _ ↦ Finset.sum_congr rfl fun j' _ ↦
    Finset.sum_congr rfl fun i' _ ↦ by ring

theorem SingleBlockLSymbolGaugeEquiv.refl {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    (L : SingleBlockLSymbols Nf m) : SingleBlockLSymbolGaugeEquiv L L :=
  ⟨fun _ ↦ 1, (regaugeSingleBlockLSymbols_one L).symm⟩

theorem SingleBlockLSymbolGaugeEquiv.trans {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    {L₀ L₁ L₂ : SingleBlockLSymbols Nf m}
    (h₀₁ : SingleBlockLSymbolGaugeEquiv L₀ L₁) (h₁₂ : SingleBlockLSymbolGaugeEquiv L₁ L₂) :
    SingleBlockLSymbolGaugeEquiv L₀ L₂ := by
  obtain ⟨G, rfl⟩ := h₀₁
  obtain ⟨H, rfl⟩ := h₁₂
  exact ⟨fun a ↦ G a * H a, regaugeSingleBlockLSymbols_mul G H L₂⟩

theorem SingleBlockLSymbolGaugeEquiv.symm {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    {L₀ L₁ : SingleBlockLSymbols Nf m} (h : SingleBlockLSymbolGaugeEquiv L₀ L₁) :
    SingleBlockLSymbolGaugeEquiv L₁ L₀ := by
  obtain ⟨G, rfl⟩ := h
  refine ⟨fun a ↦ (G a)⁻¹, ?_⟩
  rw [regaugeSingleBlockLSymbols_mul]
  simp [regaugeSingleBlockLSymbols_one]

/-- Identification of `SingleBlockLSymbolGaugeEquiv` with `MPOTensor.ActionLMatrixGaugeEquiv`. -/
theorem singleBlockLSymbolGaugeEquiv_iff_actionLMatrixGaugeEquiv
    {r D₀ D₁ : ℕ} {χ₀ χ₁ : Fin r → ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    (WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
    (VA₀ : ∀ a, Fin (m a) → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ)
    (WA₀ : ∀ a, Fin (m a) → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ)
    (WF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ)
    (VA₁ : ∀ a, Fin (m a) → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ)
    (WA₁ : ∀ a, Fin (m a) → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ) :
    SingleBlockLSymbolGaugeEquiv
        (singleBlockActionLMatrix WF₀ VA₀ WA₀) (singleBlockActionLMatrix WF₁ VA₁ WA₁) ↔
      ActionLMatrixGaugeEquiv (D₀ := fun _ : Fin 1 ↦ D₀) (D₁ := fun _ : Fin 1 ↦ D₁)
        (M := fun c _ _ ↦ m c) WF₀ (fun c _ _ ↦ VA₀ c) (fun c _ _ ↦ WA₀ c)
        WF₁ (fun c _ _ ↦ VA₁ c) (fun c _ _ ↦ WA₁ c) := by
  constructor
  · rintro ⟨G, hG⟩
    refine ⟨fun a _ _ ↦ G a, fun a b c x y z i j k μ ↦ ?_⟩
    obtain rfl : x = 0 := Fin.eq_zero x
    obtain rfl : y = 0 := Fin.eq_zero y
    obtain rfl : z = 0 := Fin.eq_zero z
    exact congrFun (congrFun (congrFun (congrFun hG a) b) ⟨0, i, j⟩) ⟨c, k, μ⟩
  · rintro ⟨G, hG⟩
    refine ⟨fun a ↦ G a 0 0, funext fun a ↦ funext fun b ↦ ?_⟩
    ext ⟨z, i, j⟩ ⟨c, k, μ⟩
    obtain rfl : z = 0 := Fin.eq_zero z
    exact hG a b c 0 0 0 i j k μ

/-- Regauging exact single-block action maps changes `singleBlockActionLMatrix` by
`regaugeSingleBlockLSymbols`. -/
theorem singleBlockActionLMatrix_regauge
    {r D : ℕ} {χ : Fin r → ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (VA : ∀ a, Fin (m a) → Matrix (Fin D) (Fin (χ a * D)) ℂ)
    (WA : ∀ a, Fin (m a) → Matrix (Fin (χ a * D)) (Fin D) ℂ)
    (G : ∀ a : Fin r, GL (Fin (m a)) ℂ) :
    singleBlockActionLMatrix WF
        (fun a i ↦ ∑ i', (G a : Matrix _ _ ℂ) i i' • VA a i')
        (fun a k ↦ ∑ k', (((G a)⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) k' k • WA a k') =
      regaugeSingleBlockLSymbols G (singleBlockActionLMatrix WF VA WA) := by
  funext a b
  ext ⟨z, i, j⟩ ⟨c, k, μ⟩
  obtain rfl : z = 0 := Fin.eq_zero z
  exact actionLMatrix_actionRegauge (D := fun _ : Fin 1 ↦ D) (M := fun a _ _ ↦ m a)
    WF (fun a _ _ ↦ VA a) (fun a _ _ ↦ WA a) (fun a _ _ ↦ G a) a b c 0 0 0 i j k μ

/-- Transporting exact biorthogonal action maps across a `GaugePhaseEquiv A C` preserves both
`IsBiorthogonalDecomposition` and `singleBlockActionLMatrix` verbatim. -/
theorem exists_exact_action_lMatrix_eq_of_gaugePhaseEquiv
    {r d D : ℕ} {χ : Fin r → ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    {O : ∀ a : Fin r, MPOTensor d (χ a)}
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    {A C : MPSTensor d D}
    {VA : ∀ a, Fin (m a) → Matrix (Fin D) (Fin (χ a * D)) ℂ}
    {WA : ∀ a, Fin (m a) → Matrix (Fin (χ a * D)) (Fin D) ℂ}
    (hA : ∀ a, IsBiorthogonalDecomposition (actTensor (O a) A) (fun _ : Fin (m a) ↦ A)
      (VA a) (WA a))
    (hG : GaugePhaseEquiv A C) :
    ∃ (VC : ∀ a, Fin (m a) → Matrix (Fin D) (Fin (χ a * D)) ℂ)
      (WC : ∀ a, Fin (m a) → Matrix (Fin (χ a * D)) (Fin D) ℂ),
      (∀ a, IsBiorthogonalDecomposition (actTensor (O a) C) (fun _ : Fin (m a) ↦ C)
        (VC a) (WC a)) ∧
      singleBlockActionLMatrix WF VC WC = singleBlockActionLMatrix WF VA WA := by
  obtain ⟨X, c, _, hAC⟩ := hG
  let Xm : Matrix (Fin D) (Fin D) ℂ := (X : Matrix _ _ ℂ)
  let Xim : Matrix (Fin D) (Fin D) ℂ := ((X⁻¹ : GL _ ℂ) : Matrix _ _ ℂ)
  have hXXi : Xm * Xim = 1 := Units.mul_inv X
  have hXiX : Xim * Xm = 1 := Units.inv_mul X
  let VC : ∀ a, Fin (m a) → Matrix (Fin D) (Fin (χ a * D)) ℂ :=
    fun a μ ↦ Xm * VA a μ * idKron (χ a) Xim
  let WC : ∀ a, Fin (m a) → Matrix (Fin (χ a * D)) (Fin D) ℂ :=
    fun a μ ↦ idKron (χ a) Xm * WA a μ * Xim
  refine ⟨VC, WC, fun a ↦ ⟨fun μ ↦ ?_, fun μ ν hμν ↦ ?_, fun p ↦ ?_⟩, ?_⟩
  · simp only [VC, WC, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (idKron (χ a) Xim), idKron_mul, hXiX, idKron_one, Matrix.one_mul,
      ← Matrix.mul_assoc (VA a μ), (hA a).retract μ, Matrix.one_mul, hXXi]
  · simp only [VC, WC, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (idKron (χ a) Xim), idKron_mul, hXiX, idKron_one, Matrix.one_mul,
      ← Matrix.mul_assoc (VA a μ), (hA a).orthogonal μ ν hμν, Matrix.zero_mul, Matrix.mul_zero]
  · have hactC : actTensor (O a) C p =
        c • (idKron (χ a) Xm * actTensor (O a) A p * idKron (χ a) Xim) := by
      simp only [actTensor_apply, hAC, idKron_mul_submatrix_sum, submatrix_sum_mul_idKron]
      rw [show (∑ x : Fin d, O a (p, x) ⊗ₖ (c • (Xm * A x * Xim))) =
          c • ∑ x : Fin d, O a (p, x) ⊗ₖ (Xm * A x * Xim) by
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Matrix.kronecker_smul _ _ _]; rfl
    rw [hactC, (hA a).letter p, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    simp only [VC, WC, hAC p, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    refine congrArg _ ?_
    rw [← Matrix.mul_assoc Xim Xm, hXiX, Matrix.one_mul,
      ← Matrix.mul_assoc Xim Xm, hXiX, Matrix.one_mul]
  · funext a b; ext ⟨z, i, j⟩ ⟨c', k, μ⟩; obtain rfl : z = 0 := Fin.eq_zero z
    let S₁ := sequentialActionAnalysis (D := fun _ : Fin 1 ↦ D) (M := fun a _ _ ↦ m a)
      (fun a _ _ ↦ VA a) a b 0 ⟨⟨0, j⟩, ⟨0, i⟩⟩
    let S₂ := fusionThenActionSynthesis (D := fun _ : Fin 1 ↦ D) (M := fun a _ _ ↦ m a)
      WF (fun a _ _ ↦ WA a) a b 0 ⟨⟨c', μ⟩, ⟨0, k⟩⟩
    change (D : ℂ)⁻¹ * Matrix.trace
        (sequentialActionAnalysis (D := fun _ : Fin 1 ↦ D) (M := fun a _ _ ↦ m a)
            (fun a _ _ ↦ VC a) a b 0 ⟨⟨0, j⟩, ⟨0, i⟩⟩ *
          fusionThenActionSynthesis (D := fun _ : Fin 1 ↦ D) (M := fun a _ _ ↦ m a)
            WF (fun a _ _ ↦ WC a) a b 0 ⟨⟨c', μ⟩, ⟨0, k⟩⟩) = (D : ℂ)⁻¹ * Matrix.trace (S₁ * S₂)
    refine congrArg _ ?_
    have hseq : sequentialActionAnalysis (D := fun _ : Fin 1 ↦ D) (M := fun a _ _ ↦ m a)
          (fun a _ _ ↦ VC a) a b 0 ⟨⟨0, j⟩, ⟨0, i⟩⟩ = Xm * S₁ * idKron (χ a * χ b) Xim := by
      simp only [S₁, sequentialActionAnalysis, VC, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (idKron (χ a) Xim), idKron_mul,
        ← Matrix.mul_assoc Xim Xm, hXiX, Matrix.one_mul, ← idKron_mul, Matrix.mul_assoc,
        ← assocInv_mul_idKron (χ a) (χ b) Xim]
    have hfus : fusionThenActionSynthesis (D := fun _ : Fin 1 ↦ D) (M := fun a _ _ ↦ m a)
          WF (fun a _ _ ↦ WC a) a b 0 ⟨⟨c', μ⟩, ⟨0, k⟩⟩ = idKron (χ a * χ b) Xm * S₂ * Xim := by
      simp only [S₂, fusionThenActionSynthesis, WC, ← Matrix.mul_assoc,
        ← kronId_mul_idKron (WF a b c' μ) Xm]
    rw [hseq, hfus]
    calc Matrix.trace ((Xm * S₁ * idKron (χ a * χ b) Xim) * (idKron (χ a * χ b) Xm * S₂ * Xim))
        = Matrix.trace ((Xm * (S₁ * S₂)) * Xim) := by
            congr 1; simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (idKron (χ a * χ b) Xim) (idKron (χ a * χ b) Xm), idKron_mul,
              hXiX, idKron_one, Matrix.one_mul]
      _ = Matrix.trace (Xim * (Xm * (S₁ * S₂))) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (S₁ * S₂) := by rw [← Matrix.mul_assoc, hXiX, Matrix.one_mul]

end SingleBlockLSymbols

end MPSTensor.MPOSymmetry
