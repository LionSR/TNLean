/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.Anomaly.MixedTransferSpectrum
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.MultiBlockBlockPermutation
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.MultiBlockLimitBlockMatching

/-!
# Multi-block multiplicity locking, phase locking, and mixed-transfer root multiplicity

Establishes the spectral and algebraic locking theorems needed to transfer multi-block MPO action
`L`-symbols along a convergent ground-space sequence:

1. `forall_norm_lt_one_of_trace_pow_tendsto_zero`: if `Tr(M^N) → 0` for a square complex matrix `M`,
   every characteristic root `z ∈ M.charpoly.roots` satisfies `‖z‖ < 1` (by Vandermonde inversion
   on the maximal-modulus shell).
2. `mixedMapLM_actTensor_charpoly_rootMultiplicity_eq_multiBlock`: for an MPO tensor `O` acting on
   a multi-block family `b` with multiplicities `M'`, unit-eigenvalue simplicity on `b y`, and
   vanishing cross overlaps `mpvOverlap (b w) (b y) N → 0` (`w ≠ y`), the rectangular mixed
   transfer operator `Kraus.mixedMapLM (actTensor O (b x)) (b y)` has eigenvalue `1` with
   algebraic multiplicity `M' y`.
3. `multiplicity_eq_and_phase_locked_of_groundSpace_limit`: when each limit tensor `b x` lies in
   the ground space of `A₀` and its support compression `C x` matches `A₀ (σ x)` unitarily up to
   unit-modulus phase `ω x` along a bijection `σ : Equiv.Perm (Fin s)`, the action multiplicities
   satisfy `M' a x u = M₀ a (σ x) (σ u)` and the phases lock (`ω x = ω u`) whenever
   `0 < M₀ a (σ x) (σ u)`.
4. `exists_exact_action_lMatrix_eq_permute_of_unitary_phase_locked`: transports exact biorthogonal
   action maps `(VA₀, WA₀)` on `A₀` along phase-locked unitary equivalences `(U x, ω x)` to exact
   biorthogonal action maps `(VC, WC)` on `C` whose `actionLMatrix` equals
   `permuteMultiBlockLSymbols σ (actionLMatrix WF VA₀ WA₀)`.

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, §5 (lines 517–605, 1551–1650).
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

noncomputable section

open Filter Topology MPOTensor MPSTensor MPTensor
open scoped BigOperators Matrix ComplexOrder MatrixOrder InnerProductSpace Matrix.Norms.Operator

namespace MPSTensor.MPOSymmetry

/-! ### Vandermonde strict spectral bound from vanishing power traces -/

private theorem multiset_map_sum_eq_sum_toFinset_count' (s : Multiset ℂ) (f : ℂ → ℂ) :
    (s.map f).sum = ∑ z ∈ s.toFinset, (s.count z : ℂ) * f z := by
  classical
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
      have hrest : ∑ x ∈ s.toFinset.erase a, ((a ::ₘ s).count x : ℂ) * f x =
          ∑ x ∈ s.toFinset.erase a, (s.count x : ℂ) * f x :=
        Finset.sum_congr rfl fun x hx ↦ by
          rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hx)]
      rw [hrest, Multiset.count_cons_self, Nat.cast_add, Nat.cast_one]; ring
    · have hfin : (a ::ₘ s).toFinset = insert a s.toFinset := by ext x; simp
      rw [hfin, Finset.sum_insert (by simp [ha]), Multiset.count_cons_self,
        Multiset.count_eq_zero.mpr ha, Nat.zero_add, Nat.cast_one, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Multiset.count_cons_of_ne (fun h ↦ by subst h; exact ha (Multiset.mem_toFinset.mp hx))]

/-- **Vandermonde strict spectral bound:** if `Tr(M^N) → 0` for a square complex matrix `M`, then
every root `z` of `M.charpoly` satisfies `‖z‖ < 1`. -/
theorem forall_norm_lt_one_of_trace_pow_tendsto_zero {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (hTr : Tendsto (fun N : ℕ ↦ Matrix.trace (M ^ N)) atTop (𝓝 0)) :
    ∀ z ∈ M.charpoly.roots, ‖z‖ < 1 := by
  classical
  intro z₀ hz₀
  by_contra hge
  push Not at hge
  let S₀ : Finset ℂ := M.charpoly.roots.toFinset
  have hS₀ne : S₀.Nonempty := ⟨z₀, Multiset.mem_toFinset.mpr hz₀⟩
  let R : ℝ := S₀.sup' hS₀ne (fun z ↦ ‖z‖)
  have hRge1 : 1 ≤ R :=
    hge.trans (Finset.le_sup' (f := fun z ↦ ‖z‖) (Multiset.mem_toFinset.mpr hz₀))
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hRge1
  have hRCne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hRpos.ne'
  obtain ⟨z₁, hz₁S₀, hz₁R⟩ := Finset.exists_mem_eq_sup' hS₀ne (fun z ↦ ‖z‖)
  let Smax : Finset ℂ := S₀.filter (fun z ↦ ‖z‖ = R)
  let Slt : Finset ℂ := S₀.filter (fun z ↦ ‖z‖ < R)
  have hz₁max : z₁ ∈ Smax := Finset.mem_filter.mpr ⟨hz₁S₀, hz₁R.symm⟩
  have hDisj : Disjoint Smax Slt := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.ne h1
  have hUnion : S₀ = Smax ∪ Slt := by
    ext z; simp only [Smax, Slt, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hz; refine (lt_or_eq_of_le (Finset.le_sup' (f := fun z ↦ ‖z‖) hz)).elim
        (fun hlt ↦ Or.inr ⟨hz, hlt⟩) (fun heq ↦ Or.inl ⟨hz, heq⟩)
    · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
  have hTrNorm : Tendsto (fun N : ℕ ↦ ‖Matrix.trace (M ^ N)‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using hTr.norm
  have hTrDiv : Tendsto (fun N : ℕ ↦ Matrix.trace (M ^ N) / (R : ℂ) ^ N) atTop (𝓝 0) :=
    squeeze_zero_norm (fun N ↦ by
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hRpos.le]
      exact div_le_self (norm_nonneg _) (one_le_pow₀ hRge1)) hTrNorm
  have hLtZero : Tendsto (fun N : ℕ ↦
      ∑ z ∈ Slt, (M.charpoly.rootMultiplicity z : ℂ) * (z / (R : ℂ)) ^ N) atTop (𝓝 0) := by
    have hterm : ∀ z ∈ Slt, Tendsto (fun N : ℕ ↦ (M.charpoly.rootMultiplicity z : ℂ) *
        (z / (R : ℂ)) ^ N) atTop (𝓝 0) := fun z hz ↦ by
      simpa only [mul_zero] using
        (tendsto_const_nhds (x := (M.charpoly.rootMultiplicity z : ℂ))).mul
          (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := z / (R : ℂ)) (by
            rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hRpos.le, div_lt_one hRpos]
            exact (Finset.mem_filter.mp hz).2))
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Slt hterm
  have hMaxZero : Tendsto (fun N : ℕ ↦
      ∑ z ∈ Smax, (M.charpoly.rootMultiplicity z : ℂ) * (z / (R : ℂ)) ^ N) atTop (𝓝 0) := by
    have hsub : Tendsto (fun N : ℕ ↦ Matrix.trace (M ^ N) / (R : ℂ) ^ N -
        ∑ z ∈ Slt, (M.charpoly.rootMultiplicity z : ℂ) * (z / (R : ℂ)) ^ N) atTop (𝓝 0) := by
      simpa only [sub_zero] using hTrDiv.sub hLtZero
    refine hsub.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
    rw [TNLean.MPS.MixedTransferSpectrum.trace_pow_eq_sum_charpoly_roots M (by omega),
      multiset_map_sum_eq_sum_toFinset_count']
    have hcnt : ∀ z ∈ S₀, (M.charpoly.roots.count z : ℂ) * z ^ N / (R : ℂ) ^ N =
        (M.charpoly.rootMultiplicity z : ℂ) * (z / (R : ℂ)) ^ N := fun z _ ↦ by
      rw [Polynomial.count_roots, div_pow, mul_div_assoc]
    rw [Finset.sum_div, Finset.sum_congr rfl hcnt, hUnion, Finset.sum_union hDisj,
      add_sub_cancel_right]
  let e : Fin Smax.card ≃ Smax := (Fintype.equivFinOfCardEq (Fintype.card_coe Smax)).symm
  let v : Fin Smax.card → ℂ := fun i ↦ (e i).val / (R : ℂ)
  have hv_inj : Function.Injective v := fun i j hij ↦
    e.injective (Subtype.ext ((div_left_inj₀ hRCne).mp hij))
  let x : ℕ → Fin Smax.card → ℂ := fun N i ↦
    (M.charpoly.rootMultiplicity (e i).val : ℂ) * (v i) ^ N
  have hvm_tend : Tendsto (fun N : ℕ ↦ Matrix.vecMul (x N) (Matrix.vandermonde v)) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun j ↦ ?_
    refine (hMaxZero.comp (tendsto_add_atTop_nat j.val)).congr fun N ↦ ?_
    simp only [Function.comp_def, Matrix.vecMul, dotProduct, Matrix.vandermonde_apply, x, v]
    rw [← (Fintype.sum_equiv e (fun i ↦ (M.charpoly.rootMultiplicity (e i).val : ℂ) *
          ((e i).val / (R : ℂ)) ^ N * ((e i).val / (R : ℂ)) ^ j.val)
        (fun y : Smax ↦ (M.charpoly.rootMultiplicity y.val : ℂ) * (y.val / (R : ℂ)) ^ (N + j.val))
        fun i ↦ by rw [pow_add]; ring).trans
      (Finset.sum_coe_sort Smax (fun z ↦
        (M.charpoly.rootMultiplicity z : ℂ) * (z / (R : ℂ)) ^ (N + j.val)))]
  let Vinv := (Matrix.vandermonde v)⁻¹
  have hVmul : Matrix.vandermonde v * Vinv = 1 :=
    Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hv_inj))
  let i₀ : Fin Smax.card := e.symm ⟨z₁, hz₁max⟩
  have hxi₀_zero : Tendsto (fun N : ℕ ↦ x N i₀) atTop (𝓝 0) := by
    have hcont : Continuous (fun w : Fin Smax.card → ℂ ↦ Matrix.vecMul w Vinv i₀) :=
      continuous_finsetSum Finset.univ fun k _ ↦ (continuous_apply k).mul continuous_const
    have hlim := hcont.continuousAt.tendsto.comp hvm_tend
    simp only [Function.comp_def, Matrix.zero_vecMul, Pi.zero_apply] at hlim
    exact hlim.congr fun N ↦ by
      rw [Matrix.vecMul_vecMul, hVmul, Matrix.vecMul_one]
  have hxi₀_ge : ∀ N : ℕ, 1 ≤ ‖x N i₀‖ := fun N ↦ by
    have hei₀ : (e i₀).val = z₁ := by simp [i₀]
    have hvi₀ : ‖v i₀‖ = 1 := by
      rw [show v i₀ = z₁ / (R : ℂ) by simp [v, hei₀], norm_div, Complex.norm_real,
        Real.norm_of_nonneg hRpos.le, ← hz₁R, div_self hRpos.ne']
    have hmult1 : 1 ≤ M.charpoly.rootMultiplicity z₁ := by
      have hmem : z₁ ∈ M.charpoly.roots := Multiset.mem_toFinset.mp hz₁S₀
      rw [← Polynomial.count_roots]; exact Multiset.one_le_count_iff_mem.mpr hmem
    simp only [x, hei₀, norm_mul, norm_pow, hvi₀, one_pow, mul_one, Complex.norm_natCast]
    exact_mod_cast hmult1
  have hle0 : (1 : ℝ) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds (by simpa only [norm_zero] using hxi₀_zero.norm)
      (Eventually.of_forall hxi₀_ge)
  linarith

/-! ### Multi-block rectangular mixed-transfer root multiplicity -/

private theorem det_blockDiagonal'_aux {R : Type*} [CommRing R] :
    ∀ (n : ℕ) {m : Fin n → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
      (M : ∀ i : Fin n, Matrix (m i) (m i) R),
      (Matrix.blockDiagonal' M).det = ∏ i : Fin n, (M i).det
  | 0, m, _, _, M => by
    have : IsEmpty ((i : Fin 0) × m i) := ⟨fun p ↦ Fin.elim0 p.1⟩
    simp [Matrix.det_isEmpty]
  | n + 1, m, _, _, M => by
    let e : ((i : Fin (n + 1)) × m i) ≃ m 0 ⊕ ((j : Fin n) × m j.succ) :=
      { toFun := fun ⟨i, a⟩ ↦ Fin.cases Sum.inl (fun j a' ↦ Sum.inr ⟨j, a'⟩) i a
        invFun := Sum.elim (fun a ↦ ⟨0, a⟩) (fun ⟨j, a⟩ ↦ ⟨j.succ, a⟩)
        left_inv := fun ⟨i, a⟩ ↦ Fin.cases (fun _ ↦ rfl) (fun _ _ ↦ rfl) i a
        right_inv := fun x ↦ by rcases x with a | ⟨j, a⟩ <;> rfl }
    have hre : (Matrix.blockDiagonal' M).submatrix e.symm e.symm =
        Matrix.fromBlocks (M 0) 0 0 (Matrix.blockDiagonal' fun j : Fin n ↦ M j.succ) := by
      ext (a | ⟨i, a⟩) (b | ⟨j, b⟩)
      · simp [e, Matrix.blockDiagonal'_apply_eq]
      · simp [e, Matrix.blockDiagonal'_apply_ne _ _ _ (Fin.succ_ne_zero j).symm]
      · simp [e, Matrix.blockDiagonal'_apply_ne _ _ _ (Fin.succ_ne_zero i)]
      · by_cases hij : i = j
        · subst hij; simp [e, Matrix.blockDiagonal'_apply_eq]
        · simp [e, Matrix.blockDiagonal'_apply_ne _ _ _ hij,
            Matrix.blockDiagonal'_apply_ne _ _ _ (fun h ↦ hij (Fin.succ_injective _ h))]
    rw [← Matrix.det_reindex_self e (Matrix.blockDiagonal' M), Matrix.reindex_apply, hre,
      Matrix.det_fromBlocks_zero₁₂, det_blockDiagonal'_aux n (fun j ↦ M j.succ), Fin.prod_univ_succ]

private theorem charpoly_blockDiagonal' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (M : ∀ i, Matrix (m i) (m i) ℂ) :
    (Matrix.blockDiagonal' M).charpoly = ∏ i : ι, (M i).charpoly := by
  have hcm : (Matrix.blockDiagonal' M).charmatrix =
      Matrix.blockDiagonal' (fun i ↦ (M i).charmatrix) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    by_cases hij : i = j
    · subst hij
      simp [Matrix.charmatrix_apply, Matrix.blockDiagonal'_apply_eq, Matrix.diagonal_apply]
    · simp [Matrix.blockDiagonal'_apply_ne _ _ _ hij, hij]
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let esig : ((i : ι) × m i) ≃ ((j : Fin (Fintype.card ι)) × m (e.symm j)) :=
    { toFun := fun ⟨i, a⟩ ↦ ⟨e i, by simpa only [Equiv.symm_apply_apply] using a⟩
      invFun := fun ⟨j, a⟩ ↦ ⟨e.symm j, a⟩
      left_inv := fun ⟨i, a⟩ ↦ by
        refine Sigma.ext (Equiv.symm_apply_apply e i) ?_
        simp
      right_inv := fun ⟨j, a⟩ ↦ by
        refine Sigma.ext (Equiv.apply_symm_apply e j) ?_
        simp }
  have hre : (Matrix.blockDiagonal' (fun i ↦ (M i).charmatrix)).submatrix esig.symm esig.symm =
      Matrix.blockDiagonal' (fun j : Fin (Fintype.card ι) ↦ (M (e.symm j)).charmatrix) := by
    ext ⟨j₁, a₁⟩ ⟨j₂, a₂⟩
    by_cases h : j₁ = j₂
    · subst h; simp [esig, Matrix.blockDiagonal'_apply_eq]
    · simp [esig, Matrix.blockDiagonal'_apply_ne _ _ _ h,
        Matrix.blockDiagonal'_apply_ne _ _ _ (fun h' ↦ h (e.symm.injective h'))]
  rw [Matrix.charpoly, hcm, ← Matrix.det_reindex_self esig, Matrix.reindex_apply, hre,
    det_blockDiagonal'_aux (Fintype.card ι)]
  exact (Equiv.prod_comp e.symm fun i ↦ (M i).charpoly).trans rfl

private theorem rootMultiplicity_finsetProd {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial ℂ) (hf : ∀ i ∈ s, f i ≠ 0) (a : ℂ) :
    (∏ i ∈ s, f i).rootMultiplicity a = ∑ i ∈ s, (f i).rootMultiplicity a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    have hi : f i ≠ 0 := hf i (Finset.mem_insert_self i s)
    have hs : ∀ j ∈ s, f j ≠ 0 := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hprod : ∏ j ∈ s, f j ≠ 0 := Finset.prod_ne_zero_iff.mpr hs
    rw [Finset.prod_insert his, Finset.sum_insert his,
      Polynomial.rootMultiplicity_mul (mul_ne_zero hi hprod), ih hs]

/-- **Multi-block algebraic multiplicity at `1` for the rectangular mixed transfer operator:** if an
MPO tensor `O` maps `mpv (b x)` to `∑ w, M w • mpv (b w)` on all ring lengths `N ≥ 2`, `b y` is
unital with 1-dimensional fixed eigenspace, and all cross overlaps `mpvOverlap (b w) (b y) N`
(`w ≠ y`) vanish as `N → ∞`, then `Kraus.mixedMapLM (actTensor O (b x)) (b y)` has eigenvalue `1`
with algebraic multiplicity `M y`. -/
theorem mixedMapLM_actTensor_charpoly_rootMultiplicity_eq_multiBlock
    {d s χ : ℕ} [NeZero χ] {k : Fin s → ℕ} (hk : ∀ w, 0 < k w)
    (O : MPOTensor d χ) (b : ∀ w : Fin s, MPSTensor d (k w)) (M : Fin s → ℕ)
    (x y : Fin s)
    (hAct : ∀ N : ℕ, 2 ≤ N →
      MPOTensor.mpo O N *ᵥ (fun σ : Fin N → Fin d ↦ MPTensor.mpv (b x) σ) =
        ∑ w : Fin s, (M w : ℂ) • fun σ : Fin N → Fin d ↦ MPTensor.mpv (b w) σ)
    (hbU : Kraus.IsUnital (b y))
    (hbDim : Module.finrank ℂ (Module.End.eigenspace (Kraus.transferMap (b y)) 1) = 1)
    (hCross : ∀ w : Fin s, w ≠ y →
      Tendsto (fun N : ℕ ↦ mpvOverlap (b w) (b y) N) atTop (𝓝 0)) :
    (Kraus.mixedMapLM (MPOTensor.actTensor O (b x)) (b y)).charpoly.rootMultiplicity 1 = M y := by
  classical
  have : ∀ w, NeZero (k w) := fun w ↦ ⟨(hk w).ne'⟩
  let bA := Matrix.stdBasis ℂ (Fin (χ * k x)) (Fin (k y))
  let bW := fun w : Fin s ↦ Matrix.stdBasis ℂ (Fin (k w)) (Fin (k y))
  let A := LinearMap.toMatrixAlgEquiv bA (Kraus.mixedMapLM (actTensor O (b x)) (b y))
  let Bw := fun w : Fin s ↦ LinearMap.toMatrixAlgEquiv (bW w) (Kraus.mixedMapLM (b w) (b y))
  let B := Matrix.blockDiagonal' (fun q : (w : Fin s) × Fin (M w) ↦ Bw q.1)
  have hTrA : ∀ N : ℕ, Matrix.trace (A ^ N) = mpvOverlap (actTensor O (b x)) (b y) N := fun N ↦ by
    have hpow : A ^ N = LinearMap.toMatrix bA bA (Kraus.mixedMapLM (actTensor O (b x)) (b y) ^ N) :=
      (map_pow (LinearMap.toMatrixAlgEquiv bA) _ N).symm
    rw [hpow, ← LinearMap.trace_eq_matrix_trace ℂ bA]
    exact trace_mixedMapLM_rect_pow_eq_mpvOverlap (actTensor O (b x)) (b y) N
  have hTrBw : ∀ w (N : ℕ), Matrix.trace ((Bw w) ^ N) = mpvOverlap (b w) (b y) N := fun w N ↦ by
    have hpow : (Bw w) ^ N = LinearMap.toMatrix (bW w) (bW w) (Kraus.mixedMapLM (b w) (b y) ^ N) :=
      (map_pow (LinearMap.toMatrixAlgEquiv (bW w)) _ N).symm
    rw [hpow, ← LinearMap.trace_eq_matrix_trace ℂ (bW w)]
    exact trace_mixedMapLM_rect_pow_eq_mpvOverlap (b w) (b y) N
  have hTrEq : ∀ N : ℕ, 2 ≤ N → Matrix.trace (A ^ N) = Matrix.trace (B ^ N) := fun N hN ↦ by
    dsimp only [B]
    rw [hTrA N, ← Matrix.blockDiagonal'_pow, Matrix.trace_blockDiagonal', Fintype.sum_sigma]
    simp only [Pi.pow_apply, hTrBw, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mpvOverlap, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hσ := congrFun ((mpo_mulVec_mpv O (b x) N).symm.trans (hAct N hN)) σ
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hσ
    rw [hσ, Finset.sum_mul]
    exact Finset.sum_congr rfl fun w _ ↦ by ring
  have hMult :=
    TNLean.MPS.MixedTransferSpectrum.charpoly_rootMultiplicity_eq_of_forall_trace_pow_eq_ge_two
      A B hTrEq 1 one_ne_zero
  have hcharA : (Kraus.mixedMapLM (actTensor O (b x)) (b y)).charpoly = A.charpoly :=
    (LinearMap.charpoly_toMatrix _ bA).symm
  rw [hcharA, hMult, charpoly_blockDiagonal',
    rootMultiplicity_finsetProd Finset.univ _ (fun q _ ↦ (Bw q.1).charpoly_monic.ne_zero),
    Fintype.sum_sigma, Finset.sum_eq_single y]
  · have hsimp : (Bw y).charpoly.rootMultiplicity 1 = 1 := by
      have hcharY : (Bw y).charpoly = (Kraus.mixedMapLM (b y) (b y)).charpoly :=
        LinearMap.charpoly_toMatrix _ (bW y)
      rw [hcharY, Kraus.mixedMapLM_self]
      exact simple_fixedEigenvalue_of_unital_positive (Kraus.transferMap (b y))
        (Kraus.isPositiveMap_mapLM (b y)) (Kraus.map_one_of_isUnital (b y) hbU) hbDim
    simp [hsimp]
  · intro w _ hwy
    have hzero : (Bw w).charpoly.rootMultiplicity 1 = 0 := by
      by_contra hne
      have hroot : (1 : ℂ) ∈ (Bw w).charpoly.roots :=
        (Polynomial.mem_roots (Bw w).charpoly_monic.ne_zero).mpr
          ((Polynomial.rootMultiplicity_pos (Bw w).charpoly_monic.ne_zero).mp
            (Nat.pos_of_ne_zero hne))
      have hlt := forall_norm_lt_one_of_trace_pow_tendsto_zero (Bw w)
        ((hCross w hwy).congr fun N ↦ (hTrBw w N).symm) 1 hroot
      rw [norm_one] at hlt; exact lt_irrefl 1 hlt
    simp [hzero]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-! ### Ground-space multiplicity equality and phase locking -/

/-- The self-overlap of the periodic states of a unital normal tensor tends to one. -/
private theorem tendsto_inner_mpvState_self_of_isNormal_isUnital {d D : ℕ} [NeZero D]
    {A : MPSTensor d D} (hNorm : Kraus.IsNormal A) (hU : Kraus.IsUnital A) :
    Tendsto (fun N ↦ ⟪mpvState A N, mpvState A N⟫_ℂ) atTop (𝓝 1) := by
  have hLetter : ∃ i, A i ≠ 0 := by
    by_contra! h0; have h1 := Kraus.map_one_of_isUnital A hU
    simp only [Kraus.map_apply, h0, Matrix.zero_mul, Finset.sum_const_zero] at h1
    exact one_ne_zero h1.symm
  obtain ⟨Λ, r, hΛ, _, hEig⟩ := Kraus.exists_posDef_adjoint_eigenvector A
    (Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily _
      (isIrreducibleFamily_of_isNormal _ hNorm)) hLetter
  have hr : (r : ℂ) = 1 := mul_right_cancel₀ hΛ.trace_pos.ne' (by
    have htr := (Kraus.trace_mul_mapLM_adjoint A rfl Λ 1).symm
    have h1 : Kraus.mapLM A 1 = 1 := Kraus.map_one_of_isUnital _ hU
    rw [h1, hEig, Matrix.mul_one, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul] at htr
    simpa only [one_mul] using htr)
  have hTP : ∑ i, (Kraus.tpGauge A Λ i)ᴴ * Kraus.tpGauge A Λ i = 1 :=
    Kraus.tpGauge_isTP_of_map_conjTranspose_fixedPoint A Λ hΛ
      (by simpa only [hr, one_smul] using hEig)
  have hG := gaugeEquiv_tpGauge A Λ hΛ
  have hNT : IsNormalTensor A := IsNormalTensor.of_gaugeEquiv
    (isNormalTensor_of_isNormal_leftCanonical _ (isNormal_of_gaugeEquiv hNorm hG) hTP) hG
  exact hNT.selfOverlap_tendsto_one.congr fun N ↦ by
    simp only [mpvOverlap, PiLp.inner_apply, mpvState_apply, RCLike.inner_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Complex.star_def, mul_comm]

/-- A tensor unitarily equivalent to `A` up to a phase `ω` has periodic states equal to `ω ^ N`
times those of `A` at every positive length `N`. -/
private theorem mpvState_eq_pow_smul_of_unitary_phase {d E D : ℕ} (hdim : E = D)
    {C : MPSTensor d E} {A : MPSTensor d D} (ω : ℂ) (U : Matrix.unitaryGroup (Fin D) ℂ)
    (hRel : ∀ i, cast (congrArg (MPSTensor d) hdim) C i =
      ω • (U : Matrix _ _ ℂ) * A i * (U : Matrix _ _ ℂ)ᴴ) (N : ℕ) (hN : 1 ≤ N) :
    mpvState C N = ω ^ N • mpvState A N := by
  apply PiLp.ext; intro s₀
  have hcast : ∀ {n₁ n₂ : ℕ} (hd : n₁ = n₂) (T : MPSTensor d n₁),
      mpv (cast (congrArg (MPSTensor d) hd) T) s₀ = mpv T s₀ := by rintro _ _ rfl _; rfl
  rw [PiLp.smul_apply, mpvState_apply, mpvState_apply, ← hcast hdim C, mpv, coeff, mpv,
    coeff, smul_eq_mul]
  let Um : Matrix (Fin D) (Fin D) ℂ := U
  have hUHU : Umᴴ * Um = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  have heval : ∀ l : List (Fin d), l ≠ [] →
      Kraus.evalWord (cast (congrArg (MPSTensor d) hdim) C) l =
        ω ^ l.length • (Um * Kraus.evalWord A l * Umᴴ) := fun l hl ↦ by
    induction l with
    | nil => exact (hl rfl).elim
    | cons i tl ih =>
      rcases tl with _ | ⟨j, tl'⟩
      · simp [Kraus.evalWord_cons, Kraus.evalWord_nil, hRel i, Um]
      · rw [Kraus.evalWord_cons, ih (List.cons_ne_nil j tl'), hRel i, Kraus.evalWord_cons]
        conv_rhs => rw [Kraus.evalWord_cons, Kraus.evalWord_cons]
        simp only [List.length_cons, pow_succ', Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Matrix.mul_assoc, ← Matrix.mul_assoc Umᴴ Um, hUHU, Matrix.one_mul, Um]
        congr 1; ring
  rw [heval (List.ofFn s₀) (by rw [Ne, List.ofFn_eq_nil_iff]; omega), List.length_ofFn,
    Matrix.trace_smul, Matrix.trace_mul_cycle, hUHU, Matrix.one_mul, smul_eq_mul]

/-- If `(ω₁ / ω₂) ^ N * m - m'` tends to zero for unit-modulus `ω₁, ω₂` and natural numbers
`m, m'`, then `m' = m`, and `ω₁ = ω₂` whenever `0 < m`. -/
private theorem eq_and_phase_eq_of_tendsto_pow_mul_sub {ω₁ ω₂ : ℂ} (h₁ : ‖ω₁‖ = 1)
    (h₂ : ‖ω₂‖ = 1) {m m' : ℕ}
    (hDivZero : Tendsto (fun N : ℕ ↦ (ω₁ / ω₂) ^ N * (m : ℂ) - (m' : ℂ)) atTop (𝓝 0)) :
    m' = m ∧ (0 < m → ω₁ = ω₂) := by
  have hω₂_ne : ω₂ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at h₂; exact zero_ne_one h₂
  have hNormEq : (m : ℝ) = (m' : ℝ) := by
    have hlim : Tendsto (fun N : ℕ ↦ (ω₁ / ω₂) ^ N * (m : ℂ)) atTop (𝓝 (m' : ℂ)) := by
      simpa only [zero_add, sub_add_cancel] using
        hDivZero.add (tendsto_const_nhds (x := (m' : ℂ)))
    have hnorm : Tendsto (fun N : ℕ ↦ ‖(ω₁ / ω₂) ^ N * (m : ℂ)‖) atTop (𝓝 (m' : ℝ)) := by
      simpa only [Complex.norm_natCast] using hlim.norm
    have hconst : ∀ N : ℕ, ‖(ω₁ / ω₂) ^ N * (m : ℂ)‖ = (m : ℝ) := fun N ↦ by
      rw [norm_mul, norm_pow, norm_div, h₁, h₂, div_one, one_pow, one_mul, Complex.norm_natCast]
    exact tendsto_nhds_unique (tendsto_const_nhds.congr fun N ↦ (hconst N).symm) hnorm
  have hMeq : m' = m := by exact_mod_cast hNormEq.symm
  refine ⟨hMeq, fun hpos ↦ ?_⟩
  have hMne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hPow1 : Tendsto (fun N : ℕ ↦ (ω₁ / ω₂) ^ N) atTop (𝓝 1) := by
    have h1 := (hDivZero.add (tendsto_const_nhds (x := (m' : ℂ)))).div_const (m : ℂ)
    rw [zero_add, hMeq, div_self hMne] at h1
    exact h1.congr fun N ↦ by rw [sub_add_cancel, mul_div_cancel_right₀ _ hMne]
  have hShift := hPow1.comp (tendsto_add_atTop_nat 1)
  have hMul := hPow1.const_mul (ω₁ / ω₂)
  rw [mul_one] at hMul
  have hRatio : ω₁ / ω₂ = 1 :=
    tendsto_nhds_unique hMul
      (hShift.congr fun N ↦ by dsimp only [Function.comp_def]; rw [pow_succ'])
  exact (div_eq_one_iff_eq hω₂_ne).mp hRatio

/-- **Multiplicity equality and phase locking at a ground-space limit:** if unital normal blocks
`A₀` are pairwise non-gauge-phase-equivalent and support an MPO action with multiplicities `M₀`,
and limit tensors `b x` lie in the ground space of `A₀` for all `N ≥ 2` with MPO action
multiplicities `M'`, vanishing transient corners, and support compressions `C x` unitarily matching
`A₀ (σ x)` up to unit-modulus phases `ω x` along `σ : Equiv.Perm (Fin s)`, then
`M' = permuteMultiplicity σ M₀` and `ω x = ω u` whenever `0 < M₀ a (σ x) (σ u)`. -/
theorem multiplicity_eq_and_phase_locked_of_groundSpace_limit {d r s : ℕ} {χ : Fin r → ℕ}
    {D₀ k E : Fin s → ℕ} (hD₀ : ∀ y, 0 < D₀ y)
    {O : ∀ a : Fin r, MPOTensor d (χ a)}
    {A₀ : ∀ y : Fin s, MPSTensor d (D₀ y)}
    (hA₀Norm : ∀ y, Kraus.IsNormal (A₀ y)) (hA₀U : ∀ y, Kraus.IsUnital (A₀ y))
    (hA₀Sep : BlocksNotGaugePhaseEquiv A₀)
    {M₀ : Fin r → Fin s → Fin s → ℕ}
    (hActA₀ : ∀ a y (N : ℕ), 2 ≤ N →
      mpo (O a) N *ᵥ (fun σ : Fin N → Fin d ↦ mpv (A₀ y) σ) =
        ∑ z : Fin s, (M₀ a y z : ℂ) • fun σ : Fin N → Fin d ↦ mpv (A₀ z) σ)
    {b : ∀ x : Fin s, MPSTensor d (k x)}
    (hbGS : ∀ x (N : ℕ), 2 ≤ N → mpvState (b x) N ∈ (blockPeriodicMpvMapES A₀ N).range)
    {M' : Fin r → Fin s → Fin s → ℕ}
    (hActb : ∀ a x (N : ℕ), 2 ≤ N →
      mpo (O a) N *ᵥ (fun σ : Fin N → Fin d ↦ mpv (b x) σ) =
        ∑ u : Fin s, (M' a x u : ℂ) • fun σ : Fin N → Fin d ↦ mpv (b u) σ)
    {C : ∀ x : Fin s, MPSTensor d (E x)}
    (hbSplit : ∀ x, Tendsto (fun N ↦ ‖mpvState (b x) N - mpvState (C x) N‖) atTop (𝓝 0))
    (σ : Equiv.Perm (Fin s)) (hdim : ∀ x, E x = D₀ (σ x))
    (ω : Fin s → ℂ) (U : ∀ x, Matrix.unitaryGroup (Fin (D₀ (σ x))) ℂ)
    (hω : ∀ x, ‖ω x‖ = 1)
    (hRel : ∀ x i, cast (congrArg (MPSTensor d) (hdim x)) (C x) i =
      ω x • (U x : Matrix _ _ ℂ) * A₀ (σ x) i * (U x : Matrix _ _ ℂ)ᴴ) :
    M' = permuteMultiplicity σ M₀ ∧
      ∀ a x u, 0 < M₀ a (σ x) (σ u) → ω x = ω u := by
  classical
  have : ∀ y, NeZero (D₀ y) := fun y ↦ ⟨(hD₀ y).ne'⟩
  have hA₀Self : ∀ y, Tendsto (fun N ↦ ⟪mpvState (A₀ y) N, mpvState (A₀ y) N⟫_ℂ) atTop (𝓝 1) :=
    fun y ↦ tendsto_inner_mpvState_self_of_isNormal_isUnital (hA₀Norm y) (hA₀U y)
  have hA₀Cross : ∀ y z : Fin s, y ≠ z →
      Tendsto (fun N ↦ ⟪mpvState (A₀ y) N, mpvState (A₀ z) N⟫_ℂ) atTop (𝓝 0) := fun y z hyz ↦ by
    have hRad := mixedMapSpectralRadius_lt_one_of_not_gaugePhase_unital (hA₀Norm y) (hA₀U y)
      (hA₀Norm z) (hA₀U z) fun hd ↦ hA₀Sep y z hyz hd
    have hOv := mpvOverlap_tendsto_zero_of_mixedTransferSpectralRadius_lt_one (A₀ z) (A₀ y)
      (by simpa only [Kraus.mixedTransferSpectralRadius, Kraus.mixedMapSpectralRadius] using hRad)
    exact hOv.congr fun N ↦ by
      simp only [mpvOverlap, PiLp.inner_apply, mpvState_apply, RCLike.inner_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Complex.star_def, mul_comm]
  have hA₀NormLim : ∀ y, Tendsto (fun N ↦ ‖mpvState (A₀ y) N‖) atTop (𝓝 1) := fun y ↦ by
    have hsqrt : Tendsto (fun N ↦ Real.sqrt (⟪mpvState (A₀ y) N, mpvState (A₀ y) N⟫_ℂ).re)
        atTop (𝓝 1) := by
      simpa only [Function.comp_def, Complex.one_re, Real.sqrt_one] using
        (Real.continuous_sqrt.comp Complex.continuous_re).continuousAt.tendsto.comp (hA₀Self y)
    exact hsqrt.congr fun N ↦ by
      rw [inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow, Real.sqrt_sq (norm_nonneg _)]
  have hCmpv : ∀ x (N : ℕ), 1 ≤ N → mpvState (C x) N = (ω x) ^ N • mpvState (A₀ (σ x)) N :=
    fun x ↦ mpvState_eq_pow_smul_of_unitary_phase (hdim x) (ω x) (U x) (hRel x)
  let GA : ℕ → Matrix (Fin s) (Fin s) ℂ :=
    fun N y z ↦ ⟪mpvState (A₀ y) N, mpvState (A₀ z) N⟫_ℂ
  have hGA_tend : Tendsto GA atTop (𝓝 1) :=
    tendsto_pi_nhds.mpr fun y ↦ tendsto_pi_nhds.mpr fun z ↦ by
    by_cases hyz : y = z
    · subst hyz; simpa only [Matrix.one_apply_eq] using hA₀Self y
    · simp only [Matrix.one_apply_ne hyz]; exact hA₀Cross y z hyz
  have hGA_det : Tendsto (fun N ↦ (GA N).det) atTop (𝓝 1) := by
    simpa only [Function.comp_def, id_eq, Matrix.det_one] using
      continuous_id.matrix_det.continuousAt.tendsto.comp hGA_tend
  have hGA_inv : Tendsto (fun N ↦ (GA N)⁻¹) atTop (𝓝 1) := by
    simpa only [Matrix.inv_def, Ring.inverse_eq_inv', Function.comp_def, id_eq, inv_one,
      Matrix.adjugate_one, one_smul] using
      (hGA_det.inv₀ one_ne_zero).smul
        (continuous_id.matrix_adjugate.continuousAt.tendsto.comp hGA_tend)
  -- Expansion coefficients `d N x y` in `mpvState (b x) N = ∑ y, d N x y • mpvState (A₀ y) N`.
  let dC : ℕ → Fin s → Fin s → ℂ := fun N x y ↦
    ((GA N)⁻¹ *ᵥ fun z ↦ ⟪mpvState (A₀ z) N, mpvState (b x) N⟫_ℂ) y
  have hdDiff : ∀ x y : Fin s,
      Tendsto (fun N ↦ dC N x y - if y = σ x then (ω x) ^ N else 0) atTop (𝓝 0) := fun x y ↦ by
    have hrem : ∀ z, Tendsto (fun N ↦ ⟪mpvState (A₀ z) N, mpvState (b x) N - mpvState (C x) N⟫_ℂ)
        atTop (𝓝 0) := fun z ↦
      squeeze_zero_norm (fun N ↦ norm_inner_le_norm (𝕜 := ℂ) _ _)
        (by simpa only [mul_zero] using (hA₀NormLim z).mul (hbSplit x))
    have h0 : Tendsto (fun N ↦ ((GA N)⁻¹ *ᵥ
        fun z ↦ ⟪mpvState (A₀ z) N, mpvState (b x) N - mpvState (C x) N⟫_ℂ) y) atTop (𝓝 0) := by
      simp only [Matrix.mulVec, dotProduct]
      simpa only [mul_zero, Finset.sum_const_zero] using tendsto_finsetSum Finset.univ fun z _ ↦
        (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hGA_inv y) z).mul (hrem z)
    refine h0.congr' ((eventually_ge_atTop 1).and (hGA_det.eventually_ne one_ne_zero) |>.mono
      fun N ⟨hN, hdet⟩ ↦ ?_)
    have hcol : (GA N)⁻¹ *ᵥ (fun z ↦ ⟪mpvState (A₀ z) N, mpvState (C x) N⟫_ℂ) =
        fun z ↦ if z = σ x then (ω x) ^ N else 0 := by
      have hGcol : GA N *ᵥ (fun z ↦ if z = σ x then (ω x) ^ N else 0) =
          fun z ↦ ⟪mpvState (A₀ z) N, mpvState (C x) N⟫_ℂ := by
        funext z
        simp only [Matrix.mulVec, dotProduct, GA, mul_ite, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, hCmpv x N hN, inner_smul_right]
        rw [mul_comm]
      rw [← hGcol, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
        Matrix.one_mulVec]
    have hlin : (GA N)⁻¹ *ᵥ (fun z ↦ ⟪mpvState (A₀ z) N, mpvState (b x) N - mpvState (C x) N⟫_ℂ) =
        (GA N)⁻¹ *ᵥ (fun z ↦ ⟪mpvState (A₀ z) N, mpvState (b x) N⟫_ℂ) -
        (GA N)⁻¹ *ᵥ (fun z ↦ ⟪mpvState (A₀ z) N, mpvState (C x) N⟫_ℂ) := by
      rw [← Matrix.mulVec_sub]; congr 1; funext z; exact inner_sub_right _ _ _
    rw [hlin, Pi.sub_apply, hcol]
  have hRelN : ∀ (a : Fin r) (x u : Fin s), ∀ᶠ N in atTop,
      ∑ w : Fin s, dC N x w * (M₀ a w (σ u) : ℂ) =
        ∑ w : Fin s, (M' a x w : ℂ) * dC N w (σ u) := fun a x u ↦ by
    filter_upwards [eventually_ge_atTop 2, hGA_det.eventually_ne one_ne_zero] with N hN hdet
    have hExp : ∀ x', mpvState (b x') N = ∑ y : Fin s, dC N x' y • mpvState (A₀ y) N := fun x' ↦ by
      obtain ⟨c, hc⟩ := hbGS x' N hN
      have hbeq : mpvState (b x') N = ∑ y : Fin s, c y • mpvState (A₀ y) N := by
        rw [← hc]; apply PiLp.ext; intro s₀; change (blockPeriodicMpvMapES A₀ N c) s₀ = _
        rw [blockPeriodicMpvMapES_apply]; simp [mpvState_apply]
      have hGc : GA N *ᵥ WithLp.ofLp c = fun z ↦ ⟪mpvState (A₀ z) N, mpvState (b x') N⟫_ℂ := by
        funext z; simp only [Matrix.mulVec, dotProduct, GA, hbeq, inner_sum, inner_smul_right]
        exact Finset.sum_congr rfl fun y _ ↦ mul_comm _ _
      have hceq : WithLp.ofLp c = dC N x' := by
        dsimp only [dC]; rw [← hGc, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
      simpa only [← hceq] using hbeq
    have hEqVec : ∑ z : Fin s, (∑ w : Fin s, dC N x w * (M₀ a w z : ℂ)) • mpvState (A₀ z) N =
        ∑ z : Fin s, (∑ w : Fin s, (M' a x w : ℂ) * dC N w z) • mpvState (A₀ z) N := by
      apply PiLp.ext; intro s₀
      have hL : (mpo (O a) N *ᵥ fun t ↦ mpv (b x) t) s₀ =
          (∑ z : Fin s, (∑ w : Fin s, dC N x w * (M₀ a w z : ℂ)) • mpvState (A₀ z) N) s₀ := by
        have hbx : (fun t : Fin N → Fin d ↦ mpv (b x) t) =
            ∑ w : Fin s, dC N x w • fun t : Fin N → Fin d ↦ mpv (A₀ w) t := by
          funext t
          simpa only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
            mpvState_apply] using congrArg (fun v : EuclideanSpace ℂ _ ↦ v t) (hExp x)
        rw [hbx, Matrix.mulVec_sum]
        simp only [Matrix.mulVec_smul, hActA₀ a _ N hN, Finset.sum_apply, Pi.smul_apply,
          Finset.smul_sum, smul_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, mpvState_apply,
          smul_eq_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun z _ ↦ by rw [Finset.sum_mul]
      have hR : (mpo (O a) N *ᵥ fun t ↦ mpv (b x) t) s₀ =
          (∑ z : Fin s, (∑ w : Fin s, (M' a x w : ℂ) * dC N w z) • mpvState (A₀ z) N) s₀ := by
        rw [hActb a x N hN]
        have h1 : ∀ w : Fin s, mpv (b w) s₀ = ∑ z : Fin s, dC N w z * mpv (A₀ z) s₀ := fun w ↦ by
          simpa only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
            mpvState_apply, smul_eq_mul] using congrArg (fun v : EuclideanSpace ℂ _ ↦ v s₀) (hExp w)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum, WithLp.ofLp_smul,
          mpvState_apply]
        simp_rw [h1, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun z _ ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun w _ ↦ by ring
      exact hL.symm.trans hR
    have hGeq : GA N *ᵥ (fun z ↦ ∑ w, dC N x w * (M₀ a w z : ℂ)) =
        GA N *ᵥ (fun z ↦ ∑ w, (M' a x w : ℂ) * dC N w z) := by
      funext y
      have h1 := congrArg (fun v ↦ ⟪mpvState (A₀ y) N, v⟫_ℂ) hEqVec
      simp only [inner_sum, inner_smul_right, Matrix.mulVec, dotProduct, GA] at h1 ⊢
      simpa only [mul_comm] using h1
    have hVecEq := congrArg ((GA N)⁻¹ *ᵥ ·) hGeq
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec,
      Matrix.one_mulVec] at hVecEq
    exact congrFun hVecEq (σ u)
  -- Divide by `(ω u) ^ N` (unit modulus) to extract both `M' a x u = M₀ a (σ x) (σ u)` and lock.
  have hStep : ∀ (a : Fin r) (x u : Fin s),
      M' a x u = M₀ a (σ x) (σ u) ∧ (0 < M₀ a (σ x) (σ u) → ω x = ω u) := fun a x u ↦ by
    have hωu_ne : ω u ≠ 0 := fun h0 ↦ by
      have h1 := hω u; rw [h0, norm_zero] at h1; exact zero_ne_one h1
    have hDivZero : Tendsto (fun N : ℕ ↦
        ((ω x / ω u) ^ N * (M₀ a (σ x) (σ u) : ℂ) - (M' a x u : ℂ))) atTop (𝓝 0) := by
      have hL : Tendsto (fun N : ℕ ↦
          ∑ w : Fin s, (dC N x w - if w = σ x then (ω x) ^ N else 0) * (M₀ a w (σ u) : ℂ))
          atTop (𝓝 0) := by
        simpa only [zero_mul, Finset.sum_const_zero] using
          tendsto_finsetSum Finset.univ fun w _ ↦ (hdDiff x w).mul tendsto_const_nhds
      have hR : Tendsto (fun N : ℕ ↦
          ∑ w : Fin s, (M' a x w : ℂ) * (dC N w (σ u) - if σ u = σ w then (ω w) ^ N else 0))
          atTop (𝓝 0) := by
        simpa only [mul_zero, Finset.sum_const_zero] using
          tendsto_finsetSum Finset.univ fun w _ ↦ tendsto_const_nhds.mul (hdDiff w (σ u))
      have hDiff0 : Tendsto (fun N : ℕ ↦
          (ω x) ^ N * (M₀ a (σ x) (σ u) : ℂ) - (M' a x u : ℂ) * (ω u) ^ N) atTop (𝓝 0) := by
        have hsub0 : Tendsto (fun N : ℕ ↦
            (∑ w : Fin s, (M' a x w : ℂ) * (dC N w (σ u) - if σ u = σ w then (ω w) ^ N else 0)) -
            (∑ w : Fin s, (dC N x w - if w = σ x then (ω x) ^ N else 0) * (M₀ a w (σ u) : ℂ)))
            atTop (𝓝 0) := by simpa only [sub_self] using hR.sub hL
        refine hsub0.congr' ((hRelN a x u).mono fun N hN ↦ ?_)
        have hsumL : ∑ w : Fin s, (dC N x w - if w = σ x then (ω x) ^ N else 0) *
              (M₀ a w (σ u) : ℂ) =
            (∑ w, dC N x w * (M₀ a w (σ u) : ℂ)) - (ω x) ^ N * (M₀ a (σ x) (σ u) : ℂ) := by
          simp [sub_mul, Finset.sum_sub_distrib]
        have hsumR : ∑ w : Fin s, (M' a x w : ℂ) *
              (dC N w (σ u) - if σ u = σ w then (ω w) ^ N else 0) =
            (∑ w, (M' a x w : ℂ) * dC N w (σ u)) - (M' a x u : ℂ) * (ω u) ^ N := by
          simp [mul_sub, Finset.sum_sub_distrib, σ.injective.eq_iff]
        rw [hsumR, hsumL, hN]; ring
      have hDiff0n : Tendsto (fun N : ℕ ↦
          ‖(ω x) ^ N * (M₀ a (σ x) (σ u) : ℂ) - (M' a x u : ℂ) * (ω u) ^ N‖) atTop (𝓝 0) := by
        simpa only [norm_zero] using hDiff0.norm
      refine squeeze_zero_norm (fun N ↦ ?_) hDiff0n
      have h1 : (ω x / ω u) ^ N * (M₀ a (σ x) (σ u) : ℂ) - (M' a x u : ℂ) =
          ((ω x) ^ N * (M₀ a (σ x) (σ u) : ℂ) - (M' a x u : ℂ) * (ω u) ^ N) / (ω u) ^ N := by
        rw [div_pow]; field_simp [pow_ne_zero N hωu_ne]
      rw [h1, norm_div, norm_pow, hω u, one_pow, div_one]
    exact eq_and_phase_eq_of_tendsto_pow_mul_sub (hω x) (hω u) hDivZero
  exact ⟨funext fun a ↦ funext fun x ↦ funext fun u ↦ (hStep a x u).1,
    fun a x u hpos ↦ (hStep a x u).2 hpos⟩

/-! ### Unitary transport of exact biorthogonal action maps along phase-locked block matchings -/

/-- **Phase-locked unitary transport of exact multi-block action maps:** if `C x` matches
`A₀ (σ x)` unitarily via `(U x, ω x)` with bond dimensions `E x = D₀ (σ x)` and locked phases
(`ω x = ω y` whenever `0 < M₀ a (σ x) (σ y)`), then transporting `(VA₀, WA₀)` by `U` yields exact
biorthogonal action maps `(VC, WC)` on `C` with multiplicity `permuteMultiplicity σ M₀` whose
`actionLMatrix` equals `permuteMultiBlockLSymbols σ (actionLMatrix WF VA₀ WA₀)`. -/
theorem exists_exact_action_lMatrix_eq_permute_of_unitary_phase_locked
    {d r s : ℕ} {χ : Fin r → ℕ} {D₀ E : Fin s → ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {M₀ : Fin r → Fin s → Fin s → ℕ}
    {O : ∀ a : Fin r, MPOTensor d (χ a)}
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    {A₀ : ∀ y : Fin s, MPSTensor d (D₀ y)}
    {VA₀ : ∀ a y z, Fin (M₀ a y z) → Matrix (Fin (D₀ z)) (Fin (χ a * D₀ y)) ℂ}
    {WA₀ : ∀ a y z, Fin (M₀ a y z) → Matrix (Fin (χ a * D₀ y)) (Fin (D₀ z)) ℂ}
    (hActA₀ : ∀ a y, IsBiorthogonalDecomposition (actTensor (O a) (A₀ y))
      (fun q : (z : Fin s) × Fin (M₀ a y z) ↦ A₀ q.1)
      (fun q ↦ VA₀ a y q.1 q.2) (fun q ↦ WA₀ a y q.1 q.2))
    {C : ∀ x : Fin s, MPSTensor d (E x)}
    (σ : Equiv.Perm (Fin s)) (hdim : ∀ x, E x = D₀ (σ x))
    (ω : Fin s → ℂ) (U : ∀ x, Matrix.unitaryGroup (Fin (D₀ (σ x))) ℂ)
    (hRel : ∀ x i, cast (congrArg (MPSTensor d) (hdim x)) (C x) i =
      ω x • (U x : Matrix _ _ ℂ) * A₀ (σ x) i * (U x : Matrix _ _ ℂ)ᴴ)
    (hPhaseLock : ∀ a x y, 0 < M₀ a (σ x) (σ y) → ω x = ω y) :
    ∃ (VC : ∀ a x y, Fin (permuteMultiplicity σ M₀ a x y) →
        Matrix (Fin (E y)) (Fin (χ a * E x)) ℂ)
      (WC : ∀ a x y, Fin (permuteMultiplicity σ M₀ a x y) →
        Matrix (Fin (χ a * E x)) (Fin (E y)) ℂ),
      (∀ a x, IsBiorthogonalDecomposition (actTensor (O a) (C x))
        (fun q : (y : Fin s) × Fin (permuteMultiplicity σ M₀ a x y) ↦ C q.1)
        (fun q ↦ VC a x q.1 q.2) (fun q ↦ WC a x q.1 q.2)) ∧
      actionLMatrix WF VC WC = permuteMultiBlockLSymbols σ (actionLMatrix WF VA₀ WA₀) := by
  have haux : ∀ {E' : Fin s → ℕ} (heq : E' = fun x ↦ D₀ (σ x))
      (C' : ∀ x : Fin s, MPSTensor d (E' x))
      (hRel' : ∀ x i, cast (congrArg (MPSTensor d) (congrFun heq x)) (C' x) i =
        ω x • (U x : Matrix _ _ ℂ) * A₀ (σ x) i * (U x : Matrix _ _ ℂ)ᴴ),
      ∃ (VC : ∀ a x y, Fin (permuteMultiplicity σ M₀ a x y) →
          Matrix (Fin (E' y)) (Fin (χ a * E' x)) ℂ)
        (WC : ∀ a x y, Fin (permuteMultiplicity σ M₀ a x y) →
          Matrix (Fin (χ a * E' x)) (Fin (E' y)) ℂ),
        (∀ a x, IsBiorthogonalDecomposition (actTensor (O a) (C' x))
          (fun q : (y : Fin s) × Fin (permuteMultiplicity σ M₀ a x y) ↦ C' q.1)
          (fun q ↦ VC a x q.1 q.2) (fun q ↦ WC a x q.1 q.2)) ∧
        actionLMatrix WF VC WC = permuteMultiBlockLSymbols σ (actionLMatrix WF VA₀ WA₀) := by
    rintro _ rfl C' hRel'
    let Um : ∀ x, Matrix (Fin (D₀ (σ x))) (Fin (D₀ (σ x))) ℂ := fun x ↦ U x
    have hUHU : ∀ x, (Um x)ᴴ * Um x = 1 := fun x ↦ Matrix.mem_unitaryGroup_iff'.mp (U x).property
    have hUUH : ∀ x, Um x * (Um x)ᴴ = 1 := fun x ↦ Matrix.mem_unitaryGroup_iff.mp (U x).property
    let VC : ∀ a x y, Fin (permuteMultiplicity σ M₀ a x y) →
        Matrix (Fin (D₀ (σ y))) (Fin (χ a * D₀ (σ x))) ℂ :=
      fun a x y μ ↦ Um y * VA₀ a (σ x) (σ y) μ * idKron (χ a) (Um x)ᴴ
    let WC : ∀ a x y, Fin (permuteMultiplicity σ M₀ a x y) →
        Matrix (Fin (χ a * D₀ (σ x))) (Fin (D₀ (σ y))) ℂ :=
      fun a x y μ ↦ idKron (χ a) (Um x) * WA₀ a (σ x) (σ y) μ * (Um y)ᴴ
    have hActConj : ∀ a x i, actTensor (O a) (C' x) i =
        ω x • (idKron (χ a) (Um x) * actTensor (O a) (A₀ (σ x)) i * idKron (χ a) (Um x)ᴴ) := by
      intro a x i
      have hrel_i : ∀ j, C' x j = ω x • (Um x * A₀ (σ x) j * (Um x)ᴴ) := fun j ↦ by
        simpa only [cast_eq, Um, Matrix.smul_mul] using hRel' x j
      rw [actTensor_apply, actTensor_apply, idKron_mul_submatrix_sum, submatrix_sum_mul_idKron]
      simp_rw [hrel_i, Matrix.kronecker_smul, ← Finset.smul_sum]; rfl
    refine ⟨VC, WC, fun a x ↦ ?_, ?_⟩
    · refine ⟨fun ⟨y, μ⟩ ↦ ?_, fun ⟨y₁, μ₁⟩ ⟨y₂, μ₂⟩ hne ↦ ?_, fun i ↦ ?_⟩
      · simp only [VC, WC, Matrix.mul_assoc, ← Matrix.mul_assoc (idKron (χ a) (Um x)ᴴ), idKron_mul,
          hUHU x, idKron_one, Matrix.one_mul, ← Matrix.mul_assoc (VA₀ a (σ x) (σ y) μ),
          (hActA₀ a (σ x)).retract ⟨σ y, μ⟩, hUUH y]
      · have hne' : (⟨σ y₁, μ₁⟩ : (z : Fin s) × Fin (M₀ a (σ x) z)) ≠ ⟨σ y₂, μ₂⟩ := by
          intro heq; apply hne
          have hy : y₁ = y₂ := σ.injective (Sigma.mk.inj_iff.mp heq).1; subst hy
          have hμ : μ₁ = μ₂ := eq_of_heq (Sigma.mk.inj_iff.mp heq).2; subst hμ; rfl
        simp only [VC, WC, Matrix.mul_assoc, ← Matrix.mul_assoc (idKron (χ a) (Um x)ᴴ), idKron_mul,
          hUHU x, idKron_one, Matrix.one_mul, ← Matrix.mul_assoc (VA₀ a (σ x) (σ y₁) μ₁),
          (hActA₀ a (σ x)).orthogonal ⟨σ y₁, μ₁⟩ ⟨σ y₂, μ₂⟩ hne', Matrix.mul_zero, Matrix.zero_mul]
      · rw [hActConj a x i, (hActA₀ a (σ x)).letter i, Fintype.sum_sigma, Fintype.sum_sigma,
          ← Equiv.sum_comp σ, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        have hωxy : ω x = ω y := hPhaseLock a x y (Fin.pos μ)
        have hCy : C' y i = ω x • (Um y * A₀ (σ y) i * (Um y)ᴴ) := by
          rw [hωxy]; simpa only [cast_eq, Um, Matrix.smul_mul] using hRel' y i
        simp only [WC, VC, hCy, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
          ← Matrix.mul_assoc (Um y)ᴴ (Um y), hUHU y, Matrix.one_mul]
    · funext a b x y ⟨z, i, j⟩ ⟨c, k, μ⟩
      simp only [actionLMatrix, permuteMultiBlockLSymbols, sequentialActionAnalysis,
        fusionThenActionSynthesis, sequentialActionPathEquiv, fusionActionPathEquiv,
        Equiv.coe_fn_mk, VC, WC]
      have hmid : (Um y * VA₀ a (σ z) (σ y) i * idKron (χ a) (Um z)ᴴ) *
            idKron (χ a) (Um z * VA₀ b (σ x) (σ z) j * idKron (χ b) (Um x)ᴴ) *
            mulTensorAssocInvMatrix (χ a) (χ b) (D₀ (σ x)) *
            (kronId (WF a b c μ) (D₀ (σ x)) *
              (idKron (χ c) (Um x) * WA₀ c (σ x) (σ y) k * (Um y)ᴴ)) =
          Um y * (VA₀ a (σ z) (σ y) i * idKron (χ a) (VA₀ b (σ x) (σ z) j) *
            mulTensorAssocInvMatrix (χ a) (χ b) (D₀ (σ x)) *
            (kronId (WF a b c μ) (D₀ (σ x)) * WA₀ c (σ x) (σ y) k)) * (Um y)ᴴ := by
        have hassoc : idKron (χ a) (idKron (χ b) (Um x)ᴴ) *
              mulTensorAssocInvMatrix (χ a) (χ b) (D₀ (σ x)) *
              kronId (WF a b c μ) (D₀ (σ x)) * idKron (χ c) (Um x) =
            mulTensorAssocInvMatrix (χ a) (χ b) (D₀ (σ x)) * kronId (WF a b c μ) (D₀ (σ x)) := by
          calc idKron (χ a) (idKron (χ b) (Um x)ᴴ) *
                mulTensorAssocInvMatrix (χ a) (χ b) (D₀ (σ x)) *
                kronId (WF a b c μ) (D₀ (σ x)) * idKron (χ c) (Um x)
              = mulTensorAssocInvMatrix (χ a) (χ b) (D₀ (σ x)) *
                  (idKron (χ a * χ b) (Um x)ᴴ * kronId (WF a b c μ) (D₀ (σ x))) *
                  idKron (χ c) (Um x) := by
                rw [← assocInv_mul_idKron (χ a) (χ b) (Um x)ᴴ]; simp only [Matrix.mul_assoc]
            _ = mulTensorAssocInvMatrix (χ a) (χ b) (D₀ (σ x)) *
                  kronId (WF a b c μ) (D₀ (σ x)) *
                  (idKron (χ c) (Um x)ᴴ * idKron (χ c) (Um x)) := by
                rw [← kronId_mul_idKron (WF a b c μ) (Um x)ᴴ]; simp only [Matrix.mul_assoc]
            _ = mulTensorAssocInvMatrix (χ a) (χ b) (D₀ (σ x)) *
                  kronId (WF a b c μ) (D₀ (σ x)) := by
                rw [idKron_mul, hUHU x, idKron_one, Matrix.mul_one]
        have hMidZ : idKron (χ a) (Um z)ᴴ *
              idKron (χ a) (Um z * VA₀ b (σ x) (σ z) j * idKron (χ b) (Um x)ᴴ) =
            idKron (χ a) (VA₀ b (σ x) (σ z) j) * idKron (χ a) (idKron (χ b) (Um x)ᴴ) := by
          rw [idKron_mul, ← Matrix.mul_assoc (Um z)ᴴ, ← Matrix.mul_assoc (Um z)ᴴ (Um z), hUHU z,
            Matrix.one_mul, ← idKron_mul]
        calc (Um y * VA₀ a (σ z) (σ y) i * idKron (χ a) (Um z)ᴴ) *
              idKron (χ a) (Um z * VA₀ b (σ x) (σ z) j * idKron (χ b) (Um x)ᴴ) *
              mulTensorAssocInvMatrix (χ a) (χ b) (D₀ (σ x)) *
              (kronId (WF a b c μ) (D₀ (σ x)) *
                (idKron (χ c) (Um x) * WA₀ c (σ x) (σ y) k * (Um y)ᴴ))
            = Um y * VA₀ a (σ z) (σ y) i *
                (idKron (χ a) (Um z)ᴴ *
                  idKron (χ a) (Um z * VA₀ b (σ x) (σ z) j * idKron (χ b) (Um x)ᴴ)) *
                mulTensorAssocInvMatrix (χ a) (χ b) (D₀ (σ x)) *
                (kronId (WF a b c μ) (D₀ (σ x)) *
                  (idKron (χ c) (Um x) * WA₀ c (σ x) (σ y) k * (Um y)ᴴ)) := by
              simp only [Matrix.mul_assoc]
          _ = Um y * (VA₀ a (σ z) (σ y) i * idKron (χ a) (VA₀ b (σ x) (σ z) j) *
                (idKron (χ a) (idKron (χ b) (Um x)ᴴ) *
                  mulTensorAssocInvMatrix (χ a) (χ b) (D₀ (σ x)) *
                  kronId (WF a b c μ) (D₀ (σ x)) * idKron (χ c) (Um x)) *
                WA₀ c (σ x) (σ y) k) * (Um y)ᴴ := by rw [hMidZ]; simp only [Matrix.mul_assoc]
          _ = Um y * (VA₀ a (σ z) (σ y) i * idKron (χ a) (VA₀ b (σ x) (σ z) j) *
                mulTensorAssocInvMatrix (χ a) (χ b) (D₀ (σ x)) *
                (kronId (WF a b c μ) (D₀ (σ x)) * WA₀ c (σ x) (σ y) k)) * (Um y)ᴴ := by
              rw [hassoc]; simp only [Matrix.mul_assoc]
      have htr : Matrix.trace (Um y * (VA₀ a (σ z) (σ y) i * idKron (χ a) (VA₀ b (σ x) (σ z) j) *
            mulTensorAssocInvMatrix (χ a) (χ b) (D₀ (σ x)) *
            (kronId (WF a b c μ) (D₀ (σ x)) * WA₀ c (σ x) (σ y) k)) * (Um y)ᴴ) =
          Matrix.trace (VA₀ a (σ z) (σ y) i * idKron (χ a) (VA₀ b (σ x) (σ z) j) *
            mulTensorAssocInvMatrix (χ a) (χ b) (D₀ (σ x)) *
            (kronId (WF a b c μ) (D₀ (σ x)) * WA₀ c (σ x) (σ y) k)) := by
        rw [Matrix.trace_mul_cycle, hUHU y, Matrix.one_mul]
      exact congrArg (((D₀ (σ y) : ℂ))⁻¹ * ·) ((congrArg Matrix.trace hmid).trans htr)
  exact haux (funext hdim) C hRel

end MPSTensor.MPOSymmetry
