/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.ExtremalEigenvalue
public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.Translation
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Traces of translated matrix product operators

Let `A` be an admissible operator tensor with on-site dimension `d` whose operators have squared
entries of sum at most `K d ^ L`. The traces of its operators against translations decay with the
distance: `|tr (T^k O_L(A))| ≤ C d ^ (L - |k|)` for `2 |k| ≤ L`, with `C` independent of `k` and
`L`. For fixed `k`, `d ^ (-L) tr (T^k O_L(A))` tends to zero unless `T^k O_L(A)` is a scalar
`ω ^ L`. Together these give the limit of the sum over all translations.

For the bound, the trace is a sum over configurations `σ` of the traces of the words
`(σ_{l+k}, σ_l)`. The first `L - k` letters of the word determine `σ`, and the last `k` letters
determine `2 k` of its entries, so the Cauchy–Schwarz inequality gives
`C d ^ ((L - k) / 2) d ^ ((L - 2 k) / 2) d ^ (k / 2)`.

## Main results

* `MPOTensor.exists_sum_norm_sq_evalWord_le`.
* `MPOTensor.norm_trace_translation_mul_mpo_le`.
* `MPOTensor.tendsto_trace_translation_mul_mpo_div`.
* `MPOTensor.tendsto_sum_norm_trace_translation_mul_mpo_sub`.
-/

@[expose] public section

open MPTensor MPSTensor Filter Topology

open scoped Matrix Matrix.Norms.Frobenius

namespace MPOTensor

variable {d D : ℕ}

/-- The squared norms of the words of length `m` in an admissible tensor of bounded growth sum to at
most `C d ^ m`. -/
theorem exists_sum_norm_sq_evalWord_le {A : MPOTensor d D} (hA : A.IsAdmissible) {K : ℝ}
    (hK : ∀ L, 0 < L → ∑ σ, ∑ τ, ‖mpo A L σ τ‖ ^ 2 ≤ K * (d : ℝ) ^ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m, ∑ w : Fin m → Fin d × Fin d, ‖Kraus.evalWord A (List.ofFn w)‖ ^ 2 ≤
      C * (d : ℝ) ^ m := by
  obtain ⟨B, X, c, hB, hX, hc0, hc⟩ := exists_leftCanonical_gauge hA hK
  set Y : Matrix (Fin D) (Fin D) ℂ := ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)
  have hYX : Y * X = 1 := X.inv_mul
  refine ⟨(‖Y‖ * ‖(X : Matrix (Fin D) (Fin D) ℂ)‖) ^ 2 * D, by positivity, fun m => ?_⟩
  have hw : ∀ w : Fin m → Fin d × Fin d, ‖Kraus.evalWord A (List.ofFn w)‖ ^ 2 ≤
      (‖Y‖ * ‖(X : Matrix (Fin D) (Fin D) ℂ)‖) ^ 2 * (d : ℝ) ^ m *
        ‖Kraus.evalWord B (List.ofFn w)‖ ^ 2 := fun w => by
    have h : c ^ m • Kraus.evalWord A (List.ofFn w) = Y * Kraus.evalWord B (List.ofFn w) * X := by
      rw [evalWord_gauge X hX, Kraus.evalWord_smul, List.length_ofFn]
      simp only [← Matrix.mul_assoc]
      rw [hYX, Matrix.one_mul, Matrix.mul_assoc, hYX, Matrix.mul_one]
    have h1 : ‖c‖ ^ m * ‖Kraus.evalWord A (List.ofFn w)‖ ≤
        ‖Y‖ * ‖Kraus.evalWord B (List.ofFn w)‖ * ‖(X : Matrix (Fin D) (Fin D) ℂ)‖ := by
      rw [← norm_pow, ← norm_smul, h]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    calc ‖Kraus.evalWord A (List.ofFn w)‖ ^ 2
        ≤ (‖c‖ ^ 2 * d) ^ m * ‖Kraus.evalWord A (List.ofFn w)‖ ^ 2 :=
          le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hc)
      _ = (d : ℝ) ^ m * (‖c‖ ^ m * ‖Kraus.evalWord A (List.ofFn w)‖) ^ 2 := by ring
      _ ≤ (d : ℝ) ^ m * (‖Y‖ * ‖Kraus.evalWord B (List.ofFn w)‖ *
            ‖(X : Matrix (Fin D) (Fin D) ℂ)‖) ^ 2 := by gcongr
      _ = _ := by ring
  refine (Finset.sum_le_sum fun w _ => hw w).trans (le_of_eq ?_)
  have h := congrArg (fun M : Matrix (Fin D) (Fin D) ℂ => M.trace.re)
    (Kraus.sum_evalWord_conjTranspose_mul_evalWord B hB m)
  simp only [Matrix.trace_sum, Complex.re_sum, Matrix.trace_one, Fintype.card_fin,
    Matrix.trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq, Complex.natCast_re] at h
  rw [← Finset.mul_sum, h]
  ring

/-- Conjugating the letters and exchanging the physical indices keeps the norms of the words. -/
theorem sum_norm_sq_evalWord_physicalAdjointTensor (A : MPOTensor d D) (m : ℕ) :
    ∑ w : Fin m → Fin d × Fin d, ‖Kraus.evalWord (physicalAdjointTensor A) (List.ofFn w)‖ ^ 2 =
      ∑ w : Fin m → Fin d × Fin d, ‖Kraus.evalWord A (List.ofFn w)‖ ^ 2 := by
  rw [← (Equiv.arrowCongr (Equiv.refl (Fin m)) (Equiv.prodComm (Fin d) (Fin d))).sum_comp]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [show List.ofFn ((Equiv.arrowCongr (Equiv.refl (Fin m)) (Equiv.prodComm _ _)) w) =
      (List.ofFn w).map Prod.swap by rw [List.map_ofFn]; rfl]
  generalize List.ofFn w = l
  have : Kraus.evalWord (physicalAdjointTensor A) (l.map Prod.swap) =
      (Kraus.evalWord A l).map (starRingEnd ℂ) := by
    induction l with
    | nil => simp [Kraus.evalWord, Matrix.map_one]
    | cons p l ih =>
      rw [List.map_cons, Kraus.evalWord_cons, ih, Kraus.evalWord_cons, Matrix.map_mul]
      rfl
  rw [this, Matrix.frobenius_norm_map_eq _ _ (fun z => by simp)]

/-- The iterated rotation moves the site `i` to `i + m` modulo the length. -/
theorem finRotate_iterate_val {L : ℕ} (m : ℕ) (i : Fin L) :
    ((finRotate L)^[m] i : ℕ) = (i + m) % L := by
  cases L with
  | zero => exact i.elim0
  | succ n =>
    induction m with
    | zero => simp [Nat.mod_eq_of_lt i.isLt]
    | succ m ih =>
      rw [Function.iterate_succ_apply', finRotate_apply, Fin.val_add, ih]
      simp [add_assoc]

/-- The Cauchy–Schwarz inequality for the trace of a product. -/
theorem norm_trace_mul_le_frobenius {H : Type*} [Fintype H] (X Y : Matrix H H ℂ) :
    ‖(X * Y).trace‖ ≤ ‖X‖ * ‖Y‖ := by
  have hn : ∀ M : Matrix H H ℂ, ‖M‖ = Real.sqrt (∑ p : H × H, ‖M p.1 p.2‖ ^ 2) := fun M => by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Fintype.sum_prod_type]
    simp
  rw [← Matrix.frobenius_norm_transpose Y, hn, hn]
  refine le_trans ?_ (Real.sum_mul_le_sqrt_mul_sqrt _ _ _)
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ← Fintype.sum_prod_type',
    Matrix.transpose_apply]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => norm_mul_le _ _)

/-- A translation does not increase the trace of a positive operator:
`|tr (T^k M† M)| ≤ tr M† M`. -/
theorem norm_trace_translation_mul_conjTranspose_mul_self_le {L : ℕ} (k : ℤ)
    (M : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ) :
    ‖(translation d L k * (Mᴴ * M)).trace‖ ≤ ‖(Mᴴ * M).trace‖ := by
  have hT : ‖translation d L k * Mᴴ‖ ^ 2 = ‖Mᴴ‖ ^ 2 := by
    rw [← Matrix.trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq,
      ← Matrix.trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq, Matrix.conjTranspose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Mᴴ, conjTranspose_translation,
      translation_neg_mul_self, Matrix.one_mul]
  rw [← Matrix.mul_assoc]
  refine (norm_trace_mul_le_frobenius _ _).trans ?_
  rw [(pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hT,
    Matrix.frobenius_norm_conjTranspose, ← sq,
    ← Matrix.trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq]
  exact Complex.re_le_norm _

/-- Traces against translations to the right: `|tr (T^k O_L)| ≤ C d ^ (L - k)` for `2 k ≤ L`. -/
private theorem norm_trace_translation_natCast_mul_mpo_le {A : MPOTensor d D} {C : ℝ}
    (hC0 : 0 ≤ C)
    (hC : ∀ m, ∑ w : Fin m → Fin d × Fin d, ‖Kraus.evalWord A (List.ofFn w)‖ ^ 2 ≤
      C * (d : ℝ) ^ m) (k n : ℕ) :
    ‖(translation d (k + n + k) k * mpo A (k + n + k)).trace‖ ≤ C * (d : ℝ) ^ (k + n) := by
  set L := k + n + k
  let u : (Fin L → Fin d) → Fin (k + n) → Fin d × Fin d := fun σ i =>
    (σ ((finRotate L)^[k] (Fin.castAdd k i)), σ (Fin.castAdd k i))
  let v : (Fin L → Fin d) → Fin k → Fin d × Fin d := fun σ i =>
    (σ ((finRotate L)^[k] (Fin.natAdd (k + n) i)), σ (Fin.natAdd (k + n) i))
  have hterm : ∀ σ, (translation d L k * mpo A L) σ σ =
      (Kraus.evalWord A (List.ofFn (u σ)) * Kraus.evalWord A (List.ofFn (v σ))).trace := fun σ => by
    rw [translation_natCast_mul_apply, mpo_apply_eq_trace_kraus_evalWord, ← Kraus.evalWord_append,
      ← List.ofFn_fin_append]
    congr 3
    ext1 i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; rfl
    · rw [Fin.append_right]; rfl
  have hu : Function.Injective u := fun σ τ h => by
    ext1 i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · exact congrArg Prod.snd (congrFun h i)
    · -- the last `k` sites are translates of the sites `n, …, n + k - 1`
      have h1 := congrArg Prod.fst (congrFun h ⟨n + i, by lia⟩)
      have h2 : (finRotate L)^[k] (Fin.castAdd k ⟨n + i, by lia⟩) = Fin.natAdd (k + n) i := by
        refine Fin.ext ?_
        rw [finRotate_iterate_val, Fin.val_natAdd, Fin.val_castAdd, Nat.mod_eq_of_lt] <;> lia
      simpa only [u, h2] using h1
  have hsu : ∑ σ, ‖Kraus.evalWord A (List.ofFn (u σ))‖ ^ 2 ≤ C * (d : ℝ) ^ (k + n) :=
    calc ∑ σ, ‖Kraus.evalWord A (List.ofFn (u σ))‖ ^ 2
        = ∑ w ∈ Finset.univ.image u, ‖Kraus.evalWord A (List.ofFn w)‖ ^ 2 :=
          (Finset.sum_image (f := fun w => ‖Kraus.evalWord A (List.ofFn w)‖ ^ 2)
            fun _ _ _ _ h => hu h).symm
      _ ≤ _ := (Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity).trans (hC _)
  have hsv : ∑ σ, ‖Kraus.evalWord A (List.ofFn (v σ))‖ ^ 2 ≤ C * (d : ℝ) ^ (k + n) := by
    have hv : ∀ (a : Fin k → Fin d) (b : Fin n → Fin d) (c : Fin k → Fin d),
        v (Fin.append (Fin.append a b) c) = fun i => (a i, c i) := fun a b c => by
      ext1 i
      have h2 : (finRotate L)^[k] (Fin.natAdd (k + n) i) = Fin.castAdd k (Fin.castAdd n i) := by
        refine Fin.ext ?_
        rw [finRotate_iterate_val, Fin.val_natAdd, Fin.val_castAdd, Fin.val_castAdd,
          show k + n + i + k = i + L by lia, Nat.add_mod_right, Nat.mod_eq_of_lt]
        lia
      simp only [v, h2, Fin.append_left, Fin.append_right]
    rw [← (Fin.appendEquiv (k + n) k).sum_comp, Fintype.sum_prod_type,
      ← (Fin.appendEquiv k n).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.appendEquiv, Equiv.coe_fn_mk, hv, Finset.sum_const, Finset.card_univ,
      Fintype.card_pi]
    rw [← Finset.smul_sum]
    have h3 := hC k
    rw [← (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => Fin d) fun _ => Fin d).symm.sum_comp,
      Fintype.sum_prod_type] at h3
    calc _ ≤ (d : ℝ) ^ n * (C * (d : ℝ) ^ k) := by
          rw [nsmul_eq_mul]
          simpa [Equiv.arrowProdEquivProdArrow] using
            mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ n)
      _ = _ := by ring
  calc ‖(translation d L k * mpo A L).trace‖
      ≤ ∑ σ, ‖Kraus.evalWord A (List.ofFn (u σ))‖ * ‖Kraus.evalWord A (List.ofFn (v σ))‖ := by
        rw [Matrix.trace]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
        rw [Matrix.diag_apply, hterm]
        exact norm_trace_mul_le_frobenius _ _
    _ ≤ Real.sqrt (∑ σ, ‖Kraus.evalWord A (List.ofFn (u σ))‖ ^ 2) *
          Real.sqrt (∑ σ, ‖Kraus.evalWord A (List.ofFn (v σ))‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ Real.sqrt (C * (d : ℝ) ^ (k + n)) * Real.sqrt (C * (d : ℝ) ^ (k + n)) := by gcongr
    _ = C * (d : ℝ) ^ (k + n) := Real.mul_self_sqrt (by positivity)

/-- **Decay of the traces against translations**: `|tr (T^k O_L(A))| ≤ C d ^ (L - |k|)` for
`2 |k| ≤ L`. -/
theorem norm_trace_translation_mul_mpo_le {A : MPOTensor d D} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ m, ∑ w : Fin m → Fin d × Fin d, ‖Kraus.evalWord A (List.ofFn w)‖ ^ 2 ≤
      C * (d : ℝ) ^ m) {k : ℤ} {L : ℕ} (hk : 2 * k.natAbs ≤ L) :
    ‖(translation d L k * mpo A L).trace‖ ≤ C * (d : ℝ) ^ (L - k.natAbs) := by
  obtain ⟨n, rfl⟩ : ∃ n, L = k.natAbs + n + k.natAbs := ⟨L - 2 * k.natAbs, by lia⟩
  rw [Nat.add_sub_cancel]
  rcases Int.natAbs_eq k with h | h
  · have := norm_trace_translation_natCast_mul_mpo_le hC0 hC k.natAbs n
    rwa [← h] at this
  · have := norm_trace_translation_natCast_mul_mpo_le (A := physicalAdjointTensor A) hC0
      (fun m => by rw [sum_norm_sq_evalWord_physicalAdjointTensor]; exact hC m) k.natAbs n
    rw [show mpo (physicalAdjointTensor A) (k.natAbs + n + k.natAbs) =
        (mpo A (k.natAbs + n + k.natAbs))ᴴ from
          Matrix.ext fun σ τ => mpo_physicalAdjointTensor _ _ _ _,
      ← neg_neg (k.natAbs : ℤ), ← h, ← conjTranspose_translation, ← Matrix.conjTranspose_mul,
      Matrix.trace_conjTranspose, norm_star, Matrix.trace_mul_comm] at this
    exact this

/-- **Limit of one trace.** Unless `T^k O_L(A)` is the scalar `ω ^ L` at every length, the trace
`tr (T^k O_L(A))` is negligible against `d ^ L`. -/
theorem tendsto_trace_translation_mul_mpo_div [NeZero d] {A : MPOTensor d D} (hA : A.IsAdmissible)
    {K : ℝ} (hK : ∀ L, 0 < L → ∑ σ, ∑ τ, ‖mpo A L σ τ‖ ^ 2 ≤ K * (d : ℝ) ^ L) (k : ℤ)
    (h : ¬ ∃ ω : ℂ, ∀ L, 0 < L → translation d L k * mpo A L = ω ^ L • 1) :
    Tendsto (fun L : ℕ => (translation d L k * mpo A L).trace / (d : ℂ) ^ L) atTop (𝓝 0) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_neZero d
  obtain ⟨D', C, hC, hCT⟩ := exists_isAdmissible_mpo_eq_translation_mul hA k
  have hKC : ∀ L, 0 < L → ∑ σ, ∑ τ, ‖mpo C L σ τ‖ ^ 2 ≤ K * (d : ℝ) ^ L := fun L hL => by
    refine (le_of_eq ?_).trans (hK L hL)
    rw [hCT L hL, ← (((rotateConfig L d : Equiv.Perm (Fin L → Fin d)) ^ k)).sum_comp
      (fun σ => ∑ τ, ‖mpo A L σ τ‖ ^ 2)]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
    rw [translation, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, Matrix.submatrix_apply]
    rfl
  have hlt : ∀ μ ∈ (physicalTrace C).charpoly.roots, ‖μ / d‖ < 1 := fun μ hμ => by
    rw [norm_div, Complex.norm_natCast, div_lt_one hd]
    by_contra! hle
    obtain ⟨ω, -, hω⟩ := exists_mpo_eq_smul_one_of_le_norm_eigenvalue hC hKC hμ hle
    exact h ⟨ω, fun L hL => by rw [← hCT L hL, hω L]⟩
  have hsum : Tendsto (fun L : ℕ => ((physicalTrace C).charpoly.roots.map
      fun μ : ℂ => (μ / (d : ℂ)) ^ L).sum) atTop (𝓝 0) := by
    generalize (physicalTrace C).charpoly.roots = s at hlt
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
        (hlt a (Multiset.mem_cons_self _ _))).add
        (ih fun μ hμ => hlt μ (Multiset.mem_cons_of_mem hμ))
  refine hsum.congr' ((eventually_gt_atTop 0).mono fun L hL => ?_)
  beta_reduce
  rw [← hCT L hL, trace_mpo_eq_trace_pow, trace_pow_eq_sum_roots_charpoly, div_eq_mul_inv,
    ← Multiset.sum_map_mul_right]
  simp [div_eq_mul_inv, mul_pow]

/-- The translations by at most half the length of the chain, each once. -/
def centeredShifts (L : ℕ) : Finset ℤ := Finset.Ico (-(L / 2 : ℕ) : ℤ) ((L - L / 2 : ℕ) : ℤ)

/-- **Limit of the sum over all translations.** If `d ^ (-L) tr (T^k O_L(A))` tends to `l_k` for
every `k` and `l` is absolutely summable, then the sum over the translations of the chain of
`|d ^ (-L) tr (T^k O_L(A)) - l_k|` tends to zero. -/
theorem tendsto_sum_norm_trace_translation_mul_mpo_sub (hd : 1 < d) {A : MPOTensor d D}
    (hA : A.IsAdmissible) {K : ℝ}
    (hK : ∀ L, 0 < L → ∑ σ, ∑ τ, ‖mpo A L σ τ‖ ^ 2 ≤ K * (d : ℝ) ^ L) {l : ℤ → ℂ}
    (hl : Summable fun k => ‖l k‖)
    (hlim : ∀ k, Tendsto (fun L : ℕ => (translation d L k * mpo A L).trace / (d : ℂ) ^ L) atTop
      (𝓝 (l k))) :
    Tendsto (fun L : ℕ => ∑ k ∈ centeredShifts L,
      ‖(translation d L k * mpo A L).trace / (d : ℂ) ^ L - l k‖) atTop (𝓝 0) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd.trans' one_pos
  obtain ⟨C, hC0, hC⟩ := exists_sum_norm_sq_evalWord_le hA hK
  let f : ℕ → ℤ → ℝ := fun L k => if k ∈ centeredShifts L then
    ‖(translation d L k * mpo A L).trace / (d : ℂ) ^ L - l k‖ else 0
  have hgeom : Summable fun k : ℤ => ((d : ℝ)⁻¹) ^ k.natAbs := by
    have h := summable_geometric_of_lt_one (r := (d : ℝ)⁻¹) (by positivity)
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast hd))
    exact Summable.of_nat_of_neg (by simpa using h) (by simpa using h)
  have hT := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := f) (g := fun _ => 0)
    ((hgeom.mul_left C).add hl) (fun k => ?_) (Eventually.of_forall fun L k => ?_)
  · rw [tsum_zero] at hT
    refine hT.congr fun L => ?_
    rw [tsum_eq_sum (s := centeredShifts L) fun k hk => by simp [f, hk]]
    exact Finset.sum_congr rfl fun k hk => by simp [f, hk]
  · refine squeeze_zero (fun L => by simp only [f]; split_ifs <;> positivity) (fun L => ?_)
      (tendsto_iff_norm_sub_tendsto_zero.1 (hlim k))
    simp only [f]
    split_ifs
    · exact le_rfl
    · positivity
  · simp only [f]
    split_ifs with hk
    · rw [norm_norm]
      refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
      have h2 : 2 * k.natAbs ≤ L := by
        simp only [centeredShifts, Finset.mem_Ico] at hk
        lia
      rw [norm_div, norm_pow, Complex.norm_natCast, div_le_iff₀ (by positivity)]
      refine (norm_trace_translation_mul_mpo_le hC0 hC h2).trans (le_of_eq ?_)
      rw [mul_assoc, inv_pow, inv_mul_eq_div, pow_sub₀ _ hd0.ne' (by lia), div_eq_mul_inv]
    · rw [norm_zero]; positivity

end MPOTensor
