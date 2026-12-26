/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.PVBSMultiSpeciesPartition

import TNLean.MPS.CanonicalForm.Correlation.WindowOperatorSupport
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Thermodynamic limits of the multi-species PVBS ground states

For a set `S` of particle species let `ψ_N(S)` be the PVBS vector on an open chain of `N` sites and
let `A` be an observable on `L` consecutive sites, with `x` sites to its left and `y` to its right.
This module proves, for all nonzero parameters `q_i` and unimodular exchange phases,

* `tendsto_pvbsWindowExpectation_bulk`: as `x, y → ∞`, the expectation value of `A` tends to its
  value in the product vacuum;
* `tendsto_pvbsWindowExpectation_left_edge`: for fixed `x`, as `y → ∞`, only the species with
  `‖q_i‖ < 1` matter;
* `tendsto_pvbsWindowExpectation_right_edge`: for fixed `y`, as `x → ∞`, only the species with
  `1 < ‖q_i‖` matter;
* `exists_tendsto_norm_sq_pvbsMultiOpenGroundState_div`: if no `‖q_i‖` equals `1`, then
  `‖ψ_N(S)‖²`, divided by the product of `‖q_i‖ ^ (2 N)` over the species with `1 < ‖q_i‖`, tends to
  a positive constant.

The proofs cut the chain in two. By `pvbsMultiOpenGroundState_append_decomp` the expectation value
is an average of expectation values on one part, with weights `pvbsCutWeight / Z_N(S)`; the
insertion bounds for the partition function show which weights vanish in the limit.

## References

* S. Bachmann and B. Nachtergaele, *Product vacua with boundary states and the classification of
  gapped phases*, arXiv:1212.3718, Section 3.2, `lma:norms` and `prop:ThermoLimits`.
-/

open Matrix ManyBody Filter Topology
open Finset (univ)
open scoped Matrix ComplexOrder InnerProductSpace MPSTensor.PVBS

@[expose] public section

namespace MPSTensor

variable {n : ℕ}

/-! ### Observables on one part of a chain that is cut in two -/

private theorem extend_comp_apply {ι κ μ α : Type*} (w : ι → κ) {e : κ → μ}
    (he : Function.Injective e) (c : ι → α) (σ : μ → α) (x : κ) :
    Function.extend (e ∘ w) c σ (e x) = Function.extend w c (σ ∘ e) x := by
  classical
  simp only [Function.extend, Function.comp_apply, he.eq_iff]

/-- An observable on the left part of the chain acts on the left factor. -/
private theorem place_append_left {L K M a : ℕ} (A : Matrix (Cfg (n + 1) L) (Cfg (n + 1) L) ℂ)
    (h : a + L ≤ K) (f : MSpace n K) (g : MSpace n M) :
    toEuclideanLin (placeAlong (chainWindow a (h.trans (Nat.le_add_right K M))) A)
      (pvbsMultiAppendVec f g) =
        pvbsMultiAppendVec (toEuclideanLin (placeAlong (chainWindow a h) A) f) g := by
  ext σ
  change (placeAlong (X := fun _ ↦ Fin (n + 1)) _ A *ᵥ _) σ =
    (placeAlong (X := fun _ ↦ Fin (n + 1)) _ A *ᵥ _) _ * _
  rw [placeAlong_mulVec_apply, placeAlong_mulVec_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hw : (chainWindow a (h.trans (Nat.le_add_right K M)) : Fin L → Fin (K + M)) =
      Fin.castAdd M ∘ chainWindow a h := rfl
  rw [hw, mul_assoc]
  congr 1
  refine congrArg₂ (fun u v ↦ f u * g v)
    (funext fun x ↦ extend_comp_apply _ (Fin.castAdd_injective K M) c σ x)
    (funext fun x ↦ Function.extend_apply' _ _ _ fun ⟨u, hu⟩ ↦ ?_)
  have := congrArg Fin.val hu
  simp only [Function.comp_apply, Fin.val_castAdd, val_chainWindow, Fin.val_natAdd] at this
  omega

/-- An observable on the right part of the chain acts on the right factor. -/
private theorem place_append_right {L K M a : ℕ} (A : Matrix (Cfg (n + 1) L) (Cfg (n + 1) L) ℂ)
    (h : a + L ≤ M) (h' : K + a + L ≤ K + M) (f : MSpace n K) (g : MSpace n M) :
    toEuclideanLin (placeAlong (chainWindow (K + a) h') A) (pvbsMultiAppendVec f g) =
      pvbsMultiAppendVec f (toEuclideanLin (placeAlong (chainWindow a h) A) g) := by
  ext σ
  change (placeAlong (X := fun _ ↦ Fin (n + 1)) _ A *ᵥ _) σ =
    _ * (placeAlong (X := fun _ ↦ Fin (n + 1)) _ A *ᵥ _) _
  rw [placeAlong_mulVec_apply, placeAlong_mulVec_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hw : (chainWindow (K + a) h' : Fin L → Fin (K + M)) = Fin.natAdd K ∘ chainWindow a h :=
    funext fun x ↦ Fin.ext (by simp [Nat.add_assoc])
  rw [hw, mul_left_comm]
  congr 1
  refine congrArg₂ (fun u v ↦ f u * g v)
    (funext fun x ↦ Function.extend_apply' _ _ _ fun ⟨u, hu⟩ ↦ ?_)
    (funext fun x ↦ extend_comp_apply _ (Fin.natAdd_injective M K) c σ x)
  have := congrArg Fin.val hu
  simp only [Function.comp_apply, Fin.val_castAdd, Fin.val_natAdd] at this
  omega

/-- Suppose that the vectors `v i` are mutually orthogonal, that `O` has no matrix elements between
different ones, and that its expectation value in `v i` is `e i`. Then its expectation value in
`∑ i, v i` is close to `z` as soon as each `e i` is close to `z` or `v i` has small weight. -/
private theorem norm_expectation_sub_le {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {O : E →ₗ[ℂ] E} {s : Finset ι} {v : ι → E} {e : ι → ℂ}
    {C δ ρ : ℝ} {z : ℂ} (hδ0 : 0 ≤ δ) (hρ0 : 0 ≤ ρ) (h0 : ∑ i ∈ s, v i ≠ 0)
    (hv : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪v i, v j⟫_ℂ = 0)
    (hO : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪v i, O (v j)⟫_ℂ = 0)
    (he : ∀ i ∈ s, ⟪v i, O (v i)⟫_ℂ = (‖v i‖ ^ 2 : ℝ) * e i) (hC : ∀ i, ‖e i‖ ≤ C) (hz : ‖z‖ ≤ C)
    (hδ : ∀ i ∈ s, ‖e i - z‖ ≤ ρ ∨ ‖v i‖ ^ 2 ≤ δ * ‖∑ i ∈ s, v i‖ ^ 2) :
    ‖⟪∑ i ∈ s, v i, O (∑ i ∈ s, v i)⟫_ℂ / (‖∑ i ∈ s, v i‖ ^ 2 : ℝ) - z‖ ≤
      s.card * (δ * (2 * C)) + ρ := by
  classical
  have hC0 : 0 ≤ C := (norm_nonneg _).trans hz
  have hnum : ⟪∑ i ∈ s, v i, O (∑ i ∈ s, v i)⟫_ℂ = ∑ i ∈ s, (‖v i‖ ^ 2 : ℝ) * e i := by
    rw [map_sum, sum_inner]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [inner_sum, Finset.sum_eq_single_of_mem i hi fun j hj hne ↦ hO i hi j hj hne.symm, he i hi]
  have hden := norm_sq_sum_of_inner_eq_zero hv
  have hZ0 : 0 < ‖∑ i ∈ s, v i‖ ^ 2 := by positivity
  rw [hnum]
  generalize ‖∑ i ∈ s, v i‖ ^ 2 = Z at *
  rw [div_sub' (Complex.ofReal_ne_zero.mpr hZ0.ne'), norm_div, Complex.norm_real,
    Real.norm_of_nonneg hZ0.le, div_le_iff₀ hZ0, hden, Complex.ofReal_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib, ← hden]
  refine (norm_sum_le_of_le s (n := fun i ↦ δ * (2 * C) * Z + ‖v i‖ ^ 2 * ρ) fun i hi ↦ ?_).trans ?_
  · rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    rcases hδ i hi with h | h
    · exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans
        (le_add_of_nonneg_left (by positivity))
    · have h2 : ‖e i - z‖ ≤ 2 * C := (norm_sub_le _ _).trans (by linarith [hC i])
      calc _ ≤ δ * Z * (2 * C) := mul_le_mul h h2 (norm_nonneg _) ((sq_nonneg _).trans h)
        _ = δ * (2 * C) * Z := by ring
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, ← hden]
    exact (by ring : _ = _).le

/-! ### Weights of the species distributions at a cut -/

section Cut

variable {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}

/-- The weight, in `‖ψ_{K+M}(S)‖²`, of the configurations with the species of `B` on the last `M`
sites and those of `S \ B` on the first `K` sites:
`(∏_{j ∈ B} ‖q j‖ ^ (2 K)) Z_K(S \ B) Z_M(B)`. -/
noncomputable def pvbsCutWeight (q : Fin n → ℂ) (K M : ℕ) (S B : Finset (Fin n)) : ℝ :=
  (∏ j ∈ B, (‖q j‖ ^ 2) ^ K) * pvbsPartitionFn q K (S \ B) * pvbsPartitionFn q M B

private theorem pvbsCutWeight_nonneg (K M : ℕ) (S B : Finset (Fin n)) :
    0 ≤ pvbsCutWeight q K M S B :=
  mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity)
    (pvbsPartitionFn_nonneg q K _)) (pvbsPartitionFn_nonneg q M B)

private theorem pvbsCutWeight_le (K M : ℕ) {S B : Finset (Fin n)} (hB : B ⊆ S) :
    pvbsCutWeight q K M S B ≤ pvbsPartitionFn q (K + M) S := by
  rw [pvbsPartitionFn_add]
  exact Finset.single_le_sum (f := fun B ↦ pvbsCutWeight q K M S B)
    (fun B _ ↦ pvbsCutWeight_nonneg K M S B) (Finset.mem_powerset.mpr hB)

/-- A species to the right of the cut: with `r = ‖q i‖ ^ 2`, the weight is at most
`r^K (∑_{x < M} r^x) / (min(1, r)^n ∑_{x < K + M - n} r^x)` times `Z_{K+M}(S)`. -/
private theorem pvbsCutWeight_le_of_mem (K M : ℕ) {S B : Finset (Fin n)} (hB : B ⊆ S) {i : Fin n}
    (hi : i ∈ B) :
    min 1 (‖q i‖ ^ 2) ^ n * (∑ x ∈ Finset.range (K + M - n), (‖q i‖ ^ 2) ^ x) *
        pvbsCutWeight q K M S B ≤
      (‖q i‖ ^ 2) ^ K * (∑ x ∈ Finset.range M, (‖q i‖ ^ 2) ^ x) * pvbsPartitionFn q (K + M) S := by
  have h1 := pvbsPartitionFn_insert_le q M (Finset.notMem_erase i B)
  rw [Finset.insert_erase hi, Fin.sum_univ_eq_sum_range (fun x ↦ (‖q i‖ ^ 2) ^ x)] at h1
  have h2 := pvbsCutWeight_le (q := q) K M (Finset.erase_subset_erase i hB)
  have h3 := pvbsPartitionFn_insert_ge q (K + M) (Finset.notMem_erase i S)
  rw [Finset.insert_erase (hB hi)] at h3
  have hs : S.erase i \ B.erase i = S \ B := by
    ext j; by_cases hj : j = i <;> simp [hj, hi]
  rw [pvbsCutWeight, hs] at h2
  have hP : 0 ≤ (∏ j ∈ B.erase i, (‖q j‖ ^ 2) ^ K) * pvbsPartitionFn q K (S \ B) :=
    mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity) (pvbsPartitionFn_nonneg q K _)
  have hc : 0 ≤ min 1 (‖q i‖ ^ 2) ^ n * ∑ x ∈ Finset.range (K + M - n), (‖q i‖ ^ 2) ^ x := by
    positivity
  have hG : 0 ≤ (‖q i‖ ^ 2) ^ K * ∑ x ∈ Finset.range M, (‖q i‖ ^ 2) ^ x := by positivity
  rw [pvbsCutWeight, ← Finset.mul_prod_erase B _ hi]
  generalize min 1 (‖q i‖ ^ 2) ^ n * ∑ x ∈ Finset.range (K + M - n), (‖q i‖ ^ 2) ^ x = c at *
  calc _ = c * ((‖q i‖ ^ 2) ^ K * (((∏ j ∈ B.erase i, (‖q j‖ ^ 2) ^ K) *
        pvbsPartitionFn q K (S \ B)) * pvbsPartitionFn q M B)) := by ring
    _ ≤ c * ((‖q i‖ ^ 2) ^ K * (((∏ j ∈ B.erase i, (‖q j‖ ^ 2) ^ K) *
        pvbsPartitionFn q K (S \ B)) * ((∑ x ∈ Finset.range M, (‖q i‖ ^ 2) ^ x) *
          pvbsPartitionFn q M (B.erase i)))) := by gcongr
    _ = (‖q i‖ ^ 2) ^ K * (∑ x ∈ Finset.range M, (‖q i‖ ^ 2) ^ x) *
        (c * ((∏ j ∈ B.erase i, (‖q j‖ ^ 2) ^ K) * pvbsPartitionFn q K (S \ B) *
          pvbsPartitionFn q M (B.erase i))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h2 hc).trans h3) hG

/-- A species to the left of the cut: with `r = ‖q i‖ ^ 2`, the weight is at most
`(∑_{x < K} r^x) / (min(1, r)^n ∑_{x < K + M - n} r^x)` times `Z_{K+M}(S)`. -/
private theorem pvbsCutWeight_le_of_notMem (K M : ℕ) {S B : Finset (Fin n)} (hB : B ⊆ S) {i : Fin n}
    (hi : i ∈ S) (hiB : i ∉ B) :
    min 1 (‖q i‖ ^ 2) ^ n * (∑ x ∈ Finset.range (K + M - n), (‖q i‖ ^ 2) ^ x) *
        pvbsCutWeight q K M S B ≤
      (∑ x ∈ Finset.range K, (‖q i‖ ^ 2) ^ x) * pvbsPartitionFn q (K + M) S := by
  have hs : (S \ B).erase i = S.erase i \ B := by
    ext j; simp [and_assoc]
  have h1 := pvbsPartitionFn_insert_le q K (Finset.notMem_erase i (S \ B))
  rw [Finset.insert_erase (Finset.mem_sdiff.mpr ⟨hi, hiB⟩), hs,
    Fin.sum_univ_eq_sum_range (fun x ↦ (‖q i‖ ^ 2) ^ x)] at h1
  have h2 := pvbsCutWeight_le (q := q) K M (Finset.subset_erase.mpr ⟨hB, hiB⟩)
  have h3 := pvbsPartitionFn_insert_ge q (K + M) (Finset.notMem_erase i S)
  rw [Finset.insert_erase hi] at h3
  rw [pvbsCutWeight] at h2 ⊢
  have hP : 0 ≤ ∏ j ∈ B, (‖q j‖ ^ 2) ^ K := Finset.prod_nonneg fun _ _ ↦ by positivity
  have hM := pvbsPartitionFn_nonneg q M B
  have hc : 0 ≤ min 1 (‖q i‖ ^ 2) ^ n * ∑ x ∈ Finset.range (K + M - n), (‖q i‖ ^ 2) ^ x := by
    positivity
  have hG : 0 ≤ ∑ x ∈ Finset.range K, (‖q i‖ ^ 2) ^ x := by positivity
  generalize min 1 (‖q i‖ ^ 2) ^ n * ∑ x ∈ Finset.range (K + M - n), (‖q i‖ ^ 2) ^ x = c at *
  calc _ ≤ c * ((∏ j ∈ B, (‖q j‖ ^ 2) ^ K) * ((∑ x ∈ Finset.range K, (‖q i‖ ^ 2) ^ x) *
        pvbsPartitionFn q K (S.erase i \ B)) * pvbsPartitionFn q M B) := by gcongr
    _ = (∑ x ∈ Finset.range K, (‖q i‖ ^ 2) ^ x) * (c * ((∏ j ∈ B, (‖q j‖ ^ 2) ^ K) *
        pvbsPartitionFn q K (S.erase i \ B) * pvbsPartitionFn q M B)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h2 hc).trans h3) hG

private theorem le_of_mul_le_of_le {c W g δ Z : ℝ} (hc : 0 < c) (hZ : 0 ≤ Z) (h : c * W ≤ g * Z)
    (hg : g ≤ δ * c) : W ≤ δ * Z := by
  refine le_of_mul_le_mul_left (h.trans ?_) hc
  calc g * Z ≤ δ * c * Z := mul_le_mul_of_nonneg_right hg hZ
    _ = _ := by ring

private theorem one_le_geom_sum {r : ℝ} (hr : 0 ≤ r) {m : ℕ} (hm : 0 < m) :
    1 ≤ ∑ x ∈ Finset.range m, r ^ x :=
  (pow_zero r).ge.trans (Finset.single_le_sum (f := fun x ↦ r ^ x) (fun _ _ ↦ by positivity)
    (Finset.mem_range.mpr hm))

/-- A species with `‖q i‖ < 1` is rarely to the right of a distant cut, whatever is there. -/
private theorem eventually_pvbsCutWeight_le_of_lt_one {i : Fin n} (hq0 : q i ≠ 0) (hq : ‖q i‖ < 1)
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ K : ℕ in atTop, ∀ M, ∀ S B : Finset (Fin n), B ⊆ S → i ∈ B →
      pvbsCutWeight q K M S B ≤ δ * pvbsPartitionFn q (K + M) S := by
  have hr0 : 0 < ‖q i‖ ^ 2 := by positivity
  have hr : ‖q i‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) hq two_ne_zero
  have hm : 0 < min 1 (‖q i‖ ^ 2) ^ n := pow_pos (lt_min zero_lt_one hr0) n
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr).mul_const (1 - ‖q i‖ ^ 2)⁻¹
  rw [zero_mul] at ht
  filter_upwards [ht.eventually_le_const (mul_pos hδ hm), eventually_gt_atTop n]
    with K hK hn M S B hB hi
  have hG := one_le_geom_sum hr0.le (m := K + M - n) (by omega)
  refine le_of_mul_le_of_le (mul_pos hm (zero_lt_one.trans_le hG)) (pvbsPartitionFn_nonneg q _ S)
    (pvbsCutWeight_le_of_mem K M hB hi) ?_
  have hgM : ∑ x ∈ Finset.range M, (‖q i‖ ^ 2) ^ x ≤ (1 - ‖q i‖ ^ 2)⁻¹ := by
    rw [geom_sum_eq hr.ne, ← neg_div_neg_eq, neg_sub, neg_sub, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (by linarith)) (sub_le_self _ (by positivity))
  calc _ ≤ (‖q i‖ ^ 2) ^ K * (1 - ‖q i‖ ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hgM (by positivity)
    _ ≤ δ * min 1 (‖q i‖ ^ 2) ^ n := hK
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hm.le hG) hδ.le

/-- A species with `‖q i‖ ≤ 1` is rarely among the last `M` sites of a long chain. -/
private theorem eventually_pvbsCutWeight_le_of_le_one {i : Fin n} (hq0 : q i ≠ 0) (hq : ‖q i‖ ≤ 1)
    {M : ℕ} (hM : n ≤ M) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ K : ℕ in atTop, ∀ S B : Finset (Fin n), B ⊆ S →
      i ∈ B → pvbsCutWeight q K M S B ≤ δ * pvbsPartitionFn q (K + M) S := by
  have hr0 : 0 < ‖q i‖ ^ 2 := by positivity
  have hr : ‖q i‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hq
  have hm : 0 < min 1 (‖q i‖ ^ 2) ^ n := pow_pos (lt_min zero_lt_one hr0) n
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (mul_pos hδ hm)
  filter_upwards [ht.eventually_ge_atTop (M : ℝ), eventually_gt_atTop 0] with K hK hK0 S B hB hi
  have hG := one_le_geom_sum hr0.le (m := K + M - n) (by omega)
  refine le_of_mul_le_of_le (mul_pos hm (zero_lt_one.trans_le hG)) (pvbsPartitionFn_nonneg q _ S)
    (pvbsCutWeight_le_of_mem K M hB hi) ?_
  have hgM : ∑ x ∈ Finset.range M, (‖q i‖ ^ 2) ^ x ≤ M := by
    simpa using Finset.sum_le_card_nsmul (Finset.range M) (fun x ↦ (‖q i‖ ^ 2) ^ x) 1
      fun x _ ↦ pow_le_one₀ hr0.le hr
  have hgK : K * (‖q i‖ ^ 2) ^ K ≤ ∑ x ∈ Finset.range (K + M - n), (‖q i‖ ^ 2) ^ x := by
    have h := Finset.card_nsmul_le_sum (Finset.range K) (fun x ↦ (‖q i‖ ^ 2) ^ x) ((‖q i‖ ^ 2) ^ K)
      fun x hx ↦ pow_le_pow_of_le_one hr0.le hr (Finset.mem_range.mp hx).le
    rw [Finset.card_range, nsmul_eq_mul] at h
    exact h.trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.mpr (by omega)) fun _ _ _ ↦ by positivity)
  calc _ ≤ (‖q i‖ ^ 2) ^ K * M := mul_le_mul_of_nonneg_left hgM (by positivity)
    _ ≤ (‖q i‖ ^ 2) ^ K * (δ * min 1 (‖q i‖ ^ 2) ^ n * K) :=
        mul_le_mul_of_nonneg_left hK (by positivity)
    _ = δ * (min 1 (‖q i‖ ^ 2) ^ n * (K * (‖q i‖ ^ 2) ^ K)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgK hm.le) hδ.le

/-- A species with `1 ≤ ‖q i‖` is rarely among the first `K` sites of a long chain. -/
private theorem eventually_pvbsCutWeight_le_of_one_le {i : Fin n} (hq : 1 ≤ ‖q i‖) (K : ℕ)
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ M : ℕ in atTop, ∀ S B : Finset (Fin n), B ⊆ S → i ∈ S → i ∉ B →
      pvbsCutWeight q K M S B ≤ δ * pvbsPartitionFn q (K + M) S := by
  have hr : 1 ≤ ‖q i‖ ^ 2 := one_le_pow₀ hq
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hδ
  filter_upwards [(ht.comp (tendsto_sub_atTop_nat n)).eventually_ge_atTop
    (∑ x ∈ Finset.range K, (‖q i‖ ^ 2) ^ x), eventually_gt_atTop n] with M hM hn S B hB hi hiB
  have hG := one_le_geom_sum (zero_le_one.trans hr) (m := K + M - n) (by omega)
  have h := pvbsCutWeight_le_of_notMem (q := q) K M hB hi hiB
  rw [min_eq_left hr, one_pow, one_mul] at h
  refine le_of_mul_le_of_le (zero_lt_one.trans_le hG) (pvbsPartitionFn_nonneg q _ S) h
    (hM.trans (mul_le_mul_of_nonneg_left ?_ hδ.le))
  have h1 := Finset.card_nsmul_le_sum (Finset.range (K + M - n)) (fun x ↦ (‖q i‖ ^ 2) ^ x) 1
    fun x _ ↦ one_le_pow₀ hr
  rw [Finset.card_range, nsmul_eq_mul, mul_one] at h1
  exact (Nat.cast_le.mpr (show M - n ≤ K + M - n by omega)).trans h1

/-- A species with `1 < ‖q i‖` is rarely to the left of a cut far from the right end, whatever is
there. -/
private theorem eventually_pvbsCutWeight_le_of_one_lt {i : Fin n} (hq : 1 < ‖q i‖)
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ M : ℕ in atTop, ∀ K, ∀ S B : Finset (Fin n), B ⊆ S → i ∈ S → i ∉ B →
      pvbsCutWeight q K M S B ≤ δ * pvbsPartitionFn q (K + M) S := by
  have hr : 1 < ‖q i‖ ^ 2 := one_lt_pow₀ hq two_ne_zero
  have ht := ((tendsto_pow_atTop_atTop_of_one_lt hr).comp (tendsto_sub_atTop_nat (n + 1))
    ).const_mul_atTop (mul_pos hδ (sub_pos.mpr hr))
  filter_upwards [ht.eventually_ge_atTop 1, eventually_gt_atTop n] with M hM hn K S B hB hi hiB
  have hG := one_le_geom_sum (zero_le_one.trans hr.le) (m := K + M - n) (by omega)
  have h := pvbsCutWeight_le_of_notMem (q := q) K M hB hi hiB
  rw [min_eq_left hr.le, one_pow, one_mul] at h
  refine le_of_mul_le_of_le (zero_lt_one.trans_le hG) (pvbsPartitionFn_nonneg q _ S) h ?_
  have h1 : (‖q i‖ ^ 2) ^ (K + (M - (n + 1))) ≤
      ∑ x ∈ Finset.range (K + M - n), (‖q i‖ ^ 2) ^ x :=
    Finset.single_le_sum (f := fun x ↦ (‖q i‖ ^ 2) ^ x) (fun _ _ ↦ by positivity)
      (Finset.mem_range.mpr (by omega))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 hδ.le)
  rw [geom_sum_eq hr.ne', div_le_iff₀ (sub_pos.mpr hr), pow_add]
  calc _ ≤ (‖q i‖ ^ 2) ^ K * 1 := by linarith
    _ ≤ (‖q i‖ ^ 2) ^ K * (δ * (‖q i‖ ^ 2 - 1) * (‖q i‖ ^ 2) ^ (M - (n + 1))) :=
        mul_le_mul_of_nonneg_left hM (by positivity)
    _ = _ := by ring

/-! ### Expectation values of local observables -/

/-- The expectation value `⟨ψ_N(S), A ψ_N(S)⟩ / ‖ψ_N(S)‖²` of an observable `A` on the `L` sites
`a, …, a + L - 1` in the PVBS vector `ψ_N(S)` (arXiv:1212.3718, Section 3.2, display before
`prop:ThermoLimits`). -/
noncomputable def pvbsWindowExpectation (q : Fin n → ℂ) (η : Fin n → Fin n → ℂ) {L : ℕ}
    (A : Matrix (Cfg (n + 1) L) (Cfg (n + 1) L) ℂ) {N a : ℕ} (h : a + L ≤ N)
    (S : Finset (Fin n)) : ℂ :=
  ⟪ψOpen q η N S, toEuclideanLin (placeAlong (chainWindow a h) A) (ψOpen q η N S)⟫_ℂ /
    (‖ψOpen q η N S‖ ^ 2 : ℝ)

private theorem inner_self_eq_ofReal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x : E) : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_pow]
  exact inner_self_eq_norm_sq_to_K x

/-- The expectation value is at most the operator norm. -/
theorem norm_pvbsWindowExpectation_le {L : ℕ} (A : Matrix (Cfg (n + 1) L) (Cfg (n + 1) L) ℂ)
    {N a : ℕ} (h : a + L ≤ N) (S : Finset (Fin n)) :
    ‖pvbsWindowExpectation q η A h S‖ ≤ ‖toEuclideanCLM (n := Cfg (n + 1) L) (𝕜 := ℂ) A‖ := by
  rw [pvbsWindowExpectation, norm_div, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  refine div_le_of_le_mul₀ (sq_nonneg _) (norm_nonneg _) ((norm_inner_le_norm _ _).trans ?_)
  have h1 := ((toEuclideanCLM (n := Cfg (n + 1) N) (𝕜 := ℂ)
    (placeAlong (X := fun _ ↦ Fin (n + 1)) (chainWindow a h) A)).le_opNorm (ψOpen q η N S)).trans
    (mul_le_mul_of_nonneg_right (norm_toEuclideanCLM_placeAlong_chainWindow_le h A)
      (norm_nonneg _))
  calc _ ≤ ‖ψOpen q η N S‖ * (_ * ‖ψOpen q η N S‖) :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = _ := by ring

private theorem inner_eq_mul_pvbsWindowExpectation {L : ℕ}
    (A : Matrix (Cfg (n + 1) L) (Cfg (n + 1) L) ℂ) {N a : ℕ} (h : a + L ≤ N) (S : Finset (Fin n)) :
    ⟪ψOpen q η N S, toEuclideanLin (placeAlong (chainWindow a h) A) (ψOpen q η N S)⟫_ℂ =
      (‖ψOpen q η N S‖ ^ 2 : ℝ) * pvbsWindowExpectation q η A h S := by
  rcases eq_or_ne (ψOpen q η N S) 0 with h0 | h0
  · simp [h0]
  · rw [pvbsWindowExpectation, mul_div_cancel₀]
    exact Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr h0))

/-- An expectation value on a chain cut in two, when the observable is diagonal in the distribution
of the species over the two parts. -/
private theorem norm_expectation_cut_sub_le (hη : IsPVBSExchangePhase η) {K M : ℕ}
    {S : Finset (Fin n)} {O : MSpace n (K + M) →ₗ[ℂ] MSpace n (K + M)} {e : Finset (Fin n) → ℂ}
    {C δ ρ : ℝ} {z : ℂ} (hδ0 : 0 ≤ δ) (hρ0 : 0 ≤ ρ) (h0 : ψOpen q η (K + M) S ≠ 0)
    (hC : ∀ B, ‖e B‖ ≤ C) (hz : ‖z‖ ≤ C)
    (he : ∀ B ⊆ S, ∀ B' ⊆ S,
      ⟪pvbsMultiAppendVec (ψOpen q η K (S \ B)) (ψOpen q η M B),
        O (pvbsMultiAppendVec (ψOpen q η K (S \ B')) (ψOpen q η M B'))⟫_ℂ =
      if B = B' then
        (‖ψOpen q η K (S \ B)‖ ^ 2 : ℝ) * (‖ψOpen q η M B‖ ^ 2 : ℝ) * e B else 0)
    (hδ : ∀ B ⊆ S, ‖e B - z‖ ≤ ρ ∨
      pvbsCutWeight q K M S B ≤ δ * pvbsPartitionFn q (K + M) S) :
    ‖⟪ψOpen q η (K + M) S, O (ψOpen q η (K + M) S)⟫_ℂ / (‖ψOpen q η (K + M) S‖ ^ 2 : ℝ) -
      z‖ ≤ S.powerset.card * (δ * (2 * C)) + ρ := by
  have hZ := norm_sq_pvbsMultiOpenGroundState q hη (K + M) S
  have hnorm (B : Finset (Fin n)) : ‖pvbsSplitCoeff q η K (S \ B) B •
      pvbsMultiAppendVec (ψOpen q η K (S \ B)) (ψOpen q η M B)‖ ^ 2 = pvbsCutWeight q K M S B := by
    rw [norm_smul, mul_pow, norm_pvbsSplitCoeff hη, norm_pvbsMultiAppendVec, mul_pow,
      norm_sq_pvbsMultiOpenGroundState q hη, norm_sq_pvbsMultiOpenGroundState q hη, ← mul_assoc,
      pvbsCutWeight]
  rw [← hZ] at hδ
  rw [pvbsMultiOpenGroundState_append_decomp q η K M S] at h0 hδ ⊢
  refine norm_expectation_sub_le hδ0 hρ0 h0 (fun B _ B' _ hne ↦ ?_) (fun B hB B' hB' hne ↦ ?_)
    (fun B hB ↦ ?_) hC hz fun B hB ↦ ?_
  · rw [inner_smul_left, inner_smul_right, inner_pvbsMultiAppendVec,
      inner_pvbsMultiOpenGroundState_eq_zero q _ M hne, mul_zero, mul_zero, mul_zero]
  · rw [map_smul, inner_smul_left, inner_smul_right,
      he B (Finset.mem_powerset.mp hB) B' (Finset.mem_powerset.mp hB'), ite_eq_right hne, mul_zero,
      mul_zero]
  · rw [map_smul, inner_smul_left, inner_smul_right,
      he B (Finset.mem_powerset.mp hB) B (Finset.mem_powerset.mp hB), ite_eq_left rfl, norm_smul,
      norm_pvbsMultiAppendVec, ← mul_assoc, Complex.conj_mul']
    push_cast
    ring
  · rw [hnorm]
    exact hδ B (Finset.mem_powerset.mp hB)

/-- Cutting to the right of the observable. -/
private theorem pvbsWindowExpectation_left_cut (hη : IsPVBSExchangePhase η) {L : ℕ}
    (A : Matrix (Cfg (n + 1) L) (Cfg (n + 1) L) ℂ) {K M a : ℕ} (h : a + L ≤ K)
    {S : Finset (Fin n)} {δ ρ : ℝ} {z : ℂ} (hδ0 : 0 ≤ δ) (hρ0 : 0 ≤ ρ)
    (h0 : ψOpen q η (K + M) S ≠ 0) (hz : ‖z‖ ≤ ‖toEuclideanCLM (n := Cfg (n + 1) L) (𝕜 := ℂ) A‖)
    (hδ : ∀ B ⊆ S, ‖pvbsWindowExpectation q η A h (S \ B) - z‖ ≤ ρ ∨
      pvbsCutWeight q K M S B ≤ δ * pvbsPartitionFn q (K + M) S) :
    ‖pvbsWindowExpectation q η A (h.trans (Nat.le_add_right K M)) S -
      z‖ ≤
        S.powerset.card * (δ * (2 * ‖toEuclideanCLM (n := Cfg (n + 1) L) (𝕜 := ℂ) A‖)) + ρ := by
  refine norm_expectation_cut_sub_le (e := fun B ↦ pvbsWindowExpectation q η A h (S \ B)) hη hδ0
    hρ0 h0 (fun B ↦ norm_pvbsWindowExpectation_le A h _) hz (fun B _ B' _ ↦ ?_) hδ
  rw [place_append_left A h, inner_pvbsMultiAppendVec]
  split_ifs with hB
  · subst hB
    rw [inner_eq_mul_pvbsWindowExpectation A h, inner_self_eq_ofReal]
    ring
  · rw [inner_pvbsMultiOpenGroundState_eq_zero q _ M hB, mul_zero]

/-- Cutting to the left of the observable. -/
private theorem pvbsWindowExpectation_right_cut (hη : IsPVBSExchangePhase η) {L : ℕ}
    (A : Matrix (Cfg (n + 1) L) (Cfg (n + 1) L) ℂ) {K M a : ℕ} (h : a + L ≤ M)
    (h' : K + a + L ≤ K + M)
    {S : Finset (Fin n)} {δ ρ : ℝ} {z : ℂ} (hδ0 : 0 ≤ δ) (hρ0 : 0 ≤ ρ)
    (h0 : ψOpen q η (K + M) S ≠ 0) (hz : ‖z‖ ≤ ‖toEuclideanCLM (n := Cfg (n + 1) L) (𝕜 := ℂ) A‖)
    (hδ : ∀ B ⊆ S, ‖pvbsWindowExpectation q η A h B - z‖ ≤ ρ ∨
      pvbsCutWeight q K M S B ≤ δ * pvbsPartitionFn q (K + M) S) :
    ‖pvbsWindowExpectation q η A h' S -
      z‖ ≤
        S.powerset.card * (δ * (2 * ‖toEuclideanCLM (n := Cfg (n + 1) L) (𝕜 := ℂ) A‖)) + ρ := by
  refine norm_expectation_cut_sub_le (e := fun B ↦ pvbsWindowExpectation q η A h B) hη hδ0 hρ0 h0
    (fun B ↦ norm_pvbsWindowExpectation_le A h _) hz (fun B hB B' hB' ↦ ?_) hδ
  rw [place_append_right A h, inner_pvbsMultiAppendVec]
  split_ifs with hBB
  · subst hBB
    rw [inner_eq_mul_pvbsWindowExpectation A h, inner_self_eq_ofReal]
    ring
  · rw [inner_pvbsMultiOpenGroundState_eq_zero q _ K fun hs ↦ hBB ?_, zero_mul]
    rw [← Finset.sdiff_sdiff_eq_self hB, hs, Finset.sdiff_sdiff_eq_self hB']

/-- Without particles the expectation value is that of the product vacuum. -/
theorem pvbsWindowExpectation_empty {L : ℕ} (A : Matrix (Cfg (n + 1) L) (Cfg (n + 1) L) ℂ)
    {N a : ℕ} (h : a + L ≤ N) : pvbsWindowExpectation q η A h ∅ = A 0 0 := by
  classical
  have hψ : ψOpen q η N ∅ = EuclideanSpace.single 0 1 := by
    ext σ
    have hσ : (NoDuplicateSpecies σ ∧ pvbsSpeciesSet σ = ∅) ↔ σ = 0 := by
      refine ⟨fun hs ↦ funext fun x ↦ ?_, fun hs ↦ ?_⟩
      · by_contra hx
        obtain ⟨i, hi⟩ := Fin.exists_succ_eq.mpr hx
        have : i ∈ pvbsSpeciesSet σ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hi.symm⟩
        simp [hs.2] at this
      · subst hs
        exact ⟨fun _ _ hx ↦ absurd rfl hx, by
          ext i; simp [pvbsSpeciesSet, (Fin.succ_ne_zero i).symm]⟩
    simp only [pvbsMultiOpenGroundState, hσ, PiLp.single_apply]
    split_ifs with h0
    · subst h0
      simp [pvbsMultiWeight, pvbsMultiExtParam]
    · rfl
  rw [pvbsWindowExpectation, hψ, EuclideanSpace.inner_single_left, PiLp.norm_single, norm_one]
  have h1 : toEuclideanLin (placeAlong (X := fun _ ↦ Fin (n + 1)) (chainWindow a h) A)
      (EuclideanSpace.single 0 1) 0 = A 0 0 := by
    change (placeAlong (X := fun _ ↦ Fin (n + 1)) _ A *ᵥ _) _ = _
    rw [placeAlong_mulVec_apply, Finset.sum_eq_single 0 (fun c _ hc ↦ ?_) (by simp)]
    · have : Function.extend (chainWindow a h) (0 : Cfg (n + 1) L) (0 : Cfg (n + 1) N) = 0 := by
        funext x
        by_cases hx : ∃ u, chainWindow a h u = x
        · obtain ⟨u, rfl⟩ := hx
          exact (chainWindow a h).injective.extend_apply _ _ u
        · exact Function.extend_apply' _ _ _ hx
      rw [this]
      simp
    · have h2 : (EuclideanSpace.single (0 : Cfg (n + 1) N) (1 : ℂ) : MSpace n N)
          (Function.extend (chainWindow a h) c 0) = 0 := by
        rw [PiLp.single_apply, ite_eq_right]
        refine fun h0 ↦ hc (funext fun u ↦ ?_)
        rw [← (chainWindow a h).injective.extend_apply c (0 : Cfg (n + 1) N) u, h0]
        rfl
      exact mul_eq_zero_of_right _ h2
  simp [h1]

/-- The weights that the estimates below neglect contribute at most `ε / 2`. -/
private theorem exists_weight {L : ℕ} (A : Matrix (Cfg (n + 1) L) (Cfg (n + 1) L) ℂ) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ S : Finset (Fin n), S.powerset.card *
      (δ * (2 * ‖toEuclideanCLM (n := Cfg (n + 1) L) (𝕜 := ℂ) A‖)) ≤ ε / 2 := by
  have hC : 0 ≤ ‖toEuclideanCLM (n := Cfg (n + 1) L) (𝕜 := ℂ) A‖ := norm_nonneg _
  generalize ‖toEuclideanCLM (n := Cfg (n + 1) L) (𝕜 := ℂ) A‖ = C at *
  refine ⟨ε / 2 / (2 ^ n * (2 * C + 1)), by positivity, fun S ↦ ?_⟩
  have hc : (S.powerset.card : ℝ) ≤ 2 ^ n := by
    rw [Finset.card_powerset]
    push_cast
    exact pow_le_pow_right₀ one_le_two ((Finset.card_le_univ S).trans (by simp))
  calc _ ≤ 2 ^ n * (ε / 2 / (2 ^ n * (2 * C + 1)) * (2 * C)) := by gcongr
    _ = ε / 2 * ((2 * C) / (2 * C + 1)) := by field_simp
    _ ≤ ε / 2 := mul_le_of_le_one_right (by positivity)
        ((div_le_one (by positivity)).mpr (by linarith))

private theorem ne_zero_of_le (hq0 : ∀ i, q i ≠ 0) (hη : IsPVBSExchangePhase η) {N : ℕ}
    (hN : n ≤ N) (S : Finset (Fin n)) : ψOpen q η N S ≠ 0 :=
  pvbsMultiOpenGroundState_ne_zero hq0 hη ((Finset.card_le_univ S).trans (by simpa using hN))

variable (hq0 : ∀ i, q i ≠ 0) (hη : IsPVBSExchangePhase η)
include hq0 hη

/-- **Left edge.** For an observable `A` with a fixed number `x` of sites to its left, the
expectation values in `ψ(S)` and in `ψ(S_L)`, `S_L = {i ∈ S : ‖q i‖ < 1}`, have the same limiting
behaviour as the number `y` of sites to its right tends to infinity. arXiv:1212.3718,
`prop:ThermoLimits`, second display. -/
theorem tendsto_pvbsWindowExpectation_left_edge (S : Finset (Fin n)) {L : ℕ}
    (A : Matrix (Cfg (n + 1) L) (Cfg (n + 1) L) ℂ) (x : ℕ) :
    Tendsto (fun y : ℕ ↦ pvbsWindowExpectation q η A (Nat.le_add_right (x + L) y) S -
      pvbsWindowExpectation q η A (Nat.le_add_right (x + L) y) (S.filter (‖q ·‖ < 1)))
      atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hc⟩ := exists_weight (n := n) A (half_pos hε)
  obtain ⟨m, hm⟩ := (eventually_all.mpr fun i : Fin n ↦ eventually_imp_distrib_left.mpr fun h ↦
    eventually_pvbsCutWeight_le_of_lt_one (hq0 i) h hδ).exists_forall_of_atTop
  obtain ⟨M₀, hM₀⟩ := (eventually_all.mpr fun i : Fin n ↦ eventually_imp_distrib_left.mpr fun h ↦
    eventually_pvbsCutWeight_le_of_one_le (q := q) (i := i) h (x + L + m) hδ).exists_forall_of_atTop
  filter_upwards [eventually_ge_atTop (m + M₀ + n)] with y hy
  obtain ⟨M, rfl⟩ : ∃ M, y = m + M := ⟨y - m, by omega⟩
  have hK : x + L ≤ x + L + m := Nat.le_add_right _ _
  have key (T : Finset (Fin n)) (hT : T.filter (‖q ·‖ < 1) = S.filter (‖q ·‖ < 1)) :
      ‖pvbsWindowExpectation q η A (hK.trans (Nat.le_add_right _ M)) T -
        pvbsWindowExpectation q η A hK (S.filter (‖q ·‖ < 1))‖ ≤ ε / 4 := by
    refine (pvbsWindowExpectation_left_cut hη A hK hδ.le le_rfl
      (ne_zero_of_le hq0 hη (by omega) T) (norm_pvbsWindowExpectation_le A hK _)
      fun B hB ↦ ?_).trans (by linarith [hc T])
    by_cases h1 : ∃ i ∈ B, ‖q i‖ < 1
    · obtain ⟨i, hi, hlt⟩ := h1
      exact Or.inr (hm _ (by omega) i hlt M T B hB hi)
    by_cases h2 : ∃ i ∈ T, i ∉ B ∧ 1 ≤ ‖q i‖
    · obtain ⟨i, hi, hiB, hle⟩ := h2
      exact Or.inr (hM₀ _ (by omega) i hle T B hB hi hiB)
    push Not at h1 h2
    refine Or.inl (le_of_eq ?_)
    rw [show T \ B = S.filter (‖q ·‖ < 1) from ?_, sub_self, norm_zero]
    rw [← hT]
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_filter]
    exact ⟨fun h ↦ ⟨h.1, h2 i h.1 h.2⟩, fun h ↦ ⟨h.1, fun hi ↦ (h1 i hi).not_gt h.2⟩⟩
  have h1 := key S rfl
  have h2 := key (S.filter (‖q ·‖ < 1)) (by simp [Finset.filter_filter])
  rw [norm_sub_rev] at h2
  rw [dist_zero_right]
  simp only [← Nat.add_assoc]
  exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1 h2)).trans_lt (by linarith)

/-- **Right edge.** For an observable `A` with a fixed number `y` of sites to its right, the
expectation values in `ψ(S)` and in `ψ(S_R)`, `S_R = {i ∈ S : 1 < ‖q i‖}`, have the same limiting
behaviour as the number `x` of sites to its left tends to infinity. arXiv:1212.3718,
`prop:ThermoLimits`, third display. -/
theorem tendsto_pvbsWindowExpectation_right_edge (S : Finset (Fin n)) {L : ℕ}
    (A : Matrix (Cfg (n + 1) L) (Cfg (n + 1) L) ℂ) (y : ℕ) :
    Tendsto (fun x : ℕ ↦ pvbsWindowExpectation q η A (Nat.le_add_right (x + L) y) S -
      pvbsWindowExpectation q η A (Nat.le_add_right (x + L) y) (S.filter (1 < ‖q ·‖)))
      atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hc⟩ := exists_weight (n := n) A (half_pos hε)
  obtain ⟨m, hm⟩ := (eventually_all.mpr fun i : Fin n ↦ eventually_imp_distrib_left.mpr fun h ↦
    eventually_pvbsCutWeight_le_of_one_lt (q := q) (i := i) h hδ).exists_forall_of_atTop
  have hnM : n ≤ m + n + L + y := by omega
  obtain ⟨K₀, hK₀⟩ := (eventually_all.mpr fun i : Fin n ↦ eventually_imp_distrib_left.mpr fun h ↦
    eventually_pvbsCutWeight_le_of_le_one (hq0 i) h hnM hδ).exists_forall_of_atTop
  filter_upwards [eventually_ge_atTop (K₀ + (m + n))] with x hx
  obtain ⟨K, rfl⟩ : ∃ K, x = K + (m + n) := ⟨x - (m + n), by omega⟩
  have hM : m + n + L ≤ m + n + L + y := Nat.le_add_right _ _
  have hN : K + (m + n + L + y) = K + (m + n) + L + y := by omega
  have h' : K + (m + n) + L ≤ K + (m + n + L + y) := by omega
  have key (T : Finset (Fin n)) (hT : T.filter (1 < ‖q ·‖) = S.filter (1 < ‖q ·‖)) :
      ‖pvbsWindowExpectation q η A h' T -
        pvbsWindowExpectation q η A hM (S.filter (1 < ‖q ·‖))‖ ≤ ε / 4 := by
    refine (pvbsWindowExpectation_right_cut hη A hM h' hδ.le le_rfl
      (ne_zero_of_le hq0 hη (by omega) T) (norm_pvbsWindowExpectation_le A hM _)
      fun B hB ↦ ?_).trans (by linarith [hc T])
    by_cases h1 : ∃ i ∈ B, ‖q i‖ ≤ 1
    · obtain ⟨i, hi, hle⟩ := h1
      exact Or.inr (hK₀ K (by omega) i hle T B hB hi)
    by_cases h2 : ∃ i ∈ T, i ∉ B ∧ 1 < ‖q i‖
    · obtain ⟨i, hi, hiB, hlt⟩ := h2
      exact Or.inr (hm _ (by omega) i hlt K T B hB hi hiB)
    push Not at h1 h2
    refine Or.inl (le_of_eq ?_)
    rw [show B = S.filter (1 < ‖q ·‖) from ?_, sub_self, norm_zero]
    rw [← hT]
    ext i
    simp only [Finset.mem_filter]
    exact ⟨fun h ↦ ⟨hB h, h1 i h⟩, fun h ↦ by_contra fun hi ↦ (h2 i h.1 hi).not_gt h.2⟩
  have h1 := key S rfl
  have h2 := key (S.filter (1 < ‖q ·‖)) (by simp [Finset.filter_filter])
  rw [norm_sub_rev] at h2
  have h3 := ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1 h2)).trans_lt
    (by linarith : ε / 4 + ε / 4 < ε)
  rw [dist_zero_right]
  have cast (N : ℕ) (e : K + (m + n + L + y) = N) (h : K + (m + n) + L ≤ N)
      (T : Finset (Fin n)) :
      pvbsWindowExpectation q η A h' T = pvbsWindowExpectation q η A h T := by
    subst e
    rfl
  rwa [cast _ hN (Nat.le_add_right _ _), cast _ hN (Nat.le_add_right _ _)] at h3

/-- **Bulk.** As the numbers `x` and `y` of sites to the left and to the right of an observable `A`
tend to infinity independently, its expectation value in `ψ(S)` tends to its expectation value
`A 0 0` in the product vacuum. arXiv:1212.3718, `prop:ThermoLimits`, first display. -/
theorem tendsto_pvbsWindowExpectation_bulk (S : Finset (Fin n)) {L : ℕ}
    (A : Matrix (Cfg (n + 1) L) (Cfg (n + 1) L) ℂ) :
    Tendsto (fun p : ℕ × ℕ ↦ pvbsWindowExpectation q η A (Nat.le_add_right (p.1 + L) p.2) S)
      (atTop ×ˢ atTop) (𝓝 (A 0 0)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hc⟩ := exists_weight (n := n) A (half_pos hε)
  have hright : ∀ᶠ y : ℕ in atTop, n ≤ y ∧ ∀ i : Fin n, 1 < ‖q i‖ → ∀ K, ∀ S B : Finset (Fin n),
      B ⊆ S → i ∈ S → i ∉ B → pvbsCutWeight q K y S B ≤ δ * pvbsPartitionFn q (K + y) S :=
    (eventually_ge_atTop n).and (eventually_all.mpr fun i ↦ eventually_imp_distrib_left.mpr fun h ↦
      eventually_pvbsCutWeight_le_of_one_lt h hδ)
  have hleft : ∀ᶠ x : ℕ in atTop, ∀ T : Finset (Fin n), T.filter (1 < ‖q ·‖) = ∅ →
      ‖pvbsWindowExpectation q η A (le_refl (x + L)) T - A 0 0‖ ≤ ε / 2 := by
    refine eventually_all.mpr fun T ↦ eventually_imp_distrib_left.mpr fun hT ↦ ?_
    filter_upwards [Metric.tendsto_nhds.mp
      (tendsto_pvbsWindowExpectation_right_edge hq0 hη T A 0) (ε / 2) (half_pos hε)] with x hx
    rw [dist_zero_right, hT, pvbsWindowExpectation_empty] at hx
    exact hx.le
  have hz : ‖A 0 0‖ ≤ ‖toEuclideanCLM (n := Cfg (n + 1) L) (𝕜 := ℂ) A‖ := by
    rw [← pvbsWindowExpectation_empty (q := q) (η := η) A (le_of_eq (Nat.zero_add L))]
    exact norm_pvbsWindowExpectation_le A _ _
  filter_upwards [hleft.prod_mk hright] with p hp
  rw [dist_eq_norm]
  refine (pvbsWindowExpectation_left_cut hη A (le_refl (p.1 + L)) hδ.le (half_pos hε).le
    (ne_zero_of_le hq0 hη (hp.2.1.trans (Nat.le_add_left _ _)) S) hz
    fun B hB ↦ ?_).trans_lt (by linarith [hc S] : _ < ε)
  by_cases h : ∃ i ∈ S, i ∉ B ∧ 1 < ‖q i‖
  · obtain ⟨i, hi, hiB, hlt⟩ := h
    exact Or.inr (hp.2.2 i hlt _ S B hB hi hiB)
  · push Not at h
    refine Or.inl (hp.1 _ (Finset.filter_eq_empty_iff.mpr fun i hi ↦ not_lt.mpr ?_))
    exact h i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2

end Cut

/-! ### Asymptotics of the norms -/

/-- The asymptotics of the norms, in terms of the partition function. -/
private theorem exists_tendsto_pvbsPartitionFn_div {q : Fin n → ℂ} (hq0 : ∀ i, q i ≠ 0)
    (hq : ∀ i, ‖q i‖ ≠ 1) (S : Finset (Fin n)) : ∃ C : ℝ, 0 < C ∧
    Tendsto (fun N : ℕ ↦ pvbsPartitionFn q N S / ∏ i ∈ S with 1 < ‖q i‖, ‖q i‖ ^ (2 * N))
      atTop (𝓝 C) := by
  let R (T : Finset (Fin n)) : Finset (Fin n) := T.filter (1 < ‖q ·‖)
  let w (N : ℕ) (T : Finset (Fin n)) : ℝ := ∏ i ∈ T, ‖q i‖ ^ (2 * N)
  let X (N : ℕ) (T : Finset (Fin n)) : ℝ := pvbsPartitionFn q N T / w N (R T)
  have hw (N T) : 0 < w N T := Finset.prod_pos fun i _ ↦ pow_pos (norm_pos_iff.mpr (hq0 i)) _
  let c (i : Fin n) : ℝ := |‖q i‖ ^ 2 - 1|⁻¹
  -- the scaled norms are bounded
  have hbdd (N : ℕ) (T : Finset (Fin n)) : X N T ≤ ∏ i ∈ T, c i := by
    rw [div_le_iff₀ (hw N _)]
    induction T using Finset.induction_on with
    | empty => simp [pvbsPartitionFn_empty, w, R]
    | @insert i T hi ih =>
      refine (pvbsPartitionFn_insert_le q N hi).trans ?_
      have hsum : ∑ x : Fin N, (‖q i‖ ^ 2) ^ x.val ≤
          c i * if 1 < ‖q i‖ then ‖q i‖ ^ (2 * N) else 1 := by
        have h1 : ‖q i‖ ^ 2 ≠ 1 := fun h ↦ hq i ((pow_eq_one_iff_of_nonneg (norm_nonneg _)
          two_ne_zero).mp h)
        have h2 : 0 ≤ (‖q i‖ ^ 2) ^ N := by positivity
        rw [Fin.sum_univ_eq_sum_range (fun x ↦ (‖q i‖ ^ 2) ^ x), geom_sum_eq h1, pow_mul]
        split_ifs with h
        · have h3 : 0 < ‖q i‖ ^ 2 - 1 := sub_pos.mpr (one_lt_pow₀ h two_ne_zero)
          rw [div_eq_inv_mul, show c i = (‖q i‖ ^ 2 - 1)⁻¹ by simp only [c, abs_of_pos h3]]
          exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr h3.le)
        · have h3 : ‖q i‖ ^ 2 - 1 < 0 := sub_neg.mpr (pow_lt_one₀ (norm_nonneg _)
            (lt_of_le_of_ne (not_lt.mp h) (hq i)) two_ne_zero)
          rw [show c i = (-(‖q i‖ ^ 2 - 1))⁻¹ by simp only [c, abs_of_neg h3], ← neg_div_neg_eq,
            div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (by linarith))
      refine (mul_le_mul hsum ih (pvbsPartitionFn_nonneg q N T) (mul_nonneg (by positivity)
        (by split_ifs <;> positivity))).trans_eq ?_
      simp only [w, R, Finset.prod_insert hi, Finset.prod_filter]
      ring
  -- monotone in the length for species of one kind
  have hstep (T : Finset (Fin n)) (hT : R T = ∅ ∨ R T = T) : Monotone fun N ↦ X N T := by
    refine monotone_nat_of_le_succ fun N ↦ ?_
    rcases hT with hT | hT
    · simp only [X, hT, w, Finset.prod_empty, div_one]
      exact pvbsPartitionFn_le_succ q N T
    · simp only [X, hT]
      rw [div_le_div_iff₀ (hw _ _) (hw _ _)]
      have h := pvbsCutWeight_le (q := q) 1 N (Finset.Subset.refl T)
      rw [pvbsCutWeight, Finset.sdiff_self, pvbsPartitionFn_empty, mul_one, add_comm 1 N] at h
      have h2 : w (N + 1) T = (∏ j ∈ T, (‖q j‖ ^ 2) ^ 1) * w N T := by
        simp only [w, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ by ring
      rw [h2, ← mul_assoc, mul_comm (pvbsPartitionFn q N T)]
      exact mul_le_mul_of_nonneg_right h (hw N T).le
  have hlim (T : Finset (Fin n)) (hT : R T = ∅ ∨ R T = T) :
      ∃ C : ℝ, 0 < C ∧ Tendsto (fun N ↦ X N T) atTop (𝓝 C) := by
    have ht := tendsto_atTop_ciSup (hstep T hT) ⟨_, Set.forall_mem_range.mpr fun N ↦ hbdd N T⟩
    exact ⟨_, (div_pos (pvbsPartitionFn_pos hq0 (Finset.card_le_univ T)) (hw _ _)).trans_le
      ((hstep T hT).ge_of_tendsto ht _), ht⟩
  have hRL : R (S \ R S) = ∅ := by
    ext i
    simp only [R, Finset.mem_filter, Finset.mem_sdiff, Finset.notMem_empty, iff_false]
    exact fun h ↦ h.1.2 ⟨h.1.1, h.2⟩
  have hRR : R (R S) = R S := by simp [R, Finset.filter_filter]
  obtain ⟨C₁, hC₁, h₁⟩ := hlim (S \ R S) (Or.inl hRL)
  obtain ⟨C₂, hC₂, h₂⟩ := hlim (R S) (Or.inr hRR)
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, ?_⟩
  have hhalf : Tendsto (fun N : ℕ ↦ N / 2) atTop atTop := Nat.tendsto_div_const_atTop two_ne_zero
  have hhalf' : Tendsto (fun N : ℕ ↦ N - N / 2) atTop atTop :=
    tendsto_atTop_mono (fun N ↦ by omega) hhalf
  refine tendsto_of_tendsto_of_dist ((h₁.comp hhalf).mul (h₂.comp hhalf')) ?_
  set P := ∏ i ∈ S, c i with hP
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun i _ ↦ by positivity
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hδ : 0 < ε / (2 * (2 ^ S.card * P + 1)) := by positivity
  filter_upwards [hhalf.eventually (eventually_all.mpr fun i ↦ eventually_imp_distrib_left.mpr
    fun h ↦ eventually_pvbsCutWeight_le_of_lt_one (hq0 i) h hδ),
    hhalf'.eventually (eventually_all.mpr fun i ↦ eventually_imp_distrib_left.mpr
    fun h ↦ eventually_pvbsCutWeight_le_of_one_lt (q := q) (i := i) h hδ)] with N hK hM
  have hN : N / 2 + (N - N / 2) = N := by omega
  change dist (dist (X (N / 2) (S \ R S) * X (N - N / 2) (R S)) (X N S)) 0 < ε
  generalize N / 2 = K at *
  generalize N - K = M at *
  subst hN
  have hZ := pvbsPartitionFn_nonneg q (K + M) S
  have hsplit : X (K + M) S - X K (S \ R S) * X M (R S) =
      (∑ B ∈ S.powerset.erase (R S), pvbsCutWeight q K M S B) / w (K + M) (R S) := by
    have h := Finset.add_sum_erase S.powerset (fun B ↦ pvbsCutWeight q K M S B)
      (Finset.mem_powerset.mpr (Finset.filter_subset (1 < ‖q ·‖) S))
    rw [show ∑ B ∈ S.powerset, pvbsCutWeight q K M S B = pvbsPartitionFn q (K + M) S from
      (pvbsPartitionFn_add q K M S).symm] at h
    have hwK : ∏ j ∈ R S, (‖q j‖ ^ 2) ^ K = w K (R S) :=
      Finset.prod_congr rfl fun _ _ ↦ (pow_mul _ _ _).symm
    have hwKM : w (K + M) (R S) = w K (R S) * w M (R S) := by
      simp only [w, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ by ring
    have h1 := (hw K (R S)).ne'
    have h2 := (hw M (R S)).ne'
    have hc : pvbsCutWeight q K M S (R S) =
        w K (R S) * pvbsPartitionFn q K (S \ R S) * pvbsPartitionFn q M (R S) := by
      rw [pvbsCutWeight, hwK]
    have hs := eq_sub_of_add_eq' h
    rw [hs]
    simp only [X, hRL, hRR, hwKM]
    rw [show w K ∅ = 1 from Finset.prod_empty, show Finset.filter (1 < ‖q ·‖) S = R S from rfl,
      hc]
    field_simp
  have hle : ∑ B ∈ S.powerset.erase (R S), pvbsCutWeight q K M S B ≤
      2 ^ S.card * (ε / (2 * (2 ^ S.card * P + 1)) * pvbsPartitionFn q (K + M) S) := by
    refine (Finset.sum_le_card_nsmul _ _
      (ε / (2 * (2 ^ S.card * P + 1)) * pvbsPartitionFn q (K + M) S) fun B hB ↦ ?_).trans ?_
    · have hBS := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hB)
      by_cases h : ∃ i ∈ B, ‖q i‖ < 1
      · obtain ⟨i, hi, hlt⟩ := h
        exact hK i hlt M S B hBS hi
      · push Not at h
        obtain ⟨i, hiS, hiB, hlt⟩ : ∃ i ∈ S, i ∉ B ∧ 1 < ‖q i‖ := by
          by_contra hcon
          push Not at hcon
          refine Finset.ne_of_mem_erase hB (Finset.Subset.antisymm (fun i hi ↦ Finset.mem_filter.mpr
            ⟨hBS hi, lt_of_le_of_ne (h i hi) (hq i).symm⟩) fun i hi ↦ ?_)
          obtain ⟨hiS, hlt⟩ := Finset.mem_filter.mp hi
          by_contra hiB
          exact hlt.not_ge (hcon i hiS hiB)
        exact hM i hlt K S B hBS hiS hiB
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (Finset.card_erase_le).trans (Finset.card_powerset S).le
  have hnn : 0 ≤ ∑ B ∈ S.powerset.erase (R S), pvbsCutWeight q K M S B :=
    Finset.sum_nonneg fun B _ ↦ pvbsCutWeight_nonneg K M S B
  rw [dist_zero_right, Real.norm_of_nonneg dist_nonneg, dist_comm, Real.dist_eq, hsplit,
    abs_of_nonneg (div_nonneg hnn (hw _ _).le)]
  calc _ ≤ 2 ^ S.card * (ε / (2 * (2 ^ S.card * P + 1)) * pvbsPartitionFn q (K + M) S) /
        w (K + M) (R S) := div_le_div_of_nonneg_right hle (hw _ _).le
    _ = 2 ^ S.card * (ε / (2 * (2 ^ S.card * P + 1))) * X (K + M) S := by simp only [X]; ring
    _ ≤ 2 ^ S.card * (ε / (2 * (2 ^ S.card * P + 1))) * P :=
        mul_le_mul_of_nonneg_left (hbdd _ S) (by positivity)
    _ = ε * ((2 ^ S.card * P) / (2 * (2 ^ S.card * P + 1))) := by ring
    _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr
        (by nlinarith [mul_nonneg (pow_nonneg zero_le_two S.card : (0 : ℝ) ≤ 2 ^ S.card) hP0])) hε
    _ = ε := mul_one ε
/-- **Asymptotics of the norms.** If `‖q i‖ ≠ 1` for all `i`, then `‖ψ_N(S)‖² = Z_N(S)` divided by
`∏_{i ∈ S, 1 < ‖q i‖} ‖q i‖ ^ (2 N)` tends to a positive constant. arXiv:1212.3718, `lma:norms`; the
condition `‖q i‖ ≠ 1` is the one of the preceding lemma there, on whose transfer-operator spectrum
the proof in the source rests, and is necessary: a single species with `‖q i‖ = 1` has
`‖ψ_N‖² = N`. -/
theorem exists_tendsto_norm_sq_pvbsMultiOpenGroundState_div {q : Fin n → ℂ}
    {η : Fin n → Fin n → ℂ} (hη : IsPVBSExchangePhase η) (hq0 : ∀ i, q i ≠ 0)
    (hq : ∀ i, ‖q i‖ ≠ 1) (S : Finset (Fin n)) : ∃ C : ℝ, 0 < C ∧
    Tendsto (fun N : ℕ ↦ ‖ψOpen q η N S‖ ^ 2 / ∏ i ∈ S with 1 < ‖q i‖, ‖q i‖ ^ (2 * N))
      atTop (𝓝 C) := by
  simpa only [norm_sq_pvbsMultiOpenGroundState q hη] using
    exists_tendsto_pvbsPartitionFn_div hq0 hq S

end MPSTensor
