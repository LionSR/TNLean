/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.TensorProduct.CyclicInsertion
public import QICLean.Channel.Dilation.ChronologicalGarbage
public import TNLean.MPS.Tensor.VaryingBond.OpenMPS
import TNLean.MPS.Tensor.OpenMPS.ProductReplacement
import QICLean.Algebra.Matrix.RankOneFactorization
import TNLean.MPS.Tensor.OpenMPS.IntervalSlice

/-!
# Products of consecutive copies on a chain

The sites of a chain of length `K * L` are grouped into `K` consecutive blocks
of length `L`. The product of block vectors is defined on these literal site
coordinates, rather than identified with a tensor product by an assumption.

Source: Schuch, Wolf, Verstraete, and Cirac, arXiv:0705.0292v2,
`paper_v2.tex`, lines 421–479.

It also contains the following results.

* `TNLean.MPS.AreaLaw.IsOpenMPS.copyProduct_factor`,
  `TNLean.MPS.AreaLaw.IsOpenMPS.exists_unit_copy_product_overlap_ge`: MPS bond bounds for factors of
  a block product.
-/

@[expose] public section

open ManyBody (interval mem_interval)

section CopyProduct

noncomputable section

open ManyBody (cutMatrix)

namespace TNLean.MPS.AreaLaw

variable {K L q : ℕ}

/-- Configurations on consecutive blocks, in the order `L * i + j`. -/
def copyConfigurationEquiv (K L q : ℕ) :
    (Fin (K * L) → Fin q) ≃ (Fin K → Fin L → Fin q) where
  toFun σ i j := σ (finProdFinEquiv (i, j))
  invFun τ s := τ (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2
  left_inv σ := funext fun s ↦ congrArg σ (finProdFinEquiv.apply_symm_apply s)
  right_inv τ := by funext i j; simp

/-- The product of the supplied block vectors on `K * L` consecutive sites. -/
def copyProduct (η : Fin K → EuclideanSpace ℂ (Fin L → Fin q)) :
    EuclideanSpace ℂ (Fin (K * L) → Fin q) :=
  WithLp.toLp 2 fun σ ↦ EuclideanSpace.piTensor η (copyConfigurationEquiv K L q σ)

/-- The norm of a block product is the product of the block norms. -/
theorem norm_copyProduct (η : Fin K → EuclideanSpace ℂ (Fin L → Fin q)) :
    ‖copyProduct η‖ = ∏ i, ‖η i‖ := by
  rw [← EuclideanSpace.norm_piTensor η]
  simp only [EuclideanSpace.norm_eq]
  congr 1
  exact Equiv.sum_comp (copyConfigurationEquiv K L q)
    (fun σ ↦ ‖EuclideanSpace.piTensor η σ‖ ^ 2)

/-- A site lies before a copy boundary exactly when its block does. -/
private theorem copySite_mem_interval_iff (i : Fin K) (j : Fin L) (t : ℕ) :
    finProdFinEquiv (i, j) ∈ interval (K * L) 0 (t * L) ↔ i.val < t := by
  simp only [mem_interval, Nat.zero_le, true_and]
  change j.val + L * i.val < t * L ↔ i.val < t
  constructor
  · intro h
    by_contra hi
    have ht : t ≤ i.val := Nat.le_of_not_gt hi
    linarith [Nat.mul_le_mul_right L ht]
  · intro hi
    have ht : i.val + 1 ≤ t := hi
    linarith [Nat.mul_le_mul_right L ht, j.isLt]

/-- A literal block product factors at every boundary between copies.
Source: arXiv:0705.0292v2, lines 421–470. -/
theorem copyProduct_factors_at_boundary
    (η : Fin K → EuclideanSpace ℂ (Fin L → Fin q)) (t : ℕ) :
    ∃ (a : EuclideanSpace ℂ
        (ManyBody.RegionConfig (fun _ ↦ Fin q) (interval (K * L) 0 (t * L))))
      (b : EuclideanSpace ℂ
        ((i : {i : Fin (K * L) // i ∉ interval (K * L) 0 (t * L)}) → Fin q)),
      ManyBody.cutVector (interval (K * L) 0 (t * L)) (copyProduct η) =
        Matrix.euclideanTensorVector a b := by
  classical
  let a : EuclideanSpace ℂ
      (ManyBody.RegionConfig (fun _ ↦ Fin q) (interval (K * L) 0 (t * L))) :=
    WithLp.toLp 2 fun σ ↦ ∏ i : Fin K, if h : i.val < t then
      η i (fun j ↦ σ ⟨finProdFinEquiv (i, j), (copySite_mem_interval_iff i j t).mpr h⟩)
    else 1
  let b : EuclideanSpace ℂ
      ((i : {i : Fin (K * L) // i ∉ interval (K * L) 0 (t * L)}) → Fin q) :=
    WithLp.toLp 2 fun σ ↦ ∏ i : Fin K, if h : i.val < t then 1 else
      η i (fun j ↦ σ ⟨finProdFinEquiv (i, j),
        fun hm ↦ h ((copySite_mem_interval_iff i j t).mp hm)⟩)
  refine ⟨a, b, ?_⟩
  ext xy
  change (∏ i : Fin K, η i (fun j ↦
    (ManyBody.cutEquiv (fun _ ↦ Fin q) (interval (K * L) 0 (t * L))).symm xy
      (finProdFinEquiv (i, j)))) = _
  change _ = a xy.1 * b xy.2
  dsimp only [a, b]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  by_cases h : i.val < t
  · simp only [dite_eq_left h, mul_one]
    apply congrArg (η i)
    funext j
    exact ManyBody.cutEquiv_symm_apply_mem (X := fun _ ↦ Fin q) xy.1 xy.2
      ((copySite_mem_interval_iff i j t).mpr h)
  · simp only [dite_eq_right h, one_mul]
    apply congrArg (η i)
    funext j
    exact ManyBody.cutEquiv_symm_apply_not_mem (X := fun _ ↦ Fin q) xy.1 xy.2
      (fun hm ↦ h ((copySite_mem_interval_iff i j t).mp hm))

/-- Inner products of literal block products factor over the blocks. -/
theorem inner_copyProduct (η θ : Fin K → EuclideanSpace ℂ (Fin L → Fin q)) :
    inner ℂ (copyProduct η) (copyProduct θ) = ∏ i, inner ℂ (η i) (θ i) := by
  rw [← EuclideanSpace.inner_piTensor η θ]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  exact Equiv.sum_comp (copyConfigurationEquiv K L q)
    (fun σ ↦ EuclideanSpace.piTensor θ σ * star (EuclideanSpace.piTensor η σ))

/-- Against a literal product target, a normalized MPS admits a replacement with
rank at most one at every copy boundary and with no smaller overlap.
Source: arXiv:0705.0292v2, lines 421–470. -/
theorem IsOpenMPS.exists_rank_one_at_copy_boundaries {D : ℕ}
    {ψ : EuclideanSpace ℂ (Fin (K * L) → Fin q)}
    (hψ : IsOpenMPS (K * L) q D (fun x ↦ ψ x)) (hnorm : ‖ψ‖ = 1)
    (η : Fin K → EuclideanSpace ℂ (Fin L → Fin q)) :
    ∃ χ : EuclideanSpace ℂ (Fin (K * L) → Fin q),
      IsOpenMPS (K * L) q D (fun x ↦ χ x) ∧ ‖χ‖ = 1 ∧
      ‖inner ℂ (copyProduct η) ψ‖ ≤ ‖inner ℂ (copyProduct η) χ‖ ∧
      (∀ j, (cutMatrix (interval (K * L) 0 j) χ).rank ≤
        (cutMatrix (interval (K * L) 0 j) ψ).rank) ∧
      ∀ t ≤ K, (cutMatrix (interval (K * L) 0 (t * L)) χ).rank ≤ 1 := by
  classical
  let S := (Finset.range (K + 1)).image (fun t ↦ t * L)
  have hf : ∀ k ∈ S,
      ∃ a b, ManyBody.cutVector (interval (K * L) 0 k) (copyProduct η) =
        Matrix.euclideanTensorVector a b := by
    intro k hk
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hk
    exact copyProduct_factors_at_boundary η t
  obtain ⟨χ, hm, hn, ho, hr, hb⟩ := hψ.exists_rank_one_at_product_cuts hnorm S hf
  refine ⟨χ, hm, hn, ho, hr, fun t ht ↦ hb (t * L) ?_⟩
  exact Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by omega), rfl⟩

/-- Join two chain configurations at one numbered cut. -/
private def spliceSites {T q : ℕ} (k : ℕ) (σ τ : Fin T → Fin q) : Fin T → Fin q :=
  fun i ↦ if i.val < k then σ i else τ i

/-- A cut matrix entry is the coefficient of the corresponding joined configuration. -/
private theorem cutMatrix_restrictions {T q : ℕ} (ψ : EuclideanSpace ℂ (Fin T → Fin q))
    (k : ℕ) (σ τ : Fin T → Fin q) :
    cutMatrix (interval T 0 k) ψ (fun i ↦ σ i.val) (fun i ↦ τ i.val) =
      ψ (spliceSites k σ τ) := by
  rw [ManyBody.cutMatrix_apply]
  apply congrArg ψ
  funext i
  by_cases hi : i.val < k
  · rw [ManyBody.cutEquiv_symm_apply_mem _ _ (mem_interval.mpr ⟨Nat.zero_le _, hi⟩)]
    simp [spliceSites, hi]
  · rw [ManyBody.cutEquiv_symm_apply_not_mem _ _ (fun h ↦ hi (mem_interval.mp h).2)]
    simp [spliceSites, hi]

/-- A rank-one physical cut gives the cross-multiplication identity for joined words. -/
private theorem cross_mul_eq_of_cut_rank_le_one {T q : ℕ} (ψ : EuclideanSpace ℂ (Fin T → Fin q))
    (k : ℕ) (hk : (cutMatrix (interval T 0 k) ψ).rank ≤ 1) (σ τ : Fin T → Fin q) :
    ψ σ * ψ τ = ψ (spliceSites k σ τ) * ψ (spliceSites k τ σ) := by
  have hc := Matrix.cross_mul_eq_of_rank_le_one (cutMatrix (interval T 0 k) ψ) hk
    (fun i ↦ σ i.val) (fun i ↦ τ i.val) (fun i ↦ σ i.val) (fun i ↦ τ i.val)
  have hself : ∀ x : Fin T → Fin q, spliceSites k x x = x := by
    intro x
    funext i
    simp [spliceSites]
  simpa only [cutMatrix_restrictions, hself] using hc

/-- Joining configurations at a physical block boundary agrees with joining their blocks. -/
private theorem spliceSites_blockConfig {K L q : ℕ} (n : ℕ)
    (x y : Fin K → Fin L → Fin q) :
    spliceSites (n * L) ((copyConfigurationEquiv K L q).symm x)
      ((copyConfigurationEquiv K L q).symm y) =
      (copyConfigurationEquiv K L q).symm (EuclideanSpace.spliceBlocks n x y) := by
  funext s
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective s
  have hboundary := copySite_mem_interval_iff i j n
  simp only [mem_interval, Nat.zero_le, true_and] at hboundary
  simp only [spliceSites, copyConfigurationEquiv, Equiv.coe_fn_symm_mk,
    Equiv.symm_apply_apply, EuclideanSpace.spliceBlocks, hboundary]
  split <;> rfl

/-- A unit chain vector with rank-one cuts at every copy boundary is a literal
product of normalized block vectors. The block length may be zero.
Source: arXiv:0705.0292v2, lines 421–470. -/
theorem exists_unit_block_factors {K L q : ℕ} (hK : 0 < K)
    (ψ : EuclideanSpace ℂ (Fin (K * L) → Fin q)) (hψ : ‖ψ‖ = 1)
    (hcuts : ∀ n, 0 < n → n < K → (cutMatrix (interval (K * L) 0 (n * L)) ψ).rank ≤ 1) :
    ∃ u : Fin K → EuclideanSpace ℂ (Fin L → Fin q),
      (∀ i, ‖u i‖ = 1) ∧ ψ = copyProduct u := by
  let Ψ : EuclideanSpace ℂ (Fin K → Fin L → Fin q) :=
    WithLp.toLp 2 fun x ↦ ψ ((copyConfigurationEquiv K L q).symm x)
  have hn : ‖Ψ‖ = 1 := by
    calc
      ‖Ψ‖ = ‖ψ‖ := by
        simp only [EuclideanSpace.norm_eq]
        congr 1
        exact Equiv.sum_comp (copyConfigurationEquiv K L q).symm (fun σ ↦ ‖ψ σ‖ ^ 2)
      _ = 1 := hψ
  have hr : ∀ n, (cutMatrix (interval (K * L) 0 (n * L)) ψ).rank ≤ 1 := by
    intro n
    by_cases hn0 : n = 0
    · subst n
      rw [Nat.zero_mul]
      exact rank_cutMatrix_zero_le ψ
    · by_cases hnK : n < K
      · exact hcuts n (Nat.pos_of_ne_zero hn0) hnK
      · exact rank_cutMatrix_le_one_of_le (Nat.mul_le_mul_right L (Nat.le_of_not_gt hnK)) ψ
  have hc : ∀ n x y, Ψ x * Ψ y =
      Ψ (EuclideanSpace.spliceBlocks n x y) * Ψ (EuclideanSpace.spliceBlocks n y x) := by
    intro n x y
    have h := cross_mul_eq_of_cut_rank_le_one ψ (n * L) (hr n)
      ((copyConfigurationEquiv K L q).symm x) ((copyConfigurationEquiv K L q).symm y)
    rw [spliceSites_blockConfig, spliceSites_blockConfig] at h
    exact h
  obtain ⟨u, hu, hfactor⟩ := EuclideanSpace.exists_unit_factors_of_cross_mul hK Ψ hn hc
  refine ⟨u, hu, ?_⟩
  ext σ
  have h := congrArg (fun z ↦ z ((copyConfigurationEquiv K L q) σ)) hfactor
  change EuclideanSpace.piTensor u ((copyConfigurationEquiv K L q) σ) =
    ψ ((copyConfigurationEquiv K L q).symm ((copyConfigurationEquiv K L q) σ)) at h
  rw [Equiv.symm_apply_apply] at h
  exact h.symm

end TNLean.MPS.AreaLaw

end

end CopyProduct

section CopyMPSFactor

/-!
## MPS bond bounds for factors of a block product

A nonzero block factor is recovered, up to a nonzero scalar, by fixing one
configuration in each other block. The interval-slice rank bound therefore
preserves the original MPS bond dimension.

Source: Schuch, Wolf, Verstraete, and Cirac, arXiv:0705.0292v2,
`paper_v2.tex`, lines 436–470.
-/

namespace TNLean.MPS.AreaLaw

variable {K L q : ℕ}

/-- Inserting an interval in block coordinates changes exactly one block. -/
private theorem copyConfigurationEquiv_insertInterval
    (σ : Fin K → Fin L → Fin q) (i : Fin K) (x : Fin L → Fin q) :
    copyConfigurationEquiv K L q
      (insertInterval (i.val * L) ((copyConfigurationEquiv K L q).symm σ) x) =
        Function.update σ i x := by
  classical
  funext j k
  change insertInterval (i.val * L) ((copyConfigurationEquiv K L q).symm σ) x
    (finProdFinEquiv (j, k)) = Function.update σ i x j k
  by_cases hji : j = i
  · subst j
    have hm : i.val * L ≤ (finProdFinEquiv (i, k)).val ∧
        (finProdFinEquiv (i, k)).val < i.val * L + L := by
      change i.val * L ≤ k.val + L * i.val ∧ k.val + L * i.val < i.val * L + L
      constructor <;> nlinarith [k.isLt]
    simp only [insertInterval, dite_eq_left hm, Function.update_self]
    apply congrArg x
    apply Fin.ext
    change k.val + L * i.val - i.val * L = k.val
    simp [Nat.mul_comm]
  · have hm : ¬(i.val * L ≤ (finProdFinEquiv (j, k)).val ∧
        (finProdFinEquiv (j, k)).val < i.val * L + L) := by
      change ¬(i.val * L ≤ k.val + L * j.val ∧ k.val + L * j.val < i.val * L + L)
      intro ⟨ha, hb⟩
      have hne : j.val ≠ i.val := fun h ↦ hji (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hj | hj
      · linarith [Nat.mul_le_mul_right L (show j.val + 1 ≤ i.val from hj), k.isLt]
      · nlinarith [Nat.mul_le_mul_right L (show i.val + 1 ≤ j.val from hj)]
    rw [insertInterval, dite_eq_right hm, Function.update_of_ne hji]
    change σ (finProdFinEquiv.symm (finProdFinEquiv (j, k))).1
      (finProdFinEquiv.symm (finProdFinEquiv (j, k))).2 = σ j k
    rw [finProdFinEquiv.symm_apply_apply]

/-- Fixing all other blocks leaves one block times their coefficient product. -/
private theorem intervalSlice_copyProduct
    (η : Fin K → EuclideanSpace ℂ (Fin L → Fin q))
    (σ : Fin K → Fin L → Fin q) (i : Fin K) (x : Fin L → Fin q) :
    intervalSlice (copyProduct η) (i.val * L) ((copyConfigurationEquiv K L q).symm σ) x =
      (∏ j ∈ Finset.univ.erase i, η j (σ j)) * η i x := by
  classical
  change EuclideanSpace.piTensor η
    (copyConfigurationEquiv K L q
      (insertInterval (i.val * L) ((copyConfigurationEquiv K L q).symm σ) x)) = _
  rw [copyConfigurationEquiv_insertInterval, EuclideanSpace.piTensor_apply]
  rw [← Finset.prod_erase_mul Finset.univ
    (fun j ↦ η j (Function.update σ i x j)) (Finset.mem_univ i)]
  simp only [Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

/-- Every normalized factor of a product MPS has the same bond bound.
Source: arXiv:0705.0292v2, lines 436–470. No positivity assumption on the bond
bound or local dimension is needed. -/
theorem IsOpenMPS.copyProduct_factor {D : ℕ}
    {η : Fin K → EuclideanSpace ℂ (Fin L → Fin q)}
    (hψ : IsOpenMPS (K * L) q D (fun x ↦ copyProduct η x))
    (hη : ∀ i, ‖η i‖ = 1) (i : Fin K) :
    IsOpenMPS L q D (fun x ↦ η i x) := by
  classical
  have hex : ∀ j, ∃ σ, η j σ ≠ 0 := by
    intro j
    exact Function.ne_iff.mp
      ((WithLp.ofLp_eq_zero (x := η j)).not.mpr
        (norm_ne_zero_iff.mp (by rw [hη j]; norm_num)))
  choose σ hσ using hex
  have ha : i.val * L + L ≤ K * L := by
    simpa [Nat.add_mul] using Nat.mul_le_mul_right L i.isLt
  exact hψ.of_intervalSlice_eq_mul (i.val * L) ha
    ((copyConfigurationEquiv K L q).symm σ) (η i)
    (∏ j ∈ Finset.univ.erase i, η j (σ j))
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hσ j)
    (intervalSlice_copyProduct η σ i)

/-- A normalized MPS approximating a block product can be replaced by a product
of normalized MPS block factors of the same bond bound, with no smaller overlap.
Source: arXiv:0705.0292v2, lines 421–470. No optimal approximant is assumed. -/
theorem IsOpenMPS.exists_unit_copy_product_overlap_ge {D : ℕ}
    {ψ : EuclideanSpace ℂ (Fin (K * L) → Fin q)}
    (hψ : IsOpenMPS (K * L) q D (fun x ↦ ψ x)) (hnorm : ‖ψ‖ = 1) (hK : 0 < K)
    (η : Fin K → EuclideanSpace ℂ (Fin L → Fin q)) :
    ∃ θ : Fin K → EuclideanSpace ℂ (Fin L → Fin q),
      (∀ i, ‖θ i‖ = 1) ∧ (∀ i, IsOpenMPS L q D (fun x ↦ θ i x)) ∧
      ‖inner ℂ (copyProduct η) ψ‖ ≤ ‖inner ℂ (copyProduct η) (copyProduct θ)‖ := by
  obtain ⟨χ, hm, hn, ho, _, hb⟩ := hψ.exists_rank_one_at_copy_boundaries hnorm η
  obtain ⟨θ, hθ, heq⟩ := exists_unit_block_factors hK χ hn (fun n _ hnK ↦ hb n hnK.le)
  rw [heq] at hm ho
  exact ⟨θ, hθ, fun i ↦ hm.copyProduct_factor hθ i, ho⟩

end TNLean.MPS.AreaLaw

end CopyMPSFactor
