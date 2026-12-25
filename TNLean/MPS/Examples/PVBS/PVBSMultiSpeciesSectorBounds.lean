/-
Copyright (c) 2026 Sirui Lu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
module

public import TNLean.MPS.Examples.PVBS.PVBSMultiSpeciesDecoupling
public import QICLean.Analysis.Projection.CoordinateRangeProjector
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import TNLean.Algebra.InstanceShortcuts
import QICLean.ManyBody.Hamiltonian.LocalTermTranslates
import QICLean.ManyBody.Hamiltonian.FrustrationFree

/-!
# Active-Volume Subspaces, Suffix Projections, and Duplicate-Sector Bounds for Multi-Species PVBS

This module defines the active-volume prefix and suffix ground subspaces for the open-chain
`n`-species PVBS Hamiltonian (`pvbsMultiOpenLeftGroundSpace` and `pvbsMultiOpenTailGroundSpace`),
characterizes their elements fiberwise, computes the exact action of the suffix ground projection
on concatenated and snoc'd multi-species ground states, and establishes the exponential martingale
overlap bound on every duplicate-species sector (`norm_sq_starProjection_tailGroundSpace_dup_le`).

## References

- S. Bachmann and B. Nachtergaele, "Product Vacua with Boundary States",
  Phys. Rev. B 86, 035149 (2012), arXiv:1112.4097.
- S. Bachmann and B. Nachtergaele, "Product Vacua with Boundary States and the Classification of
  Gapped Phases", Comm. Math. Phys. 329, 509-544 (2014), arXiv:1212.3718, Section 3.
-/

@[expose] public section

noncomputable section

namespace MPSTensor

open scoped BigOperators InnerProductSpace ComplexOrder Matrix
open ManyBody
open Matrix (toEuclideanLin)
open LinearMap (ker)
open Finset (univ)

open scoped PVBS

variable {n : ℕ}

/-- Prefix ground subspace `U = ker H_{[0, M)}` inside `MSpace n (M + 1)`, consisting of states
annihilated by all open-chain bonds strictly to the left of the last site `M`. -/
def pvbsMultiOpenLeftGroundSpace (q : Fin n → ℂ) (η : Fin n → Fin n → ℂ) (M : ℕ) :
    Submodule ℂ (MSpace n (M + 1)) :=
  ker (toEuclideanLin ((Hopen q η (M + 1)).restrict fun k => k.val + 1 < M).hamiltonian)

/-- Suffix ground subspace `V = ker H_{[K, K + L)}` inside `MSpace n (K + L)`, consisting of states
annihilated by all open-chain bonds supported inside the last `L` sites. -/
def pvbsMultiOpenTailGroundSpace (q : Fin n → ℂ) (η : Fin n → Fin n → ℂ) (K L : ℕ) :
    Submodule ℂ (MSpace n (K + L)) :=
  ker (toEuclideanLin
    ((Hopen q η (K + L)).restrict fun k => K ≤ k.val ∧ k.val + 1 < K + L).hamiltonian)

/-- Explicit uniform constant in the exponential active-volume martingale C3 bound for a nonzero
noncritical parameter vector `q : Fin n → ℂ`. -/
def pvbsMultiC3Const (q : Fin n → ℂ) : ℝ :=
  let Cgt := pvbsGapDenomSum q * pvbsBoundaryScale q
  let Cdec := 2 * (n : ℝ) ^ 2 * pvbsGapDenomSum q * pvbsBoundaryScale q ^ 2
  let Cerr := (2 : ℝ) ^ n * Cgt + 2 * Cdec
  (2 : ℝ) ^ n * Cgt + 34 * (n : ℝ) * pvbsBoundaryScale q + 32 * Cerr ^ 2 + 16 * Cdec ^ 2 +
    pvbsBoundaryScale q + Cgt

theorem pvbsMultiC3Const_nonneg (q : Fin n → ℂ) : 0 ≤ pvbsMultiC3Const q := by
  have := pvbsGapDenomSum_nonneg q; have := (pvbsBoundaryScale_pos q).le
  unfold pvbsMultiC3Const; positivity

private theorem pvbsBoundaryScale_le_multiC3Const (q : Fin n → ℂ) :
    pvbsBoundaryScale q ≤ pvbsMultiC3Const q := by
  have := pvbsGapDenomSum_nonneg q; have := (pvbsBoundaryScale_pos q).le
  unfold pvbsMultiC3Const
  exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))

private theorem gapDenomSum_mul_boundaryScale_le_multiC3Const (q : Fin n → ℂ) :
    pvbsGapDenomSum q * pvbsBoundaryScale q ≤ pvbsMultiC3Const q := by
  have := pvbsGapDenomSum_nonneg q; have := (pvbsBoundaryScale_pos q).le
  unfold pvbsMultiC3Const
  exact le_add_of_nonneg_left (by positivity)

/-- Weighted Cauchy-Schwarz inequality `‖∑ a_i d_i‖^2 ≤ (∑ a_i)(∑ a_i ‖d_i‖^2)` for nonnegative
real weights `a_i`. -/
theorem pvbsMulti_norm_sum_real_mul_sq_le {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (d : ι → ℂ) :
    ‖∑ i ∈ s, (a i : ℂ) * d i‖ ^ 2 ≤ (∑ i ∈ s, a i) * (∑ i ∈ s, a i * ‖d i‖ ^ 2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s _) 2).trans ?_
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s ha
    (fun i hi => mul_nonneg (ha i hi) (sq_nonneg _)) fun i _ => ?_
  rw [norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
  exact le_of_eq (by ring)

/-- Fiberwise characterization of the ground space of the bonds inside a block `φ` of consecutive
sites: every slice obtained by fixing the other sites is an open-chain ground state. Here
`glue u τ` is the configuration equal to `τ` on the block and to `u` outside it. -/
private theorem mem_ker_restrict_iff_forall_slice {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}
    (hη : IsPVBSExchangePhase η) {N L a : ℕ} {ι : Type*} {φ : Fin L → Fin N}
    (hφ : ∀ x, (φ x).val = a + x.val) {glue : ι → Cfg (n + 1) L → Cfg (n + 1) N}
    (hglue : ∀ u τ x, glue u τ (φ x) = τ x)
    (hout : ∀ u τ τ' y, y ∉ Set.range φ → glue u τ y = glue u τ' y)
    (hsurj : ∀ σ, ∃ u τ, glue u τ = σ) (p : Fin (N + 1 - 2) → Prop) [DecidablePred p]
    (hp : ∀ k, p k ↔ a ≤ k.val ∧ k.val + 1 < a + L) (v : MSpace n N) :
    v ∈ ker (toEuclideanLin ((Hopen q η N).restrict p).hamiltonian) ↔
      ∀ u, WithLp.toLp 2 (fun τ => v (glue u τ)) ∈
        ker (toEuclideanLin (Hopen q η L).hamiltonian) := by
  have hinj : Function.Injective φ := fun x y h => Fin.ext (by
    have := congrArg Fin.val h; rw [hφ, hφ] at this; omega)
  have hswap (u : ι) (τ : Cfg (n + 1) L) (i j : Fin L) :
      glue u τ ∘ Equiv.swap (φ i) (φ j) = glue u (τ ∘ Equiv.swap i j) := by
    funext y
    by_cases hy : y ∈ Set.range φ
    · obtain ⟨x, rfl⟩ := hy
      rw [Function.comp_apply, hinj.swap_apply, hglue, hglue, Function.comp_apply]
    · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (fun h => hy ⟨i, h.symm⟩)
        (fun h => hy ⟨j, h.symm⟩)]
      exact hout u _ _ y hy
  -- The bond term at `a + j` acts on `glue u τ` as the bond term at `j` acts on `τ`.
  have hterm (k : Fin (N + 1 - 2)) (j : Fin (L + 1 - 2)) (hk : k.val = a + j.val) (u : ι)
      (τ : Cfg (n + 1) L) : toEuclideanLin ((Hopen q η N).term k) v (glue u τ) =
        toEuclideanLin ((Hopen q η L).term j) (WithLp.toLp 2 fun τ => v (glue u τ)) τ := by
    have h0 : (⟨k.val, by omega⟩ : Fin N) = φ ⟨j.val, by omega⟩ := Fin.ext (by rw [hφ, hk])
    have h1 : (⟨k.val + 1, by omega⟩ : Fin N) = φ ⟨j.val + 1, by omega⟩ :=
      Fin.ext (by rw [hφ]; dsimp only; omega)
    rw [toEuclideanLin_pvbsMultiOpenInteraction_term_apply q hη (by omega),
      toEuclideanLin_pvbsMultiOpenInteraction_term_apply q hη (by omega), h0, h1, hswap, hglue,
      hglue]
  rw [Interaction.mem_ker_toEuclideanLin_hamiltonian_restrict_iff
    (posSemidef_pvbsMultiOpenInteraction_term q η N)]
  simp_rw [Interaction.mem_ker_toEuclideanLin_hamiltonian_iff
    (posSemidef_pvbsMultiOpenInteraction_term q η L)]
  constructor
  · intro hv u j
    have hN : a + L ≤ N := by
      have h := j.isLt
      have := (φ ⟨L - 1, by omega⟩).isLt; rw [hφ] at this; dsimp only at this; omega
    ext τ
    let k : Fin (N + 1 - 2) := ⟨a + j.val, by omega⟩
    rw [← hterm k j rfl u τ, hv k ((hp k).mpr (by dsimp only [k]; omega))]; rfl
  · intro hv k hk
    have hk' := (hp k).mp hk
    ext σ; obtain ⟨u, τ, rfl⟩ := hsurj σ
    rw [hterm k ⟨k.val - a, by omega⟩ (by dsimp only; omega) u τ, hv u]; rfl

/-- Fiberwise characterization of `pvbsMultiOpenLeftGroundSpace`: a vector belongs to
`ker H_{[0, M)}` iff every slice at a fixed last-site state `c` belongs to `ker H_M`. -/
theorem mem_pvbsMultiOpenLeftGroundSpace_iff {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}
    (hη : IsPVBSExchangePhase η) (M : ℕ) (v : MSpace n (M + 1)) :
    v ∈ pvbsMultiOpenLeftGroundSpace q η M ↔
      ∀ c : Fin (n + 1), WithLp.toLp 2 (fun τ : Cfg (n + 1) M => v (Fin.snoc τ c)) ∈
        ker (toEuclideanLin (Hopen q η M).hamiltonian) :=
  mem_ker_restrict_iff_forall_slice hη (a := 0) (φ := Fin.castSucc)
    (glue := fun c τ => Fin.snoc τ c) (by simp) (by simp)
    (fun c τ τ' y => Fin.lastCases (by simp) (fun x h => (h ⟨x, rfl⟩).elim) y)
    (fun σ => ⟨σ (Fin.last M), Fin.init σ, Fin.snoc_init_self σ⟩) _ (by simp) v

/-- Fiberwise characterization of the suffix ground subspace `pvbsMultiOpenTailGroundSpace`: a
vector belongs to `ker H_{[K, K + L)}` iff every suffix slice at a fixed prefix `u` belongs to
`ker H_L`. -/
theorem mem_pvbsMultiOpenTailGroundSpace_iff {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}
    (hη : IsPVBSExchangePhase η) (K L : ℕ) (v : MSpace n (K + L)) :
    v ∈ pvbsMultiOpenTailGroundSpace q η K L ↔
      ∀ u : Cfg (n + 1) K, WithLp.toLp 2 (fun τ : Cfg (n + 1) L => v (Fin.append u τ)) ∈
        ker (toEuclideanLin (Hopen q η L).hamiltonian) :=
  mem_ker_restrict_iff_forall_slice hη (φ := Fin.natAdd K) (glue := Fin.append) (by simp)
    (by simp)
    (fun u τ τ' y => Fin.addCases (by simp) (fun x h => (h ⟨x, rfl⟩).elim) y)
    (fun σ => ⟨_, _, Fin.append_castAdd_natAdd⟩) _ (fun _ => Iff.rfl) v

/-- Every open-chain ground state is a combination of the states `ψ_M(T)`. -/
theorem exists_sum_smul_pvbsMultiOpenGroundState_eq {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}
    (hq0 : ∀ i, q i ≠ 0) (hη : IsPVBSExchangePhase η) {M : ℕ} {y : MSpace n M}
    (hy : y ∈ ker (toEuclideanLin (Hopen q η M).hamiltonian)) :
    ∃ a : Finset (Fin n) → ℂ, ∑ T, a T • ψOpen q η M T = y := by
  rw [ker_pvbsMultiOpenInteraction_eq_span hq0 hη] at hy
  refine (Submodule.mem_span_range_iff_exists_fun ℂ).mp (Submodule.span_mono ?_ hy)
  rintro _ ⟨T, rfl⟩
  exact ⟨T.val, rfl⟩

/-- Action of the suffix ground projection on a product state `pvbsMultiAppendVec f g`. -/
theorem starProjection_tailGroundSpace_appendVec {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}
    (hq : ∀ i, q i ≠ 0) (hη : IsPVBSExchangePhase η) {K L : ℕ} (hL : n ≤ L)
    (f : MSpace n K) (g : MSpace n L) :
    (pvbsMultiOpenTailGroundSpace q η K L).starProjection (pvbsMultiAppendVec f g) =
      ∑ B : Finset (Fin n),
        (⟪ψOpen q η L B, g⟫_ℂ / (pvbsPartitionFn q L B : ℂ)) •
          pvbsMultiAppendVec f (ψOpen q η L B) := by
  let V := pvbsMultiOpenTailGroundSpace q η K L
  have hmem : ∀ B : Finset (Fin n), pvbsMultiAppendVec f (ψOpen q η L B) ∈ V := fun B => by
    rw [mem_pvbsMultiOpenTailGroundSpace_iff hη]; intro u
    have h : WithLp.toLp 2 (fun τ => pvbsMultiAppendVec f (ψOpen q η L B) (Fin.append u τ)) =
        f u • ψOpen q η L B := by ext τ; simp [pvbsMultiAppendVec_append]
    rw [h]; exact Submodule.smul_mem _ _ (pvbsMultiOpenGroundState_mem_ker hq hη L B)
  refine Submodule.eq_starProjection_of_mem_orthogonal
    (Submodule.sum_mem _ fun B _ => Submodule.smul_mem _ _ (hmem B)) ?_
  rw [Submodule.mem_orthogonal]; intro z hz
  rw [mem_pvbsMultiOpenTailGroundSpace_iff hη] at hz
  let r : MSpace n L := g - ∑ B : Finset (Fin n),
    (⟪ψOpen q η L B, g⟫_ℂ / (pvbsPartitionFn q L B : ℂ)) • ψOpen q η L B
  have hsub : pvbsMultiAppendVec f g - ∑ B : Finset (Fin n),
        (⟪ψOpen q η L B, g⟫_ℂ / (pvbsPartitionFn q L B : ℂ)) •
          pvbsMultiAppendVec f (ψOpen q η L B) = pvbsMultiAppendVec f r := by
    ext σ; simp only [r, pvbsMultiAppendVec, WithLp.ofLp_toLp, PiLp.sub_apply, WithLp.ofLp_sum,
      Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun _ _ => by ring
  rw [hsub]
  have hr_orth (C : Finset (Fin n)) : ⟪ψOpen q η L C, r⟫_ℂ = 0 := by
    simp only [r, inner_sub_right, inner_sum, inner_smul_right]
    rw [Finset.sum_eq_single C (fun B _ hBC => by
        rw [inner_pvbsMultiOpenGroundState_eq_zero q η L hBC.symm, mul_zero]) (by simp),
      inner_pvbsMultiOpenGroundState_self q hη, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr
        (pvbsPartitionFn_pos hq ((by simpa using C.card_le_univ : C.card ≤ n).trans hL)).ne'),
      sub_self]
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  rw [← (Fin.appendEquiv K L).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun u _ => ?_
  have hinner : ∑ τ : Cfg (n + 1) L,
      pvbsMultiAppendVec f r (Fin.append u τ) * (starRingEnd ℂ) (z (Fin.append u τ)) =
      f u * ⟪WithLp.toLp 2 (fun τ => z (Fin.append u τ)), r⟫_ℂ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_; rw [pvbsMultiAppendVec_append]; ring
  change ∑ τ : Cfg (n + 1) L,
      pvbsMultiAppendVec f r (Fin.append u τ) * (starRingEnd ℂ) (z (Fin.append u τ)) = 0
  rw [hinner]
  obtain ⟨a, ha⟩ := exists_sum_smul_pvbsMultiOpenGroundState_eq hq hη (hz u)
  simp [← ha, sum_inner, inner_smul_left, hr_orth]

/-- Exact suffix projection of `pvbsMultiSnocVec (ψOpen q η (K + l) S) 0`. -/
theorem starProjection_tailGroundSpace_snoc_zero {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}
    (hq : ∀ i, q i ≠ 0) (hη : IsPVBSExchangePhase η) {K l : ℕ} (hl : n ≤ l)
    (S : Finset (Fin n)) :
    (pvbsMultiOpenTailGroundSpace q η K (l + 1)).starProjection
        (pvbsMultiSnocVec (ψOpen q η (K + l) S) 0) =
      ∑ B ∈ S.powerset, (pvbsSplitCoeff q η K (S \ B) B *
        (pvbsPartitionFn q l B : ℂ) / (pvbsPartitionFn q (l + 1) B : ℂ)) •
        pvbsMultiAppendVec (ψOpen q η K (S \ B)) (ψOpen q η (l + 1) B) := by
  have hsplit : pvbsMultiSnocVec (ψOpen q η (K + l) S) 0 = ∑ B ∈ S.powerset,
      pvbsSplitCoeff q η K (S \ B) B •
        pvbsMultiAppendVec (ψOpen q η K (S \ B)) (pvbsMultiSnocVec (ψOpen q η l B) 0) := by
    rw [pvbsMultiOpenGroundState_append_decomp q η K l S]
    simp_rw [← pvbsMultiSnocVec_append_eq]
    ext σ; simp only [pvbsMultiSnocVec, WithLp.ofLp_toLp, WithLp.ofLp_sum, Finset.sum_apply,
      PiLp.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  have hzero (C B : Finset (Fin n)) :
      ⟪∑ a ∈ C, pvbsSplitCoeff q η l (C.erase a) {a} •
          pvbsMultiSnocVec (ψOpen q η l (C.erase a)) a.succ,
        pvbsMultiSnocVec (ψOpen q η l B) 0⟫_ℂ = 0 := by
    rw [sum_inner]; refine Finset.sum_eq_zero fun a _ => ?_
    rw [inner_smul_left, inner_pvbsMultiSnocVec, ite_eq_right (Fin.succ_ne_zero a), mul_zero]
  rw [hsplit, map_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [map_smul, starProjection_tailGroundSpace_appendVec hq hη (by omega)]
  rw [Finset.sum_eq_single B (fun C _ hCB => ?_) (by simp)]
  · rw [pvbsMultiOpenGroundState_snoc_decomp q η l B, inner_add_left, hzero, add_zero,
      inner_pvbsMultiSnocVec, ite_eq_left rfl, inner_pvbsMultiOpenGroundState_self q hη,
      smul_smul, mul_div_assoc]
  · rw [pvbsMultiOpenGroundState_snoc_decomp q η l C, inner_add_left, hzero, add_zero,
      inner_pvbsMultiSnocVec, ite_eq_left rfl,
      inner_pvbsMultiOpenGroundState_eq_zero q η l hCB, zero_div, zero_smul]

/-- Exact suffix projection of `pvbsMultiSnocVec (ψOpen q η (K + l) T) a.succ`. -/
theorem starProjection_tailGroundSpace_snoc_succ {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}
    (hq : ∀ i, q i ≠ 0) (hη : IsPVBSExchangePhase η) {K l : ℕ} (hl : n ≤ l)
    (T : Finset (Fin n)) (a : Fin n) :
    (pvbsMultiOpenTailGroundSpace q η K (l + 1)).starProjection
        (pvbsMultiSnocVec (ψOpen q η (K + l) T) a.succ) =
      ∑ B ∈ (T.erase a).powerset, (pvbsSplitCoeff q η K (T \ B) B *
        (star (pvbsSplitCoeff q η l B {a}) * (pvbsPartitionFn q l B : ℂ)) /
          (pvbsPartitionFn q (l + 1) (insert a B) : ℂ)) •
        pvbsMultiAppendVec (ψOpen q η K (T \ B)) (ψOpen q η (l + 1) (insert a B)) := by
  have hsplit : pvbsMultiSnocVec (ψOpen q η (K + l) T) a.succ = ∑ B ∈ T.powerset,
      pvbsSplitCoeff q η K (T \ B) B •
        pvbsMultiAppendVec (ψOpen q η K (T \ B)) (pvbsMultiSnocVec (ψOpen q η l B) a.succ) := by
    rw [pvbsMultiOpenGroundState_append_decomp q η K l T]
    simp_rw [← pvbsMultiSnocVec_append_eq]
    ext σ; simp only [pvbsMultiSnocVec, WithLp.ofLp_toLp, WithLp.ofLp_sum, Finset.sum_apply,
      PiLp.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  have hinner_succ (C B : Finset (Fin n)) :
      ⟪ψOpen q η (l + 1) C, pvbsMultiSnocVec (ψOpen q η l B) a.succ⟫_ℂ =
        if a ∉ B ∧ C = insert a B then
          star (pvbsSplitCoeff q η l B {a}) * (pvbsPartitionFn q l B : ℂ) else 0 := by
    rw [pvbsMultiOpenGroundState_snoc_decomp q η l C, inner_add_left, inner_pvbsMultiSnocVec,
      ite_eq_right (Fin.succ_ne_zero a).symm, zero_add, sum_inner]
    by_cases haC : a ∈ C
    · rw [Finset.sum_eq_single a (fun b _ hba => by
        rw [inner_smul_left, inner_pvbsMultiSnocVec,
          ite_eq_right (fun h => hba (Fin.succ_injective n h)), mul_zero])
        (fun hnot => absurd haC hnot)]
      rw [inner_smul_left, inner_pvbsMultiSnocVec, ite_eq_left rfl]
      by_cases hCB : C.erase a = B
      · have haB : a ∉ B := hCB ▸ Finset.notMem_erase a C
        have hCeq : C = insert a B := hCB ▸ (Finset.insert_erase haC).symm
        rw [ite_eq_left ⟨haB, hCeq⟩, hCB, inner_pvbsMultiOpenGroundState_self q hη]; rfl
      · rw [inner_pvbsMultiOpenGroundState_eq_zero q η l hCB, mul_zero, ite_eq_right]
        rintro ⟨haB, rfl⟩; exact hCB (Finset.erase_insert haB)
    · rw [Finset.sum_eq_zero fun b hb => by
        rw [inner_smul_left, inner_pvbsMultiSnocVec,
          ite_eq_right (fun h : b.succ = a.succ => haC ((Fin.succ_injective n h) ▸ hb)),
          mul_zero], ite_eq_right]
      rintro ⟨_, rfl⟩; exact haC (Finset.mem_insert_self a B)
  have hterm (B : Finset (Fin n)) :
      (pvbsMultiOpenTailGroundSpace q η K (l + 1)).starProjection
        (pvbsSplitCoeff q η K (T \ B) B •
          pvbsMultiAppendVec (ψOpen q η K (T \ B)) (pvbsMultiSnocVec (ψOpen q η l B) a.succ)) =
      if a ∉ B then
        (pvbsSplitCoeff q η K (T \ B) B *
          (star (pvbsSplitCoeff q η l B {a}) * (pvbsPartitionFn q l B : ℂ)) /
            (pvbsPartitionFn q (l + 1) (insert a B) : ℂ)) •
          pvbsMultiAppendVec (ψOpen q η K (T \ B)) (ψOpen q η (l + 1) (insert a B))
      else 0 := by
    rw [map_smul, starProjection_tailGroundSpace_appendVec hq hη (by omega)]
    by_cases haB : a ∉ B
    · rw [ite_eq_left haB, Finset.sum_eq_single (insert a B) (fun C _ hne => by
          rw [hinner_succ, ite_eq_right fun h => hne h.2, zero_div, zero_smul]) (by simp),
        hinner_succ, ite_eq_left ⟨haB, rfl⟩, smul_smul]; congr 1; ring
    · rw [ite_eq_right haB, Finset.sum_eq_zero fun C _ => by
          rw [hinner_succ, ite_eq_right fun h => haB h.1, zero_div, zero_smul], smul_zero]
  rw [hsplit, map_sum]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  have hpow : T.powerset.filter (fun B => a ∉ B) = (T.erase a).powerset := by
    ext B; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_erase]
  rw [hpow]

/-- Right-localized species migration bound: moving a species `b` with `1 < ‖q b‖` from the prefix
`[0, K)` into the suffix `[K, K + l)` gains a factor of at least `(Cgt * r^(2l))⁻¹`. -/
theorem pvbsMulti_stepGt_bound {q : Fin n → ℂ} {K l : ℕ} (hl : n ≤ l)
    {B A : Finset (Fin n)} {b : Fin n} (hbA : b ∈ A) (hbB : b ∉ B) (hqb : 1 < ‖q b‖) :
    pvbsPartitionFn q K A * pvbsPartitionFn q l B ≤
      (pvbsGapDenomSum q * pvbsBoundaryScale q) * pvbsMultiDecayRate q ^ (2 * l) *
        ((‖q b‖ ^ 2) ^ K * pvbsPartitionFn q K (A.erase b) *
          pvbsPartitionFn q l (insert b B)) := by
  have hqb0 : 0 < ‖q b‖ := zero_lt_one.trans hqb
  have hA1 : pvbsPartitionFn q K A ≤
      (‖q b‖ ^ 2) ^ K / (‖q b‖ ^ 2 - 1) * pvbsPartitionFn q K (A.erase b) := by
    have h1 := pvbsPartitionFn_insert_le q K (Finset.notMem_erase b A)
    rw [Finset.insert_erase hbA] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (geom_sum_le_of_one_lt (by nlinarith only [hqb]) K)
      (pvbsPartitionFn_nonneg q K _))
  have hB2 := pvbsPartitionFn_le_mul_insert_right hbB hqb hl
  have hDq0 := pvbsGapDenomSum_nonneg q
  have hCgt0 : 0 ≤ pvbsGapDenomSum q * pvbsBoundaryScale q :=
    mul_nonneg hDq0 (pvbsBoundaryScale_pos q).le
  have hcoef : (‖q b‖ ^ 2 - 1)⁻¹ * (‖q b‖ ^ (2 * n) * ‖q b‖⁻¹ ^ (2 * l)) ≤
      pvbsGapDenomSum q * pvbsBoundaryScale q * pvbsMultiDecayRate q ^ (2 * l) := by
    rw [← mul_assoc]
    refine mul_le_mul (mul_le_mul (inv_sub_one_le_pvbsGapDenomSum q hqb)
        (norm_pow_le_pvbsBoundaryScale q b) (by positivity) hDq0) ?_ (by positivity) hCgt0
    exact pow_le_pow_left₀ (by positivity) (norm_inv_le_pvbsMultiDecayRate q hqb) _
  have hsub_pos : 0 < ‖q b‖ ^ 2 - 1 := by nlinarith only [hqb]
  have hZK := pvbsPartitionFn_nonneg q K (A.erase b)
  have hZl := pvbsPartitionFn_nonneg q l (insert b B)
  calc pvbsPartitionFn q K A * pvbsPartitionFn q l B
      ≤ ((‖q b‖ ^ 2) ^ K / (‖q b‖ ^ 2 - 1) * pvbsPartitionFn q K (A.erase b)) *
          (‖q b‖ ^ (2 * n) * ‖q b‖⁻¹ ^ (2 * l) * pvbsPartitionFn q l (insert b B)) :=
        mul_le_mul hA1 hB2 (pvbsPartitionFn_nonneg q l B) (by positivity)
    _ = ((‖q b‖ ^ 2 - 1)⁻¹ * (‖q b‖ ^ (2 * n) * ‖q b‖⁻¹ ^ (2 * l))) *
          ((‖q b‖ ^ 2) ^ K * pvbsPartitionFn q K (A.erase b) *
            pvbsPartitionFn q l (insert b B)) := by rw [div_eq_mul_inv]; ring
    _ ≤ pvbsGapDenomSum q * pvbsBoundaryScale q * pvbsMultiDecayRate q ^ (2 * l) *
          ((‖q b‖ ^ 2) ^ K * pvbsPartitionFn q K (A.erase b) *
            pvbsPartitionFn q l (insert b B)) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)

/-- Left-localized boundary weight bound: placing a species `a` with `0 < ‖q a‖ < 1` at the right
endpoint `l` of `[0, l + 1)` carries weight at most `Pq * r^(2l)` relative to `Z_{l+1}(B ∪ {a})`. -/
theorem pvbsMulti_stepLt_bound {q : Fin n → ℂ} (hq0 : ∀ i, q i ≠ 0) {l : ℕ} (hl : n ≤ l)
    {B : Finset (Fin n)} {a : Fin n} (haB : a ∉ B) (hqa : ‖q a‖ < 1) :
    (‖q a‖ ^ 2) ^ l * pvbsPartitionFn q l B ≤
      pvbsBoundaryScale q * pvbsMultiDecayRate q ^ (2 * l) *
        pvbsPartitionFn q (l + 1) (insert a B) := by
  have h3 := (pvbsPartitionFn_le_succ q l B).trans
    (pvbsPartitionFn_le_mul_insert_left (L := l + 1) haB (hq0 a) hqa (by omega))
  calc (‖q a‖ ^ 2) ^ l * pvbsPartitionFn q l B
      ≤ (‖q a‖ ^ 2) ^ l * (‖q a‖⁻¹ ^ (2 * n) * pvbsPartitionFn q (l + 1) (insert a B)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (‖q a‖⁻¹ ^ (2 * n) * (‖q a‖ ^ 2) ^ l) * pvbsPartitionFn q (l + 1) (insert a B) := by ring
    _ ≤ (pvbsBoundaryScale q * pvbsMultiDecayRate q ^ (2 * l)) *
          pvbsPartitionFn q (l + 1) (insert a B) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul (norm_inv_pow_le_pvbsBoundaryScale q a) ?_
          (by positivity) (pvbsBoundaryScale_pos q).le) (pvbsPartitionFn_nonneg q _ _)
        rw [← pow_mul]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pvbsMultiDecayRate q hqa) _

/-- Squared norm of a combination of the orthogonal states `ψ_K(S \ B) ⊗ ψ_L(f B)`, whose
coefficients are those produced by the suffix projection. -/
theorem norm_sq_sum_smul_pvbsMultiAppendVec {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}
    (hq0 : ∀ i, q i ≠ 0) (hη : IsPVBSExchangePhase η) {K L : ℕ} (hL : n ≤ L)
    (S : Finset (Fin n)) {R : Finset (Finset (Fin n))} {f : Finset (Fin n) → Finset (Fin n)}
    (hf : Set.InjOn f R) (z : Finset (Fin n) → ℂ) :
    ‖∑ B ∈ R, (pvbsSplitCoeff q η K (S \ B) B * z B / (pvbsPartitionFn q L (f B) : ℂ)) •
        pvbsMultiAppendVec (ψOpen q η K (S \ B)) (ψOpen q η L (f B))‖ ^ 2 =
      ∑ B ∈ R, (∏ j ∈ B, (‖q j‖ ^ 2) ^ K) * pvbsPartitionFn q K (S \ B) * ‖z B‖ ^ 2 /
        pvbsPartitionFn q L (f B) := by
  rw [norm_sq_sum_of_inner_eq_zero fun B hB C hC hne => by
    rw [inner_smul_left, inner_smul_right, inner_pvbsMultiAppendVec,
      inner_pvbsMultiOpenGroundState_eq_zero q η L fun h => hne (hf hB hC h),
      mul_zero, mul_zero, mul_zero]]
  refine Finset.sum_congr rfl fun B _ => ?_
  have hZ : 0 < pvbsPartitionFn q L (f B) :=
    pvbsPartitionFn_pos hq0 ((by simpa using (f B).card_le_univ : (f B).card ≤ n).trans hL)
  rw [norm_smul, mul_pow, norm_pvbsMultiAppendVec, mul_pow, norm_sq_pvbsMultiOpenGroundState q hη,
    norm_sq_pvbsMultiOpenGroundState q hη, norm_div, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hZ.le, div_pow, mul_pow, norm_pvbsSplitCoeff hη]
  field_simp [hZ.ne']

/-- **Duplicate-sector exponential C3 bound.** For any species set `S`, any duplicate species
`a ∈ S`, and any scalar `c : ℂ`, the suffix ground projection contracts `c • (ψ_M(S) ⊗ |a⟩)` by
at most `pvbsMultiC3Const q * r^(2l)` in squared norm. -/
theorem norm_sq_starProjection_tailGroundSpace_dup_le {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}
    (hq0 : ∀ i, q i ≠ 0) (hq1 : ∀ i, ‖q i‖ ≠ 1) (hη : IsPVBSExchangePhase η)
    {K l : ℕ} (hl : n ≤ l) {S : Finset (Fin n)} {a : Fin n} (haS : a ∈ S) (c : ℂ) :
    ‖(pvbsMultiOpenTailGroundSpace q η K (l + 1)).starProjection
        (c • pvbsMultiSnocVec (ψOpen q η (K + l) S) a.succ)‖ ^ 2 ≤
      pvbsMultiC3Const q * pvbsMultiDecayRate q ^ (2 * l) *
        ‖c • pvbsMultiSnocVec (ψOpen q η (K + l) S) a.succ‖ ^ 2 := by
  classical
  let R := pvbsMultiDecayRate q ^ (2 * l)
  have hR : 0 ≤ R := pow_nonneg (pvbsMultiDecayRate_nonneg q) _
  have hZpos (T : Finset (Fin n)) : 0 < pvbsPartitionFn q (l + 1) T :=
    pvbsPartitionFn_pos hq0 ((by simpa using T.card_le_univ : T.card ≤ n).trans (by omega))
  -- The weight of the splitting of `S` into `S \ B` on the prefix and `B` on the suffix.
  let W (B : Finset (Fin n)) : ℝ :=
    (∏ j ∈ B, (‖q j‖ ^ 2) ^ K) * pvbsPartitionFn q K (S \ B) * pvbsPartitionFn q l B
  have hW (B) : 0 ≤ W B := mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
    (pvbsPartitionFn_nonneg q K _)) (pvbsPartitionFn_nonneg q l _)
  rw [map_smul, norm_smul, norm_smul, mul_pow, mul_pow, ← mul_assoc,
    mul_comm (pvbsMultiC3Const q * _), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [starProjection_tailGroundSpace_snoc_succ hq0 hη hl S a]
  have hinj : Set.InjOn (fun B : Finset (Fin n) => insert a B) (S.erase a).powerset :=
    fun B₁ h₁ B₂ h₂ h => by
      have ha {B} (hB : B ∈ ((S.erase a).powerset : Set (Finset (Fin n)))) : a ∉ B :=
        (Finset.subset_erase.mp (Finset.mem_powerset.mp hB)).2
      simpa [Finset.erase_insert (ha h₁), Finset.erase_insert (ha h₂)] using congrArg (·.erase a) h
  have hnorm_sum : ∑ B ∈ (S.erase a).powerset, (∏ j ∈ B, (‖q j‖ ^ 2) ^ K) *
      pvbsPartitionFn q K (S \ B) *
        ‖star (pvbsSplitCoeff q η l B {a}) * (pvbsPartitionFn q l B : ℂ)‖ ^ 2 /
          pvbsPartitionFn q (l + 1) (insert a B) =
      ∑ B ∈ (S.erase a).powerset, W B * ((‖q a‖ ^ 2) ^ l * pvbsPartitionFn q l B /
        pvbsPartitionFn q (l + 1) (insert a B)) := Finset.sum_congr rfl fun B _ => by
    rw [norm_mul, norm_star, Complex.norm_real, mul_pow, norm_pvbsSplitCoeff hη,
      Finset.prod_singleton, Real.norm_eq_abs, sq_abs]
    dsimp only [W]; ring
  rw [norm_sq_sum_smul_pvbsMultiAppendVec hq0 hη (by omega) S hinj]
  rw [hnorm_sum, norm_pvbsMultiSnocVec, norm_sq_pvbsMultiOpenGroundState q hη, pvbsPartitionFn_add]
  -- Pair each `B` not containing `a` with `insert a B`.
  have hpair : ∑ B ∈ S.powerset, W B = ∑ B ∈ (S.erase a).powerset, (W B + W (insert a B)) := by
    conv_lhs => rw [← Finset.insert_erase haS, Finset.sum_powerset_insert (Finset.notMem_erase a S)]
    exact Finset.sum_add_distrib.symm
  change _ ≤ _ * ∑ B ∈ S.powerset, W B
  rw [hpair, Finset.mul_sum]
  refine Finset.sum_le_sum fun B hB => ?_
  have haB : a ∉ B := (Finset.subset_erase.mp (Finset.mem_powerset.mp hB)).2
  have hC3 : 0 ≤ pvbsMultiC3Const q * R :=
    mul_nonneg ((pvbsBoundaryScale_pos q).le.trans (pvbsBoundaryScale_le_multiC3Const q)) hR
  rw [mul_add]
  rcases lt_or_gt_of_ne (hq1 a) with hlt | hgt
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg hC3 (hW _))
    rw [mul_comm (W B)]
    refine mul_le_mul_of_nonneg_right ?_ (hW B)
    rw [div_le_iff₀ (hZpos _)]
    exact (pvbsMulti_stepLt_bound hq0 hl haB hlt).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pvbsBoundaryScale_le_multiC3Const q) hR) (hZpos _).le)
  · refine le_add_of_nonneg_of_le (mul_nonneg hC3 (hW _)) ?_
    have hle : (‖q a‖ ^ 2) ^ l * pvbsPartitionFn q l B ≤
        pvbsPartitionFn q (l + 1) (insert a B) := by
      rw [pvbsPartitionFn_succ, Finset.sum_insert haB, Finset.erase_insert haB]
      exact (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
        mul_nonneg (by positivity) (pvbsPartitionFn_nonneg q l _))).trans
          (le_add_of_nonneg_left (pvbsPartitionFn_nonneg q l _))
    have hst := pvbsMulti_stepGt_bound (K := K) hl (Finset.mem_sdiff.mpr ⟨haS, haB⟩) haB hgt
    rw [← Finset.sdiff_insert] at hst
    calc _ ≤ W B := mul_le_of_le_one_right (hW B) ((div_le_one (hZpos _)).mpr hle)
      _ ≤ pvbsGapDenomSum q * pvbsBoundaryScale q * R * W (insert a B) := by
          have := mul_le_mul_of_nonneg_left hst
            (Finset.prod_nonneg fun j (_ : j ∈ B) => pow_nonneg (sq_nonneg ‖q j‖) K)
          simp only [W, Finset.prod_insert haB]
          linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (gapDenomSum_mul_boundaryScale_le_multiC3Const q) hR) (hW _)

/-- General vector in the single-occupancy sector `S ⊆ Fin n` of the prefix ground space
`G_M ⊗ ℂ^{n+1}` on `M + 1` sites. -/
def pvbsMultiSingleSectorVec (q : Fin n → ℂ) (η : Fin n → Fin n → ℂ) (M : ℕ)
    (S : Finset (Fin n)) (c₀ : ℂ) (c : Fin n → ℂ) : MSpace n (M + 1) :=
  c₀ • pvbsMultiSnocVec (ψOpen q η M S) 0 +
    ∑ a ∈ S, c a • pvbsMultiSnocVec (ψOpen q η M (S.erase a)) a.succ

/-- Exact squared norm of a single-occupancy sector vector in rescaled coordinates. -/
theorem norm_sq_pvbsMultiSingleSectorVec {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}
    (hq0 : ∀ i, q i ≠ 0) (hη : IsPVBSExchangePhase η) (M : ℕ) (S : Finset (Fin n))
    (c₀ : ℂ) (c : Fin n → ℂ) :
    let w : Option (Fin n) → ℝ := Option.elim' (pvbsPartitionFn q M S)
      fun a => if a ∈ S then (‖q a‖ ^ 2) ^ M * pvbsPartitionFn q M (S.erase a) else 0
    let d : Option (Fin n) → ℂ := Option.elim' c₀
      fun a => if a ∈ S then c a / pvbsSplitCoeff q η M (S.erase a) {a} else 0
    ‖pvbsMultiSingleSectorVec q η M S c₀ c‖ ^ 2 =
      ∑ t ∈ insert none (S.image some), w t * ‖d t‖ ^ 2 := by
  classical
  intro w d
  have h0 : ⟪c₀ • pvbsMultiSnocVec (ψOpen q η M S) 0,
      ∑ a ∈ S, c a • pvbsMultiSnocVec (ψOpen q η M (S.erase a)) a.succ⟫_ℂ = 0 := by
    rw [inner_sum]; refine Finset.sum_eq_zero fun a _ => ?_
    rw [inner_smul_left, inner_smul_right, inner_pvbsMultiSnocVec,
      ite_eq_right (Fin.succ_ne_zero a).symm, mul_zero, mul_zero]
  have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h0
  rw [← sq, ← sq, ← sq] at hpy
  have hn0 : ‖c₀ • pvbsMultiSnocVec (ψOpen q η M S) 0‖ ^ 2 = w none * ‖d none‖ ^ 2 := by
    rw [norm_smul, mul_pow, norm_pvbsMultiSnocVec, norm_sq_pvbsMultiOpenGroundState q hη]
    dsimp [w, d]; ring
  have hnsum : ‖∑ a ∈ S, c a • pvbsMultiSnocVec (ψOpen q η M (S.erase a)) a.succ‖ ^ 2 =
      ∑ a ∈ S, w (some a) * ‖d (some a)‖ ^ 2 := by
    have horth : ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
        ⟪c a • pvbsMultiSnocVec (ψOpen q η M (S.erase a)) a.succ,
          c b • pvbsMultiSnocVec (ψOpen q η M (S.erase b)) b.succ⟫_ℂ = 0 := fun a _ b _ hab => by
      rw [inner_smul_left, inner_smul_right, inner_pvbsMultiSnocVec,
        ite_eq_right (fun h => hab (Fin.succ_injective n h)), mul_zero, mul_zero]
    rw [norm_sq_sum_of_inner_eq_zero horth]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hγsq : ‖pvbsSplitCoeff q η M (S.erase a) {a}‖ ^ 2 = (‖q a‖ ^ 2) ^ M := by
      simpa using norm_pvbsSplitCoeff hη M (S.erase a) {a}
    rw [norm_smul, mul_pow, norm_pvbsMultiSnocVec, norm_sq_pvbsMultiOpenGroundState q hη]
    dsimp [w, d]
    rw [ite_eq_left ha, ite_eq_left ha, norm_div, div_pow, hγsq]
    have hqpos : 0 < (‖q a‖ ^ 2) ^ M := pow_pos (sq_pos_of_pos (norm_pos_iff.mpr (hq0 a))) M
    field_simp [hqpos.ne']
  rw [pvbsMultiSingleSectorVec, hpy, hn0, hnsum, Finset.sum_insert (by simp),
    Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]

/-- Exact inner product of `ψOpen q η (M + 1) S` with a single-occupancy sector vector. -/
theorem inner_groundState_pvbsMultiSingleSectorVec {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}
    (hq0 : ∀ i, q i ≠ 0) (hη : IsPVBSExchangePhase η) (M : ℕ) (S : Finset (Fin n))
    (c₀ : ℂ) (c : Fin n → ℂ) :
    let w : Option (Fin n) → ℝ := Option.elim' (pvbsPartitionFn q M S)
      fun a => if a ∈ S then (‖q a‖ ^ 2) ^ M * pvbsPartitionFn q M (S.erase a) else 0
    let d : Option (Fin n) → ℂ := Option.elim' c₀
      fun a => if a ∈ S then c a / pvbsSplitCoeff q η M (S.erase a) {a} else 0
    ⟪ψOpen q η (M + 1) S, pvbsMultiSingleSectorVec q η M S c₀ c⟫_ℂ =
      ∑ t ∈ insert none (S.image some), (w t : ℂ) * d t := by
  classical
  intro w d
  rw [pvbsMultiSingleSectorVec, pvbsMultiOpenGroundState_snoc_decomp q η M S, inner_add_left,
    inner_add_right, inner_add_right, Finset.sum_insert (by simp),
    Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
  have h01 : ⟪pvbsMultiSnocVec (ψOpen q η M S) 0,
      ∑ a ∈ S, c a • pvbsMultiSnocVec (ψOpen q η M (S.erase a)) a.succ⟫_ℂ = 0 := by
    rw [inner_sum]; exact Finset.sum_eq_zero fun a _ => by
      rw [inner_smul_right, inner_pvbsMultiSnocVec,
        ite_eq_right (Fin.succ_ne_zero a).symm, mul_zero]
  have h10 : ⟪∑ a ∈ S, pvbsSplitCoeff q η M (S.erase a) {a} •
        pvbsMultiSnocVec (ψOpen q η M (S.erase a)) a.succ,
      c₀ • pvbsMultiSnocVec (ψOpen q η M S) 0⟫_ℂ = 0 := by
    rw [sum_inner]; exact Finset.sum_eq_zero fun a _ => by
      rw [inner_smul_left, inner_smul_right, inner_pvbsMultiSnocVec,
        ite_eq_right (Fin.succ_ne_zero a), mul_zero, mul_zero]
  have h00 : ⟪pvbsMultiSnocVec (ψOpen q η M S) 0,
      c₀ • pvbsMultiSnocVec (ψOpen q η M S) 0⟫_ℂ = (w none : ℂ) * d none := by
    rw [inner_smul_right, inner_pvbsMultiSnocVec, ite_eq_left rfl,
      inner_pvbsMultiOpenGroundState_self q hη]; dsimp [w, d]; ring
  have h11 : ⟪∑ a ∈ S, pvbsSplitCoeff q η M (S.erase a) {a} •
        pvbsMultiSnocVec (ψOpen q η M (S.erase a)) a.succ,
      ∑ a ∈ S, c a • pvbsMultiSnocVec (ψOpen q η M (S.erase a)) a.succ⟫_ℂ =
      ∑ a ∈ S, (w (some a) : ℂ) * d (some a) := by
    rw [sum_inner]; refine Finset.sum_congr rfl fun a ha => ?_
    rw [inner_sum, Finset.sum_eq_single a (fun b _ hba => by
        rw [inner_smul_left, inner_smul_right, inner_pvbsMultiSnocVec,
          ite_eq_right (fun h => hba (Fin.succ_injective n h).symm), mul_zero, mul_zero])
        (fun h => absurd ha h),
      inner_smul_left, inner_smul_right, inner_pvbsMultiSnocVec, ite_eq_left rfl,
      inner_pvbsMultiOpenGroundState_self q hη]
    have hγne : pvbsSplitCoeff q η M (S.erase a) {a} ≠ 0 := by
      unfold pvbsSplitCoeff
      exact mul_ne_zero (norm_pos_iff.mp (by rw [norm_pvbsCrossPhase hη]; exact zero_lt_one))
        (pow_ne_zero _ (by simp [hq0 a]))
    have hγsq : (starRingEnd ℂ) (pvbsSplitCoeff q η M (S.erase a) {a}) *
        pvbsSplitCoeff q η M (S.erase a) {a} = (((‖q a‖ ^ 2) ^ M : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        show ‖pvbsSplitCoeff q η M (S.erase a) {a}‖ ^ 2 = (‖q a‖ ^ 2) ^ M by
          simpa using norm_pvbsSplitCoeff hη M _ {a}]
    dsimp [w, d]; rw [ite_eq_left ha, ite_eq_left ha]; push_cast at hγsq ⊢
    rw [← hγsq]; field_simp [hγne]
  rw [h01, h10, h00, h11, add_zero, zero_add]

end MPSTensor
