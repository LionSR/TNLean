/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Circuit.RankTwoCircuitHelpers
public import QICLean.Circuit.Core.LocalGate
import QICLean.Analysis.Isometry.UnitaryKronecker
import TNLean.MPS.MPU.Circuit.Bounds.BalancedIntervalTree
import TNLean.MPS.MPU.Circuit.Gates.RankTwoSchmidtSectors
import QICLean.Circuit.Compile.Universality
import QICLean.Circuit.Core.Qudit

/-!
# Balanced-tree controlled circuit recursion at cut rank two

Implements the six-call two-sector merging step and balanced-tree recursion for
`N`-qubit unitaries whose consecutive operator Schmidt ranks are at most two,
using `3` reusable clean auxiliary qubits per recursion level.

## Main results

* `MPUCircuit.rankTwoNodeOverhead`
* `MPUCircuit.rankTwoCtrlGateCount`
* `MPUCircuit.exists_clean_controlled_rankTwo_circuit`

Source: `docs/audits/2026-10-02_mpu_rank_two_circuits.tex`, Section 3.
-/

@[expose] public section

noncomputable section

open Matrix ManyBody MPSTensor QuantumCircuit MPUCircuit.RankTwo
open scoped BigOperators Kronecker Matrix

namespace MPUCircuit

section TwoSectorMerging

variable {S : Type} [Fintype S] [DecidableEq S]

/-! ### Two-sector merging via the record qubit `z` -/

private def splitQubitEquiv (z : S) :
    Config (Qudits S 2) ≃ ({s : S // s ≠ z} → Fin 2) ⊕ ({s : S // s ≠ z} → Fin 2) where
  toFun σ := if σ z = 0 then Sum.inl (fun v ↦ σ v.val) else Sum.inr (fun v ↦ σ v.val)
  invFun
    | Sum.inl τ => fun s ↦ if h : s = z then 0 else τ ⟨s, h⟩
    | Sum.inr τ => fun s ↦ if h : s = z then 1 else τ ⟨s, h⟩
  left_inv σ := funext fun s ↦ by
    by_cases hσ : σ z = 0 <;> by_cases hs : s = z
    · subst hs; simp [hσ]
    · simp [hσ, hs]
    · subst hs
      have h1 : σ s = 1 := by generalize σ s = v at hσ ⊢; fin_cases v <;> simp_all
      simp [h1]
    · simp [hσ, hs]
  right_inv x := by
    rcases x with τ | τ
    · simp only [↓reduceDIte, ↓reduceIte, Sum.inl.injEq]; funext v; simp [v.property]
    · simp only [↓reduceDIte, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Sum.inr.injEq]
      funext v; simp [v.property]

private theorem reindex_add_eq {α β : Type*} (e : α ≃ β) (A B : Matrix α α ℂ) :
    (A + B).reindex e e = A.reindex e e + B.reindex e e := by
  ext i j; rfl

private theorem reindex_placeAt_hadamard (z : S) :
    (placeAt (X := Qudits S 2) z Qubit.hadamard).reindex
        (splitQubitEquiv z) (splitQubitEquiv z) =
      Matrix.flagHadamard := by
  ext (τ₁ | τ₁) (τ₂ | τ₂) <;>
    simp only [reindex_apply, submatrix_apply, placeAt_apply, splitQubitEquiv, Equiv.coe_fn_symm_mk,
      Matrix.flagHadamard, Matrix.smul_apply, smul_eq_mul, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, Qubit.hadamard_apply, Matrix.one_apply,
      Matrix.neg_apply, ↓reduceDIte] <;>
    (by_cases h : τ₁ = τ₂
     · rw [ite_eq_left (fun u hu ↦ by simp [hu, h])]; simp [h]
     · rw [ite_eq_right
         (fun hc ↦ h (funext fun v ↦ by simpa [v.property] using hc v.val v.property))]
       simp [h])

private theorem reindex_siteProj_zero (z : S) :
    (siteProj z 0).reindex (splitQubitEquiv z) (splitQubitEquiv z) =
      Matrix.zeroFlagProjection := by
  have hne : ∀ (a b : Fin 2) (τ₁ τ₂ : {s : S // s ≠ z} → Fin 2), a ≠ b →
      (fun s ↦ if h : s = z then a else τ₁ ⟨s, h⟩) ≠
        fun s ↦ if h : s = z then b else τ₂ ⟨s, h⟩ := fun a b τ₁ τ₂ hab h ↦
    hab (by simpa using congrFun h z)
  ext (τ₁ | τ₁) (τ₂ | τ₂) <;>
    simp only [reindex_apply, submatrix_apply, siteProj, diagonal_apply, splitQubitEquiv,
      Equiv.coe_fn_symm_mk, Matrix.zeroFlagProjection, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.one_apply, Matrix.zero_apply]
  · have hiff : (fun s ↦ if h : s = z then (0 : Fin 2) else τ₁ ⟨s, h⟩) =
        (fun s ↦ if h : s = z then 0 else τ₂ ⟨s, h⟩) ↔ τ₁ = τ₂ :=
      ⟨fun h ↦ funext fun v ↦ by simpa [v.property] using congrFun h v.val, fun h ↦ by rw [h]⟩
    simp [hiff]
  · exact ite_eq_right (hne 0 1 τ₁ τ₂ (by decide))
  · exact ite_eq_right (hne 1 0 τ₁ τ₂ (by decide))
  · simp

private theorem reindex_siteProj_one (z : S) :
    (siteProj z 1).reindex (splitQubitEquiv z) (splitQubitEquiv z) = fromBlocks 0 0 0 1 := by
  have h01 : (siteProj z 0 + siteProj z 1).reindex (splitQubitEquiv z) (splitQubitEquiv z) =
      fromBlocks 1 0 0 1 := by
    rw [siteProj_add_eq_one, reindex_apply, submatrix_one_equiv, fromBlocks_one]
  rw [reindex_add_eq, reindex_siteProj_zero] at h01
  rw [eq_sub_of_add_eq' h01]
  ext (τ₁ | τ₁) (τ₂ | τ₂) <;> simp [Matrix.zeroFlagProjection, Matrix.one_apply]

private def restrictOff (z : S) (M : QubitOp S) :
    Matrix ({s : S // s ≠ z} → Fin 2) ({s : S // s ≠ z} → Fin 2) ℂ :=
  fun τ₁ τ₂ ↦ M (fun s ↦ if h : s = z then 0 else τ₁ ⟨s, h⟩)
    (fun s ↦ if h : s = z then 0 else τ₂ ⟨s, h⟩)

private theorem reindex_of_notMem_support {z : S} {D : Finset S} (hz : z ∉ D)
    {M : QubitOp S} (hM : M ∈ supportedOperators (Qudits S 2) D) :
    M.reindex (splitQubitEquiv z) (splitQubitEquiv z) =
      fromBlocks (restrictOff z M) 0 0 (restrictOff z M) := by
  ext (τ₁ | τ₁) (τ₂ | τ₂) <;>
    simp only [reindex_apply, submatrix_apply, splitQubitEquiv, Equiv.coe_fn_symm_mk,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.zero_apply, restrictOff]
  · exact (mem_supportedOperators_iff.mp hM).1 _ _ ⟨z, hz, by simp⟩
  · exact (mem_supportedOperators_iff.mp hM).1 _ _ ⟨z, hz, by simp⟩
  · by_cases hout : ∀ v : {s : S // s ≠ z}, v.val ∉ D → τ₁ v = τ₂ v
    · exact (mem_supportedOperators_iff.mp hM).2 _ _ _ _
        (fun v hv ↦ by have hvz : v ≠ z := fun h ↦ hz (h ▸ hv); simp [hvz])
        (fun v hv ↦ by have hvz : v ≠ z := fun h ↦ hz (h ▸ hv); simp [hvz])
        (fun v hv ↦ by
          by_cases hvz : v = z
          · simp [hvz]
          · simp only [hvz, ↓reduceDIte]; exact hout ⟨v, hvz⟩ hv)
        (fun v hv ↦ by
          by_cases hvz : v = z
          · simp [hvz]
          · simp only [hvz, ↓reduceDIte]; exact hout ⟨v, hvz⟩ hv)
    · push Not at hout; obtain ⟨v, hvD, hvne⟩ := hout
      rw [(mem_supportedOperators_iff.mp hM).1 _ _ ⟨v.val, hvD, by simp [v.property, hvne]⟩,
        (mem_supportedOperators_iff.mp hM).1 _ _ ⟨v.val, hvD, by simp [v.property, hvne]⟩]

private theorem reindex_ctrlElem_siteProj_one {c z : S} (hcz : c ≠ z) {D : Finset S} (hz : z ∉ D)
    {M : QubitOp S} (hM : M ∈ supportedOperators (Qudits S 2) D) :
    (ctrlElem (siteProj c 1 * siteProj z 1) M).reindex (splitQubitEquiv z) (splitQubitEquiv z) =
      fromBlocks 1 0 0 (restrictOff z (ctrlOn c M)) := by
  have hctrl : (ctrlOn c M).reindex (splitQubitEquiv z) (splitQubitEquiv z) =
      fromBlocks (restrictOff z (ctrlOn c M)) 0 0 (restrictOff z (ctrlOn c M)) :=
    reindex_of_notMem_support (by simp [hcz.symm, hz]) (ctrlOn_mem_supportedOperators hM)
  have hcomm : Commute (siteProj c 1) (siteProj z 1) := by
    unfold Commute SemiconjBy siteProj; rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; funext σ; ring
  have hsplit : ctrlElem (siteProj c 1 * siteProj z 1) M =
      siteProj z 0 + siteProj z 1 * ctrlOn c M := by
    have h0 : siteProj z 0 = 1 - siteProj z 1 := eq_sub_of_add_eq (siteProj_add_eq_one z)
    simp only [ctrlOn, ctrlElem, h0]; rw [hcomm.eq]; noncomm_ring
  rw [hsplit, reindex_add_eq, reindex_siteProj_zero, Matrix.reindex_mul, reindex_siteProj_one,
    hctrl, fromBlocks_multiply, Matrix.zeroFlagProjection, fromBlocks_add]
  simp

private theorem reindex_ctrlElem_pair {c z : S} (hcz : c ≠ z) {D₀ D₁ : Finset S}
    (hz₀ : z ∉ D₀) (hz₁ : z ∉ D₁) {M₀ M₁ : QubitOp S}
    (hM₀ : M₀ ∈ supportedOperators (Qudits S 2) D₀)
    (hM₁ : M₁ ∈ supportedOperators (Qudits S 2) D₁) :
    (ctrlElem (siteProj c 1 * siteProj z 1) M₁ *
        ctrlElem (siteProj c 1 * siteProj z 0) M₀).reindex
        (splitQubitEquiv z) (splitQubitEquiv z) =
      fromBlocks (restrictOff z (ctrlOn c M₀)) 0 0 (restrictOff z (ctrlOn c M₁)) := by
  have hcomm : Commute (siteProj c 1) (siteProj z 0) := by
    unfold Commute SemiconjBy siteProj; rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; funext σ; ring
  have h0_eq : ctrlElem (siteProj c 1 * siteProj z 0) M₀ =
      siteProj z 0 * ctrlOn c M₀ + siteProj z 1 := by
    have h1 : siteProj z 1 = 1 - siteProj z 0 := eq_sub_of_add_eq' (siteProj_add_eq_one z)
    simp only [ctrlOn, ctrlElem, h1]; rw [hcomm.eq]; noncomm_ring
  have hctrl0 : (ctrlOn c M₀).reindex (splitQubitEquiv z) (splitQubitEquiv z) =
      fromBlocks (restrictOff z (ctrlOn c M₀)) 0 0 (restrictOff z (ctrlOn c M₀)) :=
    reindex_of_notMem_support (by simp [hcz.symm, hz₀]) (ctrlOn_mem_supportedOperators hM₀)
  rw [Matrix.reindex_mul, reindex_ctrlElem_siteProj_one hcz hz₁ hM₁, h0_eq,
    reindex_add_eq, Matrix.reindex_mul, reindex_siteProj_zero, hctrl0, reindex_siteProj_one,
    Matrix.zeroFlagProjection, fromBlocks_multiply, fromBlocks_add, fromBlocks_multiply]
  simp

private theorem restrictOff_mul {z : S} {D₁ D₂ : Finset S} (hz₁ : z ∉ D₁) (hz₂ : z ∉ D₂)
    {M₁ M₂ : QubitOp S}
    (h₁ : M₁ ∈ supportedOperators (Qudits S 2) D₁)
    (h₂ : M₂ ∈ supportedOperators (Qudits S 2) D₂) :
    restrictOff z (M₁ * M₂) = restrictOff z M₁ * restrictOff z M₂ := by
  have h12 : M₁ * M₂ ∈ supportedOperators (Qudits S 2) (D₁ ∪ D₂) :=
    mul_mem (supportedOperators_mono Finset.subset_union_left h₁)
      (supportedOperators_mono Finset.subset_union_right h₂)
  have h := reindex_of_notMem_support (by simp [hz₁, hz₂] : z ∉ D₁ ∪ D₂) h12
  rw [Matrix.reindex_mul, reindex_of_notMem_support hz₁ h₁, reindex_of_notMem_support hz₂ h₂,
    fromBlocks_multiply] at h
  ext τ₁ τ₂
  simpa only [fromBlocks_apply₁₁, mul_zero, add_zero] using
    (congrFun (congrFun h (Sum.inl τ₁)) (Sum.inl τ₂)).symm

private theorem restrictOff_one (z : S) : restrictOff z (1 : QubitOp S) = 1 := by
  ext τ₁ τ₂; simp only [restrictOff, Matrix.one_apply]
  refine if_congr ⟨fun h ↦ funext fun v ↦ by simpa [v.property] using congrFun h v.val,
    fun h ↦ by rw [h]⟩ rfl rfl

private theorem restrictOff_mem_unitaryGroup {z : S} {D : Finset S} (hz : z ∉ D)
    {M : QubitOp S} (hM : M ∈ supportedOperators (Qudits S 2) D)
    (hMu : M ∈ unitaryGroup (Config (Qudits S 2)) ℂ) :
    restrictOff z M ∈ unitaryGroup ({s : S // s ≠ z} → Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose,
    show (restrictOff z M)ᴴ = restrictOff z Mᴴ from rfl,
    ← restrictOff_mul hz hz hM (conjTranspose_mem_supported hM), ← star_eq_conjTranspose,
    mem_unitaryGroup_iff.mp hMu, restrictOff_one]

/-- **Six-call controlled two-sector merging identity.**
Combines sector recording, conditional application of `A₀, A₁`, and cancelled erasure
with `B₊` into `C_c(A₀ B₀ + A₁ B₁)` with the record qubit `z` returned cleanly to `0`.

Source: `docs/audits/2026-10-02_mpu_rank_two_circuits.tex`, §3; uses
`Matrix.twoSectorEncoder_merge`, `Matrix.flagHadamard_mul_controlled_mul`,
`Matrix.diagonal_mul_twoSectorEncoder_of_mem_unitaryGroup`,
`Matrix.isStarProjection_half_one_add`. -/
private theorem rankTwo_sixCall_ideal_identity
    {c z : S} (hcz : c ≠ z) {DA DB : Finset S}
    (hAB : Disjoint DA DB) (hcA : c ∉ DA) (hcB : c ∉ DB) (hzA : z ∉ DA) (hzB : z ∉ DB)
    {A₀ A₁ B₀ B₁ : QubitOp S}
    (hA₀s : A₀ ∈ supportedOperators (Qudits S 2) DA)
    (hA₁s : A₁ ∈ supportedOperators (Qudits S 2) DA)
    (hB₀s : B₀ ∈ supportedOperators (Qudits S 2) DB)
    (hB₁s : B₁ ∈ supportedOperators (Qudits S 2) DB)
    (hBp_u : B₀ + B₁ ∈ unitaryGroup (Config (Qudits S 2)) ℂ)
    (hRh : ((B₀ + B₁)ᴴ * (B₀ - B₁)).IsHermitian)
    (hRsq : ((B₀ + B₁)ᴴ * (B₀ - B₁)) * ((B₀ + B₁)ᴴ * (B₀ - B₁)) = 1) :
    let Hz := placeAt (X := Qudits S 2) z Qubit.hadamard
    let Bp := B₀ + B₁
    let Bm := B₀ - B₁
    let R := Bpᴴ * Bm
    (Hz * (ctrlElem (siteProj c 1 * siteProj z 1) Bm *
        ctrlElem (siteProj c 1 * siteProj z 0) Bp) * Hz) *
      (ctrlElem (siteProj c 1 * siteProj z 1) A₁ *
        ctrlElem (siteProj c 1 * siteProj z 0) A₀) *
      (Hz * ctrlElem (siteProj c 1 * siteProj z 1) R * Hz) * siteProj z 0 =
    ctrlOn c (A₀ * B₀ + A₁ * B₁) * siteProj z 0 := by
  intro Hz Bp Bm R
  have hBps : Bp ∈ supportedOperators (Qudits S 2) DB := add_mem hB₀s hB₁s
  have hBms : Bm ∈ supportedOperators (Qudits S 2) DB := sub_mem hB₀s hB₁s
  have hRs : R ∈ supportedOperators (Qudits S 2) DB :=
    mul_mem (conjTranspose_mem_supported hBps) hBms
  have hUs : A₀ * B₀ + A₁ * B₁ ∈ supportedOperators (Qudits S 2) (DA ∪ DB) :=
    add_mem (mul_mem (supportedOperators_mono Finset.subset_union_left hA₀s)
        (supportedOperators_mono Finset.subset_union_right hB₀s))
      (mul_mem (supportedOperators_mono Finset.subset_union_left hA₁s)
        (supportedOperators_mono Finset.subset_union_right hB₁s))
  have hzcB : z ∉ insert c DB := by simp [hcz.symm, hzB]
  have hzcA : z ∉ insert c DA := by simp [hcz.symm, hzA]
  have hBp_comm := commute_siteProj_of_notMem 1 hBps hcB
  have hR_comm := commute_siteProj_of_notMem 1 hRs hcB
  have hA₀_comm := commute_siteProj_of_notMem 1 hA₀s hcA
  have hA₁_comm := commute_siteProj_of_notMem 1 hA₁s hcA
  have hBp_cs := ctrlOn_mem_supportedOperators (c := c) hBps
  have hBm_cs := ctrlOn_mem_supportedOperators (c := c) hBms
  have hR_cs := ctrlOn_mem_supportedOperators (c := c) hRs
  have hA₀_cs := ctrlOn_mem_supportedOperators (c := c) hA₀s
  have hA₁_cs := ctrlOn_mem_supportedOperators (c := c) hA₁s
  have hcomm_BA : ∀ {Y X : QubitOp S},
      Y ∈ supportedOperators (Qudits S 2) DB → X ∈ supportedOperators (Qudits S 2) DA →
      Commute (restrictOff z (ctrlOn c Y)) (restrictOff z (ctrlOn c X)) := by
    intro Y X hYs hXs
    have hYX : Commute (ctrlOn c Y) (ctrlOn c X) := by
      change ctrlOn c Y * ctrlOn c X = ctrlOn c X * ctrlOn c Y
      simp only [ctrlOn, ctrlElem_mul (siteProj_isIdempotentElem c 1)
          (commute_siteProj_of_notMem 1 hYs hcB),
        ctrlElem_mul (siteProj_isIdempotentElem c 1) (commute_siteProj_of_notMem 1 hXs hcA),
        (commute_of_mem_supportedOperators_of_disjoint hYs hXs hAB.symm).eq]
    change restrictOff z (ctrlOn c Y) * restrictOff z (ctrlOn c X) =
      restrictOff z (ctrlOn c X) * restrictOff z (ctrlOn c Y)
    rw [← restrictOff_mul hzcB hzcA (ctrlOn_mem_supportedOperators hYs)
        (ctrlOn_mem_supportedOperators hXs),
      ← restrictOff_mul hzcA hzcB (ctrlOn_mem_supportedOperators hXs)
        (ctrlOn_mem_supportedOperators hYs), hYX.eq]
  have hBp_cu : restrictOff z (ctrlOn c Bp) ∈ unitaryGroup _ ℂ :=
    restrictOff_mem_unitaryGroup hzcB hBp_cs (ctrlOn_mem_unitaryGroup hBp_comm hBp_u)
  have hR_ce : (restrictOff z (ctrlOn c Bp))ᴴ * restrictOff z (ctrlOn c Bm) =
      restrictOff z (ctrlOn c R) := by
    rw [show (restrictOff z (ctrlOn c Bp))ᴴ = restrictOff z (ctrlOn c Bp)ᴴ from rfl,
      ← restrictOff_mul hzcB hzcB (conjTranspose_mem_supported hBp_cs) hBm_cs,
      ctrlOn_conjTranspose hBp_comm, ctrlOn, ctrlOn,
      ctrlElem_mul (siteProj_isIdempotentElem c 1)
        (commute_siteProj_of_notMem 1 (conjTranspose_mem_supported hBps) hcB)]
    rfl
  have hR_ch : IsSelfAdjoint (restrictOff z (ctrlOn c R)) := by
    change (restrictOff z (ctrlOn c R))ᴴ = restrictOff z (ctrlOn c R)
    rw [show (restrictOff z (ctrlOn c R))ᴴ = restrictOff z (ctrlOn c R)ᴴ from rfl,
      ctrlOn_conjTranspose hR_comm, hRh.eq]
  have hR_csq : restrictOff z (ctrlOn c R) * restrictOff z (ctrlOn c R) = 1 := by
    rw [← restrictOff_mul hzcB hzcB hR_cs hR_cs, ctrlOn,
      ctrlElem_mul (siteProj_isIdempotentElem c 1) hR_comm, hRsq, ctrlElem_one, restrictOff_one]
  set P := (1 / 2 : ℂ) • (1 + restrictOff z (ctrlOn c R))
  have hP_proj : IsStarProjection P := isStarProjection_half_one_add _ hR_ch hR_csq
  have hmerge := twoSectorEncoder_merge P (restrictOff z (ctrlOn c A₀))
    (restrictOff z (ctrlOn c A₁)) hP_proj.isIdempotentElem
    (((Commute.one_left _).add_left (hcomm_BA hRs hA₀s)).smul_left _)
    (((Commute.one_left _).add_left (hcomm_BA hRs hA₁s)).smul_left _)
  have hBp_P : restrictOff z (ctrlOn c Bp) * P =
      restrictOff z ((1 / 2 : ℂ) • (ctrlOn c Bp + ctrlOn c Bm)) := by
    have hBp_R : Bp * R = Bm := by
      simp only [R, ← Matrix.mul_assoc, show Bp * Bpᴴ = 1 from mem_unitaryGroup_iff.mp hBp_u,
        Matrix.one_mul]
    have h1 : restrictOff z (ctrlOn c Bp) * restrictOff z (ctrlOn c R) =
        restrictOff z (ctrlOn c Bm) := by
      rw [← restrictOff_mul hzcB hzcB hBp_cs hR_cs, ctrlOn, ctrlOn,
        ctrlElem_mul (siteProj_isIdempotentElem c 1) hBp_comm, hBp_R]; rfl
    simp only [P, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, h1]; rfl
  have hBp_1P : restrictOff z (ctrlOn c Bp) * (1 - P) =
      restrictOff z ((1 / 2 : ℂ) • (ctrlOn c Bp - ctrlOn c Bm)) := by
    rw [Matrix.mul_sub, Matrix.mul_one, hBp_P]
    ext τ₁ τ₂; simp only [restrictOff, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]; ring
  have hblock_eq : restrictOff z (ctrlOn c Bp) *
      (restrictOff z (ctrlOn c A₀) * P + restrictOff z (ctrlOn c A₁) * (1 - P)) =
      restrictOff z (ctrlOn c (A₀ * B₀ + A₁ * B₁)) := by
    have hsum_s : (1 / 2 : ℂ) • (ctrlOn c Bp + ctrlOn c Bm) ∈
        supportedOperators (Qudits S 2) (insert c DB) :=
      SMulMemClass.smul_mem _ (add_mem hBp_cs hBm_cs)
    have hsub_s : (1 / 2 : ℂ) • (ctrlOn c Bp - ctrlOn c Bm) ∈
        supportedOperators (Qudits S 2) (insert c DB) :=
      SMulMemClass.smul_mem _ (sub_mem hBp_cs hBm_cs)
    rw [Matrix.mul_add, ← Matrix.mul_assoc, (hcomm_BA hBps hA₀s).eq, Matrix.mul_assoc, hBp_P,
      ← Matrix.mul_assoc, (hcomm_BA hBps hA₁s).eq, Matrix.mul_assoc, hBp_1P,
      ← restrictOff_mul hzcA hzcB hA₀_cs hsum_s, ← restrictOff_mul hzcA hzcB hA₁_cs hsub_s]
    change restrictOff z (ctrlOn c A₀ * ((1 / 2 : ℂ) • (ctrlOn c Bp + ctrlOn c Bm)) +
      ctrlOn c A₁ * ((1 / 2 : ℂ) • (ctrlOn c Bp - ctrlOn c Bm))) = _
    refine congrArg (restrictOff z) ?_
    have hha : (1 / 2 : ℂ) • (ctrlOn c Bp + ctrlOn c Bm) =
        siteProj c 1 * B₀ + (1 - siteProj c 1) := by
      have hB0 : (1 / 2 : ℂ) • (Bp + Bm) = B₀ := by simp only [Bp, Bm]; module
      simp only [ctrlOn, ctrlElem, ← hB0, Matrix.mul_smul, Matrix.mul_add]; module
    have hhs : (1 / 2 : ℂ) • (ctrlOn c Bp - ctrlOn c Bm) = siteProj c 1 * B₁ := by
      have hB1 : (1 / 2 : ℂ) • (Bp - Bm) = B₁ := by simp only [Bp, Bm]; module
      simp only [ctrlOn, ctrlElem, ← hB1, Matrix.mul_smul, Matrix.mul_sub]; module
    have hp := (siteProj_isIdempotentElem c 1).eq
    have hp1 := (siteProj_isIdempotentElem c 1).mul_one_sub_self
    have h1p := (siteProj_isIdempotentElem c 1).one_sub_mul_self
    have h11 := (siteProj_isIdempotentElem c 1).one_sub.eq
    have ha0 : siteProj c 1 * A₀ * siteProj c 1 = siteProj c 1 * A₀ := by
      rw [Matrix.mul_assoc, ← hA₀_comm.eq, ← Matrix.mul_assoc, hp]
    have ha1 : siteProj c 1 * A₁ * siteProj c 1 = siteProj c 1 * A₁ := by
      rw [Matrix.mul_assoc, ← hA₁_comm.eq, ← Matrix.mul_assoc, hp]
    have ha0' : siteProj c 1 * A₀ * (1 - siteProj c 1) = 0 := by
      rw [Matrix.mul_assoc, ((Commute.one_right _).sub_right hA₀_comm.symm).eq,
        ← Matrix.mul_assoc, hp1, Matrix.zero_mul]
    rw [hha, hhs]; simp only [ctrlOn, ctrlElem]
    calc (siteProj c 1 * A₀ + (1 - siteProj c 1)) * (siteProj c 1 * B₀ + (1 - siteProj c 1)) +
          (siteProj c 1 * A₁ + (1 - siteProj c 1)) * (siteProj c 1 * B₁)
        = (siteProj c 1 * A₀ * siteProj c 1 * B₀ + siteProj c 1 * A₀ * (1 - siteProj c 1) +
            (1 - siteProj c 1) * siteProj c 1 * B₀ + (1 - siteProj c 1) * (1 - siteProj c 1)) +
          (siteProj c 1 * A₁ * siteProj c 1 * B₁ + (1 - siteProj c 1) * siteProj c 1 * B₁) := by
          noncomm_ring
      _ = siteProj c 1 * (A₀ * B₀ + A₁ * B₁) + (1 - siteProj c 1) := by
          rw [ha0, ha1, ha0', h1p, h11]; simp only [Matrix.zero_mul, add_zero]
          noncomm_ring
  apply (Matrix.reindex (splitQubitEquiv z) (splitQubitEquiv z)).injective
  have hS₁ : (Hz * ctrlElem (siteProj c 1 * siteProj z 1) R * Hz).reindex
      (splitQubitEquiv z) (splitQubitEquiv z) = twoSectorEncoder P := by
    rw [Matrix.reindex_mul, Matrix.reindex_mul, reindex_placeAt_hadamard,
      reindex_ctrlElem_siteProj_one hcz hzB hRs]
    exact flagHadamard_mul_controlled_mul _
  have hS₂ : (ctrlElem (siteProj c 1 * siteProj z 1) A₁ *
        ctrlElem (siteProj c 1 * siteProj z 0) A₀).reindex
      (splitQubitEquiv z) (splitQubitEquiv z) =
      fromBlocks (restrictOff z (ctrlOn c A₀)) 0 0 (restrictOff z (ctrlOn c A₁)) :=
    reindex_ctrlElem_pair hcz hzA hzA hA₀s hA₁s
  have hS₃ : (Hz * (ctrlElem (siteProj c 1 * siteProj z 1) Bm *
        ctrlElem (siteProj c 1 * siteProj z 0) Bp) * Hz).reindex
      (splitQubitEquiv z) (splitQubitEquiv z) =
      fromBlocks (restrictOff z (ctrlOn c Bp)) 0 0 (restrictOff z (ctrlOn c Bp)) *
        twoSectorEncoder P := by
    rw [Matrix.reindex_mul, Matrix.reindex_mul, reindex_placeAt_hadamard,
      reindex_ctrlElem_pair hcz hzB hzB hBps hBms]
    have hdiag := (diagonal_mul_twoSectorEncoder_of_mem_unitaryGroup _
      (restrictOff z (ctrlOn c Bm)) hBp_cu).symm
    rwa [hR_ce] at hdiag
  rw [Matrix.reindex_mul, Matrix.reindex_mul, Matrix.reindex_mul, hS₃, hS₂, hS₁,
    reindex_siteProj_zero]
  calc (fromBlocks (restrictOff z (ctrlOn c Bp)) 0 0 (restrictOff z (ctrlOn c Bp)) *
        twoSectorEncoder P) *
      fromBlocks (restrictOff z (ctrlOn c A₀)) 0 0 (restrictOff z (ctrlOn c A₁)) *
      twoSectorEncoder P * zeroFlagProjection
      = fromBlocks (restrictOff z (ctrlOn c Bp)) 0 0 (restrictOff z (ctrlOn c Bp)) *
          (twoSectorEncoder P *
            fromBlocks (restrictOff z (ctrlOn c A₀)) 0 0 (restrictOff z (ctrlOn c A₁)) *
            twoSectorEncoder P * zeroFlagProjection) := by simp only [Matrix.mul_assoc]
    _ = fromBlocks (restrictOff z (ctrlOn c (A₀ * B₀ + A₁ * B₁))) 0 0 0 := by
          rw [hmerge, fromBlocks_multiply]; simp [hblock_eq]
    _ = (ctrlOn c (A₀ * B₀ + A₁ * B₁) * siteProj z 0).reindex
          (splitQubitEquiv z) (splitQubitEquiv z) := by
          rw [Matrix.reindex_mul, reindex_of_notMem_support (by simp [hcz.symm, hzA, hzB])
            (ctrlOn_mem_supportedOperators hUs), reindex_siteProj_zero, zeroFlagProjection,
            fromBlocks_multiply]
          simp

end TwoSectorMerging

/-! ### Gate counts and balanced-tree six-call step -/

/-- Constant gate overhead per internal rank-two recursion node (4 Hadamards and 10
conjunction-guard Toffoli gates). -/
def rankTwoNodeOverhead : ℕ := 4 + 10 * toffoliGateBound

/-- Recursive upper bound on the one- and two-qubit gate count of a controlled circuit
at recursion height `L` (`T 0 = 1`, `T (L + 1) = 6 * T L + C`). -/
def rankTwoCtrlGateCount : ℕ → ℕ
  | 0 => 1
  | L + 1 => 6 * rankTwoCtrlGateCount L + rankTwoNodeOverhead


private theorem rankTwoCtrlGateCount_mono {L₁ L₂ : ℕ} (h : L₁ ≤ L₂) :
    rankTwoCtrlGateCount L₁ ≤ rankTwoCtrlGateCount L₂ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (by rw [rankTwoCtrlGateCount]; omega)

/-- **Six-call circuit assembly at one rank-two node.**
Given clean child controlled circuits for `A₀, A₁, B₊, B₋` using child workspace `AC`
and three distinct local auxiliaries `z, g₀, g₁`, assembles a clean controlled circuit
for `A₀ B₀ + A₁ B₁` with workspace `insert z (insert g₀ (insert g₁ AC))` and gate count
`6 * K + rankTwoNodeOverhead`.

Source: `docs/audits/2026-10-02_mpu_rank_two_circuits.tex`, §3. -/
private theorem rankTwo_sixCall_assemble {S : Type} [Fintype S] [DecidableEq S]
    {c z g₀ g₁ : S} (hcz : c ≠ z) (hcg₀ : c ≠ g₀) (hcg₁ : c ≠ g₁)
    (hzg₀ : z ≠ g₀) (hzg₁ : z ≠ g₁)
    {DA DB AC : Finset S} (hAB : Disjoint DA DB)
    (hcA : c ∉ DA) (hcB : c ∉ DB) (hcAC : c ∉ AC)
    (hzA : z ∉ DA) (hzB : z ∉ DB) (hzAC : z ∉ AC)
    (hg₀A : g₀ ∉ DA) (hg₀B : g₀ ∉ DB) (hg₀AC : g₀ ∉ AC)
    (hg₁A : g₁ ∉ DA) (hg₁B : g₁ ∉ DB) (hg₁AC : g₁ ∉ AC)
    (hAAC : Disjoint DA AC) (hBAC : Disjoint DB AC)
    {A₀ A₁ B₀ B₁ : QubitOp S}
    (hA₀s : A₀ ∈ supportedOperators (Qudits S 2) DA)
    (hA₁s : A₁ ∈ supportedOperators (Qudits S 2) DA)
    (hB₀s : B₀ ∈ supportedOperators (Qudits S 2) DB)
    (hB₁s : B₁ ∈ supportedOperators (Qudits S 2) DB)
    (hBpu : B₀ + B₁ ∈ unitaryGroup (Config (Qudits S 2)) ℂ)
    (hRh : ((B₀ + B₁)ᴴ * (B₀ - B₁)).IsHermitian)
    (hRsq : ((B₀ + B₁)ᴴ * (B₀ - B₁)) * ((B₀ + B₁)ᴴ * (B₀ - B₁)) = 1)
    {K : ℕ} {W_A0 W_A1 W_Bp0 W_Bp1 W_Bm1 : QubitOp S}
    (hWA0_g : IsGateProduct (Geometry.sitesAndPairs S 1 1) K W_A0)
    (hWA1_g : IsGateProduct (Geometry.sitesAndPairs S 1 1) K W_A1)
    (hWBp0_g : IsGateProduct (Geometry.sitesAndPairs S 1 1) K W_Bp0)
    (hWBp1_g : IsGateProduct (Geometry.sitesAndPairs S 1 1) K W_Bp1)
    (hWBm1_g : IsGateProduct (Geometry.sitesAndPairs S 1 1) K W_Bm1)
    (hWA0_c : W_A0 * zeroProj AC = ctrlOn g₀ A₀ * zeroProj AC)
    (hWA1_c : W_A1 * zeroProj AC = ctrlOn g₁ A₁ * zeroProj AC)
    (hWBp0_c : W_Bp0 * zeroProj AC = ctrlOn g₀ (B₀ + B₁) * zeroProj AC)
    (hWBp1_c : W_Bp1 * zeroProj AC = ctrlOn g₁ (B₀ + B₁) * zeroProj AC)
    (hWBm1_c : W_Bm1 * zeroProj AC = ctrlOn g₁ (B₀ - B₁) * zeroProj AC) :
    ∃ W : QubitOp S,
      IsGateProduct (Geometry.sitesAndPairs S 1 1) (6 * K + rankTwoNodeOverhead) W ∧
      W * zeroProj (insert z (insert g₀ (insert g₁ AC))) =
        ctrlOn c (A₀ * B₀ + A₁ * B₁) * zeroProj (insert z (insert g₀ (insert g₁ AC))) := by
  let Bp := B₀ + B₁; let Bm := B₀ - B₁; let R := Bpᴴ * Bm
  have hBps : Bp ∈ supportedOperators (Qudits S 2) DB := add_mem hB₀s hB₁s
  have hBms : Bm ∈ supportedOperators (Qudits S 2) DB := sub_mem hB₀s hB₁s
  have hRs : R ∈ supportedOperators (Qudits S 2) DB :=
    mul_mem (conjTranspose_mem_supported hBps) hBms
  have hBp1_cA : Commute (ctrlOn g₁ Bp) (zeroProj AC) :=
    commute_zeroProj_of_disjoint (ctrlOn_mem_supportedOperators hBps)
      (Finset.disjoint_insert_left.mpr ⟨hg₁AC, hBAC⟩)
  have hWBp1Dag_c : W_Bp1ᴴ * zeroProj AC = ctrlOn g₁ Bpᴴ * zeroProj AC := by
    have h := clean_conjTranspose hWBp1_g.mem_unitaryGroup
      (ctrlOn_mem_unitaryGroup (commute_siteProj_of_notMem 1 hBps hg₁B) hBpu) hBp1_cA hWBp1_c
    rwa [ctrlOn_conjTranspose (commute_siteProj_of_notMem 1 hBps hg₁B)] at h
  let Hz := placeAt (X := Qudits S 2) z Qubit.hadamard
  let G₀ := guardGate hcg₀.symm hzg₀.symm 0
  let G₁ := guardGate hcg₁.symm hzg₁.symm 1
  have hHz_g := isGateProduct_placeAt_one z Qubit.hadamard_mem_unitaryGroup
  have hG₀_g := isGateProduct_guardGate hcg₀.symm hzg₀.symm 0
  have hG₁_g := isGateProduct_guardGate hcg₁.symm hzg₁.symm 1
  let Step1 := Hz * (G₁ * (W_Bp1ᴴ * W_Bm1) * G₁) * Hz
  let Step2 := (G₁ * W_A1 * G₁) * (G₀ * W_A0 * G₀)
  let Step3 := Hz * ((G₁ * W_Bm1 * G₁) * (G₀ * W_Bp0 * G₀)) * Hz
  let W := Step3 * Step2 * Step1
  have hW_g : IsGateProduct (Geometry.sitesAndPairs S 1 1) (6 * K + rankTwoNodeOverhead) W := by
    have h1 := isGateProduct_conj_gate hHz_g
      (isGateProduct_conj_gate hG₁_g (hWBp1_g.conjTranspose.mul hWBm1_g))
    have h2 := (isGateProduct_conj_gate hG₁_g hWA1_g).mul (isGateProduct_conj_gate hG₀_g hWA0_g)
    have h3 := isGateProduct_conj_gate hHz_g
      ((isGateProduct_conj_gate hG₁_g hWBm1_g).mul (isGateProduct_conj_gate hG₀_g hWBp0_g))
    exact ((h3.mul h2).mul h1).mono (by simp only [rankTwoNodeOverhead]; omega)
  let Amid : Finset S := insert g₀ (insert g₁ AC)
  have hsub₀ : insert g₀ AC ⊆ Amid := fun s hs ↦ by
    simp only [Amid, Finset.mem_insert] at hs ⊢; rcases hs with rfl | hs
    · exact Or.inl rfl
    · exact Or.inr (Or.inr hs)
  have hsub₁ : insert g₁ AC ⊆ Amid := Finset.subset_insert g₀ (insert g₁ AC)
  have hHz_c : Commute Hz (zeroProj Amid) :=
    commute_zeroProj_of_disjoint (placeAt_mem_supportedOperators (X := Qudits S 2) z Qubit.hadamard)
      (by simp [Amid, hzg₀, hzg₁, hzAC])
  have hctrl_c : ∀ {D : Finset S} {M : QubitOp S} (b : Fin 2),
      M ∈ supportedOperators (Qudits S 2) D → Disjoint D AC → g₀ ∉ D → g₁ ∉ D →
      Commute (ctrlElem (siteProj c 1 * siteProj z b) M) (zeroProj Amid) := by
    intro D M b hMs hDAC hg0D hg1D
    refine commute_zeroProj_of_disjoint (D := insert c (insert z D)) ?_ ?_
    · have hp1 := supportedOperators_mono
        (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self c (insert z D)))
        (siteProj_mem_supportedOperators c 1)
      have hp2 := supportedOperators_mono (D' := insert c (insert z D))
        (Finset.singleton_subset_iff.mpr
          (Finset.mem_insert_of_mem (Finset.mem_insert_self z D)))
        (siteProj_mem_supportedOperators z b)
      have hm := supportedOperators_mono
        ((Finset.subset_insert z D).trans (Finset.subset_insert c (insert z D))) hMs
      exact add_mem (mul_mem (mul_mem hp1 hp2) hm) (sub_mem (one_mem _) (mul_mem hp1 hp2))
    · rw [Finset.disjoint_insert_left]
      refine ⟨by simp [Amid, hcg₀, hcg₁, hcAC], Finset.disjoint_insert_left.mpr
        ⟨by simp [Amid, hzg₀, hzg₁, hzAC], Finset.disjoint_insert_right.mpr
          ⟨hg0D, Finset.disjoint_insert_right.mpr ⟨hg1D, hDAC⟩⟩⟩⟩
  have hconj_Hz : ∀ {U₁ T₁ : QubitOp S},
      U₁ * zeroProj Amid = T₁ * zeroProj Amid →
      (Hz * U₁ * Hz) * zeroProj Amid = (Hz * T₁ * Hz) * zeroProj Amid := fun {U₁ T₁} h ↦ by
    calc (Hz * U₁ * Hz) * zeroProj Amid = Hz * (U₁ * zeroProj Amid) * Hz := by
          simp only [Matrix.mul_assoc, hHz_c.eq]
      _ = (Hz * T₁ * Hz) * zeroProj Amid := by rw [h]; simp only [Matrix.mul_assoc, hHz_c.eq]
  have hR_ch : (W_Bp1ᴴ * W_Bm1) * zeroProj AC = ctrlOn g₁ R * zeroProj AC := by
    have h := clean_mul hWBp1Dag_c hWBm1_c (commute_zeroProj_of_disjoint
      (ctrlOn_mem_supportedOperators hBms) (Finset.disjoint_insert_left.mpr ⟨hg₁AC, hBAC⟩))
    rwa [ctrlOn, ctrlOn, ctrlElem_mul (siteProj_isIdempotentElem g₁ 1)
      (commute_siteProj_of_notMem 1 (conjTranspose_mem_supported hBps) hg₁B)] at h
  have hS1 : Step1 * zeroProj Amid =
      (Hz * ctrlElem (siteProj c 1 * siteProj z 1) R * Hz) * zeroProj Amid :=
    hconj_Hz (clean_mono hsub₁ (guardGate_conj_ctrlOn_clean hcg₁.symm hzg₁.symm 1
      hcB hzB hg₁B hcAC hzAC hg₁AC hRs hR_ch))
  have hS2 : Step2 * zeroProj Amid =
      (ctrlElem (siteProj c 1 * siteProj z 1) A₁ *
        ctrlElem (siteProj c 1 * siteProj z 0) A₀) * zeroProj Amid :=
    clean_mul (clean_mono hsub₁ (guardGate_conj_ctrlOn_clean hcg₁.symm hzg₁.symm 1
        hcA hzA hg₁A hcAC hzAC hg₁AC hA₁s hWA1_c))
      (clean_mono hsub₀ (guardGate_conj_ctrlOn_clean hcg₀.symm hzg₀.symm 0
        hcA hzA hg₀A hcAC hzAC hg₀AC hA₀s hWA0_c))
      (hctrl_c 0 hA₀s hAAC hg₀A hg₁A)
  have hS3 : Step3 * zeroProj Amid =
      (Hz * (ctrlElem (siteProj c 1 * siteProj z 1) Bm *
        ctrlElem (siteProj c 1 * siteProj z 0) Bp) * Hz) * zeroProj Amid :=
    hconj_Hz (clean_mul
      (clean_mono hsub₁ (guardGate_conj_ctrlOn_clean hcg₁.symm hzg₁.symm 1
        hcB hzB hg₁B hcAC hzAC hg₁AC hBms hWBm1_c))
      (clean_mono hsub₀ (guardGate_conj_ctrlOn_clean hcg₀.symm hzg₀.symm 0
        hcB hzB hg₀B hcAC hzAC hg₀AC hBps hWBp0_c))
      (hctrl_c 0 hBps hBAC hg₀B hg₁B))
  have hW_Amid := clean_mul
    (clean_mul hS3 hS2 ((hctrl_c 1 hA₁s hAAC hg₀A hg₁A).mul_left (hctrl_c 0 hA₀s hAAC hg₀A hg₁A)))
    hS1 ((hHz_c.mul_left (hctrl_c 1 hRs hBAC hg₀B hg₁B)).mul_left hHz_c)
  have hz_cA : Commute (zeroProj Amid) (siteProj z 0) :=
    commute_of_mem_supportedOperators_of_disjoint (zeroProj_mem_supportedOperators Amid)
      (siteProj_mem_supportedOperators z 0)
      (Finset.disjoint_singleton_right.mpr (by simp [Amid, hzg₀, hzg₁, hzAC]))
  refine ⟨W, hW_g, ?_⟩
  rw [zeroProj_insert, ← Matrix.mul_assoc, hW_Amid, Matrix.mul_assoc, hz_cA.eq,
    ← Matrix.mul_assoc, rankTwo_sixCall_ideal_identity hcz hAB hcA hcB hzA hzB
      hA₀s hA₁s hB₀s hB₁s hBpu hRh hRsq, Matrix.mul_assoc, ← hz_cA.eq, ← Matrix.mul_assoc]

/-! ### Placement splitting along a cut and balanced-tree recursion -/

private def leftEmbed {S : Type} {N k : ℕ} (hk : k ≤ N) (data : Fin N ↪ S) : Fin k ↪ S :=
  ⟨fun i ↦ data ⟨i.val, by omega⟩, fun _ _ h ↦ Fin.ext (by
    have := congrArg Fin.val (data.injective h); exact this)⟩

private def rightEmbed {S : Type} {N k : ℕ} (hk : k ≤ N) (data : Fin N ↪ S) : Fin (N - k) ↪ S :=
  ⟨fun j ↦ data ⟨k + j.val, by omega⟩, fun _ _ h ↦ Fin.ext (by
    have := congrArg Fin.val (data.injective h); dsimp at this; omega)⟩

private theorem disjoint_leftEmbed_rightEmbed {S : Type} {N k : ℕ} (hk : k ≤ N)
    (data : Fin N ↪ S) :
    Disjoint (Finset.univ.map (leftEmbed hk data)) (Finset.univ.map (rightEmbed hk data)) := by
  rw [Finset.disjoint_left]
  intro s hsL hsR
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hsL
  obtain ⟨j, -, hji⟩ := Finset.mem_map.mp hsR
  have hv := congrArg Fin.val (data.injective hji)
  dsimp [leftEmbed, rightEmbed] at hv; omega

private theorem placeAlong_of_reindex_kronecker {S : Type} [Fintype S] [DecidableEq S]
    {N k : ℕ} (hk : k ≤ N) (data : Fin N ↪ S)
    (U : Matrix (Cfg 2 N) (Cfg 2 N) ℂ)
    (A : Matrix (Cfg 2 k) (Cfg 2 k) ℂ) (B : Matrix (Cfg 2 (N - k)) (Cfg 2 (N - k)) ℂ)
    (hU : U.reindex (splitConfigEquiv 2 N k hk) (splitConfigEquiv 2 N k hk) = A ⊗ₖ B) :
    placeAlong (X := Qudits S 2) data U =
      placeAlong (X := Qudits S 2) (leftEmbed hk data) A *
        placeAlong (X := Qudits S 2) (rightEmbed hk data) B := by
  ext σ τ
  rw [placeAlong_apply, Matrix.mul_apply]
  let DL := Finset.univ.map (leftEmbed hk data)
  let ρ₀ : Config (Qudits S 2) := fun v ↦ if v ∈ DL then τ v else σ v
  have hterm : ∀ ρ : Config (Qudits S 2),
      placeAlong (X := Qudits S 2) (leftEmbed hk data) A σ ρ *
        placeAlong (X := Qudits S 2) (rightEmbed hk data) B ρ τ =
      if (∀ v, (∀ u, data u ≠ v) → σ v = τ v) ∧ ρ = ρ₀ then
        A (fun i ↦ σ (leftEmbed hk data i)) (fun i ↦ τ (leftEmbed hk data i)) *
          B (fun j ↦ σ (rightEmbed hk data j)) (fun j ↦ τ (rightEmbed hk data j))
      else 0 := by
    intro ρ
    rw [placeAlong_apply, placeAlong_apply]
    by_cases hcond : (∀ v, (∀ u, data u ≠ v) → σ v = τ v) ∧ ρ = ρ₀
    · obtain ⟨hagree, rfl⟩ := hcond
      have hL : ∀ v, (∀ i, leftEmbed hk data i ≠ v) → σ v = ρ₀ v := fun v hv ↦ by
        have hnot : v ∉ DL := fun hm ↦ by
          obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hm; exact hv i rfl
        exact (ite_eq_right hnot).symm
      have hR : ∀ v, (∀ j, rightEmbed hk data j ≠ v) → ρ₀ v = τ v := fun v hv ↦ by
        by_cases hm : v ∈ DL
        · exact ite_eq_left hm
        · dsimp only [ρ₀]; rw [ite_eq_right hm]
          refine hagree v fun u hu ↦ ?_
          by_cases hu' : u.val < k
          · exact hm (Finset.mem_map.mpr ⟨⟨u.val, hu'⟩, Finset.mem_univ _, hu⟩)
          · exact hv ⟨u.val - k, by omega⟩ (show data ⟨k + (u.val - k), by omega⟩ = v by
              have heq : (⟨k + (u.val - k), by omega⟩ : Fin N) = u := Fin.ext (by dsimp; omega)
              rw [heq]; exact hu)
      have hρL : (fun i ↦ ρ₀ (leftEmbed hk data i)) = fun i ↦ τ (leftEmbed hk data i) :=
        funext fun i ↦ ite_eq_left (Finset.mem_map_of_mem _ (Finset.mem_univ i))
      have hρR : (fun j ↦ ρ₀ (rightEmbed hk data j)) = fun j ↦ σ (rightEmbed hk data j) :=
        funext fun j ↦ ite_eq_right
          (Finset.disjoint_right.mp (disjoint_leftEmbed_rightEmbed hk data)
            (Finset.mem_map_of_mem _ (Finset.mem_univ j)))
      rw [ite_eq_left hL, ite_eq_left hR, ite_eq_left ⟨hagree, rfl⟩, hρL, hρR]
    · rw [ite_eq_right hcond]
      split_ifs with hL hR
      · exfalso; apply hcond
        refine ⟨fun v hv ↦ (hL v fun i hi ↦ hv _ hi).trans (hR v fun j hj ↦ hv _ hj),
          funext fun v ↦ ?_⟩
        by_cases hm : v ∈ DL
        · obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hm
          rw [show ρ₀ (leftEmbed hk data i) = τ (leftEmbed hk data i) from
            ite_eq_left (Finset.mem_map_of_mem _ (Finset.mem_univ i))]
          exact hR _ fun j hj ↦ Finset.disjoint_left.mp (disjoint_leftEmbed_rightEmbed hk data)
            (Finset.mem_map_of_mem _ (Finset.mem_univ i))
            (hj ▸ Finset.mem_map_of_mem _ (Finset.mem_univ j))
        · rw [show ρ₀ v = σ v from ite_eq_right hm]
          exact (hL v fun i hi ↦ hm (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, hi⟩)).symm
      · simp
      · simp
      · simp
  simp only [hterm]
  by_cases hagree : ∀ v, (∀ u, data u ≠ v) → σ v = τ v
  · rw [ite_eq_left hagree]
    symm
    refine (Finset.sum_eq_single ρ₀ (fun ρ _ hρ ↦ ite_eq_right fun hc ↦ hρ hc.2)
      (fun h ↦ absurd (Finset.mem_univ ρ₀) h)).trans ?_
    rw [ite_eq_left ⟨hagree, rfl⟩]
    have hU' := congrFun (congrFun hU (splitConfigEquiv 2 N k hk (fun u ↦ σ (data u))))
      (splitConfigEquiv 2 N k hk (fun u ↦ τ (data u)))
    rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      kroneckerMap_apply] at hU'
    exact hU'.symm
  · rw [ite_eq_right hagree]; simp [hagree]

private theorem placeAlong_of_reindex_add_kronecker {S : Type} [Fintype S] [DecidableEq S]
    {N k : ℕ} (hk : k ≤ N) (data : Fin N ↪ S)
    (U : Matrix (Cfg 2 N) (Cfg 2 N) ℂ)
    (A₀ A₁ : Matrix (Cfg 2 k) (Cfg 2 k) ℂ) (B₀ B₁ : Matrix (Cfg 2 (N - k)) (Cfg 2 (N - k)) ℂ)
    (hU : U.reindex (splitConfigEquiv 2 N k hk) (splitConfigEquiv 2 N k hk) =
      A₀ ⊗ₖ B₀ + A₁ ⊗ₖ B₁) :
    placeAlong (X := Qudits S 2) data U =
      placeAlong (X := Qudits S 2) (leftEmbed hk data) A₀ *
        placeAlong (X := Qudits S 2) (rightEmbed hk data) B₀ +
      placeAlong (X := Qudits S 2) (leftEmbed hk data) A₁ *
        placeAlong (X := Qudits S 2) (rightEmbed hk data) B₁ := by
  let e := splitConfigEquiv 2 N k hk
  let U₀ : Matrix (Cfg 2 N) (Cfg 2 N) ℂ := (A₀ ⊗ₖ B₀).reindex e.symm e.symm
  let U₁ : Matrix (Cfg 2 N) (Cfg 2 N) ℂ := (A₁ ⊗ₖ B₁).reindex e.symm e.symm
  have hU₀ : U₀.reindex e e = A₀ ⊗ₖ B₀ := by
    simp only [U₀, reindex_apply, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
  have hU₁ : U₁.reindex e e = A₁ ⊗ₖ B₁ := by
    simp only [U₁, reindex_apply, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
  have hU_add : U = U₀ + U₁ := by
    apply (Matrix.reindex e e).injective
    rw [reindex_add_eq, hU₀, hU₁]; exact hU
  rw [hU_add, placeAlong_add, placeAlong_of_reindex_kronecker hk data U₀ A₀ B₀ hU₀,
    placeAlong_of_reindex_kronecker hk data U₁ A₁ B₁ hU₁]

private theorem single_site_ctrl_circuit {S : Type} [Fintype S] [DecidableEq S]
    (c : S) (data : Fin 1 ↪ S) (hc_data : c ∉ Finset.univ.map data) (A : Finset S)
    (U : Matrix (Cfg 2 1) (Cfg 2 1) ℂ) (hU : U ∈ unitaryGroup (Cfg 2 1) ℂ) :
    ∃ W : QubitOp S,
      IsGateProduct (Geometry.sitesAndPairs S 1 1) 1 W ∧
      W * zeroProj A = ctrlOn c (placeAlong (X := Qudits S 2) data U) * zeroProj A := by
  let W := ctrlOn c (placeAlong (X := Qudits S 2) data U)
  have hD : Finset.univ.map data = {data 0} := by ext s; simp
  have hUs : placeAlong (X := Qudits S 2) data U ∈ supportedOperators (Qudits S 2) {data 0} := by
    rw [← hD]; exact placeAlong_mem_supportedOperators (X := Qudits S 2) data U
  have hcd : c ≠ data 0 := fun h ↦ hc_data (h ▸ Finset.mem_map_of_mem data (Finset.mem_univ 0))
  exact ⟨W, isGateProduct_sitesAndPairs_of_mem_supportedOperators_pair hcd
    (ctrlOn_mem_unitaryGroup (commute_siteProj_of_notMem 1 hUs (by simp [hcd]))
      (placeAlong_mem_unitaryGroup (X := Qudits S 2) data hU))
    (ctrlOn_mem_supportedOperators hUs), rfl⟩

/-- Splitting `3 * (L + 1)` clean auxiliary qubits into the `3 * L` qubits passed to the
recursive calls and the three fresh qubits `z`, `g₀`, `g₁` of the six-call merge. -/
private theorem exists_aux_split {S : Type} [DecidableEq S] {L : ℕ}
    (aux : Fin (3 * (L + 1)) ↪ S) :
    ∃ (auxC : Fin (3 * L) ↪ S) (z g₀ g₁ : S),
      Finset.univ.map auxC ⊆ Finset.univ.map aux ∧
      Finset.univ.map aux = insert z (insert g₀ (insert g₁ (Finset.univ.map auxC))) ∧
      z ∉ Finset.univ.map auxC ∧ g₀ ∉ Finset.univ.map auxC ∧ g₁ ∉ Finset.univ.map auxC ∧
      z ≠ g₀ ∧ z ≠ g₁ ∧ z ∈ Finset.univ.map aux ∧ g₀ ∈ Finset.univ.map aux ∧
      g₁ ∈ Finset.univ.map aux := by
  let auxC : Fin (3 * L) ↪ S :=
    ⟨fun i ↦ aux ⟨i.val, by omega⟩, fun _ _ h ↦ Fin.ext (by
      have := congrArg Fin.val (aux.injective h); exact this)⟩
  have hnot : ∀ m (hm : m < 3 * (L + 1)), 3 * L ≤ m → aux ⟨m, hm⟩ ∉ Finset.univ.map auxC := by
    intro m hm hge hmem; obtain ⟨i, -, hi⟩ := Finset.mem_map.mp hmem
    have := congrArg Fin.val (aux.injective hi); dsimp [auxC] at this; omega
  have hmem : ∀ i, aux i ∈ Finset.univ.map aux :=
    fun i ↦ Finset.mem_map_of_mem aux (Finset.mem_univ _)
  refine ⟨auxC, aux ⟨3 * L, by omega⟩, aux ⟨3 * L + 1, by omega⟩, aux ⟨3 * L + 2, by omega⟩,
    fun s hs ↦ ?_, ?_, hnot _ _ le_rfl, hnot _ _ (by omega), hnot _ _ (by omega),
    fun h ↦ ?_, fun h ↦ ?_, hmem _, hmem _, hmem _⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hs
    exact hmem _
  · ext s; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨j, rfl⟩
      by_cases h1 : j.val < 3 * L
      · exact Or.inr (Or.inr (Or.inr ⟨⟨j.val, h1⟩, rfl⟩))
      · have hc : j.val = 3 * L ∨ j.val = 3 * L + 1 ∨ j.val = 3 * L + 2 := by omega
        rcases hc with h | h | h
        · exact Or.inl (congrArg aux (Fin.ext h))
        · exact Or.inr (Or.inl (congrArg aux (Fin.ext h)))
        · exact Or.inr (Or.inr (Or.inl (congrArg aux (Fin.ext h))))
    · rintro (rfl | rfl | rfl | ⟨i, rfl⟩)
      · exact ⟨⟨3 * L, by omega⟩, rfl⟩
      · exact ⟨⟨3 * L + 1, by omega⟩, rfl⟩
      · exact ⟨⟨3 * L + 2, by omega⟩, rfl⟩
      · exact ⟨⟨i.val, by omega⟩, rfl⟩
  · have := congrArg Fin.val (aux.injective h); dsimp at this; omega
  · have := congrArg Fin.val (aux.injective h); dsimp at this; omega

/-- **Balanced-tree controlled circuit recursion for consecutive cut rank at most two.**
On any ambient qubit register `S`, given a control qubit `c`, `N ≥ 1` data qubits
`data`, and `3 * L` clean auxiliary qubits `aux` (with `Nat.clog 2 N ≤ L`) that are
pairwise disjoint, every `N`-qubit unitary of consecutive operator cut ranks at most
two admits a clean controlled circuit of at most `rankTwoCtrlGateCount L` one- and
two-qubit gates on `Geometry.sitesAndPairs S 1 1`.

Source: `docs/audits/2026-10-02_mpu_rank_two_circuits.tex`, §3, proof of Theorem `thm:circuits`. -/
theorem exists_clean_controlled_rankTwo_circuit
    {S : Type} [Fintype S] [DecidableEq S] (L : ℕ) :
    ∀ {N : ℕ} (_hN : 1 ≤ N) (_hL : Nat.clog 2 N ≤ L)
      (c : S) (data : Fin N ↪ S) (aux : Fin (3 * L) ↪ S)
      (_hc_data : c ∉ Finset.univ.map data)
      (_hc_aux : c ∉ Finset.univ.map aux)
      (_hdata_aux : Disjoint (Finset.univ.map data) (Finset.univ.map aux))
      (U : Matrix (Cfg 2 N) (Cfg 2 N) ℂ)
      (_hU : U ∈ unitaryGroup (Cfg 2 N) ℂ)
      (_hbound : ∀ j : Fin (N + 1),
        cutRank (interval N 0 j.val) (operatorCoefficientTensor U) ≤ 2),
      ∃ W : QubitOp S,
        IsGateProduct (Geometry.sitesAndPairs S 1 1) (rankTwoCtrlGateCount L) W ∧
        W * zeroProj (Finset.univ.map aux) =
          ctrlOn c (placeAlong (X := Qudits S 2) data U) * zeroProj (Finset.univ.map aux) := by
  induction L with
  | zero =>
    intro N hN hL c data aux hc_data _ _ U hU _
    have hN1 : N = 1 := by
      have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp hL; omega
    subst hN1
    exact single_site_ctrl_circuit c data hc_data (Finset.univ.map aux) U hU
  | succ L ih =>
    intro N hN hL c data aux hc_data hc_aux hdata_aux U hU hbound
    by_cases hN1 : N = 1
    · subst hN1
      obtain ⟨W, hWg, hWc⟩ := single_site_ctrl_circuit c data hc_data (Finset.univ.map aux) U hU
      exact ⟨W, hWg.mono (rankTwoCtrlGateCount_mono (Nat.zero_le (L + 1))), hWc⟩
    · have hN2 : 2 ≤ N := by omega
      let k := N / 2
      have hk_le : k ≤ N := Nat.div_le_self N 2
      have hk_pos : 1 ≤ k := (midpoint_child_lengths N hN2).1
      have hr_pos : 1 ≤ N - k := (midpoint_child_lengths N hN2).2.2.1
      have hclog_L : Nat.clog 2 k ≤ L := by
        have hlt := (midpoint_child_clog_lt N hN2).1; change Nat.clog 2 (N / 2) ≤ L; omega
      have hclog_R : Nat.clog 2 (N - k) ≤ L := by
        have hlt := (midpoint_child_clog_lt N hN2).2; change Nat.clog 2 (N - N / 2) ≤ L; omega
      obtain ⟨auxC, z, g₀, g₁, hAC_sub, hAP_eq, hz_nAC, hg₀_nAC, hg₁_nAC, hzg₀, hzg₁, hz_in,
        hg₀_in, hg₁_in⟩ := exists_aux_split aux
      set AC : Finset S := Finset.univ.map auxC
      set AP : Finset S := Finset.univ.map aux
      have hcz : c ≠ z := fun h ↦ hc_aux (h ▸ hz_in)
      have hcg₀ : c ≠ g₀ := fun h ↦ hc_aux (h ▸ hg₀_in)
      have hcg₁ : c ≠ g₁ := fun h ↦ hc_aux (h ▸ hg₁_in)
      have hc_nAC : c ∉ AC := fun h ↦ hc_aux (hAC_sub h)
      let dataL := leftEmbed hk_le data; let dataR := rightEmbed hk_le data
      have hDL_sub : Finset.univ.map dataL ⊆ Finset.univ.map data := fun s hs ↦ by
        obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hs
        exact Finset.mem_map_of_mem data (Finset.mem_univ _)
      have hDR_sub : Finset.univ.map dataR ⊆ Finset.univ.map data := fun s hs ↦ by
        obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hs
        exact Finset.mem_map_of_mem data (Finset.mem_univ _)
      have hdisj_LR := disjoint_leftEmbed_rightEmbed hk_le data
      let eSplit := splitConfigEquiv 2 N k hk_le
      let U_s := U.reindex eSplit eSplit
      have hUs_u : U_s ∈ unitaryGroup (Cfg 2 k × Cfg 2 (N - k)) ℂ :=
        reindex_mem_unitaryGroup eSplit U hU
      have hrank_le : operatorSchmidtRank U_s ≤ 2 := by
        rw [← cutRank_operatorCoefficientTensor_eq_operatorSchmidtRank hk_le U]
        exact hbound ⟨k, by omega⟩
      have hrank_pos : 0 < operatorSchmidtRank U_s := by
        rw [← cutRank_operatorCoefficientTensor_eq_operatorSchmidtRank hk_le U]
        exact ManyBody.cutRank_pos (operatorCoefficientTensor_ne_zero (by decide) U hU)
      rcases (by omega : operatorSchmidtRank U_s = 1 ∨ operatorSchmidtRank U_s = 2) with hr1 | hr2
      · obtain ⟨A, B, hAu, hBu, hU_eq, hAm, hBm⟩ :=
          exists_unitary_kronecker_of_operatorSchmidtRank_one U_s hUs_u hr1
        obtain ⟨WA, hWA_g, hWA_c⟩ := ih hk_pos hclog_L c dataL auxC
          (fun h ↦ hc_data (hDL_sub h)) hc_nAC (hdata_aux.mono hDL_sub hAC_sub) A hAu
          (fun j ↦ (cutRank_le_of_mem_operatorBlockSpan_left hk_le U hAm j).trans
            (hbound ⟨j.val, by omega⟩))
        obtain ⟨WB, hWB_g, hWB_c⟩ := ih hr_pos hclog_R c dataR auxC
          (fun h ↦ hc_data (hDR_sub h)) hc_nAC (hdata_aux.mono hDR_sub hAC_sub) B hBu
          (fun j ↦ (cutRank_le_of_mem_operatorBlockSpan_right hk_le U hBm j).trans
            (hbound ⟨k + j.val, by omega⟩))
        refine ⟨WA * WB, (hWA_g.mul hWB_g).mono (by rw [rankTwoCtrlGateCount]; omega), ?_⟩
        have hB_comm := commute_zeroProj_of_disjoint
          (ctrlOn_mem_supportedOperators
            (placeAlong_mem_supportedOperators (X := Qudits S 2) dataR B))
          (Finset.disjoint_insert_left.mpr ⟨hc_nAC, hdata_aux.mono hDR_sub hAC_sub⟩)
        have hprod := clean_mul hWA_c hWB_c hB_comm
        rw [ctrlOn, ctrlOn, ctrlElem_mul (siteProj_isIdempotentElem c 1)
          (commute_siteProj_of_notMem 1
            (placeAlong_mem_supportedOperators (X := Qudits S 2) dataL A)
            (fun h ↦ hc_data (hDL_sub h))),
          ← placeAlong_of_reindex_kronecker hk_le data U A B hU_eq] at hprod
        exact clean_mono hAC_sub hprod
      · have hcall : ∀ {nA nB : ℕ} (hnA : 1 ≤ nA) (hnB : 1 ≤ nB)
            (hlogA : Nat.clog 2 nA ≤ L) (hlogB : Nat.clog 2 nB ≤ L)
            (dA : Fin nA ↪ S) (dB : Fin nB ↪ S)
            (hdA : Finset.univ.map dA ⊆ Finset.univ.map data)
            (hdB : Finset.univ.map dB ⊆ Finset.univ.map data)
            (hdAB : Disjoint (Finset.univ.map dA) (Finset.univ.map dB))
            (A₀ A₁ : Matrix (Cfg 2 nA) (Cfg 2 nA) ℂ) (B₀ B₁ : Matrix (Cfg 2 nB) (Cfg 2 nB) ℂ),
            A₀ ∈ unitaryGroup (Cfg 2 nA) ℂ → A₁ ∈ unitaryGroup (Cfg 2 nA) ℂ →
            B₀ + B₁ ∈ unitaryGroup (Cfg 2 nB) ℂ → B₀ - B₁ ∈ unitaryGroup (Cfg 2 nB) ℂ →
            ((B₀ + B₁)ᴴ * (B₀ - B₁)).IsHermitian →
            ((B₀ + B₁)ᴴ * (B₀ - B₁)) * ((B₀ + B₁)ᴴ * (B₀ - B₁)) = 1 →
            (∀ j : Fin (nA + 1), cutRank (interval nA 0 j.val)
              (operatorCoefficientTensor A₀) ≤ 2) →
            (∀ j : Fin (nA + 1), cutRank (interval nA 0 j.val)
              (operatorCoefficientTensor A₁) ≤ 2) →
            (∀ j : Fin (nB + 1), cutRank (interval nB 0 j.val)
              (operatorCoefficientTensor (B₀ + B₁)) ≤ 2) →
            (∀ j : Fin (nB + 1), cutRank (interval nB 0 j.val)
              (operatorCoefficientTensor (B₀ - B₁)) ≤ 2) →
            placeAlong (X := Qudits S 2) data U =
              placeAlong (X := Qudits S 2) dA A₀ * placeAlong (X := Qudits S 2) dB B₀ +
              placeAlong (X := Qudits S 2) dA A₁ * placeAlong (X := Qudits S 2) dB B₁ →
            ∃ W : QubitOp S,
              IsGateProduct (Geometry.sitesAndPairs S 1 1) (rankTwoCtrlGateCount (L + 1)) W ∧
              W * zeroProj AP =
                ctrlOn c (placeAlong (X := Qudits S 2) data U) * zeroProj AP := by
          intro nA nB hnA hnB hlogA hlogB dA dB hdA hdB hdAB A₀ A₁ B₀ B₁
            hA₀u hA₁u hBpu hBmu hRh hRsq hA₀b hA₁b hBpb hBmb hUp
          have haux_disj : ∀ {D : Finset S}, D ⊆ Finset.univ.map data →
              ∀ s ∈ AP, s ∉ D := fun hD s hs hm ↦ Finset.disjoint_left.mp hdata_aux (hD hm) hs
          obtain ⟨W_A0, hWA0_g, hWA0_c⟩ := ih hnA hlogA g₀ dA auxC
            (haux_disj hdA g₀ hg₀_in) hg₀_nAC (hdata_aux.mono hdA hAC_sub) A₀ hA₀u hA₀b
          obtain ⟨W_A1, hWA1_g, hWA1_c⟩ := ih hnA hlogA g₁ dA auxC
            (haux_disj hdA g₁ hg₁_in) hg₁_nAC (hdata_aux.mono hdA hAC_sub) A₁ hA₁u hA₁b
          obtain ⟨W_Bp0, hWBp0_g, hWBp0_c⟩ := ih hnB hlogB g₀ dB auxC
            (haux_disj hdB g₀ hg₀_in) hg₀_nAC (hdata_aux.mono hdB hAC_sub) (B₀ + B₁) hBpu hBpb
          obtain ⟨W_Bp1, hWBp1_g, hWBp1_c⟩ := ih hnB hlogB g₁ dB auxC
            (haux_disj hdB g₁ hg₁_in) hg₁_nAC (hdata_aux.mono hdB hAC_sub) (B₀ + B₁) hBpu hBpb
          obtain ⟨W_Bm1, hWBm1_g, hWBm1_c⟩ := ih hnB hlogB g₁ dB auxC
            (haux_disj hdB g₁ hg₁_in) hg₁_nAC (hdata_aux.mono hdB hAC_sub) (B₀ - B₁) hBmu hBmb
          have hpadd : placeAlong (X := Qudits S 2) dB B₀ + placeAlong (X := Qudits S 2) dB B₁ =
              placeAlong (X := Qudits S 2) dB (B₀ + B₁) :=
            (placeAlong_add (X := Qudits S 2) dB B₀ B₁).symm
          have hpsub : placeAlong (X := Qudits S 2) dB B₀ - placeAlong (X := Qudits S 2) dB B₁ =
              placeAlong (X := Qudits S 2) dB (B₀ - B₁) :=
            (placeAlong_sub (X := Qudits S 2) dB B₀ B₁).symm
          have hpR : (placeAlong (X := Qudits S 2) dB B₀ + placeAlong (X := Qudits S 2) dB B₁)ᴴ *
                (placeAlong (X := Qudits S 2) dB B₀ - placeAlong (X := Qudits S 2) dB B₁) =
              placeAlong (X := Qudits S 2) dB ((B₀ + B₁)ᴴ * (B₀ - B₁)) := by
            rw [hpadd, hpsub, ← placeAlong_conjTranspose (X := Qudits S 2) dB,
              ← placeAlong_mul (X := Qudits S 2) dB]
          obtain ⟨W, hWg, hWc⟩ := rankTwo_sixCall_assemble hcz hcg₀ hcg₁ hzg₀ hzg₁ hdAB
            (fun h ↦ hc_data (hdA h)) (fun h ↦ hc_data (hdB h)) hc_nAC
            (haux_disj hdA z hz_in) (haux_disj hdB z hz_in) hz_nAC
            (haux_disj hdA g₀ hg₀_in) (haux_disj hdB g₀ hg₀_in) hg₀_nAC
            (haux_disj hdA g₁ hg₁_in) (haux_disj hdB g₁ hg₁_in) hg₁_nAC
            (hdata_aux.mono hdA hAC_sub) (hdata_aux.mono hdB hAC_sub)
            (placeAlong_mem_supportedOperators (X := Qudits S 2) dA A₀)
            (placeAlong_mem_supportedOperators (X := Qudits S 2) dA A₁)
            (placeAlong_mem_supportedOperators (X := Qudits S 2) dB B₀)
            (placeAlong_mem_supportedOperators (X := Qudits S 2) dB B₁)
            (hpadd ▸ placeAlong_mem_unitaryGroup (X := Qudits S 2) dB hBpu)
            (hpR ▸ isHermitian_placeAlong (X := Qudits S 2) dB hRh)
            (by rw [hpR, ← placeAlong_mul (X := Qudits S 2) dB, hRsq,
              placeAlong_one (X := Qudits S 2) dB])
            hWA0_g hWA1_g hWBp0_g hWBp1_g hWBm1_g hWA0_c hWA1_c
            (hpadd ▸ hWBp0_c) (hpadd ▸ hWBp1_c) (hpsub ▸ hWBm1_c)
          exact ⟨W, hWg, by rw [hAP_eq, hUp]; exact hWc⟩
        rcases exists_two_controlled_sectors_of_operatorSchmidtRank_two U_s hUs_u hr2 with
          ⟨A₀, A₁, B₀, B₁, hA₀u, hA₁u, hU_eq, hBpu, hBmu, hRh, hRsq,
            hA₀m, hA₁m, hBpm, hBmm⟩ |
          ⟨A₀, A₁, B₀, B₁, hA₀u, hA₁u, hU_eq, hBpu, hBmu, hRh, hRsq,
            hA₀m, hA₁m, hBpm, hBmm⟩
        · exact hcall hk_pos hr_pos hclog_L hclog_R dataL dataR hDL_sub hDR_sub hdisj_LR
            A₀ A₁ B₀ B₁ hA₀u hA₁u hBpu hBmu hRh hRsq
            (fun j ↦ (cutRank_le_of_mem_operatorBlockSpan_left hk_le U hA₀m j).trans
              (hbound ⟨j.val, by omega⟩))
            (fun j ↦ (cutRank_le_of_mem_operatorBlockSpan_left hk_le U hA₁m j).trans
              (hbound ⟨j.val, by omega⟩))
            (fun j ↦ (cutRank_le_of_mem_operatorBlockSpan_right hk_le U hBpm j).trans
              (hbound ⟨k + j.val, by omega⟩))
            (fun j ↦ (cutRank_le_of_mem_operatorBlockSpan_right hk_le U hBmm j).trans
              (hbound ⟨k + j.val, by omega⟩))
            (placeAlong_of_reindex_add_kronecker hk_le data U A₀ A₁ B₀ B₁ hU_eq)
        · have hU_eq' : U_s = B₀ ⊗ₖ A₀ + B₁ ⊗ₖ A₁ := by
            ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
            simpa only [reindex_apply, submatrix_apply, Equiv.prodComm_symm,
              Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.add_apply, kroneckerMap_apply,
              mul_comm] using congrFun (congrFun hU_eq (j₁, i₁)) (j₂, i₂)
          have hswap2 : (U_s.reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _)).reindex
              (Equiv.prodComm _ _) (Equiv.prodComm _ _) = U_s := by ext ⟨i, j⟩ ⟨a, b⟩; rfl
          rw [hswap2] at hA₀m hA₁m
          have hUp := placeAlong_of_reindex_add_kronecker hk_le data U B₀ B₁ A₀ A₁ hU_eq'
          rw [(commute_of_mem_supportedOperators_of_disjoint
              (placeAlong_mem_supportedOperators (X := Qudits S 2) dataL B₀)
              (placeAlong_mem_supportedOperators (X := Qudits S 2) dataR A₀) hdisj_LR).eq,
            (commute_of_mem_supportedOperators_of_disjoint
              (placeAlong_mem_supportedOperators (X := Qudits S 2) dataL B₁)
              (placeAlong_mem_supportedOperators (X := Qudits S 2) dataR A₁) hdisj_LR).eq] at hUp
          exact hcall hr_pos hk_pos hclog_R hclog_L dataR dataL hDR_sub hDL_sub hdisj_LR.symm
            A₀ A₁ B₀ B₁ hA₀u hA₁u hBpu hBmu hRh hRsq
            (fun j ↦ (cutRank_le_of_mem_operatorBlockSpan_right hk_le U hA₀m j).trans
              (hbound ⟨k + j.val, by omega⟩))
            (fun j ↦ (cutRank_le_of_mem_operatorBlockSpan_right hk_le U hA₁m j).trans
              (hbound ⟨k + j.val, by omega⟩))
            (fun j ↦ (cutRank_le_of_mem_operatorBlockSpan_left hk_le U hBpm j).trans
              (hbound ⟨j.val, by omega⟩))
            (fun j ↦ (cutRank_le_of_mem_operatorBlockSpan_left hk_le U hBmm j).trans
              (hbound ⟨j.val, by omega⟩))
            hUp


end MPUCircuit

end
