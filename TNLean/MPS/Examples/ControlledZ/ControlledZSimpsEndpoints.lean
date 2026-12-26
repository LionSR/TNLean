/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.ControlledZ.ControlledZSimpsCharge
import TNLean.MPS.Examples.AbelianPhases.AbelianGroupH2
import QICLean.Algebra.Cohomology.CocycleCommPhase

/-!
# Charged SIMPS endpoint operators for the `∏ Z` string

This module constructs disjointly supported charged endpoint operators realizing the truncated
`∏ Z` string on any uniformly boundary-spanning split-index matrix product state (SIMPS), using
the commutator-phase classification of `H²(ℤ₂ × ℤ₂, ℂˣ)` from
`TNLean.MPS.Examples.AbelianPhases.AbelianGroupH2`.

Source context: Stephen (`arXiv:2404.15883`, Sections 3.4 and 3.4.4) and Franco-Rubio
(`arXiv:2502.20257`, line 3970).

## Main definitions and results

* `ControlledZGauging.windowCondOp`: window-conditional operator on `Fin N → Fin 2` acting on an
  interior block of `ℓ` sites conditioned on the two adjacent boundary bits.
* `ControlledZGauging.windowCondOp_mem_supportedOperators`: support of `windowCondOp` on the arc
  `[s, s + ℓ + 1]`.
* `ControlledZGauging.windowCondOp_cz_charge`: definite `∏ CZ` charge of `windowCondOp` when its
  nonzero matrix elements carry a constant parity-sign ratio.
* `ControlledZGauging.exists_charged_truncZ_endpoints_of_uniformBoundarySpanning`: construction
  of disjointly supported endpoint operators realizing `truncZOp N (ringArc N L R)` on a
  uniformly boundary-spanning SIMPS with definite `∏ CZ` charge equal to the commutator phase.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators ScalarCohomology
open Matrix ManyBody MPOTensor ScalarCohomology Fin.CommRing

namespace ControlledZGauging

/-! ### Local charged endpoint operators on uniformly boundary-spanning SIMPS -/

private theorem natCast_eq_mk {N n : ℕ} [NeZero N] (h : n < N) : ((n : ℕ) : Fin N) = ⟨n, h⟩ :=
  Fin.ext (Fin.val_cast_of_lt h)

/-- Operator on `Fin N → Fin 2` acting only on the `ℓ` interior sites `s + 1, ..., s + ℓ`,
conditioned on the fixed boundary bits `σ s` and `σ (s + ℓ + 1)`. -/
def windowCondOp (N s ℓ : ℕ) (h : s + ℓ + 1 < N)
    (coeff : Fin 2 → Fin 2 → (Fin ℓ → Fin 2) → (Fin ℓ → Fin 2) → ℂ) :
    Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  Matrix.of fun σ τ ↦
    if ∀ k : Fin N, ¬ (s + 1 ≤ k.val ∧ k.val ≤ s + ℓ) → σ k = τ k then
      coeff (σ ⟨s, by omega⟩) (σ ⟨s + ℓ + 1, h⟩)
        (fun j ↦ σ ⟨s + 1 + j.val, by omega⟩) (fun j ↦ τ ⟨s + 1 + j.val, by omega⟩)
    else 0

/-- A window-conditional operator on interior sites `s + 1, ..., s + ℓ` conditioned on `s` and
`s + ℓ + 1` is supported on the ring arc `[s, s + ℓ + 1]`. -/
theorem windowCondOp_mem_supportedOperators {N s ℓ : ℕ} (h : s + ℓ + 1 < N)
    (coeff : Fin 2 → Fin 2 → (Fin ℓ → Fin 2) → (Fin ℓ → Fin 2) → ℂ) :
    windowCondOp N s ℓ h coeff ∈
      supportedOperators (fun _ : Fin N ↦ Fin 2) (ringArc N s (s + ℓ + 1)) := by
  rw [mem_supportedOperators_iff]
  refine ⟨fun σ τ ⟨k, hk, hne⟩ ↦ ?_, fun σ τ σ' τ' hσ hτ h1 h2 ↦ ?_⟩
  · have hk' : ¬ (s ≤ k.val ∧ k.val ≤ s + ℓ + 1) := fun hmem ↦
      hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
    have hnot : ¬ ∀ m : Fin N, ¬ (s + 1 ≤ m.val ∧ m.val ≤ s + ℓ) → σ m = τ m :=
      fun hall ↦ hne (hall k (by omega))
    simp only [windowCondOp, Matrix.of_apply, eq_false hnot, ↓reduceIte]
  · simp only [windowCondOp, Matrix.of_apply]
    have hiff : (∀ k : Fin N, ¬ (s + 1 ≤ k.val ∧ k.val ≤ s + ℓ) → σ k = τ k) ↔
        (∀ k : Fin N, ¬ (s + 1 ≤ k.val ∧ k.val ≤ s + ℓ) → σ' k = τ' k) := by
      constructor <;> intro hall k hk
      · by_cases hmem : k ∈ ringArc N s (s + ℓ + 1)
        · rw [← hσ k hmem, ← hτ k hmem]; exact hall k hk
        · exact h2 k hmem
      · by_cases hmem : k ∈ ringArc N s (s + ℓ + 1)
        · rw [hσ k hmem, hτ k hmem]; exact hall k hk
        · exact h1 k hmem
    by_cases ha : ∀ k : Fin N, ¬ (s + 1 ≤ k.val ∧ k.val ≤ s + ℓ) → σ k = τ k
    · have hb := hiff.mp ha
      simp only [eq_true ha, eq_true hb, ↓reduceIte]
      have hs : σ ⟨s, by omega⟩ = σ' ⟨s, by omega⟩ :=
        hσ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
      have he : σ ⟨s + ℓ + 1, h⟩ = σ' ⟨s + ℓ + 1, h⟩ :=
        hσ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
      have hu : (fun j : Fin ℓ ↦ σ ⟨s + 1 + j.val, by omega⟩) =
          fun j : Fin ℓ ↦ σ' ⟨s + 1 + j.val, by omega⟩ := funext fun j ↦
        hσ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := j.isLt; omega⟩)
      have hu' : (fun j : Fin ℓ ↦ τ ⟨s + 1 + j.val, by omega⟩) =
          fun j : Fin ℓ ↦ τ' ⟨s + 1 + j.val, by omega⟩ := funext fun j ↦
        hτ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := j.isLt; omega⟩)
      rw [hs, he, hu, hu']
    · have hb : ¬ ∀ k : Fin N, ¬ (s + 1 ≤ k.val ∧ k.val ≤ s + ℓ) → σ' k = τ' k :=
        fun hb ↦ ha (hiff.mpr hb)
      simp only [eq_false ha, eq_false hb, ↓reduceIte]

/-- If every nonzero coefficient of `windowCondOp` links words whose `∏ CZ` boundary signs have
product `β`, then `windowCondOp` transforms with `∏ CZ` charge `β`. -/
theorem windowCondOp_cz_charge {N s ℓ : ℕ} [NeZero N] (h : s + ℓ + 1 < N)
    {coeff : Fin 2 → Fin 2 → (Fin ℓ → Fin 2) → (Fin ℓ → Fin 2) → ℂ} {β : ℂ}
    (hcoeff : ∀ a b u u', coeff a b u u' ≠ 0 →
      simpsWordCZSign a u b * simpsWordCZSign a u' b = β) :
    mpo (combinedFamily.tensor zmod2SqGenCZ) N * windowCondOp N s ℓ h coeff =
      β • (windowCondOp N s ℓ h coeff * mpo (combinedFamily.tensor zmod2SqGenCZ) N) := by
  have hU2 : mpo (combinedFamily.tensor zmod2SqGenCZ) N = Matrix.diagonal czPhase := by
    rw [mpo_combinedFamily]
    congr 1; funext σ
    exact Finset.prod_congr rfl fun k _ ↦ by simp [splitLegPhase, zmod2SqGenCZ]
  rw [hU2]
  ext σ τ
  rw [Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul]
  simp only [windowCondOp, Matrix.of_apply]
  split_ifs with hagree
  · by_cases hc0 : coeff (σ ⟨s, by omega⟩) (σ ⟨s + ℓ + 1, h⟩)
        (fun j ↦ σ ⟨s + 1 + j.val, by omega⟩) (fun j ↦ τ ⟨s + 1 + j.val, by omega⟩) = 0
    · simp [hc0]
    have hratio := czPhase_winUpd_mul (by omega : s + ℓ < N) σ
      (fun j ↦ σ ⟨s + 1 + j.val, by omega⟩) (fun j ↦ τ ⟨s + 1 + j.val, by omega⟩)
    rw [winUpd_eq_of_forall (by omega) fun _ _ ↦ rfl, winUpd_eq_of_forall (by omega) hagree,
      natCast_eq_mk (by omega : s < N), natCast_eq_mk h, hcoeff _ _ _ _ hc0] at hratio
    have hsq : czPhase τ * czPhase τ = 1 := by
      rw [czPhase, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun _ _ ↦ czSign_mul_self _ _
    linear_combination
      coeff (σ ⟨s, by omega⟩) (σ ⟨s + ℓ + 1, h⟩) (fun j ↦ σ ⟨s + 1 + j.val, by omega⟩)
        (fun j ↦ τ ⟨s + 1 + j.val, by omega⟩) * (czPhase τ * hratio - czPhase σ * hsq)
  · simp

/-- A window operator sums over the replacements of the labels inside the window. -/
private theorem windowCondOp_mulVec {N s ℓ : ℕ} (hs : s + ℓ + 1 < N)
    (c : Fin 2 → Fin 2 → (Fin ℓ → Fin 2) → (Fin ℓ → Fin 2) → ℂ) (v : (Fin N → Fin 2) → ℂ)
    (σ : Fin N → Fin 2) :
    (windowCondOp N s ℓ hs c *ᵥ v) σ =
      ∑ u, c (σ ⟨s, by omega⟩) (σ ⟨s + ℓ + 1, hs⟩) (fun j ↦ σ ⟨s + 1 + j.val, by omega⟩) u *
        v (winUpd s σ u) := by
  refine (mulVec_eq_sum_winUpd (by omega) (fun τ h ↦ ?_) v).trans
    (Finset.sum_congr rfl fun u _ ↦ congrArg (· * _) ?_)
  · by_contra hne
    exact h (ite_eq_right hne)
  · refine (ite_eq_left fun k hk ↦ (winUpd_of_notMem hk).symm).trans (congrArg _ ?_)
    exact funext fun j ↦ winUpd_of_mem rfl

/-- Let the coefficients `c a b u` expand `F a b u` in the open-word products with ends `a`, `b`.
Then the window operator replaces the window factor of a trace by `F`. -/
private theorem windowCondOp_mulVec_trace {N ℓ D : ℕ} [NeZero N]
    {S : Fin 2 → Fin 2 → Matrix (Fin D) (Fin D) ℂ} {s : ℕ}
    (hs : s + ℓ + 1 < N) {c : Fin 2 → Fin 2 → (Fin ℓ → Fin 2) → (Fin ℓ → Fin 2) → ℂ}
    {F : Matrix (Fin D) (Fin D) ℂ → Matrix (Fin D) (Fin D) ℂ}
    (hc : ∀ a b u, ∑ u', c a b u u' • simpsWordProd S a u' b = F (simpsWordProd S a u b))
    {A B : (Fin N → Fin 2) → Matrix (Fin D) (Fin D) ℂ} (hA : ∀ σ u, A (winUpd (ℓ := ℓ) s σ u) = A σ)
    (hB : ∀ σ u, B (winUpd (ℓ := ℓ) s σ u) = B σ) :
    windowCondOp N s ℓ hs c *ᵥ (fun σ ↦ (A σ * siteProd S σ s (s + ℓ + 1) * B σ).trace) =
      fun σ ↦ (A σ * F (siteProd S σ s (s + ℓ + 1)) * B σ).trace := by
  ext σ
  have hs' : s + ℓ < N := by omega
  have hself := siteProd_winUpd_self S hs' σ fun j ↦ σ ⟨s + 1 + j.val, by omega⟩
  rw [winUpd_eq_of_forall hs' fun _ _ ↦ rfl] at hself
  simp only [windowCondOp_mulVec, hA, hB, siteProd_winUpd_self S hs', hself, natCast_eq_mk hs,
    natCast_eq_mk (by omega : s < N), ← hc, Finset.mul_sum,
    Finset.sum_mul, Matrix.trace_sum, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul]

private theorem exists_charged_left_span_coeffs {D ℓ : ℕ} (hD : 0 < D)
    {S : Fin 2 → Fin 2 → Matrix (Fin D) (Fin D) ℂ}
    {ω : ScalarCocycle (Multiplicative (ZMod 2 × ZMod 2))}
    {ρ : ProjectiveRepresentation (D := D) ω}
    (hS : IsSplitIndexSymmetric S ρ) (hspan : IsUniformBoundarySpanning S ℓ)
    (a b : Fin 2) (u : Fin ℓ → Fin 2) :
    ∃ c : (Fin ℓ → Fin 2) → ℂ,
      (∑ u', c u' • simpsWordProd S a u' b =
        simpsWordProd S a u b * (ρ.X zmod2SqGenZ : Matrix (Fin D) (Fin D) ℂ)) ∧
      (∀ u', c u' ≠ 0 → simpsWordCZSign a u b * simpsWordCZSign a u' b =
        (ScalarCocycle.commPhase ω zmod2SqGenZ zmod2SqGenCZ : ℂ)) := by
  set β : ℂ := (ScalarCocycle.commPhase ω zmod2SqGenZ zmod2SqGenCZ : ℂ) with hβdef
  have hβ : β = 1 ∨ β = -1 := by
    rcases MPSTensor.MPOSymmetry.commPhase_klein_eq_one_or_neg_one
      (ScalarCocycle.isMulCocycle₂_of_projRep ρ hD) with h | h <;> simp [β, h]
  have hswap : (ScalarCocycle.commPhase ω zmod2SqGenCZ zmod2SqGenZ : ℂ) = β := by
    rw [ScalarCocycle.commPhase_swap, Units.val_inv_eq_inv_val, ← hβdef]
    rcases hβ with h | h <;> rw [h] <;> norm_num
  let s (v : Fin ℓ → Fin 2) : ℂ := simpsWordCZSign a v b
  have hs (v : Fin ℓ → Fin 2) : s v = 1 ∨ s v = -1 :=
    mul_self_eq_one_iff.1 (simpsWordCZSign_mul_self a v b)
  let P (v : Fin ℓ → Fin 2) : Matrix (Fin D) (Fin D) ℂ := simpsWordProd S a v b
  let X : Matrix (Fin D) (Fin D) ℂ := (ρ.X zmod2SqGenCZ : Matrix (Fin D) (Fin D) ℂ)
  let Xinv : Matrix (Fin D) (Fin D) ℂ :=
    (((ρ.X zmod2SqGenCZ)⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)
  let Z : Matrix (Fin D) (Fin D) ℂ := (ρ.X zmod2SqGenZ : Matrix (Fin D) (Fin D) ℂ)
  have hXP (v : Fin ℓ → Fin 2) : X * P v * Xinv = s v • P v := by
    rw [simpsWordProd_conj_X hS a v b, Matrix.smul_mul, Matrix.mul_assoc,
      Units.mul_inv (ρ.X zmod2SqGenCZ), Matrix.mul_one]
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1
    ((hspan.right a b).ge (Submodule.mem_top (x := P u * Z)))
  -- Conjugation by `X` multiplies `P u * Z` by the sign `s u * β`, and `P v` by `s v`.
  have hconj : (s u * β) • (P u * Z) = ∑ v, (s v * d v) • P v := by
    calc (s u * β) • (P u * Z) = X * (P u * Z) * Xinv := by
          rw [mul_smul, ← Matrix.mul_smul, ← hswap, ← projRep_conj_Z_by_X ρ, ← Matrix.smul_mul,
            ← hXP u]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Xinv X, Units.inv_mul (ρ.X zmod2SqGenCZ), Matrix.one_mul]
      _ = ∑ v, (s v * d v) • P v := by
          rw [← hd, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun v _ ↦ by
            rw [Matrix.mul_smul, Matrix.smul_mul, hXP v, smul_smul, mul_comm]
  -- So only the words with that sign contribute.
  refine ⟨fun v ↦ (1 + s u * β * s v) / 2 * d v, ?_, fun v hv ↦ ?_⟩
  · have hsq : (s u * β) * (s u * β) = 1 := by
      rcases hs u with h | h <;> rcases hβ with h' | h' <;> rw [h, h'] <;> norm_num
    calc ∑ v, ((1 + s u * β * s v) / 2 * d v) • P v
        = (1 / 2 : ℂ) • (∑ v, d v • P v + (s u * β) • ∑ v, (s v * d v) • P v) := by
          rw [Finset.smul_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
          exact Finset.sum_congr rfl fun v _ ↦ by module
      _ = P u * Z := by
          rw [hd, ← hconj, smul_smul, hsq]
          module
  · have hne : s u * β * s v ≠ -1 := fun h ↦ hv (by simp [h])
    change s u * s v = β
    rcases hs u with h | h <;> rcases hs v with h' | h' <;> rcases hβ with h'' | h'' <;>
      rw [h, h', h''] at hne ⊢ <;>
      first
        | (norm_num; done)
        | exact absurd (by norm_num) hne

/-- **Existence of locally supported charged endpoint operators for a uniformly boundary-spanning
SIMPS.** Given a uniformly boundary-spanning SIMPS `S` of length `ℓ` symmetric under `ρ` with
factor system `ω`, and endpoints `L ≤ R` with `ℓ + 1 ≤ L` and `R + ℓ + 2 < N`, there exist
operators `O_L` on `ringArc N (L - ℓ - 1) L` and `O_R` on `ringArc N (R + 1) (R + ℓ + 2)` such
that `O_L` has `∏ CZ` charge `commPhase ω zmod2SqGenZ zmod2SqGenCZ` and
`(O_L * O_R) *ᵥ simpsState S N = truncZOp N (ringArc N L R) *ᵥ simpsState S N`.
Source: `arXiv:2404.15883`, Sections 3.4 and 3.4.4. -/
theorem exists_charged_truncZ_endpoints_of_uniformBoundarySpanning {D N ℓ L R : ℕ} [NeZero N]
    (hD : 0 < D) (hL : ℓ + 1 ≤ L) (hLR : L ≤ R) (hR : R + ℓ + 2 < N)
    {S : Fin 2 → Fin 2 → Matrix (Fin D) (Fin D) ℂ}
    {ω : ScalarCocycle (Multiplicative (ZMod 2 × ZMod 2))}
    {ρ : ProjectiveRepresentation (D := D) ω}
    (hS : IsSplitIndexSymmetric S ρ) (hspan : IsUniformBoundarySpanning S ℓ) :
    ∃ O_L O_R : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ,
      O_L ∈ supportedOperators (fun _ : Fin N ↦ Fin 2) (ringArc N (L - ℓ - 1) L) ∧
      O_R ∈ supportedOperators (fun _ : Fin N ↦ Fin 2) (ringArc N (R + 1) (R + ℓ + 2)) ∧
      mpo (combinedFamily.tensor zmod2SqGenCZ) N * O_L =
        (ScalarCocycle.commPhase ω zmod2SqGenZ zmod2SqGenCZ : ℂ) •
          (O_L * mpo (combinedFamily.tensor zmod2SqGenCZ) N) ∧
      (O_L * O_R) *ᵥ simpsState S N = truncZOp N (ringArc N L R) *ᵥ simpsState S N := by
  let Z : Matrix (Fin D) (Fin D) ℂ := (ρ.X zmod2SqGenZ : Matrix (Fin D) (Fin D) ℂ)
  let Zinv : Matrix (Fin D) (Fin D) ℂ :=
    (((ρ.X zmod2SqGenZ)⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)
  have hZZinv : Z * Zinv = 1 := Units.mul_inv (ρ.X zmod2SqGenZ)
  choose cL hcL_sum hcL_charge using exists_charged_left_span_coeffs hD hS hspan
  choose cR hcR_sum using fun a b u ↦ (Submodule.mem_span_range_iff_exists_fun ℂ).1
    ((hspan.right a b).ge (Submodule.mem_top (x := Zinv * simpsWordProd S a u b)))
  let sL := L - ℓ - 1
  have hsL_end : sL + ℓ + 1 = L := by omega
  have hsL_lt : sL + ℓ + 1 < N := by omega
  have hsR_lt : (R + 1) + ℓ + 1 < N := by omega
  let O_L := windowCondOp N sL ℓ hsL_lt cL
  let O_R := windowCondOp N (R + 1) ℓ hsR_lt cR
  have hOL_supp : O_L ∈ supportedOperators (fun _ : Fin N ↦ Fin 2) (ringArc N (L - ℓ - 1) L) := by
    simpa only [sL, hsL_end] using windowCondOp_mem_supportedOperators hsL_lt cL
  have hOR_supp : O_R ∈ supportedOperators (fun _ : Fin N ↦ Fin 2)
      (ringArc N (R + 1) (R + ℓ + 2)) := by
    simpa only [show R + 1 + ℓ + 1 = R + ℓ + 2 by omega] using
      windowCondOp_mem_supportedOperators hsR_lt cR
  refine ⟨O_L, O_R, hOL_supp, hOR_supp, windowCondOp_cz_charge hsL_lt hcL_charge, ?_⟩
  have hψ : simpsState S N = fun σ ↦ (siteProd S σ 0 (R + 1) *
      siteProd S σ (R + 1) (R + 1 + ℓ + 1) * siteProd S σ (R + 1 + ℓ + 1) N).trace := by
    ext σ
    rw [siteProd_mul _ _ (by omega) (by omega), siteProd_mul _ _ (by omega) (by omega),
      simpsState_eq_trace_siteProd]
  have hφ : (fun σ : Fin N → Fin 2 ↦
      (siteProd S σ 0 (R + 1) * (Zinv * siteProd S σ (R + 1) (R + 1 + ℓ + 1)) *
      siteProd S σ (R + 1 + ℓ + 1) N).trace) = fun σ ↦ (siteProd S σ 0 sL *
        siteProd S σ sL (sL + ℓ + 1) *
          (siteProd S σ L (R + 1) * Zinv * siteProd S σ (R + 1) N)).trace := by
    ext σ
    rw [← siteProd_mul S σ (Nat.zero_le L) (by omega : L ≤ R + 1),
      ← siteProd_mul S σ (Nat.zero_le sL) (by omega : sL ≤ L),
      ← siteProd_mul S σ (by omega : R + 1 ≤ R + 1 + ℓ + 1) (by omega : _ ≤ N), hsL_end]
    simp only [Matrix.mul_assoc]
  rw [← Matrix.mulVec_mulVec]
  conv_lhs => rw [hψ]
  rw [windowCondOp_mulVec_trace hsR_lt (F := (Zinv * ·)) hcR_sum
    (fun σ u ↦ siteProd_winUpd (by omega) (.inl le_rfl) σ u)
    (fun σ u ↦ siteProd_winUpd (by omega) (.inr ⟨le_rfl, le_rfl⟩) σ u), hφ,
    windowCondOp_mulVec_trace hsL_lt (F := (· * Z)) hcL_sum
    (fun σ u ↦ siteProd_winUpd (by omega) (.inl le_rfl) σ u)
    (fun σ u ↦ by rw [siteProd_winUpd (by omega) (.inr ⟨hsL_end.le, by omega⟩),
      siteProd_winUpd (by omega) (.inr ⟨by omega, le_rfl⟩)])]
  ext σ
  have hZmid : Z * siteProd S σ L (R + 1) =
      (∏ k ∈ ringArc N L R, zSign (σ k)) • (siteProd S σ L (R + 1) * Z) :=
    siteProd_conj_Z hS (by omega) σ
  rw [truncZOp, Matrix.mulVec_diagonal, simpsState_eq_trace_siteProd, hsL_end,
    ← siteProd_mul S σ (Nat.zero_le sL) (by omega : sL ≤ N),
    ← siteProd_mul S σ (by omega : sL ≤ L) (by omega : L ≤ N),
    ← siteProd_mul S σ (by omega : L ≤ R + 1) (by omega : R + 1 ≤ N)]
  have h : Z * (siteProd S σ L (R + 1) * (Zinv * siteProd S σ (R + 1) N)) =
      (∏ k ∈ ringArc N L R, zSign (σ k)) • (siteProd S σ L (R + 1) * siteProd S σ (R + 1) N) := by
    rw [← Matrix.mul_assoc, hZmid, Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Z, hZZinv,
      Matrix.one_mul]
  simp only [Matrix.mul_assoc, h, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

end ControlledZGauging
