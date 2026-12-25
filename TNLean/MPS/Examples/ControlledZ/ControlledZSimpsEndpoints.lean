/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.ControlledZ.ControlledZSimpsCharge
import TNLean.MPS.Examples.AbelianPhases.AbelianGroupH2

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
    · have hsign := hcoeff _ _ _ _ hc0
      have hcz_ratio : czPhase σ * czPhase τ =
          simpsWordCZSign (σ ⟨s, by omega⟩)
            (fun j : Fin ℓ ↦ σ ⟨s + 1 + j.val, by have := j.isLt; omega⟩)
            (σ ⟨s + ℓ + 1, h⟩) *
          simpsWordCZSign (σ ⟨s, by omega⟩)
            (fun j : Fin ℓ ↦ τ ⟨s + 1 + j.val, by have := j.isLt; omega⟩)
            (σ ⟨s + ℓ + 1, h⟩) := by
        rw [czPhase, czPhase, ← Finset.prod_mul_distrib]
        have hsub : ringArc N s (s + ℓ) ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.prod_subset hsub]
        · rw [simpsWordCZSign, simpsWordCZSign, ← Finset.prod_mul_distrib]
          refine Finset.prod_bij (fun k hk ↦ ⟨k.val - s, by
              have := (Finset.mem_filter.mp hk).2; omega⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun k1 hk1 k2 hk2 heq ↦ by
              have h1 := (Finset.mem_filter.mp hk1).2
              have h2 := (Finset.mem_filter.mp hk2).2
              have hv := congrArg Fin.val heq; dsimp at hv; ext; omega)
            (fun j _ ↦ ⟨⟨s + j.val, by have := j.isLt; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := j.isLt; omega⟩,
              Fin.ext (by dsimp; omega)⟩)
            fun k hk ↦ ?_
          have hk' := (Finset.mem_filter.mp hk).2
          have hk1 : k + 1 = ⟨k.val + 1, by omega⟩ := fin_add_one_val_of_lt (by omega)
          have hσa : σ ⟨s, by omega⟩ = τ ⟨s, by omega⟩ := hagree _ (by dsimp; omega)
          have hσb : σ ⟨s + ℓ + 1, h⟩ = τ ⟨s + ℓ + 1, h⟩ := hagree _ (by dsimp; omega)
          rw [hk1]
          dsimp only
          congr 1
          · congr 1
            · split_ifs <;> (congr 1; ext; dsimp; omega)
            · split_ifs <;> (congr 1; ext; dsimp; omega)
          · congr 1
            · split_ifs
              · rw [hσa]; congr 1; ext; dsimp; omega
              · congr 1; ext; dsimp; omega
            · split_ifs
              · congr 1; ext; dsimp; omega
              · rw [hσb]; congr 1; ext; dsimp; omega
        · intro k _ hkNot
          have hk' : ¬ (s ≤ k.val ∧ k.val ≤ s + ℓ) := fun hm ↦
            hkNot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
          have h1 : σ k = τ k := hagree k (by omega)
          have h2 : σ (k + 1) = τ (k + 1) := by
            apply hagree (k + 1)
            by_cases hlt : k.val + 1 < N
            · have hk1 : k + 1 = ⟨k.val + 1, hlt⟩ := fin_add_one_val_of_lt hlt
              rw [hk1]; dsimp; omega
            · have heq : k = ⟨N - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
              rw [heq, fin_last_add_one]; dsimp; omega
          rw [h1, h2, czSign_mul_self]
      have hcz_sq : czPhase τ * czPhase τ = 1 := by
        rw [czPhase, ← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun _ _ ↦ czSign_mul_self _ _
      have hcz_eq : czPhase σ = β * czPhase τ := by
        calc czPhase σ = czPhase σ * (czPhase τ * czPhase τ) := by rw [hcz_sq, mul_one]
          _ = (czPhase σ * czPhase τ) * czPhase τ := by ring
          _ = β * czPhase τ := by rw [hcz_ratio, hsign]
      rw [hcz_eq]; ring
  · simp

/-! ### Insertion of a bond matrix by a window operator -/

section Window

variable {N ℓ D : ℕ} [NeZero N]

/-- Replace the labels of the sites `s + 1, ..., s + ℓ` by `u`. -/
private def winUpd (s : ℕ) (σ : Fin N → Fin 2) (u : Fin ℓ → Fin 2) : Fin N → Fin 2 :=
  fun k ↦ if h : s + 1 ≤ k.val ∧ k.val ≤ s + ℓ then u ⟨k.val - (s + 1), by omega⟩ else σ k

/-- The product of the site matrices of a split-index tensor over the sites `i, ..., j - 1`. -/
private def siteProd (S : Fin 2 → Fin 2 → Matrix (Fin D) (Fin D) ℂ) (σ : Fin N → Fin 2)
    (i j : ℕ) : Matrix (Fin D) (Fin D) ℂ :=
  (List.ofFn fun k : Fin (j - i) ↦
    S (σ ((i + k.val : ℕ) : Fin N)) (σ (((i + k.val : ℕ) : Fin N) + 1))).prod

private theorem siteProd_mul (S : Fin 2 → Fin 2 → Matrix (Fin D) (Fin D) ℂ) (σ : Fin N → Fin 2)
    {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    siteProd S σ i j * siteProd S σ j k = siteProd S σ i k := by
  rw [siteProd, siteProd, siteProd, ← List.prod_append]
  refine congrArg List.prod (List.ext_getElem (by simp; omega) fun n h _ ↦ ?_)
  simp only [List.getElem_append, List.getElem_ofFn, List.length_ofFn]
  split_ifs with hn
  · rfl
  · rw [show j + (n - (j - i)) = i + n by omega]

private theorem simpsState_eq_trace_siteProd (S : Fin 2 → Fin 2 → Matrix (Fin D) (Fin D) ℂ)
    (σ : Fin N → Fin 2) : simpsState S N σ = (siteProd S σ 0 N).trace := by
  simp [simpsState, siteProd]

/-- A product over sites outside the window does not see the replacement. -/
private theorem siteProd_winUpd {S : Fin 2 → Fin 2 → Matrix (Fin D) (Fin D) ℂ} {s i j : ℕ}
    (hs : s + ℓ + 1 < N) (h : j ≤ s ∨ s + ℓ + 1 ≤ i ∧ j ≤ N) (σ : Fin N → Fin 2)
    (u : Fin ℓ → Fin 2) : siteProd S (winUpd s σ u) i j = siteProd S σ i j := by
  refine congrArg (fun F ↦ (List.ofFn F).prod) (funext fun k ↦ ?_)
  have hk := k.isLt
  have hv : ((i + k.val : ℕ) : Fin N).val = i + k.val := Fin.val_cast_of_lt (by omega)
  refine congrArg₂ S (dite_eq_right (by omega)) (dite_eq_right ?_)
  rw [← Nat.cast_succ, Fin.val_natCast]
  obtain h' | h' : i + k.val + 1 < N ∨ i + k.val + 1 = N := by omega
  · rw [Nat.mod_eq_of_lt h']; omega
  · rw [Nat.succ_eq_add_one, h', Nat.mod_self]; omega

/-- The product over the window is the open-word product of the new labels. -/
private theorem siteProd_winUpd_self (S : Fin 2 → Fin 2 → Matrix (Fin D) (Fin D) ℂ) {s : ℕ}
    (hs : s + ℓ + 1 < N) (σ : Fin N → Fin 2) (u : Fin ℓ → Fin 2) :
    siteProd S (winUpd s σ u) s (s + ℓ + 1) =
      simpsWordProd S (σ ⟨s, by omega⟩) u (σ ⟨s + ℓ + 1, hs⟩) := by
  refine ofFn_prod_eq_simpsWordProd (a := s) S (winUpd s σ u) u
    (fun k : Fin (s + ℓ + 1 - s) ↦ ((s + k.val : ℕ) : Fin N))
    (fun k ↦ Fin.val_cast_of_lt (by omega)) (by omega) (fun k hk ↦ ?_) (fun k j hk ↦ ?_)
    fun k hk ↦ ?_
  · exact (dite_eq_right (by omega)).trans (congrArg σ (Fin.ext hk))
  · exact (dite_eq_left (by omega)).trans (congrArg u (Fin.ext (by dsimp only; omega)))
  · rw [show k + 1 = ⟨s + ℓ + 1, hs⟩ from (fin_add_one_val_of_lt (k := k.val) (by omega)).trans
      (Fin.ext (by dsimp only; omega))]
    exact dite_eq_right (by dsimp only; omega)

omit [NeZero N] in
private theorem winUpd_self {s : ℕ} (hs : s + ℓ + 1 < N) (σ : Fin N → Fin 2) :
    winUpd s σ (fun j : Fin ℓ ↦ σ ⟨s + 1 + j.val, by omega⟩) = σ := funext fun k ↦ by
  by_cases hk : s + 1 ≤ k.val ∧ k.val ≤ s + ℓ
  · exact (dite_eq_left hk).trans (congrArg σ (Fin.ext (by dsimp only; omega)))
  · exact dite_eq_right hk

omit [NeZero N] in
/-- A window operator sums over the replacements of the labels inside the window. -/
private theorem windowCondOp_mulVec {s : ℕ} (hs : s + ℓ + 1 < N)
    (c : Fin 2 → Fin 2 → (Fin ℓ → Fin 2) → (Fin ℓ → Fin 2) → ℂ) (v : (Fin N → Fin 2) → ℂ)
    (σ : Fin N → Fin 2) :
    (windowCondOp N s ℓ hs c *ᵥ v) σ =
      ∑ u, c (σ ⟨s, by omega⟩) (σ ⟨s + ℓ + 1, hs⟩) (fun j ↦ σ ⟨s + 1 + j.val, by omega⟩) u *
        v (winUpd s σ u) := by
  have hin (u : Fin ℓ → Fin 2) : (fun j : Fin ℓ ↦ winUpd s σ u ⟨s + 1 + j.val, by omega⟩) = u :=
    funext fun j ↦ (dite_eq_left (by dsimp only; omega)).trans
      (congrArg u (Fin.ext (by dsimp only; omega)))
  symm
  refine Finset.sum_of_injOn (winUpd s σ) (fun u _ u' _ h ↦ by rw [← hin u, h, hin u'])
    (fun _ _ ↦ Finset.mem_coe.2 (Finset.mem_univ _)) (fun τ _ hτ ↦ ?_) fun u _ ↦ ?_
  · refine mul_eq_zero_of_left (ite_eq_right fun h ↦ hτ ⟨fun j ↦ τ ⟨s + 1 + j.val, by omega⟩,
      Finset.mem_coe.2 (Finset.mem_univ _), funext fun k ↦ ?_⟩) _
    by_cases hk : s + 1 ≤ k.val ∧ k.val ≤ s + ℓ
    · exact (dite_eq_left hk).trans (congrArg τ (Fin.ext (by dsimp only; omega)))
    · exact (dite_eq_right hk).trans (h k hk)
  · have hout (k : Fin N) (hk : ¬ (s + 1 ≤ k.val ∧ k.val ≤ s + ℓ)) : σ k = winUpd s σ u k := by
      rw [winUpd, dite_eq_right hk]
    change _ = windowCondOp N s ℓ hs c σ (winUpd s σ u) * _
    rw [windowCondOp, Matrix.of_apply, ite_eq_left hout, hin]

/-- Let the coefficients `c a b u` expand `F a b u` in the open-word products with ends `a`, `b`.
Then the window operator replaces the window factor of a trace by `F`. -/
private theorem windowCondOp_mulVec_trace {S : Fin 2 → Fin 2 → Matrix (Fin D) (Fin D) ℂ} {s : ℕ}
    (hs : s + ℓ + 1 < N) {c : Fin 2 → Fin 2 → (Fin ℓ → Fin 2) → (Fin ℓ → Fin 2) → ℂ}
    {F : Matrix (Fin D) (Fin D) ℂ → Matrix (Fin D) (Fin D) ℂ}
    (hc : ∀ a b u, ∑ u', c a b u u' • simpsWordProd S a u' b = F (simpsWordProd S a u b))
    {A B : (Fin N → Fin 2) → Matrix (Fin D) (Fin D) ℂ} (hA : ∀ σ u, A (winUpd (ℓ := ℓ) s σ u) = A σ)
    (hB : ∀ σ u, B (winUpd (ℓ := ℓ) s σ u) = B σ) :
    windowCondOp N s ℓ hs c *ᵥ (fun σ ↦ (A σ * siteProd S σ s (s + ℓ + 1) * B σ).trace) =
      fun σ ↦ (A σ * F (siteProd S σ s (s + ℓ + 1)) * B σ).trace := by
  ext σ
  have hself := siteProd_winUpd_self S hs σ fun j ↦ σ ⟨s + 1 + j.val, by omega⟩
  rw [winUpd_self hs] at hself
  simp only [windowCondOp_mulVec, hA, hB, siteProd_winUpd_self S hs, hself, ← hc, Finset.mul_sum,
    Finset.sum_mul, Matrix.trace_sum, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul]

end Window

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
  have hω : groupCohomology.IsMulCocycle₂ ω := ScalarCocycle.isMulCocycle₂_of_projRep ρ hD
  let β : ℂ := (ScalarCocycle.commPhase ω zmod2SqGenZ zmod2SqGenCZ : ℂ)
  have hβ_sq : β ^ 2 = 1 := by
    rcases MPSTensor.MPOSymmetry.commPhase_klein_eq_one_or_neg_one hω with h | h <;>
      simp [β, h]
  have hβ_swap : (ScalarCocycle.commPhase ω zmod2SqGenCZ zmod2SqGenZ : ℂ) = β := by
    have hmul : (ScalarCocycle.commPhase ω zmod2SqGenCZ zmod2SqGenZ : ℂ) * β = 1 := by
      dsimp only [β]
      rw [ScalarCocycle.commPhase, ScalarCocycle.commPhase, Units.val_mul, Units.val_mul,
        Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]
      have h1 := (ω (zmod2SqGenZ, zmod2SqGenCZ)).ne_zero
      have h2 := (ω (zmod2SqGenCZ, zmod2SqGenZ)).ne_zero
      field_simp
    calc (ScalarCocycle.commPhase ω zmod2SqGenCZ zmod2SqGenZ : ℂ)
        = (ScalarCocycle.commPhase ω zmod2SqGenCZ zmod2SqGenZ : ℂ) * (β * β) := by
            rw [← sq, hβ_sq, mul_one]
      _ = ((ScalarCocycle.commPhase ω zmod2SqGenCZ zmod2SqGenZ : ℂ) * β) * β := by ring
      _ = β := by rw [hmul, one_mul]
  let X : Matrix (Fin D) (Fin D) ℂ := (ρ.X zmod2SqGenCZ : Matrix (Fin D) (Fin D) ℂ)
  let Xinv : Matrix (Fin D) (Fin D) ℂ :=
    (((ρ.X zmod2SqGenCZ)⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)
  let Z : Matrix (Fin D) (Fin D) ℂ := (ρ.X zmod2SqGenZ : Matrix (Fin D) (Fin D) ℂ)
  have hXXinv : X * Xinv = 1 := Units.mul_inv (ρ.X zmod2SqGenCZ)
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1
    ((hspan.right a b).ge (Submodule.mem_top (x := simpsWordProd S a u b * Z)))
  let lam : ℂ := simpsWordCZSign a u b * β
  have hlam_sq : lam * lam = 1 := by
    calc lam * lam = (simpsWordCZSign a u b * simpsWordCZSign a u b) * β ^ 2 := by ring
      _ = 1 := by rw [simpsWordCZSign_mul_self, hβ_sq, mul_one]
  let c : (Fin ℓ → Fin 2) → ℂ := fun u' ↦ ((1 + lam * simpsWordCZSign a u' b) / 2) * d u'
  refine ⟨c, ?_, ?_⟩
  · have hconj_M :
        X * (simpsWordProd S a u b * Z) * Xinv = lam • (simpsWordProd S a u b * Z) := by
      have h1 : X * simpsWordProd S a u b =
          simpsWordCZSign a u b • (simpsWordProd S a u b * X) := simpsWordProd_conj_X hS a u b
      have h2 : X * Z * Xinv = β • Z := by rw [← hβ_swap]; exact projRep_conj_Z_by_X ρ
      calc X * (simpsWordProd S a u b * Z) * Xinv
          = (X * simpsWordProd S a u b) * Z * Xinv := by simp only [Matrix.mul_assoc]
        _ = simpsWordCZSign a u b • (simpsWordProd S a u b * (X * Z * Xinv)) := by
              rw [h1, Matrix.smul_mul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]
        _ = lam • (simpsWordProd S a u b * Z) := by rw [h2, Matrix.mul_smul, smul_smul]
    have hconj_sum : X * (∑ u', d u' • simpsWordProd S a u' b) * Xinv =
        ∑ u', (d u' * simpsWordCZSign a u' b) • simpsWordProd S a u' b := by
      simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      refine Finset.sum_congr rfl fun u' _ ↦ ?_
      have h1 : X * simpsWordProd S a u' b =
          simpsWordCZSign a u' b • (simpsWordProd S a u' b * X) := simpsWordProd_conj_X hS a u' b
      rw [h1, Matrix.smul_mul, Matrix.mul_assoc, hXXinv, Matrix.mul_one, smul_smul]
    have hproj : (1 / 2 : ℂ) • ((simpsWordProd S a u b * Z) +
        lam • (X * (simpsWordProd S a u b * Z) * Xinv)) = simpsWordProd S a u b * Z := by
      rw [hconj_M, smul_smul, hlam_sq, one_smul, ← two_smul ℂ, smul_smul]; norm_num
    rw [← hproj, ← hd, hconj_sum, Finset.smul_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun u' _ ↦ ?_
    rw [smul_smul, ← add_smul, smul_smul]; congr 1; dsimp only [c]; ring
  · intro u' hne
    have hfac : 1 + lam * simpsWordCZSign a u' b ≠ 0 := fun h0 ↦ hne (by simp [c, h0])
    have hsq : (lam * simpsWordCZSign a u' b) ^ 2 = 1 := by
      calc (lam * simpsWordCZSign a u' b) ^ 2
          = (lam * lam) * (simpsWordCZSign a u' b * simpsWordCZSign a u' b) := by ring
        _ = 1 := by rw [hlam_sq, simpsWordCZSign_mul_self, mul_one]
    have heq1 : lam * simpsWordCZSign a u' b = 1 := by
      have h0 : (lam * simpsWordCZSign a u' b - 1) * (lam * simpsWordCZSign a u' b + 1) = 0 := by
        linear_combination hsq
      rcases mul_eq_zero.mp h0 with h | h
      · exact sub_eq_zero.mp h
      · exact absurd (by linear_combination h) hfac
    calc simpsWordCZSign a u b * simpsWordCZSign a u' b
        = β * (β * (simpsWordCZSign a u b * simpsWordCZSign a u' b)) := by
            rw [← mul_assoc, ← sq, hβ_sq, one_mul]
      _ = β * (lam * simpsWordCZSign a u' b) := by ring
      _ = β := by rw [heq1, mul_one]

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
    (fun σ u ↦ siteProd_winUpd hsR_lt (.inl le_rfl) σ u)
    (fun σ u ↦ siteProd_winUpd hsR_lt (.inr ⟨le_rfl, le_rfl⟩) σ u), hφ,
    windowCondOp_mulVec_trace hsL_lt (F := (· * Z)) hcL_sum
    (fun σ u ↦ siteProd_winUpd hsL_lt (.inl le_rfl) σ u)
    (fun σ u ↦ by rw [siteProd_winUpd hsL_lt (.inr ⟨hsL_end.le, by omega⟩),
      siteProd_winUpd hsL_lt (.inr ⟨by omega, le_rfl⟩)])]
  ext σ
  have hZmid : Z * siteProd S σ L (R + 1) =
      (∏ k ∈ ringArc N L R, zSign (σ k)) • (siteProd S σ L (R + 1) * Z) := by
    refine (list_prod_conj_of_step Z _ (fun k ↦ zSign (σ ((L + k.val : ℕ) : Fin N)))
      fun k ↦ ?_).trans (congrArg (· • _) ?_)
    · simpa only [splitLegPhase, zmod2SqGenZ, toAdd_ofAdd, ↓reduceIte, one_ne_zero, mul_one] using
        hS zmod2SqGenZ _ _
    · have hv (i : Fin (R + 1 - L)) : ((L + i.val : ℕ) : Fin N).val = L + i.val :=
        Fin.val_cast_of_lt (by omega)
      refine Finset.prod_bij (fun i _ ↦ ((L + i.val : ℕ) : Fin N))
        (fun i _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hv]; omega⟩)
        (fun i _ j _ h ↦ Fin.ext (by have := congrArg Fin.val h; rw [hv, hv] at this; omega))
        (fun k hk ↦ ?_) fun _ _ ↦ rfl
      have := (Finset.mem_filter.1 hk).2
      exact ⟨⟨k.val - L, by omega⟩, Finset.mem_univ _, Fin.ext (by rw [hv]; dsimp only; omega)⟩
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
