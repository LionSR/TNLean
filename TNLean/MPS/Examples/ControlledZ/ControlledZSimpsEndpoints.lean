/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.ControlledZ.ControlledZSimpsCharge
import TNLean.MPS.Examples.AbelianPhases.AbelianGroupH2
import TNLean.Tactic.MatrixReciprocalSmul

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

private theorem exists_span_coeffs {D ℓ : ℕ}
    (M : (Fin ℓ → Fin 2) → Matrix (Fin D) (Fin D) ℂ)
    (hspan : Submodule.span ℂ (Set.range M) = ⊤) (Y : Matrix (Fin D) (Fin D) ℂ) :
    ∃ d : (Fin ℓ → Fin 2) → ℂ, ∑ u, d u • M u = Y := by
  have hmem : Y ∈ Submodule.span ℂ (Set.range M) := hspan ▸ Submodule.mem_top
  induction hmem using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨u₀, rfl⟩ := hz
    refine ⟨fun u ↦ if u = u₀ then 1 else 0, ?_⟩
    rw [Finset.sum_eq_single u₀]
    · simp
    · intro u _ hu; simp [hu]
    · intro h; exact absurd (Finset.mem_univ u₀) h
  | zero => exact ⟨0, by simp⟩
  | add a b _ _ iha ihb =>
    obtain ⟨da, hda⟩ := iha; obtain ⟨db, hdb⟩ := ihb
    exact ⟨da + db, by simp [add_smul, Finset.sum_add_distrib, hda, hdb]⟩
  | smul c a _ iha =>
    obtain ⟨da, hda⟩ := iha
    exact ⟨c • da, by simp [mul_smul, ← Finset.smul_sum, hda]⟩

private def twoWinUpd {N ℓ L R : ℕ} (hL : ℓ + 1 ≤ L) (σ : Fin N → Fin 2) (uL uR : Fin ℓ → Fin 2) :
    Fin N → Fin 2 :=
  fun k ↦
    if h1 : L - ℓ ≤ k.val ∧ k.val ≤ L - 1 then uL ⟨k.val - (L - ℓ), by omega⟩
    else if h2 : R + 2 ≤ k.val ∧ k.val ≤ R + 1 + ℓ then uR ⟨k.val - (R + 2), by omega⟩
    else σ k

section TwoWinUpd

variable {N ℓ L R : ℕ} {hL : ℓ + 1 ≤ L} {σ : Fin N → Fin 2} {uL uR : Fin ℓ → Fin 2}

private theorem twoWinUpd_left (k : Fin N) (j : Fin ℓ) (h : k.val = L - ℓ + j.val) :
    twoWinUpd (L := L) (R := R) hL σ uL uR k = uL j := by
  have := j.isLt
  dsimp only [twoWinUpd]
  rw [dite_eq_left (by omega)]
  exact congrArg uL (Fin.ext (by dsimp only; omega))

private theorem twoWinUpd_right (hLR : L ≤ R) (k : Fin N) (j : Fin ℓ)
    (h : k.val = R + 2 + j.val) : twoWinUpd (L := L) (R := R) hL σ uL uR k = uR j := by
  have := j.isLt
  dsimp only [twoWinUpd]
  rw [dite_eq_right (by omega), dite_eq_left (by omega)]
  exact congrArg uR (Fin.ext (by dsimp only; omega))

private theorem twoWinUpd_of_not {k : Fin N} (h1 : ¬ (L - ℓ ≤ k.val ∧ k.val ≤ L - 1))
    (h2 : ¬ (R + 2 ≤ k.val ∧ k.val ≤ R + 1 + ℓ)) :
    twoWinUpd (L := L) (R := R) hL σ uL uR k = σ k := by
  dsimp only [twoWinUpd]
  rw [dite_eq_right h1, dite_eq_right h2]

private theorem twoWinUpd_add_one_of_not [NeZero N] {k : Fin N}
    (h1 : ¬ (L - ℓ ≤ k.val + 1 ∧ k.val + 1 ≤ L - 1))
    (h2 : ¬ (R + 2 ≤ k.val + 1 ∧ k.val + 1 ≤ R + 1 + ℓ)) :
    twoWinUpd (L := L) (R := R) hL σ uL uR (k + 1) = σ (k + 1) := by
  by_cases hlt : k.val + 1 < N
  · rw [fin_add_one_val_of_lt (k := k.val) hlt]
    exact twoWinUpd_of_not h1 h2
  · have hk : k = ⟨N - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ := Fin.ext (by dsimp only; omega)
    rw [hk, fin_last_add_one]
    exact twoWinUpd_of_not (by dsimp only; omega) (by dsimp only; omega)

private theorem twoWinUpd_congr_right {uR' : Fin ℓ → Fin 2} {k : Fin N}
    (h : ¬ (R + 2 ≤ k.val ∧ k.val ≤ R + 1 + ℓ)) :
    twoWinUpd (L := L) (R := R) hL σ uL uR k = twoWinUpd (L := L) (R := R) hL σ uL uR' k := by
  dsimp only [twoWinUpd]
  rw [dite_eq_right h, dite_eq_right h]

end TwoWinUpd

private theorem simpsState_twoWinUpd {D N ℓ L R : ℕ} [NeZero N]
    (hL : ℓ + 1 ≤ L) (hLR : L ≤ R) (hR : R + ℓ + 2 < N)
    (S : Fin 2 → Fin 2 → Matrix (Fin D) (Fin D) ℂ) (σ : Fin N → Fin 2) (uL uR : Fin ℓ → Fin 2) :
    simpsState S N (twoWinUpd (L := L) (R := R) hL σ uL uR) =
      ((List.ofFn fun i : Fin (L - ℓ - 1) ↦
          S (σ ⟨i.val, by omega⟩) (σ (⟨i.val, by omega⟩ + 1))).prod *
        simpsWordProd S (σ ⟨L - ℓ - 1, by omega⟩) uL (σ ⟨L, by omega⟩) *
        (List.ofFn fun i : Fin (R + 1 - L) ↦
          S (σ ⟨L + i.val, by omega⟩) (σ (⟨L + i.val, by omega⟩ + 1))).prod *
        simpsWordProd S (σ ⟨R + 1, by omega⟩) uR (σ ⟨R + ℓ + 2, by omega⟩) *
        (List.ofFn fun i : Fin (N - (R + ℓ + 2)) ↦
          S (σ ⟨R + ℓ + 2 + i.val, by omega⟩) (σ (⟨R + ℓ + 2 + i.val, by omega⟩ + 1))).prod).trace
    := by
  let sL := L - ℓ - 1
  let upd := twoWinUpd (L := L) (R := R) hL σ uL uR
  let f : Fin N → Matrix (Fin D) (Fin D) ℂ := fun k ↦ S (upd k) (upd (k + 1))
  rw [simpsState, list_ofFn_split f (k := R + ℓ + 2) (by omega),
    list_ofFn_split (fun i : Fin (R + ℓ + 2) ↦ f ⟨i.val, by omega⟩) (k := R + 1) (by omega),
    list_ofFn_split (fun i : Fin (R + 1) ↦ f ⟨i.val, by omega⟩) (k := L) (by omega),
    list_ofFn_split (fun i : Fin L ↦ f ⟨i.val, by omega⟩) (k := sL) (by omega)]
  simp only [List.prod_append]
  have hpre : (List.ofFn fun i : Fin sL ↦ f ⟨i.val, by omega⟩).prod =
      (List.ofFn fun i : Fin sL ↦ S (σ ⟨i.val, by omega⟩) (σ (⟨i.val, by omega⟩ + 1))).prod :=
    congrArg (fun F ↦ (List.ofFn F).prod) (funext fun i ↦ congrArg₂ S
      (twoWinUpd_of_not (by dsimp only; omega) (by dsimp only; omega))
      (twoWinUpd_add_one_of_not (by dsimp only; omega) (by dsimp only; omega)))
  have hLblk : (List.ofFn fun i : Fin (L - sL) ↦ f ⟨sL + i.val, by omega⟩).prod =
      simpsWordProd S (σ ⟨sL, by omega⟩) uL (σ ⟨L, by omega⟩) := by
    refine ofFn_prod_eq_simpsWordProd (a := sL) S upd uL _ (fun _ ↦ rfl) (by omega)
      (fun k hk ↦ ?_) (fun k j hk ↦ twoWinUpd_left k j (by omega)) fun k hk ↦ ?_
    · exact (twoWinUpd_of_not (by omega) (by omega)).trans (congrArg σ (Fin.ext hk))
    · refine (twoWinUpd_add_one_of_not (by omega) (by omega)).trans (congrArg σ ?_)
      exact (fin_add_one_val_of_lt (k := k.val) (by omega)).trans (Fin.ext (by dsimp only; omega))
  have hmid : (List.ofFn fun i : Fin (R + 1 - L) ↦ f ⟨L + i.val, by omega⟩).prod =
      (List.ofFn fun i : Fin (R + 1 - L) ↦
        S (σ ⟨L + i.val, by omega⟩) (σ (⟨L + i.val, by omega⟩ + 1))).prod :=
    congrArg (fun F ↦ (List.ofFn F).prod) (funext fun i ↦ congrArg₂ S
      (twoWinUpd_of_not (by dsimp only; omega) (by dsimp only; omega))
      (twoWinUpd_add_one_of_not (by dsimp only; omega) (by dsimp only; omega)))
  have hRblk : (List.ofFn fun i : Fin (R + ℓ + 2 - (R + 1)) ↦
        f ⟨R + 1 + i.val, by omega⟩).prod =
      simpsWordProd S (σ ⟨R + 1, by omega⟩) uR (σ ⟨R + ℓ + 2, by omega⟩) := by
    refine ofFn_prod_eq_simpsWordProd (a := R + 1) S upd uR _ (fun _ ↦ rfl) (by omega)
      (fun k hk ↦ ?_) (fun k j hk ↦ twoWinUpd_right hLR k j (by omega)) fun k hk ↦ ?_
    · exact (twoWinUpd_of_not (by omega) (by omega)).trans (congrArg σ (Fin.ext hk))
    · refine (twoWinUpd_add_one_of_not (by omega) (by omega)).trans (congrArg σ ?_)
      exact (fin_add_one_val_of_lt (k := k.val) (by omega)).trans (Fin.ext (by dsimp only; omega))
  have hsuf : (List.ofFn fun i : Fin (N - (R + ℓ + 2)) ↦
        f ⟨R + ℓ + 2 + i.val, by omega⟩).prod =
      (List.ofFn fun i : Fin (N - (R + ℓ + 2)) ↦
        S (σ ⟨R + ℓ + 2 + i.val, by omega⟩) (σ (⟨R + ℓ + 2 + i.val, by omega⟩ + 1))).prod :=
    congrArg (fun F ↦ (List.ofFn F).prod) (funext fun i ↦ congrArg₂ S
      (twoWinUpd_of_not (by dsimp only; omega) (by dsimp only; omega))
      (twoWinUpd_add_one_of_not (by dsimp only; omega) (by dsimp only; omega)))
  rw [hpre, hLblk, hmid, hRblk, hsuf]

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
  obtain ⟨d, hd⟩ := exists_span_coeffs (fun u' ↦ simpsWordProd S a u' b) (hspan.right a b)
    (simpsWordProd S a u b * Z)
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
  have hcR_ex (a b : Fin 2) (u : Fin ℓ → Fin 2) :
      ∃ c : (Fin ℓ → Fin 2) → ℂ,
        ∑ u', c u' • simpsWordProd S a u' b = Zinv * simpsWordProd S a u b :=
    exists_span_coeffs (fun u' ↦ simpsWordProd S a u' b) (hspan.right a b)
      (Zinv * simpsWordProd S a u b)
  choose cR hcR_sum using hcR_ex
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
  have hdisj : Disjoint (ringArc N (L - ℓ - 1) L) (ringArc N (R + 1) (R + ℓ + 2)) :=
    Finset.disjoint_left.mpr fun k h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  refine ⟨O_L, O_R, hOL_supp, hOR_supp, windowCondOp_cz_charge hsL_lt hcL_charge, ?_⟩
  ext σ
  rw [Matrix.mulVec, dotProduct, truncZOp, Matrix.mulVec_diagonal]
  let upd (uL uR : Fin ℓ → Fin 2) := twoWinUpd (L := L) (R := R) hL σ uL uR
  let uL0 : Fin ℓ → Fin 2 := fun j ↦ σ ⟨sL + 1 + j.val, by have := j.isLt; omega⟩
  let uR0 : Fin ℓ → Fin 2 := fun j ↦ σ ⟨R + 2 + j.val, by have := j.isLt; omega⟩
  have hself_left (uL : Fin ℓ → Fin 2) (k : Fin N) (hk : ¬ (L - ℓ ≤ k.val ∧ k.val ≤ L - 1)) :
      upd uL uR0 k = σ k := by
    by_cases hkR : R + 2 ≤ k.val ∧ k.val ≤ R + 1 + ℓ
    · exact (twoWinUpd_right hLR k ⟨k.val - (R + 2), by omega⟩ (by dsimp only; omega)).trans
        (congrArg σ (Fin.ext (by dsimp only; omega)))
    · exact twoWinUpd_of_not hk hkR
  have hupd_self : upd uL0 uR0 = σ := funext fun k ↦ by
    by_cases hk : L - ℓ ≤ k.val ∧ k.val ≤ L - 1
    · exact (twoWinUpd_left k ⟨k.val - (L - ℓ), by omega⟩ (by dsimp only; omega)).trans
        (congrArg σ (Fin.ext (by dsimp only; omega)))
    · exact hself_left uL0 k hk
  have hupd_inj : Function.Injective (fun p : (Fin ℓ → Fin 2) × (Fin ℓ → Fin 2) ↦ upd p.1 p.2) := by
    intro p q hpq
    refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
    · exact (twoWinUpd_left _ j rfl).symm.trans
        ((congrFun hpq ⟨L - ℓ + j.val, by omega⟩).trans (twoWinUpd_left _ j rfl))
    · exact (twoWinUpd_right hLR _ j rfl).symm.trans
        ((congrFun hpq ⟨R + 2 + j.val, by omega⟩).trans (twoWinUpd_right hLR _ j rfl))
  have hentry_zero {τ : Fin N → Fin 2}
      (hnot : ¬ ∃ p : (Fin ℓ → Fin 2) × (Fin ℓ → Fin 2), upd p.1 p.2 = τ) :
      (O_L * O_R) σ τ = 0 := by
    rw [mul_apply_of_mem_supportedOperators_of_disjoint hOL_supp hOR_supp hdisj]
    by_cases h1 : ∀ k : Fin N, ¬ (sL + 1 ≤ k.val ∧ k.val ≤ sL + ℓ) →
        σ k = (if k ∈ ringArc N (L - ℓ - 1) L then τ k else σ k)
    · by_cases h2 : ∀ k : Fin N, ¬ (R + 2 ≤ k.val ∧ k.val ≤ R + 1 + ℓ) →
          (if k ∈ ringArc N (L - ℓ - 1) L then τ k else σ k) = τ k
      · exfalso; apply hnot
        refine ⟨(fun j ↦ τ ⟨L - ℓ + j.val, by omega⟩, fun j ↦ τ ⟨R + 2 + j.val, by omega⟩),
          funext fun k ↦ ?_⟩
        dsimp only [upd, twoWinUpd]
        split_ifs with ha hb
        · congr 1; ext; dsimp; omega
        · congr 1; ext; dsimp; omega
        · exact (h1 k (by omega)).trans (h2 k hb)
      · have hzero : O_R (fun k ↦ if k ∈ ringArc N (L - ℓ - 1) L then τ k else σ k) τ = 0 := by
          simp only [O_R, windowCondOp, Matrix.of_apply,
            show R + 1 + 1 = R + 2 by omega, h2, ↓reduceIte]
        rw [hzero, mul_zero]
    · have hzero : O_L σ (fun k ↦ if k ∈ ringArc N (L - ℓ - 1) L then τ k else σ k) = 0 := by
        simp only [O_L, windowCondOp, Matrix.of_apply, h1, ↓reduceIte]
      rw [hzero, zero_mul]
  have hentry_upd (uL uR : Fin ℓ → Fin 2) :
      (O_L * O_R) σ (upd uL uR) =
        cL (σ ⟨sL, by omega⟩) (σ ⟨L, by omega⟩) uL0 uL *
        cR (σ ⟨R + 1, by omega⟩) (σ ⟨R + ℓ + 2, by omega⟩) uR0 uR := by
    rw [mul_apply_of_mem_supportedOperators_of_disjoint hOL_supp hOR_supp hdisj]
    have hmid : (fun k : Fin N ↦ if k ∈ ringArc N (L - ℓ - 1) L then upd uL uR k else σ k) =
        upd uL uR0 := funext fun k ↦ by
      by_cases hk : k ∈ ringArc N (L - ℓ - 1) L
      · have hk' := (Finset.mem_filter.mp hk).2
        rw [ite_eq_left hk]
        exact twoWinUpd_congr_right (by omega)
      · have hk' : ¬ (L - ℓ - 1 ≤ k.val ∧ k.val ≤ L) := fun hm ↦
          hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
        rw [ite_eq_right hk]
        exact (hself_left uL k (by omega)).symm
    rw [hmid]
    have h1 : ∀ k : Fin N, ¬ (sL + 1 ≤ k.val ∧ k.val ≤ sL + ℓ) → σ k = upd uL uR0 k :=
      fun k hk ↦ (hself_left uL k (by omega)).symm
    have h2 : ∀ k : Fin N, ¬ (R + 1 + 1 ≤ k.val ∧ k.val ≤ R + 1 + ℓ) →
        upd uL uR0 k = upd uL uR k :=
      fun k hk ↦ twoWinUpd_congr_right (by omega)
    simp only [O_L, O_R, windowCondOp, Matrix.of_apply, eq_true h1, eq_true h2, ↓reduceIte]
    have hL_end : σ ⟨sL + ℓ + 1, by omega⟩ = σ ⟨L, by omega⟩ :=
      congrArg σ (Fin.ext (by dsimp [sL]; omega))
    have hL_u : (fun j : Fin ℓ ↦ upd uL uR0 ⟨sL + 1 + j.val, by omega⟩) = uL :=
      funext fun j ↦ twoWinUpd_left _ j (by dsimp only; omega)
    have hR_start : upd uL uR0 ⟨R + 1, by omega⟩ = σ ⟨R + 1, by omega⟩ :=
      twoWinUpd_of_not (by dsimp only; omega) (by dsimp only; omega)
    have hR_end : upd uL uR0 ⟨R + 1 + ℓ + 1, by omega⟩ = σ ⟨R + ℓ + 2, by omega⟩ :=
      (twoWinUpd_of_not (by dsimp only; omega) (by dsimp only; omega)).trans
        (congrArg σ (Fin.ext (by dsimp only; omega)))
    have hR_u0 : (fun j : Fin ℓ ↦ upd uL uR0 ⟨R + 1 + 1 + j.val, by omega⟩) = uR0 :=
      funext fun j ↦ twoWinUpd_right hLR _ j (by dsimp only)
    have hR_u : (fun j : Fin ℓ ↦ upd uL uR ⟨R + 1 + 1 + j.val, by omega⟩) = uR :=
      funext fun j ↦ twoWinUpd_right hLR _ j (by dsimp only)
    rw [hL_end, hL_u, hR_start, hR_end, hR_u0, hR_u]
  have hsum_eq : (∑ τ : Fin N → Fin 2, (O_L * O_R) σ τ * simpsState S N τ) =
      ∑ p : (Fin ℓ → Fin 2) × (Fin ℓ → Fin 2),
        (O_L * O_R) σ (upd p.1 p.2) * simpsState S N (upd p.1 p.2) := by
    rw [← Finset.sum_image (f := fun τ ↦ (O_L * O_R) σ τ * simpsState S N τ)
      (g := fun p : (Fin ℓ → Fin 2) × (Fin ℓ → Fin 2) ↦ upd p.1 p.2) (fun _ _ _ _ h ↦ hupd_inj h)]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun τ _ hτ ↦ ?_
    have hnot : ¬ ∃ p : (Fin ℓ → Fin 2) × (Fin ℓ → Fin 2), upd p.1 p.2 = τ := fun ⟨p, hp⟩ ↦
      hτ (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, hp⟩)
    rw [hentry_zero hnot, zero_mul]
  let P_pre := (List.ofFn fun i : Fin sL ↦
    S (σ ⟨i.val, by omega⟩) (σ (⟨i.val, by omega⟩ + 1))).prod
  let P_mid := (List.ofFn fun i : Fin (R + 1 - L) ↦
    S (σ ⟨L + i.val, by omega⟩) (σ (⟨L + i.val, by omega⟩ + 1))).prod
  let P_suf := (List.ofFn fun i : Fin (N - (R + ℓ + 2)) ↦
    S (σ ⟨R + ℓ + 2 + i.val, by omega⟩) (σ (⟨R + ℓ + 2 + i.val, by omega⟩ + 1))).prod
  have hZmid : Z * P_mid * Zinv = (∏ k ∈ ringArc N L R, zSign (σ k)) • P_mid := by
    have hconj_mid : Z * P_mid =
        (∏ i : Fin (R + 1 - L), zSign (σ ⟨L + i.val, by omega⟩)) • (P_mid * Z) := by
      have hgen (m : ℕ) (M : Fin m → Matrix (Fin D) (Fin D) ℂ) (cs : Fin m → ℂ)
          (hs : ∀ k, Z * M k = cs k • (M k * Z)) :
          Z * (List.ofFn M).prod = (∏ k, cs k) • ((List.ofFn M).prod * Z) := by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, ← Matrix.mul_assoc, hs 0,
            Matrix.smul_mul, Matrix.mul_assoc, ih _ _ (fun k ↦ hs k.succ), Matrix.mul_smul,
            smul_smul, Matrix.mul_assoc]
      refine hgen _ _ _ fun i ↦ ?_
      simpa only [splitLegPhase, zmod2SqGenZ, toAdd_ofAdd, ↓reduceIte, one_ne_zero, mul_one] using
        hS zmod2SqGenZ (σ ⟨L + i.val, by omega⟩) (σ (⟨L + i.val, by omega⟩ + 1))
    have hprod_eq : (∏ i : Fin (R + 1 - L), zSign (σ ⟨L + i.val, by omega⟩)) =
        ∏ k ∈ ringArc N L R, zSign (σ k) :=
      Finset.prod_bij (fun i _ ↦ ⟨L + i.val, by have := i.isLt; omega⟩)
        (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := i.isLt; omega⟩)
        (fun i1 _ i2 _ heq ↦ by have hv := congrArg Fin.val heq; dsimp at hv; ext; omega)
        (fun k hk ↦ ⟨⟨k.val - L, by have := (Finset.mem_filter.mp hk).2; omega⟩,
          Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hk).2; dsimp; omega)⟩)
        (fun _ _ ↦ rfl)
    rw [hconj_mid, hprod_eq, Matrix.smul_mul, Matrix.mul_assoc, hZZinv, Matrix.mul_one]
  rw [hsum_eq]
  simp only [hentry_upd, Fintype.sum_prod_type]
  have hfac_eq (uL uR : Fin ℓ → Fin 2) :
      simpsState S N (upd uL uR) =
        (P_pre * simpsWordProd S (σ ⟨sL, by omega⟩) uL (σ ⟨L, by omega⟩) * P_mid *
          simpsWordProd S (σ ⟨R + 1, by omega⟩) uR (σ ⟨R + ℓ + 2, by omega⟩) * P_suf).trace :=
    simpsState_twoWinUpd hL hLR hR S σ uL uR
  simp only [hfac_eq]
  have hlin : (∑ uL, ∑ uR,
        (cL (σ ⟨sL, by omega⟩) (σ ⟨L, by omega⟩) uL0 uL *
          cR (σ ⟨R + 1, by omega⟩) (σ ⟨R + ℓ + 2, by omega⟩) uR0 uR) *
          (P_pre * simpsWordProd S (σ ⟨sL, by omega⟩) uL (σ ⟨L, by omega⟩) * P_mid *
            simpsWordProd S (σ ⟨R + 1, by omega⟩) uR (σ ⟨R + ℓ + 2, by omega⟩) * P_suf).trace) =
      (P_pre * (∑ uL, cL (σ ⟨sL, by omega⟩) (σ ⟨L, by omega⟩) uL0 uL •
            simpsWordProd S (σ ⟨sL, by omega⟩) uL (σ ⟨L, by omega⟩)) * P_mid *
          (∑ uR, cR (σ ⟨R + 1, by omega⟩) (σ ⟨R + ℓ + 2, by omega⟩) uR0 uR •
            simpsWordProd S (σ ⟨R + 1, by omega⟩) uR (σ ⟨R + ℓ + 2, by omega⟩)) *
          P_suf).trace := by
    simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun uR _ ↦ Finset.sum_congr rfl fun uL _ ↦ by ring
  rw [hlin, hcL_sum, hcR_sum]
  have hassoc :
      (P_pre * (simpsWordProd S (σ ⟨sL, by omega⟩) uL0 (σ ⟨L, by omega⟩) * Z) * P_mid *
        (Zinv * simpsWordProd S (σ ⟨R + 1, by omega⟩) uR0 (σ ⟨R + ℓ + 2, by omega⟩)) *
        P_suf).trace =
      (P_pre * simpsWordProd S (σ ⟨sL, by omega⟩) uL0 (σ ⟨L, by omega⟩) *
        (Z * P_mid * Zinv) *
        simpsWordProd S (σ ⟨R + 1, by omega⟩) uR0 (σ ⟨R + ℓ + 2, by omega⟩) * P_suf).trace := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, hZmid]
  have hself := hfac_eq uL0 uR0
  rw [hupd_self] at hself
  rw [hself]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

end ControlledZGauging
