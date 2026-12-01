/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Algebra.Cohomology.CocycleCommPhase
import QICLean.Algebra.Cohomology.KleinCocycleCompleteness
import TNLean.MPS.Examples.ControlledZ.ControlledZSimpsCharge

/-!
# Classification of `H²(ℤ₂ × ℤ₂, ℂˣ)` and charged SIMPS endpoint operators

This module classifies Mathlib's degree-two scalar cohomology `H²(ℤ₂ × ℤ₂, ℂˣ)` by the
commutator phase on the generating pair `(1, 0), (0, 1)`, and constructs disjointly supported
charged endpoint operators realizing the truncated `∏ Z` string on any uniformly
boundary-spanning split-index matrix product state (SIMPS).

Source context: Stephen (`arXiv:2404.15883`, Sections 3.4 and 3.4.4) and Franco-Rubio
(`arXiv:2502.20257`, line 3970).

## Main results

* `ControlledZGauging.commPhase_zmod2Sq_sq_eq_one`: the commutator phase of any scalar 2-cocycle
  on `ℤ₂ × ℤ₂` squares to `1`.
* `ControlledZGauging.H2π_eq_zero_iff_commPhase_eq_one`,
  `ControlledZGauging.H2π_eq_iff_commPhase_eq`: classification of `H²(ℤ₂ × ℤ₂, ℂˣ)` by the
  commutator phase on `(1, 0), (0, 1)`.
* `ControlledZGauging.exists_charged_truncZ_endpoints_of_uniformBoundarySpanning`: construction
  of disjointly supported endpoint operators realizing `truncZOp N (ringArc N L R)` on a
  uniformly boundary-spanning SIMPS with definite `∏ CZ` charge equal to the commutator phase.
-/

noncomputable section

open scoped Matrix BigOperators ScalarCohomology
open Matrix ManyBody MPOTensor ScalarCohomology Fin.CommRing

namespace ControlledZGauging

/-! ### Classification of `H²(ℤ₂ × ℤ₂, ℂˣ)` by the commutator phase -/

private def unitSqrt (u : ℂˣ) : ℂˣ :=
  let h := IsAlgClosed.exists_pow_nat_eq (u : ℂ) (by decide : 0 < 2)
  Units.mk0 h.choose (fun h0 ↦ u.ne_zero (by rw [← h.choose_spec, h0, zero_pow (by decide)]))

private lemma unitSqrt_mul_self (u : ℂˣ) : unitSqrt u * unitSqrt u = u := by
  apply Units.ext
  change (IsAlgClosed.exists_pow_nat_eq (u : ℂ) (by decide : 0 < 2)).choose *
      (IsAlgClosed.exists_pow_nat_eq (u : ℂ) (by decide : 0 < 2)).choose = (u : ℂ)
  rw [← sq]
  exact (IsAlgClosed.exists_pow_nat_eq (u : ℂ) (by decide : 0 < 2)).choose_spec

private lemma zmod2SqGenZ_sq : zmod2SqGenZ * zmod2SqGenZ = 1 := by
  change Multiplicative.ofAdd (((1, 0) : ZMod 2 × ZMod 2) + (1, 0)) = Multiplicative.ofAdd (0, 0)
  rfl

private lemma zmod2SqGenCZ_sq : zmod2SqGenCZ * zmod2SqGenCZ = 1 := by
  change Multiplicative.ofAdd (((0, 1) : ZMod 2 × ZMod 2) + (0, 1)) = Multiplicative.ofAdd (0, 0)
  rfl

/-- The commutator phase of any scalar 2-cocycle on `ℤ₂ × ℤ₂` squares to `1`. -/
theorem commPhase_zmod2Sq_sq_eq_one
    {ω : ScalarCocycle (Multiplicative (ZMod 2 × ZMod 2))}
    (hω : groupCohomology.IsMulCocycle₂ ω) :
    (ScalarCocycle.commPhase ω zmod2SqGenZ zmod2SqGenCZ : ℂ) ^ 2 = 1 := by
  have h2 : ScalarCocycle.commPhase ω zmod2SqGenZ zmod2SqGenCZ ^ 2 = 1 := by
    rw [← ScalarCocycle.commPhase_pow_left hω (zmod2Sq_mul_comm _ _) 2,
      show zmod2SqGenZ ^ 2 = 1 by rw [sq]; exact zmod2SqGenZ_sq,
      ScalarCocycle.commPhase_swap, ScalarCocycle.commPhase_one_right hω, inv_one]
  simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val h2

/-- A scalar 2-cocycle on `ℤ₂ × ℤ₂` is trivial in `H²(ℤ₂ × ℤ₂, ℂˣ)` iff its commutator phase on
the generating pair `(1, 0), (0, 1)` equals `1`. -/
theorem H2π_eq_zero_iff_commPhase_eq_one
    {ω : ScalarCocycle (Multiplicative (ZMod 2 × ZMod 2))}
    (hω : groupCohomology.IsMulCocycle₂ ω) :
    groupCohomology.H2π (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2 × ZMod 2)) ℂˣ)
        (groupCohomology.cocyclesOfIsMulCocycle₂ hω) = 0 ↔
      ScalarCocycle.commPhase ω zmod2SqGenZ zmod2SqGenCZ = 1 := by
  constructor
  · intro h0
    by_contra hne
    exact ScalarCocycle.H2π_ne_zero_of_commPhase_ne_one hω (zmod2Sq_mul_comm _ _) hne h0
  · intro hcomm
    rw [H2π_eq_zero_iff_isMulCoboundary₂]
    have hdiv : groupCohomology.IsMulCoboundary₂
        (ω / (1 : ScalarCocycle (Multiplicative (ZMod 2 × ZMod 2)))) := by
      rw [isMulCoboundary₂_div_iff]
      let a := zmod2SqGenZ
      let b := zmod2SqGenCZ
      let ab : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (1, 1)
      have hab_eq : a * b = ab := rfl
      have hba_eq : b * a = ab := by rw [zmod2Sq_mul_comm]; rfl
      have hc0_l (g : Multiplicative (ZMod 2 × ZMod 2)) : ω (1, g) = ω (1, 1) :=
        ScalarCocycle.apply_one_left hω g
      have hc0_r (g : Multiplicative (ZMod 2 × ZMod 2)) : ω (g, 1) = ω (1, 1) :=
        ScalarCocycle.apply_one_right hω g
      have hωab : ω (a, b) = ω (b, a) := mul_inv_eq_one.mp hcomm
      let c0 := ω (1, 1)
      let φa := unitSqrt (c0 * ω (a, a))
      let φb := unitSqrt (c0 * ω (b, b))
      let φab := φa * φb * (ω (a, b))⁻¹
      let φ : Multiplicative (ZMod 2 × ZMod 2) → ℂˣ := fun g ↦
        if g.toAdd.1 = 0 then (if g.toAdd.2 = 0 then c0 else φb)
        else (if g.toAdd.2 = 0 then φa else φab)
      have hφ1 : φ 1 = c0 := by simp [φ]
      have hφa : φ a = φa := by simp [φ, a, zmod2SqGenZ]
      have hφb : φ b = φb := by simp [φ, b, zmod2SqGenCZ]
      have hφab : φ ab = φab := by simp [φ, ab]
      have hsq_a : φa * φa = c0 * ω (a, a) := unitSqrt_mul_self _
      have hsq_b : φb * φb = c0 * ω (b, b) := unitSqrt_mul_self _
      have hcoc := (isMulCocycle₂_iff ω).mp hω
      have h_a_ab : ω (a, a) * c0 = ω (a, ab) * ω (a, b) := by
        have h := hcoc a a b
        rwa [zmod2SqGenZ_sq, hab_eq, hc0_l b] at h
      have h_ab_a : ω (b, a) * ω (ab, a) = c0 * ω (a, a) := by
        have h := hcoc b a a
        rwa [hba_eq, zmod2SqGenZ_sq, hc0_r b] at h
      have h_b_ab : ω (b, b) * c0 = ω (b, ab) * ω (b, a) := by
        have h := hcoc b b a
        rwa [zmod2SqGenCZ_sq, hba_eq, hc0_l a] at h
      have h_ab_b : ω (a, b) * ω (ab, b) = c0 * ω (b, b) := by
        have h := hcoc a b b
        rwa [hab_eq, zmod2SqGenCZ_sq, hc0_r a] at h
      have hab_a : ab * a = b := by
        change Multiplicative.ofAdd (((1, 1) : ZMod 2 × ZMod 2) + (1, 0)) =
          Multiplicative.ofAdd (0, 1)
        rfl
      have hab_b : ab * b = a := by
        change Multiplicative.ofAdd (((1, 1) : ZMod 2 × ZMod 2) + (0, 1)) =
          Multiplicative.ofAdd (1, 0)
        rfl
      have hab_ab : ab * ab = 1 := by
        change Multiplicative.ofAdd (((1, 1) : ZMod 2 × ZMod 2) + (1, 1)) =
          Multiplicative.ofAdd (0, 0)
        rfl
      have h_ab_ab : ω (ab, a) * ω (b, b) = ω (ab, ab) * ω (a, b) := by
        have h := hcoc ab a b
        rwa [hab_a, hab_eq] at h
      refine ⟨φ, ?_⟩
      refine Multiplicative.forall_zmod_two_prod ?_ ?_ ?_ ?_
      all_goals refine Multiplicative.forall_zmod_two_prod ?_ ?_ ?_ ?_
      -- (0,0) row
      · change ω (1, 1) = φ 1 * φ 1 * (φ (1 * 1))⁻¹ * 1
        simp [hφ1, c0]
      · change ω (1, b) = φ 1 * φ b * (φ (1 * b))⁻¹ * 1
        simp [hφ1, hφb, hc0_l, c0]
      · change ω (1, a) = φ 1 * φ a * (φ (1 * a))⁻¹ * 1
        simp [hφ1, hφa, hc0_l, c0]
      · change ω (1, ab) = φ 1 * φ ab * (φ (1 * ab))⁻¹ * 1
        simp [hφ1, hφab, hc0_l, c0]
      -- (0,1) row
      · change ω (b, 1) = φ b * φ 1 * (φ (b * 1))⁻¹ * 1
        simp [hφ1, hφb, hc0_r, c0]
      · change ω (b, b) = φ b * φ b * (φ (b * b))⁻¹ * 1
        rw [zmod2SqGenCZ_sq, hφb, hφ1, hsq_b, mul_one, mul_comm c0, mul_inv_cancel_right]
      · change ω (b, a) = φ b * φ a * (φ (b * a))⁻¹ * 1
        rw [hba_eq, hφb, hφa, hφab, ← hωab, mul_one]
        apply Units.ext; simp only [φab, Units.val_mul, Units.val_inv_eq_inv_val]
        have h1 := φa.ne_zero; have h2 := φb.ne_zero; have h3 := (ω (a, b)).ne_zero
        field_simp
      · change ω (b, ab) = φ b * φ ab * (φ (b * ab))⁻¹ * 1
        have h1 : b * ab = a := by rw [zmod2Sq_mul_comm]; exact hab_b
        rw [h1, hφb, hφab, hφa, mul_one]
        apply mul_right_cancel (b := ω (b, a))
        rw [← h_b_ab, ← hωab, mul_comm (ω (b, b)), ← hsq_b]
        apply Units.ext; simp only [φab, Units.val_mul, Units.val_inv_eq_inv_val]
        have ha0 := φa.ne_zero; have hω0 := (ω (a, b)).ne_zero
        field_simp
      -- (1,0) row
      · change ω (a, 1) = φ a * φ 1 * (φ (a * 1))⁻¹ * 1
        simp [hφ1, hφa, hc0_r, c0]
      · change ω (a, b) = φ a * φ b * (φ (a * b))⁻¹ * 1
        rw [hab_eq, hφa, hφb, hφab, mul_one]
        apply Units.ext; simp only [φab, Units.val_mul, Units.val_inv_eq_inv_val]
        have h1 := φa.ne_zero; have h2 := φb.ne_zero; have h3 := (ω (a, b)).ne_zero
        field_simp
      · change ω (a, a) = φ a * φ a * (φ (a * a))⁻¹ * 1
        rw [zmod2SqGenZ_sq, hφa, hφ1, hsq_a, mul_one, mul_comm c0, mul_inv_cancel_right]
      · change ω (a, ab) = φ a * φ ab * (φ (a * ab))⁻¹ * 1
        have h1 : a * ab = b := by rw [zmod2Sq_mul_comm]; exact hab_a
        rw [h1, hφa, hφab, hφb, mul_one]
        apply mul_right_cancel (b := ω (a, b))
        rw [← h_a_ab, mul_comm (ω (a, a)), ← hsq_a]
        apply Units.ext; simp only [φab, Units.val_mul, Units.val_inv_eq_inv_val]
        have hb0 := φb.ne_zero; have hω0 := (ω (a, b)).ne_zero
        field_simp
      -- (1,1) row
      · change ω (ab, 1) = φ ab * φ 1 * (φ (ab * 1))⁻¹ * 1
        simp [hφ1, hφab, hc0_r, c0]
      · change ω (ab, b) = φ ab * φ b * (φ (ab * b))⁻¹ * 1
        rw [hab_b, hφab, hφb, hφa, mul_one]
        apply mul_left_cancel (a := ω (a, b))
        rw [h_ab_b, ← hsq_b]
        apply Units.ext; simp only [φab, Units.val_mul, Units.val_inv_eq_inv_val]
        have ha0 := φa.ne_zero; have hω0 := (ω (a, b)).ne_zero
        field_simp
      · change ω (ab, a) = φ ab * φ a * (φ (ab * a))⁻¹ * 1
        rw [hab_a, hφab, hφa, hφb, mul_one]
        apply mul_left_cancel (a := ω (b, a))
        rw [h_ab_a, ← hsq_a, ← hωab]
        apply Units.ext; simp only [φab, Units.val_mul, Units.val_inv_eq_inv_val]
        have hb0 := φb.ne_zero; have hω0 := (ω (a, b)).ne_zero
        field_simp
      · change ω (ab, ab) = φ ab * φ ab * (φ (ab * ab))⁻¹ * 1
        rw [hab_ab, hφab, hφ1, mul_one]
        have h_aba_val : ω (ab, a) = φa * φa * (ω (a, b))⁻¹ := by
          apply mul_left_cancel (a := ω (b, a))
          rw [h_ab_a, ← hsq_a, ← hωab]
          apply Units.ext; simp only [Units.val_mul, Units.val_inv_eq_inv_val]
          have hω0 := (ω (a, b)).ne_zero
          field_simp
        apply mul_right_cancel (b := ω (a, b))
        rw [← h_ab_ab, h_aba_val]
        apply mul_left_cancel (a := c0)
        have h1 : c0 * (φa * φa * (ω (a, b))⁻¹ * ω (b, b)) =
            φa * φa * (c0 * ω (b, b)) * (ω (a, b))⁻¹ := by
          apply Units.ext; simp only [Units.val_mul]; ring
        rw [h1, ← hsq_b]
        apply Units.ext; simp only [φab, Units.val_mul, Units.val_inv_eq_inv_val]
        have hc0 := c0.ne_zero; have hω0 := (ω (a, b)).ne_zero
        field_simp
    simpa only [div_one] using hdiv

/-- Two scalar 2-cocycles on `ℤ₂ × ℤ₂` represent the same class in `H²(ℤ₂ × ℤ₂, ℂˣ)` iff they
have the same commutator phase on the generating pair `(1, 0), (0, 1)`. -/
theorem H2π_eq_iff_commPhase_eq
    {ω₁ ω₂ : ScalarCocycle (Multiplicative (ZMod 2 × ZMod 2))}
    (h₁ : groupCohomology.IsMulCocycle₂ ω₁) (h₂ : groupCohomology.IsMulCocycle₂ ω₂) :
    groupCohomology.H2π (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2 × ZMod 2)) ℂˣ)
        (groupCohomology.cocyclesOfIsMulCocycle₂ h₁) =
      groupCohomology.H2π (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2 × ZMod 2)) ℂˣ)
        (groupCohomology.cocyclesOfIsMulCocycle₂ h₂) ↔
      ScalarCocycle.commPhase ω₁ zmod2SqGenZ zmod2SqGenCZ =
        ScalarCocycle.commPhase ω₂ zmod2SqGenZ zmod2SqGenCZ := by
  have hdiv_coc : groupCohomology.IsMulCocycle₂ (ω₁ / ω₂) := by
    rw [isMulCocycle₂_iff]
    intro g h k
    have e1 := (isMulCocycle₂_iff ω₁).mp h₁ g h k
    have e2 := (isMulCocycle₂_iff ω₂).mp h₂ g h k
    change (ω₁ (g, h) / ω₂ (g, h)) * (ω₁ (g * h, k) / ω₂ (g * h, k)) =
      (ω₁ (g, h * k) / ω₂ (g, h * k)) * (ω₁ (h, k) / ω₂ (h, k))
    rw [div_mul_div_comm, div_mul_div_comm, e1, e2]
  rw [H2π_eq_iff_isMulCoboundary₂_div h₁ h₂, ← H2π_eq_zero_iff_isMulCoboundary₂ hdiv_coc,
    H2π_eq_zero_iff_commPhase_eq_one hdiv_coc]
  have hcp : ScalarCocycle.commPhase (ω₁ / ω₂) zmod2SqGenZ zmod2SqGenCZ =
      ScalarCocycle.commPhase ω₁ zmod2SqGenZ zmod2SqGenCZ /
        ScalarCocycle.commPhase ω₂ zmod2SqGenZ zmod2SqGenCZ := by
    apply Units.ext
    simp only [ScalarCocycle.commPhase, Pi.div_apply, Units.val_mul, Units.val_div_eq_div_val,
      Units.val_inv_eq_inv_val]
    have h2a := (ω₂ (zmod2SqGenZ, zmod2SqGenCZ)).ne_zero
    have h2b := (ω₂ (zmod2SqGenCZ, zmod2SqGenZ)).ne_zero
    have h1b := (ω₁ (zmod2SqGenCZ, zmod2SqGenZ)).ne_zero
    field_simp
  rw [hcp, div_eq_one]

/-! ### Local charged endpoint operators on uniformly boundary-spanning SIMPS -/

/-- Operator on `Fin N → Fin 2` acting only on the `ℓ` interior sites `s + 1, ..., s + ℓ`,
conditioned on the fixed boundary bits `σ s` and `σ (s + ℓ + 1)`. -/
private def windowCondOp (N s ℓ : ℕ) (h : s + ℓ + 1 < N)
    (coeff : Fin 2 → Fin 2 → (Fin ℓ → Fin 2) → (Fin ℓ → Fin 2) → ℂ) :
    Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  Matrix.of fun σ τ ↦
    if ∀ k : Fin N, ¬ (s + 1 ≤ k.val ∧ k.val ≤ s + ℓ) → σ k = τ k then
      coeff (σ ⟨s, by omega⟩) (σ ⟨s + ℓ + 1, h⟩)
        (fun j ↦ σ ⟨s + 1 + j.val, by omega⟩) (fun j ↦ τ ⟨s + 1 + j.val, by omega⟩)
    else 0

private theorem windowCondOp_mem_supportedOperators {N s ℓ : ℕ} (h : s + ℓ + 1 < N)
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

private theorem windowCondOp_cz_charge {N s ℓ : ℕ} [NeZero N] (h : s + ℓ + 1 < N)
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
      (List.ofFn fun i : Fin sL ↦ S (σ ⟨i.val, by omega⟩) (σ (⟨i.val, by omega⟩ + 1))).prod := by
    congr 1; apply List.ext_getElem (by simp)
    intro n h1 _; rw [List.getElem_ofFn, List.getElem_ofFn]
    have hn : n < sL := by simpa only [List.length_ofFn] using h1
    dsimp only [f]; rw [fin_add_one_val_of_lt (by omega)]
    dsimp only [upd, twoWinUpd]; split_ifs <;> first | omega | rfl
  have hLblk : (List.ofFn fun i : Fin (L - sL) ↦ f ⟨sL + i.val, by omega⟩).prod =
      simpsWordProd S (σ ⟨sL, by omega⟩) uL (σ ⟨L, by omega⟩) := by
    rw [simpsWordProd]; congr 1; apply List.ext_getElem (by simp; omega)
    intro n _ h2; rw [List.getElem_ofFn, List.getElem_ofFn]
    have hn : n < ℓ + 1 := by simpa only [List.length_ofFn] using h2
    dsimp only [f]; rw [fin_add_one_val_of_lt (by omega)]
    congr 1 <;> dsimp only [upd, twoWinUpd] <;>
      split_ifs <;> first | omega | (congr 1; ext; dsimp; omega)
  have hmid : (List.ofFn fun i : Fin (R + 1 - L) ↦ f ⟨L + i.val, by omega⟩).prod =
      (List.ofFn fun i : Fin (R + 1 - L) ↦
        S (σ ⟨L + i.val, by omega⟩) (σ (⟨L + i.val, by omega⟩ + 1))).prod := by
    congr 1; apply List.ext_getElem (by simp)
    intro n h1 _; rw [List.getElem_ofFn, List.getElem_ofFn]
    have hn : n < R + 1 - L := by simpa only [List.length_ofFn] using h1
    dsimp only [f]; rw [fin_add_one_val_of_lt (by omega)]
    dsimp only [upd, twoWinUpd]; split_ifs <;> first | omega | rfl
  have hRblk : (List.ofFn fun i : Fin (R + ℓ + 2 - (R + 1)) ↦
        f ⟨R + 1 + i.val, by omega⟩).prod =
      simpsWordProd S (σ ⟨R + 1, by omega⟩) uR (σ ⟨R + ℓ + 2, by omega⟩) := by
    rw [simpsWordProd]; congr 1; apply List.ext_getElem (by simp; omega)
    intro n _ h2; rw [List.getElem_ofFn, List.getElem_ofFn]
    have hn : n < ℓ + 1 := by simpa only [List.length_ofFn] using h2
    dsimp only [f]; rw [fin_add_one_val_of_lt (by omega)]
    congr 1 <;> dsimp only [upd, twoWinUpd] <;>
      split_ifs <;> first | omega | (congr 1; ext; dsimp; omega)
  have hsuf : (List.ofFn fun i : Fin (N - (R + ℓ + 2)) ↦
        f ⟨R + ℓ + 2 + i.val, by omega⟩).prod =
      (List.ofFn fun i : Fin (N - (R + ℓ + 2)) ↦
        S (σ ⟨R + ℓ + 2 + i.val, by omega⟩) (σ (⟨R + ℓ + 2 + i.val, by omega⟩ + 1))).prod := by
    congr 1; apply List.ext_getElem (by simp)
    intro n h1 _; rw [List.getElem_ofFn, List.getElem_ofFn]
    have hn : n < N - (R + ℓ + 2) := by simpa only [List.length_ofFn] using h1
    dsimp only [f]
    congr 1
    · dsimp only [upd, twoWinUpd]; split_ifs <;> omega
    · by_cases hlt : R + ℓ + 2 + n + 1 < N
      · rw [fin_add_one_val_of_lt hlt]
        dsimp only [upd, twoWinUpd]; split_ifs <;> omega
      · have heq : (⟨R + ℓ + 2 + n, by omega⟩ : Fin N) =
            ⟨N - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
        rw [heq, fin_last_add_one]
        dsimp only [upd, twoWinUpd]; split_ifs <;> omega
  rw [hpre, hLblk, hmid, hRblk, hsuf]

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
  have hω : groupCohomology.IsMulCocycle₂ ω := ScalarCocycle.isMulCocycle₂_of_projRep ρ hD
  let β : ℂ := (ScalarCocycle.commPhase ω zmod2SqGenZ zmod2SqGenCZ : ℂ)
  have hβ_sq : β ^ 2 = 1 := commPhase_zmod2Sq_sq_eq_one hω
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
  let Zinv : Matrix (Fin D) (Fin D) ℂ :=
    (((ρ.X zmod2SqGenZ)⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)
  have hXXinv : X * Xinv = 1 := Units.mul_inv (ρ.X zmod2SqGenCZ)
  have hZZinv : Z * Zinv = 1 := Units.mul_inv (ρ.X zmod2SqGenZ)
  have hcL_ex (a b : Fin 2) (u : Fin ℓ → Fin 2) :
      ∃ c : (Fin ℓ → Fin 2) → ℂ,
        (∑ u', c u' • simpsWordProd S a u' b = simpsWordProd S a u b * Z) ∧
        (∀ u', c u' ≠ 0 → simpsWordCZSign a u b * simpsWordCZSign a u' b = β) := by
    obtain ⟨d, hd⟩ := exists_span_coeffs (fun u' ↦ simpsWordProd S a u' b) (hspan.2 a b)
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
  choose cL hcL_sum hcL_charge using hcL_ex
  have hcR_ex (a b : Fin 2) (u : Fin ℓ → Fin 2) :
      ∃ c : (Fin ℓ → Fin 2) → ℂ,
        ∑ u', c u' • simpsWordProd S a u' b = Zinv * simpsWordProd S a u b :=
    exists_span_coeffs (fun u' ↦ simpsWordProd S a u' b) (hspan.2 a b)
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
  have hupd_self : upd uL0 uR0 = σ := funext fun k ↦ by
    dsimp only [upd, twoWinUpd, uL0, uR0]
    split_ifs <;> first | rfl | (congr 1; ext; dsimp; omega)
  have hupd_inj : Function.Injective (fun p : (Fin ℓ → Fin 2) × (Fin ℓ → Fin 2) ↦ upd p.1 p.2) := by
    intro p q hpq
    refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
    · have hj := j.isLt; have h := congrFun hpq ⟨L - ℓ + j.val, by omega⟩
      dsimp only [upd, twoWinUpd] at h; split_ifs at h <;> try omega
      simpa [show L - ℓ + j.val - (L - ℓ) = j.val by omega] using h
    · have hj := j.isLt; have h := congrFun hpq ⟨R + 2 + j.val, by omega⟩
      dsimp only [upd, twoWinUpd] at h; split_ifs at h <;> try omega
      simpa [show R + 2 + j.val - (R + 2) = j.val by omega] using h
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
        simp only [hk, ↓reduceIte, upd, twoWinUpd]; split_ifs <;> omega
      · have hk' : ¬ (L - ℓ - 1 ≤ k.val ∧ k.val ≤ L) := fun hm ↦
          hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
        simp only [hk, ↓reduceIte, upd, twoWinUpd, uR0]
        split_ifs <;> first | omega | (congr 1; ext; dsimp; omega)
    rw [hmid]
    have h1 : ∀ k : Fin N, ¬ (sL + 1 ≤ k.val ∧ k.val ≤ sL + ℓ) → σ k = upd uL uR0 k := by
      intro k hk; dsimp only [upd, twoWinUpd, uR0]
      split_ifs <;> first | omega | (congr 1; ext; dsimp; omega)
    have h2 : ∀ k : Fin N, ¬ (R + 1 + 1 ≤ k.val ∧ k.val ≤ R + 1 + ℓ) →
        upd uL uR0 k = upd uL uR k := by
      intro k hk; dsimp only [upd, twoWinUpd]; split_ifs <;> omega
    simp only [O_L, O_R, windowCondOp, Matrix.of_apply, eq_true h1, eq_true h2, ↓reduceIte]
    have hL_end : σ ⟨sL + ℓ + 1, by omega⟩ = σ ⟨L, by omega⟩ :=
      congrArg σ (Fin.ext (by dsimp [sL]; omega))
    have hL_u : (fun j : Fin ℓ ↦ upd uL uR0 ⟨sL + 1 + j.val, by omega⟩) = uL := funext fun j ↦ by
      dsimp only [upd, twoWinUpd]; split_ifs <;> try omega
      congr 1; exact Fin.ext (by dsimp [sL]; omega)
    have hR_start : upd uL uR0 ⟨R + 1, by omega⟩ = σ ⟨R + 1, by omega⟩ := by
      dsimp only [upd, twoWinUpd]; split_ifs <;> omega
    have hR_end : upd uL uR0 ⟨R + 1 + ℓ + 1, by omega⟩ = σ ⟨R + ℓ + 2, by omega⟩ := by
      dsimp only [upd, twoWinUpd]; split_ifs <;> try omega
      exact congrArg σ (Fin.ext (by dsimp; omega))
    have hR_u0 : (fun j : Fin ℓ ↦ upd uL uR0 ⟨R + 1 + 1 + j.val, by omega⟩) = uR0 :=
      funext fun j ↦ by
        dsimp only [upd, twoWinUpd, uR0]; split_ifs <;> try omega
        exact congrArg σ (Fin.ext (by dsimp; omega))
    have hR_u : (fun j : Fin ℓ ↦ upd uL uR ⟨R + 1 + 1 + j.val, by omega⟩) = uR :=
      funext fun j ↦ by
        dsimp only [upd, twoWinUpd]; split_ifs <;> try omega
        congr 1; exact Fin.ext (by dsimp; omega)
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
