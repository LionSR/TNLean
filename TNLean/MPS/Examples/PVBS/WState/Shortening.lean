/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WState.WindowCounts
public import TNLean.Algebra.ProjectionWindow

/-!
# Shortening interactions with a local occupation cutoff

Take the vacuum matrix element on the discarded sites. The two
Hamiltonians agree on pairs of configurations in which no window
occupation changes below the cutoff. Counting the exceptional rows
separately for each term gives a square-root estimate for the entire
operator, uniformly in the total occupation. These are project results.
-/

@[expose] public section

noncomputable section

open Matrix Finset ManyBody Fin.CommRing
open scoped ComplexOrder MatrixOrder

namespace MPSTensor.Dicke

variable {V W T : Type*} [Fintype V] [Fintype W] [Fintype T]
  (w : T ↪ W) {A : Matrix (W → Fin 2) (W → Fin 2) ℂ}

omit [Fintype W] [Fintype T] in
/-- Embed a configuration with all additional sites in the vacuum. -/
def padVacuum : (T → Fin 2) ↪ (W → Fin 2) where
  toFun σ := Function.extend w σ 0
  inj' := by
    intro σ τ h
    funext i
    simpa only [w.injective.extend_apply] using congrFun h (w i)

theorem weight_padVacuum (σ : T → Fin 2) : weight (padVacuum w σ) = weight σ := by
  classical
  rw [weight_eq_sum_val, weight_eq_sum_val,
    ← Finset.sum_add_sum_compl (univ.map w), sum_map]
  simp only [padVacuum, Function.Embedding.coeFn_mk, w.injective.extend_apply]
  rw [sum_eq_zero (s := (univ.map w)ᶜ), add_zero]
  intro i hi
  rw [Function.extend_apply' _ _ _ (by simpa using hi)]
  rfl

private theorem vacuum_of_weight {σ : W → Fin 2} (h : weight (σ ∘ w) = weight σ)
    (i : W) (hi : ∀ j, w j ≠ i) : σ i = 0 := by
  classical
  rw [weight_eq_sum_val, weight_eq_sum_val,
    ← Finset.sum_add_sum_compl (univ.map w), sum_map] at h
  have hz : ∑ i ∈ (univ.map w)ᶜ, (σ i).val = 0 := by
    simp only [Function.comp_apply] at h
    omega
  exact Fin.ext ((sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)).mp hz i
    (by simpa using hi))

theorem padVacuum_of_weight {σ : W → Fin 2} (h : weight (σ ∘ w) = weight σ) :
    padVacuum w (σ ∘ w) = σ := by
  funext i
  change Function.extend w (σ ∘ w) 0 i = _
  by_cases hi : ∃ j, w j = i
  · obtain ⟨j, rfl⟩ := hi
    rw [w.injective.extend_apply]
    rfl
  rw [Function.extend_apply' _ _ _ hi]
  exact (vacuum_of_weight w h i (not_exists.mp hi)).symm

omit [Fintype T] [Fintype W] in
/-- Vacuum matrix element on all sites outside the embedding. -/
def vacuumRestriction (A : Matrix (W → Fin 2) (W → Fin 2) ℂ) :
    Matrix (T → Fin 2) (T → Fin 2) ℂ :=
  A.submatrix (padVacuum w) (padVacuum w)

theorem vacuumRestriction_bounds (h : 0 ≤ A ∧ A ≤ 1) :
    0 ≤ vacuumRestriction w A ∧ vacuumRestriction w A ≤ 1 :=
  ⟨nonneg_iff_posSemidef.mpr ((nonneg_iff_posSemidef.mp h.1).submatrix _),
    (submatrix_mono _ h.2).trans_eq (submatrix_one _ (padVacuum w).injective)⟩

theorem vacuumRestriction_weight (h : ∀ σ τ, weight σ ≠ weight τ → A σ τ = 0)
    (σ τ : T → Fin 2) (hne : weight σ ≠ weight τ) : vacuumRestriction w A σ τ = 0 :=
  h _ _ (by rwa [weight_padVacuum, weight_padVacuum])

variable [DecidableEq V] (e : W ↪ V)

/-- The two placed terms agree whenever both capped counts are unchanged. -/
theorem placeAlong_vacuumRestriction {m : ℕ} (hA : A.IsHermitian)
    (hz : ∀ σ τ, m ≤ weight σ → A σ τ = 0)
    (σ τ : V → Fin 2)
    (hσ : ¬min (weight (σ ∘ w.trans e)) m < min (weight (σ ∘ e)) m)
    (hτ : ¬min (weight (τ ∘ w.trans e)) m < min (weight (τ ∘ e)) m) :
    placeAlong (X := fun _ ↦ Fin 2) (w.trans e) (vacuumRestriction w A) σ τ =
      placeAlong (X := fun _ ↦ Fin 2) e A σ τ := by
  have hs : weight (σ ∘ w.trans e) ≤ weight (σ ∘ e) :=
    weight_comp_embedding_le (σ ∘ e) w
  have ht : weight (τ ∘ w.trans e) ≤ weight (τ ∘ e) :=
    weight_comp_embedding_le (τ ∘ e) w
  rw [placeAlong_apply, placeAlong_apply]
  change (if _ then A (padVacuum w (σ ∘ w.trans e)) (padVacuum w (τ ∘ w.trans e)) else 0) =
    if _ then A (σ ∘ e) (τ ∘ e) else 0
  by_cases hi : m ≤ weight (σ ∘ w.trans e)
  · rw [hz _ _ (by rwa [weight_padVacuum]), hz _ _ (hi.trans hs), ite_self, ite_self]
  by_cases hj : m ≤ weight (τ ∘ w.trans e)
  · rw [← hA.apply, hz _ _ (by rwa [weight_padVacuum]), star_zero, ← hA.apply,
      hz _ _ (hj.trans ht), star_zero, ite_self, ite_self]
  have hx : weight ((σ ∘ e) ∘ w) = weight (σ ∘ e) := by
    change weight (σ ∘ w.trans e) = _
    omega
  have hy : weight ((τ ∘ e) ∘ w) = weight (τ ∘ e) := by
    change weight (τ ∘ w.trans e) = _
    omega
  have h₁ : padVacuum w (σ ∘ w.trans e) = σ ∘ e := padVacuum_of_weight w hx
  have h₂ : padVacuum w (τ ∘ w.trans e) = τ ∘ e := padVacuum_of_weight w hy
  rw [h₁, h₂]
  congr 1
  apply propext
  constructor
  · exact fun h i hi ↦ h i (fun t ↦ hi (w t))
  intro h i hi
  by_cases hh : ∃ j, e j = i
  · obtain ⟨j, rfl⟩ := hh
    have hn : ∀ t, w t ≠ j := fun t he ↦ hi t (congrArg e he)
    exact (vacuum_of_weight w hx j hn).trans (vacuum_of_weight w hy j hn).symm
  exact h i (not_exists.mp hh)

private theorem placed_bounds (hA : 0 ≤ A ∧ A ≤ 1) :
    0 ≤ placeAlong (X := fun _ ↦ Fin 2) e A ∧ placeAlong (X := fun _ ↦ Fin 2) e A ≤ 1 :=
  ⟨nonneg_iff_posSemidef.mpr (posSemidef_placeAlong _ (nonneg_iff_posSemidef.mp hA.1)),
    (placeAlong_le_placeAlong _ hA.2).trans_eq (placeAlong_one _)⟩

variable {N K L m : ℕ} [NeZero N]

/-- **Range stability with an occupation cutoff.** Shortening by a
fraction `s` changes the operator, per site, by at most `t + m*s/t`
in either direction. This applies even to non-number-conserving terms. -/
theorem hamiltonian_vacuumRestriction (hK : K ≤ L) (hL : L ≤ N) (hl : 0 < L)
    {B : Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ} (hb : 0 ≤ B ∧ B ≤ 1)
    (hz : ∀ σ τ, m ≤ weight σ → B σ τ = 0) {t : ℝ} (ht : 0 < t) :
    let U := (Interaction.translationInvariant N B).hamiltonian
    let A := vacuumRestriction (Fin.castLEEmb hK) B
    let V := (Interaction.translationInvariant N A).hamiltonian
    let c := (N : ℝ) * (t + (m * ((L : ℝ) - K) / L) / t)
    U - V ≤ c • (1 : Matrix _ _ ℂ) ∧ V - U ≤ c • (1 : Matrix _ _ ℂ) := by
  let p (a : Fin N) (σ : Fin N → Fin 2) :=
    min (weight (σ ∘ ringWindow (hK.trans hL) a)) m < min (weight (σ ∘ ringWindow hL a)) m
  let pd (a : Fin N) : DecidablePred (p a) := fun σ ↦ Nat.decLt _ _
  have hr (σ : Fin N → Fin 2) :
      (#{a | p a σ} : ℝ) ≤ Fintype.card (Fin N) * (m * ((L : ℝ) - K) / L) := by
    have hs : (L : ℝ) * #{a | p a σ} ≤ ((L : ℝ) - K) * (N * (m : ℝ)) := by
      rw [← Nat.cast_sub hK]
      exact_mod_cast card_capped_weight_loss hK hL σ m
    rw [Fintype.card_fin, ← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm]
    exact hs.trans_eq (by ring)
  let b := vacuumRestriction (Fin.castLEEmb hK) B
  have hu (a : Fin N) := placed_bounds (ringWindow hL a) hb
  have hv (a : Fin N) := placed_bounds (ringWindow (hK.trans hL) a)
    (vacuumRestriction_bounds (Fin.castLEEmb hK) hb)
  have he (a : Fin N) (σ τ : Fin N → Fin 2) (hs : ¬p a σ) (ht : ¬p a τ) :
      placeAlong (X := fun _ ↦ Fin 2) (ringWindow hL a) B σ τ =
      placeAlong (X := fun _ ↦ Fin 2) (ringWindow (hK.trans hL) a) b σ τ :=
    (placeAlong_vacuumRestriction (Fin.castLEEmb hK) (ringWindow hL a)
      (nonneg_iff_posSemidef.mp hb.1).isHermitian hz _ _ hs ht).symm
  dsimp only
  rw [Interaction.hamiltonian_translationInvariant_of_le _ hL,
    Interaction.hamiltonian_translationInvariant_of_le _ (hK.trans hL)]
  constructor
  · simpa only [Fintype.card_fin] using sum_sub_le_of_sparse hu hv p he hr ht
  simpa only [Fintype.card_fin] using sum_sub_le_of_sparse hv hu p
    (fun a σ τ hs ht ↦ (he a σ τ hs ht).symm) hr ht

end MPSTensor.Dicke
