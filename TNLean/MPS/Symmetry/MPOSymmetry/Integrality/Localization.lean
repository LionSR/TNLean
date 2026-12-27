/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Tactic.Module

/-!
# Vectors localized at the end of a string

Let `E_{ij}` be linear maps on a vector space, indexed by the letters of an operator string. A
vector `x` is *localized* if, for all words `w` of length at least some `k` and all `v`,

`E_{w v} x = δ_v E_w x`,

where `δ_v = 1` if all letters of `v` are diagonal and `0` otherwise: the string applied to `x`
acts as the identity beyond a bounded distance from its end.

## Main results

* `MPOTensor.IsLocalized.exists_fixed`: averaging the sites beyond the end of the string gives a
  vector with the same strings, fixed by `d⁻¹ ∑_i E_{ii}`.
* `MPOTensor.IsLocalizedAt.pairing`: localized vectors of two strings give a localized vector of the
  product string.
-/

@[expose] public section

namespace MPOTensor

variable {d : ℕ} {W W₁ W₂ : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W₁] [Module ℂ W₁]
  [AddCommGroup W₂] [Module ℂ W₂]

/-- The composition of the maps `E_p` along a word. -/
def wordMap (E : Fin d × Fin d → Module.End ℂ W) (w : List (Fin d × Fin d)) : Module.End ℂ W :=
  (w.map E).prod

@[simp] theorem wordMap_nil (E : Fin d × Fin d → Module.End ℂ W) : wordMap E [] = 1 := rfl

theorem wordMap_append (E : Fin d × Fin d → Module.End ℂ W) (w v : List (Fin d × Fin d)) (x : W) :
    wordMap E (w ++ v) x = wordMap E w (wordMap E v x) := by
  simp [wordMap]

@[simp] theorem wordMap_cons (E : Fin d × Fin d → Module.End ℂ W) (p : Fin d × Fin d)
    (w : List (Fin d × Fin d)) (x : W) : wordMap E (p :: w) x = E p (wordMap E w x) := by
  simp [wordMap]

/-- Past the first `k` sites the string acts by the identity on physical letters. -/
def IsLocalizedAt (E : Fin d × Fin d → Module.End ℂ W) (x : W) (k : ℕ) : Prop :=
  ∀ w v : List (Fin d × Fin d), k ≤ w.length →
    wordMap E (w ++ v) x = if ∀ p ∈ v, p.1 = p.2 then wordMap E w x else 0

/-- The string of the maps `E` applied to `x` is the identity beyond a bounded distance from its
end. -/
def IsLocalized (E : Fin d × Fin d → Module.End ℂ W) (x : W) : Prop :=
  ∃ k, IsLocalizedAt E x k

/-- It suffices to add one site. -/
theorem IsLocalizedAt.of_snoc {E : Fin d × Fin d → Module.End ℂ W} {x : W} {k : ℕ}
    (h : ∀ w : List (Fin d × Fin d), k ≤ w.length → ∀ p : Fin d × Fin d,
      wordMap E (w ++ [p]) x = if p.1 = p.2 then wordMap E w x else 0) : IsLocalizedAt E x k := by
  intro w v hw
  induction v using List.reverseRecOn with
  | nil => simp
  | append_singleton v p ih =>
    rw [← List.append_assoc, h _ (by rw [List.length_append]; lia), ih]
    by_cases hp : p.1 = p.2 <;> simp [hp, or_imp, forall_and]

/-- The single-site test with an unspecified final localization length. -/
theorem IsLocalized.of_snoc {E : Fin d × Fin d → Module.End ℂ W} {x : W} {k : ℕ}
    (h : ∀ w : List (Fin d × Fin d), k ≤ w.length → ∀ p : Fin d × Fin d,
      wordMap E (w ++ [p]) x = if p.1 = p.2 then wordMap E w x else 0) : IsLocalized E x :=
  ⟨k, IsLocalizedAt.of_snoc h⟩

/-- Only the *average* over the extra site has to be invisible. This is
weaker than localization, which specifies all the matrix elements. -/
def IsStableAt (E : Fin d × Fin d → Module.End ℂ W) (x : W) (k : ℕ) : Prop :=
  ∀ w : List (Fin d × Fin d), k ≤ w.length →
    ∑ i, wordMap E w (E (i, i) x) = (d : ℂ) • wordMap E w x

theorem IsLocalizedAt.stable {E : Fin d × Fin d → Module.End ℂ W} {x : W} {k : ℕ}
    (h : IsLocalizedAt E x k) : IsStableAt E x k := by
  intro w hw
  have he (i : Fin d) : wordMap E w (E (i, i) x) = wordMap E w x := by
    simpa [wordMap_append] using h w [(i, i)] hw
  simp [he, Nat.cast_smul_eq_nsmul]

/-- **Averaging beyond the end.** Let `τ = d⁻¹ ∑_i E_{ii}`. For all large `k` the vector `τ ^ k x`
is fixed by `τ`, and its strings are those of `x`. -/
theorem IsStableAt.fixed [NeZero d] {E : Fin d × Fin d → Module.End ℂ W} {x : W}
    {k₀ : ℕ} (h : IsStableAt E x k₀) : ∀ k, k₀ ≤ k →
      ∑ i, E (i, i) ((((d : ℂ)⁻¹ • ∑ i, E (i, i)) ^ k) x) =
        (d : ℂ) • ((((d : ℂ)⁻¹ • ∑ i, E (i, i)) ^ k) x) ∧
      ∀ w : List (Fin d × Fin d), k₀ ≤ w.length →
        wordMap E w ((((d : ℂ)⁻¹ • ∑ i, E (i, i)) ^ k) x) = wordMap E w x := by
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  set τ : Module.End ℂ W := (d : ℂ)⁻¹ • ∑ i, E (i, i) with hτ
  have hτ_apply : ∀ y, τ y = (d : ℂ)⁻¹ • ∑ i, E (i, i) y := fun y => by
    rw [hτ, LinearMap.smul_apply, LinearMap.sum_apply]
  have hpow : ∀ (k : ℕ) (w : List (Fin d × Fin d)), k₀ ≤ w.length →
      wordMap E w ((τ ^ k) x) = wordMap E w x := by
    intro k
    induction k with
    | zero => exact fun w _ => rfl
    | succ k ih =>
      intro w hw
      rw [pow_succ', mul_apply_eq_comp, hτ_apply, map_smul, map_sum]
      have h1 : ∀ i : Fin d, wordMap E w (E (i, i) ((τ ^ k) x)) =
          wordMap E w (E (i, i) x) := fun i => by
        have h2 := ih (w ++ [(i, i)]) (by rw [List.length_append]; lia)
        rw [wordMap_append, wordMap_append] at h2
        simpa using h2
      simp only [h1, h w hw, smul_smul, inv_mul_cancel₀ hd, one_smul]
  -- `τ ^ m` is an average of words of length `m`
  have key : ∀ (m : ℕ) (y z : W), (∀ w : List (Fin d × Fin d), w.length = m →
      wordMap E w y = wordMap E w z) → (τ ^ m) y = (τ ^ m) z := by
    intro m
    induction m with
    | zero => exact fun y z hyz => by simpa using hyz [] rfl
    | succ m ih =>
      intro y z hyz
      rw [pow_succ, mul_apply_eq_comp, mul_apply_eq_comp]
      refine ih _ _ fun w hw => ?_
      rw [hτ_apply, hτ_apply, map_smul, map_smul, map_sum, map_sum]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      have := hyz (w ++ [(i, i)]) (by simp [hw])
      rw [wordMap_append, wordMap_append] at this
      simpa using this
  have hfix : ∀ k, k₀ ≤ k → τ ((τ ^ k) x) = (τ ^ k) x := fun k hk => by
    rw [← mul_apply_eq_comp, ← pow_succ', pow_succ, mul_apply_eq_comp]
    exact key k _ _ fun w hw => by simpa using hpow 1 w (hk.trans hw.ge)
  refine fun k hk => ⟨?_, hpow k⟩
  conv_rhs => rw [← hfix k hk, hτ_apply, smul_smul, mul_inv_cancel₀ hd, one_smul]

/-- A localized string admits a fixed representative with the same long words. -/
theorem IsLocalized.exists_fixed [NeZero d] {E : Fin d × Fin d → Module.End ℂ W} {x : W}
    (h : IsLocalized E x) : ∃ k₀, ∀ k, k₀ ≤ k →
      ∑ i, E (i, i) ((((d : ℂ)⁻¹ • ∑ i, E (i, i)) ^ k) x) =
        (d : ℂ) • ((((d : ℂ)⁻¹ • ∑ i, E (i, i)) ^ k) x) ∧
      ∀ w : List (Fin d × Fin d), k₀ ≤ w.length →
        wordMap E w ((((d : ℂ)⁻¹ • ∑ i, E (i, i)) ^ k) x) = wordMap E w x := by
  obtain ⟨k₀, hk₀⟩ := h
  exact ⟨k₀, hk₀.stable.fixed⟩

/-- Beyond the end of the second string, every extra site acts on the first
factor alone. -/
private theorem wordMap_pairing {E : Fin d × Fin d → Module.End ℂ W}
    {E₁ : Fin d × Fin d → Module.End ℂ W₁} {E₂ : Fin d × Fin d → Module.End ℂ W₂}
    (F : Fin d × Fin d → Fin d × Fin d → W₁ → W₁) (t : W₁ →ₗ[ℂ] W₂ →ₗ[ℂ] W)
    (hE : ∀ p x y, E p (t x y) = ∑ q, t (F p q x) (E₂ q y))
    (hF : ∀ p x, ∑ i, F p (i, i) x = E₁ p x) {x : W₁} {y : W₂} {k₂ : ℕ}
    (hy : IsLocalizedAt E₂ y k₂) :
    ∀ (v w : List (Fin d × Fin d)), k₂ ≤ w.length →
      wordMap E w (wordMap E v (t x y)) = wordMap E w (t (wordMap E₁ v x) y) := by
  -- a word that kills the second factor kills the product
  have hzero : ∀ (n : ℕ) (x : W₁) (y : W₂), (∀ u : List (Fin d × Fin d), u.length = n →
      wordMap E₂ u y = 0) → ∀ w : List (Fin d × Fin d), w.length = n → wordMap E w (t x y) = 0 := by
    intro n
    induction n with
    | zero =>
      intro x y h w hw
      have hy0 : y = 0 := by simpa using h [] rfl
      simp [hy0]
    | succ n ih =>
      intro x y h w hw
      obtain ⟨w, p, rfl⟩ : ∃ v p, w = v ++ [p] :=
        ⟨w.dropLast, w.getLast (by rintro rfl; simp at hw), (List.dropLast_append_getLast _).symm⟩
      rw [wordMap_append, wordMap_cons, wordMap_nil, one_apply_eq_self, hE, map_sum]
      refine Finset.sum_eq_zero fun q _ => ih _ _ (fun u hu => ?_) w (by simpa using hw)
      have := h (u ++ [q]) (by simp [hu])
      rw [wordMap_append] at this
      simpa using this
  -- beyond the end of the second string the first string acts alone
  have hone : ∀ (w : List (Fin d × Fin d)), k₂ ≤ w.length → ∀ (p : Fin d × Fin d) (x : W₁),
      wordMap E w (E p (t x y)) = wordMap E w (t (E₁ p x) y) := by
    intro w hw p x
    have h1 : t (E₁ p x) y = ∑ q, t (F p q x) (if q.1 = q.2 then y else 0) := by
      rw [← hF, map_sum, LinearMap.sum_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
      simp
    rw [← sub_eq_zero, ← map_sub, hE, h1, ← Finset.sum_sub_distrib, map_sum]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [← map_sub]
    refine hzero _ _ _ (fun u hu => ?_) w rfl
    have h2 := hy u [q] (hu ▸ hw)
    rw [wordMap_append] at h2
    rw [map_sub, sub_eq_zero]
    by_cases hq : q.1 = q.2 <;> simpa [hq] using h2
  intro v
  induction v with
  | nil => exact fun w _ => rfl
  | cons p v ih =>
    intro w hw
    have h1 := ih (w ++ [p]) (by rw [List.length_append]; lia)
    rw [wordMap_append, wordMap_append] at h1
    simp only [wordMap_cons, wordMap_nil, one_apply_eq_self] at h1 ⊢
    rw [h1, hone w hw]

/-- A stationary first factor makes the average invisible as soon as the
second factor is localized. The first factor costs no extra sites. -/
theorem IsStableAt.pairing {E : Fin d × Fin d → Module.End ℂ W}
    {E₁ : Fin d × Fin d → Module.End ℂ W₁} {E₂ : Fin d × Fin d → Module.End ℂ W₂}
    (F : Fin d × Fin d → Fin d × Fin d → W₁ → W₁) (t : W₁ →ₗ[ℂ] W₂ →ₗ[ℂ] W)
    (hE : ∀ p x y, E p (t x y) = ∑ q, t (F p q x) (E₂ q y))
    (hF : ∀ p x, ∑ i, F p (i, i) x = E₁ p x) {x : W₁} {y : W₂} {k₂ : ℕ}
    (hx : ∑ i, E₁ (i, i) x = (d : ℂ) • x) (hy : IsLocalizedAt E₂ y k₂) :
    IsStableAt E (t x y) k₂ := by
  intro w hw
  have he (i : Fin d) : wordMap E w (E (i, i) (t x y)) =
      wordMap E w (t (E₁ (i, i) x) y) := by
    simpa using wordMap_pairing (x := x) F t hE hF hy [(i, i)] w hw
  simp only [he, ← map_sum, ← LinearMap.sum_apply, hx, map_smul, LinearMap.smul_apply]

/-- **Localized vectors of a product string.** Let `E` act on products `t(x, y)` by
`E_p t(x, y) = ∑_q t(F_{pq} x, E'_q y)`, and let `∑_i F_{p,(i,i)} = E''_p`. If `x` is localized for
`E''` and `y` for `E'`, then `t(x, y)` is localized for `E`. -/
theorem IsLocalizedAt.pairing {E : Fin d × Fin d → Module.End ℂ W}
    {E₁ : Fin d × Fin d → Module.End ℂ W₁} {E₂ : Fin d × Fin d → Module.End ℂ W₂}
    (F : Fin d × Fin d → Fin d × Fin d → W₁ → W₁) (t : W₁ →ₗ[ℂ] W₂ →ₗ[ℂ] W)
    (hE : ∀ p x y, E p (t x y) = ∑ q, t (F p q x) (E₂ q y))
    (hF : ∀ p x, ∑ i, F p (i, i) x = E₁ p x) {x : W₁} {y : W₂} {k₁ k₂ : ℕ}
    (hx : IsLocalizedAt E₁ x k₁) (hy : IsLocalizedAt E₂ y k₂) :
    IsLocalizedAt E (t x y) (k₁ + k₂) := by
  have hall := wordMap_pairing (x := x) F t hE hF hy
  intro w v hw
  obtain ⟨w₁, w₂, rfl, h₁, h₂⟩ : ∃ w₁ w₂, w = w₁ ++ w₂ ∧ k₂ ≤ w₁.length ∧ k₁ ≤ w₂.length :=
    ⟨w.take k₂, w.drop k₂, (List.take_append_drop _ _).symm, by rw [List.length_take]; lia,
      by rw [List.length_drop]; lia⟩
  rw [List.append_assoc, wordMap_append, wordMap_append E w₁ w₂, hall _ _ h₁, hall _ _ h₁,
    hx _ _ h₂]
  split_ifs <;> simp

/-- Product localization when the two lengths are unspecified. -/
theorem IsLocalized.pairing {E : Fin d × Fin d → Module.End ℂ W}
    {E₁ : Fin d × Fin d → Module.End ℂ W₁} {E₂ : Fin d × Fin d → Module.End ℂ W₂}
    (F : Fin d × Fin d → Fin d × Fin d → W₁ → W₁) (t : W₁ →ₗ[ℂ] W₂ →ₗ[ℂ] W)
    (hE : ∀ p x y, E p (t x y) = ∑ q, t (F p q x) (E₂ q y))
    (hF : ∀ p x, ∑ i, F p (i, i) x = E₁ p x) {x : W₁} {y : W₂} (hx : IsLocalized E₁ x)
    (hy : IsLocalized E₂ y) : IsLocalized E (t x y) := by
  obtain ⟨k₁, h₁⟩ := hx
  obtain ⟨k₂, h₂⟩ := hy
  exact ⟨k₁ + k₂, IsLocalizedAt.pairing F t hE hF h₁ h₂⟩

end MPOTensor
