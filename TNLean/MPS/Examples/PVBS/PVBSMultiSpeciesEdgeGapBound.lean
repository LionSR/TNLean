/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Examples.PVBS.PVBSMultiSpecies

/-!
# Multi-Species PVBS Open-Chain Edge Bound States and Conjectured Gap Refutation

Refutes the Bachmann--Nachtergaele conjectured exact thermodynamic spectral gap
`min_i (1 - ‖q i‖)² / (1 + ‖q i‖²)` (`arXiv:1112.4097`, Section II, following eq. (8)) on the open
chain for every species count `n ≥ 2`, every admissible exchange phase `η`, and every open chain
length `N ≥ 3`.

1. **Duplicate-species orthogonality:** every vector in `ker H^{open}_{q, η, N}` vanishes on every
   configuration carrying a duplicate nonzero species (`¬ NoDuplicateSpecies σ`), for arbitrary
   `q : Fin n → ℂ` and admissible `η`.
2. **Spatial reversal duality:** `pvbsMultiSiteReverseEquiv` conjugates `H^{open}_{q, η, N}` to
   `H^{open}_{q⁻¹, ηᵀ, N}` whenever `∀ i, q i ≠ 0`, and preserves expectation values on states
   supported on nonzero-parameter configurations, mapping left-edge bounds to right-edge bounds.
3. **Explicit three-term edge triplets:** for distinct species `a ≠ b` with `q a ≠ 0`, `q b ≠ 0`
   and `N ≥ 3`, `Ψ_left = 2 |a,b,a,0⋯0⟩ + u |b,a,a,0⋯0⟩ + u* |a,a,b,0⋯0⟩` (with unit phase
   `u = η a b * (q a / ‖q a‖) / (q b / ‖q b‖)`) and its right-edge dual satisfy exact Rayleigh
   quotient formulas, giving uniform `∀ N ≥ 3` upper bounds `1/2 + r² / (1 + r²)` (left) and
   `1/2 + 1 / (1 + r²)` (right) at equal modulus `‖q a‖ = ‖q b‖ = r > 0`.
4. **Conjecture refutation:** for `0 < r < √5 - 2` (left edge) and `r > √5 + 2` (right edge),
   these edge bound states lie strictly below `(1 - r)² / (1 + r²)`, refuting
   `IsGapped (H^{open}_{q, η, N}) 0 ((1 - r)² / (1 + r²))` for every `N ≥ 3`, together with an
   open-set unequal-modulus refutation.

## References

- S. Bachmann and B. Nachtergaele, "Product Vacua with Boundary States",
  Phys. Rev. B 86, 035149 (2012), arXiv:1112.4097, Section II, eqs. (1)–(8).
-/

noncomputable section

namespace MPSTensor

open scoped BigOperators InnerProductSpace ComplexOrder Matrix MatrixOrder
open ManyBody
open Matrix (toEuclideanLin)
open LinearMap (ker)
open Equiv (swap)
open Finset (univ)
open EuclideanSpace (single)

/-- A cached instance: `map_sum` and `map_zero` for a linear equivalence otherwise repeat a slow
search for this instance at every use. -/
private local instance (priority := high) addMonoidHomClass_linearEquiv {E F : Type*}
    [AddCommMonoid E] [AddCommMonoid F] [Module ℂ E] [Module ℂ F] :
    AddMonoidHomClass (E ≃ₗ[ℂ] F) E F where
  map_add f := f.map_add
  map_zero f := f.map_zero

local notation "MSpace" => fun n N => EuclideanSpace ℂ (Cfg (n + 1) N)
local notation "Hopen" => pvbsMultiOpenInteraction
local notation "extP" => pvbsMultiExtParam
local notation "extE" => pvbsMultiExtPhase

variable {n : ℕ}

/-! ### Section 1: Duplicate-species orthogonality and spatial reversal duality -/

private theorem mul_star_eq_norm_sq (z : ℂ) : z * star z = (‖z‖ : ℂ) ^ 2 := by
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
private theorem posSemidef_open_term (q : Fin n → ℂ) (η : Fin n → Fin n → ℂ) (N : ℕ)
    (k : Fin (N + 1 - 2)) : ((Hopen q η N).term k).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp <|
    Interaction.ofPlaceAlong_term_nonneg _
      (fun _ => (posSemidef_pvbsMultiLocalMatrix q η).nonneg) k
private theorem pvbsLocalStep_right_zero (q : Fin n → ℂ) (η : Fin n → Fin n → ℂ)
    {a b : Fin (n + 1)} (hb : extP q b = 0) (x y : ℂ) : pvbsLocalStep q η a b x y = x := by
  have hb0 : b ≠ 0 := fun h => by simp [h, pvbsMultiExtParam] at hb
  unfold pvbsLocalStep; by_cases hab : a = b
  · rw [ite_eq_left hab, ite_eq_right (hab ▸ hb0)]
  · rw [ite_eq_right hab]; by_cases hd : ‖extP q a‖ ^ 2 + ‖extP q b‖ ^ 2 = 0
    · exact ite_eq_left hd
    · rw [ite_eq_right hd]; simp only [hb, norm_zero, sq, mul_zero, add_zero, zero_mul, sub_zero]
      exact mul_div_cancel_left₀ x (by simp only [hb, norm_zero, sq, mul_zero, add_zero] at hd
                                       exact_mod_cast hd)
private theorem pvbsLocalStep_rel_zero {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}
    {a b : Fin (n + 1)} (hab : a ≠ b) (hqa : extP q a ≠ 0) {x y : ℂ}
    (h0 : pvbsLocalStep q η a b x y = 0) : extP q a * x = extE η b a * extP q b * y := by
  have hd : 0 < ‖extP q a‖ ^ 2 + ‖extP q b‖ ^ 2 := by have := norm_pos_iff.mpr hqa; positivity
  simp only [pvbsLocalStep, hab, ↓reduceIte, hd.ne'] at h0
  have hn := (div_eq_zero_iff.mp h0).resolve_right (Complex.ofReal_ne_zero.mpr hd.ne')
  apply mul_left_cancel₀ (star_ne_zero.mpr hqa); push_cast at hn
  linear_combination hn + x * mul_star_eq_norm_sq (extP q a)

/-- Every vector in `ker H^{open}_{q, η, N}` vanishes on every configuration carrying a duplicate
nonzero species, for arbitrary `q : Fin n → ℂ` and admissible `η`. -/
theorem pvbsMultiOpen_ker_apply_eq_zero_of_not_noDuplicateSpecies {q : Fin n → ℂ}
    {η : Fin n → Fin n → ℂ} (hη : IsPVBSExchangePhase η) {N : ℕ} {v : MSpace n N}
    (hv : v ∈ ker (toEuclideanLin (Hopen q η N).hamiltonian)) {σ : Cfg (n + 1) N}
    (hdup : ¬ NoDuplicateSpecies σ) : v σ = 0 := by
  have hker :=
    (Interaction.mem_ker_toEuclideanLin_hamiltonian_iff (posSemidef_open_term q η N)).mp hv
  unfold NoDuplicateSpecies at hdup; push Not at hdup
  obtain ⟨a, b, ha0, hab_eq, hne⟩ := hdup
  wlog hab : a < b generalizing a b
  · exact this b a (hab_eq ▸ ha0) hab_eq.symm hne.symm
      (lt_of_le_of_ne (not_lt.mp hab) hne.symm)
  have hN : 2 ≤ N := by have := a.isLt; have := b.isLt; have := Fin.lt_def.mp hab; omega
  by_cases hzero : ∃ z : Fin N, 1 ≤ z.val ∧ extP q (σ z) = 0
  · obtain ⟨z, hz1, hz0⟩ := hzero
    have hk0 := congrArg (fun w : MSpace n N => w σ) (hker ⟨z.val - 1, by omega⟩)
    rw [toEuclideanLin_pvbsMultiOpenInteraction_term_apply q hη hN, PiLp.zero_apply,
      show (⟨z.val - 1 + 1, by omega⟩ : Fin N) = z from Fin.ext (by dsimp; omega),
      pvbsLocalStep_right_zero q η hz0] at hk0
    exact hk0
  · push Not at hzero
    have hstep : ∀ d : ℕ, ∀ (ρ : Cfg (n + 1) N) (x y : Fin N),
        x.val + 1 + d = y.val → ρ x ≠ 0 → ρ x = ρ y →
        (∀ z : Fin N, x.val ≤ z.val → z.val ≤ y.val → extP q (ρ z) ≠ 0) → v ρ = 0 := by
      intro d; induction d with
      | zero =>
        intro ρ x y hxy hx0 hxeq _
        have hk0 := congrArg (fun w : MSpace n N => w ρ) (hker ⟨x.val, by omega⟩)
        rw [toEuclideanLin_pvbsMultiOpenInteraction_term_apply q hη hN, PiLp.zero_apply,
          show (⟨x.val, by omega⟩ : Fin N) = x from Fin.ext rfl,
          show (⟨x.val + 1, by omega⟩ : Fin N) = y from Fin.ext (by dsimp; omega), ← hxeq] at hk0
        simpa [pvbsLocalStep, hx0] using hk0
      | succ d ih =>
        intro ρ x y hxy hx0 hxeq hnz
        let j0 : Fin N := ⟨y.val - 1, by omega⟩
        have hj0v : j0.val = y.val - 1 := rfl
        have hk0 := congrArg (fun w : MSpace n N => w ρ)
          (hker ⟨j0.val, by have := y.isLt; omega⟩)
        rw [toEuclideanLin_pvbsMultiOpenInteraction_term_apply q hη hN, PiLp.zero_apply,
          show (⟨j0.val, by omega⟩ : Fin N) = j0 from Fin.ext rfl,
          show (⟨j0.val + 1, by have := y.isLt; omega⟩ : Fin N) = y from Fin.ext (by dsimp; omega)]
          at hk0
        by_cases hjeq : ρ j0 = ρ y
        · rw [hjeq] at hk0; simpa [pvbsLocalStep, hxeq ▸ hx0] using hk0
        · have hnz0 : extP q (ρ j0) ≠ 0 := hnz j0 (by omega) (by omega)
          have hrel := pvbsLocalStep_rel_zero hjeq hnz0 hk0
          have hv' : v (ρ ∘ swap j0 y) = 0 := by
            have hxj0 : x ≠ j0 := Fin.ne_of_val_ne (by omega)
            have hxy' : x ≠ y := Fin.ne_of_val_ne (by omega)
            refine ih (ρ ∘ swap j0 y) x j0 (by omega)
              (by simpa [Equiv.swap_apply_of_ne_of_ne hxj0 hxy'] using hx0)
              (by simpa [Equiv.swap_apply_of_ne_of_ne hxj0 hxy', Equiv.swap_apply_left] using hxeq)
              fun z hxz hzj0 => ?_
            simp only [Function.comp_apply, Equiv.swap_apply_def]; split_ifs
            · exact hnz y (by omega) le_rfl
            · exact hnz j0 (by omega) (by omega)
            · exact hnz z hxz (by omega)
          rw [hv', mul_zero] at hrel; exact (mul_eq_zero.mp hrel).resolve_left hnz0
    refine hstep (b.val - a.val - 1) σ a b (by have := Fin.lt_def.mp hab; omega) ha0 hab_eq
      fun z haz _ => ?_
    by_cases hz0 : z.val = 0
    · rw [show z = a from Fin.ext (by omega), hab_eq]
      exact hzero b (by have := Fin.lt_def.mp hab; omega)
    · exact hzero z (by omega)

/-- Any vector supported exclusively on duplicate-species configurations is orthogonal to
`ker H^{open}_{q, η, N}`. -/
theorem mem_orthogonal_ker_pvbsMultiOpen_of_support_not_noDuplicateSpecies {q : Fin n → ℂ}
    {η : Fin n → Fin n → ℂ} (hη : IsPVBSExchangePhase η) {N : ℕ} {v : MSpace n N}
    (hv : ∀ σ : Cfg (n + 1) N, NoDuplicateSpecies σ → v σ = 0) :
    v ∈ (ker (toEuclideanLin (Hopen q η N).hamiltonian))ᗮ := by
  rw [Submodule.mem_orthogonal]; intro u hu
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  refine Finset.sum_eq_zero fun σ _ => ?_
  by_cases hnd : NoDuplicateSpecies σ
  · simp [hv σ hnd]
  · simp [pvbsMultiOpen_ker_apply_eq_zero_of_not_noDuplicateSpecies hη hu hnd]

/-- Variational refutation criterion: a vector orthogonal to `ker H^{open}_{q, η, N}` with
Rayleigh quotient strictly below `γ` refutes `IsGapped (H^{open}_{q, η, N}) 0 γ`. -/
theorem not_isGapped_pvbsMultiOpen_of_rayleigh_lt {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}
    {N : ℕ} {γ : ℝ} {v : MSpace n N}
    (hv_orth : v ∈ (ker (toEuclideanLin (Hopen q η N).hamiltonian))ᗮ)
    (hE : (⟪v, toEuclideanLin (Hopen q η N).hamiltonian v⟫_ℂ).re < γ * ‖v‖ ^ 2) :
    ¬ ManyBody.IsGapped (Hopen q η N).hamiltonian 0 γ := fun hgap => by
  have hpsd := Interaction.posSemidef_hamiltonian_chainTranslates
    (posSemidef_pvbsMultiLocalMatrix q η) N
  linarith [((ManyBody.isGapped_zero_iff_inner hpsd).mp hgap).2 v hv_orth]

/-- Transposing an admissible exchange phase matrix yields an admissible exchange phase matrix. -/
theorem isPVBSExchangePhase_transpose {η : Fin n → Fin n → ℂ} (hη : IsPVBSExchangePhase η) :
    IsPVBSExchangePhase (fun i j => η j i) :=
  ⟨fun i j => hη.norm_eq_one j i, fun i j => hη.conj_symm j i, hη.diag_eq_one⟩

/-- Spatial site-reversal linear isometry on `MSpace n N`, sending `v ↦ (σ ↦ v (σ ∘ Fin.rev))`. -/
def pvbsMultiSiteReverseEquiv (n N : ℕ) : MSpace n N ≃ₗᵢ[ℂ] MSpace n N :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (Equiv.arrowCongr Fin.revPerm (Equiv.refl (Fin (n + 1))))

private theorem pvbsMultiSiteReverseEquiv_apply (N : ℕ) (v : MSpace n N) (σ : Cfg (n + 1) N) :
    pvbsMultiSiteReverseEquiv n N v σ = v (σ ∘ Fin.rev) := by
  rw [pvbsMultiSiteReverseEquiv, LinearIsometryEquiv.piLpCongrLeft_apply]; rfl
private theorem pvbsMultiSiteReverseEquiv_symm_apply (N : ℕ) (v : MSpace n N)
    (σ : Cfg (n + 1) N) : (pvbsMultiSiteReverseEquiv n N).symm v σ = v (σ ∘ Fin.rev) := by
  rw [pvbsMultiSiteReverseEquiv, LinearIsometryEquiv.piLpCongrLeft_symm,
    LinearIsometryEquiv.piLpCongrLeft_apply]; rfl
private theorem pvbsMultiSiteReverseEquiv_conj_apply (N : ℕ) (T : MSpace n N →ₗ[ℂ] MSpace n N)
    (v : MSpace n N) (σ : Cfg (n + 1) N) :
    ((pvbsMultiSiteReverseEquiv n N).toLinearEquiv.conj T v) σ =
      T ((pvbsMultiSiteReverseEquiv n N).symm v) (σ ∘ Fin.rev) := by
  simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearIsometryEquiv.coe_toLinearEquiv, ← LinearIsometryEquiv.coe_symm_toLinearEquiv]
  rw [pvbsMultiSiteReverseEquiv, LinearIsometryEquiv.piLpCongrLeft_apply]; rfl
private theorem extP_inv (q : Fin n → ℂ) (a : Fin (n + 1)) :
    extP (fun i => (q i)⁻¹) a = (extP q a)⁻¹ :=
  Fin.cases (by simp [pvbsMultiExtParam]) (fun _ => by simp [pvbsMultiExtParam]) a
private theorem extE_transpose (η : Fin n → Fin n → ℂ) (a b : Fin (n + 1)) :
    extE (fun i j => η j i) a b = extE η b a :=
  Fin.cases (Fin.cases (by simp [pvbsMultiExtPhase]) (fun _ => by simp [pvbsMultiExtPhase]) b)
    (fun _ => Fin.cases (by simp [pvbsMultiExtPhase]) (fun _ => by simp [pvbsMultiExtPhase]) b) a

private theorem pvbsLocalStep_rev_eq (q : Fin n → ℂ) (η : Fin n → Fin n → ℂ)
    {a b : Fin (n + 1)} (ha : extP q a ≠ 0) (hb : extP q b ≠ 0) (x y : ℂ) :
    pvbsLocalStep q η b a x y =
      pvbsLocalStep (fun i => (q i)⁻¹) (fun i j => η j i) a b x y := by
  by_cases hab : a = b
  · subst hab; simp [pvbsLocalStep]
  · have hna_pos : 0 < ‖extP q a‖ := norm_pos_iff.mpr ha
    have hnb_pos : 0 < ‖extP q b‖ := norm_pos_iff.mpr hb
    have hd1 : ‖extP q b‖ ^ 2 + ‖extP q a‖ ^ 2 ≠ 0 := by positivity
    have hd2 : (‖extP q a‖ ^ 2)⁻¹ + (‖extP q b‖ ^ 2)⁻¹ ≠ 0 := by positivity
    simp only [pvbsLocalStep, hab, Ne.symm hab, ↓reduceIte, extP_inv, extE_transpose, norm_inv,
      inv_pow, hd1, hd2, star_inv₀]
    generalize extP q a = qa at ha hna_pos hd1 hd2 ⊢
    generalize extP q b = qb at hb hnb_pos hd1 hd2 ⊢
    have hna : (‖qa‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hna_pos.ne'
    have hnb : (‖qb‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnb_pos.ne'
    have hqa_inv : (star qa)⁻¹ = qa / (‖qa‖ : ℂ) ^ 2 := by
      rw [eq_div_iff (pow_ne_zero 2 hna), ← mul_star_eq_norm_sq, mul_comm qa,
        inv_mul_cancel_left₀ (star_ne_zero.mpr ha)]
    have hqb_inv : qb⁻¹ = star qb / (‖qb‖ : ℂ) ^ 2 := by
      rw [eq_div_iff (pow_ne_zero 2 hnb), ← mul_star_eq_norm_sq, inv_mul_cancel_left₀ hb]
    have hc1 : ((‖qb‖ : ℂ) ^ 2 + (‖qa‖ : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hd1
    have hc2 : (((‖qa‖ : ℂ) ^ 2)⁻¹ + ((‖qb‖ : ℂ) ^ 2)⁻¹) ≠ 0 := by exact_mod_cast hd2
    rw [hqa_inv, hqb_inv]; push_cast; field_simp [hc1, hc2, hna, hnb]

private theorem rev_swap_adj {N : ℕ} (hN : 2 ≤ N) (i : Fin (N + 1 - 2)) (σ : Cfg (n + 1) N) :
    ((σ ∘ Fin.rev) ∘ swap (⟨i.val, by omega⟩ : Fin N) ⟨i.val + 1, by omega⟩) ∘ Fin.rev =
      σ ∘ swap (⟨(Fin.rev i).val, by omega⟩ : Fin N) ⟨(Fin.rev i).val + 1, by omega⟩ := by
  have hj0 : Fin.rev (⟨i.val, by omega⟩ : Fin N) = ⟨(Fin.rev i).val + 1, by omega⟩ :=
    Fin.ext (by simp only [Fin.val_rev]; omega)
  have hj1 : Fin.rev (⟨i.val + 1, by omega⟩ : Fin N) = ⟨(Fin.rev i).val, by omega⟩ :=
    Fin.ext (by simp only [Fin.val_rev]; omega)
  funext k; simp only [Function.comp_apply]
  by_cases hk0 : k = ⟨(Fin.rev i).val, by omega⟩
  · subst hk0
    rw [show Fin.rev (⟨(Fin.rev i).val, by omega⟩ : Fin N) = ⟨i.val + 1, by omega⟩ by
        rw [← hj1, Fin.rev_rev], Equiv.swap_apply_right, Equiv.swap_apply_left, hj0]
  · by_cases hk1 : k = ⟨(Fin.rev i).val + 1, by omega⟩
    · subst hk1
      rw [show Fin.rev (⟨(Fin.rev i).val + 1, by omega⟩ : Fin N) = ⟨i.val, by omega⟩ by
          rw [← hj0, Fin.rev_rev], Equiv.swap_apply_left, Equiv.swap_apply_right, hj1]
    · rw [Equiv.swap_apply_of_ne_of_ne (fun h => hk1 (by simpa [hj0] using congrArg Fin.rev h))
        (fun h => hk0 (by simpa [hj1] using congrArg Fin.rev h)),
        Equiv.swap_apply_of_ne_of_ne hk0 hk1, Fin.rev_rev]

private theorem pvbsMultiSiteReverseEquiv_conj_hamiltonian_apply {q : Fin n → ℂ}
    {η : Fin n → Fin n → ℂ} (hη : IsPVBSExchangePhase η) (N : ℕ) (v : MSpace n N)
    (σ : Cfg (n + 1) N) (hnz : ∀ x : Fin N, extP q (σ x) ≠ 0) :
    ((pvbsMultiSiteReverseEquiv n N).toLinearEquiv.conj
        (toEuclideanLin (Hopen q η N).hamiltonian) v) σ =
      toEuclideanLin (Hopen (fun i => (q i)⁻¹) (fun i j => η j i) N).hamiltonian v σ := by
  by_cases hN : 2 ≤ N
  · rw [pvbsMultiSiteReverseEquiv_conj_apply, Interaction.hamiltonian, Interaction.hamiltonian,
      map_sum, map_sum]
    simp only [LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
      toEuclideanLin_pvbsMultiOpenInteraction_term_apply _ hη hN,
      toEuclideanLin_pvbsMultiOpenInteraction_term_apply _ (isPVBSExchangePhase_transpose hη) hN]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
    have hj0 : Fin.rev (⟨i.val, by omega⟩ : Fin N) = ⟨(Fin.rev i).val + 1, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_rev]; omega)
    have hj1 : Fin.rev (⟨i.val + 1, by omega⟩ : Fin N) = ⟨(Fin.rev i).val, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_rev]; omega)
    simp only [pvbsMultiSiteReverseEquiv_symm_apply, Function.comp_apply, hj0, hj1,
      rev_swap_adj hN i σ, show (σ ∘ Fin.rev) ∘ Fin.rev = σ from funext fun _ => by simp,
      Fin.revPerm_apply]
    exact pvbsLocalStep_rev_eq q η (hnz _) (hnz _) _ _
  · have hH (q' : Fin n → ℂ) (η' : Fin n → Fin n → ℂ) : (Hopen q' η' N).hamiltonian = 0 := by
      rw [Interaction.hamiltonian]; exact Finset.sum_eq_zero fun i _ => absurd i.isLt (by omega)
    simp [hH]

private theorem inner_pvbsMultiOpen_siteReverse_eq {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}
    (hη : IsPVBSExchangePhase η) {N : ℕ} (v : MSpace n N)
    (hsupp : ∀ σ : Cfg (n + 1) N, v σ ≠ 0 → ∀ x : Fin N, extP q (σ x) ≠ 0) :
    ⟪pvbsMultiSiteReverseEquiv n N v,
        toEuclideanLin (Hopen q η N).hamiltonian (pvbsMultiSiteReverseEquiv n N v)⟫_ℂ =
      ⟪v, toEuclideanLin (Hopen (fun i => (q i)⁻¹) (fun i j => η j i) N).hamiltonian v⟫_ℂ := by
  let U := pvbsMultiSiteReverseEquiv n N
  have hsymm (w : MSpace n N) : U.symm w = U w := by
    ext σ; rw [pvbsMultiSiteReverseEquiv_symm_apply, pvbsMultiSiteReverseEquiv_apply]
  have h1 : ⟪U v, toEuclideanLin (Hopen q η N).hamiltonian (U v)⟫_ℂ =
      ⟪v, U.toLinearEquiv.conj (toEuclideanLin (Hopen q η N).hamiltonian) v⟫_ℂ := by
    have hconj : U.toLinearEquiv.conj (toEuclideanLin (Hopen q η N).hamiltonian) v =
        U (toEuclideanLin (Hopen q η N).hamiltonian (U v)) := by
      change U (toEuclideanLin (Hopen q η N).hamiltonian (U.symm v)) = _; rw [hsymm]
    rw [hconj, ← U.inner_map_map v (U (toEuclideanLin (Hopen q η N).hamiltonian (U v))),
      ← hsymm (toEuclideanLin (Hopen q η N).hamiltonian (U v)), U.apply_symm_apply]
  rw [h1]; simp only [PiLp.inner_apply, RCLike.inner_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases hv0 : v σ = 0
  · simp [hv0]
  · rw [pvbsMultiSiteReverseEquiv_conj_hamiltonian_apply hη N v σ (hsupp σ hv0)]

/-- Spatial site reversal conjugates `H^{open}_{q, η, N}` exactly to `H^{open}_{q⁻¹, ηᵀ, N}`
whenever `∀ i, q i ≠ 0` and `η` is admissible. -/
theorem pvbsMultiSiteReverseEquiv_conj_hamiltonian {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}
    (hq : ∀ i, q i ≠ 0) (hη : IsPVBSExchangePhase η) (N : ℕ) :
    (pvbsMultiSiteReverseEquiv n N).toLinearEquiv.conj
        (toEuclideanLin (Hopen q η N).hamiltonian) =
      toEuclideanLin (Hopen (fun i => (q i)⁻¹) (fun i j => η j i) N).hamiltonian :=
  LinearMap.ext fun v => PiLp.ext fun σ =>
    pvbsMultiSiteReverseEquiv_conj_hamiltonian_apply hη N v σ fun x =>
      Fin.cases (motive := fun a => extP q a ≠ 0) one_ne_zero hq (σ x)

/-- For nonzero `q` and admissible `η`, `H^{open}_{q, η, N}` and `H^{open}_{q⁻¹, ηᵀ, N}` have the
exact same spectral gaps above `0`. -/
theorem isGapped_pvbsMultiOpen_inv_iff {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}
    (hq : ∀ i, q i ≠ 0) (hη : IsPVBSExchangePhase η) (N : ℕ) (γ : ℝ) :
    ManyBody.IsGapped (Hopen q η N).hamiltonian 0 γ ↔
      ManyBody.IsGapped (Hopen (fun i => (q i)⁻¹) (fun i j => η j i) N).hamiltonian 0 γ :=
  (ManyBody.isGapped_iff_of_intertwine (pvbsMultiSiteReverseEquiv n N).toLinearEquiv fun v => by
    simpa [LinearEquiv.conj_apply] using congrArg
      (fun T => T ((pvbsMultiSiteReverseEquiv n N) v))
      (pvbsMultiSiteReverseEquiv_conj_hamiltonian hq hη N).symm).symm

/-! ### Section 2: Explicit three-term left-edge and right-edge triplet trial states -/

/-- Configuration placing species `a, b, c` at sites `0, 1, 2` and vacuum `0` on all sites `≥ 3`. -/
def pvbsEdgeTripletCfg {N : ℕ} (a b c : Fin n) : Cfg (n + 1) N :=
  fun x => if x.val = 0 then a.succ else if x.val = 1 then b.succ
    else if x.val = 2 then c.succ else 0
/-- Unit-modulus gauge phase `η a b * (q a / ‖q a‖) / (q b / ‖q b‖)` for species `a, b`. -/
def pvbsEdgeTripletPhase (q : Fin n → ℂ) (η : Fin n → Fin n → ℂ) (a b : Fin n) : ℂ :=
  η a b * (q a / (‖q a‖ : ℂ)) / (q b / (‖q b‖ : ℂ))
/-- Three-term left-edge trial state `2 |a,b,a,0⋯0⟩ + u |b,a,a,0⋯0⟩ + u* |a,a,b,0⋯0⟩`. -/
def pvbsMultiLeftEdgeTriplet (q : Fin n → ℂ) (η : Fin n → Fin n → ℂ) (N : ℕ) (_hN : 3 ≤ N)
    (a b : Fin n) : MSpace n N :=
  let u := pvbsEdgeTripletPhase q η a b
  (2 : ℂ) • single (pvbsEdgeTripletCfg a b a) 1 +
    u • single (pvbsEdgeTripletCfg b a a) 1 + star u • single (pvbsEdgeTripletCfg a a b) 1
/-- Three-term right-edge trial state obtained by site reversal from the left-edge triplet at
`(q⁻¹, ηᵀ)`. -/
def pvbsMultiRightEdgeTriplet (q : Fin n → ℂ) (η : Fin n → Fin n → ℂ) (N : ℕ) (hN : 3 ≤ N)
    (a b : Fin n) : MSpace n N :=
  pvbsMultiSiteReverseEquiv n N
    (pvbsMultiLeftEdgeTriplet (fun i => (q i)⁻¹) (fun i j => η j i) N hN a b)

section EdgeTriplet
variable {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}

private theorem phase_mul_star (hη : IsPVBSExchangePhase η) {a b : Fin n} (hqa : q a ≠ 0)
    (hqb : q b ≠ 0) :
    let u := pvbsEdgeTripletPhase q η a b
    star u * u = 1 ∧ u * star u = 1 := by
  have hu : ‖pvbsEdgeTripletPhase q η a b‖ = 1 := by
    simp [pvbsEdgeTripletPhase, hη.norm_eq_one, norm_ne_zero_iff.mpr hqa, norm_ne_zero_iff.mpr hqb]
  exact ⟨by rw [mul_comm, mul_star_eq_norm_sq, hu]; norm_num,
    by rw [mul_star_eq_norm_sq, hu]; norm_num⟩
private theorem unit_inv_eq_star {z : ℂ} (hz : z ≠ 0) :
    z⁻¹ / (‖z⁻¹‖ : ℂ) = star (z / (‖z‖ : ℂ)) := by
  have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  rw [norm_inv, Complex.ofReal_inv, div_inv_eq_mul, star_div₀, Complex.star_def,
    Complex.conj_ofReal, eq_div_iff hn, mul_assoc, ← sq, ← mul_star_eq_norm_sq,
    inv_mul_cancel_left₀ hz]; rfl
private theorem pvbsMultiSiteReverseEquiv_single (N : ℕ) (σ : Cfg (n + 1) N) (c : ℂ) :
    pvbsMultiSiteReverseEquiv n N (single σ c) = single (σ ∘ Fin.rev) c := by
  ext τ; rw [pvbsMultiSiteReverseEquiv_apply]
  have hiff : τ ∘ Fin.rev = σ ↔ τ = σ ∘ Fin.rev :=
    ⟨fun h => by rw [← h]; funext k; simp, fun h => by rw [h]; funext k; simp⟩
  simp [EuclideanSpace.single, PiLp.single_apply, hiff]

/-- Explicit three-term expansion of `pvbsMultiRightEdgeTriplet` supported on sites
`{N - 3, N - 2, N - 1}`: `2 |0⋯0,a,b,a⟩ + u |0⋯0,b,a,a⟩ + u* |0⋯0,a,a,b⟩`. -/
theorem pvbsMultiRightEdgeTriplet_eq (hη : IsPVBSExchangePhase η) {N : ℕ} (hN : 3 ≤ N)
    {a b : Fin n} (hqa : q a ≠ 0) (hqb : q b ≠ 0) :
    pvbsMultiRightEdgeTriplet q η N hN a b =
      let u := pvbsEdgeTripletPhase q η a b
      (2 : ℂ) • single (pvbsEdgeTripletCfg a b a ∘ Fin.rev) 1 +
        u • single (pvbsEdgeTripletCfg a a b ∘ Fin.rev) 1 +
        star u • single (pvbsEdgeTripletCfg b a a ∘ Fin.rev) 1 := by
  have hph : pvbsEdgeTripletPhase (fun i => (q i)⁻¹) (fun i j => η j i) a b =
      star (pvbsEdgeTripletPhase q η a b) := by
    simp only [pvbsEdgeTripletPhase, hη.conj_symm a b, unit_inv_eq_star hqa, unit_inv_eq_star hqb,
      star_div₀, star_mul]; ring
  simp only [pvbsMultiRightEdgeTriplet, pvbsMultiLeftEdgeTriplet, map_add, map_smul,
    pvbsMultiSiteReverseEquiv_single, hph, star_star]; abel

private theorem leftEdgeTriplet_eval {N : ℕ} (hN : 3 ≤ N) {a b : Fin n} (hab : a ≠ b) :
    let Ψ := pvbsMultiLeftEdgeTriplet q η N hN a b
    let u := pvbsEdgeTripletPhase q η a b
    Ψ (pvbsEdgeTripletCfg a b a) = 2 ∧
      Ψ (pvbsEdgeTripletCfg b a a) = u ∧ Ψ (pvbsEdgeTripletCfg a a b) = star u := by
  have h12 : pvbsEdgeTripletCfg (N := N) a b a ≠ pvbsEdgeTripletCfg b a a := fun h =>
    hab (Fin.succ_injective n (by simpa [pvbsEdgeTripletCfg] using congrFun h ⟨0, by omega⟩))
  have h13 : pvbsEdgeTripletCfg (N := N) a b a ≠ pvbsEdgeTripletCfg a a b := fun h =>
    hab.symm (Fin.succ_injective n (by simpa [pvbsEdgeTripletCfg] using congrFun h ⟨1, by omega⟩))
  have h23 : pvbsEdgeTripletCfg (N := N) b a a ≠ pvbsEdgeTripletCfg a a b := fun h =>
    hab.symm (Fin.succ_injective n (by simpa [pvbsEdgeTripletCfg] using congrFun h ⟨0, by omega⟩))
  refine ⟨?_, ?_, ?_⟩ <;> simp [pvbsMultiLeftEdgeTriplet, EuclideanSpace.single,
    h12, h12.symm, h13, h13.symm, h23, h23.symm]
private theorem inner_leftEdgeTriplet_eq {N : ℕ} (hN : 3 ≤ N) (a b : Fin n) (w : MSpace n N) :
    let u := pvbsEdgeTripletPhase q η a b
    ⟪pvbsMultiLeftEdgeTriplet q η N hN a b, w⟫_ℂ =
      2 * w (pvbsEdgeTripletCfg a b a) + star u * w (pvbsEdgeTripletCfg b a a) +
        u * w (pvbsEdgeTripletCfg a a b) := by
  simp only [pvbsMultiLeftEdgeTriplet, inner_add_left, inner_smul_left,
    EuclideanSpace.inner_single_left, map_one, one_mul, Complex.conj_ofNat,
    ← RCLike.star_def, star_star]

/-- The left-edge triplet has squared norm `6`. -/
theorem norm_sq_pvbsMultiLeftEdgeTriplet (hη : IsPVBSExchangePhase η) {N : ℕ} (hN : 3 ≤ N)
    {a b : Fin n} (hab : a ≠ b) (hqa : q a ≠ 0) (hqb : q b ≠ 0) :
    ‖pvbsMultiLeftEdgeTriplet q η N hN a b‖ ^ 2 = 6 := by
  obtain ⟨hu2, hu2'⟩ := phase_mul_star hη hqa hqb
  obtain ⟨h1, h2, h3⟩ := leftEdgeTriplet_eval (q := q) (η := η) hN hab
  have hinner : ⟪pvbsMultiLeftEdgeTriplet q η N hN a b,
      pvbsMultiLeftEdgeTriplet q η N hN a b⟫_ℂ = 6 := by
    rw [inner_leftEdgeTriplet_eq, h1, h2, h3, hu2, hu2']; norm_num
  rw [inner_self_eq_norm_sq_to_K] at hinner
  exact Complex.ofReal_injective (by simpa using hinner)

/-- The right-edge triplet has squared norm `6`. -/
theorem norm_sq_pvbsMultiRightEdgeTriplet (hη : IsPVBSExchangePhase η) {N : ℕ} (hN : 3 ≤ N)
    {a b : Fin n} (hab : a ≠ b) (hqa : q a ≠ 0) (hqb : q b ≠ 0) :
    ‖pvbsMultiRightEdgeTriplet q η N hN a b‖ ^ 2 = 6 := by
  rw [pvbsMultiRightEdgeTriplet, LinearIsometryEquiv.norm_map]
  exact norm_sq_pvbsMultiLeftEdgeTriplet (isPVBSExchangePhase_transpose hη) hN hab
    (inv_ne_zero hqa) (inv_ne_zero hqb)

private theorem leftEdgeTriplet_eq_zero_of_noDuplicateSpecies {N : ℕ} (hN : 3 ≤ N) {a b : Fin n}
    {σ : Cfg (n + 1) N} (hnd : NoDuplicateSpecies σ) :
    pvbsMultiLeftEdgeTriplet q η N hN a b σ = 0 := by
  have h1 : σ ≠ pvbsEdgeTripletCfg a b a := fun h => absurd (congrArg Fin.val (hnd ⟨0, by omega⟩
    ⟨2, by omega⟩ (by simp [h, pvbsEdgeTripletCfg]) (by simp [h, pvbsEdgeTripletCfg]))) (by simp)
  have h2 : σ ≠ pvbsEdgeTripletCfg b a a := fun h => absurd (congrArg Fin.val (hnd ⟨1, by omega⟩
    ⟨2, by omega⟩ (by simp [h, pvbsEdgeTripletCfg]) (by simp [h, pvbsEdgeTripletCfg]))) (by simp)
  have h3 : σ ≠ pvbsEdgeTripletCfg a a b := fun h => absurd (congrArg Fin.val (hnd ⟨0, by omega⟩
    ⟨1, by omega⟩ (by simp [h, pvbsEdgeTripletCfg]) (by simp [h, pvbsEdgeTripletCfg]))) (by simp)
  simp [pvbsMultiLeftEdgeTriplet, EuclideanSpace.single, h1.symm, h2.symm, h3.symm]

/-- The left-edge triplet is orthogonal to `ker H^{open}_{q, η, N}`. -/
theorem pvbsMultiLeftEdgeTriplet_mem_orthogonal_ker (hη : IsPVBSExchangePhase η) {N : ℕ}
    (hN : 3 ≤ N) (a b : Fin n) :
    pvbsMultiLeftEdgeTriplet q η N hN a b ∈ (ker (toEuclideanLin (Hopen q η N).hamiltonian))ᗮ :=
  mem_orthogonal_ker_pvbsMultiOpen_of_support_not_noDuplicateSpecies hη fun _ hnd =>
    leftEdgeTriplet_eq_zero_of_noDuplicateSpecies hN hnd

/-- The right-edge triplet is orthogonal to `ker H^{open}_{q, η, N}`. -/
theorem pvbsMultiRightEdgeTriplet_mem_orthogonal_ker (hη : IsPVBSExchangePhase η) {N : ℕ}
    (hN : 3 ≤ N) (a b : Fin n) :
    pvbsMultiRightEdgeTriplet q η N hN a b ∈
      (ker (toEuclideanLin (Hopen q η N).hamiltonian))ᗮ :=
  mem_orthogonal_ker_pvbsMultiOpen_of_support_not_noDuplicateSpecies hη fun σ hnd => by
    rw [pvbsMultiRightEdgeTriplet, pvbsMultiSiteReverseEquiv_apply]
    exact leftEdgeTriplet_eq_zero_of_noDuplicateSpecies hN fun x y hx hxy =>
      Fin.rev_injective (hnd (Fin.rev x) (Fin.rev y) hx hxy)

private theorem edgeTripletCfg_comp_swap_zero {N : ℕ} (hN : 3 ≤ N) (a b c : Fin n) :
    pvbsEdgeTripletCfg (N := N) a b c ∘ swap ⟨0, by omega⟩ ⟨0 + 1, by omega⟩ =
      pvbsEdgeTripletCfg b a c := by
  funext x
  rw [Function.comp_apply]
  by_cases h0 : x = ⟨0, by omega⟩
  · rw [h0, Equiv.swap_apply_left]; rfl
  · by_cases h1 : x = ⟨0 + 1, by omega⟩
    · rw [h1, Equiv.swap_apply_right]; rfl
    · have h0' : x.val ≠ 0 := fun h => h0 (Fin.ext h)
      have h1' : x.val ≠ 1 := fun h => h1 (Fin.ext h)
      rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
      simp only [pvbsEdgeTripletCfg, h0', h1', ↓reduceIte]

private theorem edgeTripletCfg_comp_swap_one {N : ℕ} (hN : 3 ≤ N) (a b c : Fin n) :
    pvbsEdgeTripletCfg (N := N) a b c ∘ swap ⟨1, by omega⟩ ⟨1 + 1, by omega⟩ =
      pvbsEdgeTripletCfg a c b := by
  funext x
  rw [Function.comp_apply]
  by_cases h0 : x = ⟨1, by omega⟩
  · rw [h0, Equiv.swap_apply_left]; rfl
  · by_cases h1 : x = ⟨1 + 1, by omega⟩
    · rw [h1, Equiv.swap_apply_right]; rfl
    · have h0' : x.val ≠ 1 := fun h => h0 (Fin.ext h)
      have h1' : x.val ≠ 2 := fun h => h1 (Fin.ext h)
      rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
      simp only [pvbsEdgeTripletCfg, h0', h1', ↓reduceIte]

private theorem inner_leftEdgeTriplet_bond_zero_add_one (hη : IsPVBSExchangePhase η) {N : ℕ}
    (hN : 3 ≤ N) {a b : Fin n} (hab : a ≠ b) (hqa : q a ≠ 0) (hqb : q b ≠ 0) :
    let Ψ := pvbsMultiLeftEdgeTriplet q η N hN a b
    (⟪Ψ, toEuclideanLin ((Hopen q η N).term ⟨0, by omega⟩) Ψ⟫_ℂ +
      ⟪Ψ, toEuclideanLin ((Hopen q η N).term ⟨1, by omega⟩) Ψ⟫_ℂ).re =
      7 - 8 * ‖q a‖ * ‖q b‖ / (‖q a‖ ^ 2 + ‖q b‖ ^ 2) := by
  intro Ψ; let u := pvbsEdgeTripletPhase q η a b
  obtain ⟨hΨ1, hΨ2, hΨ3⟩ := leftEdgeTriplet_eval (q := q) (η := η) hN hab
  obtain ⟨hu2, hu2'⟩ := phase_mul_star hη hqa hqb
  have hphase : η b a * star (q a) * q b * u = (‖q a‖ : ℂ) * (‖q b‖ : ℂ) := by
    have hna : (‖q a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hqa)
    have hnb : (‖q b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hqb)
    have hηba : η b a * η a b = 1 := by
      rw [hη.conj_symm a b, mul_comm, mul_star_eq_norm_sq, hη.norm_eq_one]; norm_num
    dsimp only [u, pvbsEdgeTripletPhase]; field_simp [hna, hnb, hqb]
    linear_combination q a * star (q a) * hηba + mul_star_eq_norm_sq (q a)
  have hphase' : η a b * star (q b) * q a * star u = (‖q a‖ : ℂ) * (‖q b‖ : ℂ) := by
    have h := congrArg star hphase
    have hr (x : ℝ) : star (x : ℂ) = (x : ℂ) := Complex.conj_ofReal x
    simp only [star_mul, star_star, ← hη.conj_symm b a, hr] at h; linear_combination h
  have hsw01_1 : pvbsEdgeTripletCfg (N := N) a b a ∘ swap ⟨0, by omega⟩ ⟨0 + 1, by omega⟩ =
      pvbsEdgeTripletCfg b a a := edgeTripletCfg_comp_swap_zero hN a b a
  have hsw01_2 : pvbsEdgeTripletCfg (N := N) b a a ∘ swap ⟨0, by omega⟩ ⟨0 + 1, by omega⟩ =
      pvbsEdgeTripletCfg a b a := funext fun x => by
    rw [← hsw01_1, Function.comp_apply, Function.comp_apply, Equiv.swap_apply_self]
  have hsw12_1 : pvbsEdgeTripletCfg (N := N) a b a ∘ swap ⟨1, by omega⟩ ⟨1 + 1, by omega⟩ =
      pvbsEdgeTripletCfg a a b := edgeTripletCfg_comp_swap_one hN a b a
  have hsw12_3 : pvbsEdgeTripletCfg (N := N) a a b ∘ swap ⟨1, by omega⟩ ⟨1 + 1, by omega⟩ =
      pvbsEdgeTripletCfg a b a := funext fun x => by
    rw [← hsw12_1, Function.comp_apply, Function.comp_apply, Equiv.swap_apply_self]
  have hden_ne : ‖q a‖ ^ 2 + ‖q b‖ ^ 2 ≠ 0 := by have := norm_pos_iff.mpr hqa; positivity
  have hc : ((‖q a‖ : ℂ) ^ 2 + (‖q b‖ : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hden_ne
  have hab_s : a.succ ≠ b.succ := Fin.succ_injective n |>.ne hab
  have hb0 : ⟪Ψ, toEuclideanLin ((Hopen q η N).term ⟨0, by omega⟩) Ψ⟫_ℂ =
      ((((4 * ‖q a‖ ^ 2 + ‖q b‖ ^ 2 - 4 * ‖q a‖ * ‖q b‖ : ℝ) / (‖q a‖ ^ 2 + ‖q b‖ ^ 2) + 1 : ℝ) :
        ℂ)) := by
    rw [inner_leftEdgeTriplet_eq]
    simp only [toEuclideanLin_pvbsMultiOpenInteraction_term_apply q hη (by omega : 2 ≤ N),
      hsw01_1, hsw01_2, Ψ, hΨ1, hΨ2, hΨ3]
    change 2 * pvbsLocalStep q η a.succ b.succ 2 u +
        star u * pvbsLocalStep q η b.succ a.succ u 2 +
        u * pvbsLocalStep q η a.succ a.succ (star u) _ = _
    simp only [pvbsLocalStep, hab_s, hab_s.symm, ↓reduceIte, Fin.succ_ne_zero, pvbsMultiExtParam,
      pvbsMultiExtPhase, Fin.cases_succ, hden_ne, add_comm (‖q b‖ ^ 2)]
    push_cast; field_simp [hc]
    linear_combination -2 * hphase - 2 * hphase' +
      ((‖q b‖ : ℂ) ^ 2 + (‖q a‖ : ℂ) ^ 2) * hu2' + (‖q b‖ : ℂ) ^ 2 * hu2
  have hb1 : ⟪Ψ, toEuclideanLin ((Hopen q η N).term ⟨1, by omega⟩) Ψ⟫_ℂ =
      ((((‖q a‖ ^ 2 + 4 * ‖q b‖ ^ 2 - 4 * ‖q a‖ * ‖q b‖ : ℝ) / (‖q a‖ ^ 2 + ‖q b‖ ^ 2) + 1 : ℝ) :
        ℂ)) := by
    rw [inner_leftEdgeTriplet_eq]
    simp only [toEuclideanLin_pvbsMultiOpenInteraction_term_apply q hη (by omega : 2 ≤ N),
      hsw12_1, hsw12_3, Ψ, hΨ1, hΨ2, hΨ3]
    change 2 * pvbsLocalStep q η b.succ a.succ 2 (star u) +
        star u * pvbsLocalStep q η a.succ a.succ u _ +
        u * pvbsLocalStep q η a.succ b.succ (star u) 2 = _
    simp only [pvbsLocalStep, hab_s, hab_s.symm, ↓reduceIte, Fin.succ_ne_zero, pvbsMultiExtParam,
      pvbsMultiExtPhase, Fin.cases_succ, hden_ne, add_comm (‖q b‖ ^ 2)]
    push_cast; field_simp [hc]
    linear_combination -2 * hphase - 2 * hphase' +
      ((‖q b‖ : ℂ) ^ 2 + (‖q a‖ : ℂ) ^ 2) * hu2 + (‖q a‖ : ℂ) ^ 2 * hu2'
  rw [hb0, hb1]; simp only [Complex.add_re, Complex.ofReal_re]; field_simp [hden_ne]; ring

private theorem inner_leftEdgeTriplet_bond_two (hη : IsPVBSExchangePhase η) {N : ℕ} (hN : 4 ≤ N)
    {a b : Fin n} (hab : a ≠ b) (hqa : q a ≠ 0) (hqb : q b ≠ 0) :
    let Ψ := pvbsMultiLeftEdgeTriplet q η N (by omega) a b
    (⟪Ψ, toEuclideanLin ((Hopen q η N).term ⟨2, by omega⟩) Ψ⟫_ℂ).re =
      5 * (‖q a‖ ^ 2 / (1 + ‖q a‖ ^ 2)) + ‖q b‖ ^ 2 / (1 + ‖q b‖ ^ 2) := by
  intro Ψ; let u := pvbsEdgeTripletPhase q η a b
  obtain ⟨hΨ1, hΨ2, hΨ3⟩ := leftEdgeTriplet_eval (q := q) (η := η) (N := N) (by omega) hab
  obtain ⟨hu2, hu2'⟩ := phase_mul_star hη hqa hqb
  have hoff (p r t : Fin n) :
      Ψ (pvbsEdgeTripletCfg p r t ∘ swap (⟨2, by omega⟩ : Fin N) ⟨2 + 1, by omega⟩) = 0 := by
    have hne (p' r' t' : Fin n) :
        pvbsEdgeTripletCfg (N := N) p r t ∘ swap (⟨2, by omega⟩ : Fin N) ⟨2 + 1, by omega⟩ ≠
          pvbsEdgeTripletCfg p' r' t' := fun h => by
      have h3 := congrFun h ⟨3, by omega⟩; simp [pvbsEdgeTripletCfg] at h3
    simp [Ψ, pvbsMultiLeftEdgeTriplet, EuclideanSpace.single, (hne _ _ _).symm]
  have hda : ‖q a‖ ^ 2 + 1 ≠ 0 := by positivity
  have hdb : ‖q b‖ ^ 2 + 1 ≠ 0 := by positivity
  have hca : ((‖q a‖ : ℂ) ^ 2 + 1) ≠ 0 := by exact_mod_cast hda
  have hcb : ((‖q b‖ : ℂ) ^ 2 + 1) ≠ 0 := by exact_mod_cast hdb
  have hsum : ⟪Ψ, toEuclideanLin ((Hopen q η N).term ⟨2, by omega⟩) Ψ⟫_ℂ =
      (((5 * (‖q a‖ ^ 2 / (1 + ‖q a‖ ^ 2)) + ‖q b‖ ^ 2 / (1 + ‖q b‖ ^ 2) : ℝ) : ℂ)) := by
    rw [inner_leftEdgeTriplet_eq]
    simp only [toEuclideanLin_pvbsMultiOpenInteraction_term_apply q hη (by omega : 2 ≤ N),
      hoff, Ψ, hΨ1, hΨ2, hΨ3]
    change 2 * pvbsLocalStep q η a.succ 0 2 0 + star u * pvbsLocalStep q η a.succ 0 u 0 +
        u * pvbsLocalStep q η b.succ 0 (star u) 0 = _
    simp only [pvbsLocalStep, Fin.succ_ne_zero, ↓reduceIte, pvbsMultiExtParam, Fin.cases_succ,
      Fin.cases_zero, norm_one, one_pow, hda, hdb, mul_zero, sub_zero]
    rw [mul_div_assoc' (star u), mul_left_comm (star u), hu2, mul_one,
      mul_div_assoc' u, mul_left_comm u, hu2', mul_one]
    push_cast; field_simp [hca, hcb]; ring
  rw [hsum, Complex.ofReal_re]

private theorem inner_leftEdgeTriplet_bond_ge_three (hη : IsPVBSExchangePhase η) {N : ℕ}
    (hN : 3 ≤ N) (a b : Fin n) (k : Fin (N + 1 - 2)) (hk : 3 ≤ k.val) :
    let Ψ := pvbsMultiLeftEdgeTriplet q η N hN a b
    ⟪Ψ, toEuclideanLin ((Hopen q η N).term k) Ψ⟫_ℂ = 0 := by
  intro Ψ
  have h0 (p r t : Fin n) (x : Fin N) (hx : 3 ≤ x.val) :
      pvbsEdgeTripletCfg (N := N) p r t x = 0 := by
    simp [pvbsEdgeTripletCfg, show x.val ≠ 0 by omega, show x.val ≠ 1 by omega,
      show x.val ≠ 2 by omega]
  have hterm (p r t : Fin n) :
      toEuclideanLin ((Hopen q η N).term k) Ψ (pvbsEdgeTripletCfg p r t) = 0 := by
    have hk1 : k.val + 1 < N := by have := k.isLt; omega
    rw [toEuclideanLin_pvbsMultiOpenInteraction_term_apply q hη (by omega : 2 ≤ N),
      h0 p r t ⟨k.val, by omega⟩ hk, h0 p r t ⟨k.val + 1, hk1⟩ (by dsimp; omega)]
    simp [pvbsLocalStep]
  rw [inner_leftEdgeTriplet_eq, hterm, hterm, hterm]; ring

/-- Exact Rayleigh energy of `pvbsMultiLeftEdgeTriplet` on `N = 3` sites:
`Re ⟨Ψ_left, H^{open}_3 Ψ_left⟩ = 7 - 8 ‖q a‖ ‖q b‖ / (‖q a‖² + ‖q b‖²)`. -/
theorem re_inner_pvbsMultiOpen_leftEdgeTriplet_three (hη : IsPVBSExchangePhase η) {a b : Fin n}
    (hab : a ≠ b) (hqa : q a ≠ 0) (hqb : q b ≠ 0) :
    let Ψ := pvbsMultiLeftEdgeTriplet q η 3 le_rfl a b
    (⟪Ψ, toEuclideanLin (Hopen q η 3).hamiltonian Ψ⟫_ℂ).re =
      7 - 8 * ‖q a‖ * ‖q b‖ / (‖q a‖ ^ 2 + ‖q b‖ ^ 2) := by
  intro Ψ
  rw [Interaction.hamiltonian, map_sum, LinearMap.sum_apply, inner_sum,
    show (∑ k : Fin (3 + 1 - 2), ⟪Ψ, toEuclideanLin ((Hopen q η 3).term k) Ψ⟫_ℂ) =
      ⟪Ψ, toEuclideanLin ((Hopen q η 3).term ⟨0, by omega⟩) Ψ⟫_ℂ +
        ⟪Ψ, toEuclideanLin ((Hopen q η 3).term ⟨1, by omega⟩) Ψ⟫_ℂ by
      rw [Fin.sum_univ_two]; rfl]
  exact inner_leftEdgeTriplet_bond_zero_add_one hη le_rfl hab hqa hqb

/-- Exact Rayleigh quotient of `pvbsMultiLeftEdgeTriplet` on every chain of length `N ≥ 4`. -/
theorem re_inner_pvbsMultiOpen_leftEdgeTriplet_of_four_le (hη : IsPVBSExchangePhase η) {N : ℕ}
    (hN : 4 ≤ N) {a b : Fin n} (hab : a ≠ b) (hqa : q a ≠ 0) (hqb : q b ≠ 0) :
    let Ψ := pvbsMultiLeftEdgeTriplet q η N (by omega) a b
    (⟪Ψ, toEuclideanLin (Hopen q η N).hamiltonian Ψ⟫_ℂ).re =
      (7 / 6 - 4 * ‖q a‖ * ‖q b‖ / (3 * (‖q a‖ ^ 2 + ‖q b‖ ^ 2)) +
        5 / 6 * (‖q a‖ ^ 2 / (1 + ‖q a‖ ^ 2)) +
        1 / 6 * (‖q b‖ ^ 2 / (1 + ‖q b‖ ^ 2))) * ‖Ψ‖ ^ 2 := by
  intro Ψ
  let k0 : Fin (N + 1 - 2) := ⟨0, by omega⟩; let k1 : Fin (N + 1 - 2) := ⟨1, by omega⟩
  let k2 : Fin (N + 1 - 2) := ⟨2, by omega⟩
  have hsum : (∑ k : Fin (N + 1 - 2), ⟪Ψ, toEuclideanLin ((Hopen q η N).term k) Ψ⟫_ℂ) =
      (⟪Ψ, toEuclideanLin ((Hopen q η N).term k0) Ψ⟫_ℂ +
        ⟪Ψ, toEuclideanLin ((Hopen q η N).term k1) Ψ⟫_ℂ) +
        ⟪Ψ, toEuclideanLin ((Hopen q η N).term k2) Ψ⟫_ℂ := by
    rw [← Finset.sum_subset (Finset.subset_univ ({k0, k1, k2} : Finset _)) (fun k _ hk => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      exact inner_leftEdgeTriplet_bond_ge_three hη (by omega) a b k (by
        have : k.val ≠ 0 := fun h => hk.1 (Fin.ext h)
        have : k.val ≠ 1 := fun h => hk.2.1 (Fin.ext h)
        have : k.val ≠ 2 := fun h => hk.2.2 (Fin.ext h); omega))]
    rw [Finset.sum_insert (by simp [k0, k1, k2, Fin.ext_iff]),
      Finset.sum_insert (by simp [k1, k2, Fin.ext_iff]), Finset.sum_singleton]; ring
  have hd : ‖q a‖ ^ 2 + ‖q b‖ ^ 2 ≠ 0 := by have := norm_pos_iff.mpr hqa; positivity
  rw [Interaction.hamiltonian, map_sum, LinearMap.sum_apply, inner_sum, hsum, Complex.add_re,
    inner_leftEdgeTriplet_bond_zero_add_one hη (by omega) hab hqa hqb,
    inner_leftEdgeTriplet_bond_two hη hN hab hqa hqb,
    norm_sq_pvbsMultiLeftEdgeTriplet hη (by omega) hab hqa hqb]
  field_simp [hd]; ring

/-- Unified `∀ N ≥ 3` Rayleigh quotient upper bound for `pvbsMultiLeftEdgeTriplet`. -/
theorem re_inner_pvbsMultiOpen_leftEdgeTriplet_le (hη : IsPVBSExchangePhase η) {N : ℕ}
    (hN : 3 ≤ N) {a b : Fin n} (hab : a ≠ b) (hqa : q a ≠ 0) (hqb : q b ≠ 0) :
    let Ψ := pvbsMultiLeftEdgeTriplet q η N hN a b
    (⟪Ψ, toEuclideanLin (Hopen q η N).hamiltonian Ψ⟫_ℂ).re ≤
      (7 / 6 - 4 * ‖q a‖ * ‖q b‖ / (3 * (‖q a‖ ^ 2 + ‖q b‖ ^ 2)) +
        5 / 6 * (‖q a‖ ^ 2 / (1 + ‖q a‖ ^ 2)) +
        1 / 6 * (‖q b‖ ^ 2 / (1 + ‖q b‖ ^ 2))) * ‖Ψ‖ ^ 2 := by
  by_cases h4 : 4 ≤ N
  · exact le_of_eq (re_inner_pvbsMultiOpen_leftEdgeTriplet_of_four_le hη h4 hab hqa hqb)
  · have hN3 : N = 3 := by omega
    subst hN3; dsimp only
    rw [re_inner_pvbsMultiOpen_leftEdgeTriplet_three hη hab hqa hqb,
      norm_sq_pvbsMultiLeftEdgeTriplet hη le_rfl hab hqa hqb]
    have hd : ‖q a‖ ^ 2 + ‖q b‖ ^ 2 ≠ 0 := by have := norm_pos_iff.mpr hqa; positivity
    have heq : (7 / 6 - 4 * ‖q a‖ * ‖q b‖ / (3 * (‖q a‖ ^ 2 + ‖q b‖ ^ 2))) * 6 =
        7 - 8 * ‖q a‖ * ‖q b‖ / (‖q a‖ ^ 2 + ‖q b‖ ^ 2) := by field_simp [hd]; ring
    linarith only [heq, show 0 ≤ ‖q a‖ ^ 2 / (1 + ‖q a‖ ^ 2) by positivity,
      show 0 ≤ ‖q b‖ ^ 2 / (1 + ‖q b‖ ^ 2) by positivity]

/-- Equal-modulus (`‖q a‖ = ‖q b‖ = r > 0`) left-edge Rayleigh bound `≤ (1/2 + r²/(1+r²)) ‖Ψ‖²`. -/
theorem re_inner_pvbsMultiOpen_leftEdgeTriplet_le_of_norm_eq (hη : IsPVBSExchangePhase η) {N : ℕ}
    (hN : 3 ≤ N) {a b : Fin n} (hab : a ≠ b) {r : ℝ} (hr : 0 < r) (ha : ‖q a‖ = r)
    (hb : ‖q b‖ = r) :
    let Ψ := pvbsMultiLeftEdgeTriplet q η N hN a b
    (⟪Ψ, toEuclideanLin (Hopen q η N).hamiltonian Ψ⟫_ℂ).re ≤
      (1 / 2 + r ^ 2 / (1 + r ^ 2)) * ‖Ψ‖ ^ 2 := by
  have hle := re_inner_pvbsMultiOpen_leftEdgeTriplet_le hη hN hab
    (norm_pos_iff.mp (ha ▸ hr)) (norm_pos_iff.mp (hb ▸ hr))
  rw [ha, hb] at hle; have hr2 : r ^ 2 + r ^ 2 ≠ 0 := by positivity
  simpa only [show 7 / 6 - 4 * r * r / (3 * (r ^ 2 + r ^ 2)) + 5 / 6 * (r ^ 2 / (1 + r ^ 2)) +
      1 / 6 * (r ^ 2 / (1 + r ^ 2)) = 1 / 2 + r ^ 2 / (1 + r ^ 2) by field_simp [hr2]; ring]
    using hle

private theorem inner_rightEdgeTriplet_eq_left_inv (hη : IsPVBSExchangePhase η) {N : ℕ}
    (hN : 3 ≤ N) {a b : Fin n} (hqa : q a ≠ 0) (hqb : q b ≠ 0) :
    ⟪pvbsMultiRightEdgeTriplet q η N hN a b,
        toEuclideanLin (Hopen q η N).hamiltonian (pvbsMultiRightEdgeTriplet q η N hN a b)⟫_ℂ =
      ⟪pvbsMultiLeftEdgeTriplet (fun i => (q i)⁻¹) (fun i j => η j i) N hN a b,
        toEuclideanLin (Hopen (fun i => (q i)⁻¹) (fun i j => η j i) N).hamiltonian
          (pvbsMultiLeftEdgeTriplet (fun i => (q i)⁻¹) (fun i j => η j i) N hN a b)⟫_ℂ := by
  refine inner_pvbsMultiOpen_siteReverse_eq hη _ fun σ hσ x => ?_
  have hcfg (p r t : Fin n) (hp : q p ≠ 0) (hr : q r ≠ 0) (ht : q t ≠ 0) :
      extP q (pvbsEdgeTripletCfg (N := N) p r t x) ≠ 0 := by
    dsimp only [pvbsEdgeTripletCfg]; split_ifs <;> simp [pvbsMultiExtParam, hp, hr, ht]
  by_cases h1 : σ = pvbsEdgeTripletCfg a b a
  · exact h1 ▸ hcfg a b a hqa hqb hqa
  · by_cases h2 : σ = pvbsEdgeTripletCfg b a a
    · exact h2 ▸ hcfg b a a hqb hqa hqa
    · by_cases h3 : σ = pvbsEdgeTripletCfg a a b
      · exact h3 ▸ hcfg a a b hqa hqa hqb
      · exfalso; exact hσ (by simp [pvbsMultiLeftEdgeTriplet, EuclideanSpace.single,
          Ne.symm h1, Ne.symm h2, Ne.symm h3])

private theorem triplet_coeff_inv_eq {ra rb : ℝ} (ha : ra ≠ 0) (hb : rb ≠ 0) :
    7 / 6 - 4 * ra⁻¹ * rb⁻¹ / (3 * (ra⁻¹ ^ 2 + rb⁻¹ ^ 2)) +
        5 / 6 * (ra⁻¹ ^ 2 / (1 + ra⁻¹ ^ 2)) + 1 / 6 * (rb⁻¹ ^ 2 / (1 + rb⁻¹ ^ 2)) =
      7 / 6 - 4 * ra * rb / (3 * (ra ^ 2 + rb ^ 2)) +
        5 / 6 * (1 / (1 + ra ^ 2)) + 1 / 6 * (1 / (1 + rb ^ 2)) := by
  have h1 : ra ^ 2 + rb ^ 2 ≠ 0 := by positivity
  have h2 : 1 + ra ^ 2 ≠ 0 := by positivity
  have h3 : 1 + rb ^ 2 ≠ 0 := by positivity
  field_simp [ha, hb, h1, h2, h3]; ring

/-- Exact Rayleigh quotient of `pvbsMultiRightEdgeTriplet` on every chain of length `N ≥ 4`. -/
theorem re_inner_pvbsMultiOpen_rightEdgeTriplet_of_four_le (hη : IsPVBSExchangePhase η) {N : ℕ}
    (hN : 4 ≤ N) {a b : Fin n} (hab : a ≠ b) (hqa : q a ≠ 0) (hqb : q b ≠ 0) :
    let Ψ := pvbsMultiRightEdgeTriplet q η N (by omega) a b
    (⟪Ψ, toEuclideanLin (Hopen q η N).hamiltonian Ψ⟫_ℂ).re =
      (7 / 6 - 4 * ‖q a‖ * ‖q b‖ / (3 * (‖q a‖ ^ 2 + ‖q b‖ ^ 2)) +
        5 / 6 * (1 / (1 + ‖q a‖ ^ 2)) + 1 / 6 * (1 / (1 + ‖q b‖ ^ 2))) * ‖Ψ‖ ^ 2 := by
  intro Ψ
  rw [inner_rightEdgeTriplet_eq_left_inv hη (by omega) hqa hqb,
    show ‖Ψ‖ ^ 2 = ‖pvbsMultiLeftEdgeTriplet (fun i => (q i)⁻¹) (fun i j => η j i) N
      (by omega) a b‖ ^ 2 by simp [Ψ, pvbsMultiRightEdgeTriplet],
    re_inner_pvbsMultiOpen_leftEdgeTriplet_of_four_le (isPVBSExchangePhase_transpose hη) hN hab
      (inv_ne_zero hqa) (inv_ne_zero hqb)]
  simp only [norm_inv]
  rw [triplet_coeff_inv_eq (norm_ne_zero_iff.mpr hqa) (norm_ne_zero_iff.mpr hqb)]

/-- Unified `∀ N ≥ 3` Rayleigh quotient upper bound for `pvbsMultiRightEdgeTriplet`. -/
theorem re_inner_pvbsMultiOpen_rightEdgeTriplet_le (hη : IsPVBSExchangePhase η) {N : ℕ}
    (hN : 3 ≤ N) {a b : Fin n} (hab : a ≠ b) (hqa : q a ≠ 0) (hqb : q b ≠ 0) :
    let Ψ := pvbsMultiRightEdgeTriplet q η N hN a b
    (⟪Ψ, toEuclideanLin (Hopen q η N).hamiltonian Ψ⟫_ℂ).re ≤
      (7 / 6 - 4 * ‖q a‖ * ‖q b‖ / (3 * (‖q a‖ ^ 2 + ‖q b‖ ^ 2)) +
        5 / 6 * (1 / (1 + ‖q a‖ ^ 2)) + 1 / 6 * (1 / (1 + ‖q b‖ ^ 2))) * ‖Ψ‖ ^ 2 := by
  intro Ψ
  rw [inner_rightEdgeTriplet_eq_left_inv hη hN hqa hqb,
    show ‖Ψ‖ ^ 2 = ‖pvbsMultiLeftEdgeTriplet (fun i => (q i)⁻¹) (fun i j => η j i) N hN a b‖ ^ 2
      by simp [Ψ, pvbsMultiRightEdgeTriplet]]
  refine (re_inner_pvbsMultiOpen_leftEdgeTriplet_le (isPVBSExchangePhase_transpose hη) hN hab
    (inv_ne_zero hqa) (inv_ne_zero hqb)).trans_eq ?_
  simp only [norm_inv]
  rw [triplet_coeff_inv_eq (norm_ne_zero_iff.mpr hqa) (norm_ne_zero_iff.mpr hqb)]

/-- Equal-modulus (`‖q a‖ = ‖q b‖ = r > 0`) right-edge Rayleigh bound
`≤ (1/2 + 1/(1+r²)) ‖Ψ‖²`. -/
theorem re_inner_pvbsMultiOpen_rightEdgeTriplet_le_of_norm_eq (hη : IsPVBSExchangePhase η) {N : ℕ}
    (hN : 3 ≤ N) {a b : Fin n} (hab : a ≠ b) {r : ℝ} (hr : 0 < r) (ha : ‖q a‖ = r)
    (hb : ‖q b‖ = r) :
    let Ψ := pvbsMultiRightEdgeTriplet q η N hN a b
    (⟪Ψ, toEuclideanLin (Hopen q η N).hamiltonian Ψ⟫_ℂ).re ≤
      (1 / 2 + 1 / (1 + r ^ 2)) * ‖Ψ‖ ^ 2 := by
  have hle := re_inner_pvbsMultiOpen_rightEdgeTriplet_le hη hN hab
    (norm_pos_iff.mp (ha ▸ hr)) (norm_pos_iff.mp (hb ▸ hr))
  rw [ha, hb] at hle; have hr2 : r ^ 2 + r ^ 2 ≠ 0 := by positivity
  simpa only [show 7 / 6 - 4 * r * r / (3 * (r ^ 2 + r ^ 2)) + 5 / 6 * (1 / (1 + r ^ 2)) +
      1 / 6 * (1 / (1 + r ^ 2)) = 1 / 2 + 1 / (1 + r ^ 2) by field_simp [hr2]; ring]
    using hle

/-! ### Section 3: Refutation of the Bachmann--Nachtergaele conjectured open-chain gap -/

/-- Open-set unequal-modulus left-edge gap upper bound for all `N ≥ 3`. -/
theorem not_isGapped_pvbsMultiOpen_of_leftEdgeTriplet_lt (hη : IsPVBSExchangePhase η) {N : ℕ}
    (hN : 3 ≤ N) {a b : Fin n} (hab : a ≠ b) (hqa : q a ≠ 0) (hqb : q b ≠ 0) {γ : ℝ}
    (hγ : 7 / 6 - 4 * ‖q a‖ * ‖q b‖ / (3 * (‖q a‖ ^ 2 + ‖q b‖ ^ 2)) +
      5 / 6 * (‖q a‖ ^ 2 / (1 + ‖q a‖ ^ 2)) + 1 / 6 * (‖q b‖ ^ 2 / (1 + ‖q b‖ ^ 2)) < γ) :
    ¬ ManyBody.IsGapped (Hopen q η N).hamiltonian 0 γ :=
  not_isGapped_pvbsMultiOpen_of_rayleigh_lt (pvbsMultiLeftEdgeTriplet_mem_orthogonal_ker hη hN a b)
    ((re_inner_pvbsMultiOpen_leftEdgeTriplet_le hη hN hab hqa hqb).trans_lt
      (mul_lt_mul_of_pos_right hγ
        (by rw [norm_sq_pvbsMultiLeftEdgeTriplet hη hN hab hqa hqb]; norm_num)))

/-- Open-set unequal-modulus right-edge gap upper bound for all `N ≥ 3`. -/
theorem not_isGapped_pvbsMultiOpen_of_rightEdgeTriplet_lt (hη : IsPVBSExchangePhase η) {N : ℕ}
    (hN : 3 ≤ N) {a b : Fin n} (hab : a ≠ b) (hqa : q a ≠ 0) (hqb : q b ≠ 0) {γ : ℝ}
    (hγ : 7 / 6 - 4 * ‖q a‖ * ‖q b‖ / (3 * (‖q a‖ ^ 2 + ‖q b‖ ^ 2)) +
      5 / 6 * (1 / (1 + ‖q a‖ ^ 2)) + 1 / 6 * (1 / (1 + ‖q b‖ ^ 2)) < γ) :
    ¬ ManyBody.IsGapped (Hopen q η N).hamiltonian 0 γ :=
  not_isGapped_pvbsMultiOpen_of_rayleigh_lt (pvbsMultiRightEdgeTriplet_mem_orthogonal_ker hη hN a b)
    ((re_inner_pvbsMultiOpen_rightEdgeTriplet_le hη hN hab hqa hqb).trans_lt
      (mul_lt_mul_of_pos_right hγ
        (by rw [norm_sq_pvbsMultiRightEdgeTriplet hη hN hab hqa hqb]; norm_num)))

/-- Equal-modulus left-edge gap upper bound: `1/2 + r²/(1+r²) < γ` refutes gap `γ` (`N ≥ 3`). -/
theorem not_isGapped_pvbsMultiOpen_of_norm_eq_left (hη : IsPVBSExchangePhase η) {N : ℕ}
    (hN : 3 ≤ N) {a b : Fin n} (hab : a ≠ b) {r γ : ℝ} (hr : 0 < r) (ha : ‖q a‖ = r)
    (hb : ‖q b‖ = r) (hγ : 1 / 2 + r ^ 2 / (1 + r ^ 2) < γ) :
    ¬ ManyBody.IsGapped (Hopen q η N).hamiltonian 0 γ :=
  not_isGapped_pvbsMultiOpen_of_rayleigh_lt (pvbsMultiLeftEdgeTriplet_mem_orthogonal_ker hη hN a b)
    ((re_inner_pvbsMultiOpen_leftEdgeTriplet_le_of_norm_eq hη hN hab hr ha hb).trans_lt
      (mul_lt_mul_of_pos_right hγ (by
        rw [norm_sq_pvbsMultiLeftEdgeTriplet hη hN hab
          (norm_pos_iff.mp (ha ▸ hr)) (norm_pos_iff.mp (hb ▸ hr))]; norm_num)))

/-- Equal-modulus right-edge gap upper bound: `1/2 + 1/(1+r²) < γ` refutes gap `γ` (`N ≥ 3`). -/
theorem not_isGapped_pvbsMultiOpen_of_norm_eq_right (hη : IsPVBSExchangePhase η) {N : ℕ}
    (hN : 3 ≤ N) {a b : Fin n} (hab : a ≠ b) {r γ : ℝ} (hr : 0 < r) (ha : ‖q a‖ = r)
    (hb : ‖q b‖ = r) (hγ : 1 / 2 + 1 / (1 + r ^ 2) < γ) :
    ¬ ManyBody.IsGapped (Hopen q η N).hamiltonian 0 γ :=
  not_isGapped_pvbsMultiOpen_of_rayleigh_lt (pvbsMultiRightEdgeTriplet_mem_orthogonal_ker hη hN a b)
    ((re_inner_pvbsMultiOpen_rightEdgeTriplet_le_of_norm_eq hη hN hab hr ha hb).trans_lt
      (mul_lt_mul_of_pos_right hγ (by
        rw [norm_sq_pvbsMultiRightEdgeTriplet hη hN hab
          (norm_pos_iff.mp (ha ▸ hr)) (norm_pos_iff.mp (hb ▸ hr))]; norm_num)))

/-- **Left-edge refutation of the Bachmann--Nachtergaele conjectured open-chain gap**
(`arXiv:1112.4097`, Section II, following eq. (8)): for `n ≥ 2`, admissible `η`, uniform modulus
`0 < r < √5 - 2`, and `N ≥ 3`, `¬ IsGapped (H^{open}_{q, η, N}) 0 ((1 - r)² / (1 + r²))`. -/
theorem not_isGapped_pvbsMultiOpen_conjectured_left (hn : 2 ≤ n) (hη : IsPVBSExchangePhase η)
    {r : ℝ} (hr0 : 0 < r) (hr : r < Real.sqrt 5 - 2) (hq : ∀ i, ‖q i‖ = r) {N : ℕ} (hN : 3 ≤ N) :
    ¬ ManyBody.IsGapped (Hopen q η N).hamiltonian 0 ((1 - r) ^ 2 / (1 + r ^ 2)) := by
  refine not_isGapped_pvbsMultiOpen_of_norm_eq_left hη hN (a := ⟨0, by omega⟩) (b := ⟨1, by omega⟩)
    (Fin.ne_of_val_ne (by norm_num)) hr0 (hq _) (hq _) ?_
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hden : 0 < 1 + r ^ 2 := by positivity
  rw [show (1 : ℝ) / 2 + r ^ 2 / (1 + r ^ 2) = (1 + 3 * r ^ 2) / (2 * (1 + r ^ 2)) by
      field_simp [hden.ne']; ring,
    show (1 - r) ^ 2 / (1 + r ^ 2) = (2 * (1 - r) ^ 2) / (2 * (1 + r ^ 2)) by field_simp [hden.ne'],
    div_lt_div_iff_of_pos_right (by positivity)]
  have h : (r + 2) ^ 2 < Real.sqrt 5 ^ 2 :=
    pow_lt_pow_left₀ (by linarith only [hr]) (by linarith only [hr0]) two_ne_zero
  linarith only [h, hsq5]

/-- **Right-edge refutation of the Bachmann--Nachtergaele conjectured open-chain gap**
(`arXiv:1112.4097`, Section II, following eq. (8)): for `n ≥ 2`, admissible `η`, uniform modulus
`√5 + 2 < r`, and `N ≥ 3`, `¬ IsGapped (H^{open}_{q, η, N}) 0 ((1 - r)² / (1 + r²))`. -/
theorem not_isGapped_pvbsMultiOpen_conjectured_right (hn : 2 ≤ n) (hη : IsPVBSExchangePhase η)
    {r : ℝ} (hr : Real.sqrt 5 + 2 < r) (hq : ∀ i, ‖q i‖ = r) {N : ℕ} (hN : 3 ≤ N) :
    ¬ ManyBody.IsGapped (Hopen q η N).hamiltonian 0 ((1 - r) ^ 2 / (1 + r ^ 2)) := by
  have hr0 : 0 < r := by linarith [Real.sqrt_nonneg 5]
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hr_inv : r⁻¹ < Real.sqrt 5 - 2 := by
    rw [inv_lt_comm₀ hr0 (sub_pos.mpr ((Real.lt_sqrt (by norm_num)).mpr (by norm_num)))]
    exact hr.trans_eq' (eq_inv_of_mul_eq_one_left (by linear_combination hsq5))
  have hgap_eq : (1 - r) ^ 2 / (1 + r ^ 2) = (1 - r⁻¹) ^ 2 / (1 + r⁻¹ ^ 2) := by
    have h1 : 1 + r ^ 2 ≠ 0 := by positivity
    field_simp [hr0.ne', h1]; ring
  rw [isGapped_pvbsMultiOpen_inv_iff (fun i => norm_pos_iff.mp (hq i ▸ hr0)) hη N, hgap_eq]
  exact not_isGapped_pvbsMultiOpen_conjectured_left hn (isPVBSExchangePhase_transpose hη)
    (inv_pos.mpr hr0) hr_inv (fun i => by simp [hq i]) hN

end EdgeTriplet
end MPSTensor
