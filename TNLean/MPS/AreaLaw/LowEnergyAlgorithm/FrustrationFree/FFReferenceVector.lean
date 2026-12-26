/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.Subspace.ViableSubspace
public import QICLean.ManyBody.Hamiltonian.Models
public import TNLean.MPS.Tensor.VaryingBond.OpenMPS
import Mathlib.Analysis.Complex.ExponentialBounds
import TNLean.MPS.AreaLaw.ChebyshevAGSP.FrustrationFree.FrustrationFreeMPSApproximation
import TNLean.MPS.Tensor.OpenMPS.OpenMPSCutRank

/-!
# A matrix product approximation of the frustration-free ground vector of explicit bond

The area law for frustration-free chains supplies a matrix product state within the squared error
`ε` of the unique ground vector, of bond `exp (Õ (log^{2/3} (L / ε)))` at fixed gap and local
dimension. This module names the bond as an explicit function of the parameters, and shows that it
is subpolynomial in `L` as long as `log (1 / ε) ≤ C (log (L + 2)) ^ a` with `a < 3 / 2`.

## Main definitions

* `TNLean.MPS.AreaLaw.ALVV.ffReferenceLogBound`, `ffReferenceBond`: the bond.

## Main results

* `TNLean.MPS.AreaLaw.ALVV.exists_ff_isOpenMPS_reference_subspace`: the approximation.
* `TNLean.MPS.AreaLaw.ALVV.ffReferenceBond_le_rpow_of_log_le`: the bond is subpolynomial.

Source: AKLV, arXiv:1301.1162v1, Section 5 (lines 851–870), as used in ALVV, arXiv:1602.08828v2,
Theorem `t:unique` (lines 1829–1855). The logarithm of the bond keeps a factor that the source
omits; see `docs/paper-gaps/aklv13_frustration_free_mps_rate.tex`.
-/

@[expose] public section

open Matrix
open scoped InnerProductSpace MatrixOrder ComplexOrder

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw

/-- Logarithm of the bond of the reference vector: `K (u³ / g + (z² / g)^{1/3} (u + log (z + 1)))`
with `g = min γ 1`, `u = 1 + log q + log (1 / g)` and `z = log (2048 (L + 1) / ε)`. AKLV,
arXiv:1301.1162v1, Section 5, lines 851–870. -/
noncomputable def ffReferenceLogBound (K : ℝ) (L q : ℕ) (γ ε : ℝ) : ℝ :=
  let g := min γ 1
  let u := 1 + Real.log (q : ℝ) + Real.log (1 / g)
  let z := Real.log (2048 * ((L : ℝ) + 1) / ε)
  K * (u ^ 3 / g + (z ^ 2 / g) ^ ((1 : ℝ) / 3) * (u + Real.log (z + 1)))

/-- Bond of the reference vector. -/
noncomputable def ffReferenceBond (K : ℝ) (L q : ℕ) (γ ε : ℝ) : ℕ :=
  ⌊Real.exp (ffReferenceLogBound K L q γ ε)⌋₊

/-- **A frustration-free ground vector has a matrix product approximation of bond
`ffReferenceBond`.** The constant `K` is universal. AKLV, arXiv:1301.1162v1, Section 5,
lines 851–870. -/
theorem exists_ff_isOpenMPS_reference_subspace :
    ∃ K : ℝ, 0 < K ∧ ∀ (L q : ℕ), 2 ≤ q →
      ∀ (Φ : ManyBody.BondInteraction L q), (∀ i, 0 ≤ Φ.term i) → (∀ i, Φ.term i ≤ 1) →
      ∀ γ : ℝ, 0 < γ → ∀ Γ : EuclideanSpace ℂ (Fin L → Fin q), ‖Γ‖ = 1 →
        Φ.hamiltonian *ᵥ Γ.ofLp = 0 →
        (∀ x : EuclideanSpace ℂ (Fin L → Fin q), Φ.hamiltonian *ᵥ x.ofLp = 0 → x ∈ ℂ ∙ Γ) →
        (∀ z ∈ spectrum ℝ Φ.hamiltonian, z = 0 ∨ γ ≤ z) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        1 ≤ ffReferenceBond K L q γ ε ∧
        ∃ U : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q)),
          Submodule.IsCloseTo ε U (ℂ ∙ Γ) ∧
          ∀ y ∈ U, IsOpenMPS L q (ffReferenceBond K L q γ ε) (fun x ↦ y x) := by
  obtain ⟨K, hK, happrox⟩ :=
    exists_aklv_frustrationFree_sequential_mps_approximation_of_le_one
  refine ⟨K, hK, fun L q hq Φ h0 h1 γ hγ Γ hΓ1 hΓ huniq hgap ε hε hε1 ↦ ?_⟩
  set g := min γ 1
  have hg : 0 < g := lt_min hγ zero_lt_one
  have hg1 : g ≤ 1 := min_le_right _ _
  have hH : Φ.hamiltonian.IsHermitian :=
    (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
  have hground : ManyBody.groundSpace Φ.hamiltonian 0 = ℂ ∙ Γ := by
    refine le_antisymm (fun x hx ↦ huniq x ?_) ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
    · simpa using ManyBody.mem_groundSpace_iff_mulVec.mp hx
    · exact ManyBody.mem_groundSpace_iff_mulVec.mpr (by simpa using hΓ)
  have hgapped : ManyBody.IsGapped Φ.hamiltonian 0 g := by
    refine (ManyBody.isGapped_iff_eigenvalues hH).mpr ⟨?_, fun k ↦ ?_⟩
    · rw [hground, Ne, Submodule.span_singleton_eq_bot]
      rintro rfl; simp at hΓ1
    · rcases hgap _ (hH.eigenvalues_mem_spectrum_real k) with h | h
      · exact Or.inl h
      · exact Or.inr (by rw [zero_add]; exact (min_le_left _ _).trans h)
  have hpsd := ((ManyBody.isGapped_and_groundSpace_eq_span_iff hg Γ).mpr
    ⟨hH, hΓ1, hgapped, hground⟩).2.2
  rw [Complex.ofReal_zero, zero_smul, sub_zero] at hpsd
  have hzero : Γ ∈ Φ.zeroSpace :=
    (ManyBody.Interaction.mem_zeroSpace_iff_hamiltonian_mulVec_eq_zero
      fun j ↦ Matrix.nonneg_iff_posSemidef.mp (h0 j)).mpr hΓ
  obtain ⟨D, hD, -, -, hMPS, hdist⟩ := happrox L q Φ g Γ hq h0 h1 hΓ1 hzero hpsd hg hg1 √ε
    (Real.sqrt_pos.mpr hε) (Real.sqrt_le_one.mpr hε1)
  set y := aklvNormalizedSpectralTruncation Γ D
  have hz : aklvAccuracyLog (√ε ^ 2 / (16 * ((L : ℝ) + 1))) =
      Real.log (2048 * ((L : ℝ) + 1) / ε) := by
    rw [aklvAccuracyLog, Real.sq_sqrt hε.le]
    congr 1
    field_simp
    norm_num
  rw [hz] at hD
  have hDle : D ≤ ffReferenceBond K L q γ ε := by
    refine Nat.le_floor ?_
    rcases Nat.eq_zero_or_pos D with h | h
    · rw [h, Nat.cast_zero]; exact (Real.exp_pos _).le
    · rw [← Real.log_le_iff_le_exp (by exact_mod_cast h)]
      exact hD
  have hlog0 : 0 ≤ ffReferenceLogBound K L q γ ε := by
    have h2 : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
    have h3 : 0 ≤ Real.log (1 / g) := Real.log_nonneg ((one_le_div hg).mpr hg1)
    have h4 : 0 ≤ Real.log (2048 * ((L : ℝ) + 1) / ε) := Real.log_nonneg
      ((one_le_div hε).mpr (by linarith only [hε1, Nat.cast_nonneg (α := ℝ) L]))
    have h5 : 0 ≤ Real.log (Real.log (2048 * ((L : ℝ) + 1) / ε) + 1) :=
      Real.log_nonneg (by linarith only [h4])
    change 0 ≤ K * ((1 + Real.log (q : ℝ) + Real.log (1 / g)) ^ 3 / g +
      (Real.log (2048 * ((L : ℝ) + 1) / ε) ^ 2 / g) ^ ((1 : ℝ) / 3) *
        (1 + Real.log (q : ℝ) + Real.log (1 / g) +
          Real.log (Real.log (2048 * ((L : ℝ) + 1) / ε) + 1)))
    positivity
  refine ⟨Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_exp hlog0), ℂ ∙ y, ?_, ?_⟩
  · refine Submodule.isCloseTo_iff.mpr fun t ht ↦ ?_
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp ht
    have h2 : ‖(ℂ ∙ y)ᗮ.starProjection Γ‖ ≤ ‖Γ - y‖ := by
      have h3 : (ℂ ∙ y)ᗮ.starProjection Γ = (ℂ ∙ y)ᗮ.starProjection (Γ - y) := by
        have h : (ℂ ∙ y)ᗮ.starProjection y = 0 := by
          rw [Submodule.starProjection_orthogonal_val,
            Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_span_singleton_self y),
            sub_self]
        rw [map_sub, h, sub_zero]
      rw [h3]; exact Submodule.norm_starProjection_apply_le _ _
    have h4 := pow_le_pow_left₀ (norm_nonneg _) (h2.trans ((norm_sub_rev _ _).trans_le hdist)) 2
    rw [Real.sq_sqrt hε.le] at h4
    have h5 := Submodule.norm_sq_eq_add_norm_sq_starProjection Γ (ℂ ∙ y)
    rw [hΓ1, one_pow] at h5
    rw [map_smul, norm_smul, norm_smul, hΓ1, mul_one, mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith only [h4, h5]) (sq_nonneg _)
  · intro v hv
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
    exact (hMPS.smul a).mono hDle

/-- Young's inequality in the form `C x ^ β ≤ α x + C'` for `β < 1`. -/
private theorem exists_mul_rpow_le_add {C α β : ℝ} (hC : 0 ≤ C) (hα : 0 < α) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ x : ℝ, 0 ≤ x → C * x ^ β ≤ α * x + C' := by
  set y := (C / α ^ β) ^ (1 / (1 - β))
  have hαβ : 0 < α ^ β := Real.rpow_pos_of_pos hα β
  have hy : 0 ≤ y := by positivity
  have hyβ : y ^ (1 - β) = C / α ^ β := by
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith only [hβ1]),
      Real.rpow_one]
  refine ⟨y, hy, fun x hx ↦ ?_⟩
  have h := Real.geom_mean_le_arith_mean2_weighted hβ0 (by linarith only [hβ1] : 0 ≤ 1 - β)
    (mul_nonneg hα.le hx) hy (by ring)
  rw [hyβ, Real.mul_rpow hα.le hx] at h
  have h1 : α ^ β * x ^ β * (C / α ^ β) = C * x ^ β := by field_simp
  rw [h1] at h
  have h2 : β * (α * x) ≤ 1 * (α * x) :=
    mul_le_mul_of_nonneg_right hβ1.le (mul_nonneg hα.le hx)
  have h3 : (1 - β) * y ≤ 1 * y := mul_le_mul_of_nonneg_right (by linarith only [hβ0]) hy
  linarith only [h, h2, h3]

/-- `1 ≤ log (L + 2)` for `L ≥ 2`. -/
theorem one_le_log_add_two {L : ℕ} (hL : 2 ≤ L) : 1 ≤ Real.log ((L : ℝ) + 2) := by
  have h4 : (4 : ℝ) ≤ (L : ℝ) + 2 := by exact_mod_cast (show 4 ≤ L + 2 by omega)
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1)
    ((by linarith only [Real.exp_one_lt_d9] : Real.exp 1 ≤ 4).trans h4)

/-- **The reference bond is subpolynomial for quasi-polynomial accuracies.** If
`log (1 / ε) ≤ C_ε (log (L + 2)) ^ a` with `1 ≤ a < 3 / 2`, then the bond of the reference vector is
`O((L + 2) ^ α)` for every `α > 0`. Supporting ALVV, arXiv:1602.08828v2, Theorem `t:unique`,
lines 1829–1855. -/
theorem ffReferenceBond_le_rpow_of_log_le {K γ C_ε a α : ℝ} {q : ℕ} (hK : 0 < K)
    (hq : 1 ≤ q) (hγ : 0 < γ) (hCε : 0 ≤ C_ε) (ha1 : 1 ≤ a) (ha : a < 3 / 2) (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) (ε : ℝ), 2 ≤ L → 0 < ε → ε ≤ 1 →
      Real.log (1 / ε) ≤ C_ε * Real.log ((L : ℝ) + 2) ^ a →
      (ffReferenceBond K L q γ ε : ℝ) ≤ C * ((L : ℝ) + 2) ^ α := by
  set g := min γ 1
  have hg : 0 < g := lt_min hγ zero_lt_one
  have hlogg : 0 ≤ Real.log (1 / g) := Real.log_nonneg ((one_le_div hg).2 (min_le_right γ 1))
  have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  set u := 1 + Real.log (q : ℝ) + Real.log (1 / g)
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlogq, hlogg]
  have ha0 : 0 < a := by linarith only [ha1]
  -- an exponent `s` with `(2 / 3 + s) a < 1`
  set s := (1 / a - 2 / 3) / 2
  have hs : 0 < s := by
    have h : 2 / 3 < 1 / a := by rw [lt_div_iff₀ ha0]; linarith only [ha]
    dsimp only [s]; linarith only [h]
  set β := a * (2 / 3 + s)
  have hβ : β = 1 / 3 * a + 1 / 2 := by dsimp only [β, s]; field_simp; ring
  set M := K * (u ^ 3 / g + (1 / g) ^ (1 / 3 : ℝ) * (u + 1 + 1 / s))
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hlog2048 : 1 ≤ Real.log (2048 : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith only [Real.exp_one_lt_d9])
  set C_z := Real.log 2048 + 1 + C_ε
  have hCz : 0 ≤ C_z := by dsimp only [C_z]; linarith only [hlog2048, hCε]
  obtain ⟨C', _, hyoung⟩ := exists_mul_rpow_le_add (C := M * C_z ^ (2 / 3 + s)) (α := α) (β := β)
    (by positivity) hα (by rw [hβ]; linarith only [ha0]) (by rw [hβ]; linarith only [ha])
  refine ⟨Real.exp C', Real.exp_pos _, fun L ε hL hε hε1 hεlog ↦ ?_⟩
  set ℓ := Real.log ((L : ℝ) + 2)
  have hℓ : 1 ≤ ℓ := one_le_log_add_two hL
  have hℓa : 1 ≤ ℓ ^ a := Real.one_le_rpow hℓ ha0.le
  have hℓℓa : ℓ ≤ ℓ ^ a := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hℓ ha1
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  set z := Real.log (2048 * ((L : ℝ) + 1) / ε)
  have hzeq : z = Real.log 2048 + Real.log ((L : ℝ) + 1) + Real.log (1 / ε) := by
    dsimp only [z]
    rw [div_eq_mul_one_div, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity)]
  have hz1 : 1 ≤ z := by
    have h1 : 0 ≤ Real.log ((L : ℝ) + 1) := Real.log_nonneg (by linarith only [hL0])
    have h2 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε1)
    rw [hzeq]; linarith only [hlog2048, h1, h2]
  have hzC : z ≤ C_z * ℓ ^ a := by
    have h2 := Real.log_le_log (by positivity) (by linarith only : (L : ℝ) + 1 ≤ (L : ℝ) + 2)
    have h3 := mul_le_mul_of_nonneg_left hℓa (by linarith only [hlog2048] : 0 ≤ Real.log 2048)
    rw [hzeq]
    dsimp only [C_z]
    linarith only [h2, h3, hεlog, hℓℓa]
  have hz0 : 0 ≤ z := by linarith only [hz1]
  have hbound : ffReferenceLogBound K L q γ ε ≤ M * z ^ (2 / 3 + s) := by
    have hzs : 1 ≤ z ^ s := Real.one_le_rpow hz1 hs.le
    have h1 : u + Real.log (z + 1) ≤ (u + 1 + 1 / s) * z ^ s := by
      have h2 := Real.log_le_rpow_div hz0 hs
      have h3 : Real.log (z + 1) ≤ 1 + Real.log z := by
        calc Real.log (z + 1) ≤ Real.log (Real.exp 1 * z) := by
              refine Real.log_le_log (by positivity) ?_
              nlinarith only [hz1, Real.exp_one_gt_d9]
          _ = _ := by rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
      have h4 := mul_le_mul_of_nonneg_left hzs (by linarith only [hu] : 0 ≤ u + 1)
      rw [add_mul, one_div_mul_eq_div]
      linarith only [h2, h3, h4]
    have hroot : (z ^ 2 / g) ^ ((1 : ℝ) / 3) = (1 / g) ^ (1 / 3 : ℝ) * z ^ (2 / 3 : ℝ) := by
      rw [div_eq_mul_one_div, Real.mul_rpow (by positivity) (by positivity), mul_comm,
        ← Real.rpow_natCast z 2, ← Real.rpow_mul hz0]
      norm_num
    have hzt : 1 ≤ z ^ (2 / 3 + s) := Real.one_le_rpow hz1 (by positivity)
    change K * (u ^ 3 / g + (z ^ 2 / g) ^ ((1 : ℝ) / 3) * (u + Real.log (z + 1))) ≤ _
    calc _ ≤ K * (u ^ 3 / g * z ^ (2 / 3 + s) +
          (1 / g) ^ (1 / 3 : ℝ) * z ^ (2 / 3 : ℝ) * ((u + 1 + 1 / s) * z ^ s)) := by
          rw [hroot]
          have h5 : u ^ 3 / g ≤ u ^ 3 / g * z ^ (2 / 3 + s) :=
            le_mul_of_one_le_right (by positivity) hzt
          gcongr
      _ = _ := by
          rw [Real.rpow_add (by linarith only [hz1])]; dsimp only [M]; ring
  have hfinal : ffReferenceLogBound K L q γ ε ≤ α * ℓ + C' := by
    refine hbound.trans (le_trans ?_ (hyoung ℓ (by linarith only [hℓ])))
    calc M * z ^ (2 / 3 + s) ≤ M * (C_z * ℓ ^ a) ^ (2 / 3 + s) := by gcongr
      _ = M * C_z ^ (2 / 3 + s) * ℓ ^ β := by
          rw [Real.mul_rpow hCz (by positivity), ← Real.rpow_mul (by linarith only [hℓ])]; ring
  calc (ffReferenceBond K L q γ ε : ℝ) ≤ Real.exp (α * ℓ + C') :=
        (Nat.floor_le (Real.exp_pos _).le).trans (Real.exp_le_exp.mpr hfinal)
    _ = Real.exp C' * ((L : ℝ) + 2) ^ α := by
        rw [Real.exp_add, Real.rpow_def_of_pos (by positivity), mul_comm, mul_comm α]

end TNLean.MPS.AreaLaw.ALVV
