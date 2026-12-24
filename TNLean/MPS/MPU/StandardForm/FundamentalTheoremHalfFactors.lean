/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.CanonicalForm.VirtualSandwich
public import TNLean.MPS.MPU.Simple.SourceFactorChoice
public import TNLean.MPS.MPU.StandardForm.TwoSiteStandardForm
public import TNLean.MPS.MPU.StandardForm.EvenFamilySourceGauges
import TNLean.MPS.MPU.StandardForm.SourceFactorChoiceGates
import QICLean.Algebra.Combinatorics.FinSumPermutation
import TNLean.MPS.MPU.StandardForm.FundamentalTheoremGatesBlocked
import TNLean.MPS.MPU.StandardForm.FundamentalTheoremLetters
import TNLean.MPS.MPU.StandardForm.SelectedSourceGateVirtualGauge

/-!
# The fundamental theorem of matrix product unitaries: half factors

Theorem `FundamentalMPU` of arXiv:1703.09188 (lines 624--648) relates the standard forms of
two simple tensors `𝒰`, `𝒱` by unitaries `x`, `y`, `z`. Equation `SFuu` relates the gates,
`u_𝒱 = (x ⊗ y) u_𝒰`. Equation `SFvv` relates the half factors. The half factor of `𝒱` on the
left virtual leg is that of `𝒰` with `z` on the virtual leg and `x†` on the leg of dimension
`ℓ`. The half factor on the right virtual leg is that of `𝒰` with `z†` on the virtual leg and
`y†` on the leg of dimension `r`.

The theorem is `IsMPUCanonicalFormII.mpo_two_mul_eq_iff_exists_half_factor_gauges`: for simple
tensors in canonical form II, relations `SFuu` and `SFvv` hold if and only if
`U^{(2N)} = V^{(2N)}` for every `N ≥ 1`.

* Necessity. Equality on even rings gives `𝒱 = ± z 𝒰 z†`. The sign belongs to the right factors of
  the source cuts, so it does not appear in the half factors, and it cancels in the gate.
* Converse. Two-site standard forms whose gates and half factors are related by `SFuu` and
  `SFvv` are letterwise unitary conjugates, `𝒱₂ = z 𝒰₂ z†`.

**Local fix (rings of even length):** the source writes `U^{(N)} = V^{(N)}` for all `N`. The
standard form of Definition `SF` (lines 619--622) is a standard form of the two-site block `𝒰₂`,
so the local relations determine the operators only on rings of even length: for `𝒰` and `-𝒰`
the relations hold with `x = y = z = 1` and the operators differ at every odd length. Equality
at every length is `𝒱 = z 𝒰 z†`, `IsMPUCanonicalFormII.mpo_eq_iff_exists_unitary_conj`. See
`docs/paper-gaps/mpu_standard_form_parity_gap.tex`.

## Main statements

* `MPOTensor.TwoSiteStandardFormData.eq_virtualSandwich_of_half_factor_gauges`
* `MPOTensor.TwoSiteStandardFormData.mpo_eq_of_half_factor_gauges`
* `MPOTensor.IsMPUCanonicalFormII.mpo_two_mul_eq_iff_exists_half_factor_gauges`
-/

@[expose] public section

open scoped Matrix Kronecker
open Matrix

namespace MPOTensor

/-- **Half factors determine the two-site tensor up to a bond unitary.** Two-site standard forms
whose gates satisfy `u' = (x ⊗ y) u` and whose half factors satisfy
`X₂' = (z ⊗ 1) X₂ x†` and `X₁' = (1 ⊗ conj z) X₁ y†` give letterwise conjugate tensors,
`W' = z W z†`. Here `conj z = (z†)ᵀ` acts on the virtual index of `X₁`, contracted on the right.

Source: arXiv:1703.09188, Theorem `FundamentalMPU`, equations `SFuu` and `SFvv`, lines 624--648,
with the standard form `StandardForm` of lines 603--622. -/
theorem TwoSiteStandardFormData.eq_virtualSandwich_of_half_factor_gauges
    {α : Type*} [Fintype α] [DecidableEq α] {D ℓ r : ℕ}
    {W W' : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)}
    {u u' : Matrix (Fin ℓ × Fin r) (α × α) ℂ}
    {v v' : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v) (S' : TwoSiteStandardFormData W' u' v')
    (z : Matrix.unitaryGroup (Fin D) ℂ) (x : Matrix.unitaryGroup (Fin ℓ) ℂ)
    (y : Matrix.unitaryGroup (Fin r) ℂ)
    (hu : u' = ((x : Matrix (Fin ℓ) (Fin ℓ) ℂ) ⊗ₖ (y : Matrix (Fin r) (Fin r) ℂ)) * u)
    (hX₂ : S'.X₂ = (((z : Matrix (Fin D) (Fin D) ℂ) ⊗ₖ (1 : Matrix α α ℂ)) *
      S.X₂) * star (x : Matrix (Fin ℓ) (Fin ℓ) ℂ))
    (hX₁ : S'.X₁ = (((1 : Matrix α α ℂ) ⊗ₖ
      (star (z : Matrix (Fin D) (Fin D) ℂ)).transpose) * S.X₁) *
        star (y : Matrix (Fin r) (Fin r) ℂ)) :
    W' = virtualSandwich (z : Matrix (Fin D) (Fin D) ℂ) W
      (star (z : Matrix (Fin D) (Fin D) ℂ)) := by
  subst hu
  funext ⟨i, j⟩
  ext a₀ c₀
  set q : α × α := (j 0, j 1)
  set Z : Matrix (Fin D) (Fin D) ℂ := (z : Matrix (Fin D) (Fin D) ℂ)
  set a : Fin ℓ → ℂ := fun t ↦
    ((Z ⊗ₖ (1 : Matrix α α ℂ)) * S.X₂) (a₀, i 0) t
  set b : Fin r → ℂ := fun s ↦
    (((1 : Matrix α α ℂ) ⊗ₖ (star Z).transpose) * S.X₁) (i 1, c₀) s
  have ha : ∀ t, a t = ∑ β : Fin D, Z a₀ β * S.X₂ (β, i 0) t := by
    intro t
    simp only [a, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hb : ∀ s, b s = ∑ δ : Fin D, star Z δ c₀ * S.X₁ (i 1, δ) s := by
    intro s
    simp only [b, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.transpose_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
  calc W' (i, j) a₀ c₀
      = ∑ t, ∑ s, (a ᵥ* star (x : Matrix (Fin ℓ) (Fin ℓ) ℂ)) t *
          (((x : Matrix (Fin ℓ) (Fin ℓ) ℂ) ⊗ₖ (y : Matrix (Fin r) (Fin r) ℂ)) * u) (t, s) q *
            (b ᵥ* star (y : Matrix (Fin r) (Fin r) ℂ)) s := by
        rw [S'.W_apply, hX₂, hX₁]
        rfl
    _ = ∑ t, ∑ s, a t * u (t, s) q * b s :=
        Matrix.sum_sum_vecMul_star_mul_kronecker_mul a b u x y q
    _ = ∑ t, ∑ s, ∑ δ, ∑ β, Z a₀ β * S.X₂ (β, i 0) t * u (t, s) q *
          (star Z δ c₀ * S.X₁ (i 1, δ) s) := by
        simp only [ha, hb, Finset.sum_mul, Finset.mul_sum]
    _ = ∑ δ, ∑ β, Z a₀ β * W (i, j) β δ * star Z δ c₀ := by
        rw [Fintype.sum_last_two_first_four]
        refine Finset.sum_congr rfl fun δ _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
        rw [S.W_apply, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun s _ ↦ by ring
    _ = virtualSandwich Z W (star Z) (i, j) a₀ c₀ := by
        simp only [virtualSandwich_apply, Matrix.mul_apply, Finset.sum_mul]

/-- **Converse of the fundamental theorem at block lengths.** Two-site standard forms whose gates
and half factors are related by `SFuu` and `SFvv` generate the same periodic operators on every
ring of two-site blocks.

For `W = 𝒰₂` and `W' = 𝒱₂` this is `U^{(2N)} = V^{(2N)}`.

Source: arXiv:1703.09188, Theorem `FundamentalMPU`, "if" direction, lines 624--648. -/
theorem TwoSiteStandardFormData.mpo_eq_of_half_factor_gauges
    {α : Type*} [Fintype α] [DecidableEq α] {D ℓ r : ℕ}
    {W W' : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)}
    {u u' : Matrix (Fin ℓ × Fin r) (α × α) ℂ}
    {v v' : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v) (S' : TwoSiteStandardFormData W' u' v')
    (z : Matrix.unitaryGroup (Fin D) ℂ) (x : Matrix.unitaryGroup (Fin ℓ) ℂ)
    (y : Matrix.unitaryGroup (Fin r) ℂ)
    (hu : u' = ((x : Matrix (Fin ℓ) (Fin ℓ) ℂ) ⊗ₖ (y : Matrix (Fin r) (Fin r) ℂ)) * u)
    (hX₂ : S'.X₂ = (((z : Matrix (Fin D) (Fin D) ℂ) ⊗ₖ (1 : Matrix α α ℂ)) *
      S.X₂) * star (x : Matrix (Fin ℓ) (Fin ℓ) ℂ))
    (hX₁ : S'.X₁ = (((1 : Matrix α α ℂ) ⊗ₖ
      (star (z : Matrix (Fin D) (Fin D) ℂ)).transpose) * S.X₁) *
        star (y : Matrix (Fin r) (Fin r) ℂ))
    (N : ℕ) :
    mpo W N = mpo W' N := by
  have hW := S.eq_virtualSandwich_of_half_factor_gauges S' z x y hu hX₂ hX₁
  exact mpo_eq_of_unitary_conj rfl z (fun i j ↦ by rw [hW]; rfl) N

/-- **Fundamental theorem of matrix product unitaries.** Let `U` and `V` be simple tensors in
canonical form II, of bond dimensions `D₁` and `D₂`, and build their factors from any compact
decompositions of their source cuts. Then `U^{(2N)} = V^{(2N)}` for every `N ≥ 1` if and only if
`D₁ = D₂`, the source ranks agree, and there are unitaries `z` on the bond, `x` on the left rank
and `y` on the right rank with `u_V = (x ⊗ y) u_U` (equation `SFuu`) and
`X₂(V) = (z ⊗ 1) X₂(U) x†`, `X₁(V) = (1 ⊗ conj z) X₁(U) y†` (equation `SFvv`).

The normalizations of canonical form II, `X₁†(1 ⊗ ρ)X₁ = 1` and `X₂†X₂ = 1`, are what make the
half factors unique up to these unitaries. For arbitrary two-site standard-form data necessity
fails: replacing `(X₁, X₂)` by `(c X₁, c⁻¹ X₂)` with `|c| ≠ 1` leaves the tensor and both gates
unchanged, but no unitaries relate the two pairs, since multiplication by unitaries preserves
the Frobenius norm of `X₁`.

Source: arXiv:1703.09188, Theorem `FundamentalMPU`, equations `SFuu` and `SFvv`, lines 624--648,
with the remark that `z` is unitary because both tensors are in canonical form II, and the
factors of lines 479--502; the lengths are those of the module's local fix. -/
theorem IsMPUCanonicalFormII.mpo_two_mul_eq_iff_exists_half_factor_gauges
    {α : Type*} [Fintype α] [DecidableEq α] {D₁ D₂ : ℕ}
    {U : MPTensor (α × α) (Fin D₁)} {V : MPTensor (α × α) (Fin D₂)}
    (hU : IsMPUCanonicalFormII U) (hSU : IsMPUSimple U)
    (hV : IsMPUCanonicalFormII V) (hSV : IsMPUSimple V)
    (S₁ : SourceCutSVD (sourceCutM₁ U) r[U]) (S₂ : SourceCutSVD (sourceCutM₂ U) ℓ[U])
    (T₁ : SourceCutSVD (sourceCutM₁ V) r[V]) (T₂ : SourceCutSVD (sourceCutM₂ V) ℓ[V]) :
    (∀ N : ℕ, 0 < N → mpo U (2 * N) = mpo V (2 * N)) ↔
    ∃ (h : D₁ = D₂) (hr : r[U] = r[V]) (hl : ℓ[U] = ℓ[V])
      (z : Matrix.unitaryGroup (Fin D₁) ℂ)
      (x : Matrix.unitaryGroup (Fin ℓ[V]) ℂ) (y : Matrix.unitaryGroup (Fin r[V]) ℂ),
      SourceFactors.sourceU V (sourceFactorsOf T₁ T₂ hV.ρ hV.ρ_posDef) =
          ((x : Matrix (Fin ℓ[V]) (Fin ℓ[V]) ℂ) ⊗ₖ (y : Matrix (Fin r[V]) (Fin r[V]) ℂ)) *
            Matrix.reindex (Equiv.prodCongr (finCongr hl) (finCongr hr)) (Equiv.refl _)
              (SourceFactors.sourceU U (sourceFactorsOf S₁ S₂ hU.ρ hU.ρ_posDef)) ∧
        (sourceFactorsOf T₁ T₂ hV.ρ hV.ρ_posDef).X₂ =
          Matrix.reindex (Equiv.prodCongr (finCongr h) (Equiv.refl _)) (finCongr hl)
            (((z : Matrix (Fin D₁) (Fin D₁) ℂ) ⊗ₖ (1 : Matrix α α ℂ)) *
              (sourceFactorsOf S₁ S₂ hU.ρ hU.ρ_posDef).X₂) *
            star (x : Matrix (Fin ℓ[V]) (Fin ℓ[V]) ℂ) ∧
        (sourceFactorsOf T₁ T₂ hV.ρ hV.ρ_posDef).X₁ =
          Matrix.reindex (Equiv.prodCongr (Equiv.refl _) (finCongr h)) (finCongr hr)
            (((1 : Matrix α α ℂ) ⊗ₖ
              (star (z : Matrix (Fin D₁) (Fin D₁) ℂ)).transpose) *
              (sourceFactorsOf S₁ S₂ hU.ρ hU.ρ_posDef).X₁) *
            star (y : Matrix (Fin r[V]) (Fin r[V]) ℂ) := by
  have huU := (hU.isMPUSimple_iff_sourceU_sourceFactorsOf_isUnitaryBetween S₁ S₂).mp hSU
  have huV := (hV.isMPUSimple_iff_sourceU_sourceFactorsOf_isUnitaryBetween T₁ T₂).mp hSV
  refine ⟨fun hEq ↦ ?_, ?_⟩
  · have hEven : ∀ N : ℕ, 1 < N → Even N → mpo U N = mpo V N := by
      rintro N hN ⟨M, rfl⟩
      rw [← two_mul]
      exact hEq M (by lia)
    obtain ⟨rfl, -⟩ := hU.exists_unitary_virtual_sign_gauge_of_mpo_eq_even hV hEven
    obtain ⟨hr, hl, z, x, y, hu, hX₂, hX₁⟩ :=
      hU.exists_half_factor_gauges_of_mpo_eq_even hV _ _ huU huV hEven
    exact ⟨rfl, hr, hl, z, x, y, hu, hX₂, hX₁⟩
  · rintro ⟨rfl, hr, hl, z, x, y, hu, hX₂, hX₁⟩ N -
    have := hU.nonempty_phys
    have := hU.neZero_bond
    have hW := ((SourceFactors.twoSiteStandardFormData _ huU
      ((hU.isMPUSimple_iff_sourceV_sourceFactorsOf_isUnitaryBetween S₁ S₂).mp hSU)).reindexRanks
        (finCongr hl) (finCongr hr)).mpo_eq_of_half_factor_gauges
      (SourceFactors.twoSiteStandardFormData _ huV
        ((hV.isMPUSimple_iff_sourceV_sourceFactorsOf_isUnitaryBetween T₁ T₂).mp hSV))
      z x y hu hX₂ hX₁ N
    rw [mpo_blockOp, mpo_blockOp] at hW
    rw [Nat.mul_comm]
    exact (Matrix.reindex _ _).injective hW

end MPOTensor
