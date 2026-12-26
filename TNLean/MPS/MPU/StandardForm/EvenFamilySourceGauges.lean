/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.SimpleMPU.FullSupport
public import TNLean.MPS.MPU.CanonicalForm.VirtualSandwich
public import TNLean.MPS.Operator.Unitary.SourceUV
import TNLean.MPS.MPU.CanonicalForm.VirtualUnitaryGauge
import TNLean.MPS.MPU.Simple.SourceFactorsScalar
import TNLean.MPS.MPU.StandardForm.SelectedSourceGateVirtualGauge
import TNLean.MPS.MPU.StandardForm.VirtualSourceFactorTransport

/-!
# Source factors from equality on even periodic chains

Two canonical tensors with the same operators on every ring of even length agree
up to a virtual unitary and a sign. The sign can be put into the two right
factors $Y_1$, $Y_2$ of the source cuts. It is then absent from the half factors
$X_1$, $X_2$ and cancels in the gate $u$, which contracts $Y_2$ with $Y_1$. Hence
the relations `SFuu` and `SFvv` of the fundamental theorem already follow from
equality on even rings.

Source: arXiv:1703.09188, `FundamentalMPU`, lines 624–648, and `PropChiral`,
lines 1209–1252. **Scope restriction (reduced canonical presentation):** Both
MPU tensors carry reduced full-support canonical presentations; see
`docs/paper-gaps/mpu_canonical_form_full_support.tex`. These are relations
between the actual supplied normalized factors, not assumed local witnesses.
-/

@[expose] public section

open scoped Matrix Kronecker

namespace MPOTensor

private theorem half_factor_gauges_of_eq_virtualSandwich
    {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}
    {U V : MPTensor (α × α) (Fin D)} (z : Matrix.unitaryGroup (Fin D) ℂ)
    (hV : V = virtualSandwich (z : Matrix (Fin D) (Fin D) ℂ) U
      (star (z : Matrix (Fin D) (Fin D) ℂ)))
    {ρ ρ' : Matrix (Fin D) (Fin D) ℂ} (S : SourceFactors U ρ) (T : SourceFactors V ρ')
    (huS : (SourceFactors.sourceU U S).IsUnitaryBetween)
    (huT : (SourceFactors.sourceU V T).IsUnitaryBetween) :
    ∃ (hr : r[U] = r[V]) (hl : ℓ[U] = ℓ[V])
      (x : Matrix.unitaryGroup (Fin ℓ[V]) ℂ) (y : Matrix.unitaryGroup (Fin r[V]) ℂ),
      SourceFactors.sourceU V T =
        ((x : Matrix (Fin ℓ[V]) (Fin ℓ[V]) ℂ) ⊗ₖ (y : Matrix (Fin r[V]) (Fin r[V]) ℂ)) *
          Matrix.reindex (Equiv.prodCongr (finCongr hl) (finCongr hr))
            (Equiv.refl _) (SourceFactors.sourceU U S) ∧
      T.X₂ = Matrix.reindex (Equiv.refl _) (finCongr hl)
          (((z : Matrix (Fin D) (Fin D) ℂ) ⊗ₖ (1 : Matrix α α ℂ)) * S.X₂) *
        star (x : Matrix (Fin ℓ[V]) (Fin ℓ[V]) ℂ) ∧
      T.X₁ = Matrix.reindex (Equiv.refl _) (finCongr hr)
          (((1 : Matrix α α ℂ) ⊗ₖ (star (z : Matrix (Fin D) (Fin D) ℂ)).transpose) * S.X₁) *
        star (y : Matrix (Fin r[V]) (Fin r[V]) ℂ) := by
  subst V
  obtain ⟨W₁, W₂, hX₁, hY₁, hX₂, hY₂⟩ :=
    exists_source_factor_unitary_gauges_of_virtualSandwich U z S T huS huT
  refine ⟨(source_rank_virtual_unitary_sandwich U z).1.symm,
    (source_rank_virtual_unitary_sandwich U z).2.symm, star W₂, star W₁, ?_, ?_, ?_⟩
  · rw [Unitary.coe_star, Unitary.coe_star]
    exact SourceFactors.sourceU_eq_of_factor_gauges S T z _ _ _ _ hY₁ hY₂
  · rw [Unitary.coe_star, star_star]
    exact hX₂
  · rw [Unitary.coe_star, star_star]
    exact hX₁

private theorem reindex_col_mul_star {m : Type*} {n n' : ℕ} (e : Fin n ≃ Fin n')
    (A : Matrix m (Fin n) ℂ) (x : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.reindex (Equiv.refl _) e (A * star x) =
      Matrix.reindex (Equiv.refl _) e A * star (Matrix.reindex e e x) := by
  rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_reindex]
  exact (Matrix.reindexLinearEquiv_mul ℂ ℂ (Equiv.refl _) e e _ _).symm

/-- Consecutive casts of the two row indices combine into one cast. -/
theorem reindex_finCongr_finCongr_row {β : Type*} {a a' a'' b b' b'' : ℕ}
    (h₁ : a = a') (h₂ : a' = a'') (k₁ : b = b') (k₂ : b' = b'') (h : a = a'') (k : b = b'')
    (M : Matrix (Fin a × Fin b) β ℂ) :
    Matrix.reindex (Equiv.prodCongr (finCongr h₂) (finCongr k₂)) (Equiv.refl _)
      (Matrix.reindex (Equiv.prodCongr (finCongr h₁) (finCongr k₁)) (Equiv.refl _) M) =
      Matrix.reindex (Equiv.prodCongr (finCongr h) (finCongr k)) (Equiv.refl _) M := by
  subst h₁ h₂ k₁ k₂
  rfl

/-- Consecutive casts of the two column indices combine into one cast. -/
theorem reindex_finCongr_finCongr_col {β : Type*} {a a' a'' b b' b'' : ℕ}
    (h₁ : a = a') (h₂ : a' = a'') (k₁ : b = b') (k₂ : b' = b'') (h : a = a'') (k : b = b'')
    (M : Matrix β (Fin a × Fin b) ℂ) :
    Matrix.reindex (Equiv.refl _) (Equiv.prodCongr (finCongr h₂) (finCongr k₂))
      (Matrix.reindex (Equiv.refl _) (Equiv.prodCongr (finCongr h₁) (finCongr k₁)) M) =
      Matrix.reindex (Equiv.refl _) (Equiv.prodCongr (finCongr h) (finCongr k)) M := by
  subst h₁ h₂ k₁ k₂
  rfl

private theorem reindex_finCongr_finCongr_row_self {β : Type*} {a a' b b' : ℕ}
    (h₁ : a = a') (h₂ : a' = a) (k₁ : b = b') (k₂ : b' = b) (M : Matrix (Fin a × Fin b) β ℂ) :
    Matrix.reindex (Equiv.prodCongr (finCongr h₂) (finCongr k₂)) (Equiv.refl _)
      (Matrix.reindex (Equiv.prodCongr (finCongr h₁) (finCongr k₁)) (Equiv.refl _) M) = M := by
  subst h₁ k₁
  rfl

/-- Equality on even periodic chains expresses the signed target as an actual
unitary virtual sandwich of the original tensor, without blocking. Source:
CPSV17, the comparison in `PropChiral`, lines 1237–1252. -/
theorem IsMPUCanonicalFormII.eq_sign_virtualSandwich_of_mpo_eq_even
    {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}
    {U V : MPTensor (α × α) (Fin D)}
    (hU : IsMPUCanonicalFormII U) (hV : IsMPUCanonicalFormII V)
    (hEq : ∀ N : ℕ, 1 < N → Even N → mpo U N = mpo V N) :
    ∃ (η : ℂ) (z : Matrix.unitaryGroup (Fin D) ℂ), (η = 1 ∨ η = -1) ∧
      η • V = virtualSandwich (z : Matrix (Fin D) (Fin D) ℂ) U
        (star (z : Matrix (Fin D) (Fin D) ℂ)) := by
  obtain ⟨_, η, z, hηsign, hz⟩ := hU.exists_unitary_virtual_sign_gauge_of_mpo_eq_even hV hEq
  have hηsq : η ^ 2 = 1 := sq_eq_one_iff.mpr hηsign
  have hz' : ∀ i j, V (i, j) = η • ((z : Matrix (Fin D) (Fin D) ℂ) * U (i, j) *
      (z : Matrix (Fin D) (Fin D) ℂ)ᴴ) := by
    simpa only [cast_eq] using hz
  refine ⟨η, z, hηsign, ?_⟩
  funext ⟨i, j⟩
  change η • V (i, j) = _
  rw [hz' i j, smul_smul, ← pow_two, hηsq, one_smul]
  rfl

/-- Equality on even periodic chains preserves both original source ranks.
The possible scalar sign does not change either matrix rank. Source:
CPSV17, the zero-index observation preceding `PropChiral`, lines 1201–1213. -/
theorem IsMPUCanonicalFormII.source_ranks_eq_of_mpo_eq_even
    {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}
    {U V : MPTensor (α × α) (Fin D)}
    (hU : IsMPUCanonicalFormII U) (hV : IsMPUCanonicalFormII V)
    (hEq : ∀ N : ℕ, 1 < N → Even N → mpo U N = mpo V N) :
    r[V] = r[U] ∧ ℓ[V] = ℓ[U] := by
  obtain ⟨η, z, hηsign, hP⟩ := hU.eq_sign_virtualSandwich_of_mpo_eq_even hV hEq
  have hη0 : η ≠ 0 := by rcases hηsign with rfl | rfl <;> norm_num
  have hrank := source_rank_virtual_unitary_sandwich U z
  rw [← hP] at hrank
  exact ⟨(source_ranks_smul V hη0).1.symm.trans hrank.1,
    (source_ranks_smul V hη0).2.symm.trans hrank.2⟩

/-- **Half factors from the operators on rings of even length.** If two MPU tensors in canonical
form II generate the same periodic operators on every ring of even length, then their source
factors with unitary gates are related by unitaries $x$, $y$, $z$ as in equations `SFuu` and
`SFvv`. The tensors themselves agree only up to a sign, $V=\pm zUz^\dagger$. The sign scales the
two right factors, so it leaves the left factors alone and cancels in the gate $u$.

Source: CPSV17, `FundamentalMPU`, "only if" direction, lines 624–648, with the hypothesis
weakened to even lengths. -/
theorem IsMPUCanonicalFormII.exists_half_factor_gauges_of_mpo_eq_even
    {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}
    {U V : MPTensor (α × α) (Fin D)}
    (hU : IsMPUCanonicalFormII U) (hV : IsMPUCanonicalFormII V)
    {ρ ρ' : Matrix (Fin D) (Fin D) ℂ} (S : SourceFactors U ρ) (T : SourceFactors V ρ')
    (huS : (SourceFactors.sourceU U S).IsUnitaryBetween)
    (huT : (SourceFactors.sourceU V T).IsUnitaryBetween)
    (hEq : ∀ N : ℕ, 1 < N → Even N → mpo U N = mpo V N) :
    ∃ (hr : r[U] = r[V]) (hl : ℓ[U] = ℓ[V]) (z : Matrix.unitaryGroup (Fin D) ℂ)
      (x : Matrix.unitaryGroup (Fin ℓ[V]) ℂ) (y : Matrix.unitaryGroup (Fin r[V]) ℂ),
      SourceFactors.sourceU V T =
        ((x : Matrix (Fin ℓ[V]) (Fin ℓ[V]) ℂ) ⊗ₖ (y : Matrix (Fin r[V]) (Fin r[V]) ℂ)) *
          Matrix.reindex (Equiv.prodCongr (finCongr hl) (finCongr hr))
            (Equiv.refl _) (SourceFactors.sourceU U S) ∧
      T.X₂ = Matrix.reindex (Equiv.refl _) (finCongr hl)
          (((z : Matrix (Fin D) (Fin D) ℂ) ⊗ₖ (1 : Matrix α α ℂ)) * S.X₂) *
        star (x : Matrix (Fin ℓ[V]) (Fin ℓ[V]) ℂ) ∧
      T.X₁ = Matrix.reindex (Equiv.refl _) (finCongr hr)
          (((1 : Matrix α α ℂ) ⊗ₖ (star (z : Matrix (Fin D) (Fin D) ℂ)).transpose) * S.X₁) *
        star (y : Matrix (Fin r[V]) (Fin r[V]) ℂ) := by
  obtain ⟨η, z, hηsign, hP⟩ := hU.eq_sign_virtualSandwich_of_mpo_eq_even hV hEq
  have hηsq : η ^ 2 = 1 := sq_eq_one_iff.mpr hηsign
  have hη0 : η ≠ 0 := by rcases hηsign with rfl | rfl <;> norm_num
  have hrη := (source_ranks_smul V hη0).1
  have hlη := (source_ranks_smul V hη0).2
  have huScaled : (SourceFactors.sourceU (η • V) (T.smul η hη0)).IsUnitaryBetween := by
    rw [SourceFactors.sourceU_smul, hηsq, one_smul]
    exact huT.reindex _ _ (Equiv.refl _)
  obtain ⟨hrP, hlP, x, y, hu, hX₂, hX₁⟩ :=
    half_factor_gauges_of_eq_virtualSandwich z hP S (T.smul η hη0) huS huScaled
  refine ⟨hrP.trans hrη, hlP.trans hlη, z,
    ⟨Matrix.reindex (finCongr hlη) (finCongr hlη) (x : Matrix _ _ ℂ),
      Matrix.reindex_mem_unitaryGroup _ _ x.property⟩,
    ⟨Matrix.reindex (finCongr hrη) (finCongr hrη) (y : Matrix _ _ ℂ),
      Matrix.reindex_mem_unitaryGroup _ _ y.property⟩, ?_, ?_, ?_⟩
  · have h := congrArg (Matrix.reindex (Equiv.prodCongr (finCongr hlη) (finCongr hrη))
      (Equiv.refl _)) hu
    rw [SourceFactors.sourceU_smul, hηsq, one_smul, reindex_finCongr_finCongr_row_self,
      Matrix.reindex_kronecker_mul, reindex_finCongr_finCongr_row _ _ _ _ (hlP.trans hlη)
        (hrP.trans hrη)] at h
    exact h
  · have h := congrArg (Matrix.reindex (Equiv.refl _) (finCongr hlη)) hX₂
    rw [reindex_col_mul_star] at h
    exact h
  · have h := congrArg (Matrix.reindex (Equiv.refl _) (finCongr hrη)) hX₁
    rw [reindex_col_mul_star] at h
    exact h

/-- The gates $u$ and $v$ satisfy the unitary relations already from equality on even periodic
chains: contract the half factors of the preceding theorem. Source: CPSV17,
`FundamentalMPU`, lines 624–648, as used in `PropChiral`, lines 1237–1252. -/
theorem IsMPUCanonicalFormII.exists_supplied_source_gate_unitary_gauges_of_mpo_eq_even
    {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}
    {U V : MPTensor (α × α) (Fin D)}
    (hU : IsMPUCanonicalFormII U) (hV : IsMPUCanonicalFormII V)
    {ρ ρ' : Matrix (Fin D) (Fin D) ℂ} (S : SourceFactors U ρ) (T : SourceFactors V ρ')
    (huS : (SourceFactors.sourceU U S).IsUnitaryBetween)
    (huT : (SourceFactors.sourceU V T).IsUnitaryBetween)
    (hEq : ∀ N : ℕ, 1 < N → Even N → mpo U N = mpo V N) :
    ∃ (hr : r[V] = r[U]) (hl : ℓ[V] = ℓ[U])
      (x : Matrix.unitaryGroup (Fin ℓ[V]) ℂ) (y : Matrix.unitaryGroup (Fin r[V]) ℂ),
      SourceFactors.sourceU V T =
        ((x : Matrix (Fin ℓ[V]) (Fin ℓ[V]) ℂ) ⊗ₖ (y : Matrix (Fin r[V]) (Fin r[V]) ℂ)) *
          Matrix.reindex (Equiv.prodCongr (finCongr hl.symm) (finCongr hr.symm))
            (Equiv.refl _) (SourceFactors.sourceU U S) ∧
      SourceFactors.sourceV V T =
        Matrix.reindex (Equiv.refl _)
            (Equiv.prodCongr (finCongr hr.symm) (finCongr hl.symm))
            (SourceFactors.sourceV U S) *
          (star (y : Matrix (Fin r[V]) (Fin r[V]) ℂ) ⊗ₖ
            star (x : Matrix (Fin ℓ[V]) (Fin ℓ[V]) ℂ)) := by
  obtain ⟨hr, hl, z, x, y, hu, hX₂, hX₁⟩ :=
    hU.exists_half_factor_gauges_of_mpo_eq_even hV S T huS huT hEq
  exact ⟨hr.symm, hl.symm, x, y, hu,
    SourceFactors.sourceV_eq_of_factor_gauges S T z _ _ _ _ hX₁ hX₂⟩

end MPOTensor
