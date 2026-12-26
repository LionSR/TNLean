/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.PreBialgebraDual.PreBialgebraDualAntipode

/-!
# Second integral convolution identity and Haar invariance for dual fusion pre-bialgebras

We establish exact characterizations of the second integral convolution identity
`∑ T(Ω_(1)) Ω_(2) = 1` (column-orthonormality of the unit block `e₀`) and two-sided Hopf and
weak-Hopf Haar invariance of the unit-block trace functional `Ω_{e₀}(X) = tr(X e₀)` on
`PreBialgebraDual σ`, together with automatic sufficiency under `bondDim e₀ = 1` or a unitary
physical-adjoint gauge, and a structural obstruction ruling out Hopf Haar invariance on multi-block
families (`r ≥ 2`) with a one-dimensional row-orthonormal unit block.

## References

* Molnár et al., arXiv:2204.05940v1, Section 4 and Section 6.
* Garre-Rubio--Lootens--Molnár, arXiv:2203.12563v3, Section 5 and Appendix B, lines 2463--2466.
* Böhm--Nill--Szlachányi, J. Algebra 221 (1999), 385--438, Definitions 2.1 and 3.1.
-/

@[expose] public section

open scoped Matrix BigOperators Kronecker TensorProduct
open WithConv

noncomputable section

namespace MPOTensor

namespace CompleteZipperFusionFamily

section HaarAndConvolution

variable {r d : ℕ} (Fus : CompleteZipperFusionFamily (Fin r) (Fin d))
variable {ε : Fus.BoundarySpace →ₗ[ℂ] ℂ}
variable {hε : ∀ i k : Fin d, ε (Fus.letter i k) = if i = k then 1 else 0}
variable (σ : PreBialgebraBoundaryStar (Fus.BoundaryPreBialgebra ε hε))

private theorem dual_ext_letter {f g : PreBialgebraDual σ}
    (h : ∀ i k : Fin d,
      f.toConv (BoundaryPreBialgebra.letter i k) = g.toConv (BoundaryPreBialgebra.letter i k)) :
    f = g :=
  PreBialgebraDual.ext <| LinearMap.congr_fun <|
    LinearMap.ext_on_range BoundaryPreBialgebra.span_letter_eq_top fun ⟨i, k⟩ ↦ h i k

/-! ### Second convolution identity and row/column orthonormality -/

/-- `Ω_{e₀}` is unconditionally cocommutative in `PreBialgebraDual σ` by trace cyclicity. -/
theorem comul_unitBlockIntegral_comm (e₀ : Fin r) :
    TensorProduct.comm ℂ _ _ (Coalgebra.comul (R := ℂ) (Fus.unitBlockIntegral σ e₀)) =
      Coalgebra.comul (R := ℂ) (Fus.unitBlockIntegral σ e₀) := by
  have hcomm : ∀ (p : PreBialgebraDual σ ⊗[ℂ] PreBialgebraDual σ) X Y,
      PreBialgebraDual.pairTensorEquiv σ (TensorProduct.comm ℂ _ _ p) (X ⊗ₜ[ℂ] Y) =
        PreBialgebraDual.pairTensorEquiv σ p (Y ⊗ₜ[ℂ] X) := fun p X Y ↦ by
    induction p using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
    | tmul u v => simp [mul_comm]
  refine PreBialgebraDual.pairTensorEquiv_injective_ext σ fun X Y ↦ ?_
  rw [hcomm, PreBialgebraDual.pairTensorEquiv_comul, PreBialgebraDual.pairTensorEquiv_comul]
  change (BoundaryPreBialgebra.toBoundarySpaceAlgEquiv (Y * X) e₀).trace =
    (BoundaryPreBialgebra.toBoundarySpaceAlgEquiv (X * Y) e₀).trace
  rw [map_mul, map_mul, Pi.mul_apply, Pi.mul_apply]; exact Matrix.trace_mul_comm _ _

/-- `∑ Ω_(1) T(Ω_(2)) = 1` holds iff block `e₀` is row-orthonormal. -/
theorem mul'_map_dualAntipode_right_eq_one_iff
    (hσ : ∀ i k : Fin d,
      σ.equiv (BoundaryPreBialgebra.letter i k) = BoundaryPreBialgebra.letter k i) (e₀ : Fin r) :
    LinearMap.mul' ℂ (PreBialgebraDual σ) (TensorProduct.map LinearMap.id (Fus.dualAntipode σ)
      (Coalgebra.comul (R := ℂ) (Fus.unitBlockIntegral σ e₀))) = 1 ↔
      ∀ i k : Fin d, (∑ j : Fin d, Fus.tensor e₀ (i, j) * (Fus.tensor e₀ (k, j))ᴴ).trace =
        if i = k then 1 else 0 := by
  have hev : ∀ i k : Fin d,
      (LinearMap.mul' ℂ (PreBialgebraDual σ) (TensorProduct.map LinearMap.id
        (Fus.dualAntipode σ) (Coalgebra.comul (Fus.unitBlockIntegral σ e₀)))).toConv
          (BoundaryPreBialgebra.letter i k) =
      (∑ j : Fin d, Fus.tensor e₀ (i, j) * (Fus.tensor e₀ (k, j))ᴴ).trace := fun i k ↦ by
    rw [dualAntipode, PreBialgebraDual.mul'_map_dualMapOfEnd_apply,
      BoundaryPreBialgebra.comul_letter, map_sum, map_sum, unitBlockIntegral_apply, map_sum]
    congr 1; simp only [Finset.sum_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearMap.mul'_apply, map_mul, Pi.mul_apply,
      BoundaryPreBialgebra.toBoundarySpaceAlgEquiv_letter, boundaryAntipodeLike_apply, hσ, letter]
  exact ⟨fun h i k ↦ by
      have hk := congrArg
        (fun f : PreBialgebraDual σ ↦ f.toConv (BoundaryPreBialgebra.letter i k)) h
      rw [hev] at hk; simpa [BoundaryPreBialgebra.counit_letter] using hk,
    fun hRow ↦ dual_ext_letter Fus σ fun i k ↦ by
      rw [hev, PreBialgebraDual.toConv_one]; change _ = Coalgebra.counit _
      rw [BoundaryPreBialgebra.counit_letter, hRow i k]⟩

/-- The second convolution identity `∑ T(Ω_(1)) Ω_(2) = 1` holds iff block `e₀` is
column-orthonormal. -/
theorem mul'_map_dualAntipode_left_eq_one_iff
    (hσ : ∀ i k : Fin d,
      σ.equiv (BoundaryPreBialgebra.letter i k) = BoundaryPreBialgebra.letter k i) (e₀ : Fin r) :
    LinearMap.mul' ℂ (PreBialgebraDual σ) (TensorProduct.map (Fus.dualAntipode σ) LinearMap.id
      (Coalgebra.comul (R := ℂ) (Fus.unitBlockIntegral σ e₀))) = 1 ↔
      ∀ i k : Fin d, (∑ j : Fin d, (Fus.tensor e₀ (j, i))ᴴ * Fus.tensor e₀ (j, k)).trace =
        if i = k then 1 else 0 := by
  have hev : ∀ i k : Fin d, (LinearMap.mul' ℂ (PreBialgebraDual σ) (TensorProduct.map
      (Fus.dualAntipode σ) LinearMap.id (Coalgebra.comul (Fus.unitBlockIntegral σ e₀)))).toConv
        (BoundaryPreBialgebra.letter i k) =
      (∑ j : Fin d, (Fus.tensor e₀ (j, i))ᴴ * Fus.tensor e₀ (j, k)).trace := fun i k ↦ by
    rw [dualAntipode, PreBialgebraDual.mul'_map_dualMapOfEnd_left_apply,
      BoundaryPreBialgebra.comul_letter, map_sum, map_sum, unitBlockIntegral_apply, map_sum]
    congr 1; simp only [Finset.sum_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearMap.mul'_apply, map_mul, Pi.mul_apply,
      BoundaryPreBialgebra.toBoundarySpaceAlgEquiv_letter, boundaryAntipodeLike_apply, hσ, letter]
  exact ⟨fun h i k ↦ by
      have hk := congrArg
        (fun f : PreBialgebraDual σ ↦ f.toConv (BoundaryPreBialgebra.letter i k)) h
      rw [hev] at hk; simpa [BoundaryPreBialgebra.counit_letter] using hk,
    fun hCol ↦ dual_ext_letter Fus σ fun i k ↦ by
      rw [hev, PreBialgebraDual.toConv_one]; change _ = Coalgebra.counit _
      rw [BoundaryPreBialgebra.counit_letter, hCol i k]⟩

private theorem trace_mul_of_bondDim_eq_one {n : ℕ} (hn : n = 1)
    (A B : Matrix (Fin n) (Fin n) ℂ) : (A * B).trace = A.trace * B.trace := by
  have h0 : ∀ x : Fin n, x = ⟨0, hn.symm ▸ Nat.zero_lt_one⟩ := fun x ↦
    Fin.ext (Nat.lt_one_iff.1 (hn ▸ x.isLt))
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Fintype.sum_eq_single (⟨0, hn.symm ▸ Nat.zero_lt_one⟩ : Fin n)
      (fun x hx ↦ absurd (h0 x) hx)]

/-- For `bondDim e₀ = 1`, row- and column-orthonormality are equivalent. -/
theorem rowOrthonormal_iff_colOrthonormal_of_bondDim_eq_one (e₀ : Fin r)
    (hDim : Fus.bondDim e₀ = 1) :
    (∀ i k : Fin d, (∑ j : Fin d, Fus.tensor e₀ (i, j) * (Fus.tensor e₀ (k, j))ᴴ).trace =
        if i = k then 1 else 0) ↔
      (∀ i k : Fin d,
        (∑ j : Fin d, (Fus.tensor e₀ (j, i))ᴴ * Fus.tensor e₀ (j, k)).trace =
          if i = k then 1 else 0) := by
  let V : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j ↦ (Fus.tensor e₀ (i, j)).trace
  have htr := trace_mul_of_bondDim_eq_one hDim
  have hRow : (∀ i k : Fin d,
      (∑ j : Fin d, Fus.tensor e₀ (i, j) * (Fus.tensor e₀ (k, j))ᴴ).trace =
        if i = k then 1 else 0) ↔ V * Vᴴ = 1 :=
    ⟨fun h ↦ Matrix.ext fun i k ↦ by
        simpa [V, Matrix.mul_apply, Matrix.one_apply, Matrix.trace_sum, htr] using h i k,
      fun h i k ↦ by
        simpa [V, Matrix.mul_apply, Matrix.one_apply, Matrix.trace_sum, htr] using
          congrFun (congrFun h i) k⟩
  have hCol : (∀ i k : Fin d,
      (∑ j : Fin d, (Fus.tensor e₀ (j, i))ᴴ * Fus.tensor e₀ (j, k)).trace =
        if i = k then 1 else 0) ↔ Vᴴ * V = 1 :=
    ⟨fun h ↦ Matrix.ext fun i k ↦ by
        simpa [V, Matrix.mul_apply, Matrix.one_apply, Matrix.trace_sum, htr] using h i k,
      fun h i k ↦ by
        simpa [V, Matrix.mul_apply, Matrix.one_apply, Matrix.trace_sum, htr] using
          congrFun (congrFun h i) k⟩
  rw [hRow, hCol, mul_eq_one_comm]

/-- For `bondDim e₀ = 1`, row-orthonormality implies `∑ T(Ω_(1)) Ω_(2) = 1`. -/
theorem mul'_map_dualAntipode_left_eq_one_of_bondDim_eq_one
    (hσ : ∀ i k : Fin d,
      σ.equiv (BoundaryPreBialgebra.letter i k) = BoundaryPreBialgebra.letter k i)
    (e₀ : Fin r) (hDim : Fus.bondDim e₀ = 1)
    (hRow : ∀ i k : Fin d,
      (∑ j : Fin d, Fus.tensor e₀ (i, j) * (Fus.tensor e₀ (k, j))ᴴ).trace =
        if i = k then 1 else 0) :
    LinearMap.mul' ℂ (PreBialgebraDual σ) (TensorProduct.map (Fus.dualAntipode σ) LinearMap.id
      (Coalgebra.comul (R := ℂ) (Fus.unitBlockIntegral σ e₀))) = 1 :=
  (Fus.mul'_map_dualAntipode_left_eq_one_iff σ hσ e₀).2
    ((Fus.rowOrthonormal_iff_colOrthonormal_of_bondDim_eq_one e₀ hDim).1 hRow)

/-- When `dual e₀ = e₀`, `unitBlockIntegral` is self-adjoint under `boundaryStarOfGauge`. -/
theorem star_unitBlockIntegral_of_boundaryStarOfGauge (dual : Fin r → Fin r)
    (G : ∀ c : Fin r, Matrix (Fin (Fus.bondDim c)) (Fin (Fus.bondDim (dual c))) ℂ)
    (H : ∀ c : Fin r, Matrix (Fin (Fus.bondDim (dual c))) (Fin (Fus.bondDim c)) ℂ)
    (hHG : ∀ c, H c * G c = 1)
    (hAdj : ∀ c i k,
      physicalAdjointTensor (Fus.tensor c) (i, k) = G c * Fus.tensor (dual c) (i, k) * H c)
    (e₀ : Fin r) (he₀ : dual e₀ = e₀) :
    star (Fus.unitBlockIntegral (Fus.boundaryStarOfGauge ε hε dual G H hHG hAdj) e₀) =
      Fus.unitBlockIntegral (Fus.boundaryStarOfGauge ε hε dual G H hHG hAdj) e₀ := by
  refine PreBialgebraDual.ext fun X ↦ ?_
  change star ((G e₀).map (starRingEnd ℂ) *
      (BoundaryPreBialgebra.toBoundarySpaceAlgEquiv X (dual e₀)).map (starRingEnd ℂ) *
      (H e₀).map (starRingEnd ℂ)).trace =
    (BoundaryPreBialgebra.toBoundarySpaceAlgEquiv X e₀).trace
  rw [Matrix.trace_mul_cycle, ← Matrix.map_mul, hHG e₀,
    Matrix.map_one (starRingEnd ℂ) (map_zero _) (map_one _), Matrix.one_mul, he₀]
  simp [Matrix.trace, Matrix.diag]

/-- For arbitrary `bondDim e₀`, unitary `boundaryStarOfGauge` with `dual e₀ = e₀` implies
`∑ T(Ω_(1)) Ω_(2) = 1` from row-orthonormality alone. -/
theorem mul'_map_dualAntipode_left_eq_one_of_unitaryGauge (dual : Fin r → Fin r)
    (G : ∀ c : Fin r, Matrix (Fin (Fus.bondDim c)) (Fin (Fus.bondDim (dual c))) ℂ)
    (H : ∀ c : Fin r, Matrix (Fin (Fus.bondDim (dual c))) (Fin (Fus.bondDim c)) ℂ)
    (hHG : ∀ c, H c * G c = 1)
    (hAdj : ∀ c i k,
      physicalAdjointTensor (Fus.tensor c) (i, k) = G c * Fus.tensor (dual c) (i, k) * H c)
    (hUnit : ∀ c, H c = (G c)ᴴ) (e₀ : Fin r) (he₀ : dual e₀ = e₀)
    (hRow : ∀ i k : Fin d,
      (∑ j : Fin d, Fus.tensor e₀ (i, j) * (Fus.tensor e₀ (k, j))ᴴ).trace =
        if i = k then 1 else 0) :
    LinearMap.mul' ℂ _ (TensorProduct.map
      (Fus.dualAntipode (Fus.boundaryStarOfGauge ε hε dual G H hHG hAdj)) LinearMap.id
      (Coalgebra.comul (R := ℂ)
        (Fus.unitBlockIntegral (Fus.boundaryStarOfGauge ε hε dual G H hHG hAdj) e₀))) = 1 := by
  let σg := Fus.boundaryStarOfGauge ε hε dual G H hHG hAdj
  rw [← PreBialgebraDual.star_mul'_map_right_eq_left σg _ _
      (Fus.star_unitBlockIntegral_of_boundaryStarOfGauge dual G H hHG hAdj e₀ he₀)
      (Fus.comul_unitBlockIntegral_comm σg e₀)
      ((Fus.dualAntipode_star_iff σg).2
        (Fus.boundaryStarOfGauge_comm_conjTranspose_of_unitary dual G H hHG hAdj hUnit)),
    (Fus.mul'_map_dualAntipode_right_eq_one_iff σg
      (Fus.boundaryStarOfGauge_letter ε hε dual G H hHG hAdj) e₀).2 hRow, star_one]

/-! ### Two-sided Haar invariance and structural obstruction -/

theorem mul_unitBlockIntegral_letter (e₀ : Fin r) (g : PreBialgebraDual σ) (i k : Fin d) :
    (g * Fus.unitBlockIntegral σ e₀).toConv (BoundaryPreBialgebra.letter i k) =
      g.toConv (∑ j : Fin d, (Fus.tensor e₀ (j, k)).trace •
        BoundaryPreBialgebra.letter (ε := ε) (hε := hε) i j) := by
  rw [PreBialgebraDual.toConv_mul]
  change LinearMap.mul' ℂ ℂ (TensorProduct.map g.toConv.ofConv
    (Fus.unitBlockIntegral σ e₀).toConv.ofConv
    (Coalgebra.comul (BoundaryPreBialgebra.letter (ε := ε) (hε := hε) i k))) = _
  rw [BoundaryPreBialgebra.comul_letter, map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [letter, mul_comm]

theorem unitBlockIntegral_mul_letter (e₀ : Fin r) (g : PreBialgebraDual σ) (i k : Fin d) :
    (Fus.unitBlockIntegral σ e₀ * g).toConv (BoundaryPreBialgebra.letter i k) =
      g.toConv (∑ j : Fin d, (Fus.tensor e₀ (i, j)).trace •
        BoundaryPreBialgebra.letter (ε := ε) (hε := hε) j k) := by
  rw [PreBialgebraDual.toConv_mul]
  change LinearMap.mul' ℂ ℂ (TensorProduct.map (Fus.unitBlockIntegral σ e₀).toConv.ofConv
    g.toConv.ofConv (Coalgebra.comul (BoundaryPreBialgebra.letter (ε := ε) (hε := hε) i k))) = _
  rw [BoundaryPreBialgebra.comul_letter, map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [letter]

/-- Exact characterization of Hopf left Haar invariance `f * Ω_{e₀} = ε_H(f) • Ω_{e₀}`. -/
theorem hopfLeftHaar_unitBlockIntegral_iff (e₀ : Fin r) :
    (∀ f : PreBialgebraDual σ, f * Fus.unitBlockIntegral σ e₀ =
        Coalgebra.counit (R := ℂ) f • Fus.unitBlockIntegral σ e₀) ↔
      ∀ (c : Fin r) (i k : Fin d),
        ∑ j : Fin d, (Fus.tensor e₀ (j, k)).trace • Fus.tensor c (i, j) =
          (Fus.tensor e₀ (i, k)).trace • 1 :=
  ⟨fun h c i k ↦ Matrix.ext fun α β ↦ by
      have hf := congrArg
        (fun g : PreBialgebraDual σ ↦ g.toConv (BoundaryPreBialgebra.letter i k))
        (h (Fus.blockEntryFunctional σ c α β))
      rw [Fus.mul_unitBlockIntegral_letter, PreBialgebraDual.toConv_smul, WithConv.ofConv_smul,
        LinearMap.smul_apply, smul_eq_mul] at hf
      simpa [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply, letter, mul_comm] using hf,
    fun h f ↦ dual_ext_letter Fus σ fun i k ↦ by
      have hX : ∑ j : Fin d, (Fus.tensor e₀ (j, k)).trace •
          BoundaryPreBialgebra.letter (Fus := Fus) (ε := ε) (hε := hε) i j =
          (Fus.tensor e₀ (i, k)).trace • 1 :=
        BoundaryPreBialgebra.toBoundarySpaceAlgEquiv.injective <| funext fun c ↦ by
          simpa [letter] using h c i k
      rw [Fus.mul_unitBlockIntegral_letter, hX, PreBialgebraDual.toConv_smul, WithConv.ofConv_smul,
        LinearMap.smul_apply, smul_eq_mul, PreBialgebraDual.counit_apply, map_smul, smul_eq_mul]
      simp [letter, mul_comm]⟩

/-- Exact characterization of Hopf right Haar invariance `Ω_{e₀} * f = ε_H(f) • Ω_{e₀}`. -/
theorem hopfRightHaar_unitBlockIntegral_iff (e₀ : Fin r) :
    (∀ f : PreBialgebraDual σ, Fus.unitBlockIntegral σ e₀ * f =
        Coalgebra.counit (R := ℂ) f • Fus.unitBlockIntegral σ e₀) ↔
      ∀ (c : Fin r) (i k : Fin d),
        ∑ j : Fin d, (Fus.tensor e₀ (i, j)).trace • Fus.tensor c (j, k) =
          (Fus.tensor e₀ (i, k)).trace • 1 :=
  ⟨fun h c i k ↦ Matrix.ext fun α β ↦ by
      have hf := congrArg
        (fun g : PreBialgebraDual σ ↦ g.toConv (BoundaryPreBialgebra.letter i k))
        (h (Fus.blockEntryFunctional σ c α β))
      rw [Fus.unitBlockIntegral_mul_letter, PreBialgebraDual.toConv_smul, WithConv.ofConv_smul,
        LinearMap.smul_apply, smul_eq_mul] at hf
      simpa [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply, letter, mul_comm] using hf,
    fun h f ↦ dual_ext_letter Fus σ fun i k ↦ by
      have hX : ∑ j : Fin d, (Fus.tensor e₀ (i, j)).trace •
          BoundaryPreBialgebra.letter (Fus := Fus) (ε := ε) (hε := hε) j k =
          (Fus.tensor e₀ (i, k)).trace • 1 :=
        BoundaryPreBialgebra.toBoundarySpaceAlgEquiv.injective <| funext fun c ↦ by
          simpa [letter] using h c i k
      rw [Fus.unitBlockIntegral_mul_letter, hX, PreBialgebraDual.toConv_smul, WithConv.ofConv_smul,
        LinearMap.smul_apply, smul_eq_mul, PreBialgebraDual.counit_apply, map_smul, smul_eq_mul]
      simp [letter, mul_comm]⟩

/-- Characterization of weak-Hopf left Haar invariance `f * Ω_{e₀} = ε_t(f) * Ω_{e₀}`. -/
theorem weakHopfLeftHaar_unitBlockIntegral_iff (e₀ : Fin r) :
    (∀ f : PreBialgebraDual σ, f * Fus.unitBlockIntegral σ e₀ =
        PreBialgebraDual.targetCounitMap _ f * Fus.unitBlockIntegral σ e₀) ↔
      ∀ (c : Fin r) (i k : Fin d),
        ∑ j : Fin d, (Fus.tensor e₀ (j, k)).trace • Fus.tensor c (i, j) =
          ∑ j : Fin d, (Fus.tensor e₀ (j, k)).trace •
            BoundaryPreBialgebra.toBoundarySpaceAlgEquiv
              (PreBialgebraDual.targetCounitMap (Fus.BoundaryPreBialgebra ε hε)
                (BoundaryPreBialgebra.letter i j)) c :=
  ⟨fun h c i k ↦ Matrix.ext fun α β ↦ by
      have hf := congrArg
        (fun g : PreBialgebraDual σ ↦ g.toConv (BoundaryPreBialgebra.letter i k))
        (h (Fus.blockEntryFunctional σ c α β))
      rw [Fus.mul_unitBlockIntegral_letter, Fus.mul_unitBlockIntegral_letter,
        PreBialgebraDual.targetCounitMap_dual_apply] at hf
      simpa [Matrix.sum_apply, Matrix.smul_apply, letter] using hf,
    fun h f ↦ dual_ext_letter Fus σ fun i k ↦ by
      rw [Fus.mul_unitBlockIntegral_letter, Fus.mul_unitBlockIntegral_letter,
        PreBialgebraDual.targetCounitMap_dual_apply]
      congr 1
      exact BoundaryPreBialgebra.toBoundarySpaceAlgEquiv.injective <| funext fun c ↦ by
        simpa [letter] using h c i k⟩

/-- Characterization of weak-Hopf right Haar invariance `Ω_{e₀} * f = Ω_{e₀} * ε_s(f)`. -/
theorem weakHopfRightHaar_unitBlockIntegral_iff (e₀ : Fin r) :
    (∀ f : PreBialgebraDual σ, Fus.unitBlockIntegral σ e₀ * f =
        Fus.unitBlockIntegral σ e₀ * PreBialgebraDual.sourceCounitMap _ f) ↔
      ∀ (c : Fin r) (i k : Fin d),
        ∑ j : Fin d, (Fus.tensor e₀ (i, j)).trace • Fus.tensor c (j, k) =
          ∑ j : Fin d, (Fus.tensor e₀ (i, j)).trace •
            BoundaryPreBialgebra.toBoundarySpaceAlgEquiv
              (PreBialgebraDual.sourceCounitMap (Fus.BoundaryPreBialgebra ε hε)
                (BoundaryPreBialgebra.letter j k)) c :=
  ⟨fun h c i k ↦ Matrix.ext fun α β ↦ by
      have hf := congrArg
        (fun g : PreBialgebraDual σ ↦ g.toConv (BoundaryPreBialgebra.letter i k))
        (h (Fus.blockEntryFunctional σ c α β))
      rw [Fus.unitBlockIntegral_mul_letter, Fus.unitBlockIntegral_mul_letter,
        PreBialgebraDual.sourceCounitMap_dual_apply] at hf
      simpa [Matrix.sum_apply, Matrix.smul_apply, letter] using hf,
    fun h f ↦ dual_ext_letter Fus σ fun i k ↦ by
      rw [Fus.unitBlockIntegral_mul_letter, Fus.unitBlockIntegral_mul_letter,
        PreBialgebraDual.sourceCounitMap_dual_apply]
      congr 1
      exact BoundaryPreBialgebra.toBoundarySpaceAlgEquiv.injective <| funext fun c ↦ by
        simpa [letter] using h c i k⟩

/-- Structural obstruction to Hopf Haar invariance for a one-dimensional row-orthonormal unit
block: `bondDim e₀ = 1`, `hRow`, and Hopf left Haar invariance force `T_c^{ik} = δ_{ik} • 1`
for every block `c` and `r ≤ 1`. -/
theorem card_le_one_of_hopfLeftHaar_of_bondDim_eq_one (e₀ : Fin r) (hDim : Fus.bondDim e₀ = 1)
    (hRow : ∀ i k : Fin d,
      (∑ j : Fin d, Fus.tensor e₀ (i, j) * (Fus.tensor e₀ (k, j))ᴴ).trace =
        if i = k then 1 else 0)
    (hHaar : ∀ f : PreBialgebraDual σ, f * Fus.unitBlockIntegral σ e₀ =
        Coalgebra.counit (R := ℂ) f • Fus.unitBlockIntegral σ e₀) :
    (∀ (c : Fin r) (i k : Fin d),
      Fus.tensor c (i, k) = (if i = k then (1 : ℂ) else 0) • 1) ∧ r ≤ 1 := by
  have hU : ∀ i l : Fin d,
      ∑ k : Fin d, (Fus.tensor e₀ (i, k)).trace * star (Fus.tensor e₀ (l, k)).trace =
        if i = l then 1 else 0 := fun i l ↦ by
    simpa only [Matrix.trace_sum, trace_mul_of_bondDim_eq_one hDim,
      Matrix.trace_conjTranspose] using hRow i l
  have hH := (Fus.hopfLeftHaar_unitBlockIntegral_iff σ e₀).1 hHaar
  have hT : ∀ (c : Fin r) (i l : Fin d),
      Fus.tensor c (i, l) = (if i = l then (1 : ℂ) else 0) • 1 := fun c i l ↦ by
    have hsum : ∑ k : Fin d, star (Fus.tensor e₀ (l, k)).trace •
          (∑ j : Fin d, (Fus.tensor e₀ (j, k)).trace • Fus.tensor c (i, j)) =
        ∑ k : Fin d, star (Fus.tensor e₀ (l, k)).trace •
          ((Fus.tensor e₀ (i, k)).trace • (1 : Matrix (Fin (Fus.bondDim c)) _ ℂ)) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hH c i k]
    simp only [Finset.smul_sum, smul_smul] at hsum; rw [Finset.sum_comm] at hsum
    simp only [← Finset.sum_smul] at hsum; simp_rw [mul_comm (star _), hU] at hsum
    simpa [eq_comm] using hsum
  refine ⟨hT, ?_⟩
  by_contra hr; push Not at hr
  let c₀ : Fin r := ⟨0, by omega⟩; let c₁ : Fin r := ⟨1, by omega⟩
  have hne : c₀ ≠ c₁ := fun h ↦ by have := congrArg Fin.val h; simp [c₀, c₁] at this
  let x₀ : Fin (Fus.bondDim c₀) := ⟨0, Fus.bondDim_pos c₀⟩
  let x₁ : Fin (Fus.bondDim c₁) := ⟨0, Fus.bondDim_pos c₁⟩
  have h1 := Fus.blockLeftInverse_apply c₀ c₀ x₀ x₀ x₀ x₀
  have h0 := Fus.blockLeftInverse_apply c₀ c₁ x₀ x₀ x₁ x₁
  simp only [↓reduceDIte, hne] at h1 h0
  have heq : (∑ i : Fin d, ∑ k : Fin d,
      Fus.blockLeftInverse ⟨c₀, x₀, x₀⟩ (i, k) * Fus.tensor c₀ (i, k) x₀ x₀) =
      ∑ i : Fin d, ∑ k : Fin d,
      Fus.blockLeftInverse ⟨c₀, x₀, x₀⟩ (i, k) * Fus.tensor c₁ (i, k) x₁ x₁ :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      rw [hT c₀ i k, hT c₁ i k]; simp
  rw [h1, h0] at heq; exact one_ne_zero heq

end HaarAndConvolution

end CompleteZipperFusionFamily

end MPOTensor
