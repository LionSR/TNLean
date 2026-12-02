/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.FrustrationFree.PhysicalParityProductRank
import Mathlib.Tactic.LinearCombination

/-!
# Rank-seven counterexample for the ALVV frustration-free truncation

This module constructs the explicit eight-qubit (`q = 2`) nearest-neighbour projection chain
refuting the printed operator Schmidt rank bound `d² + 2 = 6` in Arad, Landau, Vazirani and
Vidick, arXiv:1602.08828v2 (`ALVV16`), `thm:FF-tH`, item 2, lines 1543–1568:
`h_i = I - |00⟩⟨00|` on bonds `i ≠ 3`, and `h_3 = |ψ⁻⟩⟨ψ⁻|` on bond `3`.

Every bond term is a nonzero orthogonal projection of operator norm `1`. Both `H` and its regional
frustration-free truncation `H'_J` on `J = [1, 7)` are frustration free with unique ground state
`|0⁸⟩` and exact spectral gap `1` (attained at `|10⁷⟩`). Across cut `4`, `H'_J` has exact operator
Schmidt rank `7 > 2² + 2`, saturating the corrected `q² + 3` bound of
`TNLean.MPS.AreaLaw.operatorSchmidtRank_physicalFrustrationFreeTruncation_le`.

See `docs/paper-gaps/alvv16_frustration_free_truncation_rank.tex`.
-/

open ManyBody (interval mem_interval)
open Matrix
open scoped BigOperators Kronecker ComplexOrder MatrixOrder
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace TNLean.MPS.AreaLaw

section LocalTerms

/-- Two-qubit projection `I - |00⟩⟨00|` on bonds `i ≠ 3` (`eq:ff_rank_bond_terms`). -/
private def twoQubitZeroComplement : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ :=
  Matrix.diagonal fun x ↦ if x 0 = 0 ∧ x 1 = 0 then (0 : ℂ) else 1

/-- Unnormalized two-qubit singlet amplitude `|01⟩ - |10⟩`. -/
private def singletAmp (x : Fin 2 → Fin 2) : ℂ :=
  if x 0 = 0 ∧ x 1 = 1 then 1 else if x 0 = 1 ∧ x 1 = 0 then -1 else 0

/-- Two-qubit singlet projection `|ψ⁻⟩⟨ψ⁻|` on bond `3` (`eq:ff_rank_bond_terms`). -/
private noncomputable def twoQubitSingletProj : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ :=
  fun x y ↦ (2 : ℂ)⁻¹ * (singletAmp x * singletAmp y)

/-- `I - |00⟩⟨00|` is an orthogonal projection. -/
private theorem isStarProjection_twoQubitZeroComplement :
    IsStarProjection twoQubitZeroComplement := by
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem, twoQubitZeroComplement, Matrix.diagonal_mul_diagonal]
    congr 1; funext x; by_cases h : x 0 = 0 ∧ x 1 = 0 <;> simp [h]
  · rw [IsSelfAdjoint, star_eq_conjTranspose, twoQubitZeroComplement, Matrix.diagonal_conjTranspose]
    congr 1; funext x; by_cases h : x 0 = 0 ∧ x 1 = 0 <;> simp [h]

/-- `I - |00⟩⟨00|` is nonzero, witnessed at `|11⟩`. -/
private theorem twoQubitZeroComplement_ne_zero : twoQubitZeroComplement ≠ 0 := fun h ↦ by
  have h1 := congrFun (congrFun h (fun _ ↦ 1)) (fun _ ↦ 1); simp [twoQubitZeroComplement] at h1

/-- `|ψ⁻⟩⟨ψ⁻|` is an orthogonal projection. -/
private theorem isStarProjection_twoQubitSingletProj : IsStarProjection twoQubitSingletProj := by
  have hsq : ∑ z : Fin 2 → Fin 2, singletAmp z * singletAmp z = (2 : ℂ) := by
    let e : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 := ⟨fun f ↦ (f 0, f 1), fun p ↦ ![p.1, p.2],
      fun f ↦ by funext i; fin_cases i <;> rfl, fun ⟨_, _⟩ ↦ rfl⟩
    rw [Fintype.sum_equiv e _ (fun p ↦ singletAmp ![p.1, p.2] * singletAmp ![p.1, p.2]) (fun z ↦
      congrArg (fun w ↦ singletAmp w * singletAmp w) (by funext i; fin_cases i <;> rfl)),
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [singletAmp]; norm_num
  refine ⟨?_, ?_⟩
  · change twoQubitSingletProj * twoQubitSingletProj = twoQubitSingletProj
    ext x y; simp only [Matrix.mul_apply, twoQubitSingletProj]
    calc
      ∑ z, (2 : ℂ)⁻¹ * (singletAmp x * singletAmp z) * ((2 : ℂ)⁻¹ * (singletAmp z * singletAmp y))
        = (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ * (singletAmp x * singletAmp y) *
            ∑ z, singletAmp z * singletAmp z := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (2 : ℂ)⁻¹ * (singletAmp x * singletAmp y) := by rw [hsq]; ring
  · change twoQubitSingletProjᴴ = twoQubitSingletProj
    ext x y
    have hstar z : star (singletAmp z) = singletAmp z := by unfold singletAmp; split_ifs <;> simp
    simp [twoQubitSingletProj, Matrix.conjTranspose_apply, hstar, mul_comm]

/-- `|ψ⁻⟩⟨ψ⁻|` is nonzero, witnessed at `|01⟩`. -/
private theorem twoQubitSingletProj_ne_zero : twoQubitSingletProj ≠ 0 := fun h ↦ by
  have h1 := congrFun (congrFun h ![0, 1]) ![0, 1]; simp [twoQubitSingletProj, singletAmp] at h1

end LocalTerms

section ChainModel

local notation "T" => Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 8 → Fin 2)

/-- The eight-qubit nearest-neighbour projection chain refuting the printed `d² + 2` rank bound of
ALVV16, arXiv:1602.08828v2, `thm:FF-tH`, item 2, lines 1543–1568: `h_i = I - p_i p_{i+1}` for
`i ≠ 3` and `h_3 = |ψ⁻⟩⟨ψ⁻|`. See `docs/paper-gaps/alvv16_frustration_free_truncation_rank.tex`,
`eq:ff_rank_bond_terms`. -/
noncomputable def ffRankCounterexample : ManyBody.BondInteraction 8 2 where
  term i :=
    ManyBody.placeAlong (X := fun _ : Fin 8 ↦ Fin 2)
      (ManyBody.chainWindow (k := 2) i.val (by omega))
      (if i.val = 3 then twoQubitSingletProj else twoQubitZeroComplement)
  mem i := by
    rw [← ManyBody.map_chainWindow (k := 2) i.val (by omega)]
    exact ManyBody.placeAlong_mem_supportedOperators _ _

/-- Every bond term of `ffRankCounterexample` is an orthogonal projection. See
`docs/paper-gaps/alvv16_frustration_free_truncation_rank.tex`, Section 2. -/
theorem isStarProjection_ffRankCounterexample_term (i : Fin 7) :
    IsStarProjection (ffRankCounterexample.term i) := by
  change IsStarProjection (ManyBody.placeAlongHom (X := fun _ : Fin 8 ↦ Fin 2)
    (ManyBody.chainWindow (k := 2) i.val (by omega))
    (if i.val = 3 then twoQubitSingletProj else twoQubitZeroComplement))
  split_ifs
  · exact isStarProjection_twoQubitSingletProj.map _
  · exact isStarProjection_twoQubitZeroComplement.map _

/-- Every bond term of `ffRankCounterexample` is nonzero. See
`docs/paper-gaps/alvv16_frustration_free_truncation_rank.tex`, Section 2. -/
theorem ffRankCounterexample_term_ne_zero (i : Fin 7) :
    ffRankCounterexample.term i ≠ 0 := fun h ↦ by
  have hloc := ManyBody.placeAlong_injective (X := fun _ : Fin 8 ↦ Fin 2)
    (ManyBody.chainWindow (k := 2) i.val (by omega)) (h.trans (ManyBody.placeAlong_zero _).symm)
  split_ifs at hloc
  · exact twoQubitSingletProj_ne_zero hloc
  · exact twoQubitZeroComplement_ne_zero hloc

/-- Every bond term of `ffRankCounterexample` has operator norm `1`. See
`docs/paper-gaps/alvv16_frustration_free_truncation_rank.tex`, Section 2. -/
theorem norm_ffRankCounterexample_term (i : Fin 7) : ‖ffRankCounterexample.term i‖ = 1 := by
  have hP := isStarProjection_ffRankCounterexample_term i
  have hmul : ‖ffRankCounterexample.term i‖ * (‖ffRankCounterexample.term i‖ - 1) = 0 := by
    simp [mul_sub, ← CStarRing.norm_star_mul_self, hP.isSelfAdjoint.star_eq, hP.isIdempotentElem.eq]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left
    (norm_ne_zero_iff.mpr (ffRankCounterexample_term_ne_zero i)))

/-- Every bond term `h_i` with `i ≠ 3` is diagonal, with entry `0` iff `σ i = σ (i + 1) = 0`. -/
private theorem ffRankCounterexample_term_of_ne_three {i : Fin 7} (hi : i.val ≠ 3) :
    ffRankCounterexample.term i =
      Matrix.diagonal (fun σ : Fin 8 → Fin 2 ↦
        if σ ⟨i.val, by omega⟩ = 0 ∧ σ ⟨i.val + 1, by omega⟩ = 0 then (0 : ℂ) else 1) := by
  simp only [ffRankCounterexample, ite_eq_right hi, twoQubitZeroComplement,
    ManyBody.placeAlong_diagonal]
  rfl

/-- `I - h_i` for `i ≠ 3` is diagonal, projecting onto `σ i = σ (i + 1) = 0`. -/
private theorem one_sub_ffRankCounterexample_term_of_ne_three {i : Fin 7} (hi : i.val ≠ 3) :
    (1 : Matrix (Fin 8 → Fin 2) (Fin 8 → Fin 2) ℂ) - ffRankCounterexample.term i =
      Matrix.diagonal (fun σ : Fin 8 → Fin 2 ↦
        if σ ⟨i.val, by omega⟩ = 0 ∧ σ ⟨i.val + 1, by omega⟩ = 0 then (1 : ℂ) else 0) := by
  rw [ffRankCounterexample_term_of_ne_three hi, ← Matrix.diagonal_one, Matrix.diagonal_sub]
  congr 1; funext σ; split_ifs <;> simp

/-- Entrywise formula for `h_3 = |ψ⁻⟩⟨ψ⁻|` on sites `3` and `4`. -/
private theorem ffRankCounterexample_term_three_apply (σ τ : Fin 8 → Fin 2) :
    ffRankCounterexample.term 3 σ τ =
      if ∀ v : Fin 8, v ≠ 3 → v ≠ 4 → σ v = τ v then
        twoQubitSingletProj (fun u : Fin 2 ↦ σ ⟨3 + u.val, by omega⟩)
          (fun u : Fin 2 ↦ τ ⟨3 + u.val, by omega⟩)
      else 0 := by
  change ManyBody.placeAlong (X := fun _ : Fin 8 ↦ Fin 2)
      (ManyBody.chainWindow (k := 2) 3 (by omega)) twoQubitSingletProj σ τ = _
  rw [ManyBody.placeAlong_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso
    refine h2 fun v hv3 hv4 ↦ h1 v fun u hu ↦ by fin_cases u; exacts [hv3 hu.symm, hv4 hu.symm]
  · exfalso; exact h1 fun v hv ↦
      h2 v (fun h3 ↦ hv 0 (by rw [h3]; rfl)) (fun h4 ↦ hv 1 (by rw [h4]; rfl))
  · rfl

/-- The even regional parity product `Q_e = (I - h_4)(I - h_2)` on `J = [1, 7)`. -/
private noncomputable def evenParityProj : Matrix (Fin 8 → Fin 2) (Fin 8 → Fin 2) ℂ :=
  (1 - ffRankCounterexample.term 4) * (1 - ffRankCounterexample.term 2)

/-- The odd regional parity product `Q_o = (I - h_5)(I - h_3)(I - h_1)` on `J = [1, 7)`. -/
private noncomputable def oddParityProj : Matrix (Fin 8 → Fin 2) (Fin 8 → Fin 2) ℂ :=
  (1 - ffRankCounterexample.term 5) * (1 - ffRankCounterexample.term 3) *
    (1 - ffRankCounterexample.term 1)

/-- Diagonal formula for `Q_e = (I - h_4)(I - h_2)` projecting onto `σ 2 = σ 3 = σ 4 = σ 5 = 0`. -/
private theorem evenParityProj_eq_diagonal :
    evenParityProj = Matrix.diagonal (fun σ : Fin 8 → Fin 2 ↦
      if σ 2 = 0 ∧ σ 3 = 0 ∧ σ 4 = 0 ∧ σ 5 = 0 then (1 : ℂ) else 0) := by
  rw [evenParityProj, one_sub_ffRankCounterexample_term_of_ne_three (i := 4) (by decide),
    one_sub_ffRankCounterexample_term_of_ne_three (i := 2) (by decide),
    Matrix.diagonal_mul_diagonal]
  congr 1; funext σ
  by_cases h2 : σ 2 = 0 <;> by_cases h3 : σ 3 = 0 <;>
    by_cases h4 : σ 4 = 0 <;> by_cases h5 : σ 5 = 0 <;> simp [h2, h3, h4, h5]

/-- The even and odd regional parity products on `[1, 7)` equal `evenParityProj` and
`oddParityProj`. -/
private theorem physicalParityProduct_ffRankCounterexample :
    (T).symm (physicalParityProduct
      (ffRankCounterexample.restrict fun i ↦ 1 ≤ i.val ∧ i.val + 1 < 7) 0) = evenParityProj ∧
    (T).symm (physicalParityProduct
      (ffRankCounterexample.restrict fun i ↦ 1 ≤ i.val ∧ i.val + 1 < 7) 1) = oddParityProj := by
  constructor
  · change (T).symm (ContinuousLinearMap.complementProd (fun j ↦ if hj : j < 7 then if j % 2 = 0
      then T ((ffRankCounterexample.restrict fun i ↦ 1 ≤ i.val ∧ i.val + 1 < 7).term ⟨j, hj⟩)
      else 0 else 0) 7) = evenParityProj
    simp only [ContinuousLinearMap.complementProd_succ, ContinuousLinearMap.complementProd_zero,
      ManyBody.Interaction.restrict_term]
    norm_num [evenParityProj]
  · change (T).symm (ContinuousLinearMap.complementProd (fun j ↦ if hj : j < 7 then if j % 2 = 1
      then T ((ffRankCounterexample.restrict fun i ↦ 1 ≤ i.val ∧ i.val + 1 < 7).term ⟨j, hj⟩)
      else 0 else 0) 7) = oddParityProj
    simp only [ContinuousLinearMap.complementProd_succ, ContinuousLinearMap.complementProd_zero,
      ManyBody.Interaction.restrict_term]
    norm_num [oddParityProj, Matrix.mul_assoc]

/-- Explicit formula `H'_J = h_0 + h_6 + (I - Q_e) + (I - Q_o)` on `J = [1, 7)`
(`eq:ff_rank_truncated_hamiltonian`). -/
private theorem physicalFrustrationFreeTruncation_ffRankCounterexample_eq :
    physicalFrustrationFreeTruncation ffRankCounterexample 1 7 =
      ffRankCounterexample.term 0 + ffRankCounterexample.term 6 +
        (1 - evenParityProj) + (1 - oddParityProj) := by
  unfold physicalFrustrationFreeTruncation
  rw [map_sub, map_one, map_sub, map_one, physicalParityProduct_ffRankCounterexample.1,
    physicalParityProduct_ffRankCounterexample.2]
  congr 2; rw [Fin.sum_univ_seven]; simp

end ChainModel

section GroundStateAndGap

/-- The all-zero configuration `0⁸` on eight qubits. -/
private def zeroConfig : Fin 8 → Fin 2 := fun _ ↦ 0

/-- The configuration `10⁷` with a single excitation on site `0`. -/
private def firstSiteFlippedConfig : Fin 8 → Fin 2 := fun v ↦ if v = 0 then 1 else 0

/-- The unique unit ground state `|0⁸⟩` of both `ffRankCounterexample.hamiltonian` and its
regional truncation on `[1, 7)`. See `docs/paper-gaps/alvv16_frustration_free_truncation_rank.tex`,
Section 2. -/
noncomputable def ffRankCounterexampleGroundState : EuclideanSpace ℂ (Fin 8 → Fin 2) :=
  EuclideanSpace.single zeroConfig 1

/-- The excited basis vector `|10⁷⟩`, an eigenvector of energy `1` for both `H` and `H'_J`. -/
private noncomputable def firstSiteFlippedState : EuclideanSpace ℂ (Fin 8 → Fin 2) :=
  EuclideanSpace.single firstSiteFlippedConfig 1

local notation "P₀" =>
  (1 : Matrix (Fin 8 → Fin 2) (Fin 8 → Fin 2) ℂ) -
    vecMulVec (fun x ↦ ffRankCounterexampleGroundState x)
      (star (fun x ↦ ffRankCounterexampleGroundState x))

/-- The ground state `|0⁸⟩` has norm `1`. -/
theorem norm_ffRankCounterexampleGroundState : ‖ffRankCounterexampleGroundState‖ = 1 := by
  simp [ffRankCounterexampleGroundState]

/-- `I - |0⁸⟩⟨0⁸|` is diagonal, with entry `0` at `zeroConfig` and `1` elsewhere. -/
private theorem one_sub_groundStateProj_eq_diagonal :
    P₀ = Matrix.diagonal (fun σ : Fin 8 → Fin 2 ↦ if σ = zeroConfig then (0 : ℂ) else 1) := by
  ext σ τ
  change (1 : Matrix (Fin 8 → Fin 2) (Fin 8 → Fin 2) ℂ) σ τ -
      Pi.single (M := fun _ ↦ ℂ) zeroConfig 1 σ *
        star (Pi.single (M := fun _ ↦ ℂ) zeroConfig 1 τ) = _
  simp only [Matrix.one_apply, Matrix.diagonal_apply, Pi.single_apply]
  by_cases hστ : σ = τ <;> by_cases hσ : σ = zeroConfig <;>
    by_cases hτ : τ = zeroConfig <;> simp_all

/-- Every bond term of `ffRankCounterexample` annihilates `|0⁸⟩`. -/
private theorem ffRankCounterexample_term_mulVec_zeroConfig (i : Fin 7) :
    ffRankCounterexample.term i *ᵥ WithLp.ofLp ffRankCounterexampleGroundState = 0 := by
  change ffRankCounterexample.term i *ᵥ Pi.single zeroConfig (1 : ℂ) = 0
  rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul]
  funext σ; change ffRankCounterexample.term i σ zeroConfig = 0
  by_cases hi : i.val = 3
  · obtain rfl : i = 3 := Fin.ext hi
    rw [ffRankCounterexample_term_three_apply]
    split_ifs <;> simp [twoQubitSingletProj, singletAmp, zeroConfig]
  · rw [ffRankCounterexample_term_of_ne_three hi, Matrix.diagonal_apply]
    by_cases hστ : σ = zeroConfig <;> simp_all [zeroConfig]

/-- Bond `0` fixes `|10⁷⟩`, whereas bonds `1, …, 6` annihilate `|10⁷⟩`. -/
private theorem ffRankCounterexample_term_mulVec_firstSiteFlipped (i : Fin 7) :
    ffRankCounterexample.term i *ᵥ WithLp.ofLp firstSiteFlippedState =
      if i.val = 0 then WithLp.ofLp firstSiteFlippedState else 0 := by
  change ffRankCounterexample.term i *ᵥ Pi.single firstSiteFlippedConfig (1 : ℂ) =
    if i.val = 0 then Pi.single firstSiteFlippedConfig (1 : ℂ) else 0
  rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul]
  funext σ; change ffRankCounterexample.term i σ firstSiteFlippedConfig = _
  by_cases hi3 : i.val = 3
  · obtain rfl : i = 3 := Fin.ext hi3
    rw [ffRankCounterexample_term_three_apply, ite_eq_right (by decide : ¬(3 : Fin 7).val = 0)]
    split_ifs <;> simp [twoQubitSingletProj, singletAmp, firstSiteFlippedConfig]
  · rw [ffRankCounterexample_term_of_ne_three hi3, Matrix.diagonal_apply]
    by_cases hi0 : i.val = 0
    · obtain rfl : i = 0 := Fin.ext hi0
      simp only [Fin.val_zero, ↓reduceIte, Pi.single_apply]
      by_cases hσ : σ = firstSiteFlippedConfig <;> simp_all [firstSiteFlippedConfig]
    · rw [ite_eq_right hi0]; simp only [Pi.zero_apply]
      have hne0 : (⟨i.val, by omega⟩ : Fin 8) ≠ 0 := fun h ↦ hi0 (congrArg Fin.val h)
      have hne1 : (⟨i.val + 1, by omega⟩ : Fin 8) ≠ 0 :=
        fun h ↦ Nat.succ_ne_zero i.val (congrArg Fin.val h)
      by_cases hσ : σ = firstSiteFlippedConfig <;> simp_all [firstSiteFlippedConfig]

/-- Diagonal formula `I - Q_e = diag(σ ↦ 0 if σ 2 = σ 3 = σ 4 = σ 5 = 0 else 1)`. -/
private theorem one_sub_evenParityProj_eq_diagonal :
    (1 : Matrix (Fin 8 → Fin 2) (Fin 8 → Fin 2) ℂ) - evenParityProj =
      Matrix.diagonal (fun σ : Fin 8 → Fin 2 ↦
        if σ 2 = 0 ∧ σ 3 = 0 ∧ σ 4 = 0 ∧ σ 5 = 0 then (0 : ℂ) else 1) := by
  rw [evenParityProj_eq_diagonal, ← Matrix.diagonal_one, Matrix.diagonal_sub]
  congr 1; funext σ; split_ifs <;> simp

/-- Shared diagonal covering lower bound `h_0 + (I - Q_e) + h_6 ≥ I - |0⁸⟩⟨0⁸|`. -/
private theorem cover_sub_groundProj_posSemidef :
    (ffRankCounterexample.term 0 + (1 - evenParityProj) +
        ffRankCounterexample.term 6 - P₀).PosSemidef := by
  rw [ffRankCounterexample_term_of_ne_three (i := 0) (by decide),
    one_sub_evenParityProj_eq_diagonal,
    ffRankCounterexample_term_of_ne_three (i := 6) (by decide),
    one_sub_groundStateProj_eq_diagonal, Matrix.diagonal_add, Matrix.diagonal_add,
    Matrix.diagonal_sub]
  refine Matrix.PosSemidef.diagonal fun σ ↦ ?_
  by_cases hσ : σ = zeroConfig
  · subst hσ; simp [zeroConfig]
  · rw [ite_eq_right hσ]; refine sub_nonneg.mpr ?_
    change (1 : ℂ) ≤ (if σ 0 = 0 ∧ σ 1 = 0 then 0 else 1) +
      (if σ 2 = 0 ∧ σ 3 = 0 ∧ σ 4 = 0 ∧ σ 5 = 0 then 0 else 1) +
      (if σ 6 = 0 ∧ σ 7 = 0 then 0 else 1)
    by_cases h0 : σ 0 = 0 ∧ σ 1 = 0
    · by_cases hm : σ 2 = 0 ∧ σ 3 = 0 ∧ σ 4 = 0 ∧ σ 5 = 0
      · by_cases h6 : σ 6 = 0 ∧ σ 7 = 0
        · exact absurd (funext fun v ↦ by fin_cases v <;> tauto) hσ
        · simp [h0, hm, h6]
      · simp only [h0, hm, ↓reduceIte]; split_ifs <;> norm_num
    · simp only [h0, ↓reduceIte]; split_ifs <;> norm_num

/-- Operator lower bound `H ≥ I - |0⁸⟩⟨0⁸|` via `h_2 + h_4 ≥ I - Q_e`
(`eq:ff_rank_hamiltonian_lower_bound`). -/
private theorem hamiltonian_sub_groundProj_posSemidef :
    (ffRankCounterexample.hamiltonian - P₀).PosSemidef := by
  have h24 : (ffRankCounterexample.term 2 + ffRankCounterexample.term 4 -
      (1 - evenParityProj)).PosSemidef := by
    rw [ffRankCounterexample_term_of_ne_three (i := 2) (by decide),
      ffRankCounterexample_term_of_ne_three (i := 4) (by decide),
      one_sub_evenParityProj_eq_diagonal, Matrix.diagonal_add, Matrix.diagonal_sub]
    refine Matrix.PosSemidef.diagonal fun σ ↦ ?_
    by_cases h2 : σ 2 = 0 ∧ σ 3 = 0 <;> by_cases h4 : σ 4 = 0 ∧ σ 5 = 0 <;> simp [h2, h4]
  let h := ffRankCounterexample.term
  have hpsd (i : Fin 7) : (h i).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (isStarProjection_ffRankCounterexample_term i).nonneg
  rw [show ffRankCounterexample.hamiltonian - P₀ =
      (h 0 + (1 - evenParityProj) + h 6 - P₀) + (h 2 + h 4 - (1 - evenParityProj)) +
      h 1 + h 3 + h 5 from by rw [ManyBody.Interaction.hamiltonian, Fin.sum_univ_seven]; abel]
  exact (((cover_sub_groundProj_posSemidef.add h24).add (hpsd 1)).add (hpsd 3)).add (hpsd 5)

/-- Operator lower bound `H'_J ≥ I - |0⁸⟩⟨0⁸|` from `h_0 + (I - Q_e) + h_6 ≥ P₀` and
`I - Q_o ≥ 0`. -/
private theorem truncation_sub_groundProj_posSemidef :
    (physicalFrustrationFreeTruncation ffRankCounterexample 1 7 - P₀).PosSemidef := by
  have hQo : ((1 : Matrix (Fin 8 → Fin 2) (Fin 8 → Fin 2) ℂ) - oddParityProj).PosSemidef := by
    have hP := isStarProjection_regionalTruncationInteraction_term ffRankCounterexample
      isStarProjection_ffRankCounterexample_term 1 7 (.inr 1)
    change IsStarProjection ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 8 → Fin 2)).symm
      (1 - physicalParityProduct _ 1)) at hP
    rw [map_sub, map_one, physicalParityProduct_ffRankCounterexample.2] at hP
    exact Matrix.nonneg_iff_posSemidef.mp hP.nonneg
  rw [show physicalFrustrationFreeTruncation ffRankCounterexample 1 7 - P₀ =
      (ffRankCounterexample.term 0 + (1 - evenParityProj) + ffRankCounterexample.term 6 - P₀) +
      (1 - oddParityProj) from by
        rw [physicalFrustrationFreeTruncation_ffRankCounterexample_eq]; abel]
  exact cover_sub_groundProj_posSemidef.add hQo

/-- Shared characterization of unique ground state `|0⁸⟩` and exact spectral gap `1`. -/
private theorem unique_groundState_and_exact_gap_one
    {H : Matrix (Fin 8 → Fin 2) (Fin 8 → Fin 2) ℂ}
    (h0 : H *ᵥ WithLp.ofLp ffRankCounterexampleGroundState = 0)
    (hpsd : (H - P₀).PosSemidef)
    (h1 : H *ᵥ WithLp.ofLp firstSiteFlippedState = WithLp.ofLp firstSiteFlippedState) :
    ManyBody.groundSpace H 0 = Submodule.span ℂ {ffRankCounterexampleGroundState} ∧
      ∀ Δ : ℝ, ManyBody.IsGapped H 0 Δ ↔ Δ ≤ 1 := by
  have hiff := (ManyBody.isGapped_and_groundSpace_eq_span_iff (H := H) (E₀ := 0) (Δ := 1)
    zero_lt_one ffRankCounterexampleGroundState).mp
    ⟨norm_ffRankCounterexampleGroundState, by
      rw [Complex.ofReal_zero, zero_smul]; apply WithLp.ofLp_injective 2
      simpa [Matrix.ofLp_toEuclideanCLM] using h0, by simpa using hpsd⟩
  refine ⟨hiff.2.2.2, fun Δ ↦ ⟨fun hΔ ↦ ?_, fun hle ↦ hiff.2.2.1.mono hle⟩⟩
  have hev : Module.End.HasEigenvalue (Matrix.toEuclideanLin H) (1 : ℂ) :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨by
      rw [Module.End.mem_eigenspace_iff, one_smul]
      exact WithLp.ofLp_injective 2 (by simpa [Matrix.toLpLin_apply] using h1), fun heq ↦ by
      have hn : ‖firstSiteFlippedState‖ = 1 := by simp [firstSiteFlippedState]
      simp [heq] at hn⟩
  rcases hΔ.2 (1 : ℂ) hev with h10 | hle
  · norm_num at h10
  · exact_mod_cast (by simpa using hle : ((Δ : ℝ) : ℂ) ≤ ((1 : ℝ) : ℂ))

/-- The zero space of `ffRankCounterexample` is nontrivial (it contains `|0⁸⟩`). -/
private theorem zeroSpace_ffRankCounterexample_ne_bot :
    ffRankCounterexample.zeroSpace ≠ ⊥ := fun hbot ↦ by
  have hmem : ffRankCounterexampleGroundState ∈ ffRankCounterexample.zeroSpace :=
    ManyBody.Interaction.mem_zeroSpace_iff.mpr ffRankCounterexample_term_mulVec_zeroConfig
  rw [hbot, Submodule.mem_bot] at hmem
  simpa [hmem] using norm_ffRankCounterexampleGroundState

/-- Unique ground state `|0⁸⟩` and exact spectral gap `1` for `H`. -/
private theorem hamiltonian_groundState_and_gap :
    ManyBody.groundSpace ffRankCounterexample.hamiltonian 0 =
        Submodule.span ℂ {ffRankCounterexampleGroundState} ∧
      ∀ Δ : ℝ, ManyBody.IsGapped ffRankCounterexample.hamiltonian 0 Δ ↔ Δ ≤ 1 := by
  refine unique_groundState_and_exact_gap_one ?_ hamiltonian_sub_groundProj_posSemidef ?_
  · rw [ManyBody.Interaction.hamiltonian, Matrix.sum_mulVec]
    exact Finset.sum_eq_zero fun i _ ↦ ffRankCounterexample_term_mulVec_zeroConfig i
  · rw [ManyBody.Interaction.hamiltonian, Matrix.sum_mulVec, Fin.sum_univ_seven]
    simp [ffRankCounterexample_term_mulVec_firstSiteFlipped]

/-- Unique ground state `|0⁸⟩` and exact spectral gap `1` for `H'_J`. -/
private theorem truncation_groundState_and_gap :
    ManyBody.groundSpace (physicalFrustrationFreeTruncation ffRankCounterexample 1 7) 0 =
        Submodule.span ℂ {ffRankCounterexampleGroundState} ∧
      ∀ Δ : ℝ, ManyBody.IsGapped (physicalFrustrationFreeTruncation ffRankCounterexample 1 7) 0 Δ ↔
        Δ ≤ 1 := by
  have htrunc {v : (Fin 8 → Fin 2) → ℂ} (hv : ∀ i : Fin 7, i.val ≠ 0 →
      ffRankCounterexample.term i *ᵥ v = 0) :
      physicalFrustrationFreeTruncation ffRankCounterexample 1 7 *ᵥ v =
        ffRankCounterexample.term 0 *ᵥ v := by
    have hfix (i : Fin 7) (hi : i.val ≠ 0) :
        ((1 : Matrix (Fin 8 → Fin 2) (Fin 8 → Fin 2) ℂ) - ffRankCounterexample.term i) *ᵥ v = v :=
      by rw [Matrix.sub_mulVec, Matrix.one_mulVec, hv i hi, sub_zero]
    rw [physicalFrustrationFreeTruncation_ffRankCounterexample_eq, Matrix.add_mulVec,
      Matrix.add_mulVec, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      evenParityProj, oddParityProj, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hfix 2 (by decide), hfix 4 (by decide), hfix 1 (by decide),
      hfix 3 (by decide), hfix 5 (by decide), hv 6 (by decide)]; simp
  refine unique_groundState_and_exact_gap_one ?_ truncation_sub_groundProj_posSemidef ?_
  · rw [htrunc fun i _ ↦ ffRankCounterexample_term_mulVec_zeroConfig i,
      ffRankCounterexample_term_mulVec_zeroConfig 0]
  · rw [htrunc fun i hi ↦ by rw [ffRankCounterexample_term_mulVec_firstSiteFlipped i,
      ite_eq_right hi], ffRankCounterexample_term_mulVec_firstSiteFlipped 0]; simp

/-- The eight-qubit interaction `ffRankCounterexample` is frustration free. See
`docs/paper-gaps/alvv16_frustration_free_truncation_rank.tex`, Section 2. -/
theorem isFrustrationFree_ffRankCounterexample : ffRankCounterexample.IsFrustrationFree :=
  ManyBody.Interaction.isFrustrationFree_of_zeroSpace_ne_bot
    (fun i ↦ Matrix.nonneg_iff_posSemidef.mp (isStarProjection_ffRankCounterexample_term i).nonneg)
    zeroSpace_ffRankCounterexample_ne_bot

/-- The ground space of `ffRankCounterexample.hamiltonian` at energy `0` is spanned by `|0⁸⟩`. See
`docs/paper-gaps/alvv16_frustration_free_truncation_rank.tex`, Section 2. -/
theorem groundSpace_ffRankCounterexample :
    ManyBody.groundSpace ffRankCounterexample.hamiltonian 0 =
      Submodule.span ℂ {ffRankCounterexampleGroundState} :=
  hamiltonian_groundState_and_gap.1

/-- `ffRankCounterexample.hamiltonian` has exact spectral gap `1` (`IsGapped H 0 Δ ↔ Δ ≤ 1`). See
`docs/paper-gaps/alvv16_frustration_free_truncation_rank.tex`, Section 2. -/
theorem isGapped_ffRankCounterexample_iff (Δ : ℝ) :
    ManyBody.IsGapped ffRankCounterexample.hamiltonian 0 Δ ↔ Δ ≤ 1 :=
  hamiltonian_groundState_and_gap.2 Δ

/-- The regional truncation interaction on `J = [1, 7)` is frustration free. See
`docs/paper-gaps/alvv16_frustration_free_truncation_rank.tex`, Section 2. -/
theorem isFrustrationFree_regionalTruncationInteraction_ffRankCounterexample :
    (regionalTruncationInteraction ffRankCounterexample 1 7).IsFrustrationFree := by
  refine ManyBody.Interaction.isFrustrationFree_of_zeroSpace_ne_bot
    (fun j ↦ Matrix.nonneg_iff_posSemidef.mp
      (isStarProjection_regionalTruncationInteraction_term ffRankCounterexample
        isStarProjection_ffRankCounterexample_term 1 7 j).nonneg) ?_
  rw [zeroSpace_regionalTruncationInteraction ffRankCounterexample
    isStarProjection_ffRankCounterexample_term 1 7]
  exact zeroSpace_ffRankCounterexample_ne_bot

/-- The ground space of `H'_J` at energy `0` is spanned by `|0⁸⟩`. See
`docs/paper-gaps/alvv16_frustration_free_truncation_rank.tex`, Section 2. -/
theorem groundSpace_physicalFrustrationFreeTruncation_ffRankCounterexample :
    ManyBody.groundSpace (physicalFrustrationFreeTruncation ffRankCounterexample 1 7) 0 =
      Submodule.span ℂ {ffRankCounterexampleGroundState} :=
  truncation_groundState_and_gap.1

/-- `H'_J` on `J = [1, 7)` has exact spectral gap `1` (`IsGapped H'_J 0 Δ ↔ Δ ≤ 1`). See
`docs/paper-gaps/alvv16_frustration_free_truncation_rank.tex`, Section 2. -/
theorem isGapped_physicalFrustrationFreeTruncation_ffRankCounterexample_iff (Δ : ℝ) :
    ManyBody.IsGapped (physicalFrustrationFreeTruncation ffRankCounterexample 1 7) 0 Δ ↔ Δ ≤ 1 :=
  truncation_groundState_and_gap.2 Δ

end GroundStateAndGap

section BipartiteRank

/-- If a bipartite matrix `M = ∑ t, A t ⊗ₖ B t` admits a product decomposition whose left
factors `A` and right factors `B` are both linearly independent over `ℂ`, then its
operator-Schmidt rank is at least `Fintype.card ι`.

Upstreamed over arbitrary `[Field R]` in `LionSR/QICLean#1412`; tracked for deduplication
on the next QICLean bump in `#11178`. -/
theorem card_le_operatorSchmidtRank_of_linearIndependent
    {m n ι : Type*} [Fintype m] [Finite n] [Fintype ι] {M : Matrix (m × n) (m × n) ℂ}
    {A : ι → Matrix m m ℂ} {B : ι → Matrix n n ℂ}
    (hM : M = ∑ t, A t ⊗ₖ B t) (hA : LinearIndependent ℂ A) (hB : LinearIndependent ℂ B) :
    Fintype.card ι ≤ Matrix.operatorSchmidtRank M := by
  classical
  have hmem (t₀ : ι) : B t₀ ∈ LinearMap.range (Matrix.operatorSchmidtMap M) := by
    obtain ⟨g, hg⟩ := ((Module.Basis.span hA).coord t₀).exists_extend
    let X : Matrix m m ℂ := fun i j ↦ g (Matrix.single i j 1)
    refine ⟨X, ?_⟩
    have hgY (Y : Matrix m m ℂ) : g Y = ∑ ij : m × m, X ij.1 ij.2 * Y ij.1 ij.2 := by
      have hdecomp : Y = ∑ ij : m × m, Y ij.1 ij.2 • Matrix.single ij.1 ij.2 (1 : ℂ) := by
        ext a b; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
        rw [Finset.sum_eq_single (a, b) (fun ⟨i, j⟩ _ hne ↦ by
            simp [show ¬(i = a ∧ j = b) from fun ⟨hi, hj⟩ ↦ hne (Prod.ext hi hj)])
          (fun h ↦ False.elim (h (Finset.mem_univ _)))]; simp
      conv_lhs => rw [hdecomp]
      simp only [map_sum, map_smul, smul_eq_mul, X]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hblock (i j : m) : Matrix.operatorBlock M i j = ∑ t, A t i j • B t := by
      ext k l; simp [hM, Matrix.operatorBlock, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    calc
      Matrix.operatorSchmidtMap M X
        = ∑ t, g (A t) • B t := by
          simp only [Matrix.operatorSchmidtMap_apply, hblock, Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun t _ ↦ by rw [← Finset.sum_smul, hgY (A t)]
      _ = ∑ t, (if t = t₀ then (1 : ℂ) else 0) • B t := Finset.sum_congr rfl fun t _ ↦ by
          have h1 := LinearMap.congr_fun hg (Module.Basis.span hA t)
          rw [LinearMap.comp_apply, Submodule.coe_subtype, Module.Basis.coord_apply,
            Module.Basis.repr_self, Module.Basis.span_apply, Finsupp.single_apply, eq_comm] at h1
          rw [h1]
      _ = B t₀ := by simp
  let B' : ι → LinearMap.range (Matrix.operatorSchmidtMap M) := fun t ↦ ⟨B t, hmem t⟩
  exact (hB.of_comp (LinearMap.range (Matrix.operatorSchmidtMap M)).subtype
    (v := B')).fintype_card_le_finrank

/-- Equivalence identifying configurations on `[0, 4)` with `Fin 4 → Fin 2`. -/
private def leftHalfEquiv :
    ManyBody.RegionConfig (fun _ : Fin 8 ↦ Fin 2) (interval 8 0 4) ≃ (Fin 4 → Fin 2) where
  toFun x i := x ⟨⟨i.val, by omega⟩, by simp [mem_interval]⟩
  invFun a v := a ⟨v.1.val, by have := (mem_interval.mp v.2).2; omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence identifying configurations on `[4, 8)` with `Fin 4 → Fin 2`. -/
private def rightHalfEquiv :
    ManyBody.ComplConfig (fun _ : Fin 8 ↦ Fin 2) (interval 8 0 4) ≃ (Fin 4 → Fin 2) where
  toFun y j := y ⟨⟨j.val + 4, by omega⟩, by simp [mem_interval]⟩
  invFun b v := b ⟨v.1.val - 4, by
    have hv := v.2; simp only [mem_interval, Nat.zero_le, true_and, not_lt] at hv; omega⟩
  left_inv y := by
    funext ⟨⟨v, hv8⟩, hv⟩
    exact congrArg y (Subtype.ext (Fin.ext (Nat.sub_add_cancel (by simpa [mem_interval] using hv))))
  right_inv b := by funext ⟨j, hj⟩; simp

/-- Equivalence splitting `Fin 8 → Fin 2` across cut `4` into left and right four-qubit halves. -/
private noncomputable def splitFourEquiv :
    (Fin 8 → Fin 2) ≃ (Fin 4 → Fin 2) × (Fin 4 → Fin 2) :=
  (ManyBody.cutEquiv (fun _ : Fin 8 ↦ Fin 2) (interval 8 0 4)).trans
    (leftHalfEquiv.prodCongr rightHalfEquiv)

/-- Evaluation of `splitFourEquiv.symm (a, b)` on sites `0, …, 7`. -/
private theorem splitFourEquiv_symm_apply (a b : Fin 4 → Fin 2) (v : Fin 8) :
    splitFourEquiv.symm (a, b) v =
      if hv : v.val < 4 then a ⟨v.val, hv⟩ else b ⟨v.val - 4, by omega⟩ := by
  change (ManyBody.cutEquiv (fun _ : Fin 8 ↦ Fin 2) (interval 8 0 4)).symm
    (leftHalfEquiv.symm a, rightHalfEquiv.symm b) v = _
  by_cases hv : v.val < 4
  · rw [dite_eq_left hv, ManyBody.cutEquiv_symm_apply_mem _ _ (by simp [mem_interval, hv])]; rfl
  · rw [dite_eq_right hv, ManyBody.cutEquiv_symm_apply_not_mem _ _ (by simp [mem_interval, hv])]
    rfl

/-- Single-qubit Pauli `X` matrix (`eq:ff_rank_two_qubit_matrices`). -/
private def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Single-qubit skew-symmetric matrix `W = i Y` (`eq:ff_rank_two_qubit_matrices`). -/
private def pauliW : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

/-- Single-qubit Pauli `Z` matrix (`eq:ff_rank_two_qubit_matrices`). -/
private def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Entrywise identity `I - |ψ⁻⟩⟨ψ⁻| = (3 I⊗I + X⊗X - W⊗W + Z⊗Z) / 4`
(`eq:ff_rank_singlet_complement`). -/
private theorem one_sub_twoQubitSingletProj_apply (a a' b b' : Fin 2) :
    ((1 : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) - twoQubitSingletProj) ![a, b] ![a', b'] =
      (3 / 4 : ℂ) * ((1 : Matrix (Fin 2) (Fin 2) ℂ) a a' * (1 : Matrix (Fin 2) (Fin 2) ℂ) b b') +
      (1 / 4 : ℂ) * (pauliX a a' * pauliX b b') -
      (1 / 4 : ℂ) * (pauliW a a' * pauliW b b') +
      (1 / 4 : ℂ) * (pauliZ a a' * pauliZ b b') := by
  fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;>
    simp [Matrix.sub_apply, twoQubitSingletProj, singletAmp, pauliX, pauliW, pauliZ] <;>
    norm_num

/-- Left four-qubit operator `E_{L,σ} = I ⊗ p ⊗ p ⊗ σ`. -/
private def leftOddFactor (σ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 4 → Fin 2) (Fin 4 → Fin 2) ℂ :=
  fun a a' ↦ if a 0 = a' 0 ∧ a 1 = 0 ∧ a' 1 = 0 ∧ a 2 = 0 ∧ a' 2 = 0 then σ (a 3) (a' 3) else 0

/-- Right four-qubit operator `E_{R,σ} = σ ⊗ p ⊗ p ⊗ I`. -/
private def rightOddFactor (σ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 4 → Fin 2) (Fin 4 → Fin 2) ℂ :=
  fun b b' ↦ if b 1 = 0 ∧ b' 1 = 0 ∧ b 2 = 0 ∧ b' 2 = 0 ∧ b 3 = b' 3 then σ (b 0) (b' 0) else 0

/-- Ordered seven-element left family `(E_{L,I}, E_{L,X}, E_{L,W}, E_{L,Z}, O_L, 2I + B_L, I)`
(`eq:ff_rank_seven`). -/
private def leftFactors : Fin 7 → Matrix (Fin 4 → Fin 2) (Fin 4 → Fin 2) ℂ
  | ⟨0, _⟩ => leftOddFactor 1
  | ⟨1, _⟩ => leftOddFactor pauliX
  | ⟨2, _⟩ => leftOddFactor pauliW
  | ⟨3, _⟩ => leftOddFactor pauliZ
  | ⟨4, _⟩ => Matrix.diagonal fun a ↦ if a 2 = 0 ∧ a 3 = 0 then (1 : ℂ) else 0
  | ⟨5, _⟩ => (2 : ℂ) • (1 : Matrix (Fin 4 → Fin 2) (Fin 4 → Fin 2) ℂ) +
      Matrix.diagonal fun a ↦ if a 0 = 0 ∧ a 1 = 0 then (0 : ℂ) else 1
  | ⟨6, _⟩ => 1

/-- Ordered seven-element right family `(E_{R,I}, E_{R,X}, E_{R,W}, E_{R,Z}, O_R, I, B_R)`
(`eq:ff_rank_seven`). -/
private def rightFactors : Fin 7 → Matrix (Fin 4 → Fin 2) (Fin 4 → Fin 2) ℂ
  | ⟨0, _⟩ => rightOddFactor 1
  | ⟨1, _⟩ => rightOddFactor pauliX
  | ⟨2, _⟩ => rightOddFactor pauliW
  | ⟨3, _⟩ => rightOddFactor pauliZ
  | ⟨4, _⟩ => Matrix.diagonal fun b ↦ if b 0 = 0 ∧ b 1 = 0 then (1 : ℂ) else 0
  | ⟨5, _⟩ => 1
  | ⟨6, _⟩ => Matrix.diagonal fun b ↦ if b 2 = 0 ∧ b 3 = 0 then (0 : ℂ) else 1

/-- Nonzero scalar coefficients `(-3/4, -1/4, 1/4, -1/4, -1, 1, 1)` of `eq:ff_rank_seven`. -/
private noncomputable def rankCoeff : Fin 7 → ℂ
  | ⟨0, _⟩ => -(3 / 4 : ℂ)
  | ⟨1, _⟩ => -(1 / 4 : ℂ)
  | ⟨2, _⟩ => (1 / 4 : ℂ)
  | ⟨3, _⟩ => -(1 / 4 : ℂ)
  | ⟨4, _⟩ => -1
  | ⟨5, _⟩ => 1
  | ⟨6, _⟩ => 1

/-- A product-factorizing diagonal matrix becomes a Kronecker product after `splitFourEquiv`. -/
private theorem diagonal_reindex_splitFourEquiv
    (d : (Fin 8 → Fin 2) → ℂ) (dL dR : (Fin 4 → Fin 2) → ℂ)
    (h : ∀ a b, d (splitFourEquiv.symm (a, b)) = dL a * dR b) :
    (Matrix.diagonal d).reindex splitFourEquiv splitFourEquiv =
      Matrix.diagonal dL ⊗ₖ Matrix.diagonal dR := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diagonal_apply,
    Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases ha : a = a' <;> by_cases hb : b = b' <;> simp_all

/-- In split four-qubit coordinates, `Q_o` expands into the four `E_{L,σ} ⊗ E_{R,σ}` terms. -/
private theorem oddParityProj_reindex_splitFourEquiv :
    oddParityProj.reindex splitFourEquiv splitFourEquiv =
      (3 / 4 : ℂ) • (leftOddFactor 1 ⊗ₖ rightOddFactor 1) +
      (1 / 4 : ℂ) • (leftOddFactor pauliX ⊗ₖ rightOddFactor pauliX) -
      (1 / 4 : ℂ) • (leftOddFactor pauliW ⊗ₖ rightOddFactor pauliW) +
      (1 / 4 : ℂ) • (leftOddFactor pauliZ ⊗ₖ rightOddFactor pauliZ) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, oddParityProj,
    one_sub_ffRankCounterexample_term_of_ne_three (i := 5) (by decide),
    one_sub_ffRankCounterexample_term_of_ne_three (i := 1) (by decide),
    Matrix.mul_diagonal, Matrix.diagonal_mul]
  set σ := splitFourEquiv.symm (a, b); set τ := splitFourEquiv.symm (a', b')
  have hs := splitFourEquiv_symm_apply
  let pL := a 0 = a' 0 ∧ a 1 = 0 ∧ a' 1 = 0 ∧ a 2 = 0 ∧ a' 2 = 0
  let pR := b 1 = 0 ∧ b' 1 = 0 ∧ b 2 = 0 ∧ b' 2 = 0 ∧ b 3 = b' 3
  have hLmask : (∀ v : Fin 8, v ≠ 3 → v ≠ 4 → σ v = τ v) ∧
      (b 1 = 0 ∧ b 2 = 0) ∧ (a' 1 = 0 ∧ a' 2 = 0) ↔ pL ∧ pR := by
    refine ⟨fun ⟨h, ⟨hb1, hb2⟩, ⟨ha1', ha2'⟩⟩ ↦ ?_,
      fun ⟨⟨e0, ha1, ha1', ha2, ha2'⟩, ⟨hb1, hb1', hb2, hb2', e7⟩⟩ ↦
        ⟨fun v hv3 hv4 ↦ by fin_cases v <;> simp_all [σ, τ], ⟨hb1, hb2⟩, ⟨ha1', ha2'⟩⟩⟩
    have e1 : a 1 = a' 1 := by simpa [σ, τ, hs] using h 1 (by decide) (by decide)
    have e2 : a 2 = a' 2 := by simpa [σ, τ, hs] using h 2 (by decide) (by decide)
    have e5 : b 1 = b' 1 := by simpa [σ, τ, hs] using h 5 (by decide) (by decide)
    have e6 : b 2 = b' 2 := by simpa [σ, τ, hs] using h 6 (by decide) (by decide)
    exact ⟨⟨by simpa [σ, τ, hs] using h 0 (by decide) (by decide), e1.trans ha1', ha1',
      e2.trans ha2', ha2'⟩, ⟨hb1, e5.symm.trans hb1, hb2, e6.symm.trans hb2,
      by simpa [σ, τ, hs] using h 7 (by decide) (by decide)⟩⟩
  by_cases hmask : pL ∧ pR
  · obtain ⟨hout, hb12, ha12'⟩ := hLmask.mpr hmask
    have huσ : (fun u : Fin 2 ↦ σ ⟨3 + u.val, by omega⟩) = ![a 3, b 0] := by
      funext u; fin_cases u <;> simp [σ, hs]
    have huτ : (fun u : Fin 2 ↦ τ ⟨3 + u.val, by omega⟩) = ![a' 3, b' 0] := by
      funext u; fin_cases u <;> simp [τ, hs]
    have heq_cfg : (σ = τ) ↔ (![a 3, b 0] : Fin 2 → Fin 2) = ![a' 3, b' 0] :=
      ⟨fun h ↦ by rw [← huσ, ← huτ, h], fun h ↦ funext fun v ↦ by
        fin_cases v <;> first
          | exact hout _ (by decide) (by decide)
          | simpa [σ, τ, hs] using congrFun h 0
          | simpa [σ, τ, hs] using congrFun h 1⟩
    have hmid := one_sub_twoQubitSingletProj_apply (a 3) (a' 3) (b 0) (b' 0)
    rw [Matrix.sub_apply, Matrix.one_apply] at hmid
    rw [ite_eq_left (by simpa [σ, hs] using hb12), ite_eq_left (by simpa [τ, hs] using ha12'),
      one_mul, mul_one, Matrix.sub_apply, Matrix.one_apply, ffRankCounterexample_term_three_apply,
      ite_eq_left hout, huσ, huτ]
    simp only [heq_cfg]; rw [hmid]; dsimp only [pL, pR] at hmask
    simp [leftOddFactor, rightOddFactor, hmask.1, hmask.2]
  · have hzero (s : Matrix (Fin 2) (Fin 2) ℂ) :
        (leftOddFactor s ⊗ₖ rightOddFactor s) (a, b) (a', b') = 0 := by
      simp only [Matrix.kroneckerMap_apply, leftOddFactor, rightOddFactor]
      split_ifs with hL hR
      · exact absurd ⟨hL, hR⟩ hmask
      all_goals simp
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hzero,
      mul_zero, add_zero, sub_zero]
    by_cases h56 : b 1 = 0 ∧ b 2 = 0
    · by_cases h12 : a' 1 = 0 ∧ a' 2 = 0
      · have hdiff : ¬(∀ v : Fin 8, v ≠ 3 → v ≠ 4 → σ v = τ v) :=
          fun hout ↦ hmask (hLmask.mp ⟨hout, h56, h12⟩)
        have hne : σ ≠ τ := fun h ↦ hdiff fun v _ _ ↦ congrFun h v
        simp [hne, ffRankCounterexample_term_three_apply, hdiff]
      · rw [ite_eq_left (by simpa [σ, hs] using h56),
          ite_eq_right (by simpa [τ, hs] using h12), mul_zero]
    · rw [ite_eq_right (by simpa [σ, hs] using h56), zero_mul, zero_mul]

/-- Exact seven-term bipartite decomposition of `H'_J` across cut `4` (`eq:ff_rank_seven`). -/
private theorem truncation_reindex_splitFourEquiv :
    (physicalFrustrationFreeTruncation ffRankCounterexample 1 7).reindex
        splitFourEquiv splitFourEquiv =
      ∑ t : Fin 7, (rankCoeff t • leftFactors t) ⊗ₖ rightFactors t := by
  have h0 : (ffRankCounterexample.term 0).reindex splitFourEquiv splitFourEquiv =
      (Matrix.diagonal fun a : Fin 4 → Fin 2 ↦ if a 0 = 0 ∧ a 1 = 0 then (0 : ℂ) else 1) ⊗ₖ
        (1 : Matrix (Fin 4 → Fin 2) (Fin 4 → Fin 2) ℂ) := by
    rw [ffRankCounterexample_term_of_ne_three (i := 0) (by decide), ← Matrix.diagonal_one]
    exact diagonal_reindex_splitFourEquiv _ _ _ fun a b ↦ by simp [splitFourEquiv_symm_apply]
  have h6 : (ffRankCounterexample.term 6).reindex splitFourEquiv splitFourEquiv =
      (1 : Matrix (Fin 4 → Fin 2) (Fin 4 → Fin 2) ℂ) ⊗ₖ rightFactors 6 := by
    rw [ffRankCounterexample_term_of_ne_three (i := 6) (by decide), ← Matrix.diagonal_one]
    exact diagonal_reindex_splitFourEquiv _ _ _ fun a b ↦ by simp [splitFourEquiv_symm_apply]
  have hQe : evenParityProj.reindex splitFourEquiv splitFourEquiv =
      leftFactors 4 ⊗ₖ rightFactors 4 := by
    rw [evenParityProj_eq_diagonal]
    refine diagonal_reindex_splitFourEquiv _ _ _ fun a b ↦ ?_
    simp only [splitFourEquiv_symm_apply]
    by_cases h2 : a 2 = 0 <;> by_cases h3 : a 3 = 0 <;>
      by_cases h0 : b 0 = 0 <;> by_cases h1 : b 1 = 0 <;> simp [h2, h3, h0, h1]
  change (Matrix.reindexAlgEquiv ℂ ℂ splitFourEquiv)
    (physicalFrustrationFreeTruncation ffRankCounterexample 1 7) = _
  rw [physicalFrustrationFreeTruncation_ffRankCounterexample_eq, map_add, map_add, map_add,
    map_sub, map_sub, map_one, Matrix.coe_reindexAlgEquiv, h0, h6, hQe,
    oddParityProj_reindex_splitFourEquiv, ← Matrix.one_kronecker_one, Fin.sum_univ_seven]
  simp only [rankCoeff, leftFactors, rightFactors, Matrix.smul_kronecker, Matrix.add_kronecker,
    one_smul, neg_smul]
  ext ⟨a, b⟩ ⟨a', b'⟩; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply]; ring

/-- Evaluate a seven-term linear combination of matrices at entry `(x, y)`. -/
private theorem sum_fin7_smul_apply {α : Type*} {F : Fin 7 → Matrix α α ℂ} {c : Fin 7 → ℂ}
    (hc : ∑ t : Fin 7, c t • F t = 0) (x y : α) :
    c 0 * F 0 x y + c 1 * F 1 x y + c 2 * F 2 x y + c 3 * F 3 x y +
      c 4 * F 4 x y + c 5 * F 5 x y + c 6 * F 6 x y = 0 := by
  have h := congrFun (congrFun hc x) y; rw [Matrix.sum_apply, Fin.sum_univ_seven] at h
  simpa [Matrix.smul_apply, smul_eq_mul, add_assoc] using h

/-- The seven left factors are linearly independent over `ℂ` (`eq:ff_rank_left_entries`). -/
private theorem linearIndependent_leftFactors : LinearIndependent ℂ leftFactors := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  let e := sum_fin7_smul_apply hc
  have h00 := e ![0, 0, 0, 0] ![0, 0, 0, 0]; have h01 := e ![0, 0, 0, 0] ![0, 0, 0, 1]
  have h10 := e ![0, 0, 0, 1] ![0, 0, 0, 0]; have h11 := e ![0, 0, 0, 1] ![0, 0, 0, 1]
  have h44 := e ![0, 1, 0, 0] ![0, 1, 0, 0]; have h22 := e ![0, 0, 1, 0] ![0, 0, 1, 0]
  have h55 := e ![0, 1, 0, 1] ![0, 1, 0, 1]
  simp only [leftFactors, leftOddFactor, pauliX, pauliW, pauliZ, Matrix.add_apply,
    Matrix.smul_apply, Matrix.diagonal_apply, Matrix.one_apply,
    show (![0, 0, 0, 0] : Fin 4 → Fin 2) ≠ ![0, 0, 0, 1] by decide,
    show (![0, 0, 0, 1] : Fin 4 → Fin 2) ≠ ![0, 0, 0, 0] by decide]
    at h00 h01 h10 h11 h44 h22 h55
  norm_num at h00 h01 h10 h11 h44 h22 h55
  intro t; fin_cases t
  · change c 0 = 0; linear_combination (h00 + h11 - h44 - 2 * h22 + h55) / 2
  · change c 1 = 0; linear_combination (h01 + h10) / 2
  · change c 2 = 0; linear_combination (h01 - h10) / 2
  · change c 3 = 0; linear_combination (h00 - h11 - h44 + h55) / 2
  · change c 4 = 0; linear_combination h44 - h55
  · change c 5 = 0; linear_combination h55 - h22
  · change c 6 = 0; linear_combination 3 * h22 - 2 * h55

/-- The seven right factors are linearly independent over `ℂ` (`eq:ff_rank_right_entries`). -/
private theorem linearIndependent_rightFactors : LinearIndependent ℂ rightFactors := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  let e := sum_fin7_smul_apply hc
  have h00 := e ![0, 0, 0, 0] ![0, 0, 0, 0]; have h08 := e ![0, 0, 0, 0] ![1, 0, 0, 0]
  have h80 := e ![1, 0, 0, 0] ![0, 0, 0, 0]; have h88 := e ![1, 0, 0, 0] ![1, 0, 0, 0]
  have h22 := e ![0, 0, 1, 0] ![0, 0, 1, 0]; have h44 := e ![0, 1, 0, 0] ![0, 1, 0, 0]
  have h11 := e ![0, 0, 0, 1] ![0, 0, 0, 1]
  simp only [rightFactors, rightOddFactor, pauliX, pauliW, pauliZ, Matrix.diagonal_apply,
    Matrix.one_apply,
    show (![0, 0, 0, 0] : Fin 4 → Fin 2) ≠ ![1, 0, 0, 0] by decide,
    show (![1, 0, 0, 0] : Fin 4 → Fin 2) ≠ ![0, 0, 0, 0] by decide]
    at h00 h08 h80 h88 h22 h44 h11
  norm_num at h00 h08 h80 h88 h22 h44 h11
  intro t; fin_cases t
  · change c 0 = 0; linear_combination (h88 + h11 - h22 - h44) / 2
  · change c 1 = 0; linear_combination (h08 + h80) / 2
  · change c 2 = 0; linear_combination (h08 - h80) / 2
  · change c 3 = 0; linear_combination (h11 - h88 - h22 + h44) / 2
  · change c 4 = 0; linear_combination h22 - h44 - h11 + h00
  · exact h44
  · change c 6 = 0; linear_combination h11 - h00

/-- **Exact operator Schmidt rank seven across cut `4`.** The regional frustration-free truncation
of `ffRankCounterexample` on `[1, 7)` has operator Schmidt rank exactly `7` across cut `4`,
saturating `operatorSchmidtRank_physicalFrustrationFreeTruncation_le` (`2² + 3 = 7`) and refuting
the printed `2² + 2 = 6` in ALVV16, arXiv:1602.08828v2, `thm:FF-tH`, item 2, lines 1543–1568. See
`docs/paper-gaps/alvv16_frustration_free_truncation_rank.tex`, Section 3. -/
theorem operatorSchmidtRank_physicalFrustrationFreeTruncation_ffRankCounterexample :
    Matrix.operatorSchmidtRank
      (ManyBody.cutOperator (X := fun _ ↦ Fin 2) (interval 8 0 4)
        (physicalFrustrationFreeTruncation ffRankCounterexample 1 7)) = 7 := by
  refine le_antisymm
    (operatorSchmidtRank_physicalFrustrationFreeTruncation_le ffRankCounterexample 1 7 4) ?_
  rw [← Matrix.operatorSchmidtRank_reindex_prodCongr _ leftHalfEquiv rightHalfEquiv]
  change 7 ≤ Matrix.operatorSchmidtRank
    ((physicalFrustrationFreeTruncation ffRankCounterexample 1 7).reindex
      splitFourEquiv splitFourEquiv)
  have hscaled : LinearIndependent ℂ (fun t : Fin 7 ↦ rankCoeff t • leftFactors t) :=
    Fintype.linearIndependent_iff.mpr fun c hc t ↦
      (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp linearIndependent_leftFactors
        (fun t ↦ c t * rankCoeff t) (by simpa only [mul_smul] using hc) t)).resolve_right
        (by fin_cases t <;> norm_num [rankCoeff])
  simpa only [Fintype.card_fin] using
    card_le_operatorSchmidtRank_of_linearIndependent
      truncation_reindex_splitFourEquiv hscaled linearIndependent_rightFactors

end BipartiteRank

section Refutation

/-- **Refutation of the printed `d² + 2` truncation-rank bound.** There exists a frustration-free
nearest-neighbour projection chain on `8` qubits (`q = 2`) whose bond terms are nonzero orthogonal
projections of operator norm `1`, with unique ground state and exact spectral gap `1` both before
and after regional truncation on `[1, 7)`, such that the truncated Hamiltonian has operator
Schmidt rank strictly greater than `2² + 2` across cut `4`. This refutes ALVV16,
arXiv:1602.08828v2, `thm:FF-tH`, item 2, lines 1543–1568; see
`docs/paper-gaps/alvv16_frustration_free_truncation_rank.tex`. -/
theorem exists_physicalFrustrationFreeTruncation_rank_gt_sq_add_two :
    ∃ (Φ : ManyBody.BondInteraction 8 2) (Ω : EuclideanSpace ℂ (Fin 8 → Fin 2)),
      (∀ i, IsStarProjection (Φ.term i) ∧ Φ.term i ≠ 0 ∧ ‖Φ.term i‖ = 1) ∧
      Φ.IsFrustrationFree ∧
      (regionalTruncationInteraction Φ 1 7).IsFrustrationFree ∧
      ‖Ω‖ = 1 ∧
      ManyBody.groundSpace Φ.hamiltonian 0 = Submodule.span ℂ {Ω} ∧
      ManyBody.groundSpace (physicalFrustrationFreeTruncation Φ 1 7) 0 =
        Submodule.span ℂ {Ω} ∧
      (∀ Δ : ℝ, ManyBody.IsGapped Φ.hamiltonian 0 Δ ↔ Δ ≤ 1) ∧
      (∀ Δ : ℝ, ManyBody.IsGapped (physicalFrustrationFreeTruncation Φ 1 7) 0 Δ ↔ Δ ≤ 1) ∧
      2 ^ 2 + 2 < Matrix.operatorSchmidtRank
        (ManyBody.cutOperator (X := fun _ ↦ Fin 2) (interval 8 0 4)
          (physicalFrustrationFreeTruncation Φ 1 7)) := by
  refine ⟨ffRankCounterexample, ffRankCounterexampleGroundState,
    fun i ↦ ⟨isStarProjection_ffRankCounterexample_term i,
      ffRankCounterexample_term_ne_zero i, norm_ffRankCounterexample_term i⟩,
    isFrustrationFree_ffRankCounterexample,
    isFrustrationFree_regionalTruncationInteraction_ffRankCounterexample,
    norm_ffRankCounterexampleGroundState,
    groundSpace_ffRankCounterexample,
    groundSpace_physicalFrustrationFreeTruncation_ffRankCounterexample,
    isGapped_ffRankCounterexample_iff,
    isGapped_physicalFrustrationFreeTruncation_ffRankCounterexample_iff, ?_⟩
  rw [operatorSchmidtRank_physicalFrustrationFreeTruncation_ffRankCounterexample]
  decide

end Refutation

end TNLean.MPS.AreaLaw
