/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Operator.Boundary.PreBialgebraDualHaar
import TNLean.MPS.Operator.Boundary.PreBialgebraDualPairGroupoidFamily
import TNLean.MPS.Operator.Boundary.PreBialgebraDualWeakHopfAxioms

/-!
# Pair-groupoid weak-Hopf model and sharpness counterexamples

On the parameterized `r = 1`, `d = 4`, `bondDim 0 = 2` fusion family
`pairGroupoidFamily U V` with conjugated matrix-unit letters `U * E_{ab} * V` (`U * V = V * U = 1`)
constructed in `PreBialgebraDualPairGroupoidFamily`, we separate all hypotheses of
`PreBialgebraDualAntipode` and `PreBialgebraDualHaar`:

* At `U = V = 1` (the unit block of `MixedActiveMultiplicityFusionData` at `D₀ = D₁ = 1`),
  the dual `PreBialgebraDual σ` is a genuine non-Hopf C\*-weak-Hopf algebra obeying all
  Böhm--Nill--Szlachányi axioms: weak comultiplicativity of `1_H` (both forms), weak
  multiplicativity of `ε_H` (both forms), every antipode axiom (`T` is an involutive
  `*`-commuting algebra and coalgebra anti-homomorphism with `m(id⊗T)Δ = ε_t`,
  `m(T⊗id)Δ = ε_s`, and `m^{(3)}((T⊗id⊗T)Δ^{(2)}) = T`), genuine non-unitality
  `Δ_H(1_H) ≠ 1_H ⊗ 1_H`, both convolution identities, and two-sided weak-Hopf Haar invariance.
* At `U = !![1, I; 0, 1]`, the physical-adjoint bond gauge is non-unitary and `S² ≠ id`,
  `T² ≠ id`, `T ∘ star ≠ star ∘ T`, `T (f * g) ≠ T g * T f`, and `T 1 ≠ 1`.
* At `U = !![1, 1; 0, 1]`, the bond gauge is unitary (`T² = id` and `T ∘ star = star ∘ T` hold)
  while fusion is non-isometric and `T (f * g) ≠ T g * T f`, `T 1 ≠ 1`.

## References

* Molnár et al., arXiv:2204.05940v1, Section 4 and Section 6.
* Garre-Rubio--Lootens--Molnár, arXiv:2203.12563v3, Section 5 and Appendix B, lines 2463--2466.
* Böhm--Nill--Szlachányi, J. Algebra 221 (1999), 385--438, Definitions 2.1 and 3.1.
-/

open scoped Matrix BigOperators Kronecker TensorProduct
open WithConv

noncomputable section

namespace MPOTensor

namespace CompleteZipperFusionFamily

section PairGroupoidModel

open PairGroupoid

private theorem mul'_map_right_eq_targetCounit_of_letter {r d : ℕ}
    (Fus : CompleteZipperFusionFamily (Fin r) (Fin d))
    {ε : Fus.BoundarySpace →ₗ[ℂ] ℂ}
    {hε : ∀ i k : Fin d, ε (Fus.letter i k) = if i = k then 1 else 0}
    (σ : PreBialgebraBoundaryStar (Fus.BoundaryPreBialgebra ε hε))
    (h : ∀ i k : Fin d,
      LinearMap.mul' ℂ _ (TensorProduct.map LinearMap.id (Fus.boundaryAntipodeLike σ)
        (Coalgebra.comul (BoundaryPreBialgebra.letter (ε := ε) (hε := hε) i k))) =
      PreBialgebraDual.targetCounitMap (Fus.BoundaryPreBialgebra ε hε)
        (BoundaryPreBialgebra.letter i k)) :
    ∀ f : PreBialgebraDual σ,
      LinearMap.mul' ℂ _ (TensorProduct.map LinearMap.id (Fus.dualAntipode σ)
        (Coalgebra.comul (R := ℂ) f)) = PreBialgebraDual.targetCounitMap _ f :=
  (PreBialgebraDual.mul'_map_right_eq_targetCounit_iff σ _).2 fun X ↦ LinearMap.congr_fun
    (LinearMap.ext_on_range BoundaryPreBialgebra.span_letter_eq_top fun ⟨i, k⟩ ↦ h i k :
      LinearMap.mul' ℂ _ ∘ₗ
        TensorProduct.map LinearMap.id (Fus.boundaryAntipodeLike σ) ∘ₗ
        Coalgebra.comul (R := ℂ) = PreBialgebraDual.targetCounitMap _) X

private theorem mul'_map_left_eq_sourceCounit_of_letter {r d : ℕ}
    (Fus : CompleteZipperFusionFamily (Fin r) (Fin d))
    {ε : Fus.BoundarySpace →ₗ[ℂ] ℂ}
    {hε : ∀ i k : Fin d, ε (Fus.letter i k) = if i = k then 1 else 0}
    (σ : PreBialgebraBoundaryStar (Fus.BoundaryPreBialgebra ε hε))
    (h : ∀ i k : Fin d,
      LinearMap.mul' ℂ _ (TensorProduct.map (Fus.boundaryAntipodeLike σ) LinearMap.id
        (Coalgebra.comul (BoundaryPreBialgebra.letter (ε := ε) (hε := hε) i k))) =
      PreBialgebraDual.sourceCounitMap (Fus.BoundaryPreBialgebra ε hε)
        (BoundaryPreBialgebra.letter i k)) :
    ∀ f : PreBialgebraDual σ,
      LinearMap.mul' ℂ _ (TensorProduct.map (Fus.dualAntipode σ) LinearMap.id
        (Coalgebra.comul (R := ℂ) f)) = PreBialgebraDual.sourceCounitMap _ f :=
  (PreBialgebraDual.mul'_map_left_eq_sourceCounit_iff σ _).2 fun X ↦ LinearMap.congr_fun
    (LinearMap.ext_on_range BoundaryPreBialgebra.span_letter_eq_top fun ⟨i, k⟩ ↦ h i k :
      LinearMap.mul' ℂ _ ∘ₗ
        TensorProduct.map (Fus.boundaryAntipodeLike σ) LinearMap.id ∘ₗ
        Coalgebra.comul (R := ℂ) = PreBialgebraDual.sourceCounitMap _) X

private theorem coproduct_conjTranspose_eq_of_comul_eq {r d : ℕ}
    (Fus : CompleteZipperFusionFamily (Fin r) (Fin d))
    {ε : Fus.BoundarySpace →ₗ[ℂ] ℂ}
    {hε : ∀ i k : Fin d, ε (Fus.letter i k) = if i = k then 1 else 0}
    {i k : Fin d}
    (h : Coalgebra.comul (R := ℂ) (A := Fus.BoundaryPreBialgebra ε hε)
      (Fus.boundaryConjTranspose (BoundaryPreBialgebra.letter (ε := ε) (hε := hε) i k)) =
      ∑ j : Fin d,
        Fus.boundaryConjTranspose
            (BoundaryPreBialgebra.letter (ε := ε) (hε := hε) i j) ⊗ₜ[ℂ]
          Fus.boundaryConjTranspose
            (BoundaryPreBialgebra.letter (ε := ε) (hε := hε) j k))
    (a b : Fin r) :
    Fus.coproduct (fun c ↦ (Fus.tensor c (i, k))ᴴ) a b =
      ∑ j : Fin d, (Fus.tensor a (i, j))ᴴ ⊗ₖ (Fus.tensor b (j, k))ᴴ := by
  have h' : Fus.comul (fun c ↦ (Fus.tensor c (i, k))ᴴ) =
      ∑ j : Fin d, ((fun c ↦ (Fus.tensor c (i, j))ᴴ) : Fus.BoundarySpace) ⊗ₜ[ℂ]
        ((fun c ↦ (Fus.tensor c (j, k))ᴴ) : Fus.BoundarySpace) := h
  have hp := congrFun (congrFun (congrArg Fus.tensorPairEquiv h') a) b
  rw [Fus.tensorPairEquiv_comul, map_sum, Finset.sum_apply, Finset.sum_apply] at hp
  exact hp

private theorem pairGroupoidStar_unitBlockIntegral_star (U V : Matrix (Fin 2) (Fin 2) ℂ)
    (hUV : U * V = 1) (hVU : V * U = 1) :
    star ((pairGroupoidFamily U V hUV hVU).unitBlockIntegral (pairGroupoidStar U V hUV hVU) 0) =
      (pairGroupoidFamily U V hUV hVU).unitBlockIntegral (pairGroupoidStar U V hUV hVU) 0 :=
  (pairGroupoidFamily U V hUV hVU).star_unitBlockIntegral_of_boundaryStarOfGauge
    id _ _ _ _ 0 rfl

private theorem pgDiag_apply (W : Matrix (Fin 2) (Fin 2) ℂ) (a b c e : Fin 2) :
    (embed * lift W * embedᴴ) (a, b) (c, e) = if a = b ∧ c = e then W a c else 0 := by
  simp only [Matrix.mul_apply, embed, lift, Matrix.blockDiagonal'_apply,
    Matrix.conjTranspose_apply, Fintype.sum_sigma, Fintype.sum_prod_type, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, Matrix.one_apply, Matrix.kroneckerMap_apply]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e <;> simp [Fin.sum_univ_two]

private theorem pgConj_coproduct_zero_one (U V M : Matrix (Fin 2) (Fin 2) ℂ) :
    (((U ⊗ₖ U) * embed * lift V) * lift M *
        (lift U * embedᴴ * (V ⊗ₖ V))) (0, 0) (0, 1) =
      ∑ x : Fin 2, ∑ y : Fin 2,
        U 0 x * U 0 x * (V * M * U) x y * (V y 0 * V y 1) := by
  let D := embed * lift (V * M * U) * embedᴴ
  have h1 : (((U ⊗ₖ U) * embed * lift V) * lift M * (lift U * embedᴴ * (V ⊗ₖ V))) =
      (U ⊗ₖ U) * D * (V ⊗ₖ V) := by
    simp only [D, lift_mul, Matrix.mul_assoc]
  rw [h1]
  conv_lhs =>
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Fin.sum_univ_two]
    simp only [D, pgDiag_apply]
  simp only [Fin.sum_univ_two, and_self, ↓reduceIte, zero_ne_one, one_ne_zero, and_false,
    false_and, mul_zero, zero_mul, add_zero, zero_add]
  ring

private theorem pgCanon_tensor (c : Fin 1) (ik : Fin 4 × Fin 4) :
    (pairGroupoidFamily 1 1 (Matrix.one_mul 1) (Matrix.one_mul 1)).tensor c ik = unit ik := by
  change (1 : Matrix (Fin 2) (Fin 2) ℂ) * unit ik * 1 = unit ik
  rw [Matrix.one_mul, Matrix.mul_one]

private theorem unit_self (i : Fin 4) :
    unit (i, i) = Matrix.single (pair i).1 (pair i).2 1 :=
  ite_eq_left rfl

private theorem single_mul_single_eq_ite (a b c e : Fin 2) :
    Matrix.single a b (1 : ℂ) * Matrix.single c e (1 : ℂ) =
      if b = c then Matrix.single a e 1 else 0 := by
  split_ifs with h
  · rw [h, Matrix.single_mul_single_same, mul_one]
  · exact Matrix.single_mul_single_of_ne _ _ _ _ h _

private theorem unit_mul_conjTranspose (i : Fin 4) :
    unit (i, i) * (unit (i, i))ᴴ = Matrix.single (pair i).1 (pair i).1 1 := by
  rw [unit_self, Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same, mul_one]

private theorem unit_conjTranspose_mul (i : Fin 4) :
    (unit (i, i))ᴴ * unit (i, i) = Matrix.single (pair i).2 (pair i).2 1 := by
  rw [unit_self, Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same, mul_one]

private theorem unit_conjTranspose_mul_conjTranspose (i : Fin 4) :
    (unit (i, i))ᴴ * unit (i, i) * (unit (i, i))ᴴ = (unit (i, i))ᴴ := by
  rw [unit_conjTranspose_mul, unit_self, Matrix.conjTranspose_single, star_one,
    Matrix.single_mul_single_same, mul_one]

private theorem unit_diag_mul (i j : Fin 4) :
    unit (i, i) * unit (j, j) =
      if (pair i).2 = (pair j).1 then Matrix.single (pair i).1 (pair j).2 1 else 0 := by
  rw [unit_self, unit_self, single_mul_single_eq_ite]

private theorem unit_single_trace (a b : Fin 2) :
    (Matrix.of (fun _ _ ↦ (1 : ℂ)) * Matrix.single a b (1 : ℂ)).trace = 1 := by
  rw [Matrix.trace_mul_single, Matrix.of_apply]
  exact one_smul _ _

/-- The weight of a diagonal pair in the counit of a product. -/
private theorem trace_ite_single (p : Prop) [Decidable p] (a b : Fin 2) :
    (Matrix.of (fun _ _ ↦ (1 : ℂ)) *
      (if p then Matrix.single a b (1 : ℂ) else 0)).trace = if p then 1 else 0 := by
  split_ifs
  · exact unit_single_trace a b
  · rw [Matrix.mul_zero, Matrix.trace_zero]

private theorem unit_trace_smul_left (i j k : Fin 4) :
    (unit (j, k)).trace • unit (i, j) =
      (unit (j, k)).trace •
        (if i = j then Matrix.single (pair i).1 (pair i).1 1 else 0) := by
  by_cases hjk : j = k
  · subst hjk; by_cases hij : i = j
    · subst hij
      by_cases hd : (pair i).1 = (pair i).2
      · simp [unit, hd]
      · have htr : (unit (i, i)).trace = 0 := by
          simp only [unit, ↓reduceIte, Matrix.trace, Matrix.diag, Matrix.single_apply]
          exact Finset.sum_eq_zero fun x _ ↦ by
            split_ifs with hx
            · exact absurd (hx.1.trans hx.2.symm) hd
            · rfl
        simp [htr]
    · simp [unit, hij]
  · simp [unit, hjk]

private theorem unit_trace_smul_right (i j k : Fin 4) :
    (unit (i, j)).trace • unit (j, k) =
      (unit (i, j)).trace •
        (if j = k then Matrix.single (pair j).2 (pair j).2 1 else 0) := by
  by_cases hij : i = j
  · subst hij; by_cases hik : i = k
    · subst hik
      by_cases hd : (pair i).1 = (pair i).2
      · simp [unit, hd]
      · have htr : (unit (i, i)).trace = 0 := by
          simp only [unit, ↓reduceIte, Matrix.trace, Matrix.diag, Matrix.single_apply]
          exact Finset.sum_eq_zero fun x _ ↦ by
            split_ifs with hx
            · exact absurd (hx.1.trans hx.2.symm) hd
            · rfl
        simp [htr]
    · simp [unit, hik]
  · simp [unit, hij]

private theorem pgCanon_letter_eq_zero (i j : Fin 4) (hij : i ≠ j) :
    BoundaryPreBialgebra.letter
      (Fus := pairGroupoidFamily 1 1 (Matrix.one_mul 1) (Matrix.one_mul 1))
      (ε := pairGroupoidCounit 1 1 (Matrix.one_mul 1) (Matrix.one_mul 1))
      (hε := pairGroupoidCounit_letter 1 1 (Matrix.one_mul 1) (Matrix.one_mul 1)) i j = 0 :=
  BoundaryPreBialgebra.toBoundarySpaceAlgEquiv.injective <| funext fun c ↦ by
    fin_cases c
    rw [BoundaryPreBialgebra.toBoundarySpaceAlgEquiv_letter, map_zero, Pi.zero_apply]
    change 1 * unit (i, j) * 1 = 0; simp [unit, hij]

private theorem pgCanon_comul_one :
    let Fus := pairGroupoidFamily 1 1 (Matrix.one_mul 1) (Matrix.one_mul 1)
    let ε := pairGroupoidCounit 1 1 (Matrix.one_mul 1) (Matrix.one_mul 1)
    have hε := pairGroupoidCounit_letter 1 1 (Matrix.one_mul 1) (Matrix.one_mul 1)
    Coalgebra.comul (R := ℂ) (1 : Fus.BoundaryPreBialgebra ε hε) =
      BoundaryPreBialgebra.letter (Fus := Fus) (ε := ε) (hε := hε) 0 0 ⊗ₜ[ℂ]
        BoundaryPreBialgebra.letter (Fus := Fus) (ε := ε) (hε := hε) 0 0 +
      BoundaryPreBialgebra.letter (Fus := Fus) (ε := ε) (hε := hε) 3 3 ⊗ₜ[ℂ]
        BoundaryPreBialgebra.letter (Fus := Fus) (ε := ε) (hε := hε) 3 3 := by
  intro Fus ε hε
  have h1 : (1 : Fus.BoundaryPreBialgebra ε hε) =
      BoundaryPreBialgebra.letter 0 0 + BoundaryPreBialgebra.letter 3 3 :=
    BoundaryPreBialgebra.toBoundarySpaceAlgEquiv.injective <| funext fun c ↦ by
      fin_cases c
      rw [map_one, map_add, BoundaryPreBialgebra.toBoundarySpaceAlgEquiv_letter,
        BoundaryPreBialgebra.toBoundarySpaceAlgEquiv_letter]
      change (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 * unit (0, 0) * 1 + 1 * unit (3, 3) * 1
      ext a b; fin_cases a <;> fin_cases b <;> simp [unit, pair]
  rw [h1, map_add, BoundaryPreBialgebra.comul_letter, BoundaryPreBialgebra.comul_letter,
    Finset.sum_eq_single (0 : Fin 4), Finset.sum_eq_single (3 : Fin 4)]
  · intro j _ hj; rw [pgCanon_letter_eq_zero 3 j hj.symm, TensorProduct.zero_tmul]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro j _ hj; rw [pgCanon_letter_eq_zero 0 j hj.symm, TensorProduct.zero_tmul]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem pgCanon_counit_mul (i j : Fin 4) :
    let Fus := pairGroupoidFamily 1 1 (Matrix.one_mul 1) (Matrix.one_mul 1)
    let ε := pairGroupoidCounit 1 1 (Matrix.one_mul 1) (Matrix.one_mul 1)
    have hε := pairGroupoidCounit_letter 1 1 (Matrix.one_mul 1) (Matrix.one_mul 1)
    Coalgebra.counit (R := ℂ)
      (BoundaryPreBialgebra.letter (Fus := Fus) (ε := ε) (hε := hε) i i *
        BoundaryPreBialgebra.letter j j) =
      (Matrix.of (fun _ _ ↦ (1 : ℂ)) * (unit (i, i) * unit (j, j))).trace := by
  intro Fus ε hε
  rw [BoundaryPreBialgebra.counit_apply, map_mul,
    BoundaryPreBialgebra.toBoundarySpaceAlgEquiv_letter,
    BoundaryPreBialgebra.toBoundarySpaceAlgEquiv_letter]
  rw [pairGroupoidCounit, tracePairing_apply, Finset.univ_unique, Finset.sum_singleton]
  change (1 * Matrix.of (fun _ _ ↦ (1 : ℂ)) * 1 *
    ((1 * unit (i, i) * 1) * (1 * unit (j, j) * 1))).trace = _
  simp

private theorem pgCanon_targetCounit (i k : Fin 4) :
    let Fus := pairGroupoidFamily 1 1 (Matrix.one_mul 1) (Matrix.one_mul 1)
    let ε := pairGroupoidCounit 1 1 (Matrix.one_mul 1) (Matrix.one_mul 1)
    have hε := pairGroupoidCounit_letter 1 1 (Matrix.one_mul 1) (Matrix.one_mul 1)
    PreBialgebraDual.targetCounitMap (Fus.BoundaryPreBialgebra ε hε)
      (BoundaryPreBialgebra.letter i k) =
      BoundaryPreBialgebra.toBoundarySpaceAlgEquiv.symm fun _ ↦
        if i = k then Matrix.single (pair i).1 (pair i).1 1 else 0 := by
  intro Fus ε hε
  by_cases hik : i = k
  · subst hik
    change TensorProduct.lid ℂ _ ((Coalgebra.counit (R := ℂ)).rTensor _
      (Coalgebra.comul (1 : Fus.BoundaryPreBialgebra ε hε) *
        (BoundaryPreBialgebra.letter i i ⊗ₜ[ℂ] 1))) = _
    rw [pgCanon_comul_one, add_mul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one, map_add, map_add,
      LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
      TensorProduct.lid_tmul, pgCanon_counit_mul, pgCanon_counit_mul]
    refine BoundaryPreBialgebra.toBoundarySpaceAlgEquiv.injective <| funext fun c ↦ ?_
    fin_cases c
    simp only [map_add, map_smul, AlgEquiv.apply_symm_apply, Pi.add_apply, Pi.smul_apply,
      BoundaryPreBialgebra.toBoundarySpaceAlgEquiv_letter, ↓reduceIte]
    change (Matrix.of (fun _ _ ↦ (1 : ℂ)) * (unit (0, 0) * unit (i, i))).trace •
        (1 * unit (0, 0) * 1) +
      (Matrix.of (fun _ _ ↦ (1 : ℂ)) * (unit (3, 3) * unit (i, i))).trace •
        (1 * unit (3, 3) * 1) = Matrix.single (pair i).1 (pair i).1 1
    have hp : (pair i).1 = 0 ∨ (pair i).1 = 1 := by omega
    simp only [Matrix.one_mul, Matrix.mul_one, unit_diag_mul, trace_ite_single]
    simp only [unit_self, show pair 0 = (0, 0) from rfl, show pair 3 = (1, 1) from rfl]
    rcases hp with hp | hp <;> rw [hp] <;>
      simp only [ite_true, zero_ne_one, one_ne_zero, ite_false, one_smul, zero_smul, add_zero,
        zero_add]
  · rw [pgCanon_letter_eq_zero i k hik, map_zero]
    exact BoundaryPreBialgebra.toBoundarySpaceAlgEquiv.injective <| funext fun c ↦ by
      fin_cases c; simp [hik]

private theorem pgCanon_sourceCounit (i k : Fin 4) :
    let Fus := pairGroupoidFamily 1 1 (Matrix.one_mul 1) (Matrix.one_mul 1)
    let ε := pairGroupoidCounit 1 1 (Matrix.one_mul 1) (Matrix.one_mul 1)
    have hε := pairGroupoidCounit_letter 1 1 (Matrix.one_mul 1) (Matrix.one_mul 1)
    PreBialgebraDual.sourceCounitMap (Fus.BoundaryPreBialgebra ε hε)
      (BoundaryPreBialgebra.letter i k) =
      BoundaryPreBialgebra.toBoundarySpaceAlgEquiv.symm fun _ ↦
        if i = k then Matrix.single (pair i).2 (pair i).2 1 else 0 := by
  intro Fus ε hε
  by_cases hik : i = k
  · subst hik
    change TensorProduct.rid ℂ _ ((Coalgebra.counit (R := ℂ)).lTensor _
      ((1 ⊗ₜ[ℂ] BoundaryPreBialgebra.letter i i) *
        Coalgebra.comul (1 : Fus.BoundaryPreBialgebra ε hε))) = _
    rw [pgCanon_comul_one, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul, map_add, map_add,
      LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
      TensorProduct.rid_tmul, pgCanon_counit_mul, pgCanon_counit_mul]
    refine BoundaryPreBialgebra.toBoundarySpaceAlgEquiv.injective <| funext fun c ↦ ?_
    fin_cases c
    simp only [map_add, map_smul, AlgEquiv.apply_symm_apply, Pi.add_apply, Pi.smul_apply,
      BoundaryPreBialgebra.toBoundarySpaceAlgEquiv_letter, ↓reduceIte]
    change (Matrix.of (fun _ _ ↦ (1 : ℂ)) * (unit (i, i) * unit (0, 0))).trace •
        (1 * unit (0, 0) * 1) +
      (Matrix.of (fun _ _ ↦ (1 : ℂ)) * (unit (i, i) * unit (3, 3))).trace •
        (1 * unit (3, 3) * 1) = Matrix.single (pair i).2 (pair i).2 1
    have hp : (pair i).2 = 0 ∨ (pair i).2 = 1 := by omega
    simp only [Matrix.one_mul, Matrix.mul_one, unit_diag_mul, trace_ite_single]
    simp only [unit_self, show pair 0 = (0, 0) from rfl, show pair 3 = (1, 1) from rfl]
    rcases hp with hp | hp <;> rw [hp] <;>
      simp only [ite_true, zero_ne_one, one_ne_zero, ite_false, one_smul, zero_smul, add_zero,
        zero_add]
  · rw [pgCanon_letter_eq_zero i k hik, map_zero]
    exact BoundaryPreBialgebra.toBoundarySpaceAlgEquiv.injective <| funext fun c ↦ by
      fin_cases c; simp [hik]

private theorem pgCanon_comul_diag (i : Fin 4) :
    let Fus := pairGroupoidFamily 1 1 (Matrix.one_mul 1) (Matrix.one_mul 1)
    let ε := pairGroupoidCounit 1 1 (Matrix.one_mul 1) (Matrix.one_mul 1)
    have hε := pairGroupoidCounit_letter 1 1 (Matrix.one_mul 1) (Matrix.one_mul 1)
    Coalgebra.comul (R := ℂ)
        (BoundaryPreBialgebra.letter (Fus := Fus) (ε := ε) (hε := hε) i i) =
      BoundaryPreBialgebra.letter (Fus := Fus) (ε := ε) (hε := hε) i i ⊗ₜ[ℂ]
        BoundaryPreBialgebra.letter (Fus := Fus) (ε := ε) (hε := hε) i i := by
  intro Fus ε hε
  rw [BoundaryPreBialgebra.comul_letter, Finset.sum_eq_single i]
  · intro j _ hj; rw [pgCanon_letter_eq_zero i j hj.symm, TensorProduct.zero_tmul]
  · intro h; exact absurd (Finset.mem_univ i) h

private theorem pgCanon_counit_diag (i : Fin 4) :
    let Fus := pairGroupoidFamily 1 1 (Matrix.one_mul 1) (Matrix.one_mul 1)
    let ε := pairGroupoidCounit 1 1 (Matrix.one_mul 1) (Matrix.one_mul 1)
    have hε := pairGroupoidCounit_letter 1 1 (Matrix.one_mul 1) (Matrix.one_mul 1)
    Coalgebra.counit (R := ℂ)
      (BoundaryPreBialgebra.letter (Fus := Fus) (ε := ε) (hε := hε) i i) = 1 := by
  intro Fus ε hε
  rw [BoundaryPreBialgebra.counit_apply, BoundaryPreBialgebra.toBoundarySpaceAlgEquiv_letter, hε]
  simp

private theorem pgCanon_counit_diag_mul (i j : Fin 4) :
    let Fus := pairGroupoidFamily 1 1 (Matrix.one_mul 1) (Matrix.one_mul 1)
    let ε := pairGroupoidCounit 1 1 (Matrix.one_mul 1) (Matrix.one_mul 1)
    have hε := pairGroupoidCounit_letter 1 1 (Matrix.one_mul 1) (Matrix.one_mul 1)
    Coalgebra.counit (R := ℂ)
        (BoundaryPreBialgebra.letter (Fus := Fus) (ε := ε) (hε := hε) i i *
          BoundaryPreBialgebra.letter j j) =
      if (pair i).2 = (pair j).1 then (1 : ℂ) else 0 := by
  intro Fus ε hε
  rw [pgCanon_counit_mul, unit_diag_mul]
  split_ifs with h
  · exact unit_single_trace _ _
  · simp

private theorem pgCanon_counit_diag_mul₃ (i j l : Fin 4) :
    let Fus := pairGroupoidFamily 1 1 (Matrix.one_mul 1) (Matrix.one_mul 1)
    let ε := pairGroupoidCounit 1 1 (Matrix.one_mul 1) (Matrix.one_mul 1)
    have hε := pairGroupoidCounit_letter 1 1 (Matrix.one_mul 1) (Matrix.one_mul 1)
    Coalgebra.counit (R := ℂ)
        (BoundaryPreBialgebra.letter (Fus := Fus) (ε := ε) (hε := hε) i i *
          BoundaryPreBialgebra.letter j j * BoundaryPreBialgebra.letter l l) =
      if (pair i).2 = (pair j).1 ∧ (pair j).2 = (pair l).1 then (1 : ℂ) else 0 := by
  intro Fus ε hε
  rw [BoundaryPreBialgebra.counit_apply,
    map_mul (f := BoundaryPreBialgebra.toBoundarySpaceAlgEquiv),
    map_mul (f := BoundaryPreBialgebra.toBoundarySpaceAlgEquiv),
    BoundaryPreBialgebra.toBoundarySpaceAlgEquiv_letter,
    BoundaryPreBialgebra.toBoundarySpaceAlgEquiv_letter,
    BoundaryPreBialgebra.toBoundarySpaceAlgEquiv_letter,
    pairGroupoidCounit, tracePairing_apply, Finset.univ_unique, Finset.sum_singleton]
  change (1 * Matrix.of (fun _ _ ↦ (1 : ℂ)) * 1 *
    ((1 * unit (i, i) * 1) * (1 * unit (j, j) * 1) * (1 * unit (l, l) * 1))).trace = _
  simp only [Matrix.one_mul, Matrix.mul_one, unit_diag_mul]
  by_cases h1 : (pair i).2 = (pair j).1
  · rw [ite_eq_left h1]
    have hmul : Matrix.single (pair i).1 (pair j).2 (1 : ℂ) * unit (l, l) =
        if (pair j).2 = (pair l).1 then Matrix.single (pair i).1 (pair l).2 1 else 0 := by
      rw [unit_self, single_mul_single_eq_ite]
    rw [hmul]
    by_cases h2 : (pair j).2 = (pair l).1
    · rw [ite_eq_left h2, ite_eq_left ⟨h1, h2⟩]; exact unit_single_trace _ _
    · rw [ite_eq_right h2, ite_eq_right (fun hc ↦ h2 hc.2), Matrix.mul_zero, Matrix.trace_zero]
  · rw [ite_eq_right h1, ite_eq_right (fun hc ↦ h1 hc.1), Matrix.zero_mul, Matrix.mul_zero,
      Matrix.trace_zero]

private theorem pgCanon_orth_idempotents :
    let Fus := pairGroupoidFamily 1 1 (Matrix.one_mul 1) (Matrix.one_mul 1)
    let ε := pairGroupoidCounit 1 1 (Matrix.one_mul 1) (Matrix.one_mul 1)
    have hε := pairGroupoidCounit_letter 1 1 (Matrix.one_mul 1) (Matrix.one_mul 1)
    let L₀ := BoundaryPreBialgebra.letter (Fus := Fus) (ε := ε) (hε := hε) 0 0
    let L₃ := BoundaryPreBialgebra.letter (Fus := Fus) (ε := ε) (hε := hε) 3 3
    L₀ * L₀ = L₀ ∧ L₃ * L₃ = L₃ ∧ L₀ * L₃ = 0 ∧ L₃ * L₀ = 0 := by
  intro Fus ε hε L₀ L₃
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine BoundaryPreBialgebra.toBoundarySpaceAlgEquiv.injective <| funext fun c ↦ ?_
    fin_cases c; simp only [L₀, map_mul, Pi.mul_apply,
      BoundaryPreBialgebra.toBoundarySpaceAlgEquiv_letter, letter, Fus, pgCanon_tensor]
    change unit (0, 0) * unit (0, 0) = unit (0, 0)
    rw [unit_diag_mul]; simp [unit, pair]
  · refine BoundaryPreBialgebra.toBoundarySpaceAlgEquiv.injective <| funext fun c ↦ ?_
    fin_cases c; simp only [L₃, map_mul, Pi.mul_apply,
      BoundaryPreBialgebra.toBoundarySpaceAlgEquiv_letter, letter, Fus, pgCanon_tensor]
    change unit (3, 3) * unit (3, 3) = unit (3, 3)
    rw [unit_diag_mul]; simp [unit, pair]
  · refine BoundaryPreBialgebra.toBoundarySpaceAlgEquiv.injective <| funext fun c ↦ ?_
    fin_cases c; simp only [L₀, L₃, map_mul, map_zero, Pi.mul_apply, Pi.zero_apply,
      BoundaryPreBialgebra.toBoundarySpaceAlgEquiv_letter, letter, Fus, pgCanon_tensor]
    change unit (0, 0) * unit (3, 3) = 0; rw [unit_diag_mul]; simp [pair]
  · refine BoundaryPreBialgebra.toBoundarySpaceAlgEquiv.injective <| funext fun c ↦ ?_
    fin_cases c; simp only [L₀, L₃, map_mul, map_zero, Pi.mul_apply, Pi.zero_apply,
      BoundaryPreBialgebra.toBoundarySpaceAlgEquiv_letter, letter, Fus, pgCanon_tensor]
    change unit (3, 3) * unit (0, 0) = 0; rw [unit_diag_mul]; simp [pair]

/-- Letterwise left weak-unit identity of the canonical pair-groupoid model. -/
private theorem pgCanon_weakUnit_comul_left_letter (i₁ k₁ i₂ k₂ i₃ k₃ : Fin 4) :
    let Fus := pairGroupoidFamily 1 1 (Matrix.one_mul 1) (Matrix.one_mul 1)
    let ε := pairGroupoidCounit 1 1 (Matrix.one_mul 1) (Matrix.one_mul 1)
    have hε := pairGroupoidCounit_letter 1 1 (Matrix.one_mul 1) (Matrix.one_mul 1)
    LinearMap.mul' ℂ ℂ (TensorProduct.map
        (Coalgebra.counit (R := ℂ) ∘ₗ LinearMap.mulLeft ℂ
          (BoundaryPreBialgebra.letter (Fus := Fus) (ε := ε) (hε := hε) i₁ k₁))
        (Coalgebra.counit (R := ℂ) ∘ₗ LinearMap.mulRight ℂ
          (BoundaryPreBialgebra.letter (Fus := Fus) (ε := ε) (hε := hε) i₃ k₃))
        (Coalgebra.comul
          (BoundaryPreBialgebra.letter (Fus := Fus) (ε := ε) (hε := hε) i₂ k₂))) =
      Coalgebra.counit (R := ℂ)
        (BoundaryPreBialgebra.letter (Fus := Fus) (ε := ε) (hε := hε) i₁ k₁ *
          BoundaryPreBialgebra.letter (Fus := Fus) (ε := ε) (hε := hε) i₂ k₂ *
          BoundaryPreBialgebra.letter (Fus := Fus) (ε := ε) (hε := hε) i₃ k₃) := by
  intro Fus ε hε
  by_cases h1 : i₁ = k₁
  · subst h1
    by_cases h2 : i₂ = k₂
    · subst h2
      by_cases h3 : i₃ = k₃
      · subst h3
        rw [pgCanon_comul_diag, TensorProduct.map_tmul, LinearMap.mul'_apply,
          LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
          LinearMap.mulRight_apply, pgCanon_counit_diag_mul, pgCanon_counit_diag_mul,
          pgCanon_counit_diag_mul₃]
        split_ifs <;> simp_all
      · rw [pgCanon_letter_eq_zero i₃ k₃ h3, mul_zero, map_zero]
        have hR : Coalgebra.counit (R := ℂ) ∘ₗ
            LinearMap.mulRight ℂ
              (0 : Fus.BoundaryPreBialgebra
                (pairGroupoidCounit 1 1 (Matrix.one_mul 1) (Matrix.one_mul 1))
                (pairGroupoidCounit_letter 1 1 (Matrix.one_mul 1) (Matrix.one_mul 1))) = 0 :=
          LinearMap.ext fun _ ↦ by simp
        rw [hR, TensorProduct.map_zero_right]; simp
    · rw [pgCanon_letter_eq_zero i₂ k₂ h2, map_zero, map_zero, map_zero, mul_zero, zero_mul,
        map_zero]
  · rw [pgCanon_letter_eq_zero i₁ k₁ h1, zero_mul, zero_mul, map_zero]
    have hL : Coalgebra.counit (R := ℂ) ∘ₗ
        LinearMap.mulLeft ℂ
          (0 : Fus.BoundaryPreBialgebra
            (pairGroupoidCounit 1 1 (Matrix.one_mul 1) (Matrix.one_mul 1))
            (pairGroupoidCounit_letter 1 1 (Matrix.one_mul 1) (Matrix.one_mul 1))) = 0 :=
      LinearMap.ext fun _ ↦ by simp
    rw [hL, TensorProduct.map_zero_left]; simp

/-- Positive C\*-weak-Hopf model (`U = V = 1`): genuine non-Hopf weak-Hopf algebra satisfying all
Böhm--Nill--Szlachányi axioms (weak comultiplicativity of `1_H` in both forms, weak
multiplicativity of `ε_H` in both forms, all three antipode axioms, involutivity, `*`-commutation,
algebra and coalgebra anti-homomorphism), strict non-unitality `Δ_H(1_H) ≠ 1_H ⊗ 1_H`, both
integral convolution identities, and two-sided weak-Hopf Haar invariance. -/
theorem pairGroupoid_canonical_weakHopf_and_haar :
    let Fus := pairGroupoidFamily 1 1 (Matrix.one_mul 1) (Matrix.one_mul 1)
    let σ := pairGroupoidStar 1 1 (Matrix.one_mul 1) (Matrix.one_mul 1)
    let T := Fus.dualAntipode σ
    let Ω := Fus.unitBlockIntegral σ 0
    (∀ f g, T (f * g) = T g * T f) ∧ T 1 = 1 ∧
    (∀ f, T (T f) = f) ∧ (∀ f, T (star f) = star (T f)) ∧
    (∀ f, LinearMap.mul' ℂ _ (TensorProduct.map LinearMap.id T (Coalgebra.comul f)) =
      PreBialgebraDual.targetCounitMap _ f) ∧
    (∀ f, LinearMap.mul' ℂ _ (TensorProduct.map T LinearMap.id (Coalgebra.comul f)) =
      PreBialgebraDual.sourceCounitMap _ f) ∧
    (∀ f, PreBialgebraDual.mul₃ _
      (TensorProduct.map (TensorProduct.map T LinearMap.id) T
        (PreBialgebraDual.comul₂ _ f)) = T f) ∧
    ((Coalgebra.comul (R := ℂ) (1 : PreBialgebraDual σ) ⊗ₜ[ℂ] (1 : PreBialgebraDual σ)) *
      (TensorProduct.assoc ℂ _ _ _).symm
        ((1 : PreBialgebraDual σ) ⊗ₜ[ℂ] Coalgebra.comul (R := ℂ) (1 : PreBialgebraDual σ)) =
      PreBialgebraDual.comul₂ (PreBialgebraDual σ) 1) ∧
    ((TensorProduct.assoc ℂ _ _ _).symm
        ((1 : PreBialgebraDual σ) ⊗ₜ[ℂ] Coalgebra.comul (R := ℂ) (1 : PreBialgebraDual σ)) *
      (Coalgebra.comul (R := ℂ) (1 : PreBialgebraDual σ) ⊗ₜ[ℂ] (1 : PreBialgebraDual σ)) =
      PreBialgebraDual.comul₂ (PreBialgebraDual σ) 1) ∧
    (∀ f g h : PreBialgebraDual σ,
      LinearMap.mul' ℂ ℂ (TensorProduct.map
        (Coalgebra.counit (R := ℂ) ∘ₗ LinearMap.mulLeft ℂ f)
        (Coalgebra.counit (R := ℂ) ∘ₗ LinearMap.mulRight ℂ h)
        (Coalgebra.comul g)) =
      Coalgebra.counit (R := ℂ) (f * g * h)) ∧
    (∀ f g h : PreBialgebraDual σ,
      LinearMap.mul' ℂ ℂ (TensorProduct.map
        (Coalgebra.counit (R := ℂ) ∘ₗ LinearMap.mulRight ℂ h)
        (Coalgebra.counit (R := ℂ) ∘ₗ LinearMap.mulLeft ℂ f)
        (Coalgebra.comul g)) =
      Coalgebra.counit (R := ℂ) (f * g * h)) ∧
    (Coalgebra.comul (R := ℂ) (1 : PreBialgebraDual σ) ≠ 1 ⊗ₜ[ℂ] 1) ∧
    (LinearMap.mul' ℂ _ (TensorProduct.map LinearMap.id T (Coalgebra.comul Ω)) = 1) ∧
    (LinearMap.mul' ℂ _ (TensorProduct.map T LinearMap.id (Coalgebra.comul Ω)) = 1) ∧
    (∀ f, f * Ω = PreBialgebraDual.targetCounitMap _ f * Ω) ∧
    (∀ f, Ω * f = Ω * PreBialgebraDual.sourceCounitMap _ f) := by
  intro Fus σ T Ω
  have hσ : ∀ i k : Fin 4,
      σ.equiv (BoundaryPreBialgebra.letter i k) = BoundaryPreBialgebra.letter k i :=
    pairGroupoidStar_letter 1 1 (Matrix.one_mul 1) (Matrix.one_mul 1)
  have hUnit :
      (1 : Matrix (Fin 2) (Fin 2) ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ).map (starRingEnd ℂ) =
        ((1 : Matrix (Fin 2) (Fin 2) ℂ).map (starRingEnd ℂ) * 1)ᴴ := by
    simp [Matrix.map_one]
  have hIso : ∀ a b : Fin 1,
      Fus.fusionAnalysis a b = (Fus.fusionSynthesis a b)ᴴ := fun _ _ ↦ by
    simp [Fus, pairGroupoidFamily, lift_one]
  have hComm : ∀ X, Fus.boundaryConjTranspose (σ.equiv X) =
      σ.equiv (Fus.boundaryConjTranspose X) :=
    pairGroupoidStar_comm_conjTranspose 1 1 (Matrix.one_mul 1) (Matrix.one_mul 1) hUnit
  have hStarΩ : star Ω = Ω :=
    pairGroupoidStar_unitBlockIntegral_star 1 1 (Matrix.one_mul 1) (Matrix.one_mul 1)
  have hRow : ∀ i k : Fin 4,
      (∑ j : Fin 4, Fus.tensor 0 (i, j) * (Fus.tensor 0 (k, j))ᴴ).trace =
        if i = k then 1 else 0 := fun i k ↦ by
    change (∑ j : Fin 4, (1 * unit (i, j) * 1) * (1 * unit (k, j) * 1)ᴴ).trace = _
    simp only [Matrix.one_mul, Matrix.mul_one]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun j _ hj ↦ by
      rw [show unit (i, j) = 0 from ite_eq_right hj.symm, Matrix.zero_mul]]
    by_cases hik : i = k
    · rw [← hik, unit_mul_conjTranspose, Matrix.trace_single_eq_same, ite_eq_left rfl]
    · rw [show unit (k, i) = 0 from ite_eq_right (Ne.symm hik), Matrix.conjTranspose_zero,
        Matrix.mul_zero, Matrix.trace_zero, ite_eq_right hik]
  have hRight1 :
      LinearMap.mul' ℂ _ (TensorProduct.map LinearMap.id T (Coalgebra.comul Ω)) = 1 :=
    (Fus.mul'_map_dualAntipode_right_eq_one_iff σ hσ 0).2 hRow
  have hLeft1 :
      LinearMap.mul' ℂ _ (TensorProduct.map T LinearMap.id (Coalgebra.comul Ω)) = 1 := by
    rw [← PreBialgebraDual.star_mul'_map_right_eq_left σ Ω T hStarΩ
      (Fus.comul_unitBlockIntegral_comm σ 0) ((Fus.dualAntipode_star_iff σ).2 hComm),
      hRight1, star_one]
  have hThird : ∀ f, PreBialgebraDual.mul₃ _
      (TensorProduct.map (TensorProduct.map T LinearMap.id) T
        (PreBialgebraDual.comul₂ _ f)) = T f :=
    Fus.thirdAntipode_of_letter σ fun i k ↦ by
      by_cases hik : i = k
      · subst hik
        have hcom₂ : PreBialgebraDual.comul₂ _
            (BoundaryPreBialgebra.letter (Fus := Fus)
              (ε := pairGroupoidCounit 1 1 (Matrix.one_mul 1) (Matrix.one_mul 1))
              (hε := pairGroupoidCounit_letter 1 1 (Matrix.one_mul 1) (Matrix.one_mul 1)) i i) =
            (BoundaryPreBialgebra.letter i i ⊗ₜ[ℂ] BoundaryPreBialgebra.letter i i) ⊗ₜ[ℂ]
              BoundaryPreBialgebra.letter i i := by
          rw [PreBialgebraDual.comul₂, LinearMap.comp_apply, pgCanon_comul_diag,
            LinearMap.rTensor_tmul, pgCanon_comul_diag]
        rw [hcom₂, TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
          PreBialgebraDual.mul₃_tmul]
        refine BoundaryPreBialgebra.toBoundarySpaceAlgEquiv.injective <| funext fun c ↦ ?_
        fin_cases c
        simp only [map_mul, Pi.mul_apply, boundaryAntipodeLike_apply, hσ,
          BoundaryPreBialgebra.toBoundarySpaceAlgEquiv_letter, letter, Fus, pgCanon_tensor]
        exact unit_conjTranspose_mul_conjTranspose i
      · rw [pgCanon_letter_eq_zero i k hik, map_zero, map_zero, map_zero, map_zero]
  have hWeakUnitL :
      (Coalgebra.comul (R := ℂ) (1 : PreBialgebraDual σ) ⊗ₜ[ℂ] (1 : PreBialgebraDual σ)) *
        (TensorProduct.assoc ℂ _ _ _).symm
          ((1 : PreBialgebraDual σ) ⊗ₜ[ℂ] Coalgebra.comul (R := ℂ) (1 : PreBialgebraDual σ)) =
        PreBialgebraDual.comul₂ (PreBialgebraDual σ) 1 :=
    Fus.weakUnit_comul_left_of_letter σ pgCanon_weakUnit_comul_left_letter
  have hWeakUnitR := Fus.weakUnit_comul_right_of_cocommutative σ hWeakUnitL fun i k ↦ by
    by_cases hik : i = k
    · subst hik; rw [pgCanon_comul_diag, TensorProduct.comm_tmul]
    · rw [pgCanon_letter_eq_zero i k hik, map_zero, map_zero]
  have hOrthIdem := PreBialgebraDual.weakUnit_comul_of_two_orth_idempotents
    (BoundaryPreBialgebra.letter (Fus := Fus)
      (ε := pairGroupoidCounit 1 1 (Matrix.one_mul 1) (Matrix.one_mul 1))
      (hε := pairGroupoidCounit_letter 1 1 (Matrix.one_mul 1) (Matrix.one_mul 1)) 0 0)
    (BoundaryPreBialgebra.letter 3 3)
    pgCanon_comul_one (pgCanon_comul_diag 0) (pgCanon_comul_diag 3)
    pgCanon_orth_idempotents.1 pgCanon_orth_idempotents.2.1
    pgCanon_orth_idempotents.2.2.1 pgCanon_orth_idempotents.2.2.2
  have hNonHopf : Coalgebra.comul (R := ℂ) (1 : PreBialgebraDual σ) ≠ 1 ⊗ₜ[ℂ] 1 :=
    PreBialgebraDual.comul_one_ne_tmul_of_counit_mul_ne σ
      (BoundaryPreBialgebra.letter 0 0) (BoundaryPreBialgebra.letter 3 3) <| by
        rw [pgCanon_counit_diag_mul, pgCanon_counit_diag 0, pgCanon_counit_diag 3]
        norm_num [pair]
  refine ⟨Fus.dualAntipode_mul_of_isometricFusion σ hσ hIso,
    Fus.dualAntipode_one_of_hermitianCounit σ hσ (fun _ ↦ Matrix.of (fun _ _ ↦ (1 : ℂ)))
      (fun _ ↦ by ext a b; simp)
      (fun X ↦ by
        rw [pairGroupoidCounit, tracePairing_apply, tracePairing_apply, Finset.univ_unique,
          Finset.sum_singleton, Finset.sum_singleton]
        change (1 * Matrix.of (fun _ _ ↦ (1 : ℂ)) * 1 * X 0).trace =
          (Matrix.of (fun _ _ ↦ (1 : ℂ)) * X 0).trace
        simp),
    (Fus.dualAntipode_involutive_iff σ).2 hComm, (Fus.dualAntipode_star_iff σ).2 hComm,
    mul'_map_right_eq_targetCounit_of_letter Fus σ fun i k ↦ by
      rw [BoundaryPreBialgebra.comul_letter, map_sum, map_sum, pgCanon_targetCounit]
      by_cases hik : i = k
      · subst hik; rw [Finset.sum_eq_single i]
        · refine BoundaryPreBialgebra.toBoundarySpaceAlgEquiv.injective <| funext fun c ↦ ?_
          fin_cases c
          simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.mul'_apply, map_mul,
            Pi.mul_apply, BoundaryPreBialgebra.toBoundarySpaceAlgEquiv_letter,
            boundaryAntipodeLike_apply, hσ, AlgEquiv.apply_symm_apply, ↓reduceIte, letter,
            Fus, pgCanon_tensor]
          exact unit_mul_conjTranspose i
        · intro j _ hji
          rw [pgCanon_letter_eq_zero i j hji.symm, TensorProduct.zero_tmul, map_zero, map_zero]
        · intro h; exact absurd (Finset.mem_univ i) h
      · rw [Finset.sum_eq_zero]
        · exact BoundaryPreBialgebra.toBoundarySpaceAlgEquiv.injective <| funext fun c ↦ by
            fin_cases c; simp [hik]
        · intro j _; by_cases hij : i = j
          · subst hij
            rw [pgCanon_letter_eq_zero i k hik, TensorProduct.tmul_zero, map_zero, map_zero]
          · rw [pgCanon_letter_eq_zero i j hij, TensorProduct.zero_tmul, map_zero, map_zero],
    mul'_map_left_eq_sourceCounit_of_letter Fus σ fun i k ↦ by
      rw [BoundaryPreBialgebra.comul_letter, map_sum, map_sum, pgCanon_sourceCounit]
      by_cases hik : i = k
      · subst hik; rw [Finset.sum_eq_single i]
        · refine BoundaryPreBialgebra.toBoundarySpaceAlgEquiv.injective <| funext fun c ↦ ?_
          fin_cases c
          simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.mul'_apply, map_mul,
            Pi.mul_apply, BoundaryPreBialgebra.toBoundarySpaceAlgEquiv_letter,
            boundaryAntipodeLike_apply, hσ, AlgEquiv.apply_symm_apply, ↓reduceIte, letter,
            Fus, pgCanon_tensor]
          exact unit_conjTranspose_mul i
        · intro j _ hji
          rw [pgCanon_letter_eq_zero i j hji.symm, TensorProduct.zero_tmul, map_zero, map_zero]
        · intro h; exact absurd (Finset.mem_univ i) h
      · rw [Finset.sum_eq_zero]
        · exact BoundaryPreBialgebra.toBoundarySpaceAlgEquiv.injective <| funext fun c ↦ by
            fin_cases c; simp [hik]
        · intro j _; by_cases hij : i = j
          · subst hij
            rw [pgCanon_letter_eq_zero i k hik, TensorProduct.tmul_zero, map_zero, map_zero]
          · rw [pgCanon_letter_eq_zero i j hij, TensorProduct.zero_tmul, map_zero, map_zero],
    hThird, hWeakUnitL, hWeakUnitR,
    PreBialgebraDual.weakCounit_mul_left_of_weakUnit_comul σ hOrthIdem.1,
    PreBialgebraDual.weakCounit_mul_right_of_weakUnit_comul σ hOrthIdem.2,
    hNonHopf, hRight1, hLeft1,
    (Fus.weakHopfLeftHaar_unitBlockIntegral_iff σ 0).2 fun c i k ↦ by
      fin_cases c
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pgCanon_targetCounit i j, AlgEquiv.apply_symm_apply]
      dsimp only [Fus]; rw [pgCanon_tensor, pgCanon_tensor]
      exact unit_trace_smul_left i j k,
    (Fus.weakHopfRightHaar_unitBlockIntegral_iff σ 0).2 fun c i k ↦ by
      fin_cases c
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pgCanon_sourceCounit j k, AlgEquiv.apply_symm_apply]
      dsimp only [Fus]; rw [pgCanon_tensor, pgCanon_tensor]
      exact unit_trace_smul_right i j k⟩

private theorem conjTranspose_mul_unit_zero_mul_apply (U V : Matrix (Fin 2) (Fin 2) ℂ)
    (a b : Fin 2) : (U * unit (0, 0) * V)ᴴ a b = star (U b 0 * V 0 a) := by
  rw [unit_self, Matrix.conjTranspose_apply, show pair 0 = (0, 0) from rfl]
  simp only [Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two, ite_true, zero_ne_one,
    and_true, and_false, true_and, ite_false, mul_one, mul_zero, zero_mul, add_zero]

private theorem pgConj_not_mul (U V : Matrix (Fin 2) (Fin 2) ℂ)
    (hUV : U * V = 1) (hVU : V * U = 1)
    (hne : ∑ x : Fin 2, ∑ y : Fin 2,
        U 0 x * U 0 x * (V * (U * unit (0, 0) * V)ᴴ * U) x y * (V y 0 * V y 1) ≠
      (U * unit (0, 0) * V)ᴴ 0 0 * (U * unit (0, 0) * V)ᴴ 0 1) :
    ∃ f g,
      (pairGroupoidFamily U V hUV hVU).dualAntipode (pairGroupoidStar U V hUV hVU) (f * g) ≠
      (pairGroupoidFamily U V hUV hVU).dualAntipode (pairGroupoidStar U V hUV hVU) g *
      (pairGroupoidFamily U V hUV hVU).dualAntipode (pairGroupoidStar U V hUV hVU) f := by
  have hnot : ¬ ∀ f g,
      (pairGroupoidFamily U V hUV hVU).dualAntipode (pairGroupoidStar U V hUV hVU) (f * g) =
      (pairGroupoidFamily U V hUV hVU).dualAntipode (pairGroupoidStar U V hUV hVU) g *
      (pairGroupoidFamily U V hUV hVU).dualAntipode (pairGroupoidStar U V hUV hVU) f := by
    intro hmul
    have h00 := ((pairGroupoidFamily U V hUV hVU).dualAntipode_mul_iff
      (pairGroupoidStar U V hUV hVU) (pairGroupoidStar_letter U V hUV hVU)).1 hmul 0 0
    have hp := coproduct_conjTranspose_eq_of_comul_eq (pairGroupoidFamily U V hUV hVU) h00 0 0
    let z0 : Fin ((pairGroupoidFamily U V hUV hVU).bondDim 0) := ⟨0, by change 0 < 2; decide⟩
    let z1 : Fin ((pairGroupoidFamily U V hUV hVU).bondDim 0) := ⟨1, by change 1 < 2; decide⟩
    have hp0 := congrArg (fun M : Matrix _ _ ℂ ↦ M (z0, z0) (z0, z1)) hp
    rw [Matrix.sum_apply] at hp0
    simp only [Matrix.kroneckerMap_apply, coproduct_apply, Fin.sum_univ_four] at hp0
    have hZ : ∀ i k : Fin 4, i ≠ k → (U * unit (i, k) * V)ᴴ = 0 := fun i k hik ↦ by
      simp [unit, hik]
    change (((U ⊗ₖ U) * embed * lift V) * lift ((U * unit (0, 0) * V)ᴴ) *
        (lift U * embedᴴ * (V ⊗ₖ V))) (0, 0) (0, 1) =
      ((U * unit (0, 0) * V)ᴴ 0 0 * (U * unit (0, 0) * V)ᴴ 0 1 +
       (U * unit (0, 1) * V)ᴴ 0 0 * (U * unit (1, 0) * V)ᴴ 0 1 +
       (U * unit (0, 2) * V)ᴴ 0 0 * (U * unit (2, 0) * V)ᴴ 0 1 +
       (U * unit (0, 3) * V)ᴴ 0 0 * (U * unit (3, 0) * V)ᴴ 0 1) at hp0
    rw [pgConj_coproduct_zero_one, hZ 0 1 (by decide), hZ 0 2 (by decide),
      hZ 0 3 (by decide)] at hp0
    exact hne (by simpa only [Matrix.zero_apply, zero_mul, add_zero] using hp0)
  push Not at hnot; exact hnot

/-- The unit block of `S (S X)` for the boundary map `S X = (σ X)ᴴ` of the pair-groupoid
model, when every block of `X` is `M`, as an explicit conjugation of `M`. -/
private theorem pairGroupoid_boundaryAntipodeLike_twice_apply (U V : Matrix (Fin 2) (Fin 2) ℂ)
    (hUV : U * V = 1) (hVU : V * U = 1) (M : Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin 2) :
    BoundaryPreBialgebra.toBoundarySpaceAlgEquiv
        ((pairGroupoidFamily U V hUV hVU).boundaryAntipodeLike (pairGroupoidStar U V hUV hVU)
          ((pairGroupoidFamily U V hUV hVU).boundaryAntipodeLike (pairGroupoidStar U V hUV hVU)
            ((BoundaryPreBialgebra.toBoundarySpaceAlgEquiv (ε := pairGroupoidCounit U V hUV hVU)
              (hε := pairGroupoidCounit_letter U V hUV hVU)).symm fun _ ↦ M))) 0 a b =
      ((U.map (starRingEnd ℂ) * V).map (starRingEnd ℂ) *
        (((U.map (starRingEnd ℂ) * V).map (starRingEnd ℂ) * M.map (starRingEnd ℂ) *
          (U * V.map (starRingEnd ℂ)).map (starRingEnd ℂ))ᴴ).map (starRingEnd ℂ) *
        (U * V.map (starRingEnd ℂ)).map (starRingEnd ℂ))ᴴ a b :=
  rfl

/-- Non-unitary bond-gauge counterexample (`U = !![1, I; 0, 1]`): `S² ≠ id`, `T² ≠ id`,
`T ∘ star ≠ star ∘ T`, `T (f * g) ≠ T g * T f`, and `T 1 ≠ 1`. -/
theorem pairGroupoid_nonunitary_counterexample :
    let U : Matrix (Fin 2) (Fin 2) ℂ := !![1, Complex.I; 0, 1]
    let V : Matrix (Fin 2) (Fin 2) ℂ := !![1, -Complex.I; 0, 1]
    have hUV : U * V = 1 := by ext a b; fin_cases a <;> fin_cases b <;> simp [U, V]
    have hVU : V * U = 1 := by ext a b; fin_cases a <;> fin_cases b <;> simp [U, V]
    let Fus := pairGroupoidFamily U V hUV hVU
    let σ := pairGroupoidStar U V hUV hVU
    (∃ X, Fus.boundaryAntipodeLike σ (Fus.boundaryAntipodeLike σ X) ≠ X) ∧
    (∃ f, Fus.dualAntipode σ (Fus.dualAntipode σ f) ≠ f) ∧
    (∃ f, Fus.dualAntipode σ (star f) ≠ star (Fus.dualAntipode σ f)) ∧
    (∃ f g, Fus.dualAntipode σ (f * g) ≠ Fus.dualAntipode σ g * Fus.dualAntipode σ f) ∧
    Fus.dualAntipode σ 1 ≠ 1 := by
  intro U V hUV hVU Fus σ
  have hσ := pairGroupoidStar_letter U V hUV hVU
  let X0 : Fus.BoundaryPreBialgebra (pairGroupoidCounit U V hUV hVU)
      (pairGroupoidCounit_letter U V hUV hVU) :=
    BoundaryPreBialgebra.toBoundarySpaceAlgEquiv.symm fun _ ↦
      (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ) : Matrix (Fin 2) (Fin 2) ℂ)
  have hSS : Fus.boundaryAntipodeLike σ (Fus.boundaryAntipodeLike σ X0) ≠ X0 := fun h ↦ by
    have h10 := (pairGroupoid_boundaryAntipodeLike_twice_apply U V hUV hVU
      (Matrix.single 0 1 1) 1 0).symm.trans (congrFun (congrFun (congrFun (congrArg
        BoundaryPreBialgebra.toBoundarySpaceAlgEquiv h) 0) ⟨1, by decide⟩) ⟨0, by decide⟩)
    change _ = (Matrix.single (0 : Fin 2) 1 (1 : ℂ)) 1 0 at h10
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
      Matrix.single_apply, Fin.sum_univ_two] at h10
    norm_num [U, V] at h10
  have hNotInv : ¬ ∀ f, Fus.dualAntipode σ (Fus.dualAntipode σ f) = f := fun hall ↦
    hSS (((Fus.boundaryAntipodeLike_involutive_iff_comm_conjTranspose σ).2
      ((Fus.dualAntipode_involutive_iff σ).1 hall)) X0)
  have hNotStar : ¬ ∀ f, Fus.dualAntipode σ (star f) = star (Fus.dualAntipode σ f) :=
    fun hall ↦
      hNotInv ((Fus.dualAntipode_involutive_iff σ).2 ((Fus.dualAntipode_star_iff σ).1 hall))
  have hOneNe : Fus.dualAntipode σ 1 ≠ 1 := fun h1 ↦ by
    have h00 := (Fus.dualAntipode_one_iff σ hσ).1 h1 0 0
    change pairGroupoidCounit U V hUV hVU (fun _ ↦ (U * unit (0, 0) * V)ᴴ) = 1 at h00
    rw [pairGroupoidCounit, tracePairing_apply, Finset.univ_unique, Finset.sum_singleton] at h00
    change (U * Matrix.of (fun _ _ ↦ (1 : ℂ)) * V * (U * unit (0, 0) * V)ᴴ).trace = 1 at h00
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, unit, pair, Matrix.single_apply, Fin.sum_univ_two, ↓reduceIte] at h00
    have him := congrArg Complex.im h00; norm_num [U, V] at him
  have hNotMul : ∃ f g,
      Fus.dualAntipode σ (f * g) ≠ Fus.dualAntipode σ g * Fus.dualAntipode σ f := by
    dsimp only [Fus, σ]
    exact pgConj_not_mul U V hUV hVU fun hp ↦ by
      let M0 : Matrix (Fin 2) (Fin 2) ℂ := (U * unit (0, 0) * V)ᴴ
      change ∑ x : Fin 2, ∑ y : Fin 2, U 0 x * U 0 x * (V * M0 * U) x y * (V y 0 * V y 1) =
        M0 0 0 * M0 0 1 at hp
      have hM0 : ∀ a b : Fin 2, M0 a b = if a = 0 ∧ b = 0 then 1 else
          if a = 1 ∧ b = 0 then Complex.I else 0 := fun a b ↦ by
        refine (conjTranspose_mul_unit_zero_mul_apply U V a b).trans ?_
        fin_cases a <;> fin_cases b <;> simp [U, V]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, hM0] at hp
      simp only [U, V, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] at hp
      have hre := congrArg Complex.re hp; norm_num at hre
  exact ⟨⟨X0, hSS⟩, not_forall.1 hNotInv, not_forall.1 hNotStar, hNotMul, hOneNe⟩

/-- Unitary-gauge, non-isometric-fusion counterexample (`U = !![1, 1; 0, 1]`): `T² = id` and
`T ∘ star = star ∘ T` hold, while `T (f * g) = T g * T f` and `T 1 = 1` fail. -/
theorem pairGroupoid_unitary_nonisometric_counterexample :
    let U : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 1]
    let V : Matrix (Fin 2) (Fin 2) ℂ := !![1, -1; 0, 1]
    have hUV : U * V = 1 := by ext a b; fin_cases a <;> fin_cases b <;> simp [U, V]
    have hVU : V * U = 1 := by ext a b; fin_cases a <;> fin_cases b <;> simp [U, V]
    let Fus := pairGroupoidFamily U V hUV hVU
    let σ := pairGroupoidStar U V hUV hVU
    (∀ f, Fus.dualAntipode σ (Fus.dualAntipode σ f) = f) ∧
    (∀ f, Fus.dualAntipode σ (star f) = star (Fus.dualAntipode σ f)) ∧
    (∃ f g, Fus.dualAntipode σ (f * g) ≠ Fus.dualAntipode σ g * Fus.dualAntipode σ f) ∧
    Fus.dualAntipode σ 1 ≠ 1 := by
  intro U V hUV hVU Fus σ
  have hσ := pairGroupoidStar_letter U V hUV hVU
  have hUnit : U * V.map (starRingEnd ℂ) = (U.map (starRingEnd ℂ) * V)ᴴ := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [U, V, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  have hComm := pairGroupoidStar_comm_conjTranspose U V hUV hVU hUnit
  have hOneNe : Fus.dualAntipode σ 1 ≠ 1 := fun h1 ↦ by
    have h00 := (Fus.dualAntipode_one_iff σ hσ).1 h1 0 0
    change pairGroupoidCounit U V hUV hVU (fun _ ↦ (U * unit (0, 0) * V)ᴴ) = 1 at h00
    rw [pairGroupoidCounit, tracePairing_apply, Finset.univ_unique, Finset.sum_singleton] at h00
    change (U * Matrix.of (fun _ _ ↦ (1 : ℂ)) * V * (U * unit (0, 0) * V)ᴴ).trace = 1 at h00
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, unit, pair, Matrix.single_apply, Fin.sum_univ_two, ↓reduceIte] at h00
    norm_num [U, V] at h00
  have hNotMul : ∃ f g,
      Fus.dualAntipode σ (f * g) ≠ Fus.dualAntipode σ g * Fus.dualAntipode σ f := by
    dsimp only [Fus, σ]
    exact pgConj_not_mul U V hUV hVU fun hp ↦ by
      let M0 : Matrix (Fin 2) (Fin 2) ℂ := (U * unit (0, 0) * V)ᴴ
      change ∑ x : Fin 2, ∑ y : Fin 2, U 0 x * U 0 x * (V * M0 * U) x y * (V y 0 * V y 1) =
        M0 0 0 * M0 0 1 at hp
      have hM0 : ∀ a b : Fin 2, M0 a b = if a = 0 ∧ b = 0 then 1 else
          if a = 1 ∧ b = 0 then -1 else 0 := fun a b ↦ by
        refine (conjTranspose_mul_unit_zero_mul_apply U V a b).trans ?_
        fin_cases a <;> fin_cases b <;> simp [U, V]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, hM0] at hp
      simp only [U, V, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] at hp
      norm_num at hp
  exact ⟨(Fus.dualAntipode_involutive_iff σ).2 hComm, (Fus.dualAntipode_star_iff σ).2 hComm,
    hNotMul, hOneNe⟩

end PairGroupoidModel

end CompleteZipperFusionFamily

end MPOTensor
