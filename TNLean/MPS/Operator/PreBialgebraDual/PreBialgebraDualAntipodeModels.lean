/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.PreBialgebraDual.PreBialgebraDualAntipode
import TNLean.MPS.Operator.PreBialgebraDual.PreBialgebraDualHaar

/-!
# Group Hopf algebra and higher-bond counterexamples for dual fusion Haar invariance

We construct two finite models complementing `PreBialgebraDualPairGroupoid`:

* `zmodTwoFusionFamily`: the `ℤ₂` group fusion family (`r = 2`, `d = 2`, `bondDim c = 1`) whose
  dual is the C\*-Hopf algebra `ℂ[ℤ₂]` with both unit-block convolution identities holding at
  `e₀ = 0`, yet `Ω₀` fails both Hopf and weak-Hopf Haar invariance on `c = 1` (witnessing
  sharpness of `card_le_one_of_hopfLeftHaar_of_bondDim_eq_one`).
* `rowNotColTensor`: an injective `d = 2`, `D = 2` tensor with non-unitary involutive
  physical-adjoint gauge `G = !![0, 5/4; 4/5, 0]` that is row-orthonormal yet fails
  column-orthonormality (witnessing sharpness of `bondDim e₀ = 1` and gauge unitarity for the
  second convolution identity).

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

section HaarModels

/-- Fusion multiplicities of the group `ℤ₂`. -/
abbrev zmodTwoMult (a b c : Fin 2) : ℕ := if a + b = c then 1 else 0

/-- The one-dimensional matrix product operator of the shift by `c` on two values. -/
abbrev zmodTwoLetter (c : Fin 2) (ik : Fin 2 × Fin 2) : Matrix (Fin 1) (Fin 1) ℂ :=
  Matrix.of fun _ _ ↦ if ik.1 + c = ik.2 then 1 else 0

private theorem zmodTwo_analysis_mul_synthesis (a b : Fin 2) :
    (Matrix.of fun _ _ ↦ 1 :
        Matrix ((c : Fin 2) × (Fin (zmodTwoMult a b c) × Fin 1)) (Fin 1 × Fin 1) ℂ) *
      (Matrix.of fun _ _ ↦ 1 :
        Matrix (Fin 1 × Fin 1) ((c : Fin 2) × (Fin (zmodTwoMult a b c) × Fin 1)) ℂ) = 1 := by
  ext ⟨c, μ, x⟩ ⟨c', μ', x'⟩
  have hc : a + b = c := by
    by_contra h; simp only [zmodTwoMult, h, ↓reduceIte] at μ; exact Fin.elim0 μ
  have hc' : a + b = c' := by
    by_contra h; simp only [zmodTwoMult, h, ↓reduceIte] at μ'; exact Fin.elim0 μ'
  subst hc; cases hc'; fin_cases x; fin_cases x'
  have hμ : μ = μ' := Fin.ext (by
    have := μ.isLt; have := μ'.isLt; simp only [zmodTwoMult, ↓reduceIte] at *; omega)
  subst hμ; simp [Matrix.mul_apply]

private theorem zmodTwo_pairLetter_eq (a b i k : Fin 2) :
    (∑ j : Fin 2, zmodTwoLetter a (i, j) ⊗ₖ zmodTwoLetter b (j, k)) =
      (Matrix.of fun _ _ ↦ 1 :
          Matrix (Fin 1 × Fin 1) ((c : Fin 2) × (Fin (zmodTwoMult a b c) × Fin 1)) ℂ) *
        Matrix.blockDiagonal' (fun c ↦
          (1 : Matrix (Fin (zmodTwoMult a b c)) (Fin (zmodTwoMult a b c)) ℂ) ⊗ₖ
            zmodTwoLetter c (i, k)) *
        (Matrix.of fun _ _ ↦ 1 :
          Matrix ((c : Fin 2) × (Fin (zmodTwoMult a b c) × Fin 1)) (Fin 1 × Fin 1) ℂ) := by
  ext ⟨x, y⟩ ⟨z, w⟩; fin_cases x; fin_cases y; fin_cases z; fin_cases w
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.mul_apply, Matrix.of_apply,
    Matrix.blockDiagonal'_apply, Fintype.sum_sigma, Fintype.sum_prod_type, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, one_mul, mul_one, Matrix.one_apply]
  have hlhs : (∑ j : Fin 2,
      (if i + a = j then (1 : ℂ) else 0) * (if j + b = k then 1 else 0)) =
      if i + (a + b) = k then 1 else 0 := by
    rw [Finset.sum_eq_single (i + a)]
    · simp [add_assoc]
    · intro j _ hj; simp [hj.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hlhs, Finset.sum_eq_single (a + b)]
  · let h0 : Fin (if a + b = a + b then 1 else 0) := ⟨0, by simp⟩
    have huniq : ∀ μ : Fin (if a + b = a + b then 1 else 0), μ = h0 := fun μ ↦
      Fin.ext (by have hlt : μ.val < 1 := (by simpa using μ.isLt); simp only [h0]; omega)
    rw [Finset.sum_eq_single h0 (fun μ _ hμ ↦ absurd (huniq μ) hμ)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single (a + b) (fun c _ hc ↦ by simp [zmodTwoMult, hc.symm])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single h0 (fun μ _ hμ ↦ absurd (huniq μ) hμ)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  · intro c _ hc; simp [zmodTwoMult, hc.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The `ℤ₂` group fusion family (`r = 2`, `d = 2`, `bondDim c = 1`) realizing `ℂ[ℤ₂]`. -/
def zmodTwoFusionFamily : CompleteZipperFusionFamily (Fin 2) (Fin 2) where
  bondDim _ := 1
  bondDim_pos _ := by decide
  tensor c ik := Matrix.of fun _ _ ↦ if ik.1 + c = ik.2 then 1 else 0
  tensor_injective c := by
    change Submodule.span ℂ _ = ⊤; refine top_unique fun X _ ↦ ?_
    have h1 : (Matrix.of fun _ _ : Fin 1 ↦ if (0 : Fin 2) + c = c then (1 : ℂ) else 0) = 1 := by
      ext a b; fin_cases a; fin_cases b; simp
    have hX : X = X 0 0 • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      ext a b; fin_cases a; fin_cases b; simp
    rw [hX, ← h1]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(0, c), rfl⟩)
  fusionMultiplicity a b c := if a + b = c then 1 else 0
  fusionSynthesis _ _ := Matrix.of fun _ _ ↦ 1
  fusionAnalysis _ _ := Matrix.of fun _ _ ↦ 1
  analysis_mul_synthesis := by exact zmodTwo_analysis_mul_synthesis
  pairLetter_eq_synthesis_mul_directSum_mul_analysis := by exact zmodTwo_pairLetter_eq
  pairLetter_mul_synthesis a b i k := by
    rw [zmodTwo_pairLetter_eq, Matrix.mul_assoc, zmodTwo_analysis_mul_synthesis, Matrix.mul_one]
  analysis_mul_pairLetter a b i k := by
    rw [zmodTwo_pairLetter_eq, Matrix.mul_assoc, ← Matrix.mul_assoc,
      zmodTwo_analysis_mul_synthesis, Matrix.one_mul]
  blockLeftInverse s ik := if ik = (0, s.1) then 1 else 0
  blockLeftInverse_apply c d x y x' y' := by
    fin_cases x; fin_cases y; fin_cases x'; fin_cases y'; fin_cases c <;> fin_cases d <;> simp

theorem zmodTwoCounit_letter (i k : Fin 2) :
    zmodTwoFusionFamily.identityBlockCounit 0 (zmodTwoFusionFamily.letter i k) =
      if i = k then 1 else 0 :=
  zmodTwoFusionFamily.identityBlockCounit_letter 0 (fun i k ↦ by
    ext a b; fin_cases a; fin_cases b; fin_cases i <;> fin_cases k <;>
      simp [zmodTwoFusionFamily]) i k

private theorem zmodTwoAdj (c i k : Fin 2) :
    physicalAdjointTensor (zmodTwoFusionFamily.tensor c) (i, k) =
      (1 : Matrix (Fin (zmodTwoFusionFamily.bondDim c))
          (Fin (zmodTwoFusionFamily.bondDim c)) ℂ) *
        zmodTwoFusionFamily.tensor c (i, k) *
        (1 : Matrix (Fin (zmodTwoFusionFamily.bondDim c))
          (Fin (zmodTwoFusionFamily.bondDim c)) ℂ) := by
  rw [Matrix.one_mul, Matrix.mul_one]
  ext a b; fin_cases a; fin_cases b; fin_cases c <;> fin_cases i <;> fin_cases k <;>
    simp [physicalAdjointTensor_apply, zmodTwoFusionFamily]

/-- The star operation on the boundary algebra of the group with two elements. -/
def zmodTwoStar :
    PreBialgebraBoundaryStar (zmodTwoFusionFamily.BoundaryPreBialgebra
      (zmodTwoFusionFamily.identityBlockCounit 0) zmodTwoCounit_letter) :=
  zmodTwoFusionFamily.boundaryStarOfGauge
    (zmodTwoFusionFamily.identityBlockCounit 0) zmodTwoCounit_letter
    (fun c ↦ c)
    (fun c ↦ (1 : Matrix (Fin (zmodTwoFusionFamily.bondDim c))
      (Fin (zmodTwoFusionFamily.bondDim c)) ℂ))
    (fun c ↦ (1 : Matrix (Fin (zmodTwoFusionFamily.bondDim c))
      (Fin (zmodTwoFusionFamily.bondDim c)) ℂ))
    (fun _ ↦ Matrix.one_mul 1) (by exact zmodTwoAdj)

/-- On the `ℤ₂` group Hopf algebra (`r = 2`, `bondDim c = 1`), all C\*-Hopf antipode axioms and
both unit-block convolution identities hold at `e₀ = 0`, yet `Ω₀` fails both Hopf and weak-Hopf
left and right Haar invariance on the non-unit block `c = 1`. -/
theorem zmodTwo_fullHopf_yet_not_haar :
    let Fus := zmodTwoFusionFamily
    let σ := zmodTwoStar
    let T := Fus.dualAntipode σ
    let Ω := Fus.unitBlockIntegral σ 0
    (∀ f g, T (f * g) = T g * T f) ∧ T 1 = 1 ∧
    (∀ f, T (T f) = f) ∧ (∀ f, T (star f) = star (T f)) ∧
    Coalgebra.comul (R := ℂ) (1 : PreBialgebraDual σ) = 1 ⊗ₜ[ℂ] 1 ∧
    (LinearMap.mul' ℂ _ (TensorProduct.map LinearMap.id T (Coalgebra.comul Ω)) = 1) ∧
    (LinearMap.mul' ℂ _ (TensorProduct.map T LinearMap.id (Coalgebra.comul Ω)) = 1) ∧
    (∃ f, f * Ω ≠ Coalgebra.counit (R := ℂ) f • Ω) ∧
    (∃ f, f * Ω ≠ PreBialgebraDual.targetCounitMap _ f * Ω) ∧
    (∃ f, Ω * f ≠ Ω * PreBialgebraDual.sourceCounitMap _ f) := by
  intro Fus σ T Ω
  have hσ : ∀ i k,
      σ.equiv (BoundaryPreBialgebra.letter i k) = BoundaryPreBialgebra.letter k i :=
    Fus.boundaryStarOfGauge_letter _ _ (fun c ↦ c) _ _ (fun _ ↦ Matrix.one_mul 1) zmodTwoAdj
  have hIso : ∀ a b : Fin 2,
      Fus.fusionAnalysis a b = (Fus.fusionSynthesis a b)ᴴ := fun _ _ ↦ by
    ext ⟨c, μ, x⟩ ⟨y, z⟩; simp [Fus, zmodTwoFusionFamily, Matrix.conjTranspose_apply]
  have hComm : ∀ X, Fus.boundaryConjTranspose (σ.equiv X) =
      σ.equiv (Fus.boundaryConjTranspose X) :=
    Fus.boundaryStarOfGauge_comm_conjTranspose_of_unitary
      (fun c ↦ c) _ _ (fun _ ↦ Matrix.one_mul 1) zmodTwoAdj
      (fun _ ↦ Matrix.conjTranspose_one.symm)
  have hRow : ∀ i k : Fin 2,
      (∑ j : Fin 2, Fus.tensor 0 (i, j) * (Fus.tensor 0 (k, j))ᴴ).trace =
        if i = k then 1 else 0 := fun i k ↦ by
    change (∑ j : Fin 2, (Matrix.of fun _ _ : Fin 1 ↦ if i + 0 = j then (1 : ℂ) else 0) *
      (Matrix.of fun _ _ : Fin 1 ↦ if k + 0 = j then (1 : ℂ) else 0)ᴴ).trace = _
    fin_cases i <;> fin_cases k <;>
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hComul1 : Coalgebra.comul (R := ℂ) (1 : PreBialgebraDual σ) = 1 ⊗ₜ[ℂ] 1 :=
    PreBialgebraDual.pairTensorEquiv_injective_ext σ fun X Y ↦ by
      rw [PreBialgebraDual.pairTensorEquiv_comul, PreBialgebraDual.pairTensorEquiv_tmul,
        PreBialgebraDual.toConv_one]
      change Coalgebra.counit (R := ℂ) (X * Y) =
        Coalgebra.counit (R := ℂ) X * Coalgebra.counit (R := ℂ) Y
      rw [BoundaryPreBialgebra.counit_apply, BoundaryPreBialgebra.counit_apply,
        BoundaryPreBialgebra.counit_apply, map_mul]
      have hε0 : ∀ Z : zmodTwoFusionFamily.BoundarySpace,
          zmodTwoFusionFamily.identityBlockCounit 0 Z = (Z 0).trace := fun Z ↦ by
        simp only [identityBlockCounit, LinearMap.coe_mk, AddHom.coe_mk]
        change (↑(1 : ℕ) : ℂ)⁻¹ * (Z 0).trace = (Z 0).trace; simp
      rw [hε0, hε0, hε0, Pi.mul_apply]
      have htr : ∀ A B : Matrix (Fin (zmodTwoFusionFamily.bondDim 0))
          (Fin (zmodTwoFusionFamily.bondDim 0)) ℂ,
          (A * B).trace = A.trace * B.trace := fun A B ↦ by
        let z0 : Fin (zmodTwoFusionFamily.bondDim 0) := ⟨0, zmodTwoFusionFamily.bondDim_pos 0⟩
        have h0 : ∀ a : Fin (zmodTwoFusionFamily.bondDim 0), a = z0 := fun a ↦
          Fin.ext (Nat.lt_one_iff.1 a.isLt)
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply,
          Fintype.sum_eq_single z0 (fun a ha ↦ absurd (h0 a) ha)]
      exact htr _ _
  let z1 : Fin (Fus.bondDim 1) := ⟨0, Fus.bondDim_pos 1⟩
  have hNotHopfL : ∃ f, f * Ω ≠ Coalgebra.counit (R := ℂ) f • Ω := by
    refine ⟨Fus.blockEntryFunctional σ 1 z1 z1, fun h ↦ ?_⟩
    have h01 := congrArg
      (fun g : PreBialgebraDual σ ↦ g.toConv (BoundaryPreBialgebra.letter 0 1)) h
    rw [Fus.mul_unitBlockIntegral_letter, PreBialgebraDual.toConv_smul, WithConv.ofConv_smul,
      LinearMap.smul_apply, smul_eq_mul, PreBialgebraDual.counit_apply, unitBlockIntegral_apply,
      blockEntryFunctional_apply, blockEntryFunctional_apply, map_sum, Finset.sum_apply,
      Matrix.sum_apply] at h01
    simp only [map_smul, Pi.smul_apply, Matrix.smul_apply,
      BoundaryPreBialgebra.toBoundarySpaceAlgEquiv_letter, map_one, Pi.one_apply,
      Matrix.one_apply_eq, Fin.sum_univ_two, smul_eq_mul] at h01
    change (Matrix.of fun _ _ : Fin 1 ↦ if (0 : Fin 2) + 0 = 1 then (1 : ℂ) else 0).trace *
        (if (0 : Fin 2) + 1 = 0 then (1 : ℂ) else 0) +
      (Matrix.of fun _ _ : Fin 1 ↦ if (1 : Fin 2) + 0 = 1 then (1 : ℂ) else 0).trace *
        (if (0 : Fin 2) + 1 = 1 then (1 : ℂ) else 0) =
      1 * (Matrix.of fun _ _ : Fin 1 ↦ if (0 : Fin 2) + 0 = 1 then (1 : ℂ) else 0).trace at h01
    simp [Matrix.trace, Matrix.diag] at h01
  have hNotWhaL : ∃ f, f * Ω ≠ PreBialgebraDual.targetCounitMap _ f * Ω := by
    obtain ⟨f, hf⟩ := hNotHopfL
    exact ⟨f, fun h ↦ hf <| by
      rwa [PreBialgebraDual.targetCounitMap_eq_counit_smul_one hComul1, smul_mul_assoc,
        one_mul] at h⟩
  have hNotWhaR : ∃ f, Ω * f ≠ Ω * PreBialgebraDual.sourceCounitMap _ f := by
    refine ⟨Fus.blockEntryFunctional σ 1 z1 z1, fun h ↦ ?_⟩
    rw [PreBialgebraDual.sourceCounitMap_eq_counit_smul_one hComul1, mul_smul_comm, mul_one] at h
    have h01 := congrArg
      (fun g : PreBialgebraDual σ ↦ g.toConv (BoundaryPreBialgebra.letter 0 1)) h
    rw [Fus.unitBlockIntegral_mul_letter, PreBialgebraDual.toConv_smul, WithConv.ofConv_smul,
      LinearMap.smul_apply, smul_eq_mul, PreBialgebraDual.counit_apply, unitBlockIntegral_apply,
      blockEntryFunctional_apply, blockEntryFunctional_apply, map_sum, Finset.sum_apply,
      Matrix.sum_apply] at h01
    simp only [map_smul, Pi.smul_apply, Matrix.smul_apply,
      BoundaryPreBialgebra.toBoundarySpaceAlgEquiv_letter, map_one, Pi.one_apply,
      Matrix.one_apply_eq, Fin.sum_univ_two, smul_eq_mul] at h01
    change (Matrix.of fun _ _ : Fin 1 ↦ if (0 : Fin 2) + 0 = 0 then (1 : ℂ) else 0).trace *
        (if (0 : Fin 2) + 1 = 1 then (1 : ℂ) else 0) +
      (Matrix.of fun _ _ : Fin 1 ↦ if (0 : Fin 2) + 0 = 1 then (1 : ℂ) else 0).trace *
        (if (1 : Fin 2) + 1 = 1 then (1 : ℂ) else 0) =
      1 * (Matrix.of fun _ _ : Fin 1 ↦ if (0 : Fin 2) + 0 = 1 then (1 : ℂ) else 0).trace at h01
    simp [Matrix.trace, Matrix.diag] at h01
  exact ⟨Fus.dualAntipode_mul_of_isometricFusion σ hσ hIso,
    Fus.dualAntipode_one_of_hermitianCounit σ hσ (fun c ↦ if c = 0 then 1 else 0)
      (fun c ↦ by split_ifs <;> simp)
      (fun X ↦ by
        rw [tracePairing_apply, Fin.sum_univ_two]
        simp only [identityBlockCounit, LinearMap.coe_mk, AddHom.coe_mk]
        change (↑(1 : ℕ) : ℂ)⁻¹ * (X 0).trace = _; simp),
    (Fus.dualAntipode_involutive_iff σ).2 hComm, (Fus.dualAntipode_star_iff σ).2 hComm,
    hComul1, (Fus.mul'_map_dualAntipode_right_eq_one_iff σ hσ 0).2 hRow,
    Fus.mul'_map_dualAntipode_left_eq_one_of_bondDim_eq_one σ hσ 0 rfl hRow,
    hNotHopfL, hNotWhaL, hNotWhaR⟩

/-- Injective `d = 2`, `D = 2` tensor with non-unitary involutive physical-adjoint gauge
`G = !![0, 5/4; 4/5, 0]` that is row-orthonormal yet fails column-orthonormality. -/
def rowNotColTensor : MPTensor (Fin 2 × Fin 2) (Fin 2)
  | (0, 0) =>
    !![(12 / 13 : ℂ) * ((1 + Complex.I) / 2), 0; 0, (12 / 13 : ℂ) * ((1 - Complex.I) / 2)]
  | (0, 1) => !![0, (5 / 13 : ℂ); 0, 0]
  | (1, 0) => !![0, 0; (16 / 65 : ℂ), 0]
  | (1, 1) =>
    !![(63 / 65 : ℂ) * ((1 - Complex.I) / 2), 0; 0, (63 / 65 : ℂ) * ((1 + Complex.I) / 2)]

private theorem trace_mul_conjTranspose_fin_two (a b c d a' b' c' d' : ℂ) :
    (!![a, b; c, d] * (!![a', b'; c', d'])ᴴ).trace =
      a * star a' + b * star b' + (c * star c' + d * star d') := by
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  rfl

private theorem trace_conjTranspose_mul_fin_two (a b c d a' b' c' d' : ℂ) :
    ((!![a, b; c, d])ᴴ * !![a', b'; c', d']).trace =
      star a * a' + star c * c' + (star b * b' + star d * d') := by
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  rfl

private theorem star_one_add_I : star (1 + Complex.I) = 1 - Complex.I := by
  simp [sub_eq_add_neg]

private theorem star_one_sub_I : star (1 - Complex.I) = 1 + Complex.I := by
  simp

private theorem antidiagonal_mul_mul_antidiagonal (g h a b c d : ℂ) :
    !![0, g; h, 0] * !![a, b; c, d] * !![0, g; h, 0] =
      !![g * h * d, g * g * c; h * h * b, g * h * a] := by
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem rowNotColTensor_counterexample :
    let G : Matrix (Fin 2) (Fin 2) ℂ := !![0, (5 / 4 : ℂ); (4 / 5 : ℂ), 0]
    Kraus.IsInjective rowNotColTensor ∧ G * G = 1 ∧
    (∀ i k : Fin 2,
      physicalAdjointTensor rowNotColTensor (i, k) = G * rowNotColTensor (i, k) * G) ∧
    (∀ i k : Fin 2,
      (∑ j : Fin 2, rowNotColTensor (i, j) * (rowNotColTensor (k, j))ᴴ).trace =
        if i = k then 1 else 0) ∧
    ¬ (∀ i k : Fin 2,
      (∑ j : Fin 2, (rowNotColTensor (j, i))ᴴ * rowNotColTensor (j, k)).trace =
        if i = k then 1 else 0) := by
  intro G
  refine ⟨by
      change Submodule.span ℂ _ = ⊤; refine top_unique fun X _ ↦ ?_
      let c00 : ℂ := (X 0 0 * ((1 - Complex.I) / 2) + X 1 1 * ((1 + Complex.I) / 2)) * (13 / 12)
      let c11 : ℂ := (X 0 0 * ((1 + Complex.I) / 2) + X 1 1 * ((1 - Complex.I) / 2)) * (65 / 63)
      have hX : X = c00 • rowNotColTensor (0, 0) + (X 0 1 * (13 / 5)) • rowNotColTensor (0, 1) +
          (X 1 0 * (65 / 16)) • rowNotColTensor (1, 0) + c11 • rowNotColTensor (1, 1) := by
        ext a b; fin_cases a <;> fin_cases b <;>
          simp [rowNotColTensor, c00, c11] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
      rw [hX]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(0, 0), rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(0, 1), rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(1, 0), rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(1, 1), rfl⟩)),
    by simp [G, Matrix.one_fin_two],
    fun i k ↦ by
      have h : rowNotColTensor (i, k) = !![rowNotColTensor (i, k) 0 0, rowNotColTensor (i, k) 0 1;
          rowNotColTensor (i, k) 1 0, rowNotColTensor (i, k) 1 1] := Matrix.eta_fin_two _
      rw [h, antidiagonal_mul_mul_antidiagonal, Matrix.eta_fin_two (physicalAdjointTensor _ _)]
      fin_cases i <;> fin_cases k <;>
        simp [physicalAdjointTensor_apply, rowNotColTensor, sub_eq_add_neg] <;> norm_num,
    fun i k ↦ by
      rw [Fin.sum_univ_two, Matrix.trace_add]
      fin_cases i <;> fin_cases k <;>
        refine (congrArg₂ (· + ·) (trace_mul_conjTranspose_fin_two ..)
          (trace_mul_conjTranspose_fin_two ..)).trans ?_ <;>
        simp only [star_mul', star_one_add_I, star_one_sub_I, star_zero, mul_zero, zero_mul,
          add_zero, star_div₀, star_ofNat, ↓reduceIte]
      · linear_combination -(72 / 169 : ℂ) * Complex.I_mul_I
      · rfl
      · rfl
      · linear_combination -(3969 / 8450 : ℂ) * Complex.I_mul_I,
    fun h ↦ by
      have h00 := h 0 0
      rw [Fin.sum_univ_two, Matrix.trace_add] at h00
      have hre := congrArg Complex.re ((congrArg₂ (· + ·) (trace_conjTranspose_mul_fin_two ..)
        (trace_conjTranspose_mul_fin_two ..)).symm.trans h00)
      norm_num at hre⟩

end HaarModels

end CompleteZipperFusionFamily

end MPOTensor
