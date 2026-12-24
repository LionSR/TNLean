/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.GroundStateAlgorithm.ApproximateProjector.CutDecomposition
public import TNLean.MPS.AreaLaw.GroundStateAlgorithm.ApproximateProjector.SampledProjector
public import TNLean.MPS.AreaLaw.GroundStateAlgorithm.ApproximateProjector.ErrorReduction

/-!
# The left factors of the sampled projector

The sampled approximate ground-state projector `K = C^m ℓ⁻¹ ∑_t P_{I_t}` is a scaled sum of
the words `P_{I_t}`. Its left factors at a cut are the chosen left factors of the cut
decomposition of each word, scaled by `C^m / ℓ`: the family `sampledFactors`. Their number
is at most `ℓ D` and their operator-Schmidt ranks at the internal cuts are at most `D`
whenever every word has rank at most `D` at every cut. They are the honest answer to the factor
query of the sampled route.

Source: LVV13, arXiv:1307.5143v1, `algo53.tex`, Definition `d:sagsp`, line 611, and the
proof of Claim `c:errorreduction`, lines 584--592.
-/

@[expose] public section

open Matrix
open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open ManyBody (interval)

namespace TNLean.MPS.AreaLaw

variable {L q : ℕ}

/-- The scale `C^m / ℓ` of every word in the sampled projector. -/
noncomputable def sampledScale (L : ℕ) (E₀ : ℝ) (ℓ m : ℕ) : ℝ :=
  powerNormalization L E₀ ^ m * (ℓ : ℝ)⁻¹

/-- The sampled projector is the sum of the scaled words. -/
theorem sampledProjector_eq_sum_smul
    (Φ : ManyBody.BondInteraction L q) (E₀ : ℝ) {ℓ m : ℕ}
    (I : Fin ℓ → Fin m → Fin L) :
    sampledProjector Φ E₀ I = ∑ t, sampledScale L E₀ ℓ m • bondComplementWord Φ (I t) := by
  simp only [sampledProjector, sampledScale, Finset.smul_sum, smul_smul]

/-- The chosen left factor of the word `I t` at the cut after `i` sites, scaled by
`C^m / ℓ`. -/
noncomputable def sampledLeftFactor
    (Φ : ManyBody.BondInteraction L q) (E₀ : ℝ) {ℓ m : ℕ}
    (I : Fin ℓ → Fin m → Fin L) (i : ℕ) (t : Fin ℓ)
    (j : Fin (operatorSchmidtRank (ManyBody.cutOperator (X := fun _ ↦ Fin q)
      (interval L 0 i) (bondComplementWord Φ (I t))))) : LeftBlockMatrix L q i :=
  sampledScale L E₀ ℓ m • cutLeftFactor (bondComplementWord Φ (I t)) j

/-- **The left factors of the sampled projector** at the cut after `i` sites: the scaled
chosen left factors of all its words. LVV13, `algo53.tex`, line 611 and lines 584--592. -/
noncomputable def sampledFactors
    (Φ : ManyBody.BondInteraction L q) (E₀ : ℝ) {ℓ m : ℕ}
    (I : Fin ℓ → Fin m → Fin L) (i : ℕ) : Finset (LeftBlockMatrix L q i) :=
  open Classical in Finset.univ.biUnion fun t ↦ Finset.univ.image (sampledLeftFactor Φ E₀ I i t)

/-- The sampled projector in cut coordinates is the sum of the scaled chosen decompositions
of its words. -/
theorem cutOperator_sampledProjector_eq_sum
    (Φ : ManyBody.BondInteraction L q) (E₀ : ℝ) {ℓ m : ℕ}
    (I : Fin ℓ → Fin m → Fin L) (i : ℕ) :
    ManyBody.cutOperator (X := fun _ ↦ Fin q) (interval L 0 i) (sampledProjector Φ E₀ I) =
      ∑ p : (t : Fin ℓ) × Fin (operatorSchmidtRank (ManyBody.cutOperator (X := fun _ ↦ Fin q)
        (interval L 0 i) (bondComplementWord Φ (I t)))),
        sampledLeftFactor Φ E₀ I i p.1 p.2 ⊗ₖ
          cutRightFactor (bondComplementWord Φ (I p.1)) p.2 := by
  rw [Fintype.sum_sigma]
  have hlin : ManyBody.cutOperator (X := fun _ ↦ Fin q) (interval L 0 i)
      (sampledProjector Φ E₀ I) = ∑ t, sampledScale L E₀ ℓ m •
        ManyBody.cutOperator (X := fun _ ↦ Fin q) (interval L 0 i)
          (bondComplementWord Φ (I t)) := by
    rw [sampledProjector_eq_sum_smul]
    ext a b
    simp [Matrix.sum_apply]
  rw [hlin]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hdec := congrArg (fun M ↦ sampledScale L E₀ ℓ m • M)
    (cutOperator_eq_sum_cutLeftFactor_kronecker (i := i) (bondComplementWord Φ (I t)))
  rw [hdec, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [sampledLeftFactor, Matrix.smul_kronecker]

/-- The sampled factors number at most `ℓ D` when every word has rank at most `D` at the
cut. -/
theorem card_sampledFactors_le
    (Φ : ManyBody.BondInteraction L q) (E₀ : ℝ) {ℓ m : ℕ}
    (I : Fin ℓ → Fin m → Fin L) (i : ℕ) {D : ℕ}
    (hrank : ∀ t, operatorSchmidtRank (ManyBody.cutOperator (X := fun _ ↦ Fin q)
      (interval L 0 i) (bondComplementWord Φ (I t))) ≤ D) :
    (sampledFactors Φ E₀ I i).card ≤ ℓ * D := by
  classical
  calc
    (sampledFactors Φ E₀ I i).card
        ≤ ∑ t : Fin ℓ, (Finset.univ.image (sampledLeftFactor Φ E₀ I i t)).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ _t : Fin ℓ, D := Finset.sum_le_sum fun t _ ↦
          Finset.card_image_le.trans (by
            rw [Finset.card_univ, Fintype.card_fin]
            exact hrank t)
    _ = ℓ * D := by simp

/-- Every sampled factor has operator-Schmidt rank at most `D` at every internal cut when
every word has rank at most `D` at every cut. -/
theorem operatorSchmidtRank_of_mem_sampledFactors {i : ℕ} (hi : i ≤ L)
    (Φ : ManyBody.BondInteraction L q) (E₀ : ℝ) {ℓ m : ℕ}
    (I : Fin ℓ → Fin m → Fin L) {D : ℕ}
    (hrank : ∀ t k, operatorSchmidtRank (ManyBody.cutOperator (X := fun _ ↦ Fin q)
      (interval L 0 k) (bondComplementWord Φ (I t))) ≤ D)
    {A : LeftBlockMatrix L q i} (hA : A ∈ sampledFactors Φ E₀ I i) (k : ℕ) (hki : k < i) :
    operatorSchmidtRank (ManyBody.cutOperator (X := fun _ ↦ Fin q) (interval i 0 k)
      (A.submatrix leftConfigOfFin leftConfigOfFin)) ≤ D := by
  classical
  simp only [sampledFactors, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image] at hA
  obtain ⟨t, j, -, rfl⟩ := hA
  have hbase := operatorSchmidtRank_cutLeftFactor_le hi (bondComplementWord Φ (I t)) (hrank t)
    j k hki
  have hsmul : ManyBody.cutOperator (X := fun _ ↦ Fin q) (interval i 0 k)
      ((sampledLeftFactor Φ E₀ I i t j).submatrix leftConfigOfFin leftConfigOfFin) =
      sampledScale L E₀ ℓ m • ManyBody.cutOperator (X := fun _ ↦ Fin q) (interval i 0 k)
        ((cutLeftFactor (bondComplementWord Φ (I t)) j).submatrix leftConfigOfFin
          leftConfigOfFin) := by
    ext a b
    simp [sampledLeftFactor]
  rw [hsmul]
  have hcoe : sampledScale L E₀ ℓ m • ManyBody.cutOperator (X := fun _ ↦ Fin q) (interval i 0 k)
      ((cutLeftFactor (bondComplementWord Φ (I t)) j).submatrix leftConfigOfFin leftConfigOfFin) =
      ((sampledScale L E₀ ℓ m : ℝ) : ℂ) • ManyBody.cutOperator (X := fun _ ↦ Fin q)
        (interval i 0 k) ((cutLeftFactor (bondComplementWord Φ (I t)) j).submatrix leftConfigOfFin
          leftConfigOfFin) := by
    ext a b
    simp [Complex.real_smul]
  rw [hcoe]
  exact (operatorSchmidtRank_smul_le _ _).trans hbase

end TNLean.MPS.AreaLaw
