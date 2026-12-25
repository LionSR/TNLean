/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Sites.Support
import QICLean.Analysis.Isometry.PolarUnitaryCorrection
import QICLean.Analysis.Norm.MatrixKroneckerContraction
import QICLean.ManyBody.Sites.Placement.Basic

/-!
# From a good clock realization to a local unitary

In the proof of the amplification proposition, one clock realization is
selected on which the excited component, the omitted events and the radius
truncation are all small. This module carries out the deterministic steps
that follow that selection. The truncated product `L'` takes the restoring
vector `ζ = R₀ φ` to within `3ε` of its ground component, and its adjoint
almost fixes every vector fixed by the adjoint of the retained product. For an
operator `R'` acting on a region, with adjoint error `a` and direct norm bound
`1 + b` between unit vectors `φ` and `η`, a unitary acting on the same region
moves `φ` to within `a + √(2a + 2b + b²)` of `η`.

All vectors may be entangled with the remaining systems, and no invertibility
of `R'` is assumed.

## Main statements

* `norm_truncated_restoring_sub_le`: the first estimate of
  `eq:amplification-before-polar`.
* `norm_truncated_adjoint_sub_le`: the second estimate of
  `eq:amplification-before-polar`.
* `exists_supported_unitary_sub_le`: `eq:amplification-unitary-error`, for an operator acting on
  a set `S` of sites, with the unitary acting on `S`.

The polar correction itself is `Matrix.exists_unitary_kronecker_sub_le` in
`QICLean.Analysis.Isometry.PolarUnitaryCorrection`. The entropy comparison for a unitary acting
away from both regions, `ManyBody.regionMutualInformation_le_inv_pow_of_supported_unitary`, does
not depend on the geometry of the sites and is stated in
`QICLean.ManyBody.Entropy.MutualInformationPerturbation`.

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*,
  September 24, 2026, `09-amplification.tex`, lines 501–545, equations
  `eq:amplification-before-polar`, `eq:amplification-direct-error` and
  `eq:amplification-unitary-error`.
  Source revision: `openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.

Independently formalized from the manuscript; no upstream Lean proof text is reused.
-/

@[expose] public section

open Matrix (exists_unitary_kronecker_sub_le)

section

open Matrix
open scoped Kronecker

namespace TNLean.PEPS.AreaLaw

section SameSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "L" => toEuclideanCLM (n := ι) (𝕜 := ℂ)

/-- The Euclidean operator of a conjugate transpose is the adjoint operator. -/
private theorem toEuclideanCLM_conjTranspose (A : Matrix ι ι ℂ) :
    L Aᴴ = ContinuousLinearMap.adjoint (L A) := by
  rw [← star_eq_conjTranspose, map_star, ContinuousLinearMap.star_eq_adjoint]

/-- **Second estimate of `eq:amplification-before-polar`.** If the adjoint of
the retained product fixes a vector `w` of norm at most one, then the adjoint of
the truncated product moves `w` by at most `ε`, provided `M₀ ≥ 1`.
Source: `09-amplification.tex`, lines 501–508. -/
theorem norm_truncated_adjoint_sub_le {Dret L' : Matrix ι ι ℂ}
    {w : EuclideanSpace ℂ ι} {M₀ ε : ℝ}
    (hfix : L Dretᴴ w = w) (hw : ‖w‖ ≤ 1) (hM₀ : 1 ≤ M₀)
    (htrunc : M₀ * ‖L (Dret - L')‖ ≤ ε) :
    ‖L L'ᴴ w - w‖ ≤ ε := by
  have hdiff : L L'ᴴ w - w = L (L' - Dret)ᴴ w := by
    simp only [conjTranspose_sub, map_sub, _root_.sub_apply, hfix]
  have hnorm : ‖L (L' - Dret)ᴴ‖ = ‖L (Dret - L')‖ := by
    rw [toEuclideanCLM_conjTranspose, ContinuousLinearMap.adjoint.norm_map, ← norm_neg,
      ← map_neg, neg_sub]
  have hle : ‖L (Dret - L')‖ ≤ ε :=
    (le_mul_of_one_le_left (norm_nonneg _) hM₀).trans htrunc
  rw [hdiff]
  calc ‖L (L' - Dret)ᴴ w‖ ≤ ‖L (L' - Dret)ᴴ‖ * ‖w‖ := (L (L' - Dret)ᴴ).le_opNorm w
    _ ≤ ‖L (L' - Dret)ᴴ‖ * 1 := mul_le_mul_of_nonneg_left hw (norm_nonneg _)
    _ ≤ ε := by rw [mul_one, hnorm]; exact hle

end SameSpace

end TNLean.PEPS.AreaLaw

end

section

open Matrix QuantumCircuit
open scoped Kronecker Matrix.Norms.L2Operator

namespace TNLean.PEPS.AreaLaw

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ}

/-- **First estimate of `eq:amplification-before-polar`.** Let `g` be the ground component of the
restoring vector `ζ`, fixed by the full product `D`. If the excited component, the omitted events
and the radius truncation contribute at most `ε` each on the chosen realization, with
`‖ζ‖ ≤ M₀`, then the truncated product `L'` satisfies `‖L' ζ - g‖ ≤ 3ε`. As `‖g‖ ≤ 1`, this
gives the bound `‖L' ζ‖ ≤ 1 + 3ε` of the source.
Source: `09-amplification.tex`, lines 493–508, `eq:amplification-good-trajectory` and
`eq:amplification-before-polar`. -/
theorem norm_truncated_restoring_sub_le {D Dret L' : Matrix ι ι ℂ} {ζ g : ι → ℂ} {M₀ ε : ℝ}
    (hg : D *ᵥ g = g) (hexc : ‖WithLp.toLp 2 (D *ᵥ (ζ - g))‖ ≤ ε)
    (hret : ‖WithLp.toLp 2 ((D - Dret) *ᵥ ζ)‖ ≤ ε) (htrunc : M₀ * ‖Dret - L'‖ ≤ ε)
    (hζ : ‖WithLp.toLp 2 ζ‖ ≤ M₀) : ‖WithLp.toLp 2 (L' *ᵥ ζ - g)‖ ≤ 3 * ε := by
  have htr : ‖WithLp.toLp 2 ((Dret - L') *ᵥ ζ)‖ ≤ ε :=
    ((Dret - L').l2_opNorm_mulVec (WithLp.toLp 2 ζ)).trans
      ((mul_le_mul_of_nonneg_left hζ (norm_nonneg _)).trans (by rwa [mul_comm]))
  have hsplit : L' *ᵥ ζ - g = D *ᵥ (ζ - g) - (D - Dret) *ᵥ ζ - (Dret - L') *ᵥ ζ := by
    simp only [mulVec_sub, sub_mulVec, hg]
    abel
  rw [hsplit, WithLp.toLp_sub, WithLp.toLp_sub]
  linarith only [hexc, hret, htr, norm_sub_le (WithLp.toLp 2 (D *ᵥ (ζ - g)) -
    WithLp.toLp 2 ((D - Dret) *ᵥ ζ)) (WithLp.toLp 2 ((Dret - L') *ᵥ ζ)),
    norm_sub_le (WithLp.toLp 2 (D *ᵥ (ζ - g))) (WithLp.toLp 2 ((D - Dret) *ᵥ ζ))]

/-- **The local unitary correction on a set of sites** (`eq:amplification-unitary-error`). Let
`R'` act on a region `S`. For unit vectors `φ, η` with `‖R'ᴴ η - φ‖ ≤ a` and `‖R' φ‖ ≤ 1 + b`,
some unitary `U` acting on `S` satisfies `‖U φ - η‖ ≤ a + √(2a + 2b + b²)`.
Source: `09-amplification.tex`, lines 510–545. -/
theorem exists_supported_unitary_sub_le (S : Finset ι) {R' : Matrix (ι → Fin q) (ι → Fin q) ℂ}
    (hR' : R' ∈ ManyBody.supportedOperators (fun _ ↦ Fin q) S) {φ η : (ι → Fin q) → ℂ}
    (hφ : ‖WithLp.toLp 2 φ‖ = 1) (hη : ‖WithLp.toLp 2 η‖ = 1) {a b : ℝ}
    (hadj : ‖WithLp.toLp 2 (R'ᴴ *ᵥ η) - WithLp.toLp 2 φ‖ ≤ a)
    (hdir : ‖WithLp.toLp 2 (R' *ᵥ φ)‖ ≤ 1 + b) :
    ∃ U : Matrix (ι → Fin q) (ι → Fin q) ℂ, U ∈ ManyBody.supportedOperators (fun _ ↦ Fin q) S ∧
      Uᴴ * U = 1 ∧ ‖WithLp.toLp 2 (U *ᵥ φ) - WithLp.toLp 2 η‖ ≤ a + √(2 * a + 2 * b + b ^ 2) := by
  set e := ManyBody.cutEquiv (fun _ : ι => Fin q) S with he
  obtain ⟨K, rfl⟩ := ManyBody.exists_eq_place_of_mem_supportedOperators hR'
  -- Transport of vectors and matrices to the coordinates `S × Sᶜ`.
  have hvec (A : Matrix (S → Fin q) (S → Fin q) ℂ) (v : (ι → Fin q) → ℂ) :
      (A ⊗ₖ (1 : Matrix ({v // v ∉ S} → Fin q) ({v // v ∉ S} → Fin q) ℂ)) *ᵥ (v ∘ e.symm) =
        (ManyBody.place (X := fun _ : ι ↦ Fin q) S A *ᵥ v) ∘ e.symm := by
    rw [← ManyBody.cutOperator_place (X := fun _ : ι ↦ Fin q) A]
    change (ManyBody.place S A).submatrix e.symm e.symm *ᵥ (v ∘ e.symm) = _
    rw [submatrix_mulVec_equiv, Equiv.symm_symm, Function.comp_assoc, Equiv.symm_comp_self,
      Function.comp_id]
  have hnorm (v w : (ι → Fin q) → ℂ) : ‖WithLp.toLp 2 (v ∘ e.symm) - WithLp.toLp 2 (w ∘ e.symm)‖ =
      ‖WithLp.toLp 2 v - WithLp.toLp 2 w‖ :=
    EuclideanSpace.norm_toLp_comp_equiv e.symm (v - w)
  have hnorm' (v : (ι → Fin q) → ℂ) : ‖WithLp.toLp 2 (v ∘ e.symm)‖ = ‖WithLp.toLp 2 v‖ :=
    EuclideanSpace.norm_toLp_comp_equiv e.symm v
  obtain ⟨U, hU⟩ := exists_unitary_kronecker_sub_le K
    (m := {v // v ∉ S} → Fin q) (φ := WithLp.toLp 2 (φ ∘ e.symm))
    (η := WithLp.toLp 2 (η ∘ e.symm)) ((hnorm' φ).trans hφ) ((hnorm' η).trans hη) (a := a) (b := b)
    (by
      rw [conjTranspose_kronecker, conjTranspose_one, toEuclideanCLM_toLp, hvec, hnorm,
        ManyBody.place_conjTranspose]
      exact hadj)
    (by rw [toEuclideanCLM_toLp, hvec, hnorm']; exact hdir)
  refine ⟨ManyBody.place S (U : Matrix (S → Fin q) (S → Fin q) ℂ),
    ManyBody.place_mem_supportedOperators _, ?_, ?_⟩
  · rw [← ManyBody.place_conjTranspose, ← ManyBody.place_mul, ← star_eq_conjTranspose,
      Unitary.coe_star_mul_self, ManyBody.place_one]
  · rwa [toEuclideanCLM_toLp, hvec, hnorm] at hU

end TNLean.PEPS.AreaLaw

end
