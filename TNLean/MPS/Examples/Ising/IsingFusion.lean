/-
Copyright (c) 2026 Sirui Lu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
module

public import TNLean.MPS.Examples.Ising.IsingFusionIsometries
public import TNLean.MPS.Operator.Fusion.MPOSymmetry
import TNLean.MPS.Symmetry.MPOSymmetry.Fusion.Character

/-!
# The Ising matrix product operators as a fusion algebra

**Source.** Bultinck et al. (arXiv:1511.08090), Appendix D.2.1, lines 1308–1312 and 1323: the
three blocks `1, ψ, σ` of the Ising matrix product operator obey the fusion rules
`ψ × ψ = 1`, `ψ × σ = σ × ψ = σ` and `σ × σ = 1 + ψ`, with `1` the unit. Garre-Rubio, Lootens
and Molnár (arXiv:2203.12563), lines 361–362, call such a family a matrix product operator
algebra with structure constants `N_{ab}^c`.

**Formalized here.** The products of the periodic operators of the blocks `isingOne`, `isingPsi`
and the rescaled `(√2)⁻¹ • isingSigma`, as one `MPOTensor.IsMPOFusionAlgebra` statement with the
Ising structure constants, deduced from the pentagon equation of the F-symbols, together with the
consequence of `MPOTensor.not_isMPOSymmetric_of_forall_not_isFusionCharacter`: the Ising ring has
no fusion character in `ℕ` (a character would give `m_σ² = 1 + m_ψ = 2`), so no single normal
matrix product state is symmetric under the Ising algebra with the unit acting trivially.

**Local fix (normalization):** the stored tensor `isingSigma` is `√2` times the tensor `A_σ` of
the source; the fusion algebra uses the rescaled tensor `(√2)⁻¹ • isingSigma`, so that
`σ × σ = 1 + ψ` holds with unit coefficients. Documented in
`docs/paper-gaps/bmwshv17_ising_boundary_tensor_normalization.tex`.

## Main results

* `IsingTwist.isMPOFusionAlgebra_ising`: the Ising blocks form a fusion algebra.
* `IsingTwist.isFusionUnit_isingFusion`: `1` is the unit.
* `IsingTwist.not_isFusionCharacter_isingFusion`: the Ising ring has no fusion character in `ℕ`.
* `IsingTwist.not_isMPOSymmetric_ising`: no normal tensor is symmetric under the Ising algebra
  with the unit acting trivially.

## References

- [arXiv:1511.08090](https://arxiv.org/abs/1511.08090) -- N. Bultinck, M. Mariën,
  D. J. Williamson, M. B. Sahinoglu, J. Haegeman, F. Verstraete, *Anyons and matrix product
  operator algebras*
- [arXiv:2203.12563](https://arxiv.org/abs/2203.12563) -- J. Garre-Rubio, L. Lootens,
  A. Molnár, *Classifying phases protected by matrix product operator symmetries using matrix
  product states*
-/

@[expose] public section

open scoped Matrix

open MPOTensor MPSTensor

noncomputable section

namespace IsingTwist

/-- **The Ising fusion algebra** (arXiv:1511.08090, lines 1308–1312 and 1323): at every positive
system size the periodic operators of the blocks `1, ψ, σ` multiply according to the Ising
fusion rules, so they form a matrix product operator fusion algebra. The blocks are the F-symbol
tensors, and the F-symbols satisfy the pentagon equation. -/
theorem isMPOFusionAlgebra_ising : IsMPOFusionAlgebra isingBlock isingFusion := fun a b L hL ↦ by
  rw [isingFusionIsometries.mpo_mul_mpo hL a b]
  simp [isingFusionIsometries, IsMultiplicityFreeFSymbol.fusionIsometries]

/-- The trivial label `1` is the unit of the Ising fusion ring (arXiv:1511.08090, line 1323). -/
theorem isFusionUnit_isingFusion : IsFusionUnit isingFusion 0 := by
  intro b c
  fin_cases b <;> fin_cases c <;>
    simp [isingFusion, TNLean.Algebra.IsingCrossing.Label.ofFin,
      TNLean.Algebra.IsingCrossing.fusionMultiplicity]

/-- Project result: the Ising fusion ring has no fusion character in `ℕ`. A character satisfies
`m_ψ² = m_1 = 1`, hence `m_ψ = 1`, and then `m_σ² = m_1 + m_ψ = 2`, which no natural number
satisfies. -/
theorem not_isFusionCharacter_isingFusion (m : Fin 3 → ℕ) :
    ¬ IsFusionCharacter isingFusion 0 m := by
  rintro ⟨h0, hmul⟩
  have hψ : m 1 * m 1 = 1 := by
    simpa [isingFusion, TNLean.Algebra.IsingCrossing.Label.ofFin,
      TNLean.Algebra.IsingCrossing.fusionMultiplicity, Fin.sum_univ_three, h0] using hmul 1 1
  have hσ : m 2 * m 2 = 1 + m 1 := by
    simpa [isingFusion, TNLean.Algebra.IsingCrossing.Label.ofFin,
      TNLean.Algebra.IsingCrossing.fusionMultiplicity, Fin.sum_univ_three, h0] using hmul 2 2
  have hψ1 : m 1 = 1 := by simpa using hψ
  rw [hψ1] at hσ
  have hle : m 2 ≤ 1 := by nlinarith
  interval_cases (m 2) <;> omega

/-- **No normal matrix product state is symmetric under the Ising algebra.** Project result:
there is no normal tensor of positive bond dimension whose periodic vectors are eigenvectors of
the periodic operators of the Ising blocks with length-independent eigenvalues `c`, the unit
acting trivially. It is the instance of
`MPOTensor.not_isMPOSymmetric_of_forall_not_isFusionCharacter` for the Ising ring. -/
theorem not_isMPOSymmetric_ising {D : ℕ} [NeZero D] {A : MPSTensor 10 D}
    (hA : Kraus.IsNormal A) {c : Fin 3 → ℂ} (h0 : c 0 = 1) :
    ¬ IsMPOSymmetric isingBlock A c :=
  not_isMPOSymmetric_of_forall_not_isFusionCharacter isMPOFusionAlgebra_ising
    not_isFusionCharacter_isingFusion hA h0

end IsingTwist
