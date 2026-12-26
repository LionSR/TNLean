/-
Copyright (c) 2026 Sirui Lu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
module

public import TNLean.MPS.Examples.Ising.IsingFusionAlgebra
import TNLean.MPS.Operator.PairAlphabet
import TNLean.MPS.FundamentalTheorem.Compression.MultiBlockTrace

/-!
# Weighted Ising twist: the hidden bond objects

**Source.** Construction of this development. The Ising data are those of Bultinck, Mariën,
Williamson, Sahinoglu, Haegeman and Verstraete 2017 (arXiv:1511.08090), Appendix D.2.1,
`References/1511.08090/AnyonsPEPS.tex` lines 1305–1323: the labels `1, σ, ψ` with the single
nontrivial fusion `σ × σ = 1 + ψ`, the quantum dimension `d_σ = √2`, and the nontrivial
F-symbols, among them `F^{ψσψ}_{σσσ} = -1`. The topological-symmetry operators follow Feiguin,
Trebst, Ludwig, Troyer, Kitaev, Wang and Freedman 2007 (arXiv:cond-mat/0612341),
`References/cond-mat_0612341/source/fibonacci.tex` lines 510–519, who define the operator `Y` of
the Fibonacci chain by fusing an extra anyon line into the fusion tree with the F-matrix; the
tensors here are the same construction for the Ising category. The weighted bond object, its
compression and its length-dependent coefficient are not in any source: they are motivated by
the open question of Cirac, Pérez-García, Schuch and Verstraete (arXiv:1606.00608),
`Papers/1606.00608/MPDO-22-12-17-2.tex` line 995, whether there exist renormalization fixed
points whose structure constants `c^{(L)}_{αβγ}` depend on `L`.

**Formalized here.** The three topological-symmetry tensors `A_1`, `A_ψ`, `A_σ` of the Ising
anyon chain are matrix product operators on the ten fusion-tree labels `(x', ρ, x)` with
`x ∈ x' ⊗ ρ`; their letters are the F-symbols `[F^{a x' ρ}_y]_{y' x}` of the Ising category,
and a letter vanishes unless its two labels carry the same `ρ`. The weighted bond object is
`Θ = λ_1 A_1 ⊕ λ_ψ A_ψ ⊕ λ_σ A_σ`, and the block of flag `σ` is the strand `A_σ` with `Θ`
inserted before it. This file formalises the two-object part `Θ_2 = λ_1 A_1 ⊕ λ_ψ A_ψ` of that
insertion at the point `(λ_1, λ_ψ) = (1/2, 3/10)`, scaled to the integers `5, 3`, with the `σ`
strand scaled by `√2` so that every entry lies in `ℤ[√2]`.

The stacked product `Θ_2 ⋆ (√2 A_σ)`, of bond dimension `24`, compresses onto two weighted
copies of the *same* normal tensor `√2 A_σ`, with the weights `5` and `3`, and sixteen zero
slots. The two hidden bond objects `1` and `ψ` both feed the visible channel `σ` through the
fusions `1 ⊗ σ = σ` and `ψ ⊗ σ = σ`, with different weights: on a ring of length `L` the
coefficient of the `σ` strand is the power sum `λ_1^L + λ_ψ^L`, which depends on `L`. The fusion
tensors are the F-move isometries of the two fusions, whose columns are signed coordinate vectors;
the single sign is the F-symbol `[F^{ψσψ}_σ] = -1` of the `ψ` line. They decompose every letter of
the stacked product, so the remainder vanishes and the extension splits.

## Main definitions

* `IsingTwist.thetaTwo`: the weighted bond object `5 A_1 ⊕ 3 A_ψ`.
* `IsingTwist.isingBondObject`: the stacked product `Θ_2 ⋆ (√2 A_σ)` on the pair alphabet.
* `IsingTwist.isingFusionUnits`: the fusion tensors of the two channels.

## Main results

* `IsingTwist.isingCompression`: the multi-block compression datum with two weighted slots and
  sixteen zero slots.
* `IsingTwist.isingBondObject_trace_evalWord`: the word-trace identity
  `tr(B^w) = (5^{|w|} + 3^{|w|}) tr((√2 A_σ)^w)`.
* `IsingTwist.isingTwist_mpo`: the periodic-operator identity
  `O_L(Θ_2) O_L(√2 A_σ) = (5^L + 3^L) O_L(√2 A_σ)` at every positive length.
* `IsingTwist.isingBondObject_remainder`: the remainder vanishes, so the extension splits.

## References

- [arXiv:1511.08090](https://arxiv.org/abs/1511.08090) -- N. Bultinck, M. Mariën,
  D. J. Williamson, M. B. Sahinoglu, J. Haegeman, F. Verstraete, *Anyons and matrix product
  operator algebras*
- [arXiv:cond-mat/0612341](https://arxiv.org/abs/cond-mat/0612341) -- A. Feiguin, S. Trebst,
  A. W. W. Ludwig, M. Troyer, A. Kitaev, Z. Wang, M. H. Freedman, *Interacting anyons in
  topological quantum liquids: The golden chain*
- [arXiv:1606.00608](https://arxiv.org/abs/1606.00608) -- J. I. Cirac, D. Pérez-García,
  N. Schuch, F. Verstraete, *Matrix product density operators: Renormalization fixed points and
  boundary theories*

## Provenance

The example instantiates the multi-block asymmetric compression theorem of
`Notes/OpenProblemsTN/problems/p5_asymmetric_fundamental_theorem.tex`
(`thm:p5-asymmetric-compression`, §7.5, Theorem 7.7), for the sitewise content of the weighted
Ising bond-object twist of
`Notes/OpenProblemsTN/problems/p6_rfp_structure_constant_l_dependence.tex`
(`thm:p6-round45-fusion`, whose items (v)–(vi) give the fusion operator
`χ_{σσ1} = diag(λ_1, λ_ψ)/ν` with two distinct eigenvalues); the point `(1/2, 3/10)` is the
generic point of the P6 numerics. The exact data, the conventions and the dictionary of labels
are recorded in `Notes/OpenProblemsTN/checks/asym_ising_action_data.md`, §1, and verified by
`checks/asym_ising_action_verify.py`. These files are verification records, not the source.
-/

@[expose] public section

open scoped Matrix Kronecker

namespace IsingTwist

open MPSTensor Zsqrtd

/-! ### The weighted bond object and the stacked tensor -/

/-- The weighted bond object `Θ_2 = 5 A_1 ⊕ 3 A_ψ` over `ℤ√2`, on `ℂ^6 = P_1 ⊕ P_ψ`
(data file §1.2). -/
def thetaTwoZ (hh : Fin 10 × Fin 10) : Matrix (Fin 6) (Fin 6) (ℤ√2) :=
  (Matrix.fromBlocks ((5 : ℤ√2) • isingOneZ hh) 0 0 ((3 : ℤ√2) • isingPsiZ hh)).submatrix
    (finSumFinEquiv (m := 3) (n := 3)).symm (finSumFinEquiv (m := 3) (n := 3)).symm

/-- The weighted bond object `Θ_2 = 5 A_1 ⊕ 3 A_ψ` as a matrix product operator tensor: the
weights are ten times the generic P6 point `(λ_1, λ_ψ) = (1/2, 3/10)` (data file §1.2). -/
noncomputable def thetaTwo : MPOTensor 10 6 :=
    fun hh => complexOfZsqrt2 (thetaTwoZ hh)

/-- The stacked product `Θ_2 ⋆ (√2 A_σ)` on the pair alphabet, of bond dimension `24`
in the bond order `4 (Θ_2 index) + (P_σ index)` (data file §1.2). -/
noncomputable def isingBondObject : MPOTensor 10 24 :=
  MPOTensor.mulTensor thetaTwo isingSigma

/-- The letters of `Θ_2` as lists of scaled matrix units. -/
def thetaTwoUnits (a : Fin 10 × Fin 10) : List (ℤ√2 × Fin 6 × Fin 6) :=
  ((isingOneUnits a).map fun p => (5 * p.1, Fin.castAdd 3 p.2.1, Fin.castAdd 3 p.2.2)) ++
    (isingPsiUnits a).map fun p => (3 * p.1, Fin.natAdd 3 p.2.1, Fin.natAdd 3 p.2.2)

theorem thetaTwoZ_eq_ofUnits : ∀ a, thetaTwoZ a = Matrix.ofUnits (thetaTwoUnits a) := by
  decide +kernel

theorem thetaTwo_eq_ofUnits (a : Fin 10 × Fin 10) :
    thetaTwo a = complexOfZsqrt2 (Matrix.ofUnits (thetaTwoUnits a)) :=
  congrArg complexOfZsqrt2 (thetaTwoZ_eq_ofUnits a)

/-! ### The two channels -/

/-- The two weights over `ℤ√2`: `5` through the bond object `1` and `3` through `ψ`. -/
def isingWeightsZ : Fin 2 → ℤ√2 := ![5, 3]

/-- The two weights, ten times the generic P6 point `(λ_1, λ_ψ) = (1/2, 3/10)`
(data file §1.2). -/
noncomputable def isingWeights : Fin 2 → ℂ := ![5, 3]

/-- The two target blocks: the tensor `√2 A_σ` with the weights `5` and `3`. -/
noncomputable def isingTargets : Fin 2 → MPOTensor 10 4 :=
  fun s => isingWeights s • isingSigma

theorem isingTargets_eq_ofUnits (s : Fin 2) (a : Fin 10 × Fin 10) :
    isingTargets s a = complexOfZsqrt2
      (Matrix.ofUnits (Matrix.smulUnits (isingWeightsZ s) (isingSigmaUnits a))) := by
  rw [← Matrix.smul_ofUnits]
  refine .trans ?_ (Matrix.complexOfRing_smul _ _ _).symm
  rw [show Matrix.complexOfRing _ _ = isingSigma a from (isingSigma_eq_ofUnits a).symm]
  fin_cases s <;> simp [isingTargets, isingWeights, isingWeightsZ, map_ofNat]

/-- The fusion tensors `V_s` of the two channels, in the bond order `4 (Θ_2 index) + (P_σ index)`:
the F-move isometry of `1 ⊗ σ = σ`, and that of `ψ ⊗ σ = σ` with the sign `[F^{ψσψ}_σ] = -1`. -/
def isingFusionUnits : Fin 2 → List (ℤ√2 × Fin 24 × Fin 4)
  | 0 => [(1, 8, 0), (1, 9, 1), (1, 2, 2), (1, 7, 3)]
  | 1 => [(1, 20, 0), (-1, 21, 1), (1, 19, 2), (1, 14, 3)]

/-- **The multi-block asymmetric compression datum of the Ising bond-object twist** (P5 note,
Theorem 7.7(i)–(iii); data file §1.2–1.3): two weighted copies of the normal tensor `√2 A_σ`,
with the weights `5` and `3`, and sixteen zero slots. The letter identity is
`B^a = ∑_s V_s (μ_s √2 A_σ)^a V_sᵀ`. -/
noncomputable def isingCompression :
    MultiBlockCompression isingBondObject Finset.univ isingTargets :=
  .ofUnits zsqrt2ToComplex 16 (by decide) (mulTensorUnits thetaTwoUnits isingSigmaUnits)
    (mulTensor_eq_ofUnits _ thetaTwo_eq_ofUnits isingSigma_eq_ofUnits)
    (fun s a => Matrix.smulUnits (isingWeightsZ s) (isingSigmaUnits a)) isingTargets_eq_ofUnits
    isingFusionUnits (fun s => Matrix.transposeUnits (isingFusionUnits s)) 1 (by simp)
    (by decide +kernel) (by decide +kernel)

/-- **The remainder of the Ising bond-object compression vanishes** (P5 note, Theorem 7.7(vi);
data file §1.3, check T2-G6): the extension splits. -/
theorem isingBondObject_remainder : isingCompression.remainder = 0 :=
  funext fun i => MultiBlockCompression.remainder_ofFusionTensors i

/-! ### Consequences -/

/-- **The word-trace identity of the Ising bond-object twist** (data file §1.2, check T2-G5):
the periodic coefficient of the `σ` strand is the power sum `5^L + 3^L` of the two weights, the
sitewise origin of the length-dependent coefficient `λ_1^L + λ_ψ^L` of the P6 twist
(`thm:p6-round45-fusion` (v)–(vi)). -/
theorem isingBondObject_trace_evalWord (w : List (Fin 10 × Fin 10)) (hw : w ≠ []) :
    Matrix.trace (Kraus.evalWord isingBondObject w) =
      ((5 : ℂ) ^ w.length + 3 ^ w.length) *
        Matrix.trace (Kraus.evalWord isingSigma w) := by
  have h := isingCompression.trace_evalWord_eq_sum w hw
  have hs : ∀ s : Fin 2,
      Matrix.trace (Kraus.evalWord (isingTargets s) w) =
        isingWeights s ^ w.length * Matrix.trace (Kraus.evalWord isingSigma w) := by
    intro s
    rw [isingTargets, show isingWeights s • isingSigma =
        fun i => isingWeights s • isingSigma i from rfl,
      Kraus.evalWord_smul, Matrix.trace_smul, smul_eq_mul]
  rw [h, Fin.sum_univ_two, hs 0, hs 1]
  simp only [isingWeights, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- **The weighted bond object acting on the `σ` strand** (data file §1.2 and §1.5): at every
positive length, the periodic operator of `Θ_2 = 5 A_1 ⊕ 3 A_ψ` composed with the periodic
operator of `√2 A_σ` is `5^L + 3^L` times the latter. The two hidden bond objects feed the same
visible channel with different weights, and their power sum is the length-dependent coefficient
of the P6 twist (`thm:p6-round45-fusion` (v)–(vi)). -/
theorem isingTwist_mpo (L : ℕ) (hL : 0 < L) :
    MPOTensor.mpo thetaTwo L * MPOTensor.mpo isingSigma L =
      ((5 : ℂ) ^ L + 3 ^ L) • MPOTensor.mpo isingSigma L := by
  rw [← MPOTensor.mpo_mulTensor]
  ext σ τ
  have h := isingBondObject_trace_evalWord _ (MPOTensor.ofFn_pair_ne_nil hL σ τ)
  rw [List.length_ofFn] at h
  rw [Matrix.smul_apply, MPOTensor.mpo_apply_eq_trace_kraus_evalWord,
    MPOTensor.mpo_apply_eq_trace_kraus_evalWord, smul_eq_mul]
  exact h

/-- The Ising bond-object compression has sixteen zero slots. -/
theorem isingBondObject_z_eq : isingCompression.z = 16 := rfl

/-- **The dimension count** `24 = 4 + 4 + 16` (P5 note, Theorem 7.7(vii)). -/
theorem isingBondObject_dim_eq : (24 : ℕ) = ∑ _s : Fin 2, 4 + 16 :=
  isingCompression.dim_eq

end IsingTwist
