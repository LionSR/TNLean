/-
Copyright (c) 2026 Sirui Lu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
module

public import QICLean.Analysis.Real.ComplexSqrt
public import TNLean.MPS.Examples.Ising.IsingFusionAlgebra
import TNLean.MPS.CanonicalForm.SimpleMPO.SimpleScaling
import TNLean.MPS.Examples.Ising.IsingFusion

/-!
# Ising anyon chain: the fusion rules of the periodic operators

**Source.** Bultinck, Mariën, Williamson, Sahinoglu, Haegeman, Verstraete 2017
(arXiv:1511.08090), Appendix D.2 "Ising string-net",
`References/1511.08090/AnyonsPEPS.tex` lines 1305–1323: the fusion rules (lines 1308–1312) and the
F-symbols `F^{ψσψ}_{σσσ} = F^{σψσ}_{ψσσ} = -1` and `F^{σσσ}_{σ a b} = ± 1/√2` (lines 1316–1321).
The operators are built from the `G`-symbols "similarly as for the Fibonacci model" (line 1323),
whose operator blocks "satisfy the Fibonacci fusion rules" (line 1268); for Ising the source prints
only the fusion rules of the category, so the operator identities here are the Ising analogue of
line 1268, implied but not printed. The abstract rule `D_σ² = 1 + D_ψ` is also printed by Aasen,
Mong, Fendley 2016 (arXiv:1601.07185), `References/1601.07185/source/Ising-Defects.tex` lines
1051–1055, for a different realization: defect operators of the Ising lattice model on spin and
dual-spin configurations, with their own normalization `2^{-L/2}`.

**Formalized here.** At every positive length `N`, `O_1 O_1 = O_1`, `O_1 O_ψ = O_ψ O_1 = O_ψ`,
`O_ψ O_ψ = O_1`, `O_1 O_σ = O_σ O_1 = O_ψ O_σ = O_σ O_ψ = O_σ` and
`O_N(√2 A_σ)² = 2^N (O_N(A_1) + O_N(A_ψ))`, hence `O_σ² = O_1 + O_ψ` for the unscaled tensor
`A_σ = (√2)⁻¹ (√2 A_σ)`; rescaling a tensor by `(√2)⁻¹` rescales its length-`N` operator by
`(√2)⁻ᴺ`. Consequently `O_ψᴴ O_ψ = O_1`, so `O_ψ` is a partial isometry with initial projection
`O_1`; since `O_1` is not the identity at any positive length, `O_ψ` is not unitary on the whole
physical space.

**Local fix (sigma scaling):** the tensors omit the factors `v_e v_f` of the `G`-symbols
(lines 1257–1260) and store the `σ` tensor multiplied by `√2`; the identities are proved for
these `v`-free tensors. Documented in
`docs/paper-gaps/bmwshv17_ising_boundary_tensor_normalization.tex`.

The rules are the cases of `IsingTwist.isMPOFusionAlgebra_ising`, which follows from the pentagon
equation of the F-symbols.

## Main results

* `IsingTwist.isingOne_mul_isingOne`, `IsingTwist.isingOne_mul_isingPsi`,
  `IsingTwist.isingPsi_mul_isingOne`, `IsingTwist.isingPsi_mul_isingPsi`.
* `IsingTwist.isingPsi_conjTranspose_mul_isingPsi`: `O_ψᴴ O_ψ = O_1`.
* `IsingTwist.mpo_isingOne_ne_one`, `IsingTwist.mpo_isingPsi_notMem_unitaryGroup`: `O_1 ≠ 1`, and
  `O_ψ` is not unitary.
* `IsingTwist.isingOne_mul_isingSigma`, `IsingTwist.isingSigma_mul_isingOne`,
  `IsingTwist.isingPsi_mul_isingSigma`, `IsingTwist.isingSigma_mul_isingPsi`, and the same with
  the suffix `normalized` for the unscaled tensor `A_σ`.
* `IsingTwist.isingSigma_mul_isingSigma`, `IsingTwist.isingSigma_normalized_mul_self`.

## References
- [arXiv:1511.08090](https://arxiv.org/abs/1511.08090) -- N. Bultinck, M. Mariën,
  D. J. Williamson, M. B. Sahinoglu, J. Haegeman, F. Verstraete, *Anyons and matrix product
  operator algebras*
- [arXiv:1601.07185](https://arxiv.org/abs/1601.07185) -- D. Aasen, R. S. K. Mong, P. Fendley,
  *Topological defects on the lattice I: the Ising model*
-/

@[expose] public section

open scoped Matrix

namespace IsingTwist

open TNLean

/-- A fusion rule with one channel. -/
private theorem mpo_isingBlock_mul {a b : Fin 3} (c : Fin 3)
    (h : ∀ c', isingFusion a b c' = if c' = c then 1 else 0) {N : ℕ} (hN : 0 < N) :
    MPOTensor.mpo (isingBlock a) N * MPOTensor.mpo (isingBlock b) N =
      MPOTensor.mpo (isingBlock c) N := by
  rw [isMPOFusionAlgebra_ising a b N hN]
  simp [h]

/-- The stored tensor of `σ` is `√2` times the block of `σ`. -/
private theorem mpo_isingSigma (N : ℕ) : MPOTensor.mpo isingSigma N =
    (Real.sqrt 2 : ℂ) ^ N • MPOTensor.mpo (Complex.invSqrtTwo • isingSigma) N := by
  rw [MPOTensor.mpo_smul, smul_smul, ← mul_pow, Complex.sqrtTwo_mul_invSqrtTwo,
    one_pow, one_smul]

/-! ### The fusion rules of `1` and `ψ` -/

/-- **`O_1 O_1 = O_1`.** Source: arXiv:1511.08090, lines 1308–1312 and 1323: the fusion rule
`1 × 1 = 1` for the periodic operators of the tensors built as in lines 1257–1268, at every positive
length. This is the Ising analogue of line 1268, which states the operator fusion rules only for the
Fibonacci blocks. -/
theorem isingOne_mul_isingOne {N : ℕ} (hN : 0 < N) :
    MPOTensor.mpo isingOne N * MPOTensor.mpo isingOne N = MPOTensor.mpo isingOne N :=
  mpo_isingBlock_mul (a := 0) (b := 0) 0 (by decide +kernel) hN

/-- **`O_1 O_ψ = O_ψ`.** Source: arXiv:1511.08090, lines 1308–1312 and 1323: the fusion rule
`1 × ψ = ψ` for the periodic operators of the tensors built as in lines 1257–1268, at every positive
length. This is the Ising analogue of line 1268, which states the operator fusion rules only for the
Fibonacci blocks. -/
theorem isingOne_mul_isingPsi {N : ℕ} (hN : 0 < N) :
    MPOTensor.mpo isingOne N * MPOTensor.mpo isingPsi N = MPOTensor.mpo isingPsi N :=
  mpo_isingBlock_mul (a := 0) (b := 1) 1 (by decide +kernel) hN

/-- **`O_ψ O_1 = O_ψ`.** Source: arXiv:1511.08090, lines 1308–1312 and 1323: the fusion rule
`ψ × 1 = ψ` for the periodic operators of the tensors built as in lines 1257–1268, at every positive
length. This is the Ising analogue of line 1268, which states the operator fusion rules only for the
Fibonacci blocks. -/
theorem isingPsi_mul_isingOne {N : ℕ} (hN : 0 < N) :
    MPOTensor.mpo isingPsi N * MPOTensor.mpo isingOne N = MPOTensor.mpo isingPsi N :=
  mpo_isingBlock_mul (a := 1) (b := 0) 1 (by decide +kernel) hN

/-- **`O_ψ O_ψ = O_1`.** Source: arXiv:1511.08090, lines 1308–1312 and 1323: the fusion rule
`ψ × ψ = 1` for the periodic operators of the tensors built as in lines 1257–1268, at every positive
length. This is the Ising analogue of line 1268, which states the operator fusion rules only for the
Fibonacci blocks. -/
theorem isingPsi_mul_isingPsi {N : ℕ} (hN : 0 < N) :
    MPOTensor.mpo isingPsi N * MPOTensor.mpo isingPsi N = MPOTensor.mpo isingOne N :=
  mpo_isingBlock_mul (a := 1) (b := 1) 0 (by decide +kernel) hN

/-- **`O_ψ` is a partial isometry onto the closed paths.** Project result, from
`mpo_isingPsi_conjTranspose` and `isingPsi_mul_isingPsi`: at every positive length
`O_ψᴴ O_ψ = O_1`, the projector onto the closed fusion paths. -/
theorem isingPsi_conjTranspose_mul_isingPsi {N : ℕ} (hN : 0 < N) :
    (MPOTensor.mpo isingPsi N)ᴴ * MPOTensor.mpo isingPsi N = MPOTensor.mpo isingOne N := by
  rw [mpo_isingPsi_conjTranspose hN, isingPsi_mul_isingPsi hN]

/-- **The vacuum operator is not the identity.** Project result: at every positive length the
constant configuration with the label `(1, ψ, ψ)` is not a closed fusion path, so the diagonal
entry of `O_1` there is `0`. -/
theorem mpo_isingOne_ne_one {N : ℕ} (hN : 0 < N) : MPOTensor.mpo isingOne N ≠ 1 := by
  intro h
  have hentry := congrFun (congrFun h fun _ => 1) fun _ => 1
  rw [mpo_isingOne_apply hN, Matrix.one_apply_eq] at hentry
  have hopen : ¬ IsAdmissiblePath (N := N) fun _ => (1 : Fin 10) := fun hp =>
    absurd (hp ⟨0, hN⟩) (by decide : ¬ isingRight 1 = isingLeft 1)
  simp [hopen] at hentry

/-- **The fermion operator is not unitary.** Project result: at every positive length
`O_ψᴴ O_ψ = O_1 ≠ 1` (`isingPsi_conjTranspose_mul_isingPsi`, `mpo_isingOne_ne_one`), so `O_ψ` is
a partial isometry on the closed paths but not a unitary of the whole physical space. -/
theorem mpo_isingPsi_notMem_unitaryGroup {N : ℕ} (hN : 0 < N) :
    MPOTensor.mpo isingPsi N ∉ Matrix.unitaryGroup (Fin N → Fin 10) ℂ := fun hU =>
  mpo_isingOne_ne_one hN <| by
    rw [← isingPsi_conjTranspose_mul_isingPsi hN]
    exact Matrix.mem_unitaryGroup_iff'.1 hU

/-! ### The fusion rules with one factor `σ` -/

/-- **`O_1 O_σ = O_σ` for the unscaled tensor.** Source: arXiv:1511.08090, lines 1308–1312 and 1323,
as in `isingOne_mul_isingSigma`: for `(√2)⁻¹ • isingSigma`, the unscaled tensor `A_σ`
of this module (`v`-free, see the module's Local fix; the stored `isingSigma` is `√2 A_σ`),
the fusion rule `1 × σ = σ` holds at every positive length. -/
theorem isingOne_mul_isingSigma_normalized {N : ℕ} (hN : 0 < N) :
    MPOTensor.mpo isingOne N * MPOTensor.mpo (Complex.invSqrtTwo • isingSigma) N =
      MPOTensor.mpo (Complex.invSqrtTwo • isingSigma) N :=
  mpo_isingBlock_mul (a := 0) (b := 2) 2 (by decide +kernel) hN

/-- **`O_1 O_σ = O_σ`.** Source: arXiv:1511.08090, lines 1308–1312 and 1323: the fusion rule
`1 × σ = σ` for the periodic operators of the tensors built as in lines 1257–1268, at every positive
length. This is the Ising analogue of line 1268, which states the operator fusion rules only for the
Fibonacci blocks. -/
theorem isingOne_mul_isingSigma {N : ℕ} (hN : 0 < N) :
    MPOTensor.mpo isingOne N * MPOTensor.mpo isingSigma N = MPOTensor.mpo isingSigma N := by
  rw [mpo_isingSigma, Matrix.mul_smul, isingOne_mul_isingSigma_normalized hN]

/-- **`O_σ O_1 = O_σ` for the unscaled tensor.** Source: arXiv:1511.08090, lines 1308–1312 and 1323,
as in `isingSigma_mul_isingOne`: for `(√2)⁻¹ • isingSigma`, the unscaled tensor `A_σ`
of this module (`v`-free, see the module's Local fix; the stored `isingSigma` is `√2 A_σ`),
the fusion rule `σ × 1 = σ` holds at every positive length. -/
theorem isingSigma_normalized_mul_isingOne {N : ℕ} (hN : 0 < N) :
    MPOTensor.mpo (Complex.invSqrtTwo • isingSigma) N * MPOTensor.mpo isingOne N =
      MPOTensor.mpo (Complex.invSqrtTwo • isingSigma) N :=
  mpo_isingBlock_mul (a := 2) (b := 0) 2 (by decide +kernel) hN

/-- **`O_σ O_1 = O_σ`.** Source: arXiv:1511.08090, lines 1308–1312 and 1323: the fusion rule
`σ × 1 = σ` for the periodic operators of the tensors built as in lines 1257–1268, at every positive
length. This is the Ising analogue of line 1268, which states the operator fusion rules only for the
Fibonacci blocks. -/
theorem isingSigma_mul_isingOne {N : ℕ} (hN : 0 < N) :
    MPOTensor.mpo isingSigma N * MPOTensor.mpo isingOne N = MPOTensor.mpo isingSigma N := by
  rw [mpo_isingSigma, Matrix.smul_mul, isingSigma_normalized_mul_isingOne hN]

/-- **`O_ψ O_σ = O_σ` for the unscaled tensor.** Source: arXiv:1511.08090, lines 1308–1312 and 1323,
as in `isingPsi_mul_isingSigma`: for `(√2)⁻¹ • isingSigma`, the unscaled tensor `A_σ`
of this module (`v`-free, see the module's Local fix; the stored `isingSigma` is `√2 A_σ`),
the fusion rule `ψ × σ = σ` holds at every positive length. -/
theorem isingPsi_mul_isingSigma_normalized {N : ℕ} (hN : 0 < N) :
    MPOTensor.mpo isingPsi N * MPOTensor.mpo (Complex.invSqrtTwo • isingSigma) N =
      MPOTensor.mpo (Complex.invSqrtTwo • isingSigma) N :=
  mpo_isingBlock_mul (a := 1) (b := 2) 2 (by decide +kernel) hN

/-- **`O_ψ O_σ = O_σ`.** Source: arXiv:1511.08090, lines 1308–1312 and 1323: the fusion rule
`ψ × σ = σ` for the periodic operators of the tensors built as in lines 1257–1268, at every positive
length. This is the Ising analogue of line 1268, which states the operator fusion rules only for the
Fibonacci blocks. The sign is the F-symbol `F^{ψσψ}_{σσσ} = -1` of line 1320. -/
theorem isingPsi_mul_isingSigma {N : ℕ} (hN : 0 < N) :
    MPOTensor.mpo isingPsi N * MPOTensor.mpo isingSigma N = MPOTensor.mpo isingSigma N := by
  rw [mpo_isingSigma, Matrix.mul_smul, isingPsi_mul_isingSigma_normalized hN]

/-- **`O_σ O_ψ = O_σ` for the unscaled tensor.** Source: arXiv:1511.08090, lines 1308–1312 and 1323,
as in `isingSigma_mul_isingPsi`: for `(√2)⁻¹ • isingSigma`, the unscaled tensor `A_σ`
of this module (`v`-free, see the module's Local fix; the stored `isingSigma` is `√2 A_σ`),
the fusion rule `σ × ψ = σ` holds at every positive length. -/
theorem isingSigma_normalized_mul_isingPsi {N : ℕ} (hN : 0 < N) :
    MPOTensor.mpo (Complex.invSqrtTwo • isingSigma) N * MPOTensor.mpo isingPsi N =
      MPOTensor.mpo (Complex.invSqrtTwo • isingSigma) N :=
  mpo_isingBlock_mul (a := 2) (b := 1) 2 (by decide +kernel) hN

/-- **`O_σ O_ψ = O_σ`.** Source: arXiv:1511.08090, lines 1308–1312 and 1323: the fusion rule
`σ × ψ = σ` for the periodic operators of the tensors built as in lines 1257–1268, at every positive
length. This is the Ising analogue of line 1268, which states the operator fusion rules only for the
Fibonacci blocks. The sign is the F-symbol `F^{σψσ}_{ψσσ} = -1` of line 1321. -/
theorem isingSigma_mul_isingPsi {N : ℕ} (hN : 0 < N) :
    MPOTensor.mpo isingSigma N * MPOTensor.mpo isingPsi N = MPOTensor.mpo isingSigma N := by
  rw [mpo_isingSigma, Matrix.smul_mul, isingSigma_normalized_mul_isingPsi hN]

/-! ### The fusion rule `σ × σ = 1 + ψ` -/

/-- **`O_σ² = O_1 + O_ψ`.** Source: arXiv:1511.08090, lines 1312 and 1323, as in
`isingSigma_mul_isingSigma`: for the rescaled tensor `(√2)⁻¹ • isingSigma`, the square of its
periodic operator is the sum of the periodic operators of `A_1` and `A_ψ` at every positive
length. The same abstract rule `D_σ² = 1 + D_ψ` is printed for a different realization, the Ising
defect operators, in arXiv:1601.07185, `Ising-Defects.tex` lines 1051–1055. -/
theorem isingSigma_normalized_mul_self {N : ℕ} (hN : 0 < N) :
    MPOTensor.mpo (Complex.invSqrtTwo • isingSigma) N *
        MPOTensor.mpo (Complex.invSqrtTwo • isingSigma) N =
      MPOTensor.mpo isingOne N + MPOTensor.mpo isingPsi N := by
  have h := isMPOFusionAlgebra_ising 2 2 N hN
  simp only [Fin.sum_univ_three, isingFusion, Algebra.IsingCrossing.Label.ofFin, reduceCtorEq,
    Algebra.IsingCrossing.fusionMultiplicity, ite_true, ite_false, Nat.cast_one, Nat.cast_zero,
    one_smul, zero_smul, add_zero] at h
  exact h

/-- **`O_σ O_σ = O_1 + O_ψ`, scaled form.** Source: arXiv:1511.08090, lines 1312 and 1323: the
fusion rule `σ × σ = 1 + ψ` for the periodic operators of the tensors built as in lines
1257–1268, at every positive length; this is the Ising analogue of line 1268, which states the
operator fusion rules only for the Fibonacci blocks. The square of the periodic operator of
`√2 A_σ` is `2^N` times the sum of the periodic operators of `A_1` and `A_ψ`. -/
theorem isingSigma_mul_isingSigma {N : ℕ} (hN : 0 < N) :
    MPOTensor.mpo isingSigma N * MPOTensor.mpo isingSigma N =
      (2 : ℂ) ^ N • (MPOTensor.mpo isingOne N + MPOTensor.mpo isingPsi N) := by
  rw [mpo_isingSigma, Matrix.smul_mul, Matrix.mul_smul, isingSigma_normalized_mul_self hN,
    smul_smul, ← mul_pow, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two,
    Complex.ofReal_ofNat]

end IsingTwist
