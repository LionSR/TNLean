/-
Copyright (c) 2026 Sirui Lu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
module

public import QICLean.Analysis.Real.ComplexSqrt
public import TNLean.MPS.Examples.Ising.IsingFusionAlgebra
import TNLean.MPS.CanonicalForm.SimpleMPO.SimpleScaling
import TNLean.MPS.FundamentalTheorem.Compression.MultiBlockTrace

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

Each rule `a × b = ∑_c c` is a split compression of the stacked tensor: the fusion tensors `V_c`
satisfy `V_cᵀ V_c' = δ_{cc'}` and `(A_a ⋆ A_b)^{hh'} = ∑_c V_c A_c^{hh'} V_cᵀ`
(`MPSTensor.MultiBlockCompression.ofUnits`). Their columns are signed coordinate vectors, except
for the F-move `(e_2 ± e_7)/√2` in `σ × σ`; the identities are decided over `ℤ[√2]`.

## Main results

* `IsingTwist.isingOne_mul_isingOne`, `IsingTwist.isingOne_mul_isingPsi`,
  `IsingTwist.isingPsi_mul_isingOne`, `IsingTwist.isingPsi_mul_isingPsi`.
* `IsingTwist.isingPsi_conjTranspose_mul_isingPsi`: `O_ψᴴ O_ψ = O_1`.
* `IsingTwist.mpo_isingOne_ne_one`, `IsingTwist.mpo_isingPsi_notMem_unitaryGroup`: `O_1 ≠ 1`, and
  `O_ψ` is not unitary.
* `IsingTwist.isingOne_mul_isingSigma`, `IsingTwist.isingSigma_mul_isingOne`,
  `IsingTwist.isingPsi_mul_isingSigma`, `IsingTwist.isingSigma_mul_isingPsi`, and the same with
  the suffix `normalized` for the unscaled tensor `A_σ`.
* `IsingTwist.isingSigmaSigmaCompression`: the split compression of `(√2 A_σ) ⋆ (√2 A_σ)`.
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

open MPSTensor Zsqrtd

/-- **A fusion rule with one channel.** For tensors `X`, `Y`, `T` with letters given by lists of
scaled matrix units, a fusion tensor `V` with `Vᵀ V = 1` and
`(X ⋆ Y)^{hh'} = V T^{hh'} Vᵀ` gives `O_N(X) O_N(Y) = O_N(T)` at every positive length. -/
private theorem isingFusion_of_units {DX DY DT : ℕ}
    {X : MPOTensor 10 DX} {Y : MPOTensor 10 DY} {T : MPOTensor 10 DT}
    {Xu : Fin 10 × Fin 10 → List (ℤ√2 × Fin DX × Fin DX)}
    {Yu : Fin 10 × Fin 10 → List (ℤ√2 × Fin DY × Fin DY)}
    {Tu : Fin 10 × Fin 10 → List (ℤ√2 × Fin DT × Fin DT)}
    (hX : ∀ a, X a = complexOfZsqrt2 (Matrix.ofUnits (Xu a)))
    (hY : ∀ a, Y a = complexOfZsqrt2 (Matrix.ofUnits (Yu a)))
    (hT : ∀ a, T a = complexOfZsqrt2 (Matrix.ofUnits (Tu a))) (z : ℕ)
    (hz : DX * DY = ∑ _s : Fin 1, DT + z)
    (V : List (ℤ√2 × Fin (DX * DY) × Fin DT))
    (hV : Matrix.ofUnits (Matrix.mulUnits (Matrix.transposeUnits V) V) = 1)
    (hsplit : ∀ a, Matrix.AgreeOnUnits (Matrix.smulUnits 1 (mulTensorUnits Xu Yu a))
      (splitUnits (fun _ : Fin 1 => V) (fun _ => Tu) (fun _ => Matrix.transposeUnits V) a))
    {N : ℕ} (hN : 0 < N) :
    MPOTensor.mpo X N * MPOTensor.mpo Y N = MPOTensor.mpo T N := by
  rw [MPOTensor.mpo_mul_eq_sum_of_multiBlockCompression
    (C := fun _ : Fin 1 => T)
    (.ofUnits zsqrt2ToComplex z hz (mulTensorUnits Xu Yu)
      (mulTensor_eq_ofUnits _ hX hY)
      (fun _ => Tu) (fun _ => hT) (fun _ => V)
      (fun _ => Matrix.transposeUnits V) 1 (by simp)
      (fun s t => by
        refine hV.trans (Matrix.ext fun i j => ?_)
        simp [Subsingleton.elim s t, Fin.ext_iff, Matrix.one_apply]) hsplit) N hN, Fin.sum_univ_one]

/-! ### The fusion rules of `1` and `ψ` -/

/-- **`O_1 O_1 = O_1`.** Source: arXiv:1511.08090, lines 1308–1312 and 1323: the fusion rule
`1 × 1 = 1` for the periodic operators of the tensors built as in lines 1257–1268, at every positive
length. This is the Ising analogue of line 1268, which states the operator fusion rules only for the
Fibonacci blocks. -/
theorem isingOne_mul_isingOne {N : ℕ} (hN : 0 < N) :
    MPOTensor.mpo isingOne N * MPOTensor.mpo isingOne N = MPOTensor.mpo isingOne N :=
  isingFusion_of_units isingOne_eq_ofUnits isingOne_eq_ofUnits isingOne_eq_ofUnits 6
    (by decide) [(1, 0, 0), (1, 4, 1), (1, 8, 2)] (by decide +kernel) (by decide +kernel) hN

/-- **`O_1 O_ψ = O_ψ`.** Source: arXiv:1511.08090, lines 1308–1312 and 1323: the fusion rule
`1 × ψ = ψ` for the periodic operators of the tensors built as in lines 1257–1268, at every positive
length. This is the Ising analogue of line 1268, which states the operator fusion rules only for the
Fibonacci blocks. -/
theorem isingOne_mul_isingPsi {N : ℕ} (hN : 0 < N) :
    MPOTensor.mpo isingOne N * MPOTensor.mpo isingPsi N = MPOTensor.mpo isingPsi N :=
  isingFusion_of_units isingOne_eq_ofUnits isingPsi_eq_ofUnits isingPsi_eq_ofUnits 6
    (by decide) [(1, 3, 0), (1, 1, 1), (1, 8, 2)] (by decide +kernel) (by decide +kernel) hN

/-- **`O_ψ O_1 = O_ψ`.** Source: arXiv:1511.08090, lines 1308–1312 and 1323: the fusion rule
`ψ × 1 = ψ` for the periodic operators of the tensors built as in lines 1257–1268, at every positive
length. This is the Ising analogue of line 1268, which states the operator fusion rules only for the
Fibonacci blocks. -/
theorem isingPsi_mul_isingOne {N : ℕ} (hN : 0 < N) :
    MPOTensor.mpo isingPsi N * MPOTensor.mpo isingOne N = MPOTensor.mpo isingPsi N :=
  isingFusion_of_units isingPsi_eq_ofUnits isingOne_eq_ofUnits isingPsi_eq_ofUnits 6
    (by decide) [(1, 0, 0), (1, 4, 1), (1, 8, 2)] (by decide +kernel) (by decide +kernel) hN

/-- **`O_ψ O_ψ = O_1`.** Source: arXiv:1511.08090, lines 1308–1312 and 1323: the fusion rule
`ψ × ψ = 1` for the periodic operators of the tensors built as in lines 1257–1268, at every positive
length. This is the Ising analogue of line 1268, which states the operator fusion rules only for the
Fibonacci blocks. -/
theorem isingPsi_mul_isingPsi {N : ℕ} (hN : 0 < N) :
    MPOTensor.mpo isingPsi N * MPOTensor.mpo isingPsi N = MPOTensor.mpo isingOne N :=
  isingFusion_of_units isingPsi_eq_ofUnits isingPsi_eq_ofUnits isingOne_eq_ofUnits 6
    (by decide) [(1, 3, 0), (1, 1, 1), (1, 8, 2)] (by decide +kernel) (by decide +kernel) hN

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

/-- **`O_1 O_σ = O_σ`.** Source: arXiv:1511.08090, lines 1308–1312 and 1323: the fusion rule
`1 × σ = σ` for the periodic operators of the tensors built as in lines 1257–1268, at every positive
length. This is the Ising analogue of line 1268, which states the operator fusion rules only for the
Fibonacci blocks. -/
theorem isingOne_mul_isingSigma {N : ℕ} (hN : 0 < N) :
    MPOTensor.mpo isingOne N * MPOTensor.mpo isingSigma N = MPOTensor.mpo isingSigma N :=
  isingFusion_of_units isingOne_eq_ofUnits isingSigma_eq_ofUnits isingSigma_eq_ofUnits 8 (by decide)
    [(1, 8, 0), (1, 9, 1), (1, 2, 2), (1, 7, 3)] (by decide +kernel) (by decide +kernel) hN

/-- **`O_σ O_1 = O_σ`.** Source: arXiv:1511.08090, lines 1308–1312 and 1323: the fusion rule
`σ × 1 = σ` for the periodic operators of the tensors built as in lines 1257–1268, at every positive
length. This is the Ising analogue of line 1268, which states the operator fusion rules only for the
Fibonacci blocks. -/
theorem isingSigma_mul_isingOne {N : ℕ} (hN : 0 < N) :
    MPOTensor.mpo isingSigma N * MPOTensor.mpo isingOne N = MPOTensor.mpo isingSigma N :=
  isingFusion_of_units isingSigma_eq_ofUnits isingOne_eq_ofUnits isingSigma_eq_ofUnits 8 (by decide)
    [(1, 0, 0), (1, 4, 1), (1, 8, 2), (1, 11, 3)] (by decide +kernel) (by decide +kernel) hN

/-- **`O_ψ O_σ = O_σ`.** Source: arXiv:1511.08090, lines 1308–1312 and 1323: the fusion rule
`ψ × σ = σ` for the periodic operators of the tensors built as in lines 1257–1268, at every positive
length. This is the Ising analogue of line 1268, which states the operator fusion rules only for the
Fibonacci blocks. The sign is the F-symbol `F^{ψσψ}_{σσσ} = -1` of line 1320. -/
theorem isingPsi_mul_isingSigma {N : ℕ} (hN : 0 < N) :
    MPOTensor.mpo isingPsi N * MPOTensor.mpo isingSigma N = MPOTensor.mpo isingSigma N :=
  isingFusion_of_units isingPsi_eq_ofUnits isingSigma_eq_ofUnits isingSigma_eq_ofUnits 8 (by decide)
    [(1, 8, 0), (-1, 9, 1), (1, 7, 2), (1, 2, 3)] (by decide +kernel) (by decide +kernel) hN

/-- **`O_σ O_ψ = O_σ`.** Source: arXiv:1511.08090, lines 1308–1312 and 1323: the fusion rule
`σ × ψ = σ` for the periodic operators of the tensors built as in lines 1257–1268, at every positive
length. This is the Ising analogue of line 1268, which states the operator fusion rules only for the
Fibonacci blocks. The sign is the F-symbol `F^{σψσ}_{ψσσ} = -1` of line 1321. -/
theorem isingSigma_mul_isingPsi {N : ℕ} (hN : 0 < N) :
    MPOTensor.mpo isingSigma N * MPOTensor.mpo isingPsi N = MPOTensor.mpo isingSigma N :=
  isingFusion_of_units isingSigma_eq_ofUnits isingPsi_eq_ofUnits isingSigma_eq_ofUnits 8 (by decide)
    [(1, 3, 0), (1, 1, 1), (1, 8, 2), (-1, 11, 3)] (by decide +kernel) (by decide +kernel) hN

/-- **`O_1 O_σ = O_σ` for the unscaled tensor.** Source: arXiv:1511.08090, lines 1308–1312 and 1323,
as in `isingOne_mul_isingSigma`: for `(√2)⁻¹ • isingSigma`, the unscaled tensor `A_σ`
of this module (`v`-free, see the module's Local fix; the stored `isingSigma` is `√2 A_σ`),
the fusion rule `1 × σ = σ` holds at every positive length. -/
theorem isingOne_mul_isingSigma_normalized {N : ℕ} (hN : 0 < N) :
    MPOTensor.mpo isingOne N * MPOTensor.mpo (Complex.invSqrtTwo • isingSigma) N =
      MPOTensor.mpo (Complex.invSqrtTwo • isingSigma) N := by
  rw [MPOTensor.mpo_smul, Matrix.mul_smul, isingOne_mul_isingSigma hN]

/-- **`O_σ O_1 = O_σ` for the unscaled tensor.** Source: arXiv:1511.08090, lines 1308–1312 and 1323,
as in `isingSigma_mul_isingOne`: for `(√2)⁻¹ • isingSigma`, the unscaled tensor `A_σ`
of this module (`v`-free, see the module's Local fix; the stored `isingSigma` is `√2 A_σ`),
the fusion rule `σ × 1 = σ` holds at every positive length. -/
theorem isingSigma_normalized_mul_isingOne {N : ℕ} (hN : 0 < N) :
    MPOTensor.mpo (Complex.invSqrtTwo • isingSigma) N * MPOTensor.mpo isingOne N =
      MPOTensor.mpo (Complex.invSqrtTwo • isingSigma) N := by
  rw [MPOTensor.mpo_smul, Matrix.smul_mul, isingSigma_mul_isingOne hN]

/-- **`O_ψ O_σ = O_σ` for the unscaled tensor.** Source: arXiv:1511.08090, lines 1308–1312 and 1323,
as in `isingPsi_mul_isingSigma`: for `(√2)⁻¹ • isingSigma`, the unscaled tensor `A_σ`
of this module (`v`-free, see the module's Local fix; the stored `isingSigma` is `√2 A_σ`),
the fusion rule `ψ × σ = σ` holds at every positive length. -/
theorem isingPsi_mul_isingSigma_normalized {N : ℕ} (hN : 0 < N) :
    MPOTensor.mpo isingPsi N * MPOTensor.mpo (Complex.invSqrtTwo • isingSigma) N =
      MPOTensor.mpo (Complex.invSqrtTwo • isingSigma) N := by
  rw [MPOTensor.mpo_smul, Matrix.mul_smul, isingPsi_mul_isingSigma hN]

/-- **`O_σ O_ψ = O_σ` for the unscaled tensor.** Source: arXiv:1511.08090, lines 1308–1312 and 1323,
as in `isingSigma_mul_isingPsi`: for `(√2)⁻¹ • isingSigma`, the unscaled tensor `A_σ`
of this module (`v`-free, see the module's Local fix; the stored `isingSigma` is `√2 A_σ`),
the fusion rule `σ × ψ = σ` holds at every positive length. -/
theorem isingSigma_normalized_mul_isingPsi {N : ℕ} (hN : 0 < N) :
    MPOTensor.mpo (Complex.invSqrtTwo • isingSigma) N * MPOTensor.mpo isingPsi N =
      MPOTensor.mpo (Complex.invSqrtTwo • isingSigma) N := by
  rw [MPOTensor.mpo_smul, Matrix.smul_mul, isingSigma_mul_isingPsi hN]

/-! ### The fusion rule `σ × σ = 1 + ψ` -/

/-- The blocks `2 A_1` and `2 A_ψ` of `(√2 A_σ) ⋆ (√2 A_σ)`, as lists of scaled matrix units. -/
def isingSigmaSigmaTargetUnits (s : Fin 2) (a : Fin 10 × Fin 10) : List (ℤ√2 × Fin 3 × Fin 3) :=
  Matrix.smulUnits 2 (if s = 0 then isingOneUnits a else isingPsiUnits a)

/-- The blocks `2 A_1` and `2 A_ψ`. -/
noncomputable def isingSigmaSigmaTargets : Fin 2 → MPOTensor 10 3 :=
  ![(2 : ℂ) • isingOne, (2 : ℂ) • isingPsi]

theorem isingSigmaSigmaTargets_eq_ofUnits (s : Fin 2) (a : Fin 10 × Fin 10) :
    isingSigmaSigmaTargets s a =
      complexOfZsqrt2 (Matrix.ofUnits (isingSigmaSigmaTargetUnits s a)) := by
  rw [isingSigmaSigmaTargetUnits, ← Matrix.smul_ofUnits, complexOfZsqrt2_smul]
  fin_cases s <;>
    simp [isingSigmaSigmaTargets, isingOne_eq_ofUnits, isingPsi_eq_ofUnits, map_ofNat]

/-- The fusion tensors of `σ × σ = 1 + ψ`, multiplied by `√2`: the columns are
`√2 e_8, √2 e_13, e_2 + e_7` for the channel `1` and `√2 e_12, √2 e_9, e_2 - e_7` for the channel
`ψ`. The columns `(e_2 ± e_7)/√2` are the F-move of the `σσσ` F-symbols. -/
def isingSigmaSigmaFusionUnits : Fin 2 → List (ℤ√2 × Fin 16 × Fin 3)
  | 0 => [(sqrtd, 8, 0), (sqrtd, 13, 1), (1, 2, 2), (1, 7, 2)]
  | 1 => [(sqrtd, 12, 0), (sqrtd, 9, 1), (1, 2, 2), (-1, 7, 2)]

/-- The split compression of `(√2 A_σ) ⋆ (√2 A_σ)` onto `2 A_1` and `2 A_ψ`, with ten zero
slots. -/
noncomputable def isingSigmaSigmaCompression : MultiBlockCompression
    (MPOTensor.mulTensor isingSigma isingSigma) Finset.univ isingSigmaSigmaTargets :=
  .ofUnits zsqrt2ToComplex 10 (by decide) (mulTensorUnits isingSigmaUnits isingSigmaUnits)
    (mulTensor_eq_ofUnits _ isingSigma_eq_ofUnits isingSigma_eq_ofUnits)
    isingSigmaSigmaTargetUnits isingSigmaSigmaTargets_eq_ofUnits
    isingSigmaSigmaFusionUnits (fun s => Matrix.transposeUnits (isingSigmaSigmaFusionUnits s)) 2
    (by simp [map_ofNat]) (by decide +kernel) (by decide +kernel)

/-- **`O_σ O_σ = O_1 + O_ψ`, scaled form.** Source: arXiv:1511.08090, lines 1312 and 1323: the
fusion rule `σ × σ = 1 + ψ` for the periodic operators of the tensors built as in lines
1257–1268, at every positive length; this is the Ising analogue of line 1268, which states the
operator fusion rules only for the Fibonacci blocks. The square of the periodic operator of
`√2 A_σ` is `2^N` times the sum of the periodic operators of `A_1` and `A_ψ`. -/
theorem isingSigma_mul_isingSigma {N : ℕ} (hN : 0 < N) :
    MPOTensor.mpo isingSigma N * MPOTensor.mpo isingSigma N =
      (2 : ℂ) ^ N • (MPOTensor.mpo isingOne N + MPOTensor.mpo isingPsi N) := by
  rw [MPOTensor.mpo_mul_eq_sum_of_multiBlockCompression isingSigmaSigmaCompression N hN,
    Fin.sum_univ_two]
  simp only [isingSigmaSigmaTargets, Matrix.cons_val_zero, Matrix.cons_val_one, MPOTensor.mpo_smul,
    smul_add]

/-- **`O_σ² = O_1 + O_ψ`.** Source: arXiv:1511.08090, lines 1312 and 1323, as in
`isingSigma_mul_isingSigma`: for the rescaled tensor `(√2)⁻¹ • isingSigma`, the square of its
periodic operator is the sum of the periodic operators of `A_1` and `A_ψ` at every positive
length. The same abstract rule `D_σ² = 1 + D_ψ` is printed for a different realization, the Ising
defect operators, in arXiv:1601.07185, `Ising-Defects.tex` lines 1051–1055. -/
theorem isingSigma_normalized_mul_self {N : ℕ} (hN : 0 < N) :
    MPOTensor.mpo (Complex.invSqrtTwo • isingSigma) N *
        MPOTensor.mpo (Complex.invSqrtTwo • isingSigma) N =
      MPOTensor.mpo isingOne N + MPOTensor.mpo isingPsi N := by
  rw [MPOTensor.mpo_smul, Matrix.smul_mul, Matrix.mul_smul, isingSigma_mul_isingSigma hN,
    smul_smul, smul_smul, Complex.invSqrtTwo_pow_mul_self, one_smul]

end IsingTwist
