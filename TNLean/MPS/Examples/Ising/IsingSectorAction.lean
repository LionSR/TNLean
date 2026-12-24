/-
Copyright (c) 2026 Sirui Lu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
module

public import TNLean.MPS.Examples.Ising.IsingTensors
public import TNLean.MPS.FundamentalTheorem.Compression.ExplicitGauge
public import TNLean.MPS.FundamentalTheorem.Compression.MatrixUnitSums
import TNLean.MPS.Tensor.Words.ScaledNormality
import TNLean.MPS.FundamentalTheorem.Compression.MultiBlockTrace
import Mathlib.Algebra.Order.Ring.Star
import TNLean.MPS.FundamentalTheorem.Compression.FusionTensors

/-!
# Weighted Ising twist: the bond object acting on a fusion-tree product state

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

**Formalized here.** The full weighted bond object `Θ_3 = 5 A_1 ⊕ 3 A_ψ ⊕ 2 A_σ` of the Ising
twist (`IsingWeightedTwist`, with the weights ten times `(1/2, 3/10, 1/5)`) acts on the product
state `|σ1σ⟩^{⊗ L}`, the fusion tree of the trivial anyon chain with the label `(σ,1,σ)` at
every site. The action tensor is diagonal: its only nonzero letters are `(1,1,1) ↦ 2 E_{88}`,
`(ψ,1,ψ) ↦ 2 E_{99}` and `(σ,1,σ) ↦ 5 E_{22} + 3 E_{55}`, and it compresses onto four bond-one
product states, the state `|σ1σ⟩^{⊗ L}` twice with the weights `5` and `3` (through the bond
objects `1` and `ψ`) and the states `|111⟩^{⊗ L}`, `|ψ1ψ⟩^{⊗ L}` with the weight `2` (through
`σ`), with six zero slots. The resulting identity

`O_L(Θ_3) |σ1σ⟩^{⊗ L} = (5^L + 3^L) |σ1σ⟩^{⊗ L} + 2^L (|111⟩^{⊗ L} + |ψ1ψ⟩^{⊗ L})`

is the weighted Verlinde action `∑_b λ_b^L ∑_y N^y_{bσ} |y⟩` of the bond object on the sector
labels, with the fusion multiplicities `N^y_{bσ}` of arXiv:1511.08090 lines 1310–1312. Nothing
here needs `√2`: the F-symbols with a trivial anyon label are `1` (line 1323), so the whole
instance is integral. The action tensors of the four channels are coordinate vectors and the
remainder vanishes.

## Main definitions

* `IsingTwist.thetaThree`: the full weighted bond object `5 A_1 ⊕ 3 A_ψ ⊕ 2 A_σ`.
* `IsingTwist.productState`: the bond-one tensor of a fusion-tree product state.
* `IsingTwist.sectorAction`: the action tensor of `Θ_3` on `|σ1σ⟩^{⊗ L}`.

## Main results

* `IsingTwist.sectorCompression`: the multi-block compression datum with four weighted bond-one
  slots and six zero slots.
* `IsingTwist.sectorAction_trace_evalWord`: the word-trace identity of the action tensor.
* `IsingTwist.thetaThree_mpo_sectorState`: the weighted Verlinde action as an identity of
  periodic vectors at every positive length.
* `IsingTwist.sectorAction_remainder`: the remainder vanishes.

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

The example instantiates the action-tensor form of the multi-block asymmetric compression
theorem of `Notes/OpenProblemsTN/problems/p5_asymmetric_fundamental_theorem.tex`
(`thm:p5-asymmetric-compression`, §7.5, Theorem 7.7); the weights are ten times the generic
point of the P6 numerics. The exact data are recorded in
`Notes/OpenProblemsTN/checks/asym_ising_action_data.md`, §2, and verified by
`checks/asym_ising_action_verify.py`, checks 2a–2g. These files are verification records, not
the source.
-/

@[expose] public section

open MPTensor

open scoped Matrix Kronecker

namespace IsingTwist

open MPSTensor Zsqrtd

/-! ### The full weighted bond object -/

/-- The weighted bond object `Θ_3 = 5 A_1 ⊕ 3 A_ψ ⊕ 2 A_σ` over `ℤ√2`, on
`ℂ^10 = P_1 ⊕ P_ψ ⊕ P_σ` (data file §1.4); the `σ` summand is `√2` times the rescaled tensor
`√2 A_σ`. -/
def thetaThreeZ (hh : Fin 10 × Fin 10) : Matrix (Fin 10) (Fin 10) (ℤ√2) :=
  (Matrix.fromBlocks ((5 : ℤ√2) • isingOneZ hh) 0 0
    (Matrix.fromBlocks ((3 : ℤ√2) • isingPsiZ hh) 0 0
      ((sqrtd : ℤ√2) • isingSigmaZ hh))).submatrix
    ((finSumFinEquiv (m := 3) (n := 7)).symm.trans
      (Equiv.sumCongr (Equiv.refl _) (finSumFinEquiv (m := 3) (n := 4)).symm))
    ((finSumFinEquiv (m := 3) (n := 7)).symm.trans
      (Equiv.sumCongr (Equiv.refl _) (finSumFinEquiv (m := 3) (n := 4)).symm))

/-- The weighted bond object `Θ_3 = 5 A_1 ⊕ 3 A_ψ ⊕ 2 A_σ` as a matrix product operator tensor,
with the weights ten times the generic P6 point `(λ_1, λ_ψ, λ_σ) = (1/2, 3/10, 1/5)`
(data file §1.4). -/
noncomputable def thetaThree : MPOTensor 10 10 :=
  fun hh => complexOfZsqrt2 (thetaThreeZ hh)

/-! ### The fusion-tree product states -/

/-- The bond-one tensor of the product state with the fusion-tree label `h₀` at every site, over
`ℤ√2`. -/
def productStateZ (h₀ : Fin 10) : Fin 10 → Matrix (Fin 1) (Fin 1) (ℤ√2) :=
  fun h => if h = h₀ then 1 else 0

/-- The bond-one tensor of the product state `|h₀⟩^{⊗ L}` (data file §2). -/
noncomputable def productState (h₀ : Fin 10) : MPSTensor 10 1 :=
  fun h => complexOfZsqrt2 (productStateZ h₀ h)

/-- The product state `|σ1σ⟩^{⊗ L}`, the fusion tree of the trivial anyon chain; the label
`(σ,1,σ)` is the sixth. -/
noncomputable def sectorState : MPSTensor 10 1 := productState 6

/-- **Every fusion-tree product state is normal at blocking length one**: its bond algebra is
one-dimensional and one letter is nonzero. -/
theorem productState_isNormal (h₀ : Fin 10) : Kraus.IsNormal (productState h₀) :=
  isNormal_of_single_eq_smul_zsqrt2 (productStateZ h₀) (fun _ => rfl) (fun _ _ => h₀)
    (fun _ _ => 1) (fun _ _ => one_ne_zero) fun x y => by
      obtain rfl : x = 0 := Subsingleton.elim x 0
      obtain rfl : y = 0 := Subsingleton.elim y 0
      refine Matrix.ext fun p q => ?_
      fin_cases p; fin_cases q
      simp [productStateZ]

/-! ### The action tensor -/

/-- The action tensor of `Θ_3` on `|σ1σ⟩^{⊗ L}` (data file §2, check 2a). -/
noncomputable def sectorAction : MPSTensor 10 10 := MPOTensor.actTensor thetaThree sectorState

/-- The three nonzero letters of the action tensor: `2 E_{88}` at `(1,1,1)`, `2 E_{99}` at
`(ψ,1,ψ)`, and `5 E_{22} + 3 E_{55}` at `(σ,1,σ)` (data file §2, check 2a). -/
def sectorActionZ : Fin 10 → Matrix (Fin 10) (Fin 10) (ℤ√2)
  | 0 => Matrix.single 8 8 2
  | 3 => Matrix.single 9 9 2
  | 6 => Matrix.single 2 2 5 + Matrix.single 5 5 3
  | _ => 0

private theorem actZsqrt2Tensor_thetaThreeZ :
    ∀ h, actZsqrt2Tensor thetaThreeZ (productStateZ 6) h = sectorActionZ h := by
  have hsingle : ∀ h, actZsqrt2Tensor thetaThreeZ (productStateZ 6) h =
      Matrix.of fun x y : Fin (10 * 1) => thetaThreeZ (h, 6) x.divNat y.divNat := fun h => by
    refine Matrix.ext fun x y => ?_
    have hxy : x.modNat = y.modNat := Subsingleton.elim (α := Fin 1) _ _
    have hsum : (∑ j, thetaThreeZ (h, j) ⊗ₖ productStateZ 6 j) =
        thetaThreeZ (h, 6) ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) (ℤ√2)) := by
      rw [Finset.sum_eq_single 6 (fun j _ hj => by rw [productStateZ, ite_eq_right hj,
        Matrix.kronecker_zero]) (by simp), productStateZ, ite_eq_left rfl]
    change (∑ j, thetaThreeZ (h, j) ⊗ₖ productStateZ 6 j) (x.divNat, x.modNat)
      (y.divNat, y.modNat) = _
    rw [hsum, Matrix.kroneckerMap_apply, hxy, Matrix.one_apply_eq, mul_one]
    rfl
  intro h
  rw [hsingle]
  revert h
  decide +kernel

theorem sectorAction_eq (h : Fin 10) : sectorAction h = complexOfZsqrt2 (sectorActionZ h) := by
  rw [← actZsqrt2Tensor_thetaThreeZ]
  exact actTensor_complexOfRing _ thetaThreeZ (productStateZ 6) h

/-! ### The four channels -/

/-- The fusion-tree label of each slot: `(σ,1,σ)`, `(σ,1,σ)`, `(1,1,1)`, `(ψ,1,ψ)`. -/
def sectorLabel : Fin 4 → Fin 10 := ![6, 6, 0, 3]

/-- The weights of the four slots over `ℤ√2`: `5, 3` through `1, ψ` and `2, 2` through `σ`. -/
def sectorWeightsZ : Fin 4 → ℤ√2 := ![5, 3, 2, 2]

/-- The weights of the four slots, ten times the generic P6 point (data file §2). -/
noncomputable def sectorWeights : Fin 4 → ℂ := ![5, 3, 2, 2]

/-- The four target blocks: the weighted product states (data file §2). -/
noncomputable def sectorTargets : Fin 4 → MPSTensor 10 1 :=
  fun s => sectorWeights s • productState (sectorLabel s)

/-- The letters of the four targets as lists of scaled matrix units. -/
def sectorTargetUnits (s : Fin 4) (h : Fin 10) : List (ℤ√2 × Fin 1 × Fin 1) :=
  if h = sectorLabel s then [(sectorWeightsZ s, 0, 0)] else []

theorem sectorTargets_eq_ofUnits (s : Fin 4) (h : Fin 10) :
    sectorTargets s h = complexOfZsqrt2 (Matrix.ofUnits (sectorTargetUnits s h)) := by
  have hz : Matrix.ofUnits (sectorTargetUnits s h) =
      sectorWeightsZ s • productStateZ (sectorLabel s) h := by
    revert s h
    decide +kernel
  have hw : zsqrt2ToComplex (sectorWeightsZ s) = sectorWeights s := by
    fin_cases s <;> simp [sectorWeightsZ, sectorWeights, map_ofNat]
  rw [hz, complexOfZsqrt2_smul, hw]
  rfl

/-- The letters of the action tensor as lists of scaled matrix units. -/
def sectorActionUnits : Fin 10 → List (ℤ√2 × Fin 10 × Fin 10)
  | 0 => [(2, 8, 8)]
  | 3 => [(2, 9, 9)]
  | 6 => [(5, 2, 2), (3, 5, 5)]
  | _ => []

theorem sectorAction_eq_ofUnits (h : Fin 10) :
    sectorAction h = complexOfZsqrt2 (Matrix.ofUnits (sectorActionUnits h)) := by
  rw [sectorAction_eq]
  exact congrArg _ (by revert h; decide +kernel)

/-- The action tensors of the four channels: the coordinate vectors `e_2, e_5, e_8, e_9`
(data file §2). -/
def sectorFusionUnits (s : Fin 4) : List (ℤ√2 × Fin 10 × Fin 1) := [(1, ![2, 5, 8, 9] s, 0)]

/-- **The multi-block asymmetric compression datum of the weighted Verlinde action** (P5 note,
Theorem 7.7(i)–(iii); data file §2, checks 2c–2e): four weighted bond-one product states and six
zero slots. -/
noncomputable def sectorCompression :
    MultiBlockCompression sectorAction Finset.univ sectorTargets :=
  .ofUnits zsqrt2ToComplex 6 (by decide) sectorActionUnits sectorAction_eq_ofUnits
    sectorTargetUnits sectorTargets_eq_ofUnits
    sectorFusionUnits (fun s => Matrix.transposeUnits (sectorFusionUnits s)) 1 (by simp)
    (by decide +kernel) (by decide +kernel)

/-- **The remainder of the weighted Verlinde action vanishes** (P5 note, Theorem 7.7(vi); data
file §2, check 2f): the extension splits. -/
theorem sectorAction_remainder : sectorCompression.remainder = 0 :=
  funext fun i => MultiBlockCompression.remainder_ofFusionTensors i

/-! ### Consequences -/

private theorem trace_evalWord_sectorTargets (s : Fin 4) (w : List (Fin 10)) :
    Matrix.trace (Kraus.evalWord (sectorTargets s) w) =
      sectorWeights s ^ w.length *
        Matrix.trace (Kraus.evalWord (productState (sectorLabel s)) w) := by
  rw [sectorTargets, show sectorWeights s • productState (sectorLabel s) =
      fun i => sectorWeights s • productState (sectorLabel s) i from rfl,
    Kraus.evalWord_smul, Matrix.trace_smul, smul_eq_mul]

/-- **The word-trace identity of the weighted Verlinde action** (data file §2, check 2g). -/
theorem sectorAction_trace_evalWord (w : List (Fin 10)) (hw : w ≠ []) :
    Matrix.trace (Kraus.evalWord sectorAction w) =
      ((5 : ℂ) ^ w.length + 3 ^ w.length) * Matrix.trace (Kraus.evalWord sectorState w) +
        2 ^ w.length * (Matrix.trace (Kraus.evalWord (productState 0) w) +
          Matrix.trace (Kraus.evalWord (productState 3) w)) := by
  have h := sectorCompression.trace_evalWord_eq_sum w hw
  rw [h, Fin.sum_univ_four,
    trace_evalWord_sectorTargets, trace_evalWord_sectorTargets, trace_evalWord_sectorTargets,
    trace_evalWord_sectorTargets]
  simp only [sectorWeights, sectorLabel, sectorState, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- **The weighted Verlinde action of the bond object on the sector labels** (data file §2,
check 2b): at every positive length, the periodic operator of `Θ_3 = 5 A_1 ⊕ 3 A_ψ ⊕ 2 A_σ`
applied to the product state `|σ1σ⟩^{⊗ L}` is
`(5^L + 3^L) |σ1σ⟩^{⊗ L} + 2^L (|111⟩^{⊗ L} + |ψ1ψ⟩^{⊗ L})`. The state `|σ1σ⟩^{⊗ L}` is
reached twice, through the bond objects `1` and `ψ`, with the two different weights. -/
theorem thetaThree_mpo_sectorState (L : ℕ) (hL : 0 < L) :
    MPOTensor.mpo thetaThree L *ᵥ (fun τ : Fin L → Fin 10 => mpv sectorState τ) =
      fun σ : Fin L → Fin 10 => ((5 : ℂ) ^ L + 3 ^ L) * mpv sectorState σ +
        2 ^ L * (mpv (productState 0) σ + mpv (productState 3) σ) := by
  rw [MPOTensor.mpo_mulVec_mpv]
  funext σ
  have h := sectorCompression.mpv_eq_sum L hL σ
  rw [show MPOTensor.actTensor thetaThree sectorState = sectorAction from rfl, h,
    Fin.sum_univ_four]
  simp only [sectorTargets, Pi.smul_def, mpv_smul, sectorWeights, sectorLabel, sectorState,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- The weighted Verlinde action has six zero slots. -/
theorem sectorAction_z_eq : sectorCompression.z = 6 := rfl

/-- **The dimension count** `10 = 1 + 1 + 1 + 1 + 6` (P5 note, Theorem 7.7(vii)). -/
theorem sectorAction_dim_eq : (10 : ℕ) = ∑ _s : Fin 4, 1 + 6 :=
  sectorCompression.dim_eq

end IsingTwist
