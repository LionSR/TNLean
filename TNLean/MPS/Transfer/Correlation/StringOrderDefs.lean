/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Kraus.MixedMap.Basic
public import TNLean.MPS.Tensor
public import QICLean.Analysis.Norm.MatrixOperatorSpace
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Spectrum
import QICLean.Kraus.Transfer
import QICLean.Channel.KrausMap.KrausFreedom
import QICLean.Spectral.Radius.PowerDecay
import QICLean.Channel.KrausMap.KrausRepresentation

/-!
# String order: definitions and condition equivalences

This file collects the core definitions for the string-order / local-symmetry
theory of Pérez-García, Wolf, Sanz, Verstraete, Cirac (arXiv:0802.0447):

* The **twisted transfer map** `ℰ_u` and its iterates.
* The stationary-boundary block-twist functional, its virtual-boundary
  refinement, and the physical-endpoint transfer-form correlator.
* **Local symmetry**, the virtual-boundary string-order condition, and the
  physical-endpoint string-order condition.
* **Conditions C1/C2/C3** and their equivalences.

The main equivalence theorems live in `TNLean.MPS.Symmetry.StringOrder`.

## References

* Pérez-García, Wolf, Sanz, Verstraete, Cirac, arXiv:0802.0447 (PRL 2008)
* Wolf, *Quantum Channels & Operations*, Chapter 2
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder MatrixOrder Kraus TNOperatorSpace

attribute [local instance]
  ContinuousLinearMap.toNormedAddCommGroup
  ContinuousLinearMap.toNormedRing
  ContinuousLinearMap.toSeminormedRing
  ContinuousLinearMap.toNormedAlgebra

namespace MPSTensor

variable {d D : ℕ}

/-! ### Twisted transfer map -/

/-- The twisted transfer map `ℰ_u` associated to a unitary `u` on
the physical index. For MPS tensor `A` and physical-index unitary
`u`:

$$\mathcal{E}_u(X) = \sum_{n,n'} \langle n'|u|n\rangle
  \, A_n \, X \, A_{n'}^\dagger$$

This is the key map whose spectral properties determine string
order. -/
noncomputable def twistedTransferMap (A : MPSTensor d D)
    (u : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ]
      Matrix (Fin D) (Fin D) ℂ :=
  ∑ n : Fin d, ∑ n' : Fin d,
    (u n' n) •
      ((LinearMap.mulLeft ℂ (A n)).comp
        (LinearMap.mulRight ℂ (A n')ᴴ))

/-- The twisted transfer map acts on $X$ by
$\mathcal{E}_u(X) = \sum_{n, n'} u_{n' n}\, A_n X A_{n'}^{\dagger}$. -/
@[simp]
lemma twistedTransferMap_apply (A : MPSTensor d D)
    (u : Matrix (Fin d) (Fin d) ℂ)
    (X : Matrix (Fin D) (Fin D) ℂ) :
    twistedTransferMap A u X =
      ∑ n : Fin d, ∑ n' : Fin d,
        u n' n • (A n * X * (A n')ᴴ) := by
  simp [twistedTransferMap, Matrix.mul_assoc]

/-- The standard (untwisted) transfer map is the twisted transfer
map with `u = 1`. -/
lemma twistedTransferMap_one (A : MPSTensor d D)
    (X : Matrix (Fin D) (Fin D) ℂ) :
    twistedTransferMap A 1 X = Kraus.mapLM A X := by
  simp only [twistedTransferMap_apply, Kraus.transferMap_apply,
    Matrix.one_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp [ite_smul]

/-- The unitary-twisted transfer map can be rewritten as a mixed transfer map
with a unitary-mixed companion Kraus family. -/
noncomputable def twistedMixedCompanion (A : MPSTensor d D)
    (u : Matrix (Fin d) (Fin d) ℂ) : MPSTensor d D :=
  fun n => ∑ n' : Fin d, (starRingEnd ℂ) (u n' n) • A n'

/-- The twisted transfer map is the mixed transfer map for `A` and its
unitary-mixed companion family. In symbols, `ℰ_u = F_{A,B}` with
`B := twistedMixedCompanion A u`. -/
lemma twistedTransferMap_eq_mixedTransfer (A : MPSTensor d D)
    (u : Matrix (Fin d) (Fin d) ℂ) :
    twistedTransferMap A u = Kraus.mixedMapLM A (twistedMixedCompanion A u) := by
  ext X i j
  simp only [twistedTransferMap_apply, Kraus.mixedMapLM_apply, twistedMixedCompanion,
    Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.mul_sum, Matrix.mul_smul,
    starRingEnd_apply, star_star, Matrix.mul_assoc]

/-- Unitary mixing of the Kraus family does not change the associated transfer
map, so the twisted companion tensor defines the same channel as `A`. -/
lemma transferMap_twistedMixedCompanion_eq (A : MPSTensor d D)
    (u : Matrix (Fin d) (Fin d) ℂ)
    (hu : u * uᴴ = 1)
    (X : Matrix (Fin D) (Fin D) ℂ) :
    Kraus.mapLM (twistedMixedCompanion A u) X = Kraus.mapLM A X := by
  simpa only [Kraus.transferMap_apply] using
    kraus_same_map_of_isometry_combination (twistedMixedCompanion A u) A uᴴ
      (by simpa only [Matrix.conjTranspose_conjTranspose] using hu)
      (fun j => by
        simp only [twistedMixedCompanion, Matrix.conjTranspose_apply, starRingEnd_apply])
      X

/-! ### Iterated twisted transfer map -/

/-- The `N`-fold iterate of the twisted transfer map, defined via
the `Monoid` instance on `Module.End` so that `pow_zero`,
`pow_succ`, and `pow_add` are available for free. -/
noncomputable def twistedTransferIter (A : MPSTensor d D)
    (u : Matrix (Fin d) (Fin d) ℂ) (N : ℕ) :
    Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ]
      Matrix (Fin D) (Fin D) ℂ :=
  (twistedTransferMap A u) ^ N

/-- The zeroth iterate of the twisted transfer map is the identity. -/
@[simp]
lemma twistedTransferIter_zero (A : MPSTensor d D)
    (u : Matrix (Fin d) (Fin d) ℂ) :
    twistedTransferIter A u 0 = LinearMap.id :=
  pow_zero _

/-! ### String order parameter -/

/-- The stationary-boundary block-twist functional
`tr(Λ · ℰ_u^L(1))`.

For canonical pure data this is the expectation of a length-`L` on-site twist
in the infinite finitely correlated state, obtained by first taking the
ambient periodic ring to infinity with `L` fixed. It is the identity-endpoint
case of arXiv:0802.0447, display `SOPMP`, lines 176–181.

The source's full-ring quantity `RL`, lines 381–388, instead uses the entire
finite periodic ring. Its normalized form is the operator-trace ratio
`Tr(ℰ_u^L) / Tr(ℰ^L)`, represented by the actual finite `mpvExpectation`.
The two boundary closures are not identified by this definition. -/
noncomputable def stringOrderParam (A : MPSTensor d D)
    (u : Matrix (Fin d) (Fin d) ℂ)
    (Λ : Matrix (Fin D) (Fin D) ℂ) (L : ℕ) : ℂ :=
  Matrix.trace (Λ * twistedTransferIter A u L 1)

/-! ### Physical endpoint string correlator -/

/-- The transfer-form string correlator with physical endpoint operators.

For physical operators \(x,y\), a twist \(u\), and a boundary state \(\Lambda\),
this is
\[
  S_N(x,y,u)
    = \operatorname{tr}\!\left(\Lambda\,
        \mathcal E_x\,\mathcal E_u^N\,\mathcal E_y(\mathbf 1)\right).
\]

Source: arXiv:0802.0447, display `SOPMP`, lines 176--181. -/
noncomputable def physicalStringOrderParam (A : MPSTensor d D)
    (Λ : Matrix (Fin D) (Fin D) ℂ)
    (x y u : Matrix (Fin d) (Fin d) ℂ) (N : ℕ) : ℂ :=
  Matrix.trace
    (Λ * twistedTransferMap A x
      (twistedTransferIter A u N (twistedTransferMap A y 1)))

/-- The fixed-choice physical string-order condition for \(x,y,u\): the
absolute value of the physical string correlator has a positive limit.

Source: arXiv:0802.0447, display `SOP`, lines 112--122. -/
def HasPhysicalStringOrderWith (A : MPSTensor d D)
    (Λ : Matrix (Fin D) (Fin D) ℂ)
    (x y u : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∃ s : ℝ, 0 < s ∧
    Filter.Tendsto (fun N : ℕ => ‖physicalStringOrderParam A Λ x y u N‖)
      Filter.atTop (nhds s)

/-- Physical string order with a projectively nontrivial physical twist.

There are a unitary \(u\) that is not any scalar multiple of the identity and
physical endpoint operators \(x,y\) whose correlator has positive limiting
absolute value.

**Local fix (projective nontriviality):** arXiv:0802.0447, display `SOP`,
lines 114–121, prints only `u ≠ 1`, which also allows scalar phase twists.
This definition explicitly excludes all scalar twists, so removing a
peripheral phase preserves nontriviality in the corrected Theorem 1.
The literal printed condition is evaluated separately, without introducing a
second string-order predicate; see
`docs/paper-gaps/pgwsvc08_string_order_virtual_boundary.tex`. -/
def HasPhysicalStringOrder (A : MPSTensor d D)
    (Λ : Matrix (Fin D) (Fin D) ℂ) : Prop :=
  ∃ u x y : Matrix (Fin d) (Fin d) ℂ,
    u * uᴴ = 1 ∧ (∀ c : ℂ, u ≠ c • 1) ∧ HasPhysicalStringOrderWith A Λ x y u

/-! ### Boundary string order and local symmetry -/

/-- The virtual-boundary version of the string-order expression:
`tr(Λ X ℰ_u^L(Y))`.

This replaces the paper's physical endpoint operators `x, y`
(arXiv:0802.0447, display `SOP`, lines 112–122) by arbitrary virtual
boundary matrices `X, Y`.  A physical endpoint expands to a particular
virtual boundary matrix in the transfer picture (display `SOPMP`, lines
176–181). For normal tensors with faithful canonical density, both virtual
boundaries are realized on `D^2` physical sites by
`exists_physicalStringBlockEndpoints`, retaining every individual middle
length. The source-canonical reduction and the explicit projective convention
are recorded in `docs/paper-gaps/pgwsvc08_string_order_virtual_boundary.tex`. -/
noncomputable def stringOrderBoundaryParam (A : MPSTensor d D)
    (u : Matrix (Fin d) (Fin d) ℂ)
    (Λ X Y : Matrix (Fin D) (Fin D) ℂ) (L : ℕ) : ℂ :=
  Matrix.trace (Λ * X * twistedTransferIter A u L Y)

/-- If the continuous linear operator underlying the twisted transfer map has
spectral radius `< 1`, then every virtual-boundary string-order sequence tends
to `0`. -/
lemma stringOrderBoundaryParam_tendsto_zero_of_spectralRadius_lt_one
    (A : MPSTensor d D)
    (u : Matrix (Fin d) (Fin d) ℂ)
    (Λ X Y : Matrix (Fin D) (Fin D) ℂ)
    (hsr :
      spectralRadius ℂ
        ((Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ))
          (twistedTransferMap A u)) < 1) :
    Filter.Tendsto (fun L => stringOrderBoundaryParam A u Λ X Y L)
      Filter.atTop (nhds 0) := by
  let F' : Matrix (Fin D) (Fin D) ℂ →L[ℂ] Matrix (Fin D) (Fin D) ℂ :=
    (Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ)) (twistedTransferMap A u)
  let : NormedAddCommGroup
      (Matrix (Fin D) (Fin D) ℂ →L[ℂ] Matrix (Fin D) (Fin D) ℂ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : SeminormedRing
      (Matrix (Fin D) (Fin D) ℂ →L[ℂ] Matrix (Fin D) (Fin D) ℂ) :=
    ContinuousLinearMap.toSeminormedRing
  let : NormedRing
      (Matrix (Fin D) (Fin D) ℂ →L[ℂ] Matrix (Fin D) (Fin D) ℂ) :=
    ContinuousLinearMap.toNormedRing
  let : NormedSpace ℂ
      (Matrix (Fin D) (Fin D) ℂ →L[ℂ] Matrix (Fin D) (Fin D) ℂ) :=
    ContinuousLinearMap.toNormedSpace
  let : NormedAlgebra ℂ
      (Matrix (Fin D) (Fin D) ℂ →L[ℂ] Matrix (Fin D) (Fin D) ℂ) :=
    ContinuousLinearMap.toNormedAlgebra
  have : FiniteDimensional ℂ
      (Matrix (Fin D) (Fin D) ℂ →L[ℂ] Matrix (Fin D) (Fin D) ℂ) :=
    ContinuousLinearMap.finiteDimensional
  have hComplete : CompleteSpace
      (Matrix (Fin D) (Fin D) ℂ →L[ℂ] Matrix (Fin D) (Fin D) ℂ) :=
    FiniteDimensional.completeSpace ℂ
      (Matrix (Fin D) (Fin D) ℂ →L[ℂ] Matrix (Fin D) (Fin D) ℂ)
  let : CompleteSpace
      (Matrix (Fin D) (Fin D) ℂ →L[ℂ] Matrix (Fin D) (Fin D) ℂ) := hComplete
  have hsrF : spectralRadius ℂ F' < 1 := by
    change spectralRadius ℂ
      (((Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ))
        (twistedTransferMap A u)) :
          Matrix (Fin D) (Fin D) ℂ →L[ℂ] Matrix (Fin D) (Fin D) ℂ) < 1
    simpa using hsr
  have hpow : Filter.Tendsto (fun L => F' ^ L) Filter.atTop (nhds 0) :=
    @_root_.pow_tendsto_zero_of_spectralRadius_lt_one
      (Matrix (Fin D) (Fin D) ℂ →L[ℂ] Matrix (Fin D) (Fin D) ℂ)
      ContinuousLinearMap.toNormedRing hComplete ContinuousLinearMap.toNormedAlgebra F' hsrF
  let : IsNormableSpace ℂ (Matrix (Fin D) (Fin D) ℂ) :=
    ⟨⟨normSeminorm ℂ (Matrix (Fin D) (Fin D) ℂ),
      norm_withSeminorms ℂ (Matrix (Fin D) (Fin D) ℂ)⟩⟩
  have hIter0 :
      Filter.Tendsto (fun L => ((twistedTransferMap A u) ^ L) Y)
        Filter.atTop (nhds 0) := by
    have hEval0 : Filter.Tendsto (fun L => (F' ^ L) Y) Filter.atTop (nhds 0) :=
      ((ContinuousLinearMap.apply ℂ (Matrix (Fin D) (Fin D) ℂ) Y).continuous.tendsto
        (0 : Matrix (Fin D) (Fin D) ℂ →L[ℂ] Matrix (Fin D) (Fin D) ℂ)).comp hpow
    refine hEval0.congr' ?_
    filter_upwards with L
    have hpow_eq :
        (((Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ))
          (twistedTransferMap A u)) ^ L) =
          (Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ))
            ((twistedTransferMap A u) ^ L) := by
      exact (map_pow (Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ))
        (twistedTransferMap A u) L).symm
    exact congrArg (fun T => T Y) hpow_eq
  let φ : Matrix (Fin D) (Fin D) ℂ →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap <|
      (Matrix.traceLinearMap (Fin D) ℂ ℂ).comp
        ((LinearMap.mulLeft ℂ Λ).comp (LinearMap.mulLeft ℂ X))
  have hφ0 :
      Filter.Tendsto (fun L => φ (((twistedTransferMap A u) ^ L) Y))
        Filter.atTop (nhds (φ 0)) :=
    (φ.continuous.tendsto 0).comp hIter0
  simpa only [map_zero, stringOrderBoundaryParam, twistedTransferIter, φ,
    LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, LinearMap.mulLeft_apply,
    Matrix.traceLinearMap_apply, Matrix.mul_assoc] using hφ0

/-- Local symmetry in the virtual FCS language of the paper: there is a unitary
virtual intertwiner satisfying the phased covariance relation and preserving the
stationary boundary state `Λ`. -/
def IsLocalSymmetry (A : MPSTensor d D)
    (u : Matrix (Fin d) (Fin d) ℂ)
    (Λ : Matrix (Fin D) (Fin D) ℂ) : Prop :=
  ∃ V : Matrix (Fin D) (Fin D) ℂ, ∃ μ : ℂ,
    V * Vᴴ = 1 ∧ Vᴴ * V = 1 ∧ ‖μ‖ = 1 ∧
    Vᴴ * Λ * V = Λ ∧
    ∀ i : Fin d,
      ∑ j : Fin d, u i j • A j = μ • (V * A i * Vᴴ)

/-- String order exists if some virtual boundary pair produces a uniformly
non-decaying twisted-transfer overlap.

**Scope restriction (virtual boundary witnesses):** the source definition
(arXiv:0802.0447, display `SOP`, lines 112–122) quantifies existentially
over a local unitary `u ≠ 1` and *physical* endpoint operators `x, y`, and
requires a positive limit `lim_{N→∞} |S_N| > 0`; this definition fixes the
twist `u`, quantifies over *virtual* boundary matrices `X, Y`, and requires
a lower bound uniform in the length.  The deviation is recorded in
`docs/paper-gaps/pgwsvc08_string_order_virtual_boundary.tex`. -/
def HasStringOrder (A : MPSTensor d D)
    (u : Matrix (Fin d) (Fin d) ℂ)
    (Λ : Matrix (Fin D) (Fin D) ℂ) : Prop :=
  ∃ X Y : Matrix (Fin D) (Fin D) ℂ, ∃ c : ℝ, 0 < c ∧
    ∀ L : ℕ,
      c ≤ ‖stringOrderBoundaryParam A u Λ X Y L‖

/-- A uniformly positive lower bound on a boundary string-order sequence prevents
convergence to `0`. -/
lemma not_tendsto_zero_of_hasStringOrder
    (A : MPSTensor d D)
    (u : Matrix (Fin d) (Fin d) ℂ)
    (Λ : Matrix (Fin D) (Fin D) ℂ)
    (hSO : HasStringOrder A u Λ) :
    ∃ X Y : Matrix (Fin D) (Fin D) ℂ,
      ¬ Filter.Tendsto (fun L => stringOrderBoundaryParam A u Λ X Y L)
        Filter.atTop (nhds 0) := by
  rcases hSO with ⟨X, Y, c, hc, hbound⟩
  refine ⟨X, Y, ?_⟩
  intro hzero
  have hsmall :
      ∀ᶠ L in Filter.atTop, ‖stringOrderBoundaryParam A u Λ X Y L‖ < c :=
    hzero.norm.eventually (Iio_mem_nhds (by simpa only [norm_zero] using hc))
  rcases Filter.eventually_atTop.1 hsmall with ⟨L₀, hL₀⟩
  have hge := hbound L₀
  exact not_lt_of_ge hge (hL₀ L₀ le_rfl)

/-! ### Conditions C1, C2, C3 -/

section Conditions

variable (A : MPSTensor d D)
    (u : Matrix (Fin d) (Fin d) ℂ)
    (V : Matrix (Fin D) (Fin D) ℂ)

/-- **Condition C1** (intertwining relation):
For each physical index `i`,
$$\sum_j u_{ij} A^j = V A^i V^\dagger$$

This states that the on-site unitary `u` is intertwined by the
virtual unitary `V` at the level of individual MPS matrices.
(Equation from Lemma 1 of arXiv:0802.0447, reformulated.) -/
def CondC1 : Prop :=
  ∀ i : Fin d,
    ∑ j : Fin d, u i j • A j = V * A i * Vᴴ

/-- **Condition C2** (covariance of transfer map):
$$\mathcal{E}(V X V^\dagger) = V \, \mathcal{E}(X) \, V^\dagger$$

The transfer map commutes with virtual conjugation by `V`. -/
def CondC2 : Prop :=
  ∀ X : Matrix (Fin D) (Fin D) ℂ,
    Kraus.mapLM A (V * X * Vᴴ) =
      V * Kraus.mapLM A X * Vᴴ

/-- **Condition C3** (doubled transfer-matrix commutation):
The doubled transfer matrix `E = ∑_j A_j ⊗ Ā_j` commutes with
`V ⊗ V'`.  In the transfer-map language (with twist `u = 1`), this is
`V ℰ_1(X) V† = ℰ_1(V X V†)`. -/
def CondC3 : Prop :=
  ∀ X : Matrix (Fin D) (Fin D) ℂ,
    V * twistedTransferMap A 1 X * Vᴴ =
      twistedTransferMap A 1 (V * X * Vᴴ)

end Conditions

/-! ### Equivalence of conditions C1, C2, C3 -/

section ConditionEquivalences

variable {A : MPSTensor d D}
    {u : Matrix (Fin d) (Fin d) ℂ}
    {V : Matrix (Fin D) (Fin D) ℂ}

/-- C2 ↔ C3: Transfer-map covariance is equivalent to doubled-operator
commutation.

Both conditions express the identity
`∑_i A_i (V X V†) A_i† = V (∑_i A_i X A_i†) V†`.
The two formulations are mutual converses: `CondC2` states
`ℰ(V X V†) = V ℰ(X) V†`, while `CondC3` with `u = 1` states
`V ℰ(X) V† = ℰ(V X V†)`.  The equivalence holds for any `V`,
not just unitaries. -/
theorem condC2_iff_condC3 :
    CondC2 A V ↔ CondC3 A V := by
  simp only [CondC2, CondC3, twistedTransferMap_one]
  exact forall_congr' fun _ => eq_comm

/-- Unitary mixing of Kraus operators preserves the channel:
if `u` is unitary then `∑_i (∑_j u_{ij} A_j) X (∑_j u_{ij} A_j)† = ∑_i A_i X A_i†`.

This is a thin adapter over `kraus_same_map_of_isometry_combination` from
`QICLean.Channel.KrausMap.KrausRepresentation` (Theorem 2.1(4) in Wolf's "Quantum
Channels & Operations"). -/
lemma unitary_kraus_mixing
    (A : Fin d → Matrix (Fin D) (Fin D) ℂ)
    (u : Matrix (Fin d) (Fin d) ℂ) (hu : u * uᴴ = 1)
    (Y : Matrix (Fin D) (Fin D) ℂ) :
    ∑ i : Fin d,
      (∑ j : Fin d, u i j • A j) * Y *
        (∑ j : Fin d, u i j • A j)ᴴ =
    ∑ i : Fin d, A i * Y * (A i)ᴴ :=
  kraus_same_map_of_isometry_combination _ A u (mul_eq_one_comm.mp hu) (fun _ => rfl) Y

/-- C1 → C2: The intertwining condition implies transfer-map
covariance.

If `∑_j u_{ij} A_j = V A_i V†` for all `i`, then `V` commutes
with the action of the transfer map. -/
theorem condC1_imp_condC2
    (hV : V * Vᴴ = 1)
    (hu : u * uᴴ = 1)
    (hC1 : CondC1 A u V) :
    CondC2 A V := by
  have hVc : Vᴴ * V = 1 := mul_eq_one_comm.mp hV
  -- Auxiliary: Vᴴ * (V * Z) = Z (cancel VᴴV in right-associated form)
  have hc : ∀ Z : Matrix (Fin D) (Fin D) ℂ, Vᴴ * (V * Z) = Z :=
    fun Z => by rw [← Matrix.mul_assoc, hVc, Matrix.one_mul]
  intro X
  simp only [Kraus.transferMap_apply]
  -- Show LHS = RHS via: RHS → conjugated Kraus → C1 → unitary mixing → LHS
  symm
  rw [Finset.mul_sum, Finset.sum_mul]
  -- Step 1: Insert VᴴV = 1 to get conjugated Kraus operators
  have step1 : ∀ i : Fin d, V * (A i * X * (A i)ᴴ) * Vᴴ =
      (V * A i * Vᴴ) * (V * X * Vᴴ) * (V * A i * Vᴴ)ᴴ := by
    intro i
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
    simp_rw [hc]
  simp_rw [step1]
  -- Step 2: Use C1: V * A_i * V† = ∑_j u_{ij} • A_j
  have hC1' : ∀ i, V * A i * Vᴴ = ∑ j : Fin d, u i j • A j :=
    fun i => (hC1 i).symm
  simp_rw [hC1']
  -- Step 3: Apply unitary Kraus mixing
  exact unitary_kraus_mixing A u hu (V * X * Vᴴ)

/-- C2 → C1 (under injectivity): If `V` is unitary and C2 holds,
then there exists a unitary `u` satisfying C1.

This is the reverse direction of `condC1_imp_condC2`, completing
the equivalence C1 ↔ C2 for injective MPS (Lemma 1 of
arXiv:0802.0447).  The proof identifies `V A_i V†` as an alternative
Kraus family for the same channel and applies rectangular Kraus
freedom. -/
theorem condC2_imp_condC1_of_injective
    (hV : V * Vᴴ = 1)
    (hC2 : CondC2 A V) :
    ∃ u : Matrix (Fin d) (Fin d) ℂ, u * uᴴ = 1 ∧ CondC1 A u V := by
  let B : MPSTensor d D := fun i => V * A i * Vᴴ
  have hB_eq : ∀ X : Matrix (Fin D) (Fin D) ℂ,
      Kraus.mapLM B X = Kraus.mapLM A X := by
    intro X
    calc
      Kraus.mapLM B X
          = V * Kraus.mapLM A (Vᴴ * X * V) * Vᴴ := by
              simp [B, Matrix.mul_assoc, Finset.mul_sum, Finset.sum_mul]
      _ = Kraus.mapLM A X := by
            have hVV : V * (Vᴴ * X * V) * Vᴴ = X := by
              calc
                V * (Vᴴ * X * V) * Vᴴ = (V * Vᴴ) * X * (V * Vᴴ) := by
                  simp only [Matrix.mul_assoc]
                _ = X := by
                  simp only [hV, Matrix.one_mul, Matrix.mul_one]
            have hC2' : Kraus.mapLM A X =
                V * Kraus.mapLM A (Vᴴ * X * V) * Vᴴ := by
              simpa only [hVV] using hC2 (Vᴴ * X * V)
            exact hC2'.symm
  rcases kraus_rectangular_freedom B A
      (fun X => by simpa only [Kraus.transferMap_apply] using hB_eq X)
      (Nat.le_refl d) with ⟨u, hu, huK⟩
  refine ⟨u, mul_eq_one_comm.mp hu, ?_⟩
  intro i
  simpa only [B] using (huK i).symm

end ConditionEquivalences

end MPSTensor
