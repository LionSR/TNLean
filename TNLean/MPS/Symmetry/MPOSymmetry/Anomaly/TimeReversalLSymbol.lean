/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.OperatorGroup.PermutedBlocksGauge
public import TNLean.MPS.Symmetry.MPOSymmetry.Anomaly.TimeReversalAnomaly
public import QICLean.Algebra.Cohomology.ScalarThreeCocycleTimeReversal
public import QICLean.Algebra.Kronecker.PiKronecker
import TNLean.MPS.Operator.ActionTensorReduction
import TNLean.Tactic.MatrixReciprocalSmul
import QICLean.Algebra.Cohomology.LSymbol

/-!
# Time reversal and the L-symbols of permuted blocks

Let `𝒯 = v^{⊗N} K` be an antiunitary time reversal, with `v` unitary and `K` complex
conjugation, let `g ↦ O_g` be a group of matrix product operators with normal tensors commuting
with `𝒯`, and let `x ↦ A_x` be normal matrix product state blocks permuted by `O_g` and each
invariant under `𝒯` (`𝒯 |V_N(A_x)⟩ = |V_N(A_x)⟩` for all `N > 0`). Garre-Rubio, Lootens and
Molnár (arXiv:2203.12563, Section `sec:TRS`, lines 865--958) derive a constraint on the
L-symbols from the comparison of `𝒯 O_g` and `O_g 𝒯` on each block.

The argument is formalized at the level of the tensors.

* The time-reversed state tensor `MPSTensor.timeReversal v A`, with letters
  `∑_j v_{ij} (A^j)^*`, generates `𝒯 |V_N(A)⟩ = v^{⊗N} |V_N(A)⟩^*`.
* Time-reversal invariance of each normal block `A_x` yields an exact invertible state bond
  gauge `S_x` relating `MPSTensor.timeReversal v (A x)` to `A x`, by the single-block reduction
  theorem (source line 867).
* For unitary `v`, time reversal commutes with the action of an operator tensor on a state
  tensor (`MPOTensor.actTensor_timeReversal`), so conjugating the action tensors gives action
  tensors for the time-reversed operators on the time-reversed blocks.
* Transporting the conjugated fusion and action tensors back along the operator bond gauges
  `q_g` and the state bond gauges `S_x` yields fusion and action tensors of the original data
  whose anomaly three-cochain is `ω^*` and whose L-symbols are `L^*`.
* Comparing these transported tensors with the original fusion and action tensors gives the
  scalar gauges `β` and `γ` with `β ▷ ω = ω^*` and `(β, γ) ▷ L = L^*`, using the same `β` in
  both relations. Taking unimodular square roots of the phases of `β` and `γ` produces a single
  rescaling of the fusion and action tensors that makes both `ω` and `L` real.

**Local fix (conjugate ratio and fusion phase in `TRSF1group`):**
arXiv:2203.12563, line 954 (`TRSF1group`), prints
`|Lˣ_{g,h}|² = γ_{gh,x} / (γ_{h,x} γ_{g,h·x})`, replacing the conjugate ratio `L* / L` by
`|L|²` and omitting the fusion-tensor time-reversal phase `β_{g,h}` of lines 873--889. The
printed modulus identity fails for an on-site `ℤ₂ × ℤ₂` symmetry; the tensor derivation here
establishes the corrected conjugate-ratio and squared-phase relations with `β` retained,
together with their `β = 1` specialization when the transported conjugated fusion tensors agree
with the original ones on long words. See `docs/paper-gaps/glm23_time_reversal_l_symbol.tex`.
As in `TNLean.MPS.FundamentalTheorem.OperatorGroup.PermutedBlocksGauge`, all comparison scalars
and L-symbols are boundary-dressed (`docs/paper-gaps/fbc25_boundary_dressed_l_symbols.tex`).

## Main definitions

* `MPSTensor.timeReversal`: the time-reversed state tensor generating `𝒯 |V_N(A)⟩`.
* `MPSTensor.IsTimeReversalInvariant`: `𝒯 |V_N(A)⟩ = |V_N(A)⟩` at every positive length.
* `MPOTensor.GroupFamily.StateBondGauge`: exact invertible bond gauges `S_x` between two
  block families of state tensors.
* `MPOTensor.GroupFamily.BlockActionData.timeReversal`: conjugated action tensors of the
  time-reversed family on the time-reversed blocks.
* `MPOTensor.GroupFamily.BlockActionData.gaugeTransport`: action tensors transported along
  exact operator and state bond gauges.

## Main results

* `MPSTensor.mpv_timeReversal`: the periodic vector of `MPSTensor.timeReversal v A` is
  `v^{⊗N} |V_N(A)⟩^*`.
* `MPOTensor.actTensor_timeReversal`: for unitary `v`, time reversal commutes with `actTensor`.
* `MPOTensor.GroupFamily.nonempty_stateBondGauge_timeReversal`: existence of the state bond
  gauges `S_x` of arXiv:2203.12563, line 867.
* `MPOTensor.GroupFamily.BlockActionData.lSymbol_gaugeTransport_timeReversal`: the conjugated
  and gauge-transported tensors have L-symbol `L^*`.
* `MPOTensor.GroupFamily.BlockActionData.lSymbol_star_eq_gauge_of_bondGauge`,
  `MPOTensor.GroupFamily.BlockActionData.exists_gauge_eq_star_of_timeReversal`: the same-`β`
  pair `β ▷ ω = ω^*` and `(β, γ) ▷ L = L^*` derived from time-reversal symmetry.
* `exists_rescale_star_omega_and_lSymbol_eq_self_of_timeReversal` (in
  `MPOTensor.GroupFamily.BlockActionData`): a single rescaling of the fusion and action tensors
  makes both `ω` and `L` real.
* `MPOTensor.GroupFamily.BlockActionData.star_div_lSymbol_eq_of_timeReversal`,
  `MPOTensor.GroupFamily.BlockActionData.lSymbol_phase_sq_eq_of_timeReversal`,
  `MPOTensor.GroupFamily.BlockActionData.lSymbol_phase_sq_eq_of_timeReversal_of_fusionInvariant`:
  the corrected `TRSF1group` conjugate-ratio and squared-phase identities.

## References

* Garre-Rubio, Lootens, Molnár, arXiv:2203.12563v3, `REsubmission.tex`, Section `sec:TRS`,
  lines 865--958.
-/

@[expose] public section

open MPTensor

open scoped Matrix Kronecker BigOperators ScalarCohomology

/-! ### Time reversal of matrix product state tensors -/

namespace MPSTensor

variable {d D D' D₁ D₂ m : ℕ}

private theorem evalWord_map_starRingEnd (A : MPSTensor d D) (w : List (Fin d)) :
    Kraus.evalWord (fun i ↦ (A i).map (starRingEnd ℂ)) w =
      (Kraus.evalWord A w).map (starRingEnd ℂ) := by
  induction w with
  | nil => simp
  | cons i w ih =>
      rw [Kraus.evalWord_cons, Kraus.evalWord_cons, ih, Matrix.map_mul]

private theorem evalWord_recombine (v : Matrix (Fin d) (Fin d) ℂ) (B : MPSTensor d D) {N : ℕ}
    (σ : Fin N → Fin d) :
    Kraus.evalWord (fun i ↦ ∑ j, v i j • B j) (List.ofFn σ) =
      ∑ τ : Fin N → Fin d, (∏ k : Fin N, v (σ k) (τ k)) • Kraus.evalWord B (List.ofFn τ) := by
  induction N with
  | zero =>
      simp
  | succ n ih =>
      simp only [List.ofFn_succ, Kraus.evalWord_cons]
      have ih_step := ih (σ ∘ Fin.succ)
      simp only [Function.comp_def] at ih_step
      rw [ih_step, Matrix.sum_mul]
      simp_rw [Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      symm
      rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Fin d)).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun τ' _ ↦ ?_
      simp [Fin.prod_univ_succ]

/-- **The time-reversed matrix product state tensor.** For the antiunitary `𝒯 = v^{⊗N} K`, the
tensor with letters `(𝒯A)^i = ∑_j v_{ij} (A^j)^*`, which generates `𝒯 |V_N(A)⟩`
(`MPSTensor.mpv_timeReversal`). Source: arXiv:2203.12563, line 867. -/
noncomputable def timeReversal (v : Matrix (Fin d) (Fin d) ℂ) (A : MPSTensor d D) :
    MPSTensor d D :=
  fun i ↦ ∑ j, v i j • (A j).map (starRingEnd ℂ)

/-- Entrywise complex conjugation of the letters conjugates every periodic vector entry. -/
theorem mpv_map_starRingEnd (A : MPSTensor d D) (N : ℕ) (σ : Fin N → Fin d) :
    MPTensor.mpv (fun i ↦ (A i).map (starRingEnd ℂ)) σ =
      starRingEnd ℂ (MPTensor.mpv A σ) := by
  simp only [MPTensor.mpv, MPTensor.coeff, evalWord_map_starRingEnd]
  exact (AddMonoidHom.map_trace (starRingEnd ℂ) _).symm

/-- **The time-reversed tensor generates `𝒯 |V_N(A)⟩`**: for `𝒯 = v^{⊗N} K`,
`|V_N(𝒯A)⟩ = v^{⊗N} |V_N(A)⟩^*`. Source: arXiv:2203.12563, line 867. -/
theorem mpv_timeReversal (v : Matrix (Fin d) (Fin d) ℂ) (A : MPSTensor d D) (N : ℕ) :
    (fun σ : Fin N → Fin d ↦ MPTensor.mpv (MPSTensor.timeReversal v A) σ) =
      Matrix.piKronecker (fun _ : Fin N ↦ v) *ᵥ
        (fun τ ↦ starRingEnd ℂ (MPTensor.mpv A τ)) := by
  funext σ
  change Matrix.trace (Kraus.evalWord (fun i ↦ ∑ j, v i j • (A j).map (starRingEnd ℂ))
      (List.ofFn σ)) = _
  rw [evalWord_recombine, Matrix.trace_sum]
  simp only [Matrix.trace_smul, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.piKronecker_apply]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [← mpv_map_starRingEnd A N τ]
  rfl

/-- **Time-reversal invariance of a state tensor.** The antiunitary `𝒯 = v^{⊗N} K` fixes the
periodic vector of `A` on every nonempty chain: `v^{⊗N} |V_N(A)⟩^* = |V_N(A)⟩`.
Source: arXiv:2203.12563, line 867 (blocks not permuted by `𝒯`). -/
def IsTimeReversalInvariant (v : Matrix (Fin d) (Fin d) ℂ) (A : MPSTensor d D) : Prop :=
  ∀ N, 0 < N →
    Matrix.piKronecker (fun _ : Fin N ↦ v) *ᵥ
        (fun τ : Fin N → Fin d ↦ starRingEnd ℂ (MPTensor.mpv A τ)) =
      fun σ ↦ MPTensor.mpv A σ

/-- Time-reversal invariance holds exactly when the time-reversed tensor generates the same
positive-length periodic vectors as `A`. -/
theorem isTimeReversalInvariant_iff_sameMPV₂Pos (v : Matrix (Fin d) (Fin d) ℂ)
    (A : MPSTensor d D) :
    IsTimeReversalInvariant v A ↔ MPTensor.SameMPV₂Pos (MPSTensor.timeReversal v A) A := by
  constructor
  · intro h N hN σ
    rw [congrFun (mpv_timeReversal v A N) σ, congrFun (h N hN) σ]
  · intro h N hN
    rw [← mpv_timeReversal v A N]
    exact funext (h N hN)

/-- **Time reversal commutes with the operator action on a state.** For a unitary `v`, the
action tensor of `𝒯T` on `𝒯A` equals the time-reversed action tensor `𝒯(T · A)`:
`(𝒯 O 𝒯⁻¹)(𝒯 |ψ⟩) = 𝒯(O |ψ⟩)` at the level of tensors. Source: arXiv:2203.12563,
lines 894--918. -/
theorem _root_.MPOTensor.actTensor_timeReversal {v : Matrix (Fin d) (Fin d) ℂ}
    (hv : star v * v = 1) (T : MPOTensor d D₁) (A : MPSTensor d D₂) :
    MPOTensor.actTensor (MPOTensor.timeReversal v T) (MPSTensor.timeReversal v A) =
      MPSTensor.timeReversal v (MPOTensor.actTensor T A) := by
  have hδ : ∀ b c, ∑ k, starRingEnd ℂ (v k b) * v k c = if b = c then 1 else 0 := by
    intro b c
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hv b) c
  funext i
  ext r s
  simp only [MPOTensor.timeReversal, MPOTensor.pairTwist, timeReversal, MPOTensor.actTensor_apply,
    Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
    Matrix.kroneckerMap_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, map_sum, map_mul]
  have key : ∀ (a b c : Fin d) (X Y : ℂ),
      ∑ k, v i a * (starRingEnd ℂ (v k b) * X) * (v k c * Y) =
        if c = b then v i a * (X * Y) else 0 := by
    intro a b c X Y
    calc _ = (∑ k, starRingEnd ℂ (v k b) * v k c) * (v i a * (X * Y)) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = _ := by
          rw [hδ]
          split_ifs with h₁ h₂ h₂ <;> simp_all
  conv_lhs =>
    rw [Finset.sum_comm]
    enter [2, c]
    rw [Finset.sum_comm]
    enter [2, a]
    rw [Finset.sum_comm]
  simp only [key, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact Finset.sum_comm

/-- A reduction of state tensors gives a reduction of their time-reversed tensors, with
conjugated boundaries. -/
theorem _root_.MPTensor.IsReduction.mpsTimeReversal {B : MPSTensor d D} {A : MPSTensor d D'}
    {V : Matrix (Fin D') (Fin D) ℂ} {W : Matrix (Fin D) (Fin D') ℂ}
    (h : MPTensor.IsReduction B A V W) (v : Matrix (Fin d) (Fin d) ℂ) :
    MPTensor.IsReduction (MPSTensor.timeReversal v B) (MPSTensor.timeReversal v A)
      (V.map (starRingEnd ℂ)) (W.map (starRingEnd ℂ)) :=
  h.map_starRingEnd.recombine v

/-- A dressed proportionality of a state tensor gives one of its time-reversed tensor, with
conjugated boundaries and conjugated scalar. -/
theorem _root_.MPTensor.IsDressedProportional.mpsTimeReversal {B : MPSTensor d D}
    {X Y : Matrix (Fin m) (Fin D) ℂ} {z : ℂ}
    (h : MPTensor.IsDressedProportional B X Y z) (v : Matrix (Fin d) (Fin d) ℂ) :
    MPTensor.IsDressedProportional (MPSTensor.timeReversal v B) (X.map (starRingEnd ℂ))
      (Y.map (starRingEnd ℂ)) (starRingEnd ℂ z) :=
  h.map_starRingEnd.recombine v

end MPSTensor

/-! ### Exact state bond gauges and action-tensor transport -/

namespace MPOTensor

variable {α : Type*} [Fintype α] {D₁ D₂ D₃ m n : ℕ}

/-- An intertwiner `Q` of two state tensors, tensored with the identity on the operator bond,
intertwines the letters of their action tensors under a common operator. -/
theorem actTensor_mul_idKron_of_intertwine (X : MPTensor (α × α) (Fin D₁))
    {B' : MPTensor α (Fin D₂)} {B : MPTensor α (Fin D₃)} {Q : Matrix (Fin D₂) (Fin D₃) ℂ}
    (hB : ∀ i, B' i * Q = Q * B i) (i : α) :
    actTensor X B' i * idKron D₁ Q = idKron D₁ Q * actTensor X B i := by
  rw [actTensor_apply, actTensor_apply, submatrix_sum_mul_idKron, idKron_mul_submatrix_sum]
  simp only [hB]

/-- Intertwiners of the operator and state factors give an intertwiner of the action-tensor
letters. -/
theorem actTensor_mul_bondKron_of_intertwine {X' X : MPTensor (α × α) (Fin m)}
    {B' B : MPTensor α (Fin n)} {P : Matrix (Fin m) (Fin m) ℂ} {Q : Matrix (Fin n) (Fin n) ℂ}
    (hX : ∀ i l, X' (i, l) * P = P * X (i, l)) (hB : ∀ i, B' i * Q = Q * B i) (i : α) :
    actTensor X' B' i * bondKron P Q = bondKron P Q * actTensor X B i := by
  rw [bondKron, ← Matrix.mul_assoc, actTensor_mul_kronId_of_intertwine B' hX, Matrix.mul_assoc,
    actTensor_mul_idKron_of_intertwine X hB, ← Matrix.mul_assoc]

namespace GroupFamily

universe v

/-- Index identifications are real permutation matrices. -/
theorem castIndex_map_starRingEnd {ι : Type*} (f : ι → ℕ) {a b : ι} (e : a = b) :
    (castIndex f e).map (starRingEnd ℂ) = castIndex f e := by
  subst e
  simp

/-- A family of square matrices commutes with index identifications. -/
theorem castIndex_mul_eq {ι : Type*} {f : ι → ℕ}
    (P : ∀ i, Matrix (Fin (f i)) (Fin (f i)) ℂ) {a b : ι} (e : a = b) :
    castIndex f e * P a = P b * castIndex f e := by
  subst e
  simp

variable {d : ℕ} {G : Type} [Group G] {F : GroupFamily G (Fin d)}
  {X : Type v} [MulAction G X] {D : X → ℕ} {A B : (x : X) → MPSTensor d (D x)}
  {v : Matrix (Fin d) (Fin d) ℂ}

/-- **Exact state bond gauges** from blocks `B x` to blocks `A x`: mutually inverse matrices
`P x`, `Q x` with `B_x^i Q_x = Q_x A_x^i`. For `B x = MPSTensor.timeReversal v (A x)`, these
are the matrices `S_x` (`P x`) and `S_x⁻¹` (`Q x`) of arXiv:2203.12563, line 867. -/
structure StateBondGauge (A B : (x : X) → MPSTensor d (D x)) where
  /-- The gauge `S_x`. -/
  P : ∀ x, Matrix (Fin (D x)) (Fin (D x)) ℂ
  /-- The inverse gauge `S_x⁻¹`. -/
  Q : ∀ x, Matrix (Fin (D x)) (Fin (D x)) ℂ
  P_mul_Q : ∀ x, P x * Q x = 1
  Q_mul_P : ∀ x, Q x * P x = 1
  intertwine : ∀ x i, B x i * Q x = Q x * A x i

namespace StateBondGauge

/-- The gauge `P` intertwines in the opposite direction: `A_x^i P_x = P_x B_x^i`. -/
theorem mul_P (s : StateBondGauge A B) (x : X) (i : Fin d) :
    A x i * s.P x = s.P x * B x i := by
  calc A x i * s.P x = s.P x * (s.Q x * A x i) * s.P x := by
        rw [← Matrix.mul_assoc, s.P_mul_Q, Matrix.one_mul]
    _ = s.P x * B x i := by
        rw [← s.intertwine, Matrix.mul_assoc, Matrix.mul_assoc, s.Q_mul_P, Matrix.mul_one]

end StateBondGauge

/-- **The state bond gauges `S_x` of a time-reversal symmetry.** If every normal block `A_x`
of positive bond dimension is invariant under `𝒯 = v^{⊗N} K`, then the time-reversed tensor of
each block is related to `A_x` by an exact invertible bond gauge.

Source: arXiv:2203.12563, line 867: `∑_j v_{ij} (A_x^j)^* = S_x⁻¹ A_x^i S_x`. -/
theorem nonempty_stateBondGauge_timeReversal (hA : ∀ x, Kraus.IsNormal (A x))
    (hD : ∀ x, 0 < D x) (hAT : ∀ x, MPSTensor.IsTimeReversalInvariant v (A x)) :
    Nonempty (StateBondGauge A fun x ↦ MPSTensor.timeReversal v (A x)) := by
  have key : ∀ x, ∃ P Q : Matrix (Fin (D x)) (Fin (D x)) ℂ,
      P * Q = 1 ∧ Q * P = 1 ∧
        ∀ i, MPSTensor.timeReversal v (A x) i * Q = Q * A x i := by
    intro x
    obtain ⟨P, Q, hred, -⟩ := MPSTensor.exists_isReduction_and_nilpotent_of_isNormal
      (A x) (hA x) (hD x) (MPSTensor.timeReversal v (A x))
      ((MPSTensor.isTimeReversalInvariant_iff_sameMPV₂Pos v (A x)).1 (hAT x))
    have hPQ := hred.mul_eq_one
    have hQP : Q * P = 1 := mul_eq_one_comm.mp hPQ
    refine ⟨P, Q, hPQ, hQP, fun i ↦ ?_⟩
    have h1 := hred.evalWord [i]
    simp only [Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one] at h1
    calc MPSTensor.timeReversal v (A x) i * Q =
        Q * (P * MPSTensor.timeReversal v (A x) i * Q) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQP, Matrix.one_mul]
      _ = Q * A x i := by rw [h1]
  choose P Q hPQ hQP hint using key
  exact ⟨⟨P, Q, hPQ, hQP, hint⟩⟩

namespace FusionData

/-- Conjugating fusion tensors and transporting them along time-reversal bond gauges conjugates
the anomaly three-cochain. Source: arXiv:2203.12563, lines 873--890. -/
theorem omega_gaugeTransport_timeReversal (hF : F.IsNormalRepresentation) (fd : FusionData F)
    (hv : star v * v = 1) (q : BondGauge F fun g ↦ MPOTensor.timeReversal v (F.tensor g)) :
    ((fd.timeReversal hv).gaugeTransport q).omega = star fd.omega := by
  funext ⟨g, h, k⟩
  apply Units.ext
  simp only [Pi.star_apply, Units.coe_star]
  exact (eq_omega_of_isAssociator hF (isAssociator_gaugeTransport _ q
    (isAssociator_timeReversal hv (isAssociator_omega hF g h k)))).symm

end FusionData

namespace BlockActionData

/-- **Action tensors of the time-reversed family on the time-reversed blocks.** For a unitary
`v`, the entrywise conjugates of action tensors of `F` on `A` are action tensors of the
time-reversed operators on the time-reversed blocks. Source: arXiv:2203.12563, lines 894--934. -/
noncomputable def timeReversal (ad : BlockActionData F A) (hv : star v * v = 1) :
    BlockActionData (F.withTensor fun g ↦ MPOTensor.timeReversal v (F.tensor g))
      (fun x ↦ MPSTensor.timeReversal v (A x)) where
  V g x := (ad.V g x).map (starRingEnd ℂ)
  W g x := (ad.W g x).map (starRingEnd ℂ)
  isReduction g x := by
    change MPTensor.IsReduction
      (actTensor (MPOTensor.timeReversal v (F.tensor g)) (MPSTensor.timeReversal v (A x)))
      (MPSTensor.timeReversal v (A (g • x))) _ _
    rw [actTensor_timeReversal hv]
    exact (ad.isReduction g x).mpsTimeReversal v

/-- The successive-action boundary of the conjugated action tensors is the conjugate of the
original successive-action boundary. -/
theorem timeReversal_actV (ad : BlockActionData F A) (hv : star v * v = 1) (g h : G) (x : X) :
    (ad.timeReversal hv).actV g h x = (ad.actV g h x).map (starRingEnd ℂ) := by
  simp only [actV, timeReversal, Matrix.map_mul, idKron_map_star,
    mulTensorAssocInvMatrix_map_starRingEnd]

/-- The fusion-then-action boundary of the conjugated fusion and action tensors is the conjugate
of the original fusion-then-action boundary. -/
theorem timeReversal_fuseV (fd : FusionData F) (ad : BlockActionData F A) (hv : star v * v = 1)
    (g h : G) (x : X) :
    (ad.timeReversal hv).fuseV (fd.timeReversal hv) g h x =
      (ad.fuseV fd g h x).map (starRingEnd ℂ) := by
  simp only [fuseV, timeReversal, FusionData.timeReversal, Matrix.map_mul,
    kronId_map_star, castIndex_map_starRingEnd]

/-- **Gauge transport of action tensors.** Action tensors `(V, W)` of tensors `T` on blocks `B`
give action tensors `(P_{g • x} V (Q_g ⊗ Q_x), (P_g ⊗ P_x) W Q_{g • x})` of `F` on `A`, for
exact operator bond gauges `(q.P, q.Q)` and state bond gauges `(s.P, s.Q)`. -/
noncomputable def gaugeTransport {T : ∀ g, MPOTensor d (F.bondDim g)}
    (ad : BlockActionData (F.withTensor T) B) (q : BondGauge F T) (s : StateBondGauge A B) :
    BlockActionData F A where
  V g x := s.P (g • x) * (ad.V g x * bondKron (q.Q g) (s.Q x))
  W g x := bondKron (q.P g) (s.P x) * ad.W g x * s.Q (g • x)
  isReduction g x := by
    have h1 := (ad.isReduction g x).of_intertwine
      (B' := actTensor (F.tensor g) (A x))
      (P := bondKron (q.P g) (s.P x)) (Q := bondKron (q.Q g) (s.Q x))
      (by rw [bondKron_mul_bondKron, q.Q_mul_P, s.Q_mul_P, bondKron_one])
      (fun i ↦ actTensor_mul_bondKron_of_intertwine (q.mul_P g) (s.mul_P x) i)
    exact h1.target_gauge (s.P_mul_Q _) (s.intertwine _)

/-- The successive-action boundary of the transported action tensors is
`P_{g • h • x} actV (Q_g ⊗ Q_h ⊗ Q_x)`. -/
theorem gaugeTransport_actV {T : ∀ g, MPOTensor d (F.bondDim g)}
    (ad : BlockActionData (F.withTensor T) B) (q : BondGauge F T) (s : StateBondGauge A B)
    (g h : G) (x : X) :
    (ad.gaugeTransport q s).actV g h x =
      s.P (g • h • x) * (ad.actV g h x * bondKron (bondKron (q.Q g) (q.Q h)) (s.Q x)) := by
  simp only [actV, gaugeTransport]
  rw [Matrix.mul_assoc (s.P _), Matrix.mul_assoc (ad.V _ _), bondKron_mul_idKron,
    ← Matrix.mul_assoc (s.Q _), s.Q_mul_P, Matrix.one_mul, ← idKron_mul]
  have e : idKron (F.bondDim g) (bondKron (q.Q h) (s.Q x)) *
      (kronId (q.Q g) (F.bondDim h * D x) *
        mulTensorAssocInvMatrix (F.bondDim g) (F.bondDim h) (D x)) =
      mulTensorAssocInvMatrix (F.bondDim g) (F.bondDim h) (D x) *
        bondKron (bondKron (q.Q g) (q.Q h)) (s.Q x) := by
    rw [← Matrix.mul_assoc, ← bondKron_eq_idKron_mul_kronId, bondKron_bondKron_mul_assocInv]
  simp only [Matrix.mul_assoc]
  rw [e]

/-- The fusion-then-action boundary of the transported fusion and action tensors is
`P_{g • h • x} fuseV (Q_g ⊗ Q_h ⊗ Q_x)`. -/
theorem gaugeTransport_fuseV {T : ∀ g, MPOTensor d (F.bondDim g)}
    (fd : FusionData (F.withTensor T)) (ad : BlockActionData (F.withTensor T) B)
    (q : BondGauge F T) (s : StateBondGauge A B) (g h : G) (x : X) :
    (ad.gaugeTransport q s).fuseV (fd.gaugeTransport q) g h x =
      s.P (g • h • x) * (ad.fuseV fd g h x * bondKron (bondKron (q.Q g) (q.Q h)) (s.Q x)) := by
  simp only [fuseV, gaugeTransport, FusionData.gaugeTransport]
  rw [Matrix.mul_assoc (s.P _), Matrix.mul_assoc (ad.V _ _), bondKron_mul_kronId,
    ← Matrix.mul_assoc (q.Q _), q.Q_mul_P, Matrix.one_mul, ← kronId_mul,
    ← Matrix.mul_assoc (castIndex D _), castIndex_mul_eq s.P]
  simp only [bondKron, Matrix.mul_assoc]

/-- **Conjugation of the L-symbols under time reversal and gauge transport.** Conjugating the
fusion and action tensors and transporting them along exact operator and state time-reversal
bond gauges conjugates every L-symbol. Source: arXiv:2203.12563, lines 920--954. -/
theorem lSymbol_gaugeTransport_timeReversal (hA : ∀ x, Kraus.IsNormal (A x))
    (hD : ∀ x, 0 < D x) (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x)))
    (fd : FusionData F) (ad : BlockActionData F A) (hv : star v * v = 1)
    (q : BondGauge F fun g ↦ MPOTensor.timeReversal v (F.tensor g))
    (s : StateBondGauge A fun x ↦ MPSTensor.timeReversal v (A x)) :
    ((ad.timeReversal hv).gaugeTransport q s).lSymbol ((fd.timeReversal hv).gaugeTransport q) =
      PermutationCochains.starTwo (ad.lSymbol fd) := by
  apply PermutationCochains.twoCochainEquiv.symm.injective
  funext x g h
  apply Units.ext
  rw [PermutationCochains.twoCochainEquiv_symm_starTwo, Units.coe_star]
  have htr : MPTensor.IsDressedProportional
      (actTensor (mulTensor (MPOTensor.timeReversal v (F.tensor g))
          (MPOTensor.timeReversal v (F.tensor h))) (MPSTensor.timeReversal v (A x)))
      ((ad.timeReversal hv).actV g h x)
      ((ad.timeReversal hv).fuseV (fd.timeReversal hv) g h x)
      (starRingEnd ℂ ((PermutationCochains.twoCochainEquiv.symm (ad.lSymbol fd) x g h : ℂˣ) : ℂ)) :=
    by
    rw [mulTensor_timeReversal hv, actTensor_timeReversal hv,
      timeReversal_actV, timeReversal_fuseV]
    exact (isDressedProportional_lSymbol (fd := fd) (ad := ad) hA hperm x g h).mpsTimeReversal v
  have hB : ∀ i, actTensor (mulTensor (F.tensor g) (F.tensor h)) (A x) i *
      bondKron (bondKron (q.P g) (q.P h)) (s.P x) =
        bondKron (bondKron (q.P g) (q.P h)) (s.P x) *
          actTensor (mulTensor (MPOTensor.timeReversal v (F.tensor g))
            (MPOTensor.timeReversal v (F.tensor h))) (MPSTensor.timeReversal v (A x)) i :=
    actTensor_mul_bondKron_of_intertwine
      (mulTensor_mul_bondKron_of_intertwine (q.mul_P g) (q.mul_P h)) (s.mul_P x)
  have hgt : MPTensor.IsDressedProportional
      (actTensor (mulTensor (F.tensor g) (F.tensor h)) (A x))
      (((ad.timeReversal hv).gaugeTransport q s).actV g h x)
      (((ad.timeReversal hv).gaugeTransport q s).fuseV
        ((fd.timeReversal hv).gaugeTransport q) g h x)
      (starRingEnd ℂ ((PermutationCochains.twoCochainEquiv.symm (ad.lSymbol fd) x g h : ℂˣ) : ℂ)) :=
    by
    rw [gaugeTransport_actV, gaugeTransport_fuseV]
    exact (htr.of_intertwine
      (by rw [bondKron_mul_bondKron, bondKron_mul_bondKron, q.P_mul_Q, q.P_mul_Q, s.P_mul_Q,
        bondKron_one, bondKron_one])
      (by rw [bondKron_mul_bondKron, bondKron_mul_bondKron, q.Q_mul_P, q.Q_mul_P, s.Q_mul_P,
        bondKron_one, bondKron_one]) hB).mul_left (s.P (g • h • x))
  exact (eq_lSymbol_of_isDressedProportional hA hD hperm hgt).symm

/-! ### Time-reversal L-symbol identities and joint reality -/

/-- **Explicit same-`β` time-reversal gauge equations from bond gauges `q` and `s`.** Given
exact operator and state time-reversal bond gauges `q` and `s`, the relative scalars `β` and
`c` comparing `(fd, ad)` with the conjugated and gauge-transported tensors satisfy both
`d₂₃ β * ω = ω^*` and `L + constCochain β - d₁₂ c = starTwo L` with the same two-cochain `β`.

Source: arXiv:2203.12563, Section `sec:TRS`, lines 873--954 (with the fusion phase `β`
retained in the L-symbol relation; see `docs/paper-gaps/glm23_time_reversal_l_symbol.tex`). -/
theorem lSymbol_star_eq_gauge_of_bondGauge (hF : F.IsNormalRepresentation)
    (hA : ∀ x, Kraus.IsNormal (A x)) (hD : ∀ x, 0 < D x)
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x))) (hv : star v * v = 1)
    (fd : FusionData F) (ad : BlockActionData F A)
    (q : BondGauge F fun g ↦ MPOTensor.timeReversal v (F.tensor g))
    (s : StateBondGauge A fun x ↦ MPSTensor.timeReversal v (A x)) :
    (fun p ↦ ((ScalarCohomology.scalarRepresentationEquiv G).symm
      (groupCohomology.d₂₃ (Rep.ofMulDistribMulAction G ℂˣ)
        (fun q' ↦ ScalarCohomology.scalarRepresentationEquiv G
          (Additive.ofMul (fd.relativeScalar ((fd.timeReversal hv).gaugeTransport q) q')))
        p)).toMul) * fd.omega = star fd.omega ∧
      ad.lSymbol fd +
        PermutationCochains.constCochain (G := G) (X := X)
          (fd.relativeScalar ((fd.timeReversal hv).gaugeTransport q)) -
        groupCohomology.d₁₂ (PermutationCochains.representation G X ℂˣ)
          (ad.relativeScalar ((ad.timeReversal hv).gaugeTransport q s)) =
        PermutationCochains.starTwo (ad.lSymbol fd) :=
  ⟨by rw [← FusionData.omega_eq_d₂₃_mul hF fd,
        FusionData.omega_gaugeTransport_timeReversal hF fd hv q],
    by rw [← lSymbol_eq_gauge hF hA hD hperm fd _ ad _,
        lSymbol_gaugeTransport_timeReversal hA hD hperm fd ad hv q s]⟩

/-- **Time reversal relates `(ω, L)` to `(ω^*, L^*)` by a single joint gauge.** If `𝒯 = v^{⊗N} K`
commutes with every normal operator `O_g` and leaves every normal block `A_x` invariant, then
there exist `β` and `c` with `d₂₃ β * ω = ω^*` and `L + constCochain β - d₁₂ c = starTwo L`.

Source: arXiv:2203.12563, Section `sec:TRS`, lines 865--954. -/
theorem exists_gauge_eq_star_of_timeReversal (hF : F.IsNormalRepresentation)
    (hA : ∀ x, Kraus.IsNormal (A x)) (hD : ∀ x, 0 < D x)
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x)))
    (hv : v ∈ Matrix.unitaryGroup (Fin d) ℂ) (hT : F.CommutesWithTimeReversal v)
    (hAT : ∀ x, MPSTensor.IsTimeReversalInvariant v (A x))
    (fd : FusionData F) (ad : BlockActionData F A) :
    ∃ (β : ScalarCocycle G) (c : G → PermutationCochains.representation G X ℂˣ),
      (fun p ↦ ((ScalarCohomology.scalarRepresentationEquiv G).symm
        (groupCohomology.d₂₃ (Rep.ofMulDistribMulAction G ℂˣ)
          (fun q ↦ ScalarCohomology.scalarRepresentationEquiv G (Additive.ofMul (β q)))
          p)).toMul) * fd.omega = star fd.omega ∧
        ad.lSymbol fd + PermutationCochains.constCochain (G := G) (X := X) β -
          groupCohomology.d₁₂ (PermutationCochains.representation G X ℂˣ) c =
            PermutationCochains.starTwo (ad.lSymbol fd) := by
  obtain ⟨q⟩ := nonempty_bondGauge_timeReversal hF hv hT
  obtain ⟨s⟩ := nonempty_stateBondGauge_timeReversal hA hD hAT
  exact ⟨_, _, lSymbol_star_eq_gauge_of_bondGauge hF hA hD hperm
    (Matrix.mem_unitaryGroup_iff'.mp hv) fd ad q s⟩

/-- **Joint real rescaling of fusion and action tensors under time reversal.** Under the
hypotheses of `exists_gauge_eq_star_of_timeReversal`, a single rescaling `(β', c')` of the
fusion and action tensors makes both the anomaly three-cochain `ω` and all L-symbols `L`
real-valued.

Source: tensor-level realization of `PermutationCochains.exists_gauge_star_eq_self` under the
setting of arXiv:2203.12563, Section `sec:TRS`, lines 865--958. -/
theorem exists_rescale_star_omega_and_lSymbol_eq_self_of_timeReversal
    (hF : F.IsNormalRepresentation) (hA : ∀ x, Kraus.IsNormal (A x)) (hD : ∀ x, 0 < D x)
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x)))
    (hv : v ∈ Matrix.unitaryGroup (Fin d) ℂ) (hT : F.CommutesWithTimeReversal v)
    (hAT : ∀ x, MPSTensor.IsTimeReversalInvariant v (A x))
    (fd : FusionData F) (ad : BlockActionData F A) :
    ∃ (β' : ScalarCocycle G) (c' : G → PermutationCochains.representation G X ℂˣ),
      star ((fd.rescale β').omega) = (fd.rescale β').omega ∧
        PermutationCochains.starTwo ((ad.rescale c').lSymbol (fd.rescale β')) =
          (ad.rescale c').lSymbol (fd.rescale β') := by
  obtain ⟨β, c, hω, hL⟩ := exists_gauge_eq_star_of_timeReversal hF hA hD hperm hv hT hAT fd ad
  obtain ⟨β', c', hω', hL'⟩ := PermutationCochains.exists_gauge_star_eq_self hω hL
  refine ⟨β', c', ?_, ?_⟩
  · rw [FusionData.omega_rescale hF]
    exact hω'
  · rw [lSymbol_rescale hF hA hD hperm]
    exact hL'

/-- **Corrected conjugate-ratio relation for the L-symbols under time reversal.** Under the
hypotheses of `exists_gauge_eq_star_of_timeReversal`, there exist `β` and `c` with
`d₂₃ β * ω = ω^*` such that for all `x`, `g`, `h`,
`(Lˣ_{g,h})^* / Lˣ_{g,h} = γ_{gh,x} β_{g,h} / (γ_{g,h·x} γ_{h,x})`.

Source: corrected form of arXiv:2203.12563, `TRSF1group` (line 954), retaining `β`; see
`docs/paper-gaps/glm23_time_reversal_l_symbol.tex`. -/
theorem star_div_lSymbol_eq_of_timeReversal (hF : F.IsNormalRepresentation)
    (hA : ∀ x, Kraus.IsNormal (A x)) (hD : ∀ x, 0 < D x)
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x)))
    (hv : v ∈ Matrix.unitaryGroup (Fin d) ℂ) (hT : F.CommutesWithTimeReversal v)
    (hAT : ∀ x, MPSTensor.IsTimeReversalInvariant v (A x))
    (fd : FusionData F) (ad : BlockActionData F A) :
    ∃ (β : ScalarCocycle G) (c : G → PermutationCochains.representation G X ℂˣ),
      (fun p ↦ ((ScalarCohomology.scalarRepresentationEquiv G).symm
        (groupCohomology.d₂₃ (Rep.ofMulDistribMulAction G ℂˣ)
          (fun q ↦ ScalarCohomology.scalarRepresentationEquiv G (Additive.ofMul (β q)))
          p)).toMul) * fd.omega = star fd.omega ∧
        ∀ x g h,
          star (PermutationCochains.twoCochainEquiv.symm (ad.lSymbol fd) x g h) /
              PermutationCochains.twoCochainEquiv.symm (ad.lSymbol fd) x g h =
            (PermutationCochains.oneCochainEquiv.symm c (g * h) x * β (g, h)) /
              (PermutationCochains.oneCochainEquiv.symm c g (h • x) *
                PermutationCochains.oneCochainEquiv.symm c h x) := by
  obtain ⟨β, c, hω, hL⟩ := exists_gauge_eq_star_of_timeReversal hF hA hD hperm hv hT hAT fd ad
  refine ⟨β, c, hω, fun x g h ↦ ?_⟩
  have hpt := congrFun (congrFun (congrFun (congrArg PermutationCochains.twoCochainEquiv.symm hL)
    x) g) h
  rw [PermutationCochains.twoCochainEquiv_symm_gauge,
    PermutationCochains.twoCochainEquiv_symm_starTwo] at hpt
  rw [← hpt, mul_div_cancel_right]

/-- **Corrected squared-phase identity for the L-symbols under time reversal.** Under the
hypotheses of `exists_gauge_eq_star_of_timeReversal`, there exist `β` and `c` with
`d₂₃ β * ω = ω^*` such that the square of the phase `Lˣ_{g,h} / |Lˣ_{g,h}|` equals
`γ_{g,h·x} γ_{h,x} / (γ_{gh,x} β_{g,h})`.

Source: corrected form of arXiv:2203.12563, `TRSF1group` (lines 954--957), retaining `β`; see
`docs/paper-gaps/glm23_time_reversal_l_symbol.tex`. -/
theorem lSymbol_phase_sq_eq_of_timeReversal (hF : F.IsNormalRepresentation)
    (hA : ∀ x, Kraus.IsNormal (A x)) (hD : ∀ x, 0 < D x)
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x)))
    (hv : v ∈ Matrix.unitaryGroup (Fin d) ℂ) (hT : F.CommutesWithTimeReversal v)
    (hAT : ∀ x, MPSTensor.IsTimeReversalInvariant v (A x))
    (fd : FusionData F) (ad : BlockActionData F A) :
    ∃ (β : ScalarCocycle G) (c : G → PermutationCochains.representation G X ℂˣ),
      (fun p ↦ ((ScalarCohomology.scalarRepresentationEquiv G).symm
        (groupCohomology.d₂₃ (Rep.ofMulDistribMulAction G ℂˣ)
          (fun q ↦ ScalarCohomology.scalarRepresentationEquiv G (Additive.ofMul (β q)))
          p)).toMul) * fd.omega = star fd.omega ∧
        ∀ x g h,
          (((PermutationCochains.twoCochainEquiv.symm (ad.lSymbol fd) x g h : ℂˣ) : ℂ) /
              ‖((PermutationCochains.twoCochainEquiv.symm (ad.lSymbol fd) x g h : ℂˣ) : ℂ)‖) ^ 2 =
            (((PermutationCochains.oneCochainEquiv.symm c g (h • x) : ℂˣ) : ℂ) *
                ((PermutationCochains.oneCochainEquiv.symm c h x : ℂˣ) : ℂ)) /
              (((PermutationCochains.oneCochainEquiv.symm c (g * h) x : ℂˣ) : ℂ) *
                (β (g, h) : ℂ)) := by
  obtain ⟨β, c, hω, hL⟩ := exists_gauge_eq_star_of_timeReversal hF hA hD hperm hv hT hAT fd ad
  refine ⟨β, c, hω, fun x g h ↦ ?_⟩
  simpa only [Units.val_div_eq_div_val, Units.val_mul] using
    PermutationCochains.phase_sq_eq_of_gauge_eq_star hL x g h

/-- **Corrected `TRSF1group` identities when the fusion tensors are time-reversal invariant.**
When the conjugated fusion tensors transported along `q` agree with `fd` on long words (so
`β = 1`, the implicit setting of arXiv:2203.12563, lines 935--956), there exists `c` such that
`(Lˣ_{g,h})^* / Lˣ_{g,h} = γ_{gh,x} / (γ_{g,h·x} γ_{h,x})` and
`(Lˣ_{g,h} / |Lˣ_{g,h}|)² = γ_{g,h·x} γ_{h,x} / γ_{gh,x}`.

Source: corrected form of arXiv:2203.12563, `TRSF1group` (lines 935--957); see
`docs/paper-gaps/glm23_time_reversal_l_symbol.tex`. -/
theorem lSymbol_phase_sq_eq_of_timeReversal_of_fusionInvariant
    (hF : F.IsNormalRepresentation) (hA : ∀ x, Kraus.IsNormal (A x)) (hD : ∀ x, 0 < D x)
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x)))
    (hv : star v * v = 1) (hAT : ∀ x, MPSTensor.IsTimeReversalInvariant v (A x))
    (fd : FusionData F) (ad : BlockActionData F A)
    (q : BondGauge F fun g ↦ MPOTensor.timeReversal v (F.tensor g))
    (hfd : ∀ g h, MPTensor.IsDressedProportional (mulTensor (F.tensor g) (F.tensor h))
      (fd.V g h) (((fd.timeReversal hv).gaugeTransport q).V g h) 1) :
    ∃ c : G → PermutationCochains.representation G X ℂˣ,
      (∀ x g h,
        star (PermutationCochains.twoCochainEquiv.symm (ad.lSymbol fd) x g h) /
            PermutationCochains.twoCochainEquiv.symm (ad.lSymbol fd) x g h =
          PermutationCochains.oneCochainEquiv.symm c (g * h) x /
            (PermutationCochains.oneCochainEquiv.symm c g (h • x) *
              PermutationCochains.oneCochainEquiv.symm c h x)) ∧
      ∀ x g h,
        (((PermutationCochains.twoCochainEquiv.symm (ad.lSymbol fd) x g h : ℂˣ) : ℂ) /
            ‖((PermutationCochains.twoCochainEquiv.symm (ad.lSymbol fd) x g h : ℂˣ) : ℂ)‖) ^ 2 =
          (((PermutationCochains.oneCochainEquiv.symm c g (h • x) : ℂˣ) : ℂ) *
              ((PermutationCochains.oneCochainEquiv.symm c h x : ℂˣ) : ℂ)) /
            ((PermutationCochains.oneCochainEquiv.symm c (g * h) x : ℂˣ) : ℂ) := by
  obtain ⟨s⟩ := nonempty_stateBondGauge_timeReversal hA hD hAT
  have hrel := lSymbol_star_eq_gauge_of_bondGauge hF hA hD hperm hv fd ad q s
  have hβ : fd.relativeScalar ((fd.timeReversal hv).gaugeTransport q) = 1 := by
    funext ⟨g, h⟩
    apply Units.ext
    exact (FusionData.isDressedProportional_relativeScalar hF fd _ g h).eq_of_forall_exists_ne_zero
      (hfd g h)
      ((fd.isReduction g h).exists_mul_evalWord_ne_zero (hF.isNormal _) (F.bondDim_pos _))
  have hL : ad.lSymbol fd + PermutationCochains.constCochain (G := G) (X := X) (1 : ScalarCocycle G)
      - groupCohomology.d₁₂ (PermutationCochains.representation G X ℂˣ)
        (ad.relativeScalar ((ad.timeReversal hv).gaugeTransport q s)) =
      PermutationCochains.starTwo (ad.lSymbol fd) := by
    simpa only [hβ] using hrel.2
  refine ⟨ad.relativeScalar ((ad.timeReversal hv).gaugeTransport q s), fun x g h ↦ ?_,
    fun x g h ↦ ?_⟩
  · have hpt := congrFun (congrFun (congrFun (congrArg PermutationCochains.twoCochainEquiv.symm hL)
      x) g) h
    rw [PermutationCochains.twoCochainEquiv_symm_gauge,
      PermutationCochains.twoCochainEquiv_symm_starTwo] at hpt
    simp only [Pi.one_apply, mul_one] at hpt
    rw [← hpt, mul_div_cancel_right]
  · simpa only [Units.val_div_eq_div_val, Units.val_mul, Pi.one_apply, Units.val_one, mul_one] using
      PermutationCochains.phase_sq_eq_of_gauge_eq_star hL x g h

end BlockActionData

end GroupFamily

end MPOTensor
