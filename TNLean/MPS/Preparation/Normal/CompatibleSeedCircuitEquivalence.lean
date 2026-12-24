/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.Isometry.UnitaryMulVecInner
public import TNLean.MPS.Tensor.Overlap
public import TNLean.MPS.Preparation.Circuit.StateApproximationError
public import QICLean.Circuit.Model.Unitary
public import QICLean.Circuit.Geometry.Ring

/-!
# Circuit conversion through compatible coherent seeds

A sufficient version of the discussion remark of arXiv:2307.01696: two
normalized states approximated by local unitaries from compatible seeds are
converted by `U_B R U_A†`. All vectors and unitaries live on the same physical
ring. No measurement is inverted, and no ancillary output is discarded.
If auxiliary registers are used in an application, the endpoint equalities
must include their specified reset states in these full vectors.

**Scope restriction (compatible seeds):** equality of parent groundspaces
alone does not identify the normalized periodic vector or its sector weights.
The seed compatibility required here is explicit; the informal general phase
claim remains unresolved. See
`docs/paper-gaps/mswc24_same_phase_compatible_seed.tex`.
-/

@[expose] public section

open Matrix MPSTensor
open scoped BigOperators ComplexOrder InnerProductSpace
open QuantumCircuit

namespace MPSPreparation

variable {d N : ℕ} [NeZero N]

omit [NeZero N] in
/-- Conversion through compatible seeds, with additive circuit depths and
explicit approximation errors. Source context: arXiv:2307.01696, discussion
remark and the coherent unitary stage of "Long-range MPS using measurements".
The compatibility equation concerns full normalized vectors, not reduced
states or measurement outcomes. -/
theorem exists_isUnitaryCircuit_of_compatible_seeds
    {a b χA χB a' b' : MPVSpace (Fin d) N}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hχA : ‖χA‖ = 1)
    {UA UB R : Matrix (Cfg d N) (Cfg d N) ℂ} {TA TB TR : ℕ}
    (hUA : IsUnitaryCircuit (Geometry.ring N) TA UA)
    (hUB : IsUnitaryCircuit (Geometry.ring N) TB UB) (hR : IsUnitaryCircuit (Geometry.ring N) TR R)
    (hA : (fun s => a' s) = UA *ᵥ fun s => χA s)
    (hB : (fun s => b' s) = UB *ᵥ fun s => χB s)
    (hseed : (fun s => χB s) = R *ᵥ fun s => χA s)
    {εA εB : ℝ} (herrA : 1 - ‖⟪a', a⟫_ℂ‖ ≤ εA)
    (herrB : 1 - ‖⟪b', b⟫_ℂ‖ ≤ εB) :
    ∃ (U : Matrix (Cfg d N) (Cfg d N) ℂ) (ψ : MPVSpace (Fin d) N),
      U = UB * R * UAᴴ ∧ IsUnitaryCircuit (Geometry.ring N) (TA + TR + TB) U ∧
      (fun s => ψ s) = U *ᵥ (fun s => a s) ∧
      1 - ‖⟪ψ, b⟫_ℂ‖ ≤ 2 * (εA + εB) := by
  let U := UB * R * UAᴴ
  have hU : IsUnitaryCircuit (Geometry.ring N) (TA + TR + TB) U := by
    simpa only [U, Matrix.mul_assoc] using
      (hUB.mul (hR.mul hUA.conjTranspose)).mono (show TB + (TR + TA) ≤ TA + TR + TB by omega)
  have hUA' : UAᴴ * UA = 1 := mem_unitaryGroup_iff'.mp hUA.mem_unitaryGroup
  have hUa : U *ᵥ (fun s => a' s) = fun s => b' s := by
    change (UB * R * UAᴴ) *ᵥ (fun s => a' s) = fun s => b' s
    rw [hA, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hUA', Matrix.mul_one,
      ← mulVec_mulVec, ← hseed, ← hB]
  let ψ : MPVSpace (Fin d) N := WithLp.toLp 2 (U *ᵥ fun s => a s)
  have hψ : (fun s => ψ s) = U *ᵥ fun s => a s := rfl
  have hψn : ‖ψ‖ = 1 := (Matrix.norm_eq_of_mulVec_eq hU.mem_unitaryGroup hψ).trans ha
  have hχB : ‖χB‖ = 1 := (Matrix.norm_eq_of_mulVec_eq hR.mem_unitaryGroup hseed).trans hχA
  have hb'n : ‖b'‖ = 1 := (Matrix.norm_eq_of_mulVec_eq hUB.mem_unitaryGroup hB).trans hχB
  have hi : ⟪ψ, b'⟫_ℂ = ⟪a, a'⟫_ℂ :=
    Matrix.inner_eq_of_mulVec_eq hU.mem_unitaryGroup hψ hUa.symm
  have ht := one_sub_norm_inner_le_two_mul_add hψn hb'n hb
  rw [hi, norm_inner_symm a a'] at ht
  exact ⟨U, ψ, rfl, hU, hψ, by linarith⟩

omit [NeZero N] in
/-- The exact common-seed specialization, requiring no matching gate.
Source context: arXiv:2307.01696, discussion remark, with a common coherent
GHZ seed supplied to both unitary preparation stages. -/
theorem exists_isUnitaryCircuit_of_common_seed
    {a b χ a' b' : MPVSpace (Fin d) N}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hχ : ‖χ‖ = 1)
    {UA UB : Matrix (Cfg d N) (Cfg d N) ℂ} {TA TB : ℕ}
    (hUA : IsUnitaryCircuit (Geometry.ring N) TA UA)
    (hUB : IsUnitaryCircuit (Geometry.ring N) TB UB)
    (hA : (fun s => a' s) = UA *ᵥ fun s => χ s)
    (hB : (fun s => b' s) = UB *ᵥ fun s => χ s)
    {εA εB : ℝ} (herrA : 1 - ‖⟪a', a⟫_ℂ‖ ≤ εA)
    (herrB : 1 - ‖⟪b', b⟫_ℂ‖ ≤ εB) :
    ∃ (U : Matrix (Cfg d N) (Cfg d N) ℂ) (ψ : MPVSpace (Fin d) N),
      U = UB * UAᴴ ∧ IsUnitaryCircuit (Geometry.ring N) (TA + TB) U ∧
      (fun s => ψ s) = U *ᵥ (fun s => a s) ∧
      1 - ‖⟪ψ, b⟫_ℂ‖ ≤ 2 * (εA + εB) := by
  have hI : IsUnitaryCircuit (Geometry.ring N) 0 (1 : Matrix (Cfg d N) (Cfg d N) ℂ) :=
    IsUnitaryCircuit.one _ _ 0
  simpa only [Matrix.mul_one, Nat.add_zero] using
    exists_isUnitaryCircuit_of_compatible_seeds ha hb hχ hUA hUB hI hA hB
      (by simp only [Matrix.one_mulVec]) herrA herrB

/-- Uniform logarithmic-depth conversion from compatible coherent seed
approximations. The constants precede both length and accuracy; circuits and
seeds may depend on them. Source context: arXiv:2307.01696, discussion remark,
with the explicit sufficient seed-compatibility restriction of this module. -/
theorem exists_isUnitaryCircuit_le_log_of_compatible_seeds
    (a b : ∀ N : ℕ, MPVSpace (Fin d) N) (cA cB cR : ℝ) (N₀ : ℕ)
    (hprepare : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
      ∃ (χA χB a' b' : MPVSpace (Fin d) N)
        (UA UB R : Matrix (Cfg d N) (Cfg d N) ℂ) (TA TB TR : ℕ),
        ‖a N‖ = 1 ∧ ‖b N‖ = 1 ∧ ‖χA‖ = 1 ∧
        IsUnitaryCircuit (Geometry.ring N) TA UA ∧ IsUnitaryCircuit (Geometry.ring N) TB UB ∧
        IsUnitaryCircuit (Geometry.ring N) TR R ∧
        (TA : ℝ) ≤ cA * Real.log (N / ε) ∧
        (TB : ℝ) ≤ cB * Real.log (N / ε) ∧
        (TR : ℝ) ≤ cR * Real.log (N / ε) ∧
        (fun s => a' s) = UA *ᵥ (fun s => χA s) ∧
        (fun s => b' s) = UB *ᵥ (fun s => χB s) ∧
        (fun s => χB s) = R *ᵥ (fun s => χA s) ∧
        1 - ‖⟪a', a N⟫_ℂ‖ ≤ ε / 4 ∧
        1 - ‖⟪b', b N⟫_ℂ‖ ≤ ε / 4) :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
      ∃ (U : Matrix (Cfg d N) (Cfg d N) ℂ) (T : ℕ) (ψ : MPVSpace (Fin d) N),
        IsUnitaryCircuit (Geometry.ring N) T U ∧
        (T : ℝ) ≤ (cA + cB + cR) * Real.log (N / ε) ∧
        (fun s => ψ s) = U *ᵥ (fun s => a N s) ∧
        1 - ‖⟪ψ, b N⟫_ℂ‖ ≤ ε := by
  intro ε hε hε1 N _ hN
  obtain ⟨χA, χB, a', b', UA, UB, R, TA, TB, TR,
    ha, hb, hχA, hUA, hUB, hR, hTA, hTB, hTR, hA, hB, hseed, heA, heB⟩ :=
    hprepare ε hε hε1 N hN
  obtain ⟨U, ψ, -, hU, hψ, he⟩ := exists_isUnitaryCircuit_of_compatible_seeds
    ha hb hχA hUA hUB hR hA hB hseed heA heB
  refine ⟨U, TA + TR + TB, ψ, hU, ?_, hψ, by linarith⟩
  push_cast
  linarith

end MPSPreparation
