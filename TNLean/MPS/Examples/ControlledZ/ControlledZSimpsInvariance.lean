/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.ControlledZ.ControlledZSimpsCharge
import TNLean.MPS.Examples.ControlledZ.ControlledZSimpsEndpoints
import TNLean.MPS.Examples.AbelianPhases.AbelianGroupH2
import QICLean.ManyBody.Sites.Lattice.Ring

/-!
# Cohomology invariance of split-index MPS under locally symmetric FDLUs

This module proves that locally `combinedFamily`-symmetric bounded-range finite-depth unitary
circuits preserve the split-index `H²(ℤ₂ × ℤ₂, ℂˣ)` cohomology class of split-index matrix
product states (SIMPS), and cannot connect any nonzero `∏ Z`-invariant product state to a
nontrivial-class uniformly boundary-spanning SIMPS (in either direction) at sufficiently large ring
size.

Source context: Stephen (`arXiv:2404.15883`, Sections 3.4 and 3.4.4) and Franco-Rubio
(`arXiv:2502.20257`, line 3970).

## Main results

* `ControlledZGauging.H2π_eq_of_locallySymmetricCircuit_simps`: locally `combinedFamily`-symmetric
  bounded-range FDLU invariance of the split-index `H²(ℤ₂ × ℤ₂, ℂˣ)` class.
* `ControlledZGauging.not_locallySymmetricCircuit_from_zInvariantProduct_of_H2π_ne_zero`: no
  locally symmetric bounded-range FDLU transforms any nonzero `∏ Z`-invariant product state into a
  nontrivial-class uniformly boundary-spanning SIMPS at sufficiently large `N`.
* `ControlledZGauging.not_locallySymmetricCircuit_to_zInvariantProduct_of_H2π_ne_zero`: the reverse
  direction (via `UnitaryCircuit.adjoint`), ruling out disentangling a nontrivial-class SIMPS to
  any nonzero `∏ Z`-invariant product state.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators ScalarCohomology
open Matrix ManyBody MPOTensor QuantumCircuit ScalarCohomology SimpleGraph Fin.CommRing

namespace ControlledZGauging

/-- The adjoint of a locally symmetric unitary circuit under self-adjoint symmetry operators is
again locally symmetric. -/
theorem IsLocallySymmetricCircuit.adjoint {G : Type*} {N : ℕ} {Γ : Geometry (Fin N)}
    {X : Fin N → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    {ρ : G → Matrix (Config X) (Config X) ℂ} (hρ : ∀ g, (ρ g)ᴴ = ρ g)
    {c : UnitaryCircuit Γ X} (hc : IsLocallySymmetricCircuit ρ c) :
    IsLocallySymmetricCircuit ρ c.adjoint := by
  intro L hL
  change L ∈ c.layers.reverse.map Layer.adjoint at hL
  rw [List.mem_map] at hL
  obtain ⟨L₀, hL₀, rfl⟩ := hL
  have hL₀' : L₀ ∈ c.layers := List.mem_reverse.mp hL₀
  intro β j g
  cases β with
  | inl b =>
    have h0 : Commute (place (L₀.region (.inl b)) (L₀.blockKraus KrausGate.ev (.inl b) j)) (ρ g) :=
      hc L₀ hL₀' (.inl b) j g
    have h1 := commute_conjTranspose_of_selfAdj h0 (hρ g)
    rwa [← place_conjTranspose] at h1
  | inr s =>
    have h0 : Commute (place (L₀.region (.inr s)) (L₀.blockKraus KrausGate.ev (.inr s) j)) (ρ g) :=
      hc L₀ hL₀' (.inr s) j g
    have h1 := commute_conjTranspose_of_selfAdj h0 (hρ g)
    have hplace : (place (L₀.region (.inr s)) (L₀.blockKraus KrausGate.ev (.inr s) j))ᴴ =
        place (L₀.adjoint.region (.inr s)) (L₀.adjoint.blockKraus KrausGate.ev (.inr s) j) := by
      rw [← place_conjTranspose]
      rfl
    rwa [← hplace]

/-- **Charge rigidity through a circuit.** Suppose a locally symmetric circuit of depth at most `T`
takes `φ` to a nonzero multiple of a uniformly boundary-spanning split-index state, and that near
`φ` the truncated string is a product `A_L * A_R` of operators close to its two ends, where `A_L`
has charge `β`. Then `β` is the commutator phase of the split-index state. -/
private theorem commPhase_eq_of_circuit {D N W w r T ℓ : ℕ} [NeZero N]
    {Γ : Geometry (Fin N)} [Finite Γ.Cell] (hΓ : IsBoundedRangeGeometry Γ r)
    (hN : 4 * W + 2 * ℓ + 6 ≤ N) (hW : (2 * T + 2) * r ≤ W) (hw : w + T * r ≤ W)
    {S : Fin 2 → Fin 2 → Matrix (Fin D) (Fin D) ℂ} {P : Fin 2 → Matrix (Fin D) (Fin D) ℂ}
    {ω : ScalarCocycle (Multiplicative (ZMod 2 × ZMod 2))}
    {ρ : ProjectiveRepresentation (D := D) ω}
    (hS : IsSplitIndexSymmetric S ρ) (hspan : IsUniformBoundarySpanning S P ℓ)
    (c : UnitaryCircuit Γ (fun _ : Fin N ↦ Fin 2)) (hcT : c.depth ≤ T)
    (hsym : IsLocallySymmetricCircuit (fun g ↦ mpo (combinedFamily.tensor g) N) c)
    {φ : (Fin N → Fin 2) → ℂ} {α β : ℂ} (hα : α ≠ 0) (heq : c.op *ᵥ φ = α • simpsState S N)
    {A_L A_R : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ}
    (hAL : A_L ∈ supportedOperators (fun _ : Fin N ↦ Fin 2)
      (graphNeighborhood (cycleGraph N) {⟨W + 1, by omega⟩} w))
    (hAR : A_R ∈ supportedOperators (fun _ : Fin N ↦ Fin 2)
      (graphNeighborhood (cycleGraph N) {⟨3 * W + 4 + ℓ, by omega⟩} w))
    (hch : mpo (combinedFamily.tensor zmod2SqGenCZ) N * A_L =
      β • (A_L * mpo (combinedFamily.tensor zmod2SqGenCZ) N))
    (hact : (A_L * A_R) *ᵥ φ = truncZOp N (ringArc N (W + 1) (3 * W + 4 + ℓ)) *ᵥ φ) :
    β = (ScalarCocycle.commPhase ω zmod2SqGenZ zmod2SqGenCZ : ℂ) := by
  have hr : r ≤ (2 * T + 2) * r := Nat.le_mul_of_pos_left r (by omega)
  have hC_L : graphNeighborhood (cycleGraph N) {⟨W + 1, by omega⟩} W ⊆
      ringArc N 1 (2 * W + 1) := by
    simpa only [show W + 1 - W = 1 by omega, show W + 1 + W = 2 * W + 1 by omega] using
      graphNeighborhood_singleton_subset_ringArc (N := N) (x := W + 1) (W := W)
        (by omega) (by omega)
  have hC_R : graphNeighborhood (cycleGraph N) {⟨3 * W + 4 + ℓ, by omega⟩} W ⊆
      ringArc N (2 * W + 4 + ℓ) (4 * W + 4 + ℓ) := by
    simpa only [show 3 * W + 4 + ℓ - W = 2 * W + 4 + ℓ by omega,
      show 3 * W + 4 + ℓ + W = 4 * W + 4 + ℓ by omega] using
      graphNeighborhood_singleton_subset_ringArc (N := N) (x := 3 * W + 4 + ℓ) (W := W)
        (by omega) (by omega)
  have hdisj : Disjoint (ringArc N 1 (2 * W + 1)) (ringArc N (2 * W + 4 + ℓ) (4 * W + 4 + ℓ)) :=
    Finset.disjoint_left.mpr fun k h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hB_L := (graphNeighborhood_mono (cycleGraph N) _ hW).trans hC_L
  have hB_R := (graphNeighborhood_mono (cycleGraph N) _ hW).trans hC_R
  obtain ⟨M_L, M_R, _, _, hML, hMR, hML_sym, _, hM⟩ :=
    exists_boundaryOperators_truncZ_mul_op hΓ (by omega : W + 1 ≤ 3 * W + 4 + ℓ)
      (by omega) (by omega) (hdisj.mono hB_L hB_R) c hcT hsym
  replace hML := supportedOperators_mono hB_L hML
  replace hMR := supportedOperators_mono hB_R hMR
  have hA'L := supportedOperators_mono hC_L
    (hΓ.mul_mul_conjTranspose_mem_supportedOperators c hcT hw hAL)
  have hA'R := supportedOperators_mono hC_R
    (hΓ.mul_mul_conjTranspose_mem_supportedOperators c hcT hw hAR)
  have hcomm : Commute M_R (c.op * A_L * c.opᴴ) :=
    commute_of_mem_supportedOperators_of_disjoint hMR hA'L hdisj.symm
  have hMU := hML_sym zmod2SqGenCZ
  have hcU := hsym.commute_op zmod2SqGenCZ
  have hcU' := commute_conjTranspose_of_selfAdj hcU (mpo_combinedFamily_conjTranspose zmod2SqGenCZ)
  have hc1 : c.opᴴ * c.op = 1 := c.conjTranspose_op_mul_op
  refine commPhase_eq_of_truncZ_endpoint_action hN hS hspan (mul_mem hML hA'L)
    (mul_mem hMR hA'R) ?_ ?_
  · generalize mpo (combinedFamily.tensor zmod2SqGenCZ) N = U at *
    calc U * (M_L * (c.op * A_L * c.opᴴ))
        = M_L * (c.op * (U * A_L) * c.opᴴ) := by
          rw [← Matrix.mul_assoc, ← hMU.eq, Matrix.mul_assoc M_L U, ← Matrix.mul_assoc U,
            ← Matrix.mul_assoc U, ← hcU.eq, Matrix.mul_assoc c.op]
      _ = β • (M_L * (c.op * A_L * (U * c.opᴴ))) := by
          rw [hch]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = _ := by rw [← hcU'.eq]; simp only [Matrix.mul_assoc]
  · refine smul_right_injective _ hα ?_
    calc α • ((M_L * (c.op * A_L * c.opᴴ) * (M_R * (c.op * A_R * c.opᴴ))) *ᵥ simpsState S N)
        = (M_L * ((c.op * A_L * c.opᴴ) * M_R) * (c.op * A_R * c.opᴴ) * c.op) *ᵥ φ := by
          rw [← Matrix.mulVec_smul, ← heq, Matrix.mulVec_mulVec]; simp only [Matrix.mul_assoc]
      _ = (M_L * M_R * c.op * A_L * (c.opᴴ * c.op) * A_R * (c.opᴴ * c.op)) *ᵥ φ := by
          rw [← hcomm.eq]; simp only [Matrix.mul_assoc]
      _ = (M_L * M_R * c.op) *ᵥ ((A_L * A_R) *ᵥ φ) := by
          rw [hc1, Matrix.mulVec_mulVec]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = α • (truncZOp N (ringArc N (W + 1) (3 * W + 4 + ℓ)) *ᵥ simpsState S N) := by
          rw [hact, Matrix.mulVec_mulVec, ← hM, ← Matrix.mulVec_mulVec, heq, Matrix.mulVec_smul]

/-- **Locally symmetric FDLU invariance of split-index `H²(ℤ₂ × ℤ₂, ℂˣ)`.**
If a locally `combinedFamily`-symmetric unitary circuit `c` of depth at most `T` on a range-`r`
ring geometry transforms a uniformly boundary-spanning SIMPS `S₁` (length `ℓ₁`, class `ω₁`) into a
nonzero scalar multiple of a uniformly boundary-spanning SIMPS `S₂` (length `ℓ₂`, class `ω₂`) at
ring size `N ≥ 4 * ((2 * T + 2) * r + ℓ₁ + 2) + 2 * ℓ₂ + 6`, then `ω₁` and `ω₂` represent the same
class in Mathlib's `H²(ℤ₂ × ℤ₂, ℂˣ)`.
Source: `arXiv:2404.15883`, Sections 3.4 and 3.4.4. -/
theorem H2π_eq_of_locallySymmetricCircuit_simps {D₁ D₂ N r T ℓ₁ ℓ₂ : ℕ} [NeZero N]
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    {Γ : Geometry (Fin N)} [Finite Γ.Cell] (hΓ : IsBoundedRangeGeometry Γ r)
    (hN : 4 * ((2 * T + 2) * r + ℓ₁ + 2) + 2 * ℓ₂ + 6 ≤ N)
    {S₁ : Fin 2 → Fin 2 → Matrix (Fin D₁) (Fin D₁) ℂ}
    {P₁ : Fin 2 → Matrix (Fin D₁) (Fin D₁) ℂ}
    {S₂ : Fin 2 → Fin 2 → Matrix (Fin D₂) (Fin D₂) ℂ}
    {P₂ : Fin 2 → Matrix (Fin D₂) (Fin D₂) ℂ}
    {ω₁ ω₂ : ScalarCocycle (Multiplicative (ZMod 2 × ZMod 2))}
    {ρ₁ : ProjectiveRepresentation (D := D₁) ω₁}
    {ρ₂ : ProjectiveRepresentation (D := D₂) ω₂}
    (hS₁ : IsSplitIndexSymmetric S₁ ρ₁) (hS₂ : IsSplitIndexSymmetric S₂ ρ₂)
    (hspan₁ : IsUniformBoundarySpanning S₁ P₁ ℓ₁) (hspan₂ : IsUniformBoundarySpanning S₂ P₂ ℓ₂)
    (c : UnitaryCircuit Γ (fun _ : Fin N ↦ Fin 2)) (hcT : c.depth ≤ T)
    (hsym : IsLocallySymmetricCircuit (fun g ↦ mpo (combinedFamily.tensor g) N) c)
    {α : ℂ} (hα : α ≠ 0) (heq : c.op *ᵥ simpsState S₁ N = α • simpsState S₂ N) :
    groupCohomology.H2π (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2 × ZMod 2)) ℂˣ)
        (groupCohomology.cocyclesOfIsMulCocycle₂
          (ScalarCocycle.isMulCocycle₂_of_projRep ρ₁ hD₁)) =
      groupCohomology.H2π (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2 × ZMod 2)) ℂˣ)
        (groupCohomology.cocyclesOfIsMulCocycle₂
          (ScalarCocycle.isMulCocycle₂_of_projRep ρ₂ hD₂)) := by
  have hTr : T * r ≤ (2 * T + 2) * r := Nat.mul_le_mul_right r (by omega)
  let W := (2 * T + 2) * r + ℓ₁ + 2
  obtain ⟨O_L, O_R, hOL, hOR, hch, hact⟩ :=
    exists_charged_truncZ_endpoints_of_uniformBoundarySpanning (N := N) (L := W + 1)
      (R := 3 * W + 4 + ℓ₂) hD₁ (by omega) (by omega) (by omega) hS₁ hspan₁
  have hcp_eq := commPhase_eq_of_circuit (w := ℓ₁ + 2) hΓ hN (by omega) (by omega) hS₂ hspan₂
    c hcT hsym hα heq
    (supportedOperators_mono (ringArc_subset_graphNeighborhood_singleton
      (by omega : W + 1 < N) (by omega : W + 1 ≤ W + 1 - ℓ₁ - 1 + (ℓ₁ + 2)) (by omega)) hOL)
    (supportedOperators_mono (ringArc_subset_graphNeighborhood_singleton
      (by omega : 3 * W + 4 + ℓ₂ < N) (by omega : 3 * W + 4 + ℓ₂ ≤ 3 * W + 4 + ℓ₂ + 1 + (ℓ₁ + 2))
      (by omega)) hOR) hch hact
  exact (MPSTensor.MPOSymmetry.H2π_eq_iff_commPhase_klein_eq
    (ScalarCocycle.isMulCocycle₂_of_projRep ρ₁ hD₁)
    (ScalarCocycle.isMulCocycle₂_of_projRep ρ₂ hD₂)).mpr (Units.ext hcp_eq)

/-- **Obstruction to preparing a nontrivial-class SIMPS from any `∏ Z`-invariant product state via
a locally symmetric bounded-range FDLU.**
For any nonzero product state `φ σ = ∏ k, v k (σ k)` fixed by `∏ Z`, no locally
`combinedFamily`-symmetric unitary circuit `c` of depth at most `T` on a range-`r` ring geometry
transforms `φ` into a nonzero scalar multiple of a uniformly boundary-spanning SIMPS with
nontrivial `H²(ℤ₂ × ℤ₂, ℂˣ)` class at ring size `N ≥ 4 * ((2 * T + 2) * r + 1) + 2 * ℓ + 6`.
Source: `arXiv:2404.15883`, Sections 3.4 and 3.4.4. -/
theorem not_locallySymmetricCircuit_from_zInvariantProduct_of_H2π_ne_zero
    {D N r T ℓ : ℕ} [NeZero N] (hD : 0 < D)
    {Γ : Geometry (Fin N)} [Finite Γ.Cell] (hΓ : IsBoundedRangeGeometry Γ r)
    (hN : 4 * ((2 * T + 2) * r + 1) + 2 * ℓ + 6 ≤ N)
    {S : Fin 2 → Fin 2 → Matrix (Fin D) (Fin D) ℂ} {P : Fin 2 → Matrix (Fin D) (Fin D) ℂ}
    {ω : ScalarCocycle (Multiplicative (ZMod 2 × ZMod 2))}
    {ρ : ProjectiveRepresentation (D := D) ω}
    (hS : IsSplitIndexSymmetric S ρ) (hspan : IsUniformBoundarySpanning S P ℓ)
    (hclass : groupCohomology.H2π (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2 × ZMod 2)) ℂˣ)
      (groupCohomology.cocyclesOfIsMulCocycle₂ (ScalarCocycle.isMulCocycle₂_of_projRep ρ hD)) ≠ 0)
    (v : Fin N → Fin 2 → ℂ)
    (hφ_ne : (fun σ : Fin N → Fin 2 ↦ ∏ k, v k (σ k)) ≠ 0)
    (hφ_Z : mpo (combinedFamily.tensor zmod2SqGenZ) N *ᵥ
        (fun σ : Fin N → Fin 2 ↦ ∏ k, v k (σ k)) =
      fun σ : Fin N → Fin 2 ↦ ∏ k, v k (σ k))
    (c : UnitaryCircuit Γ (fun _ : Fin N ↦ Fin 2)) (hcT : c.depth ≤ T)
    (hsym : IsLocallySymmetricCircuit (fun g ↦ mpo (combinedFamily.tensor g) N) c)
    {α : ℂ} (hα : α ≠ 0)
    (heq : c.op *ᵥ (fun σ : Fin N → Fin 2 ↦ ∏ k, v k (σ k)) = α • simpsState S N) :
    False := by
  let φ : (Fin N → Fin 2) → ℂ := fun σ ↦ ∏ k, v k (σ k)
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀, φ σ₀ ≠ 0 := by
    by_contra h; push Not at h; exact hφ_ne (funext h)
  have hv_ne (k : Fin N) : v k (σ₀ k) ≠ 0 :=
    fun h0 ↦ hσ₀ (Finset.prod_eq_zero (Finset.mem_univ k) h0)
  have hZ_one (σ : Fin N → Fin 2) (hσ : φ σ ≠ 0) : (∏ k, zSign (σ k)) = 1 := by
    have hpt := congrFun hφ_Z σ
    rw [← truncZOp_univ, truncZOp, Matrix.mulVec_diagonal] at hpt
    exact mul_right_cancel₀ hσ (by simpa only [one_mul] using hpt)
  have hsingle (k : Fin N) (a : Fin 2) (ha : a ≠ σ₀ k) : v k a = 0 := by
    by_contra hva
    let σ₁ : Fin N → Fin 2 := Function.update σ₀ k a
    have hσ₁ : φ σ₁ ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
      by_cases hjk : j = k
      · subst hjk; simp [σ₁, hva]
      · simp [σ₁, hjk, hv_ne j]
    have hZ0 := hZ_one σ₀ hσ₀
    have hZ1 := hZ_one σ₁ hσ₁
    have hflip : zSign a = -zSign (σ₀ k) := by
      generalize hb : σ₀ k = b at ha ⊢
      fin_cases a <;> fin_cases b <;> simp [zSign] at ha ⊢
    have hratio : (∏ j : Fin N, zSign (σ₁ j)) = -(∏ j : Fin N, zSign (σ₀ j)) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      have hrest : (∏ j ∈ Finset.univ.erase k, zSign (σ₁ j)) =
          ∏ j ∈ Finset.univ.erase k, zSign (σ₀ j) :=
        Finset.prod_congr rfl fun j hj ↦ by simp [σ₁, Finset.ne_of_mem_erase hj]
      rw [hrest]; simp [σ₁, hflip]
    rw [hZ0, hZ1] at hratio
    norm_num at hratio
  have hTr : T * r ≤ (2 * T + 2) * r := Nat.mul_le_mul_right r (by omega)
  let W := (2 * T + 2) * r + 1
  let I := ringArc N (W + 1) (3 * W + 4 + ℓ)
  let cI : ℂ := ∏ k ∈ I, zSign (σ₀ k)
  have htrunc_φ : truncZOp N I *ᵥ φ = cI • φ := by
    ext σ
    rw [truncZOp, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hσ : σ = σ₀
    · subst hσ; rfl
    · obtain ⟨k, hk⟩ := Function.ne_iff.mp hσ
      have hφ0 : φ σ = 0 := Finset.prod_eq_zero (Finset.mem_univ k) (hsingle k (σ k) hk)
      rw [hφ0, mul_zero, mul_zero]
  have hcp : (1 : ℂ) = _ := commPhase_eq_of_circuit (w := 0) (A_L := cI • 1) (A_R := 1) hΓ hN
    (by omega) (by omega) hS hspan c hcT hsym hα heq
    (Subalgebra.smul_mem _ (one_mem _) cI) (one_mem _) (by simp)
    (by rw [Matrix.mul_one, Matrix.smul_mulVec, Matrix.one_mulVec]; exact htrunc_φ.symm)
  have hω := ScalarCocycle.isMulCocycle₂_of_projRep ρ hD
  exact hclass ((H2π_eq_zero_iff_isMulCoboundary₂ hω).mpr
    (MPSTensor.MPOSymmetry.isMulCoboundary₂_klein_of_commPhase_eq_one hω (Units.ext hcp.symm)))

/-- **Reverse obstruction (disentangling a nontrivial-class SIMPS).**
No locally `combinedFamily`-symmetric bounded-range unitary circuit transforms a nontrivial-class
uniformly boundary-spanning SIMPS into a nonzero scalar multiple of any nonzero `∏ Z`-invariant
product state at ring size `N ≥ 4 * ((2 * T + 2) * r + 1) + 2 * ℓ + 6`.
Source: `arXiv:2404.15883`, Sections 3.4 and 3.4.4. -/
theorem not_locallySymmetricCircuit_to_zInvariantProduct_of_H2π_ne_zero
    {D N r T ℓ : ℕ} [NeZero N] (hD : 0 < D)
    {Γ : Geometry (Fin N)} [Finite Γ.Cell] (hΓ : IsBoundedRangeGeometry Γ r)
    (hN : 4 * ((2 * T + 2) * r + 1) + 2 * ℓ + 6 ≤ N)
    {S : Fin 2 → Fin 2 → Matrix (Fin D) (Fin D) ℂ} {P : Fin 2 → Matrix (Fin D) (Fin D) ℂ}
    {ω : ScalarCocycle (Multiplicative (ZMod 2 × ZMod 2))}
    {ρ : ProjectiveRepresentation (D := D) ω}
    (hS : IsSplitIndexSymmetric S ρ) (hspan : IsUniformBoundarySpanning S P ℓ)
    (hclass : groupCohomology.H2π (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2 × ZMod 2)) ℂˣ)
      (groupCohomology.cocyclesOfIsMulCocycle₂ (ScalarCocycle.isMulCocycle₂_of_projRep ρ hD)) ≠ 0)
    (v : Fin N → Fin 2 → ℂ)
    (hφ_ne : (fun σ : Fin N → Fin 2 ↦ ∏ k, v k (σ k)) ≠ 0)
    (hφ_Z : mpo (combinedFamily.tensor zmod2SqGenZ) N *ᵥ
        (fun σ : Fin N → Fin 2 ↦ ∏ k, v k (σ k)) =
      fun σ : Fin N → Fin 2 ↦ ∏ k, v k (σ k))
    (c : UnitaryCircuit Γ (fun _ : Fin N ↦ Fin 2)) (hcT : c.depth ≤ T)
    (hsym : IsLocallySymmetricCircuit (fun g ↦ mpo (combinedFamily.tensor g) N) c)
    {α : ℂ} (hα : α ≠ 0)
    (heq : c.op *ᵥ simpsState S N = α • (fun σ : Fin N → Fin 2 ↦ ∏ k, v k (σ k))) :
    False := by
  have heq' : c.adjoint.op *ᵥ (fun σ : Fin N → Fin 2 ↦ ∏ k, v k (σ k)) =
      α⁻¹ • simpsState S N := by
    rw [c.op_adjoint]
    calc c.opᴴ *ᵥ (fun σ ↦ ∏ k, v k (σ k))
        = c.opᴴ *ᵥ (α⁻¹ • (α • fun σ ↦ ∏ k, v k (σ k))) := by
            rw [smul_smul, inv_mul_cancel₀ hα, one_smul]
      _ = α⁻¹ • (c.opᴴ *ᵥ (c.op *ᵥ simpsState S N)) := by rw [← heq, Matrix.mulVec_smul]
      _ = α⁻¹ • simpsState S N := by
            rw [Matrix.mulVec_mulVec, c.conjTranspose_op_mul_op, Matrix.one_mulVec]
  exact not_locallySymmetricCircuit_from_zInvariantProduct_of_H2π_ne_zero hD hΓ hN hS hspan
    hclass v hφ_ne hφ_Z c.adjoint (c.depth_adjoint.trans_le hcT)
    (hsym.adjoint mpo_combinedFamily_conjTranspose) (inv_ne_zero hα) heq'

end ControlledZGauging
