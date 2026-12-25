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
nontrivial-class pinned-zero-spanning SIMPS (in either direction) at sufficiently large ring size.

Source context: Stephen (`arXiv:2404.15883`, Sections 3.4 and 3.4.4) and Franco-Rubio
(`arXiv:2502.20257`, line 3970).

## Main results

* `ControlledZGauging.H2π_eq_of_locallySymmetricCircuit_simps`: locally `combinedFamily`-symmetric
  bounded-range FDLU invariance of the split-index `H²(ℤ₂ × ℤ₂, ℂˣ)` class.
* `ControlledZGauging.not_locallySymmetricCircuit_from_zInvariantProduct_of_H2π_ne_zero`: no
  locally symmetric bounded-range FDLU transforms any nonzero `∏ Z`-invariant product state into a
  nontrivial-class pinned-zero-spanning SIMPS at sufficiently large `N`.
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

/-- **Locally symmetric FDLU invariance of split-index `H²(ℤ₂ × ℤ₂, ℂˣ)`.**
If a locally `combinedFamily`-symmetric unitary circuit `c` of depth at most `T` on a range-`r`
ring geometry transforms a uniformly boundary-spanning SIMPS `S₁` (length `ℓ₁`, class `ω₁`) into a
nonzero scalar multiple of a pinned-zero-spanning SIMPS `S₂` (length `ℓ₂`, class `ω₂`) at ring
size `N ≥ 4 * ((2 * T + 2) * r + ℓ₁ + 2) + 2 * ℓ₂ + 6`, then `ω₁` and `ω₂` represent the same
class in Mathlib's `H²(ℤ₂ × ℤ₂, ℂˣ)`.
Source: `arXiv:2404.15883`, Sections 3.4 and 3.4.4. -/
theorem H2π_eq_of_locallySymmetricCircuit_simps {D₁ D₂ N r T ℓ₁ ℓ₂ : ℕ} [NeZero N]
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    {Γ : Geometry (Fin N)} [Finite Γ.Cell] (hΓ : IsBoundedRangeGeometry Γ r)
    (hN : 4 * ((2 * T + 2) * r + ℓ₁ + 2) + 2 * ℓ₂ + 6 ≤ N)
    {S₁ : Fin 2 → Fin 2 → Matrix (Fin D₁) (Fin D₁) ℂ}
    {S₂ : Fin 2 → Fin 2 → Matrix (Fin D₂) (Fin D₂) ℂ}
    {ω₁ ω₂ : ScalarCocycle (Multiplicative (ZMod 2 × ZMod 2))}
    {ρ₁ : ProjectiveRepresentation (D := D₁) ω₁}
    {ρ₂ : ProjectiveRepresentation (D := D₂) ω₂}
    (hS₁ : IsSplitIndexSymmetric S₁ ρ₁) (hS₂ : IsSplitIndexSymmetric S₂ ρ₂)
    (hspan₁ : IsUniformBoundarySpanning S₁ ℓ₁) (hspan₂ : IsPinnedZeroSpanning S₂ ℓ₂)
    (c : UnitaryCircuit Γ (fun _ : Fin N ↦ Fin 2)) (hcT : c.depth ≤ T)
    (hsym : IsLocallySymmetricCircuit (fun g ↦ mpo (combinedFamily.tensor g) N) c)
    {α : ℂ} (hα : α ≠ 0) (heq : c.op *ᵥ simpsState S₁ N = α • simpsState S₂ N) :
    groupCohomology.H2π (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2 × ZMod 2)) ℂˣ)
        (groupCohomology.cocyclesOfIsMulCocycle₂
          (ScalarCocycle.isMulCocycle₂_of_projRep ρ₁ hD₁)) =
      groupCohomology.H2π (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2 × ZMod 2)) ℂˣ)
        (groupCohomology.cocyclesOfIsMulCocycle₂
          (ScalarCocycle.isMulCocycle₂_of_projRep ρ₂ hD₂)) := by
  let _ : Fintype Γ.Cell := Fintype.ofFinite Γ.Cell
  have hr : r ≤ (2 * T + 2) * r := Nat.le_mul_of_pos_left r (by omega)
  have hTr : T * r ≤ (2 * T + 2) * r := Nat.mul_le_mul_right r (by omega)
  let W := (2 * T + 2) * r + ℓ₁ + 2
  let L := W + 1
  let R := 3 * W + 4 + ℓ₂
  have hL_ge : ℓ₁ + 1 ≤ L := by omega
  have hLR : L ≤ R := by omega
  have hR_lt : R + ℓ₁ + 2 < N := by omega
  have hC_L_sub : graphNeighborhood (cycleGraph N) {⟨L, by omega⟩} W ⊆ ringArc N 1 (2 * W + 1) := by
    simpa only [show L - W = 1 by omega, show L + W = 2 * W + 1 by omega] using
      graphNeighborhood_singleton_subset_ringArc (N := N) (x := L) (W := W) (by omega) (by omega)
  have hC_R_sub : graphNeighborhood (cycleGraph N) {⟨R, by omega⟩} W ⊆
      ringArc N (2 * W + 4 + ℓ₂) (4 * W + 4 + ℓ₂) := by
    simpa only [show R - W = 2 * W + 4 + ℓ₂ by omega, show R + W = 4 * W + 4 + ℓ₂ by omega] using
      graphNeighborhood_singleton_subset_ringArc (N := N) (x := R) (W := W) (by omega) (by omega)
  have hdisj_arcs : Disjoint (ringArc N 1 (2 * W + 1))
      (ringArc N (2 * W + 4 + ℓ₂) (4 * W + 4 + ℓ₂)) :=
    Finset.disjoint_left.mpr fun k h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hsep : Disjoint (graphNeighborhood (cycleGraph N) {⟨L, by omega⟩} ((2 * T + 2) * r))
      (graphNeighborhood (cycleGraph N) {⟨R, by omega⟩} ((2 * T + 2) * r)) :=
    hdisj_arcs.mono
      ((graphNeighborhood_mono _ _ (by omega)).trans hC_L_sub)
      ((graphNeighborhood_mono _ _ (by omega)).trans hC_R_sub)
  obtain ⟨M_L, M_R, _, _, hML_s, hMR_s, hML_sym, _, hM_eq⟩ :=
    exists_boundaryOperators_truncZ_mul_op hΓ hLR (hr.trans (by omega)) (by omega) hsep c hcT hsym
  obtain ⟨O_L, O_R, hOL_s, hOR_s, hOL_ch, hO_act⟩ :=
    exists_charged_truncZ_endpoints_of_uniformBoundarySpanning hD₁ hL_ge hLR hR_lt hS₁ hspan₁
  have hOL_ball : O_L ∈ supportedOperators (fun _ : Fin N ↦ Fin 2)
      (graphNeighborhood (cycleGraph N) {⟨L, by omega⟩} (ℓ₁ + 1)) := by
    refine supportedOperators_mono (fun k hk ↦ ?_) hOL_s
    have hk' := (Finset.mem_filter.mp hk).2
    refine mem_graphNeighborhood_cycleGraph.mpr
      ⟨⟨L, by omega⟩, Finset.mem_singleton_self _, -((L - k.val : ℕ) : ℤ),
        abs_le.mpr ⟨by omega, by omega⟩, Fin.ext ?_⟩
    rw [Int.cast_neg, Int.cast_natCast]
    by_cases hd0 : L - k.val = 0
    · simp [hd0]; omega
    · have hd_val : (((L - k.val : ℕ) : Fin N)).val = L - k.val := by
        rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have hd_ne : ((L - k.val : ℕ) : Fin N) ≠ 0 := fun h ↦
        hd0 (by simpa [hd_val] using congrArg Fin.val h)
      rw [Fin.val_add, Fin.val_neg, hd_val]
      simp only [hd_ne, ↓reduceIte]
      change k.val = (L + (N - (L - k.val))) % N
      rw [show L + (N - (L - k.val)) = N + k.val by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt k.isLt]
  have hOR_ball : O_R ∈ supportedOperators (fun _ : Fin N ↦ Fin 2)
      (graphNeighborhood (cycleGraph N) {⟨R, by omega⟩} (ℓ₁ + 2)) := by
    refine supportedOperators_mono (fun k hk ↦ ?_) hOR_s
    have hk' := (Finset.mem_filter.mp hk).2
    refine mem_graphNeighborhood_cycleGraph.mpr
      ⟨⟨R, by omega⟩, Finset.mem_singleton_self _, ((k.val - R : ℕ) : ℤ),
        abs_le.mpr ⟨by omega, by omega⟩, Fin.ext ?_⟩
    rw [Int.cast_natCast, Fin.val_add, Fin.val_natCast,
      Nat.mod_eq_of_lt (show k.val - R < N by omega)]
    change k.val = (R + (k.val - R)) % N
    rw [show R + (k.val - R) = k.val by omega, Nat.mod_eq_of_lt k.isLt]
  let O'_L := c.op * O_L * c.opᴴ
  let O'_R := c.op * O_R * c.opᴴ
  have hO'L_s : O'_L ∈ supportedOperators (fun _ : Fin N ↦ Fin 2) (ringArc N 1 (2 * W + 1)) := by
    have h1 := c.adjoint.conjTranspose_mul_mul_mem_supportedOperators hΓ.cost_pos
      (c.depth_adjoint.trans_le hcT) hOL_ball
    rw [c.op_adjoint, Matrix.conjTranspose_conjTranspose] at h1
    exact supportedOperators_mono
      ((((hΓ.iterate_neighbourhood_subset _ T).trans
        graphNeighborhood_graphNeighborhood_subset).trans
        (graphNeighborhood_mono _ _ (by omega))).trans hC_L_sub) h1
  have hO'R_s : O'_R ∈ supportedOperators (fun _ : Fin N ↦ Fin 2)
      (ringArc N (2 * W + 4 + ℓ₂) (4 * W + 4 + ℓ₂)) := by
    have h1 := c.adjoint.conjTranspose_mul_mul_mem_supportedOperators hΓ.cost_pos
      (c.depth_adjoint.trans_le hcT) hOR_ball
    rw [c.op_adjoint, Matrix.conjTranspose_conjTranspose] at h1
    exact supportedOperators_mono
      ((((hΓ.iterate_neighbourhood_subset _ T).trans
        graphNeighborhood_graphNeighborhood_subset).trans
        (graphNeighborhood_mono _ _ (by omega))).trans hC_R_sub) h1
  have hML_s' : M_L ∈ supportedOperators (fun _ : Fin N ↦ Fin 2) (ringArc N 1 (2 * W + 1)) :=
    supportedOperators_mono ((graphNeighborhood_mono _ _ (by omega)).trans hC_L_sub) hML_s
  have hMR_s' : M_R ∈ supportedOperators (fun _ : Fin N ↦ Fin 2)
      (ringArc N (2 * W + 4 + ℓ₂) (4 * W + 4 + ℓ₂)) :=
    supportedOperators_mono ((graphNeighborhood_mono _ _ (by omega)).trans hC_R_sub) hMR_s
  have hcomm_MR_O'L : Commute M_R O'_L :=
    commute_of_mem_supportedOperators_of_disjoint hMR_s' hO'L_s hdisj_arcs.symm
  let U2 := mpo (combinedFamily.tensor zmod2SqGenCZ) N
  have hc_U2 : Commute c.op U2 := hsym.commute_op zmod2SqGenCZ
  have hcH_U2 : Commute c.opᴴ U2 :=
    commute_conjTranspose_of_selfAdj hc_U2 (mpo_combinedFamily_conjTranspose zmod2SqGenCZ)
  have hO'L_ch : U2 * O'_L =
      (ScalarCocycle.commPhase ω₁ zmod2SqGenZ zmod2SqGenCZ : ℂ) • (O'_L * U2) := by
    calc U2 * (c.op * O_L * c.opᴴ)
        = (U2 * c.op) * O_L * c.opᴴ := by simp only [Matrix.mul_assoc]
      _ = (c.op * U2) * O_L * c.opᴴ := by rw [hc_U2.symm.eq]
      _ = c.op * (U2 * O_L) * c.opᴴ := by simp only [Matrix.mul_assoc]
      _ = c.op * ((ScalarCocycle.commPhase ω₁ zmod2SqGenZ zmod2SqGenCZ : ℂ) • (O_L * U2)) *
            c.opᴴ := by rw [hOL_ch]
      _ = (ScalarCocycle.commPhase ω₁ zmod2SqGenZ zmod2SqGenCZ : ℂ) •
            (c.op * O_L * (U2 * c.opᴴ)) := by
            rw [Matrix.mul_smul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]
      _ = (ScalarCocycle.commPhase ω₁ zmod2SqGenZ zmod2SqGenCZ : ℂ) • (O'_L * U2) := by
            rw [hcH_U2.symm.eq]; simp only [O'_L, Matrix.mul_assoc]
  have hMLO'L_ch : U2 * (M_L * O'_L) =
      (ScalarCocycle.commPhase ω₁ zmod2SqGenZ zmod2SqGenCZ : ℂ) • ((M_L * O'_L) * U2) := by
    calc U2 * (M_L * O'_L) = (U2 * M_L) * O'_L := by simp only [Matrix.mul_assoc]
      _ = M_L * (U2 * O'_L) := by rw [(hML_sym zmod2SqGenCZ).symm.eq, Matrix.mul_assoc]
      _ = (ScalarCocycle.commPhase ω₁ zmod2SqGenZ zmod2SqGenCZ : ℂ) • ((M_L * O'_L) * U2) := by
            rw [hO'L_ch, Matrix.mul_smul]; simp only [O'_L, Matrix.mul_assoc]
  have hact_S2 : ((M_L * O'_L) * (M_R * O'_R)) *ᵥ simpsState S₂ N =
      truncZOp N (ringArc N L R) *ᵥ simpsState S₂ N := by
    have hmul_eq : (M_L * O'_L) * (M_R * O'_R) * c.op = M_L * M_R * c.op * (O_L * O_R) := by
      calc (M_L * O'_L) * (M_R * O'_R) * c.op
          = M_L * (O'_L * M_R) * O'_R * c.op := by simp only [Matrix.mul_assoc]
        _ = M_L * (M_R * O'_L) * O'_R * c.op := by rw [hcomm_MR_O'L.symm.eq]
        _ = M_L * M_R * c.op * O_L * (c.opᴴ * c.op) * O_R * (c.opᴴ * c.op) := by
              simp only [O'_L, O'_R, Matrix.mul_assoc]
        _ = M_L * M_R * c.op * (O_L * O_R) := by
              rw [c.conjTranspose_op_mul_op, Matrix.mul_one, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
    have hscaled : α • (((M_L * O'_L) * (M_R * O'_R)) *ᵥ simpsState S₂ N) =
        α • (truncZOp N (ringArc N L R) *ᵥ simpsState S₂ N) := by
      calc α • (((M_L * O'_L) * (M_R * O'_R)) *ᵥ simpsState S₂ N)
          = ((M_L * O'_L) * (M_R * O'_R)) *ᵥ (α • simpsState S₂ N) := by rw [Matrix.mulVec_smul]
        _ = ((M_L * O'_L) * (M_R * O'_R) * c.op) *ᵥ simpsState S₁ N := by
              rw [← heq, Matrix.mulVec_mulVec]
        _ = (M_L * M_R * c.op * (O_L * O_R)) *ᵥ simpsState S₁ N := by rw [hmul_eq]
        _ = (M_L * M_R * c.op) *ᵥ ((O_L * O_R) *ᵥ simpsState S₁ N) := by rw [Matrix.mulVec_mulVec]
        _ = (M_L * M_R * c.op) *ᵥ (truncZOp N (ringArc N L R) *ᵥ simpsState S₁ N) := by rw [hO_act]
        _ = (M_L * M_R * c.op * truncZOp N (ringArc N L R)) *ᵥ simpsState S₁ N := by
              rw [Matrix.mulVec_mulVec]
        _ = (truncZOp N (ringArc N L R) * c.op) *ᵥ simpsState S₁ N := by rw [← hM_eq]
        _ = truncZOp N (ringArc N L R) *ᵥ (α • simpsState S₂ N) := by
              rw [← Matrix.mulVec_mulVec, heq]
        _ = α • (truncZOp N (ringArc N L R) *ᵥ simpsState S₂ N) := Matrix.mulVec_smul _ _ _
    exact smul_right_injective _ hα hscaled
  have hcp_eq := commPhase_eq_of_truncZ_endpoint_action hD₂ hN hS₂ hspan₂
    (mul_mem hML_s' hO'L_s) (mul_mem hMR_s' hO'R_s) hMLO'L_ch hact_S2
  exact (MPSTensor.MPOSymmetry.H2π_eq_iff_commPhase_klein_eq
    (ScalarCocycle.isMulCocycle₂_of_projRep ρ₁ hD₁)
    (ScalarCocycle.isMulCocycle₂_of_projRep ρ₂ hD₂)).mpr (Units.ext hcp_eq)

/-- **Obstruction to preparing a nontrivial-class SIMPS from any `∏ Z`-invariant product state via
a locally symmetric bounded-range FDLU.**
For any nonzero product state `φ σ = ∏ k, v k (σ k)` fixed by `∏ Z`, no locally
`combinedFamily`-symmetric unitary circuit `c` of depth at most `T` on a range-`r` ring geometry
transforms `φ` into a nonzero scalar multiple of a pinned-zero-spanning SIMPS with nontrivial
`H²(ℤ₂ × ℤ₂, ℂˣ)` class at ring size `N ≥ 4 * ((2 * T + 2) * r + 1) + 2 * ℓ + 6`.
Source: `arXiv:2404.15883`, Sections 3.4 and 3.4.4. -/
theorem not_locallySymmetricCircuit_from_zInvariantProduct_of_H2π_ne_zero
    {D N r T ℓ : ℕ} [NeZero N] (hD : 0 < D)
    {Γ : Geometry (Fin N)} [Finite Γ.Cell] (hΓ : IsBoundedRangeGeometry Γ r)
    (hN : 4 * ((2 * T + 2) * r + 1) + 2 * ℓ + 6 ≤ N)
    {S : Fin 2 → Fin 2 → Matrix (Fin D) (Fin D) ℂ}
    {ω : ScalarCocycle (Multiplicative (ZMod 2 × ZMod 2))}
    {ρ : ProjectiveRepresentation (D := D) ω}
    (hS : IsSplitIndexSymmetric S ρ) (hspan : IsPinnedZeroSpanning S ℓ)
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
  have hr : r ≤ (2 * T + 2) * r := Nat.le_mul_of_pos_left r (by omega)
  let W := (2 * T + 2) * r + 1
  let L := W + 1
  let R := 3 * W + 4 + ℓ
  let I := ringArc N L R
  let cI : ℂ := ∏ k ∈ I, zSign (σ₀ k)
  have htrunc_φ : truncZOp N I *ᵥ φ = cI • φ := by
    ext σ
    rw [truncZOp, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hσ : σ = σ₀
    · subst hσ; rfl
    · obtain ⟨k, hk⟩ := Function.ne_iff.mp hσ
      have hφ0 : φ σ = 0 := Finset.prod_eq_zero (Finset.mem_univ k) (hsingle k (σ k) hk)
      rw [hφ0, mul_zero, mul_zero]
  have hC_L_sub : graphNeighborhood (cycleGraph N) {⟨L, by omega⟩} W ⊆ ringArc N 1 (2 * W + 1) := by
    simpa only [show L - W = 1 by omega, show L + W = 2 * W + 1 by omega] using
      graphNeighborhood_singleton_subset_ringArc (N := N) (x := L) (W := W) (by omega) (by omega)
  have hC_R_sub : graphNeighborhood (cycleGraph N) {⟨R, by omega⟩} W ⊆
      ringArc N (2 * W + 4 + ℓ) (4 * W + 4 + ℓ) := by
    simpa only [show R - W = 2 * W + 4 + ℓ by omega, show R + W = 4 * W + 4 + ℓ by omega] using
      graphNeighborhood_singleton_subset_ringArc (N := N) (x := R) (W := W) (by omega) (by omega)
  have hdisj_arcs : Disjoint (ringArc N 1 (2 * W + 1))
      (ringArc N (2 * W + 4 + ℓ) (4 * W + 4 + ℓ)) :=
    Finset.disjoint_left.mpr fun k h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hsep : Disjoint (graphNeighborhood (cycleGraph N) {⟨L, by omega⟩} ((2 * T + 2) * r))
      (graphNeighborhood (cycleGraph N) {⟨R, by omega⟩} ((2 * T + 2) * r)) :=
    hdisj_arcs.mono
      ((graphNeighborhood_mono _ _ (by omega)).trans hC_L_sub)
      ((graphNeighborhood_mono _ _ (by omega)).trans hC_R_sub)
  obtain ⟨M_L, M_R, _, _, hML_s, hMR_s, hML_sym, _, hM_eq⟩ :=
    exists_boundaryOperators_truncZ_mul_op hΓ (by omega : L ≤ R)
      (hr.trans (by omega)) (by omega) hsep c hcT hsym
  have hML_s' : cI • M_L ∈ supportedOperators (fun _ : Fin N ↦ Fin 2) (ringArc N 1 (2 * W + 1)) :=
    Subalgebra.smul_mem _ (supportedOperators_mono ((graphNeighborhood_mono _ _ (by omega)).trans
      hC_L_sub) hML_s) cI
  have hMR_s' : M_R ∈ supportedOperators (fun _ : Fin N ↦ Fin 2)
      (ringArc N (2 * W + 4 + ℓ) (4 * W + 4 + ℓ)) :=
    supportedOperators_mono ((graphNeighborhood_mono _ _ (by omega)).trans hC_R_sub) hMR_s
  have hch : mpo (combinedFamily.tensor zmod2SqGenCZ) N * (cI • M_L) =
      (1 : ℂ) • ((cI • M_L) * mpo (combinedFamily.tensor zmod2SqGenCZ) N) := by
    rw [one_smul, Matrix.mul_smul, Matrix.smul_mul, (hML_sym zmod2SqGenCZ).symm.eq]
  have hact_S : ((cI • M_L) * M_R) *ᵥ simpsState S N = truncZOp N I *ᵥ simpsState S N := by
    have hscaled : α • (((cI • M_L) * M_R) *ᵥ simpsState S N) =
        α • (truncZOp N I *ᵥ simpsState S N) := by
      calc α • (((cI • M_L) * M_R) *ᵥ simpsState S N)
          = ((cI • M_L) * M_R) *ᵥ (α • simpsState S N) := by rw [Matrix.mulVec_smul]
        _ = (cI • (M_L * M_R) * c.op) *ᵥ φ := by
              rw [← heq, Matrix.smul_mul, Matrix.mulVec_mulVec]
        _ = (M_L * M_R * c.op) *ᵥ (cI • φ) := by
              rw [Matrix.smul_mul, Matrix.smul_mulVec, Matrix.mulVec_smul]
        _ = (M_L * M_R * c.op) *ᵥ (truncZOp N I *ᵥ φ) := by rw [← htrunc_φ]
        _ = (M_L * M_R * c.op * truncZOp N I) *ᵥ φ := by rw [Matrix.mulVec_mulVec]
        _ = (truncZOp N I * c.op) *ᵥ φ := by rw [← hM_eq]
        _ = truncZOp N I *ᵥ (α • simpsState S N) := by rw [← Matrix.mulVec_mulVec, heq]
        _ = α • (truncZOp N I *ᵥ simpsState S N) := Matrix.mulVec_smul _ _ _
    exact smul_right_injective _ hα hscaled
  have hcp := commPhase_eq_of_truncZ_endpoint_action hD hN hS hspan hML_s' hMR_s'
    hch hact_S
  have hω := ScalarCocycle.isMulCocycle₂_of_projRep ρ hD
  exact hclass ((H2π_eq_zero_iff_isMulCoboundary₂ hω).mpr
    (MPSTensor.MPOSymmetry.isMulCoboundary₂_klein_of_commPhase_eq_one hω (Units.ext hcp.symm)))

/-- **Reverse obstruction (disentangling a nontrivial-class SIMPS).**
No locally `combinedFamily`-symmetric bounded-range unitary circuit transforms a nontrivial-class
pinned-zero-spanning SIMPS into a nonzero scalar multiple of any nonzero `∏ Z`-invariant product
state at ring size `N ≥ 4 * ((2 * T + 2) * r + 1) + 2 * ℓ + 6`.
Source: `arXiv:2404.15883`, Sections 3.4 and 3.4.4. -/
theorem not_locallySymmetricCircuit_to_zInvariantProduct_of_H2π_ne_zero
    {D N r T ℓ : ℕ} [NeZero N] (hD : 0 < D)
    {Γ : Geometry (Fin N)} [Finite Γ.Cell] (hΓ : IsBoundedRangeGeometry Γ r)
    (hN : 4 * ((2 * T + 2) * r + 1) + 2 * ℓ + 6 ≤ N)
    {S : Fin 2 → Fin 2 → Matrix (Fin D) (Fin D) ℂ}
    {ω : ScalarCocycle (Multiplicative (ZMod 2 × ZMod 2))}
    {ρ : ProjectiveRepresentation (D := D) ω}
    (hS : IsSplitIndexSymmetric S ρ) (hspan : IsPinnedZeroSpanning S ℓ)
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
