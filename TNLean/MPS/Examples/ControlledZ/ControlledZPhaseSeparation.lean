/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Examples.ControlledZ.ControlledZPathObstruction
import TNLean.MPS.Examples.ControlledZ.ControlledZSimpsInvariance

/-!
# Controlled-Z / SIMPS circuit obstructions and phase separation

This module specializes the split-index cohomology invariance of
`ControlledZSimpsInvariance` to the controlled-Z / cluster MPS representative
`ControlledZGauging.stateTensor` (with split-index tensor `ControlledZGauging.simpsTensor`) and
packages it alongside the fixed-bond continuous symmetric MPS path obstructions of
`ControlledZPathObstruction`.

Source context: Stephen (`arXiv:2404.15883`, Sections 3.4 and 3.4.4) and Franco-Rubio
(`arXiv:2502.20257`, lines 3970–4001).

**Scope restriction (arbitrary gapped paths):** the circuit obstructions proved here apply to
locally `combinedFamily`-symmetric bounded-range finite-depth unitary circuits, and the path
obstructions in `ControlledZPathObstruction` apply to fixed-bond continuous paths with continuous
left action caps. Unrestricted arbitrary-varying-bond gapped Hamiltonian paths remain open as
documented in `docs/paper-gaps/fbc25_controlled_z_split_index_class_scope.tex`.

## Main results

* `ControlledZGauging.simpsTensor_isPinnedZeroSpanning`,
  `ControlledZGauging.simpsTensor_isUniformBoundarySpanning`: spanning witnesses for `simpsTensor`
  at lengths `4` and `6`.
* `ControlledZGauging.simpsState_simpsTensor_eq_mpv_stateTensor`,
  `ControlledZGauging.mpv_zeroState_eq_prod`: identification of `simpsState simpsTensor` and
  `mpv zeroState`.
* `ControlledZGauging.not_locallySymmetricCircuit_zeroState_to_stateTensor`,
  `ControlledZGauging.not_locallySymmetricCircuit_stateTensor_to_zeroState`,
  `ControlledZGauging.not_locallySymmetricCircuit_product_to_stateTensor`,
  `ControlledZGauging.not_locallySymmetricRingCircuit_zeroState_to_stateTensor`,
  `ControlledZGauging.not_locallySymmetricCircuit_simps_to_stateTensor_of_H2π_eq_zero`:
  locally symmetric FDLU phase-separation theorems separating `stateTensor` from `zeroState`,
  arbitrary nonzero `∏ Z`-invariant product states, and arbitrary trivial-class uniformly
  boundary-spanning SIMPS.
* `ControlledZGauging.exists_nonDiagonal_locallySymmetric_fourSite_gate`: non-vacuity witness
  exhibiting an explicit non-diagonal depth-1 locally `combinedFamily`-symmetric unitary circuit
  of range `3`.
-/

noncomputable section

open scoped Matrix BigOperators ScalarCohomology
open Matrix ManyBody MPOTensor MPSTensor MPTensor QuantumCircuit ScalarCohomology SimpleGraph
  Fin.CommRing

namespace ControlledZGauging

/-! ### Spanning witnesses for `simpsTensor` -/

private lemma simpsTensor_00 : simpsTensor 0 0 = 1 := by
  rw [simpsTensor_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma simpsTensor_01 : simpsTensor 0 1 = 1 := by
  rw [simpsTensor_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma simpsTensor_10 : simpsTensor 1 0 = !![(0 : ℂ), 1; 1, 0] := by
  rw [simpsTensor_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [xInt]

private lemma simpsTensor_11 : simpsTensor 1 1 = !![(0 : ℂ), -1; 1, 0] := by
  rw [simpsTensor_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [xInt, zInt]

/-- The controlled-Z split-index tensor `simpsTensor` is pinned-zero spanning at length `4`, with
words `(0,0,0,0), (1,0,0,0), (1,1,0,0), (1,1,0,1)` producing `{1, X, -Z, XZ}`. -/
theorem simpsTensor_isPinnedZeroSpanning : IsPinnedZeroSpanning simpsTensor 4 := by
  refine ⟨by rw [simpsTensor_00]; exact isUnit_one, eq_top_iff.mpr fun M _ ↦ ?_⟩
  let u0 : Fin 4 → Fin 2 := ![0, 0, 0, 0]
  let u1 : Fin 4 → Fin 2 := ![1, 0, 0, 0]
  let u2 : Fin 4 → Fin 2 := ![1, 1, 0, 0]
  let u3 : Fin 4 → Fin 2 := ![1, 1, 0, 1]
  have h0 : simpsWordProd simpsTensor 0 u0 0 = !![(1 : ℂ), 0; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [simpsWordProd, List.ofFn_succ, u0, simpsTensor_00]
  have h1 : simpsWordProd simpsTensor 0 u1 0 = !![(0 : ℂ), 1; 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [simpsWordProd, List.ofFn_succ, u1, simpsTensor_00, simpsTensor_01, simpsTensor_10]
  have h2 : simpsWordProd simpsTensor 0 u2 0 = !![(-1 : ℂ), 0; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [simpsWordProd, List.ofFn_succ, u2, simpsTensor_00, simpsTensor_01, simpsTensor_10,
        simpsTensor_11, Matrix.mul_apply, Fin.sum_univ_two]
  have h3 : simpsWordProd simpsTensor 0 u3 0 = !![(0 : ℂ), -1; 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [simpsWordProd, List.ofFn_succ, u3, simpsTensor_01, simpsTensor_10, simpsTensor_11,
        Matrix.mul_apply, Fin.sum_univ_two]
  have hM : M = ((M 0 0 + M 1 1) / 2) • simpsWordProd simpsTensor 0 u0 0 +
      ((M 0 1 + M 1 0) / 2) • simpsWordProd simpsTensor 0 u1 0 +
      ((M 1 1 - M 0 0) / 2) • simpsWordProd simpsTensor 0 u2 0 +
      ((M 1 0 - M 0 1) / 2) • simpsWordProd simpsTensor 0 u3 0 := by
    rw [h0, h1, h2, h3]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [hM]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
  all_goals exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- The controlled-Z split-index tensor `simpsTensor` is uniformly boundary-spanning at length `6`,
obtained by padding a length-4 pinned-zero word with `0` on both ends. -/
theorem simpsTensor_isUniformBoundarySpanning : IsUniformBoundarySpanning simpsTensor 6 := by
  refine ⟨by rw [simpsTensor_00]; exact isUnit_one, fun a b ↦ eq_top_iff.mpr fun M _ ↦ ?_⟩
  have hinv_a : simpsTensor a 0 * simpsTensor a 0 = 1 := by
    fin_cases a
    · simp [simpsTensor_00]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [simpsTensor_10, Matrix.mul_apply, Fin.sum_univ_two]
  have h0b : simpsTensor 0 b = 1 := by
    fin_cases b
    · exact simpsTensor_00
    · exact simpsTensor_01
  have hpad (u : Fin 4 → Fin 2) :
      simpsWordProd simpsTensor a (![0, u 0, u 1, u 2, u 3, 0] : Fin 6 → Fin 2) b =
      simpsTensor a 0 * simpsWordProd simpsTensor 0 u 0 := by
    have hlhs : simpsWordProd simpsTensor a (![0, u 0, u 1, u 2, u 3, 0] : Fin 6 → Fin 2) b =
        simpsTensor a 0 * (simpsTensor 0 (u 0) * (simpsTensor (u 0) (u 1) *
          (simpsTensor (u 1) (u 2) * (simpsTensor (u 2) (u 3) *
            (simpsTensor (u 3) 0 * simpsTensor 0 b))))) := by
      simp only [simpsWordProd, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
        Matrix.mul_one]
      rfl
    have hrhs : simpsWordProd simpsTensor 0 u 0 =
        simpsTensor 0 (u 0) * (simpsTensor (u 0) (u 1) * (simpsTensor (u 1) (u 2) *
          (simpsTensor (u 2) (u 3) * simpsTensor (u 3) 0))) := by
      simp only [simpsWordProd, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
        Matrix.mul_one]
      rfl
    rw [hlhs, hrhs, h0b, Matrix.mul_one]
  have hmem : simpsTensor a 0 * M ∈
      Submodule.span ℂ (Set.range fun u : Fin 4 → Fin 2 ↦ simpsWordProd simpsTensor 0 u 0) :=
    simpsTensor_isPinnedZeroSpanning.2 ▸ Submodule.mem_top
  have hmul : ∀ Y ∈ Submodule.span ℂ
      (Set.range fun u : Fin 4 → Fin 2 ↦ simpsWordProd simpsTensor 0 u 0),
      simpsTensor a 0 * Y ∈ Submodule.span ℂ
        (Set.range fun w : Fin 6 → Fin 2 ↦ simpsWordProd simpsTensor a w b) := by
    intro Y hY
    induction hY using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨u, rfl⟩ := hz
      exact Submodule.subset_span ⟨![0, u 0, u 1, u 2, u 3, 0], hpad u⟩
    | zero => rw [Matrix.mul_zero]; exact Submodule.zero_mem _
    | add x y _ _ ihx ihy => rw [Matrix.mul_add]; exact Submodule.add_mem _ ihx ihy
    | smul c x _ ihx => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ c ihx
  have hres := hmul _ hmem
  rwa [← Matrix.mul_assoc, hinv_a, Matrix.one_mul] at hres

/-! ### Controlled-Z locally symmetric FDLU circuit obstructions -/

/-- The split-index state of `simpsTensor` equals `mpv stateTensor` on every nonempty ring. -/
theorem simpsState_simpsTensor_eq_mpv_stateTensor (N : ℕ) [NeZero N] :
    simpsState simpsTensor N = mpv stateTensor := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  funext σ
  exact (mpv_stateTensor_eq_trace_simpsTensor σ).symm

/-- The product state `mpv zeroState` as an explicit sitewise product `σ ↦ ∏ k, δ_{σ k, 0}`. -/
theorem mpv_zeroState_eq_prod (N : ℕ) [NeZero N] :
    (mpv zeroState : (Fin N → Fin 2) → ℂ) =
      fun σ ↦ ∏ k : Fin N, (if σ k = 0 then (1 : ℂ) else 0) := by
  funext σ
  rw [mpv_zeroState]
  exact Fintype.prod_equiv (Equiv.addRight (1 : Fin N)) _ _ fun _ ↦ rfl

private theorem mpv_zeroState_ne_zero (N : ℕ) [NeZero N] :
    (mpv zeroState : (Fin N → Fin 2) → ℂ) ≠ 0 := by
  intro h
  have h0 := congrFun h (fun _ ↦ 0)
  rw [mpv_zeroState_eq_prod] at h0
  simp at h0

private theorem mpo_genZ_mulVec_zeroState (N : ℕ) [NeZero N] :
    mpo (combinedFamily.tensor zmod2SqGenZ) N *ᵥ (mpv zeroState : (Fin N → Fin 2) → ℂ) =
      mpv zeroState :=
  fixesMPV_combinedFamily_zeroState zmod2SqGenZ N (Nat.pos_of_neZero N)

/-- **Locally symmetric bounded-range FDLU obstruction (`|0⋯0⟩` to controlled-Z MPS).**
No locally `combinedFamily`-symmetric unitary circuit of depth at most `T` on a range-`r` ring
geometry transforms `|0⋯0⟩` into a nonzero scalar multiple of `mpv stateTensor` for
`N ≥ 4 * ((2 * T + 2) * r + 1) + 14`.
Source: `arXiv:2404.15883`, Sections 3.4 and 3.4.4; `arXiv:2502.20257`, line 3970. -/
theorem not_locallySymmetricCircuit_zeroState_to_stateTensor
    {N r T : ℕ} [NeZero N] {Γ : Geometry (Fin N)} [Finite Γ.Cell]
    (hΓ : IsBoundedRangeGeometry Γ r) (hN : 4 * ((2 * T + 2) * r + 1) + 14 ≤ N)
    (c : UnitaryCircuit Γ (fun _ : Fin N ↦ Fin 2)) (hcT : c.depth ≤ T)
    (hsym : IsLocallySymmetricCircuit (fun g ↦ mpo (combinedFamily.tensor g) N) c)
    {α : ℂ} (hα : α ≠ 0) (heq : c.op *ᵥ mpv zeroState = α • mpv stateTensor) :
    False := by
  rw [mpv_zeroState_eq_prod, ← simpsState_simpsTensor_eq_mpv_stateTensor] at heq
  exact not_locallySymmetricCircuit_from_zInvariantProduct_of_H2π_ne_zero (D := 2) (ℓ := 4)
    (by decide) hΓ (by omega) clusterProjRep_mul_simpsTensor simpsTensor_isPinnedZeroSpanning
    cluster_isNontrivialSPT (fun _ a ↦ if a = 0 then 1 else 0)
    (by rw [← mpv_zeroState_eq_prod]; exact mpv_zeroState_ne_zero N)
    (by rw [← mpv_zeroState_eq_prod]; exact mpo_genZ_mulVec_zeroState N)
    c hcT hsym hα heq

/-- **Reverse FDLU obstruction (controlled-Z MPS to `|0⋯0⟩`).**
No locally `combinedFamily`-symmetric unitary circuit of depth at most `T` on a range-`r` ring
geometry disentangles `mpv stateTensor` into a nonzero scalar multiple of `|0⋯0⟩` for
`N ≥ 4 * ((2 * T + 2) * r + 1) + 14`.
Source: `arXiv:2404.15883`, Sections 3.4 and 3.4.4. -/
theorem not_locallySymmetricCircuit_stateTensor_to_zeroState
    {N r T : ℕ} [NeZero N] {Γ : Geometry (Fin N)} [Finite Γ.Cell]
    (hΓ : IsBoundedRangeGeometry Γ r) (hN : 4 * ((2 * T + 2) * r + 1) + 14 ≤ N)
    (c : UnitaryCircuit Γ (fun _ : Fin N ↦ Fin 2)) (hcT : c.depth ≤ T)
    (hsym : IsLocallySymmetricCircuit (fun g ↦ mpo (combinedFamily.tensor g) N) c)
    {α : ℂ} (hα : α ≠ 0) (heq : c.op *ᵥ mpv stateTensor = α • mpv zeroState) :
    False := by
  rw [mpv_zeroState_eq_prod, ← simpsState_simpsTensor_eq_mpv_stateTensor] at heq
  exact not_locallySymmetricCircuit_to_zInvariantProduct_of_H2π_ne_zero (D := 2) (ℓ := 4)
    (by decide) hΓ (by omega) clusterProjRep_mul_simpsTensor simpsTensor_isPinnedZeroSpanning
    cluster_isNontrivialSPT (fun _ a ↦ if a = 0 then 1 else 0)
    (by rw [← mpv_zeroState_eq_prod]; exact mpv_zeroState_ne_zero N)
    (by rw [← mpv_zeroState_eq_prod]; exact mpo_genZ_mulVec_zeroState N)
    c hcT hsym hα heq

/-- **General `∏ Z`-invariant product state obstruction.**
No locally `combinedFamily`-symmetric bounded-range FDLU prepares `mpv stateTensor` from any
nonzero `∏ Z`-invariant product state for `N ≥ 4 * ((2 * T + 2) * r + 1) + 14`.
Source: `arXiv:2404.15883`, Sections 3.4 and 3.4.4. -/
theorem not_locallySymmetricCircuit_product_to_stateTensor
    {N r T : ℕ} [NeZero N] {Γ : Geometry (Fin N)} [Finite Γ.Cell]
    (hΓ : IsBoundedRangeGeometry Γ r) (hN : 4 * ((2 * T + 2) * r + 1) + 14 ≤ N)
    (v : Fin N → Fin 2 → ℂ)
    (hφ_ne : (fun σ : Fin N → Fin 2 ↦ ∏ k, v k (σ k)) ≠ 0)
    (hφ_Z : mpo (combinedFamily.tensor zmod2SqGenZ) N *ᵥ
        (fun σ : Fin N → Fin 2 ↦ ∏ k, v k (σ k)) =
      fun σ : Fin N → Fin 2 ↦ ∏ k, v k (σ k))
    (c : UnitaryCircuit Γ (fun _ : Fin N ↦ Fin 2)) (hcT : c.depth ≤ T)
    (hsym : IsLocallySymmetricCircuit (fun g ↦ mpo (combinedFamily.tensor g) N) c)
    {α : ℂ} (hα : α ≠ 0)
    (heq : c.op *ᵥ (fun σ : Fin N → Fin 2 ↦ ∏ k, v k (σ k)) = α • mpv stateTensor) :
    False := by
  rw [← simpsState_simpsTensor_eq_mpv_stateTensor] at heq
  exact not_locallySymmetricCircuit_from_zInvariantProduct_of_H2π_ne_zero (D := 2) (ℓ := 4)
    (by decide) hΓ (by omega) clusterProjRep_mul_simpsTensor simpsTensor_isPinnedZeroSpanning
    cluster_isNontrivialSPT v hφ_ne hφ_Z c hcT hsym hα heq

/-- **Nearest-neighbour ring specialization.**
On `QICLean`'s nearest-neighbour ring geometry `QuantumCircuit.Geometry.ring N` (`r = 1`), no
locally `combinedFamily`-symmetric unitary circuit of depth at most `T` prepares
`mpv stateTensor` from `|0⋯0⟩` for `N ≥ 8 * T + 26`. -/
theorem not_locallySymmetricRingCircuit_zeroState_to_stateTensor
    {N T : ℕ} [NeZero N] (hN : 8 * T + 26 ≤ N)
    (c : UnitaryCircuit (Geometry.ring N) (fun _ : Fin N ↦ Fin 2)) (hcT : c.depth ≤ T)
    (hsym : IsLocallySymmetricCircuit (fun g ↦ mpo (combinedFamily.tensor g) N) c)
    {α : ℂ} (hα : α ≠ 0) (heq : c.op *ᵥ mpv zeroState = α • mpv stateTensor) :
    False :=
  not_locallySymmetricCircuit_zeroState_to_stateTensor isBoundedRangeGeometry_ring (by omega) c
    hcT hsym hα heq

/-- **SIMPS phase separation against any trivial-class uniformly boundary-spanning SIMPS.**
No locally `combinedFamily`-symmetric bounded-range FDLU transforms a uniformly boundary-spanning
SIMPS `S₁` of trivial `H²(ℤ₂ × ℤ₂, ℂˣ)` class into a nonzero multiple of `mpv stateTensor` at
ring size `N ≥ 4 * ((2 * T + 2) * r + ℓ₁ + 2) + 14`.
Source: `arXiv:2404.15883`, Sections 3.4 and 3.4.4. -/
theorem not_locallySymmetricCircuit_simps_to_stateTensor_of_H2π_eq_zero
    {D₁ N r T ℓ₁ : ℕ} [NeZero N] (hD₁ : 0 < D₁)
    {Γ : Geometry (Fin N)} [Finite Γ.Cell] (hΓ : IsBoundedRangeGeometry Γ r)
    (hN : 4 * ((2 * T + 2) * r + ℓ₁ + 2) + 14 ≤ N)
    {S₁ : Fin 2 → Fin 2 → Matrix (Fin D₁) (Fin D₁) ℂ}
    {ω₁ : ScalarCocycle (Multiplicative (ZMod 2 × ZMod 2))}
    {ρ₁ : ProjectiveRepresentation (D := D₁) ω₁}
    (hS₁ : IsSplitIndexSymmetric S₁ ρ₁) (hspan₁ : IsUniformBoundarySpanning S₁ ℓ₁)
    (hzero : groupCohomology.H2π (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2 × ZMod 2)) ℂˣ)
      (groupCohomology.cocyclesOfIsMulCocycle₂ (ScalarCocycle.isMulCocycle₂_of_projRep ρ₁ hD₁)) = 0)
    (c : UnitaryCircuit Γ (fun _ : Fin N ↦ Fin 2)) (hcT : c.depth ≤ T)
    (hsym : IsLocallySymmetricCircuit (fun g ↦ mpo (combinedFamily.tensor g) N) c)
    {α : ℂ} (hα : α ≠ 0) (heq : c.op *ᵥ simpsState S₁ N = α • mpv stateTensor) :
    False := by
  rw [← simpsState_simpsTensor_eq_mpv_stateTensor] at heq
  have hEq := H2π_eq_of_locallySymmetricCircuit_simps hD₁ (D₂ := 2) (by decide) hΓ (by omega)
    hS₁ clusterProjRep_mul_simpsTensor hspan₁ simpsTensor_isPinnedZeroSpanning c hcT hsym hα heq
  rw [hzero] at hEq
  exact cluster_isNontrivialSPT hEq.symm

/-! ### Non-vacuity: explicit non-diagonal locally symmetric 4-site gate at range `r = 3` -/

/-- **Non-vacuity of locally `combinedFamily`-symmetric bounded-range circuits.**
On every ring of `N ≥ 4` qubits, there exists a depth-1 unitary circuit on `ringRangeGeometry N 3`
that is locally symmetric under `combinedFamily` (`∏ Z` and `∏ CZ`) and strictly non-diagonal
(swapping `|0,1,0,0⟩ ↔ |0,0,1,0⟩` on sites `{0, 1, 2, 3}`). -/
theorem exists_nonDiagonal_locallySymmetric_fourSite_gate {N : ℕ} [NeZero N] (hN : 4 ≤ N) :
    ∃ c : UnitaryCircuit (ringRangeGeometry N 3) (fun _ : Fin N ↦ Fin 2),
      c.depth = 1 ∧
      IsLocallySymmetricCircuit (fun g ↦ mpo (combinedFamily.tensor g) N) c ∧
      ∃ σ τ : Fin N → Fin 2, σ ≠ τ ∧ c.op σ τ ≠ 0 := by
  let s0 : Fin N := ⟨0, by omega⟩
  let s1 : Fin N := ⟨1, by omega⟩
  let s2 : Fin N := ⟨2, by omega⟩
  let s3 : Fin N := ⟨3, by omega⟩
  let B : Finset (Fin N) := {s0, s1, s2, s3}
  have hB_diam : ∀ x ∈ B, ∀ y ∈ B, (cycleGraph N).edist x y ≤ 3 := by
    intro x hx y hy
    have hmem_le (z : Fin N) (hz : z ∈ B) : z.val ≤ 3 := by
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> dsimp [s0, s1, s2, s3] <;> omega
    have hx3 := hmem_le x hx; have hy3 := hmem_le y hy
    have hnb : y ∈ graphNeighborhood (cycleGraph N) {x} 3 := by
      refine mem_graphNeighborhood_cycleGraph.mpr
        ⟨x, Finset.mem_singleton_self x, (y.val : ℤ) - (x.val : ℤ),
          abs_le.mpr ⟨by omega, by omega⟩, Fin.ext ?_⟩
      by_cases hxy : x.val ≤ y.val
      · have hcast : ((y.val : ℤ) - (x.val : ℤ)) = ((y.val - x.val : ℕ) : ℤ) := by omega
        rw [hcast, Int.cast_natCast, Fin.val_add, Fin.val_natCast,
          Nat.mod_eq_of_lt (show y.val - x.val < N by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      · have hcast : ((y.val : ℤ) - (x.val : ℤ)) = -((x.val - y.val : ℕ) : ℤ) := by omega
        rw [hcast, Int.cast_neg, Int.cast_natCast]
        have hd0 : x.val - y.val ≠ 0 := by omega
        have hd_val : ((x.val - y.val : ℕ) : Fin N).val = x.val - y.val := by
          rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
        have hd_ne : ((x.val - y.val : ℕ) : Fin N) ≠ 0 := fun h ↦
          hd0 (by simpa [hd_val] using congrArg Fin.val h)
        rw [Fin.val_add, Fin.val_neg, hd_val]
        simp only [hd_ne, ↓reduceIte]
        rw [show x.val + (N - (x.val - y.val)) = N + y.val by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt y.isLt]
    obtain ⟨z, hz, hle⟩ := mem_graphNeighborhood.mp hnb
    rwa [Finset.mem_singleton.mp hz] at hle
  let b : (ringRangeGeometry N 3).Cell := ⟨B, hB_diam⟩
  let a1 : RegionConfig (fun _ : Fin N ↦ Fin 2) B := fun v ↦ if v.val = s1 then 1 else 0
  let a2 : RegionConfig (fun _ : Fin N ↦ Fin 2) B := fun v ↦ if v.val = s2 then 1 else 0
  let π : Equiv.Perm (RegionConfig (fun _ : Fin N ↦ Fin 2) B) := Equiv.swap a1 a2
  let U : Matrix (RegionConfig (fun _ : Fin N ↦ Fin 2) B)
      (RegionConfig (fun _ : Fin N ↦ Fin 2) B) ℂ :=
    Matrix.of fun y x ↦ if y = π x then 1 else 0
  have hU_unit : U ∈ unitaryGroup (RegionConfig (fun _ : Fin N ↦ Fin 2) B) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext x z
    rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (π x)]
    · simp only [U, Matrix.conjTranspose_apply, Matrix.of_apply, ↓reduceIte, star_one, one_mul]
      by_cases hxz : x = z
      · subst hxz; simp
      · simp [hxz, show π x ≠ π z from fun h ↦ hxz (π.injective h)]
    · intro y _ hy; simp [U, Matrix.conjTranspose_apply, hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  let lay : Layer (ringRangeGeometry N 3) KrausGate (fun _ : Fin N ↦ Fin 2) (fun _ ↦ Fin 2) :=
    Layer.single b (KrausFamily.single U)
  have hlay_u : lay.Forall KrausGate.ev KrausFamily.IsUnitary :=
    Layer.forall_isUnitary_single b hU_unit
  let c : UnitaryCircuit (ringRangeGeometry N 3) (fun _ : Fin N ↦ Fin 2) :=
    UnitaryCircuit.gate b U hU_unit
  have hphase_pair (g : Multiplicative (ZMod 2 × ZMod 2)) {σ τ : Fin N → Fin 2}
      (hout : ∀ k ∉ B, σ k = τ k)
      (hσ1 : (fun v : {v // v ∈ B} ↦ σ v.val) = a1)
      (hτ2 : (fun v : {v // v ∈ B} ↦ τ v.val) = a2) :
      (∏ k : Fin N, splitLegPhase g (σ k) (σ (k + 1))) =
        ∏ k : Fin N, splitLegPhase g (τ k) (τ (k + 1)) := by
    have hmatch (k : Fin N) (hk : k ∉ ({s1, s2} : Finset (Fin N))) : σ k = τ k := by
      by_cases hkB : k ∈ B
      · rw [congrFun hσ1 ⟨k, hkB⟩, congrFun hτ2 ⟨k, hkB⟩]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [a1, a2, hk.1, hk.2]
      · exact hout k hkB
    have hσ0 : σ s0 = 0 := by simpa [a1, s0, s1] using congrFun hσ1 ⟨s0, by simp [B]⟩
    have hσ1v : σ s1 = 1 := by simpa [a1] using congrFun hσ1 ⟨s1, by simp [B]⟩
    have hσ2v : σ s2 = 0 := by simpa [a1, s2, s1] using congrFun hσ1 ⟨s2, by simp [B]⟩
    have hσ3 : σ s3 = 0 := by simpa [a1, s3, s1] using congrFun hσ1 ⟨s3, by simp [B]⟩
    have hτ0 : τ s0 = 0 := by simpa [a2, s0, s2] using congrFun hτ2 ⟨s0, by simp [B]⟩
    have hτ1v : τ s1 = 0 := by simpa [a2, s1, s2] using congrFun hτ2 ⟨s1, by simp [B]⟩
    have hτ2v : τ s2 = 1 := by simpa [a2] using congrFun hτ2 ⟨s2, by simp [B]⟩
    have hτ3 : τ s3 = 0 := by simpa [a2, s3, s2] using congrFun hτ2 ⟨s3, by simp [B]⟩
    have hs01 : s0 + 1 = s1 := fin_add_one_val_of_lt (by omega)
    have hs12 : s1 + 1 = s2 := fin_add_one_val_of_lt (by omega)
    have hs23 : s2 + 1 = s3 := fin_add_one_val_of_lt (by omega)
    let S3 : Finset (Fin N) := {s0, s1, s2}
    rw [← Finset.prod_mul_prod_compl S3, ← Finset.prod_mul_prod_compl S3]
    congr 1
    · have h01 : s0 ≠ s1 := fun h ↦ by simpa [s0, s1] using congrArg Fin.val h
      have h02 : s0 ≠ s2 := fun h ↦ by simpa [s0, s2] using congrArg Fin.val h
      have h12 : s1 ≠ s2 := fun h ↦ by simpa [s1, s2] using congrArg Fin.val h
      simp only [S3, Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, h01, h02,
        h12, or_self, not_false_eq_true, Finset.prod_singleton, hs01, hs12, hs23,
        hσ0, hσ1v, hσ2v, hσ3, hτ0, hτ1v, hτ2v, hτ3]
      simp only [splitLegPhase, czSign, zSign]
      split_ifs <;> norm_num
    · refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hk' : k ≠ s0 ∧ k ≠ s1 ∧ k ≠ s2 := by
        simpa [S3, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] using hk
      have hk1 : k + 1 ≠ s1 ∧ k + 1 ≠ s2 :=
        ⟨fun he ↦ hk'.1 (by
          have hsub := congrArg (· - 1) (he.trans hs01.symm)
          simpa only [add_sub_cancel_right] using hsub),
         fun he ↦ hk'.2.1 (by
          have hsub := congrArg (· - 1) (he.trans hs12.symm)
          simpa only [add_sub_cancel_right] using hsub)⟩
      rw [hmatch k (by simp [hk'.2.1, hk'.2.2]), hmatch (k + 1) (by simp [hk1.1, hk1.2])]
  have hplace_comm (g : Multiplicative (ZMod 2 × ZMod 2)) :
      Commute (place B U) (mpo (combinedFamily.tensor g) N) := by
    rw [Commute, SemiconjBy, mpo_combinedFamily]
    ext σ τ
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, place_apply]
    split_ifs with hout
    · by_cases hπ : (fun v : {v // v ∈ B} ↦ σ v.val) = π (fun v : {v // v ∈ B} ↦ τ v.val)
      · have hphase : (∏ k : Fin N, splitLegPhase g (σ k) (σ (k + 1))) =
            ∏ k : Fin N, splitLegPhase g (τ k) (τ (k + 1)) := by
          by_cases ht1 : (fun v : {v // v ∈ B} ↦ τ v.val) = a1
          · rw [ht1, Equiv.swap_apply_left] at hπ
            exact (hphase_pair g (fun k hk ↦ (hout k hk).symm) ht1 hπ).symm
          · by_cases ht2 : (fun v : {v // v ∈ B} ↦ τ v.val) = a2
            · rw [ht2, Equiv.swap_apply_right] at hπ
              exact hphase_pair g hout hπ ht2
            · rw [Equiv.swap_apply_of_ne_of_ne ht1 ht2] at hπ
              have hστ : σ = τ := funext fun k ↦ by
                by_cases hk : k ∈ B
                · exact congrFun hπ ⟨k, hk⟩
                · exact hout k hk
              rw [hστ]
        rw [hphase]; ring
      · simp [U, hπ]
    · simp
  refine ⟨c, ?_, ?_, ?_⟩
  · change (UnitaryCircuit.ofLayer lay hlay_u).depth = 1
    rw [UnitaryCircuit.depth_ofLayer]
    exact Layer.depth_single (G := KrausGate) b (KrausFamily.single U) Nat.one_pos
  · intro L hL
    have hL_eq : L = lay := by simpa [c, UnitaryCircuit.gate, UnitaryCircuit.ofLayer] using hL
    subst hL_eq
    intro β j g
    cases β with
    | inl cell =>
      have hblk : place (lay.region (.inl cell)) (lay.blockKraus KrausGate.ev (.inl cell) j) =
          place B U := by
        cases cell with
        | mk c0 hc0 =>
          have heq : c0 = b := Finset.mem_singleton.mp hc0
          subst heq; rfl
      rw [hblk]; exact hplace_comm g
    | inr site =>
      have hblk : place (lay.region (.inr site)) (lay.blockKraus KrausGate.ev (.inr site) j) =
          (1 : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) := by
        ext σ τ
        rw [place_apply, Matrix.one_apply]
        by_cases hστ : σ = τ
        · subst hστ
          simp only [implies_true, ↓reduceIte]
          change (1 : Matrix (Fin 2) (Fin 2) ℂ) (σ site.val) (σ site.val) = 1
          exact Matrix.one_apply_eq _
        · simp only [hστ, ↓reduceIte]
          by_cases hout : ∀ v ∉ lay.region (.inr site), σ v = τ v
          · simp only [eq_true hout, ↓reduceIte]
            have hne : σ site.val ≠ τ site.val := fun hs ↦ hστ (funext fun k ↦ by
              by_cases hk : k = site.val
              · exact hk ▸ hs
              · exact hout k (by simp [lay, Layer.region, hk]))
            change (1 : Matrix (Fin 2) (Fin 2) ℂ) (σ site.val) (τ site.val) = 0
            exact Matrix.one_apply_ne hne
          · simp only [eq_false hout, ↓reduceIte]
      rw [hblk]; exact Commute.one_left _
  · let σ1 : Fin N → Fin 2 := fun k ↦ if k = s1 then 1 else 0
    let σ2 : Fin N → Fin 2 := fun k ↦ if k = s2 then 1 else 0
    refine ⟨σ1, σ2, ?_, ?_⟩
    · intro h
      have h1 := congrFun h s1
      have h12 : s1 ≠ s2 := fun he ↦ by simpa [s1, s2] using congrArg Fin.val he
      simp [σ1, σ2, h12] at h1
    · have hop : c.op = place B U := UnitaryCircuit.op_gate b U hU_unit
      rw [hop, place_apply]
      have hout : ∀ k ∉ B, σ1 k = σ2 k := fun k hk ↦ by
        simp [σ1, σ2, show k ≠ s1 from fun he ↦ hk (he ▸ by simp [B]),
          show k ≠ s2 from fun he ↦ hk (he ▸ by simp [B])]
      have hπ : (fun v : {v // v ∈ B} ↦ σ1 v.val) = π (fun v : {v // v ∈ B} ↦ σ2 v.val) := by
        have h1 : (fun v : {v // v ∈ B} ↦ σ1 v.val) = a1 := rfl
        have h2 : (fun v : {v // v ∈ B} ↦ σ2 v.val) = a2 := rfl
        rw [h1, h2, Equiv.swap_apply_right]
      simp only [eq_true hout, ↓reduceIte, U, Matrix.of_apply, hπ]
      exact one_ne_zero

end ControlledZGauging
