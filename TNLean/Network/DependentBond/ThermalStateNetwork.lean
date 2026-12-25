/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Network.DependentBond.ProductFormNetwork
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.Matrix.Order
import QICLean.ManyBody.Hamiltonian.ClusterExpansion.IndexCount
import QICLean.Analysis.ClusterExpansion.Temperature

/-!
# Native tensor networks approximating the normalized thermal state

Composes the native operator-network conversion of `ProductFormNetwork` with QICLean's
every-temperature normalized trace-norm approximation
(`ClusterExpansion.re_trace_sqrt_normalized_exp_sub_truncatedExp_pow_le_isLargeDiam`):

1. **Operator-network form (`exists_thermalOperatorNetwork_traceNorm_le`):** For any
   finite-range Hermitian interaction `Φ`, inverse temperature `β ≥ 0`, positive even
   factor count `m`, and truncation diameter `lproj ≥ 0` in the cluster-expansion regime
   with `ε < 1`, there is a native edge-dependent operator network on the directed
   `lproj`-metric-range graph (`NearEdge (fun i j ↦ dist i j ≤ lproj)`) whose contracted
   operator `σ` is positive semidefinite, has nonzero trace with `|Re Tr σ - Z| ≤ ε Z`,
   approximates the Gibbs state `ρ / Tr ρ` in trace norm to within `2 ε`, and has edge
   bond dimensions bounded by `((2 ^ M_e + 1) * |X (nearTail e)|²) ^ m`.
2. **Polynomial-growth form (`exists_thermalOperatorNetwork_traceNorm_le_of_polynomial_growth`):**
   Specializes the edge bond bound under polynomial ball growth.
3. **Purification ket-network form (`exists_thermalPurificationNetwork_traceNorm_le`):**
   Writing `m = 2 k`, builds a native ket network `ψ` on doubled site spaces `X v × X v`
   (system × ancilla) representing the Hermitian square root `ρ_1^k` with square-root
   edge bond dimensions `((2 ^ M_e + 1) * |X (nearTail e)|²) ^ k`, whose ancilla partial
   trace equals `σ` and therefore satisfies the same `2 ε` normalized trace-norm bound.

Source context: M. B. Hastings, *Solving gapped Hamiltonians locally*, Phys. Rev. B 73
(2006) 085115, arXiv:cond-mat/0508554v3, Section IV (`proj3new.tex`, lines 1256–1347).
The native tensor-network realization and normalized trace-norm assembly extend the
printed statements of the source.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

universe u

namespace TNLean.Network

open TNLean.Network.DependentBondNetwork

private theorem dist_le_two_mul_of_centre {V κ : Type*} [PseudoMetricSpace V]
    {T : κ → Finset V} {c : κ → V} {R : ℝ}
    (hRc : ∀ k j, j ∈ T k → dist (c k) j ≤ R) :
    ∀ k, ∀ a ∈ T k, ∀ b ∈ T k, dist a b ≤ 2 * R := by
  intro k a ha b hb
  calc
    dist a b ≤ dist a (c k) + dist (c k) b := dist_triangle a (c k) b
    _ = dist (c k) a + dist (c k) b := by rw [dist_comm]
    _ ≤ R + R := add_le_add (hRc k a ha) (hRc k b hb)
    _ = 2 * R := (two_mul R).symm

section ThermalNetworks

variable {V κ : Type*} [Fintype V] [DecidableEq V] [PseudoMetricSpace V] [Nonempty V]
  [Fintype κ] [DecidableEq κ]
variable {X : V → Type u} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)]

/-- **Native operator network for the normalized thermal state at every temperature.**
For any finite-range Hermitian interaction `Φ`, inverse temperature `β ≥ 0`, positive even
factor count `m`, and truncation diameter `lproj ≥ 0` satisfying the cluster-expansion
convergence and `ε < 1` conditions, there is an edge-dependent operator network on the
directed `lproj`-metric-range graph whose contracted operator `σ'` is positive semidefinite
with nonzero trace, approximates the partition function within `ε Z`, approximates the
Gibbs state `e^{-βH} / Tr(e^{-βH})` in trace norm within `2 ε`, and has explicit local
ball-count bond bounds.

Source context: Hastings, arXiv:cond-mat/0508554v3, Section IV (`proj3new.tex`,
lines 1256–1347); network realization and normalized trace-norm assembly extend the
printed statement. -/
theorem exists_thermalOperatorNetwork_traceNorm_le
    (T : κ → Finset V) (c : κ → V) {R : ℝ} (hR0 : 0 < R)
    (hRc : ∀ k j, j ∈ T k → dist (c k) j ≤ R) {Δ : ℕ}
    (hΔ : ∀ k, (SimpleGraph.overlapGraph T).degree k ≤ Δ) {lproj : ℝ} (hl : 0 ≤ lproj)
    (Φ : ManyBody.Interaction X T) (hh : ∀ k, (Φ.term k).IsHermitian) {J : ℝ}
    (hJ : ∀ k, ‖Φ.term k‖ ≤ J) {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} (hm : 0 < m) (hmeven : Even m)
    (hxy0 : 0 < ((max 1 (Δ ^ 2) : ℕ) : ℝ) *
      ((Real.exp (β / m * J) - 1) * Real.exp (((Δ : ℝ) + 1) * J * (β / m))))
    (hxy : ((max 1 (Δ ^ 2) : ℕ) : ℝ) *
      ((Real.exp (β / m * J) - 1) * Real.exp (((Δ : ℝ) + 1) * J * (β / m))) ≤ 1 / 2)
    (hε : Real.exp (m * (Fintype.card κ * Real.exp (-(⌊lproj / (2 * R)⌋₊ /
        (Real.log (((max 1 (Δ ^ 2) : ℕ) : ℝ) *
          ((Real.exp (β / m * J) - 1) *
            Real.exp (((Δ : ℝ) + 1) * J * (β / m))))⁻¹)⁻¹)))) - 1 < 1) :
    open Classical in
    let near : V → V → Prop := fun i j ↦ dist i j ≤ lproj
    let ρ := NormedSpace.exp (-(β • Φ.hamiltonian))
    let ε := Real.exp (m * (Fintype.card κ * Real.exp (-(⌊lproj / (2 * R)⌋₊ /
        (Real.log (((max 1 (Δ ^ 2) : ℕ) : ℝ) *
          ((Real.exp (β / m * J) - 1) *
            Real.exp (((Δ : ℝ) + 1) * J * (β / m))))⁻¹)⁻¹)))) - 1
    ∃ (D : NearEdge near → Type u) (_ : ∀ e, Fintype (D e))
      (A : (v : V) → LocalConfig nearTail nearHead D v → X v × X v → ℂ),
      let σ' := operatorNetworkMatrix nearTail nearHead D A (fun _ ↦ 1)
      σ'.PosSemidef ∧
      σ'.trace ≠ 0 ∧
      |σ'.trace.re - ρ.trace.re| ≤ ε * ρ.trace.re ∧
      (CFC.sqrt ((ρ.trace⁻¹ • ρ - σ'.trace⁻¹ • σ')ᴴ *
        (ρ.trace⁻¹ • ρ - σ'.trace⁻¹ • σ'))).trace.re ≤ 2 * ε ∧
      ∀ e : NearEdge near,
        dist (nearHead e) (nearTail e) ≤ lproj ∧
        Fintype.card (D e) ≤
          ((2 ^ (Finset.univ.filter fun k ↦ dist (nearTail e) (c k) ≤ lproj + R).card + 1) *
            (Fintype.card (X (nearTail e)) * Fintype.card (X (nearTail e)))) ^ m := by
  classical
  have : Nonempty (ManyBody.Config X) := ⟨fun v ↦ Classical.arbitrary (X v)⟩
  obtain ⟨D, hDfin, A, heq, hpsd, hbond⟩ :=
    exists_operatorNetworkMatrix_truncatedExp_pow T c R lproj hRc hl Φ hh (β / m) hmeven
  have hnorm :=
    _root_.ClusterExpansion.re_trace_sqrt_normalized_exp_sub_truncatedExp_pow_le_isLargeDiam
      hR0 (dist_le_two_mul_of_centre hRc) hΔ lproj (Φ.isHermitian_hamiltonian hh)
      rfl hh hJ hβ hm hmeven hxy0 hxy hε
  refine ⟨D, hDfin, A, hpsd, ?_, ?_, ?_, hbond⟩
  · simpa only [heq] using hnorm.1
  · simpa only [heq] using hnorm.2.1
  · simpa only [heq] using hnorm.2.2

/-- **Polynomial-growth thermal operator network approximation.**
Combines `exists_thermalOperatorNetwork_traceNorm_le` with polynomial ball growth to give
edge bond dimensions bounded by
`(|X (nearTail e)|² * (1 + 2 ^ (C (⌈lproj + R⌉₊ + 1)^D))) ^ m`.

Source context: Hastings, arXiv:cond-mat/0508554v3, Section IV (`proj3new.tex`,
lines 1273–1347); polynomial growth explicit per
<https://sirui-lu.com/QICLean/paper-gaps/hastings05_planar_domain_scope.pdf>. -/
theorem exists_thermalOperatorNetwork_traceNorm_le_of_polynomial_growth
    (T : κ → Finset V) (c : κ → V) {R : ℝ} (hR0 : 0 < R)
    (hRc : ∀ k j, j ∈ T k → dist (c k) j ≤ R) {Δ : ℕ}
    (hΔ : ∀ k, (SimpleGraph.overlapGraph T).degree k ≤ Δ) {lproj : ℝ} (hl : 0 ≤ lproj)
    (C Ddim : ℕ)
    (hvolume : ∀ i, (Finset.univ.filter fun k ↦ dist i (c k) ≤ lproj + R).card ≤
      C * (⌈lproj + R⌉₊ + 1) ^ Ddim)
    (Φ : ManyBody.Interaction X T) (hh : ∀ k, (Φ.term k).IsHermitian) {J : ℝ}
    (hJ : ∀ k, ‖Φ.term k‖ ≤ J) {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} (hm : 0 < m) (hmeven : Even m)
    (hxy0 : 0 < ((max 1 (Δ ^ 2) : ℕ) : ℝ) *
      ((Real.exp (β / m * J) - 1) * Real.exp (((Δ : ℝ) + 1) * J * (β / m))))
    (hxy : ((max 1 (Δ ^ 2) : ℕ) : ℝ) *
      ((Real.exp (β / m * J) - 1) * Real.exp (((Δ : ℝ) + 1) * J * (β / m))) ≤ 1 / 2)
    (hε : Real.exp (m * (Fintype.card κ * Real.exp (-(⌊lproj / (2 * R)⌋₊ /
        (Real.log (((max 1 (Δ ^ 2) : ℕ) : ℝ) *
          ((Real.exp (β / m * J) - 1) *
            Real.exp (((Δ : ℝ) + 1) * J * (β / m))))⁻¹)⁻¹)))) - 1 < 1) :
    open Classical in
    let near : V → V → Prop := fun i j ↦ dist i j ≤ lproj
    let ρ := NormedSpace.exp (-(β • Φ.hamiltonian))
    let ε := Real.exp (m * (Fintype.card κ * Real.exp (-(⌊lproj / (2 * R)⌋₊ /
        (Real.log (((max 1 (Δ ^ 2) : ℕ) : ℝ) *
          ((Real.exp (β / m * J) - 1) *
            Real.exp (((Δ : ℝ) + 1) * J * (β / m))))⁻¹)⁻¹)))) - 1
    ∃ (D : NearEdge near → Type u) (_ : ∀ e, Fintype (D e))
      (A : (v : V) → LocalConfig nearTail nearHead D v → X v × X v → ℂ),
      let σ' := operatorNetworkMatrix nearTail nearHead D A (fun _ ↦ 1)
      σ'.PosSemidef ∧
      σ'.trace ≠ 0 ∧
      |σ'.trace.re - ρ.trace.re| ≤ ε * ρ.trace.re ∧
      (CFC.sqrt ((ρ.trace⁻¹ • ρ - σ'.trace⁻¹ • σ')ᴴ *
        (ρ.trace⁻¹ • ρ - σ'.trace⁻¹ • σ'))).trace.re ≤ 2 * ε ∧
      ∀ e : NearEdge near,
        dist (nearHead e) (nearTail e) ≤ lproj ∧
        Fintype.card (D e) ≤
          ((Fintype.card (X (nearTail e)) * Fintype.card (X (nearTail e))) *
            (1 + 2 ^ (C * (⌈lproj + R⌉₊ + 1) ^ Ddim))) ^ m := by
  classical
  obtain ⟨D, hDfin, A, hpsd, htr, hZ, hnorm, hbond⟩ :=
    exists_thermalOperatorNetwork_traceNorm_le T c hR0 hRc hΔ hl Φ hh hJ hβ hm hmeven hxy0 hxy hε
  refine ⟨D, hDfin, A, hpsd, htr, hZ, hnorm, fun e ↦ ⟨(hbond e).1, (hbond e).2.trans ?_⟩⟩
  refine Nat.pow_le_pow_left ?_ m
  rw [mul_comm, add_comm (2 ^ _)]
  exact Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.pow_le_pow_right (by omega) (hvolume (nearTail e))) 1)

/-- **Native purification ket network for the normalized thermal state.**
Writing the positive even factor count as `m = 2 * k`, builds a native edge-dependent ket
network `ψ` on doubled site spaces `X v × X v` (system × ancilla) with square-root edge bond
dimensions `((2 ^ M_e + 1) * |X (nearTail e)|²) ^ k`, whose reduced density matrix obtained by
tracing out the ancilla equals the positive semidefinite truncated operator `σ' = ρ_1^(2k)` and
whose normalized reduced state approximates `e^{-βH} / Tr(e^{-βH})` in trace norm within `2 ε`.

Source context: Hastings, arXiv:cond-mat/0508554v3, Section IV (`proj3new.tex`,
lines 1307–1347). -/
theorem exists_thermalPurificationNetwork_traceNorm_le
    (T : κ → Finset V) (c : κ → V) {R : ℝ} (hR0 : 0 < R)
    (hRc : ∀ k j, j ∈ T k → dist (c k) j ≤ R) {Δ : ℕ}
    (hΔ : ∀ k, (SimpleGraph.overlapGraph T).degree k ≤ Δ) {lproj : ℝ} (hl : 0 ≤ lproj)
    (Φ : ManyBody.Interaction X T) (hh : ∀ k, (Φ.term k).IsHermitian) {J : ℝ}
    (hJ : ∀ k, ‖Φ.term k‖ ≤ J) {β : ℝ} (hβ : 0 ≤ β) {k : ℕ} (hk : 0 < k)
    (hxy0 : 0 < ((max 1 (Δ ^ 2) : ℕ) : ℝ) *
      ((Real.exp (β / (2 * k) * J) - 1) * Real.exp (((Δ : ℝ) + 1) * J * (β / (2 * k)))))
    (hxy : ((max 1 (Δ ^ 2) : ℕ) : ℝ) *
      ((Real.exp (β / (2 * k) * J) - 1) * Real.exp (((Δ : ℝ) + 1) * J * (β / (2 * k)))) ≤ 1 / 2)
    (hε : Real.exp ((2 * k : ℕ) * (Fintype.card κ * Real.exp (-(⌊lproj / (2 * R)⌋₊ /
        (Real.log (((max 1 (Δ ^ 2) : ℕ) : ℝ) *
          ((Real.exp (β / (2 * k) * J) - 1) *
            Real.exp (((Δ : ℝ) + 1) * J * (β / (2 * k)))))⁻¹)⁻¹)))) - 1 < 1) :
    open Classical in
    let near : V → V → Prop := fun i j ↦ dist i j ≤ lproj
    let ρ := NormedSpace.exp (-(β • Φ.hamiltonian))
    let ε := Real.exp ((2 * k : ℕ) * (Fintype.card κ * Real.exp (-(⌊lproj / (2 * R)⌋₊ /
        (Real.log (((max 1 (Δ ^ 2) : ℕ) : ℝ) *
          ((Real.exp (β / (2 * k) * J) - 1) *
            Real.exp (((Δ : ℝ) + 1) * J * (β / (2 * k)))))⁻¹)⁻¹)))) - 1
    ∃ (D : NearEdge near → Type u) (_ : ∀ e, Fintype (D e))
      (A : (v : V) → LocalConfig nearTail nearHead D v → X v × X v → ℂ),
      let ψ : ((v : V) → X v × X v) → ℂ := network nearTail nearHead D A (fun _ ↦ 1)
      let σ' : Matrix (ManyBody.Config X) (ManyBody.Config X) ℂ :=
        fun τ τ' ↦ ∑ s : ManyBody.Config X, ψ (fun v ↦ (τ v, s v)) * star (ψ (fun v ↦ (τ' v, s v)))
      σ' = _root_.ClusterExpansion.truncatedExp (SimpleGraph.overlapGraph T)
          (_root_.ClusterExpansion.IsLargeDiam T lproj) Φ.term (β / (2 * (k : ℝ))) ^ (2 * k) ∧
      σ'.PosSemidef ∧
      σ'.trace ≠ 0 ∧
      |σ'.trace.re - ρ.trace.re| ≤ ε * ρ.trace.re ∧
      (CFC.sqrt ((ρ.trace⁻¹ • ρ - σ'.trace⁻¹ • σ')ᴴ *
        (ρ.trace⁻¹ • ρ - σ'.trace⁻¹ • σ'))).trace.re ≤ 2 * ε ∧
      ∀ e : NearEdge near,
        dist (nearHead e) (nearTail e) ≤ lproj ∧
        Fintype.card (D e) ≤
          ((2 ^ (Finset.univ.filter fun j ↦ dist (nearTail e) (c j) ≤ lproj + R).card + 1) *
            (Fintype.card (X (nearTail e)) * Fintype.card (X (nearTail e)))) ^ k := by
  classical
  have : Nonempty (ManyBody.Config X) := ⟨fun v ↦ Classical.arbitrary (X v)⟩
  have hm : 0 < 2 * k := by omega
  have hmeven : Even (2 * k) := ⟨k, two_mul k⟩
  have h2k : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; rfl
  obtain ⟨P, hPcard⟩ := ManyBody.ClusterExpansion.exists_productForm_truncatedExp_card_index
    T c R lproj hRc hl Φ (β / (2 * (k : ℝ)))
  let Phalf := P.pow k
  let D : NearEdge (fun i j ↦ dist i j ≤ lproj) → Type u := fun e ↦ Phalf.Index (nearTail e)
  let A := productFormTensor Phalf
  let ρ₁ := _root_.ClusterExpansion.truncatedExp (SimpleGraph.overlapGraph T)
    (_root_.ClusterExpansion.IsLargeDiam T lproj) Φ.term (β / (2 * (k : ℝ)))
  have hρ₁_herm : ρ₁.IsHermitian :=
    _root_.ClusterExpansion.isHermitian_truncatedExp _ _ hh (β / (2 * (k : ℝ)))
  have hhalf_herm : (ρ₁ ^ k).IsHermitian := hρ₁_herm.pow k
  have hred :
      (fun τ τ' : ManyBody.Config X ↦
        ∑ s : ManyBody.Config X,
          network nearTail nearHead D A (fun _ ↦ 1) (fun v ↦ (τ v, s v)) *
            star (network nearTail nearHead D A (fun _ ↦ 1) (fun v ↦ (τ' v, s v)))) =
        ρ₁ ^ (2 * k) := by
    have hnet : ∀ τ s : ManyBody.Config X,
        network nearTail nearHead D A (fun _ ↦ 1) (fun v ↦ (τ v, s v)) = (ρ₁ ^ k) τ s := by
      intro τ s
      exact congrFun (congrFun (operatorNetworkMatrix_productForm Phalf) τ) s
    ext τ τ'
    simp_rw [hnet]
    have hmul : ((ρ₁ ^ k) * (ρ₁ ^ k)ᴴ) τ τ' =
        ∑ s : ManyBody.Config X, (ρ₁ ^ k) τ s * star ((ρ₁ ^ k) τ' s) := by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [Matrix.conjTranspose_apply]
    rw [← hmul, hhalf_herm.eq, ← pow_add, ← two_mul]
  have hpsd : (ρ₁ ^ (2 * k)).PosSemidef :=
    _root_.ClusterExpansion.posSemidef_truncatedExp_pow _ _ hh (β / (2 * (k : ℝ))) hmeven
  have hnorm :=
    _root_.ClusterExpansion.re_trace_sqrt_normalized_exp_sub_truncatedExp_pow_le_isLargeDiam
      hR0 (dist_le_two_mul_of_centre hRc) hΔ lproj (Φ.isHermitian_hamiltonian hh)
      rfl hh hJ hβ hm hmeven
      (by rwa [h2k]) (by rwa [h2k]) (by simpa only [h2k] using hε)
  rw [h2k] at hnorm
  refine ⟨D, fun e ↦ Phalf.fintype (nearTail e), A, hred, ?_, ?_, ?_, ?_, fun e ↦
    ⟨near_nearHead_nearTail e, ?_⟩⟩
  · rw [hred]
    exact hpsd
  · rw [hred]
    exact hnorm.1
  · rw [hred, h2k]
    exact hnorm.2.1
  · rw [hred, h2k]
    exact hnorm.2.2
  · exact (ManyBody.ProductForm.card_index_pow P k (nearTail e)).trans_le
      (Nat.pow_le_pow_left (hPcard (nearTail e)) k)

end ThermalNetworks

end TNLean.Network
