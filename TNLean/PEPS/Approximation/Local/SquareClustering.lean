/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Sites.Lattice.Square
public import QICLean.ManyBody.Sites.RegionState
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import QICLean.ManyBody.Dynamics.Interaction
public import QICLean.ManyBody.Hamiltonian.GroundSpace
public import QICLean.Analysis.Norm.SchattenNorm
import QICLean.Channel.BoundarySDP.Basic
import QICLean.ManyBody.Dynamics.GraphGrowth
import QICLean.ManyBody.Dynamics.GraphPropagation
import QICLean.ManyBody.Hamiltonian.NegativeFrequency
import QICLean.ManyBody.Sites.Template.AmbientBoundary
import QICLean.Channel.Choi.OperatorNormFrobenius
import QICLean.ManyBody.Sites.RegionUnion
import QICLean.Analysis.Norm.MatrixL2Contraction

/-!
# Clustering for arbitrary supports on the open square

The graph propagation estimate controls the commutator of two observables on disjoint
finite supports. The ground-line gap and Gaussian filter turn it into exponential decay
of the connected correlation. The constants are fixed before the side length, the
Hamiltonian and the two test supports. Neither support needs to be connected.
-/

@[expose] public section

open Matrix ManyBody GaussianFilter
open scoped Matrix.Norms.L2Operator InnerProductSpace NNReal Kronecker

namespace TNLean.PEPS.Approximation

local notation "Sites[" L "]" => SquareLatticeVertex L L
local notation "Op[" L "," q "]" => Matrix (Sites[L] → Fin q) (Sites[L] → Fin q) ℂ

/-- The uniform per-site strength counts each incident interaction term with its support size.
This is sufficient for graph propagation with velocity `2 J exp(r)` at range `r`. -/
def SquareInteractionStrengthLE {L q : ℕ} {I : Type} [Fintype I] {T : I → Finset (Sites[L])}
    (Φ : Interaction (Qudits (Sites[L]) q) T) (J : ℝ) : Prop :=
  ∀ x, ∑ i ∈ Finset.univ.filter (fun i ↦ x ∈ T i), ((T i).card : ℝ) * ‖Φ.term i‖ ≤ J

private theorem square_degree_le_four {L : ℕ} (x : Sites[L]) :
    (squareLatticeGraph L L).degree x ≤ 4 := by
  classical
  let embed (y : Sites[L]) : ℤ × ℤ := (y.1.val,y.2.val)
  apply (Finset.card_le_card_of_injOn (s := (squareLatticeGraph L L).neighborFinset x)
    (t := latticeNeighbors (embed x)) embed ?_ ?_).trans (card_latticeNeighbors_le _)
  · intro y hy
    have h : (squareLatticeGraph L L).Adj x y := (SimpleGraph.mem_neighborFinset ..).mp hy
    apply mem_latticeNeighbors_iff.mpr
    dsimp only [embed]
    rcases h with ⟨hy,hx | hx⟩ | ⟨hx,hy | hy⟩
    · exact Or.inl ⟨by rw [hy], Or.inl (by exact_mod_cast hx)⟩
    · exact Or.inl ⟨by rw [hy], Or.inr (by exact_mod_cast hx)⟩
    · exact Or.inr ⟨by rw [hx], Or.inl (by exact_mod_cast hy)⟩
    · exact Or.inr ⟨by rw [hx], Or.inr (by exact_mod_cast hy)⟩
  · intro a _ b _ hab
    have hx : (a.1.val : ℤ) = b.1.val := congrArg Prod.fst hab
    have hy : (a.2.val : ℤ) = b.2.val := congrArg Prod.snd hab
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- For finite-range terms on the open square, an unweighted per-site sum of norms
bounds the strength used in clustering, uniformly in the side length. -/
theorem SquareInteractionStrengthLE.of_site_sum {L q r : ℕ} {I : Type} [Fintype I]
    {T : I → Finset (Sites[L])} (Φ : Interaction (Qudits (Sites[L]) q) T) {J : ℝ}
    (hr : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, (squareLatticeGraph L L).edist x y ≤ r)
    (hs : ∀ x, ∑ i ∈ Finset.univ.filter (fun i ↦ x ∈ T i), ‖Φ.term i‖ ≤ J) :
    SquareInteractionStrengthLE Φ ((5 : ℝ) ^ r * J) := by
  classical
  intro x
  calc
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ x ∈ T i), (5 : ℝ) ^ r * ‖Φ.term i‖ := by
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hsub : T i ⊆ graphBall (squareLatticeGraph L L) x r :=
        fun y hy ↦ mem_graphBall.mpr (hr i x (Finset.mem_filter.mp hi).2 y hy)
      exact_mod_cast (Finset.card_le_card hsub).trans
        (card_graphBall_le (squareLatticeGraph L L) 4 square_degree_le_four x r)
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hs x) (by positivity)

/-- A norm bound on each term suffices when there is one interaction per physical
support. All terms incident to a site have supports in its finite radius ball. -/
theorem SquareInteractionStrengthLE.of_distinct_supports {L q r : ℕ} {I : Type} [Fintype I]
    {T : I → Finset (Sites[L])} (Φ : Interaction (Qudits (Sites[L]) q) T) {J : ℝ} (hJ : 0 ≤ J)
    (hr : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, (squareLatticeGraph L L).edist x y ≤ r)
    (hinj : Function.Injective T) (hb : ∀ i, ‖Φ.term i‖ ≤ J) :
    SquareInteractionStrengthLE Φ ((5 : ℝ) ^ r * (2 ^ (5 ^ r : ℕ) * J)) := by
  classical
  apply SquareInteractionStrengthLE.of_site_sum Φ hr
  intro x
  let A := Finset.univ.filter (fun i ↦ x ∈ T i)
  let B := graphBall (squareLatticeGraph L L) x r
  have hc : A.card ≤ 2 ^ (5 ^ r : ℕ) := calc
    _ ≤ B.powerset.card := Finset.card_le_card_of_injOn T
      (fun i hi ↦ Finset.mem_powerset.mpr fun y hy ↦
        mem_graphBall.mpr (hr i x (Finset.mem_filter.mp hi).2 y hy)) hinj.injOn
    _ ≤ _ := by
      rw [Finset.card_powerset]
      exact Nat.pow_le_pow_right (by decide)
        (card_graphBall_le (squareLatticeGraph L L) 4 square_degree_le_four x r)
  calc
    _ ≤ ∑ _i ∈ A, J := Finset.sum_le_sum fun i _ ↦ hb i
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hJ

/-- Multiply the unweighted site strength by the fixed exponential range factor. -/
theorem SquareInteractionStrengthLE.weighted {L q : ℕ} {I : Type} [Fintype I]
    {T : I → Finset (Sites[L])} {Φ : Interaction (Qudits (Sites[L]) q) T} {J : ℝ}
    (h : SquareInteractionStrengthLE Φ J) (r : ℕ) (x : Sites[L]) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ x ∈ T i), ((T i).card : ℝ) * ‖Φ.term i‖ *
      Real.exp (1 * (r : ℝ)) ≤ J * Real.exp r := by
  rw [one_mul, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (h x) (Real.exp_pos _).le

private noncomputable def gaussianCost (Δ v ℓ a p T : ℝ) : ℝ :=
  let s := (p / Δ ^ 2).toNNReal
  2 * Real.exp (-p / 2) + kernel s⁻¹ 0 * (2 * a * Real.exp (-ℓ) * v * Real.exp (v * T) +
    (2 / T) * Real.exp (-T ^ 2 / (2 * (s : ℝ))))

private theorem exists_cost_rate (Δ v : ℝ) (hΔ : 0 < Δ) (hv : 0 < v) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ a : ℝ, 0 ≤ a → ∀ ℓ : ℝ, 1 ≤ ℓ →
      ∃ p T : ℝ, 0 < p ∧ 0 < T ∧ gaussianCost Δ v ℓ a p T ≤
        C * (a + 1) * Real.exp (-κ * ℓ) := by
  obtain ⟨C, κ, hC, hκ, hrate⟩ := exists_gaussianFrequencyClusteringRate Δ v hΔ hv
  refine ⟨C, κ, hC, hκ, ?_⟩
  intro a ha ℓ hℓ
  have hℓpos : 0 < ℓ := lt_of_lt_of_le zero_lt_one hℓ
  let T := ℓ / (2 * v)
  let p := T * Δ
  let s := (p / Δ ^ 2).toNNReal
  have hT : 0 < T := div_pos hℓpos (by positivity)
  have hp : 0 < p := mul_pos hT hΔ
  have hs : (s : ℝ) = T / Δ := by
    dsimp only [s]
    rw [Real.coe_toNNReal _ (div_nonneg hp.le (sq_nonneg Δ))]
    dsimp only [p]
    field_simp [hΔ.ne']
  have ht : v * T = ℓ / 2 := by dsimp [T]; field_simp
  have he : Real.exp (-p / 2) = Real.exp (-ℓ * Δ / (4 * v)) := by
    congr 1
    dsimp [p,T]
    ring
  have htail : Real.exp (-T ^ 2 / (2 * (s : ℝ))) = Real.exp (-p / 2) := by
    rw [hs]
    congr 1
    dsimp only [p]
    field_simp [hT.ne', hΔ.ne']
  have hk : kernel s⁻¹ 0 = Real.sqrt (ℓ / (4 * Real.pi * v * Δ)) := by
    rw [kernel_inv_zero_eq_sqrt, hs]
    congr 1
    dsimp only [T]
    field_simp [hv.ne', hΔ.ne', Real.pi_ne_zero]
    ring
  have hi : 2 / T = 4 * v / ℓ := by
    dsimp only [T]
    field_simp [hℓpos.ne', hv.ne']
    ring
  have hex : 2 * a * Real.exp (-ℓ) * v * Real.exp (v * T) = 2 * a * v * Real.exp (-ℓ / 2) := by
    rw [ht, show -ℓ / 2 = -ℓ + ℓ / 2 by ring, Real.exp_add]
    ring
  refine ⟨p, T, hp, hT, ?_⟩
  change 2 * _ + kernel s⁻¹ 0 * (_ + _ * Real.exp (-T ^ 2 / (2 * (s : ℝ)))) ≤ _
  rw [htail, he, hk, hex, hi]
  exact hrate a ha ℓ hℓ

/-- A unique unit ground state on an open square has exponentially decaying connected
correlations between arbitrary separated supports. The constants depend only on the
uniform gap, interaction range and strength. -/
theorem exists_open_square_connected_clustering (r : ℕ) (J Δ : ℝ) (hJ : 0 < J) (hΔ : 0 < Δ) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧
    ∀ (L q : ℕ) {I : Type} [Fintype I] {T : I → Finset (Sites[L])}
      (Φ : Interaction (Qudits (Sites[L]) q) T), (∀ i, (Φ.term i).IsHermitian) →
      (∀ i, ∀ x ∈ T i, ∀ y ∈ T i, (squareLatticeGraph L L).edist x y ≤ r) →
      SquareInteractionStrengthLE Φ J → ∀ {E : ℝ}, IsGapped Φ.hamiltonian E Δ →
      ∀ (Ω : EuclideanSpace ℂ (Sites[L] → Fin q)), ‖Ω‖ = 1 →
      groundSpace Φ.hamiltonian E = Submodule.span ℂ {Ω} →
      ∀ (S U : Finset (Sites[L])), Disjoint S U → ∀ n : ℕ, 1 ≤ n →
      (∀ x ∈ S, ∀ y ∈ U, (n : ℕ∞) ≤ (squareLatticeGraph L L).edist x y) →
      ∀ (A B : Op[L,q]), A ∈ supportedOperators (Qudits (Sites[L]) q) S →
        B ∈ supportedOperators (Qudits (Sites[L]) q) U →
        ‖⟪Ω, toEuclideanCLM (𝕜 := ℂ) (A * B) Ω⟫_ℂ -
          ⟪Ω, toEuclideanCLM (𝕜 := ℂ) A Ω⟫_ℂ * ⟪Ω, toEuclideanCLM (𝕜 := ℂ) B Ω⟫_ℂ‖ ≤
          C * (S.card + 1) * ‖A‖ * ‖B‖ * Real.exp (-κ * n) := by
  let v := 2 * (J * Real.exp r)
  have hv : 0 < v := by dsimp only [v]; positivity
  obtain ⟨C, κ, hC, hκ, hrate⟩ := exists_cost_rate Δ v hΔ hv
  refine ⟨2 * C, κ, by positivity, hκ, ?_⟩
  intro L q I _ T Φ hHerm hdiam hstrength E hgap Ω hΩ hline S U hSU n hn hdist A B hA hB
  have hΩne : Ω ≠ 0 := by intro h; simp [h] at hΩ
  let A₀ := centeredObservable Ω A
  have hsupp : A₀ ∈ supportedOperators (Qudits (Sites[L]) q) S :=
    centeredObservable_mem Ω (S := (supportedOperators _ S).toSubalgebra.toSubmodule)
      (one_mem (supportedOperators (Qudits (Sites[L]) q) S)) hA
  obtain ⟨p, τ, hp, hτ, hcost⟩ := hrate S.card (by positivity) n (by exact_mod_cast hn)
  have hLR (t : ℝ) := norm_heisenberg_commutator_le_graphDistance_of_disjoint
    (squareLatticeGraph L L) Φ hHerm (fun _ ↦ r) hdiam 1 zero_le_one (J * Real.exp r)
    (hstrength.weighted r) S hsupp U hB hSU n hdist t
  have h := norm_centered_ground_correlation_le_gaussian hp hΔ hτ
    (C := 2 * S.card * ‖A₀‖ * ‖B‖ * Real.exp (-(n : ℝ))) (by positivity) hv.le
    (Interaction.isHermitian_hamiltonian hHerm) hgap hline A₀ B
    (inner_centeredObservable_eq_zero hΩne A) (fun t ↦ by simpa only [one_mul, v] using hLR t)
  have hcov := inner_centeredObservable_mul Ω A B
  simp only [hΩ, one_pow, Complex.ofReal_one, div_one] at hcov
  rw [← hcov]
  have hnorm := norm_centeredObservable_le hΩne A
  have hraw : ‖⟪Ω, toEuclideanCLM (𝕜 := ℂ) (A₀ * B) Ω⟫_ℂ‖ ≤
      ‖A₀‖ * ‖B‖ * gaussianCost Δ v n S.card p τ := by
    apply h.trans
    simp only [hΩ, one_pow, mul_one, gaussianCost]
    ring_nf
    exact le_rfl
  apply hraw.trans
  calc
    _ ≤ (‖A₀‖ * ‖B‖) * (C * (S.card + 1) * Real.exp (-κ * n)) :=
      mul_le_mul_of_nonneg_left hcost (by positivity)
    _ ≤ (2 * ‖A‖ * ‖B‖) * (C * (S.card + 1) * Real.exp (-κ * n)) := by gcongr
    _ = _ := by ring

/-- A joint entry in the split basis is the expectation of two physical matrix units. -/
theorem inner_place_units {L q : ℕ} {S U : Finset (Sites[L])} (hSU : Disjoint S U)
    (Ω : EuclideanSpace ℂ (Sites[L] → Fin q))
    (i j : RegionConfig (Qudits (Sites[L]) q) S × RegionConfig (Qudits (Sites[L]) q) U) :
    ⟪Ω, toEuclideanCLM (𝕜 := ℂ)
      (place S (single j.1 i.1 1) * place U (single j.2 i.2 1)) Ω⟫_ℂ =
      (regionState Ω (S ∪ U)).submatrix (regionUnionEquiv hSU).symm (regionUnionEquiv hSU).symm
        i j := by
  classical
  rw [← place_union_kronecker hSU]
  let e := regionUnionEquiv (β := Qudits (Sites[L]) q) hSU
  change ⟪Ω, toEuclideanLin (place (S ∪ U) ((_ ⊗ₖ _).submatrix e e)) Ω⟫_ℂ = _
  rw [← trace_regionState_submatrix_mul, single_kronecker_single, one_mul, trace_mul_single]
  simp [e]

/-- A covariance bound for supported operators implies a full trace-norm product estimate.
The dimension factor for a qudit test is `q^(2*(|S|+|U|))`, independently of the ambient square. -/
theorem traceNorm_two_region_product_le_of_covariance {L q : ℕ} {S U : Finset (Sites[L])}
    (hSU : Disjoint S U) (Ω : EuclideanSpace ℂ (Sites[L] → Fin q)) {δ : ℝ}
    (hcov : ∀ (A B : Op[L,q]), A ∈ supportedOperators (Qudits (Sites[L]) q) S →
      B ∈ supportedOperators (Qudits (Sites[L]) q) U → ‖A‖ ≤ 1 → ‖B‖ ≤ 1 →
      ‖⟪Ω, toEuclideanCLM (𝕜 := ℂ) (A * B) Ω⟫_ℂ -
        ⟪Ω, toEuclideanCLM (𝕜 := ℂ) A Ω⟫_ℂ * ⟪Ω, toEuclideanCLM (𝕜 := ℂ) B Ω⟫_ℂ‖ ≤ δ) :
    traceNorm ((regionState Ω (S ∪ U)).submatrix (regionUnionEquiv hSU).symm
      (regionUnionEquiv hSU).symm - regionState Ω S ⊗ₖ regionState Ω U) ≤
      (q : ℝ) ^ (2 * (S.card + U.card)) * δ := by
  classical
  apply (BoundarySDP.traceNorm_le_card_sq_mul_of_entry_norm_le (ε := δ) _ ?_).trans_eq
  · simp [RegionConfig, Fintype.card_pi, ← pow_add, ← pow_mul, Nat.mul_comm]
  · intro i j
    let a := single j.1 i.1 (1 : ℂ)
    let b := single j.2 i.2 (1 : ℂ)
    have h := hcov (place S a) (place U b) (place_mem_supportedOperators _)
      (place_mem_supportedOperators _) ((norm_place_le _).trans (l2_opNorm_single_one _ _).le)
      ((norm_place_le _).trans (l2_opNorm_single_one _ _).le)
    rw [inner_place_units hSU Ω i j] at h
    change ‖_ - ⟪Ω, toEuclideanLin (place S a) Ω⟫_ℂ *
      ⟪Ω, toEuclideanLin (place U b) Ω⟫_ℂ‖ ≤ δ at h
    simp only [inner_place, a, b, trace_mul_single, MulOpposite.op_one, one_smul] at h
    exact h

/-- The reduced state of any two separated, possibly disconnected sets is exponentially
close in full trace norm to the tensor product of its own marginals. Constants are
uniform in the size of the open square. -/
theorem exists_open_square_marginal_clustering (r : ℕ) (J Δ : ℝ) (hJ : 0 < J) (hΔ : 0 < Δ) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧
    ∀ (L q : ℕ) {I : Type} [Fintype I] {T : I → Finset (Sites[L])}
      (Φ : Interaction (Qudits (Sites[L]) q) T), (∀ i, (Φ.term i).IsHermitian) →
      (∀ i, ∀ x ∈ T i, ∀ y ∈ T i, (squareLatticeGraph L L).edist x y ≤ r) →
      SquareInteractionStrengthLE Φ J → ∀ {E : ℝ}, IsGapped Φ.hamiltonian E Δ →
      ∀ (Ω : EuclideanSpace ℂ (Sites[L] → Fin q)), ‖Ω‖ = 1 →
      groundSpace Φ.hamiltonian E = Submodule.span ℂ {Ω} →
      ∀ (S U : Finset (Sites[L])) (hSU : Disjoint S U), ∀ n : ℕ, 1 ≤ n →
      (∀ x ∈ S, ∀ y ∈ U, (n : ℕ∞) ≤ (squareLatticeGraph L L).edist x y) →
      traceNorm ((regionState Ω (S ∪ U)).submatrix (regionUnionEquiv hSU).symm
        (regionUnionEquiv hSU).symm - regionState Ω S ⊗ₖ regionState Ω U) ≤
        (q : ℝ) ^ (2 * (S.card + U.card)) * (C * (S.card + 1) * Real.exp (-κ * n)) := by
  obtain ⟨C, κ, hC, hκ, hcluster⟩ := exists_open_square_connected_clustering r J Δ hJ hΔ
  refine ⟨C, κ, hC, hκ, ?_⟩
  intro L q I _ T Φ hHerm hdiam hstrength E hgap Ω hΩ hline S U hSU n hn hdist
  apply traceNorm_two_region_product_le_of_covariance hSU
  intro A B hA hB ha hb
  apply (hcluster L q Φ hHerm hdiam hstrength hgap Ω hΩ hline S U hSU n hn hdist
    A B hA hB).trans
  calc
    _ ≤ C * (S.card + 1) * 1 * 1 * Real.exp (-κ * n) := by gcongr
    _ = _ := by ring

end TNLean.PEPS.Approximation
