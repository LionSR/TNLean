/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Filtered.LocalSchedule
public import TNLean.PEPS.ParentHamiltonian.Filtered.ReflectionStates

/-!
# Local expectation values in a depth independent of the system size

The circuits of Ge, Molnár and Cirac, arXiv:1508.00570v2, Eq. (2), have a depth that grows with
`log N`, because the error is measured in the norm of the global state. If only the expectation
values of observables on at most `m` sites are of interest, one circuit of depth `O(Λ^{D+1})` with
`Λ = (1 + log(m/(δ ε))) / δ`, or `Λ = (1 + log(m/(δ ε))) / √δ` for reflections by a quantum walk,
gives all these expectation values within the error `ε ‖O‖`. The parent Hamiltonian of every set of
filters is assumed to have the gap `δ`, as in the source. This statement is not contained in the
source.

The error of a local expectation value has contributions from all steps of the circuit. The steps
near the backward light cone of the observable contribute their own errors. A step at distance `r`
from it contributes at most the influence of its filter on observables at distance `r`, which
decreases exponentially in `√δ r`. The number of filters at distance `r` grows polynomially, so that
the sum is bounded independently of `N`.

## Main results

* `CommutingFilters.exists_local_dependence` — a local expectation value is determined up to `ε` by
  the filters at distance `O((1 + log(m/(δ ε))) / √δ)`.
* `CommutingFilters.exists_local_preparation` — filtered states.
* `VertexBell.exists_local_preparation`, `Gibbs.exists_local_preparation` — injective PEPS and Gibbs
  states of commuting Hamiltonians.
* `Gibbs.exists_local_preparation_highTemperature` — no gap is assumed.
-/

@[expose] public section

open Matrix ManyBody QuantumCircuit
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace TNLean.PEPS

namespace CommutingFilters

/-- There is an order of the filters in which those in `F` come first. -/
private theorem exists_order {N : ℕ} (F : Finset (Fin N)) :
    ∃ (σ : Equiv.Perm (Fin N)) (k : ℕ), k ≤ N ∧ ∀ n : Fin N, σ n ∈ F ↔ (n : ℕ) < k := by
  classical
  let f : Fin N → ℕ := fun n ↦ if n ∈ F then 0 else 1
  let σ := Tuple.sort f
  have hmono : Monotone (f ∘ σ) := Tuple.monotone_sort f
  have h : ∃ k, ∀ n : Fin N, k ≤ (n : ℕ) → σ n ∉ F :=
    ⟨N, fun n hn ↦ absurd n.isLt (not_lt.mpr hn)⟩
  refine ⟨σ, Nat.find h, Nat.find_min' h fun n hn ↦ absurd n.isLt (not_lt.mpr hn), fun n ↦
    ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩⟩
  · by_contra h1
    exact Nat.find_spec h n (not_lt.mp h1) hn
  · have h1 := Nat.find_min h hn
    push Not at h1
    obtain ⟨n', hn', h2⟩ := h1
    have h3 := hmono (Fin.le_def.mpr hn')
    by_contra h4
    simp [f, h2, h4] at h3

private theorem norm_sub_le_sum {N : ℕ} {a : ℕ → ℂ} {b : Fin N → ℝ} (hb : ∀ n, 0 ≤ b n) {k : ℕ}
    (hstep : ∀ n : Fin N, k ≤ n → ‖a n - a (n + 1)‖ ≤ b n) (hkN : k ≤ N) :
    ‖a k - a N‖ ≤ ∑ n, b n := by
  have htel : ∀ i, k ≤ i → i ≤ N → ‖a k - a i‖ ≤
        ∑ n ∈ Finset.univ.filter fun n : Fin N ↦ (n : ℕ) < i, b n := by
    intro i hki
    induction i, hki using Nat.le_induction with
    | base =>
      intro _
      rw [sub_self, norm_zero]
      exact Finset.sum_nonneg fun n _ ↦ hb n
    | succ i hki ih =>
      intro hi
      let n : Fin N := ⟨i, hi⟩
      have e : (Finset.univ.filter fun m : Fin N ↦ (m : ℕ) < i + 1) =
          insert n (Finset.univ.filter fun m : Fin N ↦ (m : ℕ) < i) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, n, Fin.ext_iff]
        omega
      rw [e, Finset.sum_insert (by simp [n]), add_comm (b n)]
      exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
        (add_le_add (ih (Nat.le_of_succ_le hi)) (hstep n hki))
  exact (htel N hkN le_rfl).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n _ _ ↦ hb n)

/-- **Local expectation values depend on nearby filters only.** Let the parent Hamiltonian of every
set of filters have the gap `δ ≤ 1`, and let `O` be an observable on a set `R` of at most `m` sites.
If the set `F` contains all filters at distance at most `C (1 + log(m/(δ ε))) / √δ` from `R`, then
the expectation value of `O` in the filtered state agrees up to `ε ‖O‖` with that in the state in
which only the filters in `F` are used. The bound does not depend on the number of filters, and
this statement is not contained in arXiv:1508.00570v2. -/
theorem exists_local_dependence {q₀ : ℝ} (hq0 : 0 < q₀) (hq : q₀ ≤ 1) (κ D : ℕ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
      {X : V → Type} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
      {N : ℕ} {S : Fin N → Finset V} {T : E → Finset V}
      (G : SimpleGraph V) (_ : BoundedGeometry G S T κ) (_ : PolynomialGeometry G S κ D)
      (Q : CommutingFilters X S) (_ : Q.IsBounded q₀)
      (P : Interaction X T) (_ : ∀ e, (P.term e).PosSemidef) (_ : ∀ e, ‖P.term e‖ ≤ 1)
      (Ω : EuclideanSpace ℂ (Config X)) (_ : Ω ≠ 0)
      (_ : ∀ x : EuclideanSpace ℂ (Config X),
        (∀ e, P.term e *ᵥ x.ofLp = 0) ↔ x ∈ Submodule.span ℂ {Ω})
      (δ : ℝ) (_ : 0 < δ) (_ : δ ≤ 1)
      (_ : ∀ s, IsGapped ((Q.interpolate (onFilters s)).parent P).hamiltonian 0 δ)
      (m : ℕ) (_ : 1 ≤ m) (ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1)
      (R : Finset V) (_ : R.card ≤ m) (F : Finset (Fin N))
      (_ : ∀ n, ∀ x ∈ R, ∀ y ∈ S n, ∀ r : ℕ, G.edist x y ≤ r →
        (r : ℝ) ≤ C * ((1 + Real.log (m / (δ * ε))) / √δ) → n ∈ F),
      ∀ O ∈ supportedOperators X R,
        ‖⟪(Q.interpolate (onFilters F)).filteredState Ω, toEuclideanCLM (𝕜 := ℂ) O
            ((Q.interpolate (onFilters F)).filteredState Ω)⟫_ℂ -
          ⟪Q.filteredState Ω, toEuclideanCLM (𝕜 := ℂ) O (Q.filteredState Ω)⟫_ℂ‖ ≤ ε * ‖O‖ := by
  set J := ⌈3 / q₀⌉₊
  have hJ := Nat.le_ceil (3 / q₀)
  obtain ⟨C₁, hC₁, hs⟩ := exists_sweeps_local .walk hq0 hq κ D 0
    (C₀ := 2 * (32 * J * (κ * radiusRate κ ^ D * κ) : ℕ)) (by positivity)
  refine ⟨radiusRate κ * C₁, by unfold radiusRate; positivity, ?_⟩
  intro V E _ _ _ X _ _ N S T G hG hG' Q hQ P hP hP1 Ω hΩ hker δ hδ hδ1 hgap m hm ε hε hε1
    R hR F hF O hO
  have hg : 0 < q₀ ^ 2 * δ := by positivity
  obtain ⟨s, hs1, hsε, hsΛ⟩ := hs hδ hδ1 hm hε hε1
  obtain ⟨L, hsL, hL⟩ := exists_mul_influence_le .walk hq0 hq hδ hδ1 J κ N s (half_pos hε)
  obtain ⟨σ, k, hkN, hk⟩ := exists_order F
  let ψ : ℕ → EuclideanSpace ℂ (Config X) := fun k ↦ stateAt Q Ω (blockStage σ.symm k)
  have hψN : ψ N = Q.filteredState Ω := stateAt_blockStage_self Q σ.symm Ω
  have hψk : ψ k = (Q.interpolate (onFilters F)).filteredState Ω := by
    have h1 : (Finset.univ.filter fun i ↦ (σ.symm i : ℕ) < k) = F := by
      ext i
      rw [Finset.mem_filter, ← hk, Equiv.apply_symm_apply]
      exact and_iff_right (Finset.mem_univ i)
    simp only [ψ, blockStage_perm_eq_onFilters, h1]
    rfl
  set t := farInfluence S T G κ σ.symm .walk J q₀ (q₀ ^ 2 * δ) R s L
  have ht0 : ∀ n, 0 ≤ t n := farInfluence_nonneg .walk J q₀ hg.le R s L
  have hstep : ∀ n : Fin N, k ≤ n → ‖⟪ψ n, toEuclideanCLM (𝕜 := ℂ) O (ψ n)⟫_ℂ -
      ⟪ψ (n + 1), toEuclideanCLM (𝕜 := ℂ) O (ψ (n + 1))⟫_ℂ‖ ≤ t n * ‖O‖ := by
    intro n hn
    obtain ⟨τ, hsτ, hd, hle⟩ := exists_influence_le (G := G) (S := S) (T := T) (κ := κ)
      (b := σ.symm) .walk J q₀ hg.le R hsL n
    have hd' : Disjoint (nearRegion G S T (blockSupport S σ.symm n) (sweepRadius κ τ)) R := by
      refine hd.elim (fun h ↦ ?_) id
      rw [h]
      by_contra h1
      obtain ⟨x, hx, hxR⟩ := Finset.not_disjoint_iff.mp h1
      obtain ⟨y, hy, h2⟩ := exists_edist_le_of_mem_nearRegion hG le_rfl hx
      rw [blockSupport_perm] at hy
      refine absurd ((hk n).mp (hF (σ n) x hxR y hy (sweepRadius κ s + κ)
        (by rwa [SimpleGraph.edist_comm]) ?_)) (not_lt.mpr hn)
      have h3 : sweepRadius κ s + κ ≤ radiusRate κ * (s + 1) := by
        have : radiusRate κ * (s + 1) = sweepRadius κ s + κ +
            (4 * κ * (κ * κ + 1) + κ * s + 2 * s + 1) := by
          simp only [radiusRate, sweepRadius]; ring
        omega
      calc ((sweepRadius κ s + κ : ℕ) : ℝ) ≤ radiusRate κ * (s + 1) := by exact_mod_cast h3
        _ ≤ radiusRate κ * (C₁ * ((1 + Real.log (m / (δ * ε))) / √δ)) := by
          gcongr; exact hsΛ
        _ = _ := by ring
    refine (norm_expectation_switch_sub_le hQ hq .walk hG hP hP1 hΩ hker hg
      (isSwitch_perm hQ hq hP hΩ hker hδ.le σ n ?_ hJ) (hs1.trans hsτ) hd' hO).trans (by gcongr)
    rw [blockStage_perm_eq_onFilters]; exact hgap _
  have h := norm_sub_le_sum (a := fun n ↦ ⟪ψ n, toEuclideanCLM (𝕜 := ℂ) O (ψ n)⟫_ℂ)
    (b := fun n ↦ t n * ‖O‖) (fun n ↦ mul_nonneg (ht0 n) (norm_nonneg _)) hstep hkN
  simp only [← Finset.sum_mul] at h
  rw [hψN, hψk] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  set Θ := ∑ τ ∈ Finset.Ico s L, ((τ : ℝ) + 1) ^ D * sweepFactor .walk q₀ (q₀ ^ 2 * δ) κ ^ τ
  have hsum0 : 0 ≤ Θ := Finset.sum_nonneg fun t _ ↦ mul_nonneg (by positivity)
    (pow_nonneg (sweepFactor_nonneg _ _ hg.le _) _)
  have h1 : ((32 * J * (κ * radiusRate κ ^ D * κ) * R.card : ℕ) : ℝ) ≤
      (32 * J * (κ * radiusRate κ ^ D * κ) : ℕ) * m := by
    exact_mod_cast Nat.mul_le_mul_left _ hR
  have h2 := sum_farInfluence_le hG hG' (b := σ.symm) .walk J q₀ hg.le R s L
  have h3 := hsε L
  have h4 : (2 * (32 * J * (κ * radiusRate κ ^ D * κ) : ℕ) * m * Θ : ℝ) ≤ ε := by
    refine le_trans ?_ h3
    rw [pow_zero, mul_one]
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) ((one_le_div hδ).mpr hδ1)) hsum0
  have h5 := mul_le_mul_of_nonneg_right h1 hsum0
  linarith

/-- **Local expectation values in a depth independent of the system size.** Let the filters have
range at most `κ`, and let the parent Hamiltonian of every set of filters have the gap `δ ≤ 1`. One
circuit of depth `O(Λ^{D+1})` with `O(N Λ^{D+1})` two-site gates, where
`Λ = (1 + log(m/(δ ε))) / δ`, takes `Ω` to a state in which the expectation value of every
observable `O` on at most `m` sites agrees with that in the filtered state up to `ε ‖O‖`. For
reflections by a quantum walk `Λ = (1 + log(m/(δ ε))) / √δ`, the depth has the additional factor
`1 + log Λ`, and the number of ancilla qubits is `O(N Λ^{max(D, 1)})`. The constant `C` depends only
on the lower bound `q₀` of the filters, the geometry `κ`, `D` and the bound `d` of the local
dimensions. In particular the depth does not depend on `N`. This extends arXiv:1508.00570v2, Eq.
(2), and is not stated there. -/
theorem exists_local_preparation (μ : ReflectionMethod) {q₀ : ℝ} (hq0 : 0 < q₀) (hq : q₀ ≤ 1)
    (κ D : ℕ) {d : ℕ} (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧
    ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
      {X : V → Type} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
      {N : ℕ} {S : Fin N → Finset V} {T : E → Finset V}
      (G : SimpleGraph V) (_ : BoundedGeometry G S T κ) (_ : PolynomialGeometry G S κ D)
      (_ : ∀ n, ∀ x ∈ S n, ∀ y ∈ S n, G.edist x y ≤ κ)
      (_ : ∀ v, Fintype.card (X v) ≤ d) (Q : CommutingFilters X S) (_ : Q.IsBounded q₀)
      (P : Interaction X T) (_ : ∀ e, (P.term e).PosSemidef) (_ : ∀ e, ‖P.term e‖ ≤ 1)
      (Ω : EuclideanSpace ℂ (Config X)) (_ : ‖Ω‖ = 1)
      (_ : ∀ x : EuclideanSpace ℂ (Config X),
        (∀ e, P.term e *ᵥ x.ofLp = 0) ↔ x ∈ Submodule.span ℂ {Ω})
      (δ : ℝ) (_ : 0 < δ) (_ : δ ≤ 1)
      (_ : ∀ s, IsGapped ((Q.interpolate (onFilters s)).parent P).hamiltonian 0 δ)
      (m : ℕ) (_ : 1 ≤ m) (ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1)
      (Λ : ℝ) (_ : Λ = (1 + Real.log (m / (δ * ε))) / μ.rate δ),
      IsLocallyPreparedWithin Ω (Q.filteredState Ω) m ε
        (C * N * Λ ^ μ.qubitExponent D) (C * Λ ^ (D + 1) * μ.testFactor Λ)
        (C * N * Λ ^ (D + 1)) := by
  set J := ⌈3 / q₀⌉₊
  have hJ1 : 1 ≤ J := Nat.one_le_ceil_iff.mpr (by positivity)
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ1
  set e₃ := 2 * (radiusRate κ + κ) + κ
  set c₀ := (κ * radiusRate κ ^ D * κ) * (κ * (singleConst κ D * e₃ + 1) ^ D)
  obtain ⟨C₁, hC₁, hs⟩ := exists_sweeps_local μ hq0 hq κ D ((D + 1) * D)
    (C₀ := 2 * (32 * J * c₀ : ℕ)) (by positivity)
  obtain ⟨C₂, hC₂, h⟩ := exists_local_preparation_of_schedule μ hq0 hq κ D (singleConst κ D) hd hC₁
  set c := (singleConst κ D * C₁ ^ D : ℝ) with hcdef
  have hc : 0 ≤ c := by positivity
  refine ⟨C₂ * (c + 1) * (J + 1), by positivity, ?_⟩
  intro V E _ _ _ X _ _ N S T G hG hG' hS hX Q hQ P hP hP1 Ω hΩ hker δ hδ hδ1 hgap m hm ε hε hε1
    Λ hΛe
  obtain ⟨s, hs1, hsε, hsΛ⟩ := hs hδ hδ1 hm hε hε1
  rw [← hΛe] at hsΛ
  have hΛ : 1 ≤ Λ := by
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h1 : δ * ε ≤ 1 := (mul_le_of_le_one_left hε.le hδ1).trans hε1
    rw [hΛe, one_le_div (μ.rate_pos hδ)]
    linarith [μ.rate_le_one hδ1,
      Real.log_nonneg ((one_le_div (mul_pos hδ hε)).mpr (h1.trans hm'))]
  obtain ⟨σ, col, hsch⟩ := exists_isSchedule_single (D := D) hQ hq hG hG' hP
    (by rintro rfl; simp at hΩ) hker hδ.le hgap (Nat.le_ceil (3 / q₀)) s
  have ht := μ.one_le_testFactor hΛ
  have hχ : (singleColours κ D s : ℝ) ≤ c * Λ ^ D := by
    calc (singleColours κ D s : ℝ) ≤ singleConst κ D * ((s : ℝ) + 1) ^ D := by
          exact_mod_cast singleColours_le κ D s
      _ ≤ singleConst κ D * (C₁ * Λ) ^ D := by gcongr
      _ = _ := by rw [mul_pow, hcdef]; ring
  -- the diameter of the light cones
  set a := 2 * (sweepRadius κ s + κ) + κ with ha
  have hdiam : ∀ k, ∀ x ∈ nearRegion G S T (blockSupport S σ.symm k) (sweepRadius κ s),
      ∀ y ∈ nearRegion G S T (blockSupport S σ.symm k) (sweepRadius κ s),
        G.edist x y ≤ a := fun k x hx y hy ↦ by
    obtain ⟨u, hu, hux⟩ := exists_edist_le_of_mem_nearRegion hG le_rfl hx
    obtain ⟨w, hw, hwy⟩ := exists_edist_le_of_mem_nearRegion hG le_rfl hy
    rw [blockSupport_perm] at hu hw
    have h5 : G.edist x y ≤ (sweepRadius κ s + κ : ℕ) + ((κ : ℕ) + (sweepRadius κ s + κ : ℕ)) :=
      (G.edist_triangle (v := u)).trans (add_le_add (by rwa [SimpleGraph.edist_comm])
        ((G.edist_triangle (v := w)).trans (add_le_add (hS _ u hu w hw) hwy)))
    refine h5.trans (by rw [ha]; exact_mod_cast (by omega))
  have hZ : singleColours κ D s * a + 1 ≤ (singleConst κ D * e₃ + 1) * (s + 1) ^ (D + 1) := by
    have h5 : a ≤ e₃ * (s + 1) := by
      have : e₃ * (s + 1) = a + (2 * (κ * s + 2 * s + 1 + 4 * κ * (κ * κ + 1) + κ * s + κ) +
          κ * s) := by
        simp only [ha, e₃, sweepRadius, radiusRate]; ring
      omega
    calc _ ≤ (singleConst κ D * (s + 1) ^ D) * (e₃ * (s + 1)) + (s + 1) ^ (D + 1) :=
          Nat.add_le_add (Nat.mul_le_mul (singleColours_le κ D s) h5)
            (Nat.one_le_pow _ _ (Nat.succ_pos s))
      _ = _ := by ring
  refine (h hG hG' hX hQ hP hP1 hΩ hker hδ hδ1 hsch hs1
    (fun _ ↦ (singleTerms_le_singleColours κ D s).trans (singleColours_le κ D s)) hΛ hsΛ
    (sum_singleTerms_le κ D N hsΛ) hdiam hε fun L ↦ ?_).mono ?_ ?_ ?_
  · refine le_trans ?_ (hsε L)
    refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun t _ ↦ mul_nonneg (by positivity)
      (pow_nonneg (sweepFactor_nonneg _ _ (by positivity) _) _))
    have h6 : 32 * J * (κ * radiusRate κ ^ D * κ) *
        (m * (κ * (singleColours κ D s * a + 1) ^ D)) ≤
          32 * J * c₀ * m * (s + 1) ^ ((D + 1) * D) := by
      refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left hZ D)))).trans (le_of_eq ?_)
      simp only [c₀, mul_pow, ← pow_mul]; ring
    have h7 : ((32 * J * (κ * radiusRate κ ^ D * κ) *
        (m * (κ * (singleColours κ D s * a + 1) ^ D)) : ℕ) : ℝ) ≤
          (32 * J * c₀ : ℕ) * m * ((s : ℝ) + 1) ^ ((D + 1) * D) := by exact_mod_cast h6
    calc _ ≤ 2 * ((32 * J * c₀ : ℕ) * m * ((s : ℝ) + 1) ^ ((D + 1) * D)) := by gcongr
      _ = 2 * (32 * J * c₀ : ℕ) * m * 1 * ((s : ℝ) + 1) ^ ((D + 1) * D) := by ring
      _ ≤ _ := by gcongr; exact (one_le_div hδ).mpr hδ1
  · refine (mul_le_mul_of_nonneg_left (μ.qubits_le D hΛ hc (Nat.cast_nonneg N)) hC₂.le).trans ?_
    calc _ = C₂ * (c + 1) * 1 * N * Λ ^ μ.qubitExponent D := by ring
      _ ≤ _ := by gcongr; linarith
  · calc _ ≤ C₂ * ((c * Λ ^ D) * (J * (Λ * μ.testFactor Λ))) := by gcongr
      _ = C₂ * c * J * Λ ^ (D + 1) * μ.testFactor Λ := by rw [pow_succ]; ring
      _ ≤ _ := by gcongr <;> linarith
  · calc _ = C₂ * c * J * N * Λ ^ (D + 1) := by rw [pow_succ]; ring
      _ ≤ _ := by gcongr <;> linarith

open Bell in
/-- **Local expectation values for filtered Bell pairs** in depth `O(Λ^{D+1})`, `Λ = (1 + log(m/(δ
ε))) / r(δ)` with the rate `r(δ) = δ` or `√δ` of the reflections, if the parent Hamiltonians of all
nonempty sets of filters have the gap `δ`. The depth does not depend on the number of filters. -/
theorem exists_local_bell_preparation (μ : ReflectionMethod) {q₀ : ℝ} (hq0 : 0 < q₀)
    (hq : q₀ ≤ 1) (κ D : ℕ) {d : ℕ} [NeZero d] : ∃ C : ℝ, 0 < C ∧
    ∀ {E : Type} [Fintype E] [DecidableEq E] {N : ℕ}
      {S : Fin N → Finset ((E × Bool) ⊕ Empty)}
      (G : SimpleGraph ((E × Bool) ⊕ Empty)) (_ : BoundedGeometry G S (pair Empty) κ)
      (_ : PolynomialGeometry G S κ D)
      (_ : ∀ n, ∀ x ∈ S n, ∀ y ∈ S n, G.edist x y ≤ κ)
      (Q : CommutingFilters (fun _ : (E × Bool) ⊕ Empty ↦ Fin d) S) (_ : Q.IsBounded q₀)
      (δ : ℝ) (_ : 0 < δ) (_ : δ ≤ 1)
      (_ : ∀ s : Finset (Fin N), s.Nonempty → IsGapped
        ((Q.interpolate (onFilters s)).parent (constraints E Empty d)).hamiltonian 0 δ)
      (m : ℕ) (_ : 1 ≤ m) (ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1)
      (Λ : ℝ) (_ : Λ = (1 + Real.log (m / (δ * ε))) / μ.rate δ),
      IsLocallyPreparedWithin (bellState E d) (Q.filteredState (bellState E d)) m ε
        (C * N * Λ ^ μ.qubitExponent D) (C * Λ ^ (D + 1) * μ.testFactor Λ)
        (C * N * Λ ^ (D + 1)) := by
  obtain ⟨C, hC, h⟩ := exists_local_preparation μ hq0 hq κ D
    (d := d) (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))
  refine ⟨C, hC, ?_⟩
  intro E _ _ N S G hG hG' hS Q hQ δ hδ hδ1 hgap m hm ε hε hε1 Λ hΛ
  refine h G hG hG' hS (fun _ ↦ (Fintype.card_fin d).le) Q hQ (constraints E Empty d)
    constraints_positive constraints_norm_le (bellState E d) bellState_norm
    constraints_kernel_eq_span δ hδ hδ1 (fun s ↦ ?_) m hm ε hε hε1 Λ hΛ
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [onFilters_empty]
    exact Q.bell_isGapped_unfiltered.mono hδ1
  · exact hgap s hs

end CommutingFilters

namespace VertexBell

open CommutingFilters

/-- **Local expectation values for injective PEPS** in depth `O(Λ^{D+1})`, `Λ = (1 + log(m/(δ ε))) /
r(δ)` with the rate `r(δ) = δ` or `√δ` of the reflections, if the parent Hamiltonians of all
nonempty sets of filters have the gap `δ`. The depth does not depend on the number of vertices. -/
theorem exists_local_preparation (μ : ReflectionMethod) {q₀ : ℝ} (hq0 : 0 < q₀)
    (hq1 : q₀ ≤ 1) (κ D : ℕ) {d : ℕ} [NeZero d] : ∃ C : ℝ, 0 < C ∧
    ∀ {V : Type} [Fintype V] [LinearOrder V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
      (_ : ∀ v r, (ball Γ v r).card ≤ κ * (r + 1) ^ D) (A : Tensor Γ d)
      (hA : IsVertexInjective A) (_ : ∀ e, 0 < A.bondDim e)
      (_ : ∀ v, q₀ • 1 ≤ Polar.scale A v • Polar.weight A v) {N : ℕ} (σ : Fin N ≃ V)
      (δ : ℝ) (_ : 0 < δ) (_ : δ ≤ 1)
      (_ : ∀ s : Finset (Fin N), s.Nonempty → IsGapped (((filters A hA σ).interpolate
        (onFilters s)).parent (constraints A)).hamiltonian 0 δ)
      (m : ℕ) (_ : 1 ≤ m) (ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1)
      (Λ : ℝ) (_ : Λ = (1 + Real.log (m / (δ * ε))) / μ.rate δ),
      ∃ φ, embedding A φ = ((‖pepsVector A‖⁻¹ : ℝ) : ℂ) • pepsVector A ∧
        IsLocallyPreparedWithin (bellState A) φ m ε
          (C * N * Λ ^ μ.qubitExponent D) (C * Λ ^ (D + 1) * μ.testFactor Λ)
          (C * N * Λ ^ (D + 1)) := by
  obtain ⟨C, hC, h⟩ := CommutingFilters.exists_local_preparation μ hq0 hq1
    (κ * 2 ^ D + 2) D (d := d) (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))
  refine ⟨C, hC, ?_⟩
  intro V _ _ Γ _ hball A hA hD hq N σ δ hδ hδ1 hgap m hm ε hε hε1 Λ hΛ
  refine ⟨_, embedding_filteredState A hA σ hD, h Γ (boundedGeometry σ hball)
    (polynomialGeometry σ hball) (fun n x hx y hy ↦ by
      rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy, SimpleGraph.edist_self]
      exact zero_le) (Polar.virtual_dimension_le A hA) _
    (filters_isBounded A hA σ hq0 hq) (constraints A) (constraints_positive A)
    (constraints_norm_le A) (bellState A) (bellState_norm A hD) (constraints_kernel_eq_span A hD)
    δ hδ hδ1 (fun s ↦ ?_) m hm ε hε hε1 Λ hΛ⟩
  rcases s.eq_empty_or_nonempty with rfl | hs
  · have h1 : (((filters A hA σ).interpolate (onFilters ∅)).parent
        (constraints A)).hamiltonian = (constraints A).hamiltonian := by
      rw [onFilters_empty]
      exact Finset.sum_congr rfl fun e _ ↦ parent_prefixStage_zero _ _ e
    rw [h1]
    exact (isGapped_sum A hD).mono hδ1
  · exact hgap s hs

end VertexBell

namespace Gibbs

open CommutingFilters Bell

/-- **Local expectation values for Gibbs states** of commuting Hamiltonians in depth `O(Λ^{D+1})`,
`Λ = (1 + log(m/(δ ε))) / r(δ)` with the rate `r(δ) = δ` or `√δ` of the reflections, if the parent
Hamiltonians of all nonempty sets of filters have the gap `δ`. The depth does not depend on the
number of terms. -/
theorem exists_local_preparation (μ : ReflectionMethod) {β : ℝ} (hβ : 0 ≤ β)
    (κ D : ℕ) {d : ℕ} [NeZero d] : ∃ C : ℝ, 0 < C ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {N : ℕ} {S : Fin N → Finset V}
      (G : SimpleGraph ((V × Bool) ⊕ Empty))
      (_ : BoundedGeometry G (fun i ↦ (S i).map (systemSite V)) (pair Empty) κ)
      (_ : PolynomialGeometry G (fun i ↦ (S i).map (systemSite V)) κ D)
      (_ : ∀ n, ∀ x ∈ (S n).map (systemSite V), ∀ y ∈ (S n).map (systemSite V), G.edist x y ≤ κ)
      (Φ : Interaction (fun _ : V ↦ Fin d) S) (hΦ : ∀ i, (Φ.term i).IsHermitian)
      (_ : ∀ i, ‖Φ.term i‖ ≤ 1) (hc : ∀ i j, Commute (Φ.term i) (Φ.term j))
      (δ : ℝ) (_ : 0 < δ) (_ : δ ≤ 1)
      (_ : ∀ s : Finset (Fin N), s.Nonempty → IsGapped (((filters β Φ hΦ hc).interpolate
        (onFilters s)).parent (constraints V Empty d)).hamiltonian 0 δ)
      (m : ℕ) (_ : 1 ≤ m) (ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1)
      (Λ : ℝ) (_ : Λ = (1 + Real.log (m / (δ * ε))) / μ.rate δ),
      ∃ φ, systemMarginal φ = density β Φ.hamiltonian ∧
        IsLocallyPreparedWithin (bellState V d) φ m ε
          (C * N * Λ ^ μ.qubitExponent D) (C * Λ ^ (D + 1) * μ.testFactor Λ)
          (C * N * Λ ^ (D + 1)) := by
  obtain ⟨C, hC, h⟩ := exists_local_bell_preparation μ (Real.exp_pos (-β))
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hβ)) κ D (d := d)
  refine ⟨C, hC, ?_⟩
  intro V _ _ N S G hG hG' hS Φ hΦ hΦ1 hc δ hδ hδ1 hgap m hm ε hε hε1 Λ hΛ
  exact ⟨_, systemMarginal_filteredState hΦ hc,
    h G hG hG' hS _ (filters_isBounded hΦ hc hβ hΦ1) δ hδ hδ1 hgap m hm ε hε hε1 Λ hΛ⟩

/-- **Local expectation values for Gibbs states at high temperature.** If `β` is below a constant
that depends only on the geometry, one circuit of depth `O(Λ^{D+1})` with `Λ = 1 + log(m/ε)`, up to
the factor `1 + log Λ` for reflections by a quantum walk, gives the expectation values of all
observables on at most `m` sites in a purification of the Gibbs state up to `ε ‖O‖`. No gap is
assumed, and the depth does not depend on the number `N` of terms. -/
theorem exists_local_preparation_highTemperature (κ D : ℕ) {d : ℕ} [NeZero d] :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ (μ : ReflectionMethod) {β : ℝ}, 0 ≤ β → β ≤ β₀ → ∃ C : ℝ, 0 < C ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {N : ℕ} {S : Fin N → Finset V}
      (G : SimpleGraph ((V × Bool) ⊕ Empty))
      (_ : BoundedGeometry G (fun i ↦ (S i).map (systemSite V)) (pair Empty) κ)
      (_ : PolynomialGeometry G (fun i ↦ (S i).map (systemSite V)) κ D)
      (_ : ∀ n, ∀ x ∈ (S n).map (systemSite V), ∀ y ∈ (S n).map (systemSite V), G.edist x y ≤ κ)
      (Φ : Interaction (fun _ : V ↦ Fin d) S) (_ : ∀ i, (Φ.term i).IsHermitian)
      (_ : ∀ i, ‖Φ.term i‖ ≤ 1) (_ : ∀ i j, Commute (Φ.term i) (Φ.term j))
      (m : ℕ) (_ : 1 ≤ m) (ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1) (Λ : ℝ) (_ : Λ = 1 + Real.log (m / ε)),
      ∃ φ, systemMarginal φ = density β Φ.hamiltonian ∧
        IsLocallyPreparedWithin (bellState V d) φ m ε
          (C * N * Λ ^ μ.qubitExponent D) (C * Λ ^ (D + 1) * μ.testFactor Λ)
          (C * N * Λ ^ (D + 1)) := by
  obtain ⟨β₀, hβ₀, hgap⟩ := exists_isGapped κ D (d := d)
  refine ⟨β₀, hβ₀, fun μ {β} hβ hβ1 ↦ ?_⟩
  obtain ⟨C, hC, h⟩ := exists_local_preparation μ hβ κ D (d := d)
  refine ⟨C * 4 ^ μ.qubitExponent D + 3 * C * 4 ^ (D + 1), by positivity, ?_⟩
  intro V _ _ N S G hG hG' hS Φ hΦ hΦ1 hc m hm ε hε hε1 Λ hΛ
  obtain ⟨φ, hφ, hp⟩ := h G hG hG' hS Φ hΦ hΦ1 hc (1 / 2) one_half_pos (by norm_num)
    (fun s _ ↦ hgap G hG hG' Φ hΦ hΦ1 hc hβ hβ1 (onFilters s)) m hm ε hε hε1 _ rfl
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hl : 0 ≤ Real.log (m / ε) := Real.log_nonneg ((one_le_div hε).mpr (hε1.trans hm'))
  have hΛ1 : 1 ≤ Λ := by linarith
  have hr0 := μ.rate_pos (show (0 : ℝ) < 1 / 2 by norm_num)
  have hr := μ.le_rate (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hr1 := μ.rate_le_one (show (1 / 2 : ℝ) ≤ 1 by norm_num)
  have h0 : Real.log (m / (1 / 2 * ε)) = Real.log 2 + Real.log (m / ε) := by
    rw [← Real.log_mul two_ne_zero (by positivity)]; congr 1; field_simp
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hl3 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  set y := (1 + Real.log (m / (1 / 2 * ε))) / μ.rate (1 / 2)
  have h1 : 1 ≤ y := (one_le_div hr0).mpr (by linarith)
  have h2 : y ≤ 4 * Λ := by rw [div_le_iff₀ hr0]; nlinarith
  have ht := μ.one_le_testFactor hΛ1
  refine ⟨φ, hφ, hp.mono ?_ ?_ ?_⟩
  · calc _ ≤ C * N * (4 * Λ) ^ μ.qubitExponent D := by gcongr
      _ = C * 4 ^ μ.qubitExponent D * N * Λ ^ μ.qubitExponent D := by rw [mul_pow]; ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  · calc _ ≤ C * (4 * Λ) ^ (D + 1) * (3 * μ.testFactor Λ) := by
          gcongr ?_ * ?_
          · exact zero_le_one.trans (μ.one_le_testFactor h1)
          · gcongr
          · exact μ.testFactor_four_le hΛ1 h1 h2
      _ = 3 * C * 4 ^ (D + 1) * Λ ^ (D + 1) * μ.testFactor Λ := by rw [mul_pow]; ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)
  · calc _ ≤ C * N * (4 * Λ) ^ (D + 1) := by gcongr
      _ = C * 4 ^ (D + 1) * N * Λ ^ (D + 1) := by rw [mul_pow]; ring
      _ ≤ _ := by
        gcongr
        have h3 : 0 ≤ C * 4 ^ μ.qubitExponent D := by positivity
        have h4 : 0 ≤ C * 4 ^ (D + 1) := by positivity
        linarith

end Gibbs

end TNLean.PEPS
