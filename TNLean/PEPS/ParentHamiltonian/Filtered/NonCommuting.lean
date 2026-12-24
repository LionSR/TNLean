/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.Calculus.LinearEvolution
public import QICLean.Circuit.Protocol.ProductFormulaEvolution
public import QICLean.ManyBody.Hamiltonian.HighTemperature.AdiabaticPath
public import TNLean.PEPS.ParentHamiltonian.Filtered.CircuitGibbs

/-!
# Gibbs states of non-commuting Hamiltonians at high temperature

Ge, Molnár and Cirac, [arXiv:1508.00570v2](https://arxiv.org/pdf/1508.00570), Supplemental
Material, "Gibbs state preparation in the non-commuting case for high temperatures". The parent
Hamiltonian `G^{nl} = ∑_μ e^{βH/2} P_μ e^{-βH} P_μ e^{βH/2}` is replaced by its cluster expansion
`G^r` with `r = O(log N)`. The algorithm prepares the ground state of `G^r(0) = ∑_μ P_μ`, a product
of Bell pairs, and evolves it adiabatically along `G^r(sβ)`, `0 ≤ s ≤ 1`. The evolution takes
polynomial time, and a product formula turns it into a circuit of polynomial size without ancillas.

## Main results

* `HighTemperature.exists_preparation` — the algorithm for projections on disjoint regions.
* `Gibbs.exists_preparation_nonCommuting` — a purification of the Gibbs state.
-/

@[expose] public section

open Matrix ManyBody NormedSpace QuantumCircuit
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

namespace TNLean.PEPS

namespace HighTemperature

open ManyBody.HighTemperature ClusterExpansion CommutingFilters

section Constants

/-- `Y(ℓ) = 2 ⌈72 ℓ⌉`, a bound for `2^r` at the order `r = ⌈log₂ ⌈72 ℓ⌉⌉` of the truncation. -/
def scale (ℓ : ℝ) : ℝ := 2 * (⌈72 * ℓ⌉₊ : ℝ)

/-- The bound for the number of clusters. -/
def clusterCount (j : ℕ) (ℓ : ℝ) : ℝ := ℓ * (scale ℓ * scale ℓ ^ j)

/-- The bound for the sum of the norms of the terms of `G^r`. -/
def strength (j : ℕ) (ℓ : ℝ) : ℝ := clusterCount j ℓ * scale ℓ ^ 7

/-- The constant of the adiabatic theorem. -/
def adiabaticConstant (j : ℕ) (ℓ : ℝ) : ℝ :=
  4 * (8 * (strength j ℓ * (4 * scale ℓ)) + 4 * (strength j ℓ * (4 * scale ℓ) ^ 2)) +
    448 * (strength j ℓ * (4 * scale ℓ)) ^ 2

/-- The time of the evolution. -/
def runtime (j : ℕ) (ℓ : ℝ) : ℝ := 6 * ℓ * adiabaticConstant j ℓ + 1

/-- The number of steps of the product formula. -/
def steps (j : ℕ) (ℓ : ℝ) : ℕ :=
  ⌈runtime j ℓ * strength j ℓ + 3 * ℓ * (runtime j ℓ * (strength j ℓ * (4 * scale ℓ)) +
    2 * (runtime j ℓ * strength j ℓ) ^ 2)⌉₊ + 1

/-- The number of gates for one term of `G^r`. -/
def termGates (κ d j' : ℕ) (ℓ : ℝ) : ℝ := 6 * ((2 * d) ^ (2 * κ) * scale ℓ ^ (j' * (2 * κ)))

variable (j : ℕ)

theorem polynomial_scale : HasPolynomialGrowth scale :=
  (HasPolynomialGrowth.const zero_le_two).mul
    ((HasPolynomialGrowth.const (by norm_num)).mul .id).natCeil

theorem polynomial_clusterCount : HasPolynomialGrowth (clusterCount j) :=
  HasPolynomialGrowth.id.mul (polynomial_scale.mul (polynomial_scale.pow j))

theorem polynomial_strength : HasPolynomialGrowth (strength j) :=
  (polynomial_clusterCount j).mul (polynomial_scale.pow 7)

theorem polynomial_rate : HasPolynomialGrowth fun ℓ ↦ 4 * scale ℓ :=
  (HasPolynomialGrowth.const (by norm_num)).mul polynomial_scale

theorem polynomial_adiabaticConstant : HasPolynomialGrowth (adiabaticConstant j) := by
  have h1 := (polynomial_strength j).mul polynomial_rate
  exact ((HasPolynomialGrowth.const (by norm_num)).mul
    (((HasPolynomialGrowth.const (by norm_num)).mul h1).add
      ((HasPolynomialGrowth.const (by norm_num)).mul
        ((polynomial_strength j).mul (polynomial_rate.pow 2))))).add
    ((HasPolynomialGrowth.const (by norm_num)).mul (h1.pow 2))

theorem polynomial_runtime : HasPolynomialGrowth (runtime j) :=
  (((HasPolynomialGrowth.const (by norm_num)).mul .id).mul (polynomial_adiabaticConstant j)).add
    (.const zero_le_one)

theorem polynomial_steps : HasPolynomialGrowth fun ℓ ↦ (steps j ℓ : ℝ) := by
  have h1 := (polynomial_runtime j).mul (polynomial_strength j)
  have h2 := ((h1.add (((HasPolynomialGrowth.const (by norm_num : (0 : ℝ) ≤ 3)).mul .id).mul
    (((polynomial_runtime j).mul ((polynomial_strength j).mul polynomial_rate)).add
      ((HasPolynomialGrowth.const zero_le_two).mul (h1.pow 2))))).natCeil).add
    (.const zero_le_one)
  exact h2.mono (fun _ _ ↦ Nat.cast_nonneg _) fun ℓ _ ↦ by rw [steps]; push_cast; exact le_rfl

theorem polynomial_termGates (κ d j' : ℕ) : HasPolynomialGrowth (termGates κ d j') :=
  (HasPolynomialGrowth.const (by norm_num)).mul
    ((HasPolynomialGrowth.const (by positivity)).mul (polynomial_scale.pow _))

/-- An order `r` of the truncation with `72 ℓ ≤ 2^r ≤ Y(ℓ)`. -/
theorem exists_order {ℓ : ℝ} (hℓ : 1 ≤ ℓ) :
    ∃ r : ℕ, 0 < r ∧ 72 * ℓ ≤ 2 ^ r ∧ (2 : ℝ) ^ r ≤ scale ℓ := by
  set m := ⌈72 * ℓ⌉₊ with hm
  have hm72 : 72 * ℓ ≤ m := Nat.le_ceil _
  have hm1 : 1 < m := by
    have : (1 : ℝ) < m := by linarith
    exact_mod_cast this
  have h2 : 0 < Nat.clog 2 m := Nat.clog_pos one_lt_two hm1
  refine ⟨Nat.clog 2 m, h2, hm72.trans ?_, ?_⟩
  · exact_mod_cast Nat.le_pow_clog one_lt_two m
  have h1 := Nat.pow_pred_clog_lt_self 2 hm1
  have h3 : 2 ^ Nat.clog 2 m ≤ 2 * m := by
    obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero h2.ne'
    rw [hr', Nat.pred_succ] at h1
    rw [hr', pow_succ]; omega
  calc (2 : ℝ) ^ Nat.clog 2 m = ((2 ^ Nat.clog 2 m : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast h3
    _ = scale ℓ := by push_cast; rfl

theorem natCast_pow_le_scale_pow {ℓ : ℝ} {r : ℕ} (hr : (2 : ℝ) ^ r ≤ scale ℓ) {a p q : ℕ}
    (ha : a ≤ 2 ^ p) (hq : q ≤ r) : (a : ℝ) ^ q ≤ scale ℓ ^ p := by
  calc (a : ℝ) ^ q ≤ (2 ^ p) ^ q := by gcongr; exact_mod_cast ha
    _ ≤ (2 ^ p) ^ r := pow_le_pow_right₀ (one_le_pow₀ one_le_two) hq
    _ = (2 ^ r) ^ p := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ scale ℓ ^ p := by gcongr

theorem natCast_le_scale {ℓ : ℝ} {r : ℕ} (hr : (2 : ℝ) ^ r ≤ scale ℓ) : (r : ℝ) ≤ scale ℓ := by
  refine le_trans ?_ hr
  exact_mod_cast Nat.lt_two_pow_self.le

theorem card_clusters_le_clusterCount {V I E : Type*} [DecidableEq V] [Fintype I] [DecidableEq I]
    [Fintype E] [DecidableEq E] {T : I → Finset V} {B : E → Finset V} {Δ : ℕ}
    (hΔ : ∀ v, (graph T B).degree v ≤ Δ) {ℓ : ℝ} (hN : (Fintype.card E : ℝ) ≤ ℓ) {r : ℕ}
    (hr : (2 : ℝ) ^ r ≤ scale ℓ) :
    ((clusters T B r).card : ℝ) ≤ clusterCount (Nat.clog 2 (Δ ^ 2 + 1)) ℓ := by
  have hY0 : 0 ≤ scale ℓ := (by positivity : (0 : ℝ) ≤ 2 ^ r).trans hr
  have h1 : ((clusters T B r).card : ℝ) ≤
      Fintype.card E * ∑ q ∈ Finset.range r, ((Δ ^ 2 : ℕ) : ℝ) ^ q := by
    exact_mod_cast card_clusters_le hΔ r
  refine h1.trans ?_
  have h2 : ∑ q ∈ Finset.range r, ((Δ ^ 2 : ℕ) : ℝ) ^ q ≤
      scale ℓ * scale ℓ ^ Nat.clog 2 (Δ ^ 2 + 1) := by
    refine (Finset.sum_le_sum fun q hq ↦ natCast_pow_le_scale_pow hr
      ((Nat.le_succ _).trans (Nat.le_pow_clog one_lt_two _))
        (Finset.mem_range.mp hq).le).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (natCast_le_scale hr) (by positivity)
  exact mul_le_mul hN h2 (by positivity) ((Nat.cast_nonneg _).trans hN)

end Constants

/-- **The preparation algorithm at high temperature**, arXiv:1508.00570v2, Supplemental Material,
section on the non-commuting case. Let `H` be a sum of Hermitian terms of norm at most `1` which
need not commute, and let `P_μ` be projections on disjoint regions with the unique common zero
vector `v₀`. If the overlap graph of the supports has degree at most `Δ`, all supports have at most
`κ` sites of dimension at most `d`, and `t` is below a constant depending on `Δ`, then the
normalized vector `e^{-tH} v₀` is prepared from `v₀` within the error `ε` by a circuit of size
polynomial in `N/ε`, where `N` is the number of the projections. No ancillas are used. -/
theorem exists_preparation (Δ κ d : ℕ) (hd : 1 ≤ d) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ {V : Type} {I E : Type*} [Fintype V] [DecidableEq V] {X : V → Type} [∀ v, Fintype (X v)]
      [∀ v, DecidableEq (X v)] {T : I → Finset V} {B : E → Finset V}
      [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E] [Nonempty E]
      (Φ : Interaction X T) (P : Interaction X B)
      (_ : ∀ i, (Φ.term i).IsHermitian) (_ : ∀ i, ‖Φ.term i‖ ≤ 1)
      (_ : ∀ e, IsStarProjection (P.term e)) (_ : ∀ e f, e ≠ f → Disjoint (B e) (B f))
      (_ : ∀ v, (graph T B).degree v ≤ Δ) (_ : ∀ v, Fintype.card (X v) ≤ d)
      (_ : ∀ i, (T i).card ≤ κ) (_ : ∀ e, (B e).card ≤ κ) (_ : ∀ e, (B e).Nonempty)
      {v₀ : EuclideanSpace ℂ (Config X)} (_ : ‖v₀‖ = 1)
      (_ : ∀ x : EuclideanSpace ℂ (Config X),
        (∀ e, P.term e *ᵥ x.ofLp = 0) ↔ x ∈ Submodule.span ℂ {v₀})
      {t : ℝ} (_ : 0 ≤ t) (_ : t ≤ t₀) {ε : ℝ} (_ : 0 < ε) (_ : ε ≤ 1),
      IsPreparedWithin v₀ (filteredVector Φ t v₀) ε 0 (C * (Fintype.card E / ε) ^ k)
        (C * (Fintype.card E / ε) ^ k) := by
  classical
  obtain ⟨t₀, ht₀, ht₀1, hadi⟩ := exists_phase_norm_sub_le Δ
  set j := Nat.clog 2 (Δ ^ 2 + 1)
  set j' := Nat.clog 2 (2 * d)
  obtain ⟨C, k, hC, hCk⟩ := ((polynomial_steps j).mul
    ((polynomial_clusterCount j).mul (polynomial_termGates κ d j'))).exists_pos
  refine ⟨t₀, ht₀, C, k, hC, ?_⟩
  intro V I E _ _ X _ _ T B _ _ _ _ _ Φ P hΦ hΦ1 hP hB hΔ hX hTκ hBκ hBne v₀ hv₀ hker t ht htt ε hε
    hε1
  set N := Fintype.card E
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Fintype.card_pos (α := E)
  set ℓ : ℝ := N / ε with hℓdef
  have hℓ : 1 ≤ ℓ := (one_le_div hε).mpr (hε1.trans hN)
  have hNℓ : (N : ℝ) ≤ ℓ := le_div_self (by linarith) hε hε1
  have hεℓ : 1 ≤ ε * ℓ := by rw [hℓdef, mul_div_cancel₀ _ hε.ne']; exact hN
  -- the order of the truncation
  obtain ⟨r, hr0, hr1, hr2⟩ := exists_order hℓ
  set Y := scale ℓ with hY
  have hY1 : 1 ≤ Y := (one_le_pow₀ one_le_two).trans hr2
  have hY0 : 0 ≤ Y := by linarith
  have hrY : (r : ℝ) ≤ Y := natCast_le_scale hr2
  have hpow : ∀ {a p : ℕ}, a ≤ 2 ^ p → ∀ q ≤ r, (a : ℝ) ^ q ≤ Y ^ p :=
    fun ha _ hq ↦ natCast_pow_le_scale_pow hr2 ha hq
  -- the number and the size of the terms
  have hcard : ((clusters T B r).card : ℝ) ≤ clusterCount j ℓ :=
    card_clusters_le_clusterCount hΔ hNℓ hr2
  have hcount0 : 0 ≤ clusterCount j ℓ := (polynomial_clusterCount j).nonneg hℓ
  have hterm0 : 0 ≤ termBound r := by rw [termBound]; positivity
  have hterm : termBound r ≤ Y ^ 7 := by
    have h1 : Real.exp (4 * r) ≤ Y ^ 6 := by
      have h2 : Real.exp 4 ≤ 64 := by
        have h3 := Real.exp_one_lt_d9.le
        have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_natCast_mul]; norm_num
        rw [h4]
        calc Real.exp 1 ^ 4 ≤ (2.7182818286 : ℝ) ^ 4 := by gcongr
          _ ≤ 64 := by norm_num
      calc Real.exp (4 * r) = Real.exp 4 ^ r := by rw [← Real.exp_natCast_mul]; congr 1; ring
        _ ≤ ((64 : ℕ) : ℝ) ^ r := by push_cast; gcongr
        _ ≤ Y ^ 6 := hpow (by norm_num) r le_rfl
    calc termBound r ≤ Y * Y ^ 6 := mul_le_mul hr2 h1 (by positivity) hY0
      _ = Y ^ 7 := by ring
  set b := strength j ℓ with hb
  have hb0 : 0 ≤ b := (polynomial_strength j).nonneg hℓ
  have hbb : (clusters T B r).card * termBound r ≤ b := mul_le_mul hcard hterm hterm0 hcount0
  have hP1 : ∀ e, ‖P.term e‖ ≤ 1 := fun e ↦ (hP e).norm_le
  have ht1 : t ≤ 1 := htt.trans ht₀1
  obtain ⟨F₁, F₂, hF⟩ := exists_isJet_truncatedHamiltonian hΦ1 hP1 ht ht1 hbb
  -- the evolution
  set τ := runtime j ℓ with hτdef
  have hA0 : 0 ≤ adiabaticConstant j ℓ := (polynomial_adiabaticConstant j).nonneg hℓ
  have hτ : 0 < τ := by rw [hτdef, runtime]; positivity
  let G : ℝ → EuclideanSpace ℂ (Config X) →L[ℂ] EuclideanSpace ℂ (Config X) := fun s ↦
    toEuclideanCLM (𝕜 := ℂ) ((τ : ℂ) • truncatedHamiltonian Φ P (s * t) r)
  have hGc : ContinuousOn (fun s ↦ ((-Complex.I) • G s).restrictScalars ℝ) (Set.Icc 0 1) := by
    refine (ContinuousLinearMap.restrictScalarsL ℂ _ _ ℝ ℝ).continuous.comp_continuousOn
      (ContinuousOn.fun_const_smul ?_ _)
    have h1 : ContinuousOn (fun s ↦ truncatedHamiltonian Φ P (s * t) r) (Set.Icc 0 1) :=
      fun s hs ↦ (hF.deriv s hs).continuousWithinAt
    exact ((toEuclideanCLM (n := Config X) (𝕜 := ℂ)).toLinearMap.continuous_of_finiteDimensional
      ).comp_continuousOn (h1.fun_const_smul _)
  obtain ⟨ψ, hψ0, hψ⟩ := LinearEvolution.exists_solution zero_le_one hGc v₀
  have hψ' : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt ψ (-Complex.I • (τ : ℂ) •
      toEuclideanCLM (𝕜 := ℂ) (truncatedHamiltonian Φ P (s * t) r) (ψ s)) (Set.Icc 0 1) s :=
    fun s hs ↦ (hψ s hs).congr_deriv (by
      change -Complex.I • toEuclideanCLM (𝕜 := ℂ) ((τ : ℂ) • _) (ψ s) = _
      rw [map_smul]; rfl)
  set η := 2 * (N : ℝ) * (1 / 2 : ℝ) ^ r with hη
  have hηε : 36 * η ≤ ε := by
    have h1 : 72 * ℓ ≤ 2 ^ r := hr1
    have h2 : 72 * N ≤ ε * 2 ^ r := by
      calc (72 : ℝ) * N = ε * (72 * ℓ) := by rw [hℓdef]; field_simp
        _ ≤ _ := by gcongr
    have h3 : (1 / 2 : ℝ) ^ r * 2 ^ r = 1 := by rw [← mul_pow]; norm_num
    have h4 : 0 ≤ (1 / 2 : ℝ) ^ r := by positivity
    calc 36 * η = (72 * N) * (1 / 2 : ℝ) ^ r := by rw [hη]; ring
      _ ≤ (ε * 2 ^ r) * (1 / 2 : ℝ) ^ r := by gcongr
      _ = ε := by rw [mul_assoc, mul_comm ((2 : ℝ) ^ r), h3, mul_one]
  have hAτ : 6 * ((4 * (8 * (b * (4 * r)) + 4 * (b * (4 * r) ^ 2)) +
      448 * (b * (4 * r)) ^ 2) / τ) ≤ ε := by
    have h1 : 4 * (8 * (b * (4 * r)) + 4 * (b * (4 * r) ^ 2)) + 448 * (b * (4 * r)) ^ 2 ≤
        adiabaticConstant j ℓ := by
      rw [adiabaticConstant]; gcongr
    rw [← mul_div_assoc, div_le_iff₀ hτ]
    calc _ ≤ 6 * adiabaticConstant j ℓ := by gcongr
      _ = 1 * (6 * adiabaticConstant j ℓ) := (one_mul _).symm
      _ ≤ (ε * ℓ) * (6 * adiabaticConstant j ℓ) := by gcongr
      _ ≤ ε * τ := by rw [hτdef, runtime]; nlinarith
  obtain ⟨θ, hθ⟩ := hadi Φ P hΦ hΦ1 hP hB hΔ hv₀ hker ht htt (r := r) (b := b) hη.symm.le
    (by linarith) hbb hτ (by linarith) hψ0 hψ'
  -- the circuit
  let L := (clusters T B r).toList
  let g : E × Finset I → ℝ → Matrix (Config X) (Config X) ℂ := fun z s ↦
    mobius (partialTerm Φ P (s * t) z.1) z.2
  have hLsum : ∀ s, (L.map (g · s)).sum = truncatedHamiltonian Φ P (s * t) r := fun s ↦ by
    rw [← sum_clusters]; exact Finset.sum_map_toList _ _
  have hLmem : ∀ z ∈ L, z.2.card ≤ r := fun z hz ↦
    (mem_clusters.mp (Finset.mem_toList.mp hz)).1.le
  set K := 6 * (2 * d) ^ (2 * (κ * (r + 1))) * (2 ^ 0) ^ 4 with hK
  have hKl : ∀ z ∈ L, unitaryGateCount
      {s // s ∈ (B z.1 ∪ z.2.biUnion T).disjSum (∅ : Finset Empty)}
      (fun s ↦ WithQubits X Empty s.val) ≤ K := by
    intro z hz
    have h1 := unitaryGateCount_union_le (X := WithQubits X Empty)
      (D := (B z.1 ∪ z.2.biUnion T).disjSum (∅ : Finset Empty)) (T := ∅) (σ := κ * (r + 1))
      (n := 0) hd ?_ le_rfl ?_ (by simp)
    · rwa [Finset.union_empty] at h1
    · rw [Finset.card_disjSum, Finset.card_empty, add_zero]
      refine (Finset.card_union_le _ _).trans ?_
      have h2 := Finset.card_biUnion_le_card_mul z.2 T κ fun i _ ↦ hTκ i
      calc _ ≤ κ + r * κ := Nat.add_le_add (hBκ _)
            (h2.trans (Nat.mul_le_mul_right _ (hLmem z hz)))
        _ = _ := by ring
    · rintro (v | v) -
      · exact hX v
      · exact v.elim
  set M := steps j ℓ with hMdef
  have hQ0 : 0 ≤ τ * (b * (4 * Y)) + 2 * (τ * b) ^ 2 := by positivity
  have hM : τ * b + 3 * ℓ * (τ * (b * (4 * Y)) + 2 * (τ * b) ^ 2) ≤ M := by
    refine (Nat.le_ceil _).trans ?_
    rw [hMdef, steps]; push_cast; exact (lt_add_one _).le
  have hLb : ∀ s ∈ Set.Icc (0 : ℝ) 1, (L.map fun z ↦ ‖g z s‖).sum ≤ b := fun s hs ↦ by
    have h1 : (L.map fun z ↦ ‖g z s‖).sum = ∑ z ∈ clusters T B r, ‖g z s‖ :=
      Finset.sum_map_toList _ _
    rw [h1]
    refine (Finset.sum_le_sum fun z hz ↦ ?_).trans
      ((Finset.sum_const (termBound r)).trans_le (by rwa [nsmul_eq_mul]))
    obtain ⟨F, F', h⟩ := exists_isJet_cluster hΦ1 hP1 ht ht1 z.1 (mem_clusters.mp hz).1.le
    exact h.bound s hs
  have hLB : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1, s ≤ u →
      ‖(L.map (g · u)).sum - (L.map (g · s)).sum‖ ≤ b * (4 * Y) * (u - s) := fun s hs u hu hsu ↦ by
    rw [hLsum, hLsum]
    have h1 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hF.deriv
      (C := b * (4 * Y)) (fun x hx ↦ (hF.bound1 x hx).trans (by gcongr)) hs hu
    rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hsu)] at h1
  obtain ⟨U, hU, hUx⟩ := exists_product_formula_circuit_addZeros (X := X) Empty 1 1
    (D := fun z : E × Finset I ↦ B z.1 ∪ z.2.biUnion T) L
    (fun z _ ↦ (hBne z.1).mono Finset.subset_union_left) (g := g)
    (fun z _ s _ ↦ mobius_partialTerm_mem Φ P _ z.1 z.2)
    (fun z _ s _ ↦ isHermitian_mobius_partialTerm hΦ
      (fun e ↦ (hP e).isSelfAdjoint) _ z.1 z.2) (b := b) (B := b * (4 * Y)) hτ.le
    hLb hLB (M := M) (K := K) (by rw [hMdef, steps]; omega)
    (le_trans (le_add_of_nonneg_right (by positivity)) hM) hKl
  have hgates : ((M * (L.length * (K * 1)) : ℕ) : ℝ) ≤ C * ℓ ^ k := by
    refine le_trans ?_ (hCk ℓ hℓ)
    have h1 : (K : ℝ) ≤ termGates κ d j' ℓ := by
      have h2 : ((2 * d : ℕ) : ℝ) ^ r ≤ Y ^ j' := hpow (Nat.le_pow_clog one_lt_two _) r le_rfl
      have h3 : (K : ℝ) = 6 * ((2 * d) ^ (2 * κ) * (((2 * d : ℕ) : ℝ) ^ r) ^ (2 * κ)) := by
        rw [hK]; push_cast; ring
      rw [h3, termGates, pow_mul (scale ℓ)]
      gcongr
    push_cast
    rw [Finset.length_toList, mul_one]
    gcongr
  refine ⟨Empty, inferInstance, inferInstance, _, _, U, by simp, hgates, hgates, hU, θ, ?_⟩
  have h1 := hUx ψ fun s hs ↦ by rw [hLsum]; exact hψ s hs
  rw [hψ0, hv₀, mul_one] at h1
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by rw [hMdef, steps]; omega : 0 < M)
  have h2 : (τ * (b * (4 * Y)) + 2 * (τ * b) ^ 2) / M ≤ ε / 3 := by
    rw [div_le_iff₀ hM0]
    have h3 : 3 * ℓ * (τ * (b * (4 * Y)) + 2 * (τ * b) ^ 2) ≤ M :=
      (le_add_of_nonneg_left (by positivity)).trans hM
    calc τ * (b * (4 * Y)) + 2 * (τ * b) ^ 2 =
          1 * (τ * (b * (4 * Y)) + 2 * (τ * b) ^ 2) := (one_mul _).symm
      _ ≤ (ε * ℓ) * (τ * (b * (4 * Y)) + 2 * (τ * b) ^ 2) := by gcongr
      _ = ε / 3 * (3 * ℓ * (τ * (b * (4 * Y)) + 2 * (τ * b) ^ 2)) := by ring
      _ ≤ _ := by gcongr
  have h3 : toEuclideanCLM (𝕜 := ℂ) U (addZeros X Empty v₀) -
      Complex.exp (θ * Complex.I) • addZeros X Empty (filteredVector Φ t v₀) =
      (toEuclideanCLM (𝕜 := ℂ) U (addZeros X Empty v₀) - addZeros X Empty (ψ 1)) +
        addZeros X Empty (ψ 1 - Complex.exp (θ * Complex.I) • filteredVector Φ t v₀) := by
    rw [map_sub, map_smul]; abel
  rw [h3]
  refine (norm_add_le _ _).trans ?_
  rw [LinearIsometry.norm_map]
  linarith

end HighTemperature

namespace Gibbs

open TNLean.PEPS.Bell TNLean.PEPS.CommutingFilters ManyBody.HighTemperature

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
  {S : I → Finset V}

/-- The terms on the system sites of the pairs. -/
def systemTerms (Φ : Interaction (fun _ : V ↦ Fin d) S) :
    Interaction (fun _ : (V × Bool) ⊕ Empty ↦ Fin d) (fun i ↦ (S i).map (systemSite V)) where
  term i := placeAlong (X := fun _ ↦ Fin d) (systemSite V) (Φ.term i)
  mem i := placeAlong_mem_supportedOperators_map (X := fun _ ↦ Fin d) _ (Φ.mem i)

/-- The overlap graph of the terms and the pairs has bounded degree. -/
theorem degree_systemTerms_le {κ : ℕ} (hS : ∀ i, (S i).card ≤ κ)
    (hv : ∀ v, (Finset.univ.filter fun i ↦ v ∈ S i).card ≤ κ) (z : I ⊕ V) :
    (HighTemperature.graph (fun i ↦ (S i).map (systemSite V)) (pair Empty)).degree z ≤
      κ * κ + κ := by
  classical
  have hmap {i : I} {v : V} {b : Bool} :
      (.inl (v, b) : (V × Bool) ⊕ Empty) ∈ (S i).map (systemSite V) ↔ b = false ∧ v ∈ S i := by
    rw [Finset.mem_map]
    constructor
    · rintro ⟨a, ha, h⟩
      have h1 := Prod.mk.inj (Sum.inl_injective h)
      exact ⟨h1.2.symm, h1.1 ▸ ha⟩
    · rintro ⟨rfl, h⟩
      exact ⟨v, h, rfl⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  rcases z with i | e
  · have h : (HighTemperature.graph (fun i ↦ (S i).map (systemSite V))
        (pair Empty)).neighborFinset (.inl i) ⊆
        ((S i).biUnion fun v ↦ Finset.univ.filter fun j ↦ v ∈ S j).map .inl ∪
          (S i).map .inr := by
      intro z hz
      obtain ⟨-, v, hv⟩ := (SimpleGraph.mem_neighborFinset _ _ _).mp hz
      rw [Finset.mem_inter] at hv
      rcases v with ⟨v, b⟩ | v
      swap
      · exact v.elim
      obtain ⟨rfl, hvi⟩ := hmap.mp hv.1
      rw [Finset.mem_union]
      rcases z with j | e
      · exact .inl (Finset.mem_map_of_mem _ (Finset.mem_biUnion.mpr
          ⟨v, hvi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmap.mp hv.2).2⟩⟩))
      · have h1 : v = e := by simpa [pair] using hv.2
        exact .inr (Finset.mem_map_of_mem _ (h1 ▸ hvi))
    refine (Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans ?_)
    rw [Finset.card_map, Finset.card_map]
    exact Nat.add_le_add ((Finset.card_biUnion_le_card_mul _ _ κ fun v _ ↦ hv v).trans
      (Nat.mul_le_mul_right _ (hS i))) (hS i)
  · have h : (HighTemperature.graph (fun i ↦ (S i).map (systemSite V))
        (pair Empty)).neighborFinset (.inr e) ⊆
        (Finset.univ.filter fun i ↦ e ∈ S i).map .inl := by
      intro z hz
      obtain ⟨hne, v, hv⟩ := (SimpleGraph.mem_neighborFinset _ _ _).mp hz
      rw [Finset.mem_inter] at hv
      rcases z with j | f
      · rcases v with ⟨v, b⟩ | v
        swap
        · exact v.elim
        obtain ⟨rfl, hvi⟩ := hmap.mp hv.2
        have h1 : v = e := by simpa [pair] using hv.1
        exact Finset.mem_map_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1 ▸ hvi⟩)
      · exact absurd hv.2 (Finset.disjoint_left.mp
          (pair_disjoint (U := Empty) fun h ↦ hne (congrArg _ h)) hv.1)
    refine (Finset.card_le_card h).trans ?_
    rw [Finset.card_map]
    exact (hv e).trans (Nat.le_add_left _ _)

variable [NeZero d] {Φ : Interaction (fun _ : V ↦ Fin d) S}

omit [DecidableEq I] in
/-- **Eq. (4) of arXiv:1508.00570v2 without commutation.** The marginal of the normalized vector
`(e^{-βH/2} ⊗ 1) |Bell⟩` on the system sites is the Gibbs state of `H`. -/
theorem systemMarginal_filteredVector (hΦ : ∀ i, (Φ.term i).IsHermitian) (β : ℝ) :
    systemMarginal (filteredVector (systemTerms Φ) (β / 2) (bellState V d)) =
      density β Φ.hamiltonian := by
  have hH : Φ.hamiltonian.IsHermitian := Interaction.isHermitian_hamiltonian hΦ
  have h1 : (systemTerms Φ).hamiltonian =
      placeAlong (X := fun _ : (V × Bool) ⊕ Empty ↦ Fin d) (systemSite V) Φ.hamiltonian :=
    (map_sum (placeAlongHom (X := fun _ : (V × Bool) ⊕ Empty ↦ Fin d) (systemSite V)) _ _).symm
  have h2 : exp ((-(β / 2)) • (systemTerms Φ).hamiltonian) =
      placeAlong (X := fun _ : (V × Bool) ⊕ Empty ↦ Fin d) (systemSite V)
        (exp ((-(β / 2)) • Φ.hamiltonian)) := by
    refine Eq.trans ?_ (placeAlong_exp (X := fun _ : (V × Bool) ⊕ Empty ↦ Fin d) _ _).symm
    rw [h1, ← Complex.coe_smul, ← Complex.coe_smul]
    exact congrArg exp (placeAlong_smul _ _ _).symm
  rw [filteredVector, h2, systemMarginal_normalize]
  have h3 : exp ((-(β / 2)) • Φ.hamiltonian) * (exp ((-(β / 2)) • Φ.hamiltonian))ᴴ =
      exp ((-β) • Φ.hamiltonian) := by
    rw [(hH.smul (IsSelfAdjoint.all (-(β / 2)))).exp.eq,
      ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
    congr 2; ring
  rw [h3, density]

/-- **Preparation of Gibbs states of non-commuting Hamiltonians at high temperature**,
arXiv:1508.00570v2, Supplemental Material: "the following algorithm runs in `O(poly(N))` time for
high enough (but `Ω(1)`) temperatures and gives a good approximation of the purification of the
Gibbs state of a non-commuting Hamiltonian". The terms have norm at most `1` and act on at most `κ`
of the `N = |V|` sites, and at most `κ` terms act on every site. If `β` is below a constant that
depends only on `κ`, then a purification of the Gibbs state is prepared from the product of Bell
pairs within the error `ε` by a circuit with at most `C (N/ε)^k` gates and no ancillas. -/
theorem exists_preparation_nonCommuting (κ : ℕ) {d : ℕ} [NeZero d] :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {I : Type*} [Fintype I] [DecidableEq I]
      {S : I → Finset V} (_ : ∀ i, (S i).card ≤ κ)
      (_ : ∀ v, (Finset.univ.filter fun i ↦ v ∈ S i).card ≤ κ)
      (Φ : Interaction (fun _ : V ↦ Fin d) S) (_ : ∀ i, (Φ.term i).IsHermitian)
      (_ : ∀ i, ‖Φ.term i‖ ≤ 1) {β : ℝ} (_ : 0 ≤ β) (_ : β ≤ β₀) {ε : ℝ} (_ : 0 < ε) (_ : ε ≤ 1),
      ∃ φ, systemMarginal φ = density β Φ.hamiltonian ∧
        IsPreparedWithin (bellState V d) φ ε 0 (C * (Fintype.card V / ε) ^ k)
          (C * (Fintype.card V / ε) ^ k) := by
  obtain ⟨t₀, ht₀, C, k, hC, h⟩ := HighTemperature.exists_preparation (κ * κ + κ) (κ + 2) d
    (NeZero.one_le (n := d))
  refine ⟨2 * t₀, by positivity, C, k, hC, ?_⟩
  intro V _ _ _ I _ _ S hS hv Φ hΦ hΦ1 β hβ hβ0 ε hε hε1
  refine ⟨_, systemMarginal_filteredVector hΦ β, h (systemTerms Φ) (constraints V Empty d)
    (fun i ↦ isHermitian_placeAlong (X := fun _ : (V × Bool) ⊕ Empty ↦ Fin d) _ (hΦ i))
    (fun i ↦ (norm_placeAlong_le (X := fun _ : (V × Bool) ⊕ Empty ↦ Fin d) _ _).trans (hΦ1 i))
    constraints_isStarProjection (fun e f hef ↦ pair_disjoint hef) (degree_systemTerms_le hS hv)
    (fun _ ↦ (Fintype.card_fin d).le)
    (fun i ↦ by rw [Finset.card_map]; exact (hS i).trans (Nat.le_add_right _ _))
    (fun e ↦ (Finset.card_le_two).trans (Nat.le_add_left _ _))
    (fun e ↦ ⟨_, Finset.mem_insert_self _ _⟩) bellState_norm constraints_kernel_eq_span
    (by linarith) (by linarith) hε hε1⟩

end Gibbs

end TNLean.PEPS
