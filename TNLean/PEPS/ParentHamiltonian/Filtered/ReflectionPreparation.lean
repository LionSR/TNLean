/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Filtered.LocalSchedule

/-!
# Preparation of filtered states with explicit exponents

Ge, Molnár and Cirac, arXiv:1508.00570v2, Eqs. (1) and (2), prepare a filtered state with `N`
filters on a `D`-dimensional lattice with a gap `δ` by a circuit of `O(N polylog(N/ε))` gates and
depth `O(polylog(N/ε))`, for a fixed gap. With phase reflections in place of the adiabatic evolution
the exponents are explicit, also in the gap. Let `Λ = (1 + log(N/ε)) / r`, where the rate `r` is
`δ` or, for reflections by a quantum walk, `√δ`. Then

* the number of two-site gates is `O(N Λ^{D+1})`;
* the depth is `O(Λ^{D+1})` if all sets of filters have the gap `δ`, and `O(N Λ)` if only the
  prefixes of one order of the filters have it, with an additional factor `1 + log Λ` for the walk.

The constants depend on the lower bound of the filters, the geometry and the local dimension. These
statements strengthen those of the source and are not stated there.

## Main results

* `CommutingFilters.exists_reflection_preparation_gateCount`
* `CommutingFilters.exists_reflection_preparation_depth`
-/

@[expose] public section

open Matrix ManyBody QuantumCircuit
open scoped ComplexOrder Matrix.Norms.L2Operator

noncomputable section

namespace TNLean.PEPS.CommutingFilters

/-! ### One filter at a time -/

/-- A bound of the number of parent terms in the light cone of `s` sweeps around one filter. -/
def singleTerms (κ D s : ℕ) : ℕ := κ * (κ * (sweepRadius κ s + 1) ^ D * κ) + 1

/-- A bound of the number of colours for the light cones of `s` sweeps around the filters. -/
def singleColours (κ D s : ℕ) : ℕ := κ * (κ * (2 * (sweepRadius κ s + κ) + 1) ^ D * κ) + 1

/-- The constant in the bounds of `singleTerms` and `singleColours`. -/
def singleConst (κ D : ℕ) : ℕ := (κ * κ * κ + 1) * (2 * radiusRate κ) ^ D

theorem singleTerms_le_singleColours (κ D s : ℕ) : singleTerms κ D s ≤ singleColours κ D s := by
  unfold singleTerms singleColours; gcongr; omega

theorem singleColours_le (κ D s : ℕ) :
    singleColours κ D s ≤ singleConst κ D * (s + 1) ^ D := by
  have h1 : 2 * (sweepRadius κ s + κ) + 1 ≤ 2 * radiusRate κ * (s + 1) := by
    have : 2 * radiusRate κ * (s + 1) = 2 * (sweepRadius κ s + κ) + 1 +
        (4 * s + 2 * κ * s + 8 * κ * (κ * κ + 1) + 1) := by
      simp only [radiusRate, sweepRadius]; ring
    omega
  have h2 : 1 ≤ (2 * radiusRate κ * (s + 1)) ^ D :=
    Nat.one_le_pow _ _ (by unfold radiusRate; positivity)
  calc singleColours κ D s ≤ κ * (κ * (2 * radiusRate κ * (s + 1)) ^ D * κ) +
        (2 * radiusRate κ * (s + 1)) ^ D := by unfold singleColours; gcongr
    _ = _ := by rw [singleConst, mul_pow _ (s + 1)]; ring

theorem singleConst_pos (κ D : ℕ) : 0 < singleConst κ D := by
  unfold singleConst radiusRate; positivity

section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  {X : V → Type} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {N : ℕ} {S : Fin N → Finset V} {T : E → Finset V}

omit [Fintype V] in
theorem blockSupport_perm (σ : Equiv.Perm (Fin N)) (k : Fin N) :
    blockSupport S σ.symm k = S (σ k) := by
  have : (Finset.univ.filter fun i ↦ σ.symm i = k) = {σ k} := by
    ext i; simp [Equiv.symm_apply_eq]
  rw [blockSupport, this, Finset.singleton_biUnion]

/-- The filters switched on one after the other in the order `σ` form a schedule with the gap
`q₀² δ`, if the parent Hamiltonians before each step have the gap `δ`. -/
theorem isSwitch_perm {Q : CommutingFilters X S} {q₀ : ℝ} (hQ : Q.IsBounded q₀) (hq : q₀ ≤ 1)
    {P : Interaction X T} (hP : ∀ e, (P.term e).PosSemidef)
    {Ω : EuclideanSpace ℂ (Config X)} (hΩ : Ω ≠ 0)
    (hker : ∀ x : EuclideanSpace ℂ (Config X),
      (∀ e, P.term e *ᵥ x.ofLp = 0) ↔ x ∈ Submodule.span ℂ {Ω}) {δ : ℝ} (hδ : 0 ≤ δ)
    (σ : Equiv.Perm (Fin N)) (k : Fin N)
    (hgap : IsGapped ((Q.interpolate (blockStage σ.symm k)).parent P).hamiltonian 0 δ)
    {J : ℕ} (hJ : 3 / q₀ ≤ J) :
    IsSwitch Q P Ω (q₀ ^ 2 * δ) J (blockSupport S σ.symm k) (blockStage σ.symm k)
      (blockStage σ.symm (k + 1)) := by
  have h0 : blockStage σ.symm k (σ k) = 0 := by simp [blockStage]
  have h1 : blockStage σ.symm (k + 1) = Function.update (blockStage σ.symm k) (σ k) 1 := by
    funext i
    by_cases h : i = σ k
    · rw [h, Function.update_self]; simp [blockStage]
    · rw [Function.update_of_ne h]
      have h2 : (σ.symm i : ℕ) ≠ k := fun h3 ↦ h (by rw [← Fin.ext h3, Equiv.apply_symm_apply])
      simp only [blockStage]
      congr 1
      exact propext (by omega)
  rw [h1, blockSupport_perm]
  exact isSwitch_update hQ hq hP hΩ hker hδ h0 hgap hJ

/-- The schedule of single filters in the order `σ`. -/
theorem isSchedule_perm {Q : CommutingFilters X S} {q₀ : ℝ} (hQ : Q.IsBounded q₀) (hq : q₀ ≤ 1)
    {G : SimpleGraph V} {κ D : ℕ} (hG : BoundedGeometry G S T κ) (hG' : PolynomialGeometry G S κ D)
    {P : Interaction X T} (hP : ∀ e, (P.term e).PosSemidef)
    {Ω : EuclideanSpace ℂ (Config X)} (hΩ : Ω ≠ 0)
    (hker : ∀ x : EuclideanSpace ℂ (Config X),
      (∀ e, P.term e *ᵥ x.ofLp = 0) ↔ x ∈ Submodule.span ℂ {Ω}) {δ : ℝ} (hδ : 0 ≤ δ)
    (σ : Equiv.Perm (Fin N)) {J : ℕ} (hJ : 3 / q₀ ≤ J)
    (hgap : ∀ k : Fin N,
      IsGapped ((Q.interpolate (blockStage σ.symm k)).parent P).hamiltonian 0 δ)
    {s χ : ℕ} {col : Fin N → ℕ} (hcol : Monotone col) (hcolχ : ∀ k, col k < χ)
    (hdisj : ∀ k l, k ≠ l → col k = col l →
      Disjoint (stageRegion G S T (σ k) (sweepRadius κ s))
        (stageRegion G S T (σ l) (sweepRadius κ s))) :
    IsSchedule Q P Ω G κ (q₀ ^ 2 * δ) J σ.symm (fun _ ↦ singleTerms κ D s) s χ col where
  switch k := isSwitch_perm hQ hq hP hΩ hker hδ σ k (hgap k) hJ
  one_le _ := Nat.le_add_left 1 _
  card_nearTerms k := by
    rw [blockSupport_perm]
    exact (card_localTerms_le hG hG' (σ k) le_rfl).trans (Nat.le_succ _)
  monotone := hcol
  lt := hcolχ
  disjoint k l hkl h := by
    rw [blockSupport_perm, blockSupport_perm]
    exact hdisj k l hkl h

omit [DecidableEq V] [Fintype V] [Fintype E] in
theorem blockStage_perm_eq_onFilters (σ : Equiv.Perm (Fin N)) (k : ℕ) :
    blockStage σ.symm k = onFilters (Finset.univ.filter fun i ↦ (σ.symm i : ℕ) < k) := by
  funext i; simp [blockStage, onFilters]

/-- **A schedule in few colours.** If the parent Hamiltonian of every set of filters has the gap
`δ`, the filters are switched on one by one in an order with `singleColours` colours. -/
theorem exists_isSchedule_single {Q : CommutingFilters X S} {q₀ : ℝ} (hQ : Q.IsBounded q₀)
    (hq : q₀ ≤ 1) {G : SimpleGraph V} {κ D : ℕ} (hG : BoundedGeometry G S T κ)
    (hG' : PolynomialGeometry G S κ D) {P : Interaction X T} (hP : ∀ e, (P.term e).PosSemidef)
    {Ω : EuclideanSpace ℂ (Config X)} (hΩ : Ω ≠ 0)
    (hker : ∀ x : EuclideanSpace ℂ (Config X),
      (∀ e, P.term e *ᵥ x.ofLp = 0) ↔ x ∈ Submodule.span ℂ {Ω}) {δ : ℝ} (hδ : 0 ≤ δ)
    (hgap : ∀ s, IsGapped ((Q.interpolate (onFilters s)).parent P).hamiltonian 0 δ)
    {J : ℕ} (hJ : 3 / q₀ ≤ J) (s : ℕ) : ∃ (σ : Equiv.Perm (Fin N)) (col : Fin N → ℕ),
      IsSchedule Q P Ω G κ (q₀ ^ 2 * δ) J σ.symm (fun _ ↦ singleTerms κ D s) s
        (singleColours κ D s) col := by
  obtain ⟨col⟩ := conflictGraph_colorable (ρ := (sweepRadius κ s : ℕ)) hG hG' le_rfl
  let col' : Fin N → Fin (singleColours κ D s) := col
  let σ := Tuple.sort col'
  refine ⟨σ, fun n ↦ col' (σ n), isSchedule_perm hQ hq hG hG' hP hΩ hker hδ σ hJ (fun k ↦ ?_)
    (fun _ _ hmn ↦ Tuple.monotone_sort col' hmn) (fun n ↦ (col' (σ n)).isLt)
    fun k l hkl hcol ↦ ?_⟩
  · rw [blockStage_perm_eq_onFilters]; exact hgap _
  · by_contra hd
    exact col.valid (v := σ k) (w := σ l) ⟨σ.injective.ne hkl, hd⟩ (Fin.ext hcol)

end

/-! ### Explicit exponents -/

/-- The exponent of `Λ` in the number of ancilla qubits for a filter at a time in dimension `D`. A
quantum walk uses its qubits again in each step. -/
def ReflectionMethod.qubitExponent : ReflectionMethod → ℕ → ℕ
  | .direct, D => D + 1
  | .walk, D => max D 1

/-- The number of ancilla qubits for `n` blocks with `c Λ^D` parent terms on average. -/
theorem ReflectionMethod.qubits_le (m : ReflectionMethod) (D : ℕ) {Λ c n : ℝ}
    (hΛ : 1 ≤ Λ) (hc : 0 ≤ c) (hn : 0 ≤ n) :
    m.qubits Λ (n * (c * Λ ^ D)) n ≤ (c + 1) * (n * Λ ^ m.qubitExponent D) := by
  have h0 : 0 ≤ Λ := by linarith
  cases m
  · change Λ * (n * (c * Λ ^ D)) ≤ (c + 1) * (n * Λ ^ (D + 1))
    have : 0 ≤ n * Λ ^ (D + 1) := by positivity
    calc _ = c * (n * Λ ^ (D + 1)) := by rw [pow_succ]; ring
      _ ≤ _ := by linarith
  · change n * (c * Λ ^ D) + Λ * n ≤ (c + 1) * (n * Λ ^ max D 1)
    have h1 : Λ ^ D ≤ Λ ^ max D 1 := pow_le_pow_right₀ hΛ (le_max_left _ _)
    have h2 : Λ ≤ Λ ^ max D 1 := by
      simpa using pow_le_pow_right₀ hΛ (le_max_right D 1)
    have h3 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hn hc)
    have h4 := mul_le_mul_of_nonneg_left h2 hn
    linarith

/-- The total number of terms in the light cones of the single filters. -/
theorem sum_singleTerms_le (κ D N : ℕ) {s : ℕ} {C₁ Λ : ℝ} (h : (s : ℝ) + 1 ≤ C₁ * Λ) :
    ((∑ _k : Fin N, singleTerms κ D s : ℕ) : ℝ) ≤ N * (singleConst κ D * C₁ ^ D * Λ ^ D) := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.cast_mul]
  gcongr
  calc (singleTerms κ D s : ℝ) ≤ singleConst κ D * ((s : ℝ) + 1) ^ D := by
        exact_mod_cast (singleTerms_le_singleColours κ D s).trans (singleColours_le κ D s)
    _ ≤ singleConst κ D * (C₁ * Λ) ^ D := by gcongr
    _ = _ := by rw [mul_pow]; ring

/-- **Gate count with an explicit exponent.** Let the parent Hamiltonians of the first `n` filters
have the gap `δ ≤ 1` for all `n < N`. The filtered state is prepared from `Ω` within the error `ε`
by `O(N Λ^{D+1})` two-site gates in depth `O(N Λ)`, where `Λ = (1 + log(N/ε)) / δ`. For reflections
by a quantum walk `Λ = (1 + log(N/ε)) / √δ`, the depth has the additional factor `1 + log Λ`, and
the number of ancilla qubits is `O(N Λ^{max(D, 1)})`. The constant `C` depends only on the lower
bound `q₀` of the filters, the geometry `κ`, `D` and the bound `d` of the local dimensions. This
strengthens Eq. (1) of arXiv:1508.00570v2, where the exponent of the logarithm and the dependence on
the gap are not specified. -/
theorem exists_reflection_preparation_gateCount (m : ReflectionMethod) {q₀ : ℝ} (hq0 : 0 < q₀)
    (hq : q₀ ≤ 1) (κ D : ℕ) {d : ℕ} (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧
    ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
      {X : V → Type} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
      {N : ℕ} {S : Fin N → Finset V} {T : E → Finset V} (_ : 1 ≤ N)
      (G : SimpleGraph V) (_ : BoundedGeometry G S T κ) (_ : PolynomialGeometry G S κ D)
      (_ : ∀ v, Fintype.card (X v) ≤ d) (Q : CommutingFilters X S) (_ : Q.IsBounded q₀)
      (P : Interaction X T) (_ : ∀ e, (P.term e).PosSemidef) (_ : ∀ e, ‖P.term e‖ ≤ 1)
      (Ω : EuclideanSpace ℂ (Config X)) (_ : ‖Ω‖ = 1)
      (_ : ∀ x : EuclideanSpace ℂ (Config X),
        (∀ e, P.term e *ᵥ x.ofLp = 0) ↔ x ∈ Submodule.span ℂ {Ω})
      (δ : ℝ) (_ : 0 < δ) (_ : δ ≤ 1)
      (_ : ∀ n < N, IsGapped ((Q.interpolate (prefixStage N n)).parent P).hamiltonian 0 δ)
      (ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1) (Λ : ℝ) (_ : Λ = (1 + Real.log (N / ε)) / m.rate δ),
      IsPreparedWithin Ω (Q.filteredState Ω) ε (C * N * Λ ^ m.qubitExponent D)
        (C * N * Λ * m.testFactor Λ) (C * N * Λ ^ (D + 1)) := by
  set J := ⌈3 / q₀⌉₊
  have hJ1 : 1 ≤ J := Nat.one_le_ceil_iff.mpr (by positivity)
  obtain ⟨C₁, hC₁, hs⟩ := exists_sweeps m hq0 hq κ hJ1
  obtain ⟨C₂, hC₂, h⟩ := exists_preparation_of_schedule m hq κ D (singleConst κ D) hd hC₁
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ1
  set c := (singleConst κ D * C₁ ^ D : ℝ)
  have hc : 0 ≤ c := by positivity
  refine ⟨C₂ * (c + 1) * (J + 1), by positivity, ?_⟩
  intro V E _ _ _ X _ _ N S T hN G hG hG' hX Q hQ P hP hP1 Ω hΩ hker δ hδ hδ1 hgap ε hε hε1 Λ hΛe
  obtain ⟨s, hs1, hsε, hsΛ⟩ := hs hδ hδ1 hN hε hε1
  rw [← hΛe] at hsΛ
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hΛ : 1 ≤ Λ := by
    rw [hΛe, one_le_div (m.rate_pos hδ)]
    linarith [m.rate_le_one hδ1, Real.log_nonneg ((one_le_div hε).mpr (hε1.trans hN'))]
  have hsch := isSchedule_perm (D := D) hQ hq hG hG' hP (by rintro rfl; simp at hΩ) hker hδ.le
    (Equiv.refl (Fin N)) (Nat.le_ceil (3 / q₀)) (fun n ↦ hgap n n.isLt) (s := s) (χ := N)
    (col := fun n ↦ (n : ℕ)) (fun _ _ h ↦ h) (fun n ↦ n.isLt)
    fun m n hmn h ↦ absurd (Fin.ext h) hmn
  have ht := m.one_le_testFactor hΛ
  refine (h hG hX hQ hP hP1 hΩ hker (by positivity) hsch hs1
    (fun _ ↦ (singleTerms_le_singleColours κ D s).trans (singleColours_le κ D s)) hΛ hsΛ
    (sum_singleTerms_le κ D N hsΛ) hsε).mono ?_ ?_ ?_
  · refine (mul_le_mul_of_nonneg_left (m.qubits_le D hΛ hc (Nat.cast_nonneg N)) hC₂.le).trans ?_
    calc _ = C₂ * (c + 1) * 1 * N * Λ ^ m.qubitExponent D := by ring
      _ ≤ _ := by gcongr; linarith
  · calc _ = C₂ * 1 * J * N * Λ * m.testFactor Λ := by ring
      _ ≤ _ := by gcongr <;> linarith
  · calc _ = C₂ * c * J * N * Λ ^ (D + 1) := by rw [pow_succ]; ring
      _ ≤ _ := by gcongr <;> linarith

/-- **Gate count and depth with explicit exponents.** Let the parent Hamiltonian of every set of
filters have the gap `δ ≤ 1`. The filtered state is prepared from `Ω` within the error `ε` in depth
`O(Λ^{D+1})` with `O(N Λ^{D+1})` two-site gates, where `Λ = (1 + log(N/ε)) / δ`. For reflections by
a quantum walk `Λ = (1 + log(N/ε)) / √δ`, the depth has the additional factor `1 + log Λ`, and the
number of ancilla qubits is `O(N Λ^{max(D, 1)})`. The constant `C` depends only on the lower bound
`q₀` of the filters, the geometry `κ`, `D` and the bound `d` of the local dimensions. This
strengthens Eqs. (1) and (2) of arXiv:1508.00570v2, where the exponents and the dependence on the
gap are not specified. -/
theorem exists_reflection_preparation_depth (m : ReflectionMethod) {q₀ : ℝ} (hq0 : 0 < q₀)
    (hq : q₀ ≤ 1) (κ D : ℕ) {d : ℕ} (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧
    ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
      {X : V → Type} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
      {N : ℕ} {S : Fin N → Finset V} {T : E → Finset V} (_ : 1 ≤ N)
      (G : SimpleGraph V) (_ : BoundedGeometry G S T κ) (_ : PolynomialGeometry G S κ D)
      (_ : ∀ v, Fintype.card (X v) ≤ d) (Q : CommutingFilters X S) (_ : Q.IsBounded q₀)
      (P : Interaction X T) (_ : ∀ e, (P.term e).PosSemidef) (_ : ∀ e, ‖P.term e‖ ≤ 1)
      (Ω : EuclideanSpace ℂ (Config X)) (_ : ‖Ω‖ = 1)
      (_ : ∀ x : EuclideanSpace ℂ (Config X),
        (∀ e, P.term e *ᵥ x.ofLp = 0) ↔ x ∈ Submodule.span ℂ {Ω})
      (δ : ℝ) (_ : 0 < δ) (_ : δ ≤ 1)
      (_ : ∀ s, IsGapped ((Q.interpolate (onFilters s)).parent P).hamiltonian 0 δ)
      (ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1) (Λ : ℝ) (_ : Λ = (1 + Real.log (N / ε)) / m.rate δ),
      IsPreparedWithin Ω (Q.filteredState Ω) ε (C * N * Λ ^ m.qubitExponent D)
        (C * Λ ^ (D + 1) * m.testFactor Λ) (C * N * Λ ^ (D + 1)) := by
  set J := ⌈3 / q₀⌉₊
  have hJ1 : 1 ≤ J := Nat.one_le_ceil_iff.mpr (by positivity)
  obtain ⟨C₁, hC₁, hs⟩ := exists_sweeps m hq0 hq κ hJ1
  obtain ⟨C₂, hC₂, h⟩ := exists_preparation_of_schedule m hq κ D (singleConst κ D) hd hC₁
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ1
  set c := (singleConst κ D * C₁ ^ D : ℝ) with hcdef
  have hc : 0 ≤ c := by positivity
  refine ⟨C₂ * (c + 1) * (J + 1), by positivity, ?_⟩
  intro V E _ _ _ X _ _ N S T hN G hG hG' hX Q hQ P hP hP1 Ω hΩ hker δ hδ hδ1 hgap ε hε hε1 Λ hΛe
  obtain ⟨s, hs1, hsε, hsΛ⟩ := hs hδ hδ1 hN hε hε1
  rw [← hΛe] at hsΛ
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hΛ : 1 ≤ Λ := by
    rw [hΛe, one_le_div (m.rate_pos hδ)]
    linarith [m.rate_le_one hδ1, Real.log_nonneg ((one_le_div hε).mpr (hε1.trans hN'))]
  obtain ⟨σ, col, hsch⟩ := exists_isSchedule_single (D := D) hQ hq hG hG' hP
    (by rintro rfl; simp at hΩ) hker hδ.le hgap (Nat.le_ceil (3 / q₀)) s
  have ht := m.one_le_testFactor hΛ
  have hχ : (singleColours κ D s : ℝ) ≤ c * Λ ^ D := by
    calc (singleColours κ D s : ℝ) ≤ singleConst κ D * ((s : ℝ) + 1) ^ D := by
          exact_mod_cast singleColours_le κ D s
      _ ≤ singleConst κ D * (C₁ * Λ) ^ D := by gcongr
      _ = _ := by rw [mul_pow, hcdef]; ring
  refine (h hG hX hQ hP hP1 hΩ hker (by positivity) hsch hs1
    (fun _ ↦ (singleTerms_le_singleColours κ D s).trans (singleColours_le κ D s)) hΛ hsΛ
    (sum_singleTerms_le κ D N hsΛ) hsε).mono ?_ ?_ ?_
  · refine (mul_le_mul_of_nonneg_left (m.qubits_le D hΛ hc (Nat.cast_nonneg N)) hC₂.le).trans ?_
    calc _ = C₂ * (c + 1) * 1 * N * Λ ^ m.qubitExponent D := by ring
      _ ≤ _ := by gcongr; linarith
  · calc _ ≤ C₂ * ((c * Λ ^ D) * (J * (Λ * m.testFactor Λ))) := by gcongr
      _ = C₂ * c * J * Λ ^ (D + 1) * m.testFactor Λ := by rw [pow_succ]; ring
      _ ≤ _ := by gcongr <;> linarith
  · calc _ = C₂ * c * J * N * Λ ^ (D + 1) := by rw [pow_succ]; ring
      _ ≤ _ := by gcongr <;> linarith

end TNLean.PEPS.CommutingFilters
