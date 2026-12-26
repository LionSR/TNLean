/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Filtered.StagedPath
public import QICLean.ManyBody.Dynamics.LocalizedPath
public import QICLean.Spectral.Adiabatic.Sequential

/-!
# Adiabatic preparation with localized Hamiltonians

Ge, Molnár and Cirac, [arXiv:1508.00570v2](https://arxiv.org/pdf/1508.00570), main text,
Eqs. (7)–(12). Starting from the ground state for trivial filters, evolve successively with the
localized Hamiltonians `G_n(f(s))`, `n = 1, …, N`, each for the time `τ = O(log^{1+α}(N/ε))`. Each
`G_n` contains only the terms at distance less than `χ log^{1+α}(N/ε)` from the support of the
filter `n`. If the parent Hamiltonians of the `N` partial filter products have a common gap `δ`,
then the final state is the normalized state `∏ Q_λ Ω` up to a phase and an error `ε`.

Throughout `log(N/ε)` is replaced by `1 + log(N/ε)`, which avoids the trivial case `N = ε = 1`.
The evolution is written in the rescaled time `s = t/τ ∈ [0, 1]`.

## Main results

* `CommutingFilters.BoundedGeometry` — a lattice with bounded interaction range.
* `CommutingFilters.localTerms`, `CommutingFilters.localizedHamiltonian` — Eq. (7).
* `CommutingFilters.exists_adiabatic_preparation` — the error of the algorithm.
-/

@[expose] public section

open Matrix ManyBody Gevrey Adiabatic
open scoped ComplexOrder Matrix.Norms.L2Operator

noncomputable section

namespace TNLean.PEPS.CommutingFilters

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {N : ℕ} {S : Fin N → Finset V} {T : E → Finset V}

/-- The geometry of a regular lattice with a bounded interaction range, with one constant `κ` for
all bounds: every constraint meets at most `κ` filters and every filter at most `κ` constraints,
and the supports of the local parent terms have at most `κ` sites, diameter at most `κ`, and
at most `κ` of them contain a given site. Every constraint meets some filter, as in the definition
of the set `M_N` after Eq. (3) of arXiv:1508.00570v2. -/
structure BoundedGeometry (G : SimpleGraph V) (S : Fin N → Finset V) (T : E → Finset V)
    (κ : ℕ) : Prop where
  card_touching : ∀ e, (touching S (T e)).card ≤ κ
  card_touched : ∀ n, (Finset.univ.filter fun e ↦ n ∈ touching S (T e)).card ≤ κ
  card_region : ∀ e, (region S (T e)).card ≤ κ
  card_site : ∀ v, (Finset.univ.filter fun e ↦ v ∈ region S (T e)).card ≤ κ
  diam_region : ∀ e, ∀ x ∈ region S (T e), ∀ y ∈ region S (T e), G.edist x y ≤ κ
  touching_nonempty : ∀ e, (touching S (T e)).Nonempty

omit [Fintype V] in
theorem BoundedGeometry.card_le {G : SimpleGraph V} {κ : ℕ} (h : BoundedGeometry G S T κ) :
    Fintype.card E ≤ κ * N := by
  classical
  calc Fintype.card E = ∑ _e : E, 1 := by simp
    _ ≤ ∑ e : E, (touching S (T e)).card :=
        Finset.sum_le_sum fun e _ ↦ (h.touching_nonempty e).card_pos
    _ = ∑ e : E, ∑ n : Fin N, if n ∈ touching S (T e) then 1 else 0 := by simp
    _ = ∑ n : Fin N, (Finset.univ.filter fun e ↦ n ∈ touching S (T e)).card := by
        rw [Finset.sum_comm]; simp
    _ ≤ ∑ _n : Fin N, κ := Finset.sum_le_sum fun n _ ↦ h.card_touched n
    _ = κ * N := by simp [mul_comm]

open scoped Classical in
/-- The constraints at graph distance less than `ρ` from the support of the filter `n`. -/
def localTerms (G : SimpleGraph V) (S : Fin N → Finset V) (T : E → Finset V) (n : Fin N) (ρ : ℝ) :
    Finset E :=
  Finset.univ.filter fun e ↦ ∃ x ∈ T e, ∃ y ∈ S n, ∃ k : ℕ, G.edist x y ≤ k ∧ (k : ℝ) < ρ

/-- The localized Hamiltonian path `G_n(f(s))` of Eq. (7) of arXiv:1508.00570v2, with the terms at
distance less than `ρ` from the support of the filter `n`. -/
def localizedHamiltonian (Q : CommutingFilters X S) (P : Interaction X T) (G : SimpleGraph V)
    (α ρ : ℝ) (n : Fin N) (s : ℝ) : Matrix (Config X) (Config X) ℂ :=
  ∑ e ∈ localTerms G S T n ρ, (Q.stagePath P α n s).term e

/-- The normalized vector `∏ Q_λ Ω`, the state of Eq. (3) of arXiv:1508.00570v2. -/
def filteredState (Q : CommutingFilters X S) (Ω : EuclideanSpace ℂ (Config X)) :
    EuclideanSpace ℂ (Config X) :=
  let y := toEuclideanCLM (𝕜 := ℂ) (Q.product Finset.univ) Ω
  ((‖y‖⁻¹ : ℝ) : ℂ) • y

omit [Fintype V] in
theorem mem_localTerms_of_touching {G : SimpleGraph V} {n : Fin N} {e : E} {ρ : ℝ} (hρ : 0 < ρ)
    (h : n ∈ touching S (T e)) : e ∈ localTerms G S T n ρ := by
  simp only [touching, Finset.mem_filter, Finset.mem_univ, true_and] at h
  obtain ⟨x, hx, hx'⟩ := Finset.not_disjoint_iff.mp h
  simp only [localTerms, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨x, hx', x, hx, 0, by simp, by simpa using hρ⟩

section Ground

variable {Q : CommutingFilters X S} {P : Interaction X T} {Ω : EuclideanSpace ℂ (Config X)}

theorem filteredState_norm (Q : CommutingFilters X S) (hΩ : Ω ≠ 0) :
    ‖Q.filteredState Ω‖ = 1 := by
  have h : toEuclideanCLM (𝕜 := ℂ) (Q.product Finset.univ) Ω ≠ 0 := by
    intro h
    have h1 := mulVec_injective_iff_isUnit.mpr (Q.product_unit Finset.univ)
      ((congrArg WithLp.ofLp h).trans (mulVec_zero _).symm)
    exact hΩ (WithLp.ofLp_injective 2 h1)
  rw [filteredState, norm_smul, Complex.norm_real, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

/-- If the constraints have the common kernel `ℂ Ω`, the kernel of the parent Hamiltonian is the
line of the filtered state. -/
theorem parent_apply_eq_zero_iff (hP : ∀ e, (P.term e).PosSemidef)
    (hker : ∀ x : EuclideanSpace ℂ (Config X),
      (∀ e, P.term e *ᵥ x.ofLp = 0) ↔ x ∈ Submodule.span ℂ {Ω}) (hΩ : Ω ≠ 0)
    (y : EuclideanSpace ℂ (Config X)) :
    toEuclideanCLM (𝕜 := ℂ) (Q.parent P).hamiltonian y = 0 ↔
      ∃ c : ℂ, y = c • Q.filteredState Ω := by
  have h1 : toEuclideanCLM (𝕜 := ℂ) (Q.parent P).hamiltonian y = 0 ↔
      (Q.parent P).hamiltonian *ᵥ y.ofLp = 0 :=
    ⟨fun h ↦ congrArg WithLp.ofLp h, fun h ↦ congrArg (WithLp.toLp 2) h⟩
  set z := toEuclideanCLM (𝕜 := ℂ) (Q.product Finset.univ) Ω with hz
  have hz0 : (‖z‖ : ℂ) ≠ 0 := by
    have h2 := Q.filteredState_norm hΩ
    intro h3
    rw [filteredState, ← hz, norm_smul] at h2
    have : ‖z‖ = 0 := by exact_mod_cast h3
    rw [this, mul_zero] at h2
    exact zero_ne_one h2
  rw [h1, Q.parent_kernel P hP]
  constructor
  · rintro ⟨x, hx, hxy⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ((hker (WithLp.toLp 2 x)).mp hx)
    refine ⟨c * ‖z‖, ?_⟩
    have h2 : y = c • z := by
      rw [hz, ← map_smul, hc]
      exact congrArg (WithLp.toLp 2) hxy.symm
    rw [filteredState, ← hz, smul_smul, h2]
    congr 1
    push_cast
    field_simp
  · rintro ⟨c, rfl⟩
    refine ⟨((c * (‖z‖ : ℂ)⁻¹) • Ω).ofLp, (hker _).mpr
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self Ω)), ?_⟩
    change (toEuclideanCLM (𝕜 := ℂ) (Q.product Finset.univ) ((c * (‖z‖ : ℂ)⁻¹) • Ω)).ofLp = _
    rw [map_smul, filteredState, ← hz, smul_smul]
    push_cast; rfl

/-- The gap of a parent Hamiltonian in quadratic form, on the complement of the filtered state. -/
theorem quadratic_gap_of_isGapped (hP : ∀ e, (P.term e).PosSemidef)
    (hker : ∀ x : EuclideanSpace ℂ (Config X),
      (∀ e, P.term e *ᵥ x.ofLp = 0) ↔ x ∈ Submodule.span ℂ {Ω}) (hΩ : Ω ≠ 0) {δ : ℝ}
    (hgap : IsGapped (Q.parent P).hamiltonian 0 δ) {y : EuclideanSpace ℂ (Config X)}
    (hy : inner ℂ (Q.filteredState Ω) y = 0) :
    δ * ‖y‖ ^ 2 ≤
      (inner ℂ y (toEuclideanCLM (𝕜 := ℂ) (Q.parent P).hamiltonian y) : ℂ).re := by
  refine ((isGapped_zero_iff_inner (Interaction.posSemidef_hamiltonian
    (Q.parent_positive P hP))).mp hgap).2 y ?_
  rw [Submodule.mem_orthogonal]
  intro w hw
  obtain ⟨c, rfl⟩ := (parent_apply_eq_zero_iff hP hker hΩ w).mp hw
  rw [inner_smul_left, hy, mul_zero]

end Ground

/-! ### The change of the Hamiltonian -/

/-- The sites on which the `n`-th path changes. -/
def changingRegion (S : Fin N → Finset V) (T : E → Finset V) (n : Fin N) : Finset V :=
  (Finset.univ.filter fun e ↦ n ∈ touching S (T e)).biUnion fun e ↦ region S (T e)

omit [Fintype E] in
/-- Terms not meeting the filter `n` do not change during the `n`-th step. -/
theorem stagePath_term_eq (Q : CommutingFilters X S) (P : Interaction X T) (α : ℝ) (n : Fin N)
    {e : E} (h : n ∉ touching S (T e)) (s s' : ℝ) :
    (Q.stagePath P α n s).term e = (Q.stagePath P α n s').term e := by
  rw [stagePath, stagePath, parent_term_of_notMem _ P h, parent_term_of_notMem _ P h, stage,
    stage, restTerm_update, restTerm_update]

theorem stagePath_sub_mem (Q : CommutingFilters X S) (P : Interaction X T) (α : ℝ) (n : Fin N)
    (s s' : ℝ) : (Q.stagePath P α n s).hamiltonian - (Q.stagePath P α n s').hamiltonian ∈
      supportedOperators X (changingRegion S T n) := by
  rw [LocalInteraction.hamiltonian, LocalInteraction.hamiltonian, ← Finset.sum_sub_distrib]
  refine sum_mem fun e _ ↦ ?_
  by_cases h : n ∈ touching S (T e)
  · have h1 : region S (T e) ⊆ changingRegion S T n :=
      Finset.subset_biUnion_of_mem (fun e ↦ region S (T e)) (by simpa using h)
    exact sub_mem (supportedOperators_mono h1 ((Q.stagePath P α n s).mem e))
      (supportedOperators_mono h1 ((Q.stagePath P α n s').mem e))
  · rw [Q.stagePath_term_eq P α n h s s', sub_self]
    exact zero_mem _

theorem norm_stagePath_sub_le {Q : CommutingFilters X S} {q₀ : ℝ} (hQ : Q.IsBounded q₀)
    (hq : q₀ ≤ 1) {P : Interaction X T} (hP : ∀ e, ‖P.term e‖ ≤ 1) {G : SimpleGraph V} {κ : ℕ}
    (hG : BoundedGeometry G S T κ) (α : ℝ) (n : Fin N) (s s' : ℝ) :
    ‖(Q.stagePath P α n s).hamiltonian - (Q.stagePath P α n s').hamiltonian‖ ≤
      2 * (κ * (q₀⁻¹ ^ κ) ^ 2) := by
  have h1 : (Q.stagePath P α n s).hamiltonian - (Q.stagePath P α n s').hamiltonian =
      ∑ e with n ∈ touching S (T e),
        ((Q.stagePath P α n s).term e - (Q.stagePath P α n s').term e) := by
    rw [LocalInteraction.hamiltonian, LocalInteraction.hamiltonian, ← Finset.sum_sub_distrib]
    refine (Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ ?_).symm
    rw [Q.stagePath_term_eq P α n (by simpa using he) s s', sub_self]
  have h0 := hQ.pos
  have hterm : ∀ s e, ‖(Q.stagePath P α n s).term e‖ ≤ (q₀⁻¹ ^ κ) ^ 2 := fun s e ↦
    (hQ.interpolate hq _).norm_parent_term_le hq (hP e) (hG.card_touching e)
  rw [h1]
  refine (norm_sum_le_of_le _ fun e _ ↦ (norm_sub_le _ _).trans
    (add_le_add (hterm s e) (hterm s' e))).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have h2 : ((Finset.univ.filter fun e ↦ n ∈ touching S (T e)).card : ℝ) ≤ κ := by
    exact_mod_cast hG.card_touched n
  calc _ ≤ (κ : ℝ) * ((q₀⁻¹ ^ κ) ^ 2 + (q₀⁻¹ ^ κ) ^ 2) := by gcongr
    _ = _ := by ring

omit [Fintype V] in
/-- Omitted terms are far from the changing region. -/
theorem le_edist_of_notMem_localTerms {G : SimpleGraph V} {κ : ℕ} (hG : BoundedGeometry G S T κ)
    {n : Fin N} {ρ : ℝ} {e : E} (he : e ∉ localTerms G S T n ρ) {m : ℕ} (hm : (m : ℝ) + 2 * κ ≤ ρ)
    {x y : V} (hx : x ∈ region S (T e)) (hy : y ∈ changingRegion S T n) :
    (m : ℕ∞) ≤ G.edist x y := by
  obtain ⟨e', he', hy'⟩ := Finset.mem_biUnion.mp hy
  have hn : n ∈ touching S (T e') := by simpa using he'
  have hSn : S n ⊆ region S (T e') := (Finset.subset_biUnion_of_mem S hn).trans
    Finset.subset_union_right
  obtain ⟨y', hy1, -⟩ := Finset.not_disjoint_iff.mp
    (by simpa [touching] using hn : ¬ Disjoint (S n) (T e'))
  obtain ⟨x', hx'⟩ : (T e).Nonempty := by
    rcases Finset.mem_union.mp hx with h | h
    · exact ⟨x, h⟩
    · obtain ⟨i, hi, -⟩ := Finset.mem_biUnion.mp h
      have hi' : ¬ Disjoint (S i) (T e) := by simpa [touching] using hi
      obtain ⟨z, -, hz⟩ := Finset.not_disjoint_iff.mp hi'
      exact ⟨z, hz⟩
  by_contra hlt
  rw [not_le] at hlt
  refine he ?_
  simp only [localTerms, Finset.mem_filter, Finset.mem_univ, true_and]
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (hlt.ne_top)
  have hkm : k < m := by rw [← hk] at hlt; exact_mod_cast hlt
  refine ⟨x', hx', y', hy1, κ + k + κ, ?_, ?_⟩
  · push_cast
    calc G.edist x' y' ≤ G.edist x' y + G.edist y y' := G.edist_triangle
      _ ≤ (G.edist x' x + G.edist x y) + G.edist y y' := by gcongr; exact G.edist_triangle
      _ ≤ _ := by
        rw [← hk]
        gcongr
        · exact hG.diam_region e x' (Finset.mem_union_left _ hx') x hx
        · exact hG.diam_region e' y hy' y' (hSn hy1)
  · have : (k : ℝ) + 1 ≤ m := by exact_mod_cast hkm
    push_cast; linarith

/-! ### The algorithm -/

/-- **Adiabatic preparation with localized Hamiltonians**, arXiv:1508.00570v2, main text,
Eqs. (7)–(12). For every `α > 0`, every lower bound `q₀` of the filters, every gap `δ` and every
bound `κ` of the geometry there are constants `C`, `χ` with the following property, uniformly in
the number `N` of filters and in the local dimensions. Let `L = (1 + log(N/ε))^{1+α}`, evolve for
the time `τ = C L` with each of the `N` localized Hamiltonians containing the terms at distance
less than `χ L` from the respective filter, and start from the ground state `Ω` for trivial
filters. If the parent Hamiltonians of the first `n` filters have the gap `δ` for all `n < N`,
then the final state is within `ε` of the filtered state, up to a phase. -/
theorem exists_adiabatic_preparation {α q₀ δ : ℝ} (hα : 0 < α) (hq0 : 0 < q₀) (hq : q₀ ≤ 1)
    (hδ : 0 < δ) (κ : ℕ) : ∃ C χ : ℝ, 0 < C ∧ 0 < χ ∧
    ∀ {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
      {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
      {N : ℕ} {S : Fin N → Finset V} {T : E → Finset V} (_ : 1 ≤ N)
      (G : SimpleGraph V) (_ : BoundedGeometry G S T κ)
      (Q : CommutingFilters X S) (_ : Q.IsBounded q₀)
      (P : Interaction X T) (_ : ∀ e, (P.term e).PosSemidef) (_ : ∀ e, ‖P.term e‖ ≤ 1)
      (Ω : EuclideanSpace ℂ (Config X)) (_ : ‖Ω‖ = 1)
      (_ : ∀ x : EuclideanSpace ℂ (Config X),
        (∀ e, P.term e *ᵥ x.ofLp = 0) ↔ x ∈ Submodule.span ℂ {Ω})
      (_ : ∀ n < N, IsGapped ((Q.interpolate (prefixStage N n)).parent P).hamiltonian 0 δ)
      (ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1)
      (ψ : ℕ → ℝ → EuclideanSpace ℂ (Config X)) (_ : ψ 0 0 = Ω)
      (_ : ∀ n < N, ψ (n + 1) 0 = ψ n 1)
      (_ : ∀ n : Fin N, ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (ψ n)
        (-Complex.I • ((C * (1 + Real.log (N / ε)) ^ (1 + α) : ℝ) : ℂ) • toEuclideanCLM (𝕜 := ℂ)
          (Q.localizedHamiltonian P G α (χ * (1 + Real.log (N / ε)) ^ (1 + α)) n s) (ψ n s))
        (Set.Icc 0 1) s),
      ∃ θ : ℝ, ‖ψ N 0 - Complex.exp (θ * Complex.I) • Q.filteredState Ω‖ ≤ ε := by
  -- the constants
  set t := (q₀⁻¹ ^ κ) ^ 2 with ht
  have ht0 : 0 < t := by positivity
  obtain ⟨K, c, hK, hc, hpath⟩ := exists_isGappedGevreyPath_stagePath hα hq0 hq
    (B := κ * t) (by positivity)
  set Δ := q₀ ^ 2 * δ
  have hΔ : 0 < Δ := by positivity
  have hK' : 0 < max K Δ := lt_max_of_lt_right hΔ
  have hc' : 0 < max c 2 := lt_max_of_lt_right two_pos
  have hpi := Real.pi_pos
  set C₁ := 4 * Real.exp 1 * max c 2 ^ 2 * (4 * Real.pi ^ 2 / 3) ^ 5 * (max K Δ ^ 2 / Δ ^ 3)
  set A₁ := 8 * max c 2 * Real.exp 1 * (max K Δ / Δ) * (4 * Real.pi ^ 2 / 3) ^ 3
  have hC₁ : 0 < C₁ := by positivity
  have hA₁ : 1 ≤ A₁ := by
    have h1 : 1 ≤ max K Δ / Δ := (one_le_div hΔ).mpr (le_max_right _ _)
    have h2 : (2 : ℝ) ≤ max c 2 := le_max_right _ _
    have h3 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have h4 : (1 : ℝ) ≤ 4 * Real.pi ^ 2 / 3 := by nlinarith [Real.pi_gt_three]
    calc (1 : ℝ) = 1 * 1 * 1 * 1 ^ 3 := by norm_num
      _ ≤ A₁ := by
        simp only [A₁]
        gcongr
        nlinarith
  have hlogA : 0 ≤ Real.log (2 * A₁) := Real.log_nonneg (by linarith)
  set C := C₁ * (1 + Real.log (2 * A₁)) ^ (1 + α) with hC
  have hC0 : 0 < C := by positivity
  obtain ⟨χ₀, hχ₀, hloc⟩ := exists_localization_constant
    (A := 4 * κ * (2 * (κ * t)) * (κ * t)) (v := 4 * κ * (κ * t) * Real.exp (2 * 1 * κ))
    (C := C) (by positivity) hC0
  refine ⟨C, χ₀ * C + 2 * κ + 1, hC0, by positivity, ?_⟩
  intro V E _ _ _ X _ _ N S T hN G hG Q hQ P hP hP1 Ω hΩ hker hgap ε hε hε1 ψ hψ0 hnext hψ
  set L := (1 + Real.log (N / ε)) ^ (1 + α) with hL
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNε : 1 ≤ N / ε := (one_le_div hε).mpr (hε1.trans hN')
  have hlog : 0 ≤ Real.log (N / ε) := Real.log_nonneg hNε
  have hL1 : 1 + Real.log (N / ε) ≤ L := by
    have := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 1 + Real.log (N / ε) by linarith)
      (show (1 : ℝ) ≤ 1 + α by linarith)
    rwa [Real.rpow_one] at this
  have hL0 : 1 ≤ L := by linarith
  set τ := C * L with hτ
  have hτ0 : 0 < τ := by positivity
  set ρ := (χ₀ * C + 2 * κ + 1) * L with hρ
  have hρ0 : 0 < ρ := by positivity
  have hΩ0 : Ω ≠ 0 := by rintro rfl; simp at hΩ
  have hε' : 0 < ε / (2 * N) := by positivity
  -- the ground states of the partial products
  let Φ : ℕ → EuclideanSpace ℂ (Config X) := fun n ↦
    (Q.interpolate (prefixStage N n)).filteredState Ω
  have hΦn : ∀ n, ‖Φ n‖ = 1 := fun n ↦ filteredState_norm _ hΩ0
  have hΦker : ∀ n, toEuclideanCLM (𝕜 := ℂ)
      ((Q.interpolate (prefixStage N n)).parent P).hamiltonian (Φ n) = 0 := fun n ↦
    (parent_apply_eq_zero_iff hP hker hΩ0 _).mpr ⟨1, (one_smul _ _).symm⟩
  have hgevrey : ∀ n : Fin N, IsGappedGevreyPath α K c Δ
      fun s ↦ toEuclideanCLM (𝕜 := ℂ) (Q.stagePath P α n s).hamiltonian := fun n ↦
    hpath hQ P hP n ((hQ.interpolate hq _).norm_nearPart_le hq hP1 n hG.card_touching
      (hG.card_touched n)) hδ (hΦn n) (hΦker n)
      fun y hy ↦ quadratic_gap_of_isGapped hP hker hΩ0 (hgap n n.isLt) hy
  classical
  have hcont : ∀ n : Fin N, ContinuousOn
      (fun s ↦ toEuclideanCLM (𝕜 := ℂ) (Q.localizedHamiltonian P G α ρ n s))
      (Set.Icc 0 1) := by
    intro n
    have h1 : ∀ s, toEuclideanCLM (𝕜 := ℂ) (Q.localizedHamiltonian P G α ρ n s) =
        toEuclideanCLM (𝕜 := ℂ) (Q.stagePath P α n s).hamiltonian -
          toEuclideanCLM (𝕜 := ℂ) (∑ e with e ∉ localTerms G S T n ρ,
            (Q.stagePath P α n 0).term e) := by
      intro s
      classical
      rw [← map_sub, localizedHamiltonian, LocalInteraction.hamiltonian,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ localTerms G S T n ρ)]
      have h2 : ∑ e with e ∉ localTerms G S T n ρ, (Q.stagePath P α n s).term e =
          ∑ e with e ∉ localTerms G S T n ρ, (Q.stagePath P α n 0).term e :=
        Finset.sum_congr rfl fun e he ↦ Q.stagePath_term_eq P α n
          (fun h ↦ (Finset.mem_filter.mp he).2 (mem_localTerms_of_touching hρ0 h)) s 0
      rw [h2, add_sub_cancel_right]
      congr 1
      exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl
    simp only [h1]
    exact (hgevrey n).contDiffOn.continuousOn.sub continuousOn_const
  have hherm : ∀ (n : Fin N) s e, ((Q.stagePath P α n s).term e).IsHermitian := fun n s e ↦
    (parent_positive _ P hP e).isHermitian
  have hsymm : ∀ n : Fin N, ∀ s, (toEuclideanCLM (𝕜 := ℂ)
      (Q.localizedHamiltonian P G α ρ n s) : EuclideanSpace ℂ (Config X) →ₗ[ℂ]
        EuclideanSpace ℂ (Config X)).IsSymmetric := fun n s ↦
    isSymmetric_toEuclideanLin_iff.mpr
      (isSelfAdjoint_sum _ fun e _ ↦ (hherm n s e).isSelfAdjoint).isHermitian
  -- one step
  have hstep : ∀ n : Fin N, ∀ x : ℝ → EuclideanSpace ℂ (Config X), x 0 = Φ n →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt x (-Complex.I • (τ : ℂ) •
        toEuclideanCLM (𝕜 := ℂ) (Q.localizedHamiltonian P G α ρ n s) (x s)) (Set.Icc 0 1) s) →
      ∃ θ : ℝ, ‖x 1 - Complex.exp (θ * Complex.I) • Φ (n + 1)‖ ≤ ε / N := by
    intro n x hx0 hx
    -- the evolution with all terms
    obtain ⟨y, hy0, hy⟩ := LinearEvolution.exists_solution zero_le_one
      (T := fun s ↦ ContinuousLinearMap.restrictScalars ℝ (-Complex.I • (τ : ℂ) •
        toEuclideanCLM (𝕜 := ℂ) (Q.stagePath P α n s).hamiltonian))
      ((ContinuousLinearMap.restrictScalarsL ℂ _ _ ℝ ℝ).continuous.comp_continuousOn
        (((hgevrey n).contDiffOn.continuousOn.const_smul (τ : ℂ)).const_smul (-Complex.I))) (Φ n)
    obtain ⟨θ, hθ⟩ := exists_phase_norm_sub_le_of_runtime (hgevrey n) hε'
      ((div_le_one (by positivity)).mpr (by linarith)) hτ0
      (by
        calc _ ≤ C₁ * ((1 + Real.log (2 * A₁)) ^ (1 + α) * L) := by
              refine mul_le_mul_of_nonneg_left ?_ hC₁.le
              exact log_rpow_le_of_error hA₁ hα.le hN hε hε1
          _ = τ := by rw [hτ, hC]; ring)
      (φ₀ := Φ n) (φ₁ := Φ (n + 1))
      (by rw [Q.stagePath_zero P hα]; exact hΦker n) (hΦn n)
      (by rw [Q.stagePath_one P hα]; exact hΦker (n + 1)) (hΦn (n + 1)) hy0 hy
    -- localization
    set m : ℕ := ⌈χ₀ * τ⌉₊ with hm
    have hmρ : (m : ℝ) + 2 * κ ≤ ρ := by
      have h1 : (m : ℝ) < χ₀ * τ + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
      have h3 : (2 * κ + 1 : ℝ) ≤ (2 * κ + 1) * L := le_mul_of_one_le_right (by positivity) hL0
      have h4 : ρ = χ₀ * τ + (2 * κ + 1) * L := by rw [hρ, hτ]; ring
      linarith
    classical
    have hterm : ∀ e, ‖(Q.stagePath P α n 0).term e‖ ≤ t := fun e ↦
      (hQ.interpolate hq _).norm_parent_term_le hq (hP1 e) (hG.card_touching e)
    have hzero : ∀ e, (Q.stagePath P α n 0).term e *ᵥ (x 0).ofLp = 0 := by
      have h1 := (Interaction.hamiltonian_mulVec_eq_zero_iff
        ((Q.interpolate (prefixStage N n)).parent_positive P hP)).mp
        (congrArg WithLp.ofLp (hΦker n))
      intro e
      rw [Q.stagePath_zero P hα, hx0]
      exact h1 e
    have hlocal := norm_localized_path_sub_le G (Q.stagePath P α n) (localTerms G S T n ρ)
      (changingRegion S T n) (fun s _ ↦ hherm n s)
      (fun s _ e he ↦ Q.stagePath_term_eq P α n
        (fun h ↦ he (mem_localTerms_of_touching hρ0 h)) s 0)
      (fun s _ ↦ Q.stagePath_sub_mem P α n s 0)
      (fun s _ ↦ norm_stagePath_sub_le hQ hq hP1 hG α n s 0) κ hG.diam_region κ hG.card_region
      (b₀ := κ * t) (by positivity) (fun v ↦ by
        refine (Finset.sum_le_sum fun e _ ↦ hterm e).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
        exact hG.card_site v) m
      (fun e he a ha b hb ↦ le_edist_of_notMem_localTerms hG he hmρ ha hb)
      zero_le_one hτ0.le (hy0.trans hx0.symm) hzero hy hx
    have hsum : ∑ e ∈ (localTerms G S T n ρ)ᶜ, ‖(Q.stagePath P α n 0).term e‖ ≤ κ * N * t := by
      refine (Finset.sum_le_sum fun e _ ↦ hterm e).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      gcongr
      exact_mod_cast (Finset.card_le_univ _).trans hG.card_le
    have hτC : C * (1 + Real.log (N / ε)) ≤ τ := by rw [hτ]; gcongr
    have hlocal' : ‖y 1 - x 1‖ ≤ ε / (2 * N) := by
      refine (hlocal.trans ?_).trans (hloc N hN ε hε hε1 τ hτC m (Nat.le_ceil _))
      rw [hx0, hΦn, mul_one, one_mul]
      calc _ ≤ 4 * κ * (2 * (κ * t)) * (κ * N * t) * τ ^ 2 *
            Real.exp (4 * κ * (κ * t) * Real.exp (2 * 1 * κ) * τ - m) := by gcongr
        _ = _ := by ring
    refine ⟨θ, ?_⟩
    calc _ = ‖(y 1 - Complex.exp (θ * Complex.I) • Φ (n + 1)) - (y 1 - x 1)‖ := by
          congr 1; abel
      _ ≤ ε / (2 * N) + ε / (2 * N) := (norm_sub_le _ _).trans (add_le_add hθ hlocal')
      _ = ε / N := by field_simp; ring
  -- all steps
  have hΦ0 : Φ 0 = Ω := by
    have h1 : (Q.interpolate (prefixStage N 0)).product Finset.univ = 1 := by
      refine Finset.noncommProd_eq_pow_card _ _ _ 1 (fun i _ ↦ ?_) |>.trans (one_pow _)
      change Q.interpolateTerm i (prefixStage N 0 i) = 1
      rw [show prefixStage N 0 i = 0 by simp [prefixStage], Q.interpolateTerm_zero]
    simp [Φ, filteredState, h1, hΩ]
  obtain ⟨θ, hθ⟩ := exists_phase_norm_sequential_sub_le (N := N) (τ := τ) (η := ε / N)
    (G := fun n s ↦ if h : n < N then
      toEuclideanCLM (𝕜 := ℂ) (Q.localizedHamiltonian P G α ρ ⟨n, h⟩ s) else 0) (Φ := Φ) (ψ := ψ)
    (fun n hn ↦ by simpa only [hn, dite_true] using hcont ⟨n, hn⟩)
    (fun n hn s _ ↦ by simpa only [hn, dite_true] using hsymm ⟨n, hn⟩ s)
    (fun n hn x hx0 hx ↦ hstep ⟨n, hn⟩ x hx0 (by simpa only [hn, dite_true] using hx))
    (hψ0.trans hΦ0.symm) hnext
    (fun n hn s hs ↦ by simpa only [hn, dite_true] using hψ ⟨n, hn⟩ s hs) N le_rfl
  refine ⟨θ, ?_⟩
  have hfinal : Φ N = Q.filteredState Ω := by
    simp only [Φ]; rw [prefixStage_self, interpolate_one]
  rw [hfinal] at hθ
  exact hθ.trans_eq (by field_simp)

end TNLean.PEPS.CommutingFilters
