/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Filtered.BlockGeometry
public import TNLean.PEPS.ParentHamiltonian.Filtered.ReflectionPreparation
import QICLean.Algebra.Combinatorics.ConnectedSetCount

/-!
# Preparation by blocks of the size of the light cone

In the scheme of Ge, Molnár and Cirac, arXiv:1508.00570v2, Eqs. (1) and (2), the filters are
switched on one after the other, so that of the order of `Λ^D` steps of depth `Λ` are needed even
for filters at a large distance. Here all filters of a block of the size `Λ` of the light cone are
switched on together. This takes `O(√(Λ^D/δ))` steps for each block, and the blocks need a constant
number of colours. The depth is `O(√(Λ^D/δ) Λ)` in place of `O(Λ^{D+1})`, the number of two-site
gates is `O(N √(Λ^D/δ) Λ)`, and the number of ancilla qubits is `O(N Λ)`. The parent Hamiltonians
for all values of the filters are assumed to have the gap `δ`, and balls of twice the radius have at
most a constant multiple of the number of sites. These statements extend the source and are not
contained in it.

## Main results

* `CommutingFilters.exists_isSchedule_block` — the schedule of the blocks.
* `CommutingFilters.exists_block_preparation` — the preparation in the norm.
* `CommutingFilters.exists_local_block_preparation` — the preparation of all local expectation
  values in a depth independent of the number of filters.
-/

@[expose] public section

open Matrix ManyBody QuantumCircuit
open scoped ComplexOrder Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace TNLean.PEPS.CommutingFilters

/-- The light cone of one block of the size of `s` sweeps has at most `blockConst κ D (s + 1)^D`
parent terms. -/
def blockConst (κ D : ℕ) : ℕ := κ * (κ * (6 * radiusRate κ + 2) ^ D * κ) + 1

/-- A block of the size of `s` sweeps is switched on in at most
`blockStepConst q₀ κ D √((s + 1)^D / δ)` steps. -/
def blockStepConst (q₀ : ℝ) (κ D : ℕ) : ℝ := dressingLipschitz q₀ κ * √(2 * blockConst κ D) + 2

theorem dressingLipschitz_nonneg {q₀ : ℝ} (hq0 : 0 < q₀) (κ : ℕ) : 0 ≤ dressingLipschitz q₀ κ := by
  unfold dressingLipschitz; positivity

/-- The number of steps for a block. -/
theorem exists_blockSteps {q₀ : ℝ} (hq0 : 0 < q₀) (κ D s : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ J : ℕ, 1 ≤ J ∧
      2 * (((blockConst κ D * (s + 1) ^ D : ℕ) : ℝ) * dressingLipschitz q₀ κ ^ 2) ≤
        δ * (J : ℝ) ^ 2 ∧
      (J : ℝ) ≤ blockStepConst q₀ κ D * √(((s : ℝ) + 1) ^ D / δ) := by
  have hL := dressingLipschitz_nonneg hq0 κ
  set L := dressingLipschitz q₀ κ
  set z := ((s : ℝ) + 1) ^ D / δ with hz
  have hz1 : 1 ≤ z := (one_le_div hδ).mpr
    (hδ1.trans (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg s))))
  set x := L * √(2 * blockConst κ D) * √z with hx
  have hx0 : 0 ≤ x := by positivity
  refine ⟨⌈x⌉₊ + 1, Nat.le_add_left 1 _, ?_, ?_⟩
  · have h1 : x ≤ ((⌈x⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil x]
    calc _ = δ * x ^ 2 := by
          rw [hx, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), hz]
          push_cast; field_simp
      _ ≤ _ := by gcongr
  · have h1 := (Nat.ceil_lt_add_one hx0).le
    have h2 : 1 ≤ √z := Real.one_le_sqrt.mpr hz1
    push_cast
    rw [blockStepConst, add_mul]
    linarith

theorem sqrt_div_le {s D : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    √(((s : ℝ) + 1) ^ D / δ) ≤ 1 / δ * ((s : ℝ) + 1) ^ D := by
  have hz1 : 1 ≤ ((s : ℝ) + 1) ^ D / δ := (one_le_div hδ).mpr
    (hδ1.trans (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg s))))
  refine (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩).trans
    (le_of_eq (by ring : ((s : ℝ) + 1) ^ D / δ = _))
  nlinarith

section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  {X : V → Type} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {N : ℕ} {S : Fin N → Finset V} {T : E → Finset V}

theorem IsSwitch.mono {Q : CommutingFilters X S} {P : Interaction X T}
    {Ω : EuclideanSpace ℂ (Config X)} {g g' : ℝ} {J : ℕ} {Z : Finset V}
    {u u' : Fin N → unitInterval} (h : IsSwitch Q P Ω g J Z u u') (hg : g' ≤ g) :
    IsSwitch Q P Ω g' J Z u u' :=
  let ⟨w, h0, h1, h2, h3, h4⟩ := h
  ⟨w, h0, h1, h2, fun j hj y hy ↦
    (mul_le_mul_of_nonneg_right hg (sq_nonneg _)).trans (h3 j hj y hy), h4⟩

omit [Fintype V] in
private theorem blockSupport_perm_comp {K : ℕ} (b : Fin N → Fin K) (σ : Equiv.Perm (Fin K))
    (k : Fin K) : blockSupport S (σ.symm ∘ b) k = blockSupport S b (σ k) := by
  simp [blockSupport, Equiv.symm_apply_eq]

/-- **The schedule of the blocks.** Let the parent Hamiltonians for all values of the filters have
the gap `δ`, and let balls of twice the radius have at most `κ` times as many sites. The filters are
divided into blocks of the size of the light cone of `s` sweeps. The blocks have `κ⁴ + 1` colours,
their light cones contain at most `(κ⁵ + 1) N` parent terms in total, and each of them is switched
on in `J` steps with `J² ≥ 2 M L² / δ`, where `M` is a bound of the number of parent terms in one
light cone. -/
theorem exists_isSchedule_block {Q : CommutingFilters X S} {q₀ : ℝ} (hQ : Q.IsBounded q₀)
    (hq : q₀ ≤ 1) {G : SimpleGraph V} {κ D : ℕ} (hG : BoundedGeometry G S T κ)
    (hG' : PolynomialGeometry G S κ D) (hS : ∀ n, ∀ x ∈ S n, ∀ y ∈ S n, G.edist x y ≤ κ)
    (hκ : IsDoubling G κ) {P : Interaction X T} (hP : ∀ e, (P.term e).PosSemidef)
    (hP1 : ∀ e, ‖P.term e‖ ≤ 1) {Ω : EuclideanSpace ℂ (Config X)} (hΩ : Ω ≠ 0)
    (hker : ∀ x : EuclideanSpace ℂ (Config X),
      (∀ e, P.term e *ᵥ x.ofLp = 0) ↔ x ∈ Submodule.span ℂ {Ω}) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ u, IsGapped ((Q.interpolate u).parent P).hamiltonian 0 δ) {s J : ℕ} (hJ1 : 1 ≤ J)
    (hJ : 2 * (((blockConst κ D * (s + 1) ^ D : ℕ) : ℝ) * dressingLipschitz q₀ κ ^ 2) ≤
      δ * (J : ℝ) ^ 2) :
    ∃ (K : ℕ) (_ : K ≤ N) (b : Fin N → Fin K) (M : Fin K → ℕ) (col : Fin K → ℕ),
      IsSchedule Q P Ω G κ (q₀ ^ 2 * δ) J b M s (κ ^ 4 + 1) col ∧
      (∀ k, M k ≤ blockConst κ D * (s + 1) ^ D) ∧ ∑ k, M k ≤ (κ ^ 5 + 1) * N ∧
      ∀ k, ∀ x ∈ nearRegion G S T (blockSupport S b k) (sweepRadius κ s),
        ∀ y ∈ nearRegion G S T (blockSupport S b k) (sweepRadius κ s),
          G.edist x y ≤ (14 * radiusRate κ * (s + 1) : ℕ) := by
  classical
  set q := sweepRadius κ s + 2 * κ with hqdef
  have hq2 : q ≤ 2 * radiusRate κ * (s + 1) := by
    have : 2 * radiusRate κ * (s + 1) = q +
        (3 + 4 * s + 4 * κ * (κ * κ + 1) * s + 8 * κ * (κ * κ + 1) + 2 * κ * s) := by
      simp only [hqdef, radiusRate, sweepRadius]; ring
    omega
  obtain ⟨K, hK, ctr, b₀, hnet⟩ := exists_isNet hS q
  have hdeg := hnet.card_colours_le hG hS hκ le_rfl
  let Γ : SimpleGraph (Fin K) :=
    { Adj := fun k l ↦ k ≠ l ∧ ¬ Disjoint
        (nearRegion G S T (blockSupport S b₀ k) (sweepRadius κ s))
        (nearRegion G S T (blockSupport S b₀ l) (sweepRadius κ s))
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun h' ↦ h.2 h'.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  have hcol : Γ.Colorable (κ ^ 4 + 1) := by
    refine SimpleGraph.colorable_succ_of_forall_degree_le _ fun k ↦ ?_
    refine (Finset.card_le_card fun l hl ↦ ?_).trans (hdeg k)
    rw [SimpleGraph.mem_neighborFinset] at hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl.2⟩
  obtain ⟨col⟩ := hcol
  let col' : Fin K → Fin (κ ^ 4 + 1) := col
  let σ := Tuple.sort col'
  let b := σ.symm ∘ b₀
  have hnet' : IsNet G S κ q (ctr ∘ σ) b := hnet.perm σ
  let M : Fin K → ℕ := fun k ↦ (nearTerms G T (blockSupport S b k) (sweepRadius κ s)).card + 1
  have hM : ∀ k, M k ≤ blockConst κ D * (s + 1) ^ D := fun k ↦ by
    have h1 := hnet'.card_nearTerms_le hG hG' le_rfl k
    have h2 : 3 * q + 2 ≤ (6 * radiusRate κ + 2) * (s + 1) := by linarith
    calc M k ≤ κ * (κ * ((6 * radiusRate κ + 2) * (s + 1)) ^ D * κ) + (s + 1) ^ D :=
          Nat.add_le_add (h1.trans (by gcongr)) (Nat.one_le_pow _ _ (Nat.succ_pos s))
      _ = _ := by rw [blockConst, mul_pow]; ring
  refine ⟨K, hK, b, M, fun k ↦ col' (σ k), ⟨fun k ↦ ?_, fun k ↦ Nat.le_add_left 1 _,
    fun k ↦ Nat.le_succ _, fun _ _ h ↦ Tuple.monotone_sort col' h, fun k ↦ (col' (σ k)).isLt,
    fun k l hkl hc ↦ ?_⟩, hM, ?_, fun k x hx y hy ↦ ?_⟩
  · refine (isSwitch_block hQ hq hP hP1 hΩ hker hδ hgap hG.card_touching
      (F := nearTerms G T (blockSupport S b k) (sweepRadius κ s))
      (fun i hi ↦ blockStage_succ_eq hi)
      (fun e he ↦ mem_nearTerms_of_not_disjoint (by unfold sweepRadius; positivity) he)
      hJ1 (le_trans ?_ hJ)).mono
      (mul_le_of_le_one_left hδ.le (pow_le_one₀ hQ.pos.le hq))
    have h1 : ((nearTerms G T (blockSupport S b k) (sweepRadius κ s)).card : ℝ) ≤
        ((blockConst κ D * (s + 1) ^ D : ℕ) : ℝ) := by
      exact_mod_cast (Nat.le_succ _).trans (hM k)
    gcongr
  · rw [blockSupport_perm_comp, blockSupport_perm_comp]
    by_contra hd
    exact col.valid (v := σ k) (w := σ l) ⟨σ.injective.ne hkl, hd⟩ (Fin.ext hc)
  · calc ∑ k, M k = (∑ k, (nearTerms G T (blockSupport S b k) (sweepRadius κ s)).card) + K := by
          simp [M, Finset.sum_add_distrib]
      _ ≤ κ ^ 4 * (κ * N) + N := Nat.add_le_add (hnet'.sum_card_nearTerms_le hG hκ le_rfl) hK
      _ = _ := by ring
  · refine (hnet'.edist_nearRegion_le hG hS le_rfl k x hx y hy).trans ?_
    exact_mod_cast (by linarith : 7 * q ≤ 14 * radiusRate κ * (s + 1))

end

/-- The costs of the schedule of blocks in terms of `Λ`. -/
private theorem exists_block_costs (m : ReflectionMethod) (D : ℕ) {C₁ C₂ c c' χ : ℝ}
    (hC₁ : 1 ≤ C₁) (hC₂ : 0 < C₂) (hc : 0 ≤ c) (hc' : 0 ≤ c') (hχ : 0 ≤ χ) : ∃ C : ℝ, 0 < C ∧
    ∀ {Λ δ : ℝ} {s K N J : ℕ}, 1 ≤ Λ → 0 < δ → (s : ℝ) + 1 ≤ C₁ * Λ → K ≤ N →
      (J : ℝ) ≤ c' * √(((s : ℝ) + 1) ^ D / δ) →
      C₂ * m.qubits Λ (c * N) K ≤ C * N * Λ ∧
      C₂ * (χ * (J * (Λ * m.testFactor Λ))) ≤ C * √(Λ ^ D / δ) * Λ * m.testFactor Λ ∧
      C₂ * (J * (Λ * (c * N))) ≤ C * N * √(Λ ^ D / δ) * Λ := by
  set r := c' * √(C₁ ^ D)
  have hr : 0 ≤ r := by positivity
  refine ⟨C₂ * (c + 1) * (χ + 1) * (r + 1), by positivity, ?_⟩
  intro Λ δ s K N J hΛ hδ hsΛ hK hJ
  have hΛ0 : 0 ≤ Λ := by linarith
  have ht := m.one_le_testFactor hΛ
  have hK' : (K : ℝ) ≤ N := by exact_mod_cast hK
  have hJ' : (J : ℝ) ≤ r * √(Λ ^ D / δ) := by
    refine hJ.trans ?_
    rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
    gcongr
    calc ((s : ℝ) + 1) ^ D / δ ≤ (C₁ * Λ) ^ D / δ := by gcongr
      _ = _ := by rw [mul_pow]; ring
  set z := √(Λ ^ D / δ)
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · have h1 : m.qubits Λ (c * N) K ≤ (c + 1) * (N * Λ) := by
      have h2 : (0 : ℝ) ≤ N * Λ := by positivity
      cases m
      · change Λ * (c * N) ≤ _; linarith
      · change c * N + Λ * K ≤ _
        have h3 : c * N ≤ c * (N * Λ) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (Nat.cast_nonneg _) hΛ) hc
        have h4 := mul_le_mul_of_nonneg_left hK' hΛ0
        linarith
    calc _ ≤ C₂ * ((c + 1) * (N * Λ)) := by gcongr
      _ = C₂ * (c + 1) * 1 * 1 * N * Λ := by ring
      _ ≤ _ := by gcongr <;> linarith
  · calc _ ≤ C₂ * (χ * (r * z * (Λ * m.testFactor Λ))) := by gcongr
      _ = C₂ * 1 * χ * r * z * Λ * m.testFactor Λ := by ring
      _ ≤ _ := by gcongr <;> linarith
  · calc _ ≤ C₂ * (r * z * (Λ * (c * N))) := by gcongr
      _ = C₂ * c * 1 * r * N * z * Λ := by ring
      _ ≤ _ := by gcongr <;> linarith

/-- **Preparation by blocks.** Let the filters have range at most `κ`, let balls of twice the radius
have at most `κ` times as many sites, and let the parent Hamiltonians for all values of the filters
have the gap `δ ≤ 1`. The filtered state is prepared from `Ω` within the error `ε` in depth
`O(√(Λ^D/δ) Λ)` with `O(N √(Λ^D/δ) Λ)` two-site gates and `O(N Λ)` ancilla qubits, where
`Λ = (1 + log(N/(δ ε))) / δ`. For reflections by a quantum walk `Λ = (1 + log(N/(δ ε))) / √δ`, and
the depth has the additional factor `1 + log Λ`. The constant `C` depends only on the lower bound
`q₀` of the filters, the geometry `κ`, `D` and the bound `d` of the local dimensions. This extends
Eqs. (1) and (2) of arXiv:1508.00570v2, where single filters are switched on, and is not stated
there. -/
theorem exists_block_preparation (m : ReflectionMethod) {q₀ : ℝ} (hq0 : 0 < q₀)
    (hq : q₀ ≤ 1) (κ D : ℕ) {d : ℕ} (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧
    ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
      {X : V → Type} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
      {N : ℕ} {S : Fin N → Finset V} {T : E → Finset V} (_ : 1 ≤ N)
      (G : SimpleGraph V) (_ : BoundedGeometry G S T κ) (_ : PolynomialGeometry G S κ D)
      (_ : IsDoubling G κ) (_ : ∀ n, ∀ x ∈ S n, ∀ y ∈ S n, G.edist x y ≤ κ)
      (_ : ∀ v, Fintype.card (X v) ≤ d) (Q : CommutingFilters X S) (_ : Q.IsBounded q₀)
      (P : Interaction X T) (_ : ∀ e, (P.term e).PosSemidef) (_ : ∀ e, ‖P.term e‖ ≤ 1)
      (Ω : EuclideanSpace ℂ (Config X)) (_ : ‖Ω‖ = 1)
      (_ : ∀ x : EuclideanSpace ℂ (Config X),
        (∀ e, P.term e *ᵥ x.ofLp = 0) ↔ x ∈ Submodule.span ℂ {Ω})
      (δ : ℝ) (_ : 0 < δ) (_ : δ ≤ 1)
      (_ : ∀ u, IsGapped ((Q.interpolate u).parent P).hamiltonian 0 δ)
      (ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1)
      (Λ : ℝ) (_ : Λ = (1 + Real.log (N / (δ * ε))) / m.rate δ),
      IsPreparedWithin Ω (Q.filteredState Ω) ε (C * N * Λ)
        (C * √(Λ ^ D / δ) * Λ * m.testFactor Λ) (C * N * √(Λ ^ D / δ) * Λ) := by
  have hstep : 0 ≤ blockStepConst q₀ κ D := by
    have := dressingLipschitz_nonneg hq0 κ
    unfold blockStepConst; positivity
  obtain ⟨C₁, hC₁, hs⟩ := exists_sweeps_local m hq0 hq κ 0 D
    (C₀ := 16 * blockStepConst q₀ κ D) (by positivity)
  obtain ⟨C₂, hC₂, h⟩ := exists_preparation_of_schedule m hq κ D (blockConst κ D) hd hC₁
  obtain ⟨C, hC, hcost⟩ := exists_block_costs m D (c := ((κ ^ 5 + 1 : ℕ) : ℝ))
    (χ := ((κ ^ 4 + 1 : ℕ) : ℝ)) hC₁ hC₂ (Nat.cast_nonneg _) hstep (Nat.cast_nonneg _)
  refine ⟨C, hC, ?_⟩
  intro V E _ _ _ X _ _ N S T hN G hG hG' hκ hS hX Q hQ P hP hP1 Ω hΩ hker δ hδ hδ1 hgap ε hε hε1
    Λ hΛe
  obtain ⟨s, hs1, hsε, hsΛ⟩ := hs hδ hδ1 hN hε hε1
  rw [← hΛe] at hsΛ
  have hΛ : 1 ≤ Λ := by
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have h1 : δ * ε ≤ 1 := (mul_le_of_le_one_left hε.le hδ1).trans hε1
    rw [hΛe, one_le_div (m.rate_pos hδ)]
    linarith [m.rate_le_one hδ1,
      Real.log_nonneg ((one_le_div (mul_pos hδ hε)).mpr (h1.trans hN'))]
  obtain ⟨J, hJ1, hJ, hJb⟩ := exists_blockSteps hq0 κ D s hδ hδ1
  obtain ⟨K, hK, b, M, col, hsch, hM, hB, -⟩ := exists_isSchedule_block hQ hq hG hG' hS hκ hP hP1
    (by rintro rfl; simp at hΩ) hker hδ hgap hJ1 hJ
  have hθ : 0 ≤ sweepFactor m q₀ (q₀ ^ 2 * δ) κ := sweepFactor_nonneg _ _ (by positivity) _
  have hK' : (K : ℝ) ≤ N := by exact_mod_cast hK
  have hε' : K * (J * (16 * sweepFactor m q₀ (q₀ ^ 2 * δ) κ ^ s)) ≤ ε := by
    have h1 := hsε (s + 1)
    rw [Nat.Ico_succ_singleton, Finset.sum_singleton, pow_zero, one_mul] at h1
    refine le_trans ?_ h1
    calc _ ≤ N * ((blockStepConst q₀ κ D * (1 / δ * ((s : ℝ) + 1) ^ D)) *
          (16 * sweepFactor m q₀ (q₀ ^ 2 * δ) κ ^ s)) := by
          gcongr
          exact hJb.trans (mul_le_mul_of_nonneg_left (sqrt_div_le hδ hδ1) hstep)
      _ = _ := by ring
  obtain ⟨h1, h2, h3⟩ := hcost hΛ hδ hsΛ hK hJb
  exact (h hG hX hQ hP hP1 hΩ hker (by positivity) hsch hs1 hM hΛ hsΛ
    (B := ((κ ^ 5 + 1 : ℕ) : ℝ) * N) (by exact_mod_cast hB) hε').mono h1 h2 h3

/-- **Local expectation values by blocks.** Under the hypotheses of the preparation by blocks one
circuit of depth `O(√(Λ^D/δ) Λ)` with `O(N √(Λ^D/δ) Λ)` two-site gates and `O(N Λ)` ancilla qubits,
where `Λ = (1 + log(n/(δ ε))) / δ`, takes `Ω` to a state in which the expectation value of every
observable `O` on at most `n` sites agrees with that in the filtered state up to `ε ‖O‖`. For
reflections by a quantum walk `Λ = (1 + log(n/(δ ε))) / √δ`, and the depth has the additional factor
`1 + log Λ`. The depth does not depend on the number `N` of filters. This is not stated in
arXiv:1508.00570v2. -/
theorem exists_local_block_preparation (m : ReflectionMethod) {q₀ : ℝ} (hq0 : 0 < q₀)
    (hq : q₀ ≤ 1) (κ D : ℕ) {d : ℕ} (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧
    ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
      {X : V → Type} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
      {N : ℕ} {S : Fin N → Finset V} {T : E → Finset V}
      (G : SimpleGraph V) (_ : BoundedGeometry G S T κ) (_ : PolynomialGeometry G S κ D)
      (_ : IsDoubling G κ) (_ : ∀ n, ∀ x ∈ S n, ∀ y ∈ S n, G.edist x y ≤ κ)
      (_ : ∀ v, Fintype.card (X v) ≤ d) (Q : CommutingFilters X S) (_ : Q.IsBounded q₀)
      (P : Interaction X T) (_ : ∀ e, (P.term e).PosSemidef) (_ : ∀ e, ‖P.term e‖ ≤ 1)
      (Ω : EuclideanSpace ℂ (Config X)) (_ : ‖Ω‖ = 1)
      (_ : ∀ x : EuclideanSpace ℂ (Config X),
        (∀ e, P.term e *ᵥ x.ofLp = 0) ↔ x ∈ Submodule.span ℂ {Ω})
      (δ : ℝ) (_ : 0 < δ) (_ : δ ≤ 1)
      (_ : ∀ u, IsGapped ((Q.interpolate u).parent P).hamiltonian 0 δ)
      (n : ℕ) (_ : 1 ≤ n) (ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1)
      (Λ : ℝ) (_ : Λ = (1 + Real.log (n / (δ * ε))) / m.rate δ),
      IsLocallyPreparedWithin Ω (Q.filteredState Ω) n ε (C * N * Λ)
        (C * √(Λ ^ D / δ) * Λ * m.testFactor Λ) (C * N * √(Λ ^ D / δ) * Λ) := by
  have hstep : 0 ≤ blockStepConst q₀ κ D := by
    have := dressingLipschitz_nonneg hq0 κ
    unfold blockStepConst; positivity
  set c₁ := κ * radiusRate κ ^ D * κ
  set c₂ := (κ ^ 4 + 1) * (14 * radiusRate κ) + 1
  obtain ⟨C₁, hC₁, hs⟩ := exists_sweeps_local m hq0 hq κ D (D + D)
    (C₀ := 64 * blockStepConst q₀ κ D * c₁ * (κ * c₂ ^ D)) (by positivity)
  obtain ⟨C₂, hC₂, h⟩ := exists_local_preparation_of_schedule m hq0 hq κ D (blockConst κ D) hd hC₁
  obtain ⟨C, hC, hcost⟩ := exists_block_costs m D (c := ((κ ^ 5 + 1 : ℕ) : ℝ))
    (χ := ((κ ^ 4 + 1 : ℕ) : ℝ)) hC₁ hC₂ (Nat.cast_nonneg _) hstep (Nat.cast_nonneg _)
  refine ⟨C, hC, ?_⟩
  intro V E _ _ _ X _ _ N S T G hG hG' hκ hS hX Q hQ P hP hP1 Ω hΩ hker δ hδ hδ1 hgap n hn ε hε hε1
    Λ hΛe
  obtain ⟨s, hs1, hsε, hsΛ⟩ := hs hδ hδ1 hn hε hε1
  rw [← hΛe] at hsΛ
  have hΛ : 1 ≤ Λ := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : δ * ε ≤ 1 := (mul_le_of_le_one_left hε.le hδ1).trans hε1
    rw [hΛe, one_le_div (m.rate_pos hδ)]
    linarith [m.rate_le_one hδ1,
      Real.log_nonneg ((one_le_div (mul_pos hδ hε)).mpr (h1.trans hn'))]
  obtain ⟨J, hJ1, hJ, hJb⟩ := exists_blockSteps hq0 κ D s hδ hδ1
  obtain ⟨K, hK, b, M, col, hsch, hM, hB, hdiam⟩ := exists_isSchedule_block hQ hq hG hG' hS hκ hP
    hP1 (by rintro rfl; simp at hΩ) hker hδ hgap hJ1 hJ
  have hg : 0 ≤ q₀ ^ 2 * δ := by positivity
  obtain ⟨h1, h2, h3⟩ := hcost hΛ hδ hsΛ hK hJb
  refine (h hG hG' hX hQ hP hP1 hΩ hker hδ hδ1 hsch hs1 hM hΛ hsΛ
    (B := ((κ ^ 5 + 1 : ℕ) : ℝ) * N) (by exact_mod_cast hB) hdiam hε fun L ↦ ?_).mono h1 h2 h3
  refine le_trans ?_ (hsε L)
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun t _ ↦ mul_nonneg (by positivity)
    (pow_nonneg (sweepFactor_nonneg _ _ hg _) _))
  have h6 : (((κ ^ 4 + 1) * (14 * radiusRate κ * (s + 1)) + 1 : ℕ) : ℝ) ≤ c₂ * ((s : ℝ) + 1) := by
    have : (κ ^ 4 + 1) * (14 * radiusRate κ * (s + 1)) + 1 ≤ c₂ * (s + 1) := by
      have e : c₂ * (s + 1) = (κ ^ 4 + 1) * (14 * radiusRate κ * (s + 1)) + 1 + s := by
        simp only [c₂]; ring
      omega
    exact_mod_cast this
  have h7 : (J : ℝ) ≤ blockStepConst q₀ κ D * (1 / δ * ((s : ℝ) + 1) ^ D) :=
    hJb.trans (mul_le_mul_of_nonneg_left (sqrt_div_le hδ hδ1) hstep)
  calc _ = 64 * J * c₁ * (n * (κ *
        (((κ ^ 4 + 1) * (14 * radiusRate κ * (s + 1)) + 1 : ℕ) : ℝ) ^ D)) := by
          simp only [c₁]; push_cast; ring
    _ ≤ 64 * (blockStepConst q₀ κ D * (1 / δ * ((s : ℝ) + 1) ^ D)) * c₁ *
        (n * (κ * (c₂ * ((s : ℝ) + 1)) ^ D)) := by gcongr
    _ = _ := by rw [mul_pow, pow_add]; ring

end TNLean.PEPS.CommutingFilters
