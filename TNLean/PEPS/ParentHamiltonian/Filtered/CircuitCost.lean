/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Sort
public import QICLean.Algebra.Combinatorics.ConnectedSetCount
public import TNLean.PEPS.ParentHamiltonian.Filtered.CircuitPreparation

/-!
# Gate count and depth of the preparation of filtered states

Ge, Molnár and Cirac, [arXiv:1508.00570v2](https://arxiv.org/pdf/1508.00570), Eqs. (1) and (2):
under a uniform gap the state of Eq. (3) is prepared within the error `ε` by a circuit with
`O(N polylog(N/ε))` gates and depth `O(polylog(N/ε))`. For the gate count the gap is needed for the
sets of the first `n` filters in the given order; for the depth it is assumed for all sets of
filters, and the filters are ordered by a colouring of the graph of overlapping supports.

As for the adiabatic runtime, `log(N/ε)` is replaced by `1 + log(N/ε)`. The error is in the norm of
the state vector, up to a global phase; the error in trace distance is at most the same number. The
constants depend only on the lower bound `q₀` of the filters, the gap `δ`, the geometry of the
lattice and the bound `d` of the local dimensions. These readings of the source are recorded in
`docs/paper-gaps/gmc15_preparation_resources.tex`.

## Main results

* `CommutingFilters.exists_preparation_gateCount` — Eq. (1).
* `CommutingFilters.exists_preparation_depth` — Eqs. (1) and (2) by one circuit.
-/

@[expose] public section

open Matrix ManyBody QuantumCircuit
open scoped ComplexOrder Matrix.Norms.L2Operator

noncomputable section

namespace TNLean.PEPS.CommutingFilters

section Reindex

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {N : ℕ} {S : Fin N → Finset V} {T : E → Finset V}

/-- The filters in the order `σ`. -/
def reindex (Q : CommutingFilters X S) (σ : Equiv.Perm (Fin N)) :
    CommutingFilters X (S ∘ σ) where
  term i := Q.term (σ i)
  mem i := Q.mem (σ i)
  positive i := Q.positive (σ i)
  commute i j := Q.commute (σ i) (σ j)

variable {σ : Equiv.Perm (Fin N)}

private theorem product_reindex {Q : CommutingFilters X S} {Q' : CommutingFilters X (S ∘ σ)}
    (h : ∀ i, Q'.term i = Q.term (σ i)) (s : Finset (Fin N)) :
    Q'.product s = Q.product (s.map σ.toEmbedding) := by
  induction s using Finset.induction_on with
  | empty => simp [product, Finset.noncommProd_empty]
  | insert i s hi ih =>
    have hi' : σ i ∉ s.map σ.toEmbedding := by simpa using hi
    have h1 : Q'.product (insert i s) = Q'.term i * Q'.product s :=
      Finset.noncommProd_insert_of_notMem _ _ _ _ hi
    have h2 : Q.product (insert (σ i) (s.map σ.toEmbedding)) =
        Q.term (σ i) * Q.product (s.map σ.toEmbedding) :=
      Finset.noncommProd_insert_of_notMem _ _ _ _ hi'
    rw [h1, ih, h, Finset.map_insert]
    exact h2.symm

omit [Fintype V] in
private theorem touching_reindex (t : Finset V) :
    (touching (S ∘ σ) t).map σ.toEmbedding = touching S t := by
  ext i
  simp only [touching, Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.comp_apply, Equiv.apply_symm_apply]

omit [Fintype V] in
private theorem region_reindex (t : Finset V) : region (S ∘ σ) t = region S t := by
  rw [region, region, ← touching_reindex (S := S) (σ := σ) t, Finset.map_eq_image,
    Finset.image_biUnion]
  rfl

private theorem hamiltonian_reindex {Q : CommutingFilters X S} {Q' : CommutingFilters X (S ∘ σ)}
    (h : ∀ i, Q'.term i = Q.term (σ i)) (P : Interaction X T) :
    (Q'.parent P).hamiltonian = (Q.parent P).hamiltonian := by
  have h1 : ∀ t, Q'.dressing t = Q.dressing t := fun t ↦ by
    rw [dressing, dressing, product_reindex h, touching_reindex]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  change Q'.dressing (T e) * P.term e * Q'.dressing (T e) =
    Q.dressing (T e) * P.term e * Q.dressing (T e)
  rw [h1]

private theorem filteredState_reindex (Q : CommutingFilters X S)
    (Ω : EuclideanSpace ℂ (Config X)) :
    (Q.reindex σ).filteredState Ω = Q.filteredState Ω := by
  have h : (Q.reindex σ).product Finset.univ = Q.product Finset.univ := by
    rw [product_reindex (Q := Q) (fun _ ↦ rfl), Finset.map_univ_equiv]
  simp only [filteredState, h]

omit [Fintype V] in
private theorem BoundedGeometry.reindex {G : SimpleGraph V} {κ : ℕ}
    (h : BoundedGeometry G S T κ) : BoundedGeometry G (S ∘ σ) T κ where
  card_touching e := by
    rw [← Finset.card_map σ.toEmbedding, touching_reindex]; exact h.card_touching e
  card_touched n := by
    refine le_of_eq_of_le ?_ (h.card_touched (σ n))
    congr 1; ext e; simp [touching]
  card_region e := by rw [region_reindex]; exact h.card_region e
  card_site v := by simp only [region_reindex]; exact h.card_site v
  diam_region e := by rw [region_reindex]; exact h.diam_region e
  touching_nonempty e := by
    have h1 := h.touching_nonempty e
    rwa [← touching_reindex (S := S) (σ := σ), Finset.map_nonempty] at h1

private theorem PolynomialGeometry.reindex {G : SimpleGraph V} {κ D : ℕ}
    (h : PolynomialGeometry G S κ D) : PolynomialGeometry G (S ∘ σ) κ D where
  card_ball := h.card_ball
  card_support n := h.card_support (σ n)
  card_filters v := by
    refine le_of_eq_of_le ?_ (h.card_filters v)
    rw [← Finset.card_map σ.toEmbedding]
    congr 1; ext i
    simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.comp_apply, Equiv.apply_symm_apply]

omit [Fintype V] in
private theorem stageRegion_reindex (G : SimpleGraph V) (n : Fin N) (ρ : ℝ) :
    stageRegion G (S ∘ σ) T n ρ = stageRegion G S T (σ n) ρ := by
  simp only [stageRegion, region_reindex]
  rfl

/-- The parameters with the filters in `s` on and the others off. -/
def onFilters (s : Finset (Fin N)) : Fin N → unitInterval := fun m ↦ if m ∈ s then 1 else 0

private theorem isGapped_reindex {Q : CommutingFilters X S} {P : Interaction X T} {δ : ℝ}
    (h : ∀ s, IsGapped ((Q.interpolate (onFilters s)).parent P).hamiltonian 0 δ) (n : ℕ) :
    IsGapped (((Q.reindex σ).interpolate (prefixStage N n)).parent P).hamiltonian 0 δ := by
  rw [hamiltonian_reindex (Q := Q.interpolate
    (onFilters ((Finset.univ.filter fun m : Fin N ↦ (m : ℕ) < n).map σ.toEmbedding))) fun i ↦ ?_]
  · exact h _
  · change (Q.reindex σ).interpolateTerm i (prefixStage N n i) = Q.interpolateTerm (σ i) _
    have h1 : onFilters ((Finset.univ.filter fun m : Fin N ↦ (m : ℕ) < n).map σ.toEmbedding)
        (σ i) = prefixStage N n i := by
      simp [onFilters, prefixStage]
    rw [h1]
    rfl

/-- The graph of overlapping supports of the localized Hamiltonians. -/
def conflictGraph (G : SimpleGraph V) (S : Fin N → Finset V) (T : E → Finset V) (ρ : ℝ) :
    SimpleGraph (Fin N) where
  Adj m n := m ≠ n ∧ ¬ Disjoint (stageRegion G S T m ρ) (stageRegion G S T n ρ)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun h' ↦ h.2 h'.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- A polynomial number of colours suffices for the supports of the localized Hamiltonians. -/
theorem conflictGraph_colorable {G : SimpleGraph V} {κ D : ℕ} (hG : BoundedGeometry G S T κ)
    (hG' : PolynomialGeometry G S κ D) {ρ : ℝ} {r : ℕ} (hr : ρ ≤ r) :
    (conflictGraph G S T ρ).Colorable (κ * (κ * (2 * (r + κ) + 1) ^ D * κ) + 1) := by
  classical
  refine SimpleGraph.colorable_succ_of_forall_degree_le _ fun n ↦ ?_
  refine (Finset.card_le_card fun m hm ↦ ?_).trans (card_conflicts_le hG hG' n hr)
  rw [SimpleGraph.mem_neighborFinset] at hm
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.2⟩

end Reindex

/-- Polynomial growth in `1 + log(2N/ε)` is polynomial growth in `1 + log(N/ε)`. -/
private theorem exists_polylog_bound {f : ℝ → ℝ} (hf : HasPolynomialGrowth f) :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧ ∀ {N : ℕ}, 1 ≤ N → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      1 ≤ 1 + Real.log (N / (ε / 2)) ∧
      f (1 + Real.log (N / (ε / 2))) ≤ C * (1 + Real.log (N / ε)) ^ k := by
  obtain ⟨C, k, hC, h⟩ := hf.exists_pos
  refine ⟨C * 2 ^ k, k, by positivity, fun {N} hN {ε} hε hε1 ↦ ?_⟩
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : 0 ≤ Real.log (N / ε) := Real.log_nonneg ((one_le_div hε).mpr (hε1.trans hN'))
  have h2 : Real.log (N / (ε / 2)) = Real.log 2 + Real.log (N / ε) := by
    rw [← Real.log_mul two_ne_zero (by positivity)]; congr 1; field_simp
  have h3 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have h4 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h5 : 1 ≤ 1 + Real.log (N / (ε / 2)) := by rw [h2]; linarith
  refine ⟨h5, (h _ h5).trans ?_⟩
  rw [mul_assoc, ← mul_pow]
  gcongr
  rw [h2]; linarith

/-- **Gate count**, Eq. (1) of arXiv:1508.00570v2: `T = O(N polylog(N/ε))`. The constants `C`, `k`
depend only on the lower bound `q₀` of the filters, the gap `δ`, the geometry `κ`, `D` and the bound
`d` of the local dimensions. If the parent Hamiltonians of the first `n` filters have the gap `δ`
for all `n < N`, the state `∏ Q_λ Ω` of Eq. (3) is prepared from `Ω` within the error `ε` by at most
`C N (1 + log(N/ε))^k` two-site gates. -/
theorem exists_preparation_gateCount {q₀ δ : ℝ} (hq0 : 0 < q₀) (hq : q₀ ≤ 1) (hδ : 0 < δ)
    (κ D : ℕ) {d : ℕ} (hd : 1 ≤ d) : ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
      {X : V → Type} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
      {N : ℕ} {S : Fin N → Finset V} {T : E → Finset V} (_ : 1 ≤ N)
      (G : SimpleGraph V) (_ : BoundedGeometry G S T κ) (_ : PolynomialGeometry G S κ D)
      (_ : ∀ v, Fintype.card (X v) ≤ d) (Q : CommutingFilters X S) (_ : Q.IsBounded q₀)
      (P : Interaction X T) (_ : ∀ e, (P.term e).PosSemidef) (_ : ∀ e, ‖P.term e‖ ≤ 1)
      (Ω : EuclideanSpace ℂ (Config X)) (_ : ‖Ω‖ = 1)
      (_ : ∀ x : EuclideanSpace ℂ (Config X),
        (∀ e, P.term e *ᵥ x.ofLp = 0) ↔ x ∈ Submodule.span ℂ {Ω})
      (_ : ∀ n < N, IsGapped ((Q.interpolate (prefixStage N n)).parent P).hamiltonian 0 δ)
      (ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1),
      IsPreparedWithin Ω (Q.filteredState Ω) ε (C * N * (1 + Real.log (N / ε)) ^ k)
        (C * N * (1 + Real.log (N / ε)) ^ k) (C * N * (1 + Real.log (N / ε)) ^ k) := by
  obtain ⟨ρ, p, K, hρ, hp, hK, h⟩ := exists_circuit_of_coloring hq0 hq hδ κ D hd
  obtain ⟨C, k, hC, hb⟩ := exists_polylog_bound (hp.add hK)
  refine ⟨C, k, hC, ?_⟩
  intro V E _ _ _ X _ _ N S T hN G hG hG' hX Q hQ P hP hP1 Ω hΩ hker hgap ε hε hε1
  have h1 := h hN G hG hG' hX Q hQ P hP hP1 Ω hΩ hker hgap ε hε hε1 N (fun n ↦ n)
    (fun _ _ h ↦ h) (fun n ↦ n.isLt) (fun m n hmn h ↦ absurd (Fin.ext h) hmn)
  obtain ⟨-, hb⟩ := hb hN hε hε1
  have hp0 : (0 : ℝ) ≤ p (1 + Real.log (N / (ε / 2))) := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ K (1 + Real.log (N / (ε / 2))) := Nat.cast_nonneg _
  have e : C * N * (1 + Real.log (N / ε)) ^ k = N * (C * (1 + Real.log (N / ε)) ^ k) := by ring
  rw [e]
  refine h1.mono ?_ ?_ ?_ <;> gcongr <;> linarith

/-- **Gate count and depth**, Eqs. (1) and (2) of arXiv:1508.00570v2: `T = O(N polylog(N/ε))` and
`D = O(polylog(N/ε))` by one circuit. If the parent Hamiltonian of every subset of the filters has
the gap `δ`, the state `∏ Q_λ Ω` of Eq. (3) is prepared from `Ω` within the error `ε` in depth
`C (1 + log(N/ε))^k` with `C N (1 + log(N/ε))^k` two-site gates and as many ancilla qubits. -/
theorem exists_preparation_depth {q₀ δ : ℝ} (hq0 : 0 < q₀) (hq : q₀ ≤ 1) (hδ : 0 < δ)
    (κ D : ℕ) {d : ℕ} (hd : 1 ≤ d) : ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
      {X : V → Type} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
      {N : ℕ} {S : Fin N → Finset V} {T : E → Finset V} (_ : 1 ≤ N)
      (G : SimpleGraph V) (_ : BoundedGeometry G S T κ) (_ : PolynomialGeometry G S κ D)
      (_ : ∀ v, Fintype.card (X v) ≤ d) (Q : CommutingFilters X S) (_ : Q.IsBounded q₀)
      (P : Interaction X T) (_ : ∀ e, (P.term e).PosSemidef) (_ : ∀ e, ‖P.term e‖ ≤ 1)
      (Ω : EuclideanSpace ℂ (Config X)) (_ : ‖Ω‖ = 1)
      (_ : ∀ x : EuclideanSpace ℂ (Config X),
        (∀ e, P.term e *ᵥ x.ofLp = 0) ↔ x ∈ Submodule.span ℂ {Ω})
      (_ : ∀ s, IsGapped ((Q.interpolate (onFilters s)).parent P).hamiltonian 0 δ)
      (ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1),
      IsPreparedWithin Ω (Q.filteredState Ω) ε (C * N * (1 + Real.log (N / ε)) ^ k)
        (C * (1 + Real.log (N / ε)) ^ k) (C * N * (1 + Real.log (N / ε)) ^ k) := by
  obtain ⟨ρ, p, K, hρ, hp, hK, h⟩ := exists_circuit_of_coloring hq0 hq hδ κ D hd
  let c : ℝ → ℕ := fun ℓ ↦ κ * (κ * (2 * (⌈ρ ℓ⌉₊ + κ) + 1) ^ D * κ) + 1
  have hκ := HasPolynomialGrowth.const (Nat.cast_nonneg (α := ℝ) κ)
  have hc : HasPolynomialGrowth fun ℓ ↦ (c ℓ : ℝ) :=
    ((hκ.mul ((hκ.mul ((((HasPolynomialGrowth.const zero_le_two).mul (hρ.natCeil.add hκ)).add
      (.const zero_le_one)).pow D)).mul hκ)).add (.const zero_le_one)).mono
        (fun _ _ ↦ Nat.cast_nonneg _) fun ℓ _ ↦ by simp [c]
  obtain ⟨C, k, hC, hb⟩ := exists_polylog_bound ((hp.add hK).add (hc.mul hK))
  refine ⟨C, k, hC, ?_⟩
  intro V E _ _ _ X _ _ N S T hN G hG hG' hX Q hQ P hP hP1 Ω hΩ hker hgap ε hε hε1
  obtain ⟨-, hb⟩ := hb hN hε hε1
  set ℓ := 1 + Real.log (N / (ε / 2)) with hℓ
  obtain ⟨col⟩ := conflictGraph_colorable hG hG' (Nat.le_ceil (ρ ℓ))
  let col' : Fin N → Fin (c ℓ) := col
  let σ := Tuple.sort col'
  have h1 := h hN G hG.reindex hG'.reindex hX (Q.reindex σ)
    ⟨hQ.pos, fun i ↦ hQ.le_one (σ i), fun i ↦ hQ.ge (σ i)⟩ P hP hP1 Ω hΩ hker
    (fun n _ ↦ isGapped_reindex hgap n) ε hε hε1 (c ℓ) (fun n ↦ col' (σ n))
    (fun _ _ hmn ↦ Tuple.monotone_sort col' hmn) (fun n ↦ (col' (σ n)).isLt)
    (fun m n hmn hcol ↦ by
      rw [stageRegion_reindex, stageRegion_reindex]
      by_contra hd
      exact col.valid (v := σ m) (w := σ n) ⟨σ.injective.ne hmn, hd⟩ (Fin.ext hcol))
  rw [filteredState_reindex, ← hℓ] at h1
  replace hb : p ℓ + K ℓ + c ℓ * K ℓ ≤ C * (1 + Real.log (N / ε)) ^ k := hb
  have hp0 : (0 : ℝ) ≤ p ℓ := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ K ℓ := Nat.cast_nonneg _
  have hcK : (0 : ℝ) ≤ c ℓ * K ℓ := by positivity
  have e : C * N * (1 + Real.log (N / ε)) ^ k = N * (C * (1 + Real.log (N / ε)) ^ k) := by ring
  rw [e]
  refine h1.mono ?_ ?_ ?_
  · gcongr; linarith
  · linarith
  · gcongr; linarith

end TNLean.PEPS.CommutingFilters
