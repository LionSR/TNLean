/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Circuit.Protocol.LocalExpectation
public import TNLean.PEPS.ParentHamiltonian.Filtered.ReflectionPreparation

/-!
# Filters far from an observable

The setting is that of Ge, Molnár and Cirac, arXiv:1508.00570v2, Eqs. (3)–(6). The circuit for the
filter `n` acts near `n`, up to an error that decreases exponentially in the radius. It follows that
the filter `n` changes the expectation value of a local observable only by an amount that decreases
exponentially in the distance of `n` from the observable. Moreover, in a composed circuit whose
steps are ordered by a colouring, the backward light cone of an observable has a radius bounded by
the number of colours. Together these facts bound the error of a local expectation value
independently of the number of filters. These statements are not contained in the source.

## Main results

* `CommutingFilters.norm_expectation_stage_sub_le` — the influence of one filter.
* `CommutingFilters.norm_expectation_stepProduct_sub_le` — the error of a local expectation value in
  a composed circuit.
-/

@[expose] public section

open Matrix ManyBody QuantumCircuit
open scoped ComplexOrder Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace TNLean.PEPS.CommutingFilters

/-- The error of the expectation value of `O` for the change of one filter with `s` sweeps, divided
by `‖O‖`. -/
def influence (J : ℕ) (q₀ δ : ℝ) (κ s : ℕ) : ℝ := 2 * (J * (8 * sweepFactor q₀ δ κ ^ s))

theorem influence_nonneg (J : ℕ) (q₀ δ : ℝ) (κ s : ℕ) : 0 ≤ influence J q₀ δ κ s := by
  have := sweepFactor_nonneg q₀ δ κ
  unfold influence; positivity

section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  {X : V → Type} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {N : ℕ} {S : Fin N → Finset V} {T : E → Finset V}

/-- **The influence of a distant filter.** Let the parent Hamiltonian of the first `n` filters have
the gap `δ`, and let the observable `O` be supported outside the light cone of `s` sweeps around the
filter `n`. Switching on the filter `n` changes the expectation value of `O` by at most
`16 J θ^s ‖O‖`, where `J ≥ 3/q₀` and `θ < 1` is the contraction factor of a sweep. -/
theorem norm_expectation_stage_sub_le {Q : CommutingFilters X S} {q₀ : ℝ} (hQ : Q.IsBounded q₀)
    (hq : q₀ ≤ 1) {G : SimpleGraph V} {κ : ℕ} (hG : BoundedGeometry G S T κ)
    {P : Interaction X T} (hP : ∀ e, (P.term e).PosSemidef)
    (hP1 : ∀ e, ‖P.term e‖ ≤ 1) {Ω : EuclideanSpace ℂ (Config X)} (hΩ : Ω ≠ 0)
    (hker : ∀ x : EuclideanSpace ℂ (Config X),
      (∀ e, P.term e *ᵥ x.ofLp = 0) ↔ x ∈ Submodule.span ℂ {Ω}) {δ : ℝ} (hδ : 0 ≤ δ) (n : Fin N)
    (hgap : IsGapped ((Q.interpolate (prefixStage N n)).parent P).hamiltonian 0 δ)
    {J : ℕ} (hJ : 3 / q₀ ≤ J) (s : ℕ) {R : Finset V}
    (hR : Disjoint (stageRegion G S T n (sweepRadius κ s)) R)
    {O : Matrix (Config X) (Config X) ℂ} (hO : O ∈ supportedOperators X R) :
    ‖⟪(Q.interpolate (prefixStage N n)).filteredState Ω, toEuclideanCLM (𝕜 := ℂ) O
        ((Q.interpolate (prefixStage N n)).filteredState Ω)⟫_ℂ -
      ⟪(Q.interpolate (prefixStage N (n + 1))).filteredState Ω, toEuclideanCLM (𝕜 := ℂ) O
        ((Q.interpolate (prefixStage N (n + 1))).filteredState Ω)⟫_ℂ‖ ≤
      influence J q₀ δ κ s * ‖O‖ := by
  have hρ : (1 : ℝ) + 2 * κ * (s * (κ * κ + 1) : ℕ) = (sweepRadius κ s : ℕ) := by
    rw [sweepRadius]; push_cast; ring
  set d := (∑ v, Fintype.card (X v)) + 1
  set M := s * (localTerms G S T n (1 + 2 * κ * (s * (κ * κ + 1) : ℕ))).card
  obtain ⟨U, hU, μ, hμ, h⟩ := exists_stage_reflection_circuit hQ hq hG (d := d)
    (Nat.le_add_left 1 _) (fun v ↦ (Finset.single_le_sum (f := fun v ↦ Fintype.card (X v))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)).trans (Nat.le_succ _))
    hP hP1 hΩ hker hδ n hgap hJ s (M := M) (k := M + 1) Nat.lt_two_pow_self.le (Nat.le_succ _)
  rw [hρ] at hU
  let A := Fin N × (Fin (M + 1) ⊕ Fin M)
  set x := (Q.interpolate (prefixStage N n)).filteredState Ω
  set y := (Q.interpolate (prefixStage N (n + 1))).filteredState Ω
  have hx : ‖x‖ = 1 := filteredState_norm _ hΩ
  have hy : ‖y‖ = 1 := filteredState_norm _ hΩ
  have hO' := withIdentity_mem_supportedOperators (A := A) hO
  have h1 : Uᴴ * withIdentity A O * U = withIdentity A O :=
    conjTranspose_mul_mul_eq_self hU.mem_unitaryGroup hU.mem_supportedOperators hO' (by
      refine Finset.disjoint_left.mpr fun s h1 h2 ↦ ?_
      rcases s with v | a
      · exact Finset.disjoint_left.mp hR (Finset.inl_mem_disjSum.mp h1)
          (Finset.inl_mem_disjSum.mp h2)
      · simp at h2)
  have h2 := norm_expectation_sub_le (withIdentity A O)
    (x := toEuclideanCLM (𝕜 := ℂ) U (addZeros X A x)) (y := μ • addZeros X A y)
    (by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [LinearIsometry.norm_map, hx, mul_one, l2_opNorm_toEuclideanCLM]
      cases isEmpty_or_nonempty (Config (WithQubits X A))
      · rw [Subsingleton.elim U 0, norm_zero]; exact zero_le_one
      · exact (CStarRing.norm_of_mem_unitary hU.mem_unitaryGroup).le)
    (by rw [norm_smul, hμ, LinearIsometry.norm_map, hy, one_mul])
  rw [expectation_apply_unitary, h1, expectation_smul _ hμ, withIdentity_addZeros,
    withIdentity_addZeros, LinearIsometry.inner_map_map, LinearIsometry.inner_map_map] at h2
  refine h2.trans ?_
  have hθ := sweepFactor_nonneg q₀ δ κ
  calc 2 * ‖withIdentity A O‖ * _ ≤ 2 * ‖O‖ * (J * (8 * sweepFactor q₀ δ κ ^ s)) := by
        gcongr
        exact norm_withIdentity_le O
    _ = _ := by rw [influence]; ring

end

/-! ### The backward light cone of a coloured sequence of steps -/

section LightCone

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {N : ℕ}

/-- The sites at distance at most `r` from `R`. -/
def neighbourhood (G : SimpleGraph V) (R : Finset V) (r : ℕ) : Finset V := by
  classical exact R.biUnion fun v ↦ ball G v r

theorem mem_neighbourhood {R : Finset V} {r : ℕ} {v : V} :
    v ∈ neighbourhood G R r ↔ ∃ w ∈ R, G.edist w v ≤ r := by
  simp [neighbourhood, ball]

theorem neighbourhood_mono (R : Finset V) {r r' : ℕ} (h : r ≤ r') :
    neighbourhood G R r ⊆ neighbourhood G R r' := fun v hv ↦ by
  obtain ⟨w, hw, h1⟩ := mem_neighbourhood.mp hv
  exact mem_neighbourhood.mpr ⟨w, hw, h1.trans (by exact_mod_cast h)⟩

theorem subset_neighbourhood (R : Finset V) (r : ℕ) : R ⊆ neighbourhood G R r := fun v hv ↦
  mem_neighbourhood.mpr ⟨v, hv, by rw [SimpleGraph.edist_self]; exact zero_le⟩

/-- The part of the light cone in the colour class `j`, with `i` classes after it: the sites near
`R` and the regions of this class that meet them, from the step `k` on. -/
private def partialCone (G : SimpleGraph V) (R : Finset V) (a : ℕ) (Y : Fin N → Finset V)
    (col : Fin N → ℕ) (i j k : ℕ) : Finset V :=
  neighbourhood G R (i * a) ∪ (Finset.univ.filter fun m : Fin N ↦
    k ≤ m ∧ col m = j ∧ ¬ Disjoint (Y m) (neighbourhood G R (i * a))).biUnion Y

private theorem partialCone_subset {R : Finset V} {a : ℕ} {Y : Fin N → Finset V}
    (hY : ∀ m, ∀ x ∈ Y m, ∀ y ∈ Y m, G.edist x y ≤ a) (col : Fin N → ℕ) (i j k : ℕ) :
    partialCone G R a Y col i j k ⊆ neighbourhood G R ((i + 1) * a) := by
  refine Finset.union_subset (neighbourhood_mono R (Nat.mul_le_mul_right _ (Nat.le_succ i)))
    (Finset.biUnion_subset.mpr fun m hm v hv ↦ ?_)
  obtain ⟨w, hw, hw'⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hm).2.2.2
  obtain ⟨u, hu, h1⟩ := mem_neighbourhood.mp hw'
  refine mem_neighbourhood.mpr ⟨u, hu, (G.edist_triangle (v := w)).trans ?_⟩
  rw [add_mul, one_mul, Nat.cast_add]
  exact add_le_add h1 (hY m w hw v hv)

/-- One step of the light cone. -/
private theorem step_subset_partialCone {R : Finset V} {a χ : ℕ} {Y : Fin N → Finset V}
    (hY : ∀ m, ∀ x ∈ Y m, ∀ y ∈ Y m, G.edist x y ≤ a) {col : Fin N → ℕ} (hcol : Monotone col)
    (hcolχ : ∀ n, col n < χ) (hdisj : ∀ m n, m ≠ n → col m = col n → Disjoint (Y m) (Y n))
    (k : Fin N) {C : Finset V} (hC : ∀ j < χ, (∀ m : Fin N, (k : ℕ) + 1 ≤ m → j ≤ col m) →
      C ⊆ partialCone G R a Y col (χ - 1 - j) j (k + 1)) (hk : ¬ Disjoint (Y k) C) :
    ∀ j < χ, (∀ m : Fin N, (k : ℕ) ≤ m → j ≤ col m) →
      C ∪ Y k ⊆ partialCone G R a Y col (χ - 1 - j) j k := by
  have hself : Y k ⊆ partialCone G R a Y col (χ - 1 - col k) (col k) k := by
    refine (Finset.subset_biUnion_of_mem Y
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, rfl, ?_⟩)).trans
        Finset.subset_union_right
    obtain ⟨v, hv, hv'⟩ := Finset.not_disjoint_iff.mp hk
    have h1 := hC (col k) (hcolχ k) (fun m hm ↦ hcol (Fin.le_def.mpr (Nat.le_of_succ_le hm))) hv'
    rcases Finset.mem_union.mp h1 with h1 | h1
    · exact Finset.not_disjoint_iff.mpr ⟨v, hv, h1⟩
    · obtain ⟨m, hm, hvm⟩ := Finset.mem_biUnion.mp h1
      obtain ⟨-, hkm, hc, -⟩ := Finset.mem_filter.mp hm
      exact absurd hvm (Finset.disjoint_left.mp (hdisj k m (fun h ↦ by
        rw [← h] at hkm; exact absurd hkm (Nat.not_succ_le_self _)) hc.symm) hv)
  intro j hj hjm
  refine Finset.union_subset ((hC j hj fun m hm ↦ hjm m (Nat.le_of_succ_le hm)).trans
    (Finset.union_subset_union_right (Finset.biUnion_subset_biUnion_of_subset_left _
      fun m hm ↦ ?_))) ?_
  · obtain ⟨h0, h1, h2⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_filter.mpr ⟨h0, Nat.le_of_succ_le h1, h2⟩
  · rcases (hjm k le_rfl).eq_or_lt with h | h
    · rw [h]; exact hself
    · refine (hself.trans (partialCone_subset hY col _ _ _)).trans
        ((neighbourhood_mono R (Nat.mul_le_mul_right _ ?_)).trans Finset.subset_union_left)
      have := hcolχ k
      omega

end LightCone

section Steps

variable {V : Type} [Fintype V] [DecidableEq V] {X : V → Type} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {G : SimpleGraph V} {N : ℕ} {B : Type} [Fintype B] [DecidableEq B]

/-- **Local expectation values after a coloured sequence of steps.** The steps `U_0, U_1, …` take
`ψ_n` to `ψ_{n+1}` up to phases. They act on regions `Y n` of diameter at most `a` and on separate
qubits, and steps of the same colour have disjoint regions. The error of the expectation value of an
observable on `R` in the final state is at most the sum of the terms `t n ‖O‖`, where `t n` bounds
either twice the error of the step `n`, or, if the region `Y n` does not meet the neighbourhood of
`R` of radius `χ a`, the influence of the step on every observable in this neighbourhood. -/
theorem norm_expectation_stepProduct_sub_le {a χ : ℕ} {Y : Fin N → Finset V}
    (hY : ∀ m, ∀ x ∈ Y m, ∀ y ∈ Y m, G.edist x y ≤ a) {col : Fin N → ℕ} (hcol : Monotone col)
    (hcolχ : ∀ n, col n < χ) (hdisj : ∀ m n, m ≠ n → col m = col n → Disjoint (Y m) (Y n))
    {U : Fin N → Matrix (Config (WithQubits X (Fin N × B))) (Config (WithQubits X (Fin N × B))) ℂ}
    (hU : ∀ n, U n ∈ unitaryGroup _ ℂ)
    (hUY : ∀ n, U n ∈ supportedOperators (WithQubits X (Fin N × B))
      ((Y n).disjSum ({n} ×ˢ Finset.univ)))
    {ψ : ℕ → EuclideanSpace ℂ (Config X)} (hψ : ∀ n, ‖ψ n‖ = 1) {R : Finset V} {t : Fin N → ℝ}
    (ht0 : ∀ n, 0 ≤ t n) (ht : ∀ n, (∃ μ : ℂ, ‖μ‖ = 1 ∧
        2 * ‖toEuclideanCLM (𝕜 := ℂ) (U n) (addZeros X _ (ψ n)) -
          μ • addZeros X _ (ψ (n + 1))‖ ≤ t n) ∨
      (Disjoint (Y n) (neighbourhood G R (χ * a)) ∧
        ∀ O ∈ supportedOperators X (neighbourhood G R (χ * a)),
          ‖⟪ψ n, toEuclideanCLM (𝕜 := ℂ) O (ψ n)⟫_ℂ -
            ⟪ψ (n + 1), toEuclideanCLM (𝕜 := ℂ) O (ψ (n + 1))⟫_ℂ‖ ≤ t n * ‖O‖))
    {O : Matrix (Config X) (Config X) ℂ} (hO : O ∈ supportedOperators X R) :
    ‖⟪toEuclideanCLM (𝕜 := ℂ) (stepProduct U N) (addZeros X _ (ψ 0)),
        toEuclideanCLM (𝕜 := ℂ) (withIdentity (Fin N × B) O)
          (toEuclideanCLM (𝕜 := ℂ) (stepProduct U N) (addZeros X _ (ψ 0)))⟫_ℂ -
      ⟪ψ N, toEuclideanCLM (𝕜 := ℂ) O (ψ N)⟫_ℂ‖ ≤ (∑ n, t n) * ‖O‖ := by
  let A := Fin N × B
  set O₀ := withIdentity A O
  let z : ℕ → EuclideanSpace ℂ (Config (WithQubits X A)) := fun n ↦ addZeros X A (ψ n)
  have hz : ∀ n, ‖z n‖ = 1 := fun n ↦ (LinearIsometry.norm_map _ _).trans (hψ n)
  have hUn : ∀ n x, ‖toEuclideanCLM (𝕜 := ℂ) (U n) x‖ ≤ ‖x‖ := fun n x ↦ by
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
    rw [l2_opNorm_toEuclideanCLM]
    cases isEmpty_or_nonempty (Config (WithQubits X A))
    · rw [Subsingleton.elim (U n) 0, norm_zero]; exact zero_le_one
    · exact (CStarRing.norm_of_mem_unitary (hU n)).le
  -- the observable before the step `k`
  have key : ∀ i ≤ N, ∃ (C : Finset V) (O' : Matrix (Config (WithQubits X A))
      (Config (WithQubits X A)) ℂ),
      (∀ j < χ, (∀ m : Fin N, N - i ≤ (m : ℕ) → j ≤ col m) →
        C ⊆ partialCone G R a Y col (χ - 1 - j) j (N - i)) ∧
      (C ⊆ neighbourhood G R (χ * a)) ∧
      O' ∈ supportedOperators (WithQubits X A) (C.disjSum
        (Finset.univ.filter fun b : A ↦ N - i ≤ (b.1 : ℕ))) ∧ ‖O'‖ ≤ ‖O‖ ∧
      (∀ x, ⟪toEuclideanCLM (𝕜 := ℂ) (stepProduct U N) x, toEuclideanCLM (𝕜 := ℂ) O₀
        (toEuclideanCLM (𝕜 := ℂ) (stepProduct U N) x)⟫_ℂ =
          ⟪toEuclideanCLM (𝕜 := ℂ) (stepProduct U (N - i)) x, toEuclideanCLM (𝕜 := ℂ) O'
            (toEuclideanCLM (𝕜 := ℂ) (stepProduct U (N - i)) x)⟫_ℂ) ∧
      ‖⟪z (N - i), toEuclideanCLM (𝕜 := ℂ) O' (z (N - i))⟫_ℂ -
        ⟪ψ N, toEuclideanCLM (𝕜 := ℂ) O (ψ N)⟫_ℂ‖ ≤
          (∑ n ∈ Finset.univ.filter fun n : Fin N ↦ N - i ≤ (n : ℕ), t n) * ‖O‖ := by
    intro i
    induction i with
    | zero =>
      refine fun _ ↦ ⟨R, O₀, fun j _ _ ↦
        (subset_neighbourhood R _).trans Finset.subset_union_left, subset_neighbourhood R _,
        supportedOperators_mono (Finset.disjSum_mono subset_rfl (Finset.empty_subset _))
          (withIdentity_mem_supportedOperators hO), norm_withIdentity_le O, fun x ↦ rfl, ?_⟩
      have h1 : (Finset.univ.filter fun n : Fin N ↦ N - 0 ≤ (n : ℕ)) = ∅ :=
        Finset.filter_false_of_mem fun n _ ↦ by have := n.isLt; omega
      rw [h1, Finset.sum_empty, zero_mul, Nat.sub_zero]
      simp only [z, O₀, withIdentity_addZeros, LinearIsometry.inner_map_map, sub_self, norm_zero,
        le_refl]
    | succ i ih =>
      intro hi
      obtain ⟨C, O', hC, hCn, hO', hOn, hx, herr⟩ := ih (Nat.le_of_succ_le hi)
      have hk : N - (i + 1) < N := by omega
      have hk1 : N - i = N - (i + 1) + 1 := by omega
      set k := N - (i + 1) with hkdef
      rw [hk1] at hC hO' hx herr
      let n : Fin N := ⟨k, hk⟩
      have hanc : (Finset.univ.filter fun b : A ↦ k + 1 ≤ (b.1 : ℕ)) ∪ {n} ×ˢ Finset.univ ⊆
          Finset.univ.filter fun b : A ↦ k ≤ (b.1 : ℕ) := by
        intro b hb
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases Finset.mem_union.mp hb with h | h
        · exact Nat.le_of_succ_le (Finset.mem_filter.mp h).2
        · rw [Finset.mem_singleton.mp (Finset.mem_product.mp h).1]
      have hsum : ∑ m ∈ Finset.univ.filter fun m : Fin N ↦ k ≤ (m : ℕ), t m =
          t n + ∑ m ∈ Finset.univ.filter fun m : Fin N ↦ k + 1 ≤ (m : ℕ), t m := by
        rw [← Finset.sum_insert (by simp [n])]
        refine Finset.sum_congr (Finset.ext fun m ↦ ?_) fun _ _ ↦ rfl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, n, Fin.ext_iff]
        omega
      have hstep : ∀ x, ⟪toEuclideanCLM (𝕜 := ℂ) (stepProduct U (k + 1)) x,
          toEuclideanCLM (𝕜 := ℂ) O' (toEuclideanCLM (𝕜 := ℂ) (stepProduct U (k + 1)) x)⟫_ℂ =
          ⟪toEuclideanCLM (𝕜 := ℂ) (stepProduct U k) x, toEuclideanCLM (𝕜 := ℂ)
            ((U n)ᴴ * O' * U n) (toEuclideanCLM (𝕜 := ℂ) (stepProduct U k) x)⟫_ℂ := fun x ↦ by
        rw [stepProduct_succ U hk, map_mul]
        exact expectation_apply_unitary O' (U n) _
      have hbound : ‖⟪z k, toEuclideanCLM (𝕜 := ℂ) ((U n)ᴴ * O' * U n) (z k)⟫_ℂ -
          ⟪z (k + 1), toEuclideanCLM (𝕜 := ℂ) O' (z (k + 1))⟫_ℂ‖ ≤ t n * ‖O‖ := by
        rcases ht n with ⟨μ, hμ, h1⟩ | ⟨hd, h1⟩
        · rw [← expectation_apply_unitary, ← expectation_smul O' hμ (z (k + 1))]
          refine (norm_expectation_sub_le O' ((hUn n _).trans (hz k).le)
            (by rw [norm_smul, hμ, hz, one_mul])).trans ?_
          calc _ = ‖O'‖ * (2 * ‖toEuclideanCLM (𝕜 := ℂ) (U n) (z k) - μ • z (k + 1)‖) := by ring
            _ ≤ ‖O‖ * t n := mul_le_mul hOn h1 (by positivity) (norm_nonneg _)
            _ = _ := mul_comm _ _
        · rw [conjTranspose_mul_mul_eq_self (hU n) (hUY n) hO' (by
            refine Finset.disjoint_left.mpr fun s h1 h2 ↦ ?_
            rcases s with v | b
            · exact Finset.disjoint_left.mp hd (Finset.inl_mem_disjSum.mp h1)
                (hCn (Finset.inl_mem_disjSum.mp h2))
            · have h3 := Finset.mem_singleton.mp
                (Finset.mem_product.mp (Finset.inr_mem_disjSum.mp h1)).1
              have h4 := (Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp h2)).2
              rw [h3] at h4
              exact absurd h4 (Nat.not_succ_le_self k))]
          obtain ⟨O'', hO'', hn, hin⟩ := exists_zeroExpectation hO'
          rw [hin, hin]
          exact (h1 O'' (supportedOperators_mono hCn hO'')).trans
            (mul_le_mul_of_nonneg_left (hn.trans hOn) (ht0 n))
      have herr' : ‖⟪z k, toEuclideanCLM (𝕜 := ℂ) ((U n)ᴴ * O' * U n) (z k)⟫_ℂ -
          ⟪ψ N, toEuclideanCLM (𝕜 := ℂ) O (ψ N)⟫_ℂ‖ ≤
          (∑ m ∈ Finset.univ.filter fun m : Fin N ↦ k ≤ (m : ℕ), t m) * ‖O‖ := by
        rw [hsum, add_mul]
        exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hbound herr)
      have hsupp := conjTranspose_mul_mul_mem_union (hUY n) hO'
      by_cases hdC : Disjoint (Y n) C
      · refine ⟨C, (U n)ᴴ * O' * U n, fun j hj hjm ↦ ?_, hCn, ?_,
          (norm_conjTranspose_mul_mul_le (hU n) O').trans hOn,
          fun x ↦ (hx x).trans (hstep x), herr'⟩
        · refine (hC j hj fun m hm ↦ hjm m (Nat.le_of_succ_le hm)).trans
            (Finset.union_subset_union_right (Finset.biUnion_subset_biUnion_of_subset_left _
              fun m hm ↦ ?_))
          obtain ⟨h0, h1, h2⟩ := Finset.mem_filter.mp hm
          exact Finset.mem_filter.mpr ⟨h0, Nat.le_of_succ_le h1, h2⟩
        · rw [conjTranspose_mul_mul_eq_self (hU n) (hUY n) hO' (by
            refine Finset.disjoint_left.mpr fun s h1 h2 ↦ ?_
            rcases s with v | b
            · exact Finset.disjoint_left.mp hdC (Finset.inl_mem_disjSum.mp h1)
                (Finset.inl_mem_disjSum.mp h2)
            · have h3 := Finset.mem_singleton.mp
                (Finset.mem_product.mp (Finset.inr_mem_disjSum.mp h1)).1
              have h4 := (Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp h2)).2
              rw [h3] at h4
              exact absurd h4 (Nat.not_succ_le_self k))]
          exact supportedOperators_mono (Finset.disjSum_mono subset_rfl
            (Finset.subset_union_left.trans hanc)) hO'
      · have hcone := step_subset_partialCone hY hcol hcolχ hdisj n hC hdC
        refine ⟨C ∪ Y n, (U n)ᴴ * O' * U n, hcone, ?_, supportedOperators_mono ?_ hsupp,
          (norm_conjTranspose_mul_mul_le (hU n) O').trans hOn,
          fun x ↦ (hx x).trans (hstep x), herr'⟩
        · have hχ : 0 < χ := (Nat.zero_le _).trans_lt (hcolχ n)
          refine (hcone 0 hχ fun _ _ ↦ Nat.zero_le _).trans
            ((partialCone_subset hY col _ _ _).trans (neighbourhood_mono R (le_of_eq ?_)))
          congr 1; omega
        · refine Finset.union_subset (Finset.disjSum_mono Finset.subset_union_right
            (Finset.subset_union_right.trans hanc)) (Finset.disjSum_mono Finset.subset_union_left
            (Finset.subset_union_left.trans hanc))
  obtain ⟨C, O', -, -, -, -, hx, herr⟩ := key N le_rfl
  rw [hx]
  simpa [stepProduct, z] using herr

end Steps

end TNLean.PEPS.CommutingFilters
