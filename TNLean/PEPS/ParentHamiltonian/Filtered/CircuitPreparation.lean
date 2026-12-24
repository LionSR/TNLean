/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Filtered.StageCircuit

/-!
# Preparation of filtered states by circuits: the steps in the order of a colouring

Ge, Molnár and Cirac, [arXiv:1508.00570v2](https://arxiv.org/pdf/1508.00570), main text. The
circuits of the `N` steps of the adiabatic preparation are composed. If the filters are ordered by
a colouring for which steps of the same colour have disjoint supports, all steps of one colour are
applied in parallel: "the evolution of consecutive `G_n`s can be parallelised if their support is
disjoint".

## Main results

* `CommutingFilters.IsPreparedWithin` — preparation by a circuit with ancilla qubits, with bounds
  on the number of ancillas, the depth, the number of gates and the error.
* `CommutingFilters.exists_circuit_of_coloring` — the composed circuit.
-/

@[expose] public section

open Matrix ManyBody Gevrey Adiabatic QuantumCircuit
open Set (Icc)
open scoped ComplexOrder Matrix.Norms.L2Operator

noncomputable section

namespace TNLean.PEPS.CommutingFilters

/-- A circuit of one- and two-site unitaries on arbitrary pairs of sites, with at most `a` ancilla
qubits, depth at most `T` and at most `K` two-site gates, takes `φ₀ ⊗ |0 ⋯ 0⟩` to
`e^{iθ} φ ⊗ |0 ⋯ 0⟩` up to an error `ε` in norm. One-site unitaries are not counted; they can be
absorbed into the two-site gates. -/
def IsPreparedWithin {V : Type} [Fintype V] [DecidableEq V] {X : V → Type} [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] (φ₀ φ : EuclideanSpace ℂ (Config X)) (ε a T K : ℝ) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (T' K' : ℕ)
    (U : Matrix (Config (WithQubits X A)) (Config (WithQubits X A)) ℂ),
    (Fintype.card A : ℝ) ≤ a ∧ (T' : ℝ) ≤ T ∧ (K' : ℝ) ≤ K ∧
    IsUnitaryCircuitWithin (Geometry.sitesAndPairs (V ⊕ A) 1 1) Finset.univ T' K' U ∧
    ∃ θ : ℝ, ‖toEuclideanCLM (𝕜 := ℂ) U (addZeros X A φ₀) -
      Complex.exp (θ * Complex.I) • addZeros X A φ‖ ≤ ε

theorem IsPreparedWithin.mono {V : Type} [Fintype V] [DecidableEq V] {X : V → Type}
    [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {φ₀ φ : EuclideanSpace ℂ (Config X)}
    {ε a T K a' T' K' : ℝ} (h : IsPreparedWithin φ₀ φ ε a T K) (ha : a ≤ a') (hT : T ≤ T')
    (hK : K ≤ K') : IsPreparedWithin φ₀ φ ε a' T' K' :=
  let ⟨A, i₁, i₂, t, k, U, h1, h2, h3, h4⟩ := h
  ⟨A, i₁, i₂, t, k, U, h1.trans ha, h2.trans hT, h3.trans hK, h4⟩

/-- The product `U_{k-1} ⋯ U_1 U_0` of the first `k` steps. -/
def stepProduct {N : ℕ} {R : Type*} [Monoid R] (U : Fin N → R) (k : ℕ) : R :=
  ((List.range k).reverse.map fun n ↦ if h : n < N then U ⟨n, h⟩ else 1).prod

theorem stepProduct_succ {N : ℕ} {R : Type*} [Monoid R] (U : Fin N → R) {k : ℕ}
    (hk : k < N) : stepProduct U (k + 1) = U ⟨k, hk⟩ * stepProduct U k := by
  simp only [stepProduct, List.range_succ, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.map_cons, List.prod_cons, hk, dite_true]

/-- The errors of unitary steps add up. -/
theorem norm_stepProduct_sub_le {n : Type*} [Fintype n] [DecidableEq n] {N : ℕ}
    (U : Fin N → Matrix n n ℂ) (hU : ∀ k, U k ∈ unitaryGroup n ℂ) (y : ℕ → EuclideanSpace ℂ n)
    {η : ℝ} (hy : ∀ k : Fin N, ‖toEuclideanCLM (𝕜 := ℂ) (U k) (y k) - y (k + 1)‖ ≤ η) :
    ∀ k ≤ N, ‖toEuclideanCLM (𝕜 := ℂ) (stepProduct U k) (y 0) - y k‖ ≤ k * η := by
  intro k hk
  induction k with
  | zero => simp [stepProduct]
  | succ k ih =>
    have hk' : k < N := hk
    have hUn : ∀ z, ‖toEuclideanCLM (𝕜 := ℂ) (U ⟨k, hk'⟩) z‖ ≤ ‖z‖ := fun z ↦ by
      refine (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) ?_)
      rw [l2_opNorm_toEuclideanCLM]
      cases isEmpty_or_nonempty n
      · rw [Subsingleton.elim (U ⟨k, hk'⟩) 0, norm_zero]; exact zero_le_one
      · exact (CStarRing.norm_of_mem_unitary (hU ⟨k, hk'⟩)).le
    have e : toEuclideanCLM (𝕜 := ℂ) (stepProduct U (k + 1)) (y 0) - y (k + 1) =
        toEuclideanCLM (𝕜 := ℂ) (U ⟨k, hk'⟩)
          (toEuclideanCLM (𝕜 := ℂ) (stepProduct U k) (y 0) - y k) +
        (toEuclideanCLM (𝕜 := ℂ) (U ⟨k, hk'⟩) (y k) - y (k + 1)) := by
      rw [stepProduct_succ U hk', map_mul, map_sub]
      change toEuclideanCLM (𝕜 := ℂ) (U ⟨k, hk'⟩) (toEuclideanCLM (𝕜 := ℂ) (stepProduct U k) _) -
        _ = _
      abel
    rw [e]
    refine (norm_add_le _ _).trans
      ((add_le_add ((hUn _).trans (ih hk'.le)) (hy ⟨k, hk'⟩)).trans (le_of_eq ?_))
    push_cast; ring

/-- Steps in the order of a colouring compose to a circuit whose depth is the number of colours
times the depth of a step. The numbers of gates are added. -/
theorem isUnitaryCircuitWithin_stepProduct {S : Type} [Fintype S] [DecidableEq S]
    {Y : S → Type} [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)] {N T χ : ℕ}
    (U : Fin N → Matrix (Config Y) (Config Y) ℂ) (R : Fin N → Finset S) (K col : Fin N → ℕ)
    (hU : ∀ n, IsUnitaryCircuitWithin (X := Y) (Geometry.sitesAndPairs S 1 1) (R n) T (K n) (U n))
    (hcol : Monotone col) (hcolχ : ∀ n, col n < χ)
    (hdisj : ∀ m n, m ≠ n → col m = col n → Disjoint (R m) (R n)) :
    IsUnitaryCircuitWithin (X := Y) (Geometry.sitesAndPairs S 1 1) Finset.univ (χ * T) (∑ n, K n)
      (stepProduct U N) := by
  let R' : ℕ → Finset S := fun n ↦ if h : n < N then R ⟨n, h⟩ else ∅
  let col' : ℕ → ℕ := fun n ↦ if h : n < N then col ⟨n, h⟩ else 0
  have hmem : ∀ n ∈ (List.range N).reverse, n < N := fun n hn ↦ by simpa using hn
  have h1 := IsUnitaryCircuitWithin.list_prod_of_coloring
    (Γ := Geometry.sitesAndPairs S 1 1) (X := Y) (T := T)
    (by rintro (a | a)
        exacts [Finset.singleton_nonempty _, ⟨a.val.1, by simp⟩])
    R' (fun n ↦ if h : n < N then U ⟨n, h⟩ else 1)
    (fun n ↦ if h : n < N then K ⟨n, h⟩ else 0) col' (fun _ ↦ Finset.subset_univ _) χ
    (List.range N).reverse
    (List.pairwise_reverse.mpr ((List.pairwise_lt_range (n := N)).imp_of_mem
      fun {m n} hm hn hmn ↦ by
        have hm' : m < N := by simpa using hm
        have hn' : n < N := by simpa using hn
        simp only [col', hm', hn', dite_true]
        exact hcol (Fin.mk_le_mk.mpr hmn.le)))
    (fun n hn ↦ by
      simp only [col', hmem n hn, dite_true]
      exact hcolχ _)
    (List.pairwise_reverse.mpr ((List.pairwise_lt_range (n := N)).imp_of_mem
      fun {m n} hm hn hmn h ↦ by
        have hm' : m < N := by simpa using hm
        have hn' : n < N := by simpa using hn
        simp only [col', hm', hn', dite_true] at h
        simp only [R', hm', hn', dite_true]
        exact hdisj _ _ (by simpa [Fin.ext_iff] using hmn.ne') h))
    (fun n hn ↦ by
      simp only [R', hmem n hn, dite_true]
      exact hU _)
  have h2 : ((List.range N).reverse.map fun n ↦ if h : n < N then K ⟨n, h⟩ else 0).sum =
      ∑ n, K n := by
    rw [List.map_reverse, List.sum_reverse]
    refine (Finset.sum_range (n := N) fun n ↦ if h : n < N then K ⟨n, h⟩ else 0).trans ?_
    exact Finset.sum_congr rfl fun n _ ↦ dite_eq_left n.isLt
  rwa [h2] at h1

/-- The exact evolutions with the localized Hamiltonians, one after the other. -/
private theorem exists_localized_evolutions {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {X : V → Type} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {N : ℕ} {S : Fin N → Finset V}
    {T : E → Finset V} (Q : CommutingFilters X S) (P : Interaction X T)
    (hP : ∀ e, (P.term e).PosSemidef) (G : SimpleGraph V) {α ρ τ : ℝ} (hρ : 0 < ρ)
    (hc : ∀ n : Fin N, ContinuousOn
      (fun s ↦ toEuclideanCLM (𝕜 := ℂ) (Q.stagePath P α n s).hamiltonian) (Icc 0 1))
    (Ω : EuclideanSpace ℂ (Config X)) :
    ∃ ψ : ℕ → ℝ → EuclideanSpace ℂ (Config X), ψ 0 0 = Ω ∧ (∀ n < N, ψ (n + 1) 0 = ψ n 1) ∧
      (∀ n : Fin N, ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (ψ n) (-Complex.I • (τ : ℂ) •
        toEuclideanCLM (𝕜 := ℂ) (Q.localizedHamiltonian P G α ρ n s) (ψ n s)) (Icc 0 1) s) ∧
      ∀ n ≤ N, ‖ψ n 0‖ = ‖Ω‖ := by
  let H : Fin N → ℝ → EuclideanSpace ℂ (Config X) →L[ℂ] EuclideanSpace ℂ (Config X) := fun n s ↦
    (τ : ℂ) • toEuclideanCLM (𝕜 := ℂ) (Q.localizedHamiltonian P G α ρ n s)
  have hHc : ∀ n, ContinuousOn (H n) (Icc 0 1) := by
    intro n
    classical
    refine ContinuousOn.fun_const_smul ?_ (τ : ℂ)
    simp only [Q.localizedHamiltonian_eq P hρ, map_add, map_sub]
    exact continuousOn_const.add ((hc n).sub continuousOn_const)
  have hHs : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, (H n s : EuclideanSpace ℂ (Config X) →ₗ[ℂ]
      EuclideanSpace ℂ (Config X)).IsSymmetric := fun n s _ ↦ by
    have h1 : (Q.localizedHamiltonian P G α ρ n s).IsHermitian :=
      (isSelfAdjoint_sum _ fun e _ ↦
        ((parent_positive _ P hP e).isHermitian).isSelfAdjoint).isHermitian
    have h2 : ((τ : ℂ) • Q.localizedHamiltonian P G α ρ n s).IsHermitian := by
      rw [IsHermitian, conjTranspose_smul, h1.eq, Complex.star_def, Complex.conj_ofReal]
    have h3 := isSymmetric_toEuclideanLin_iff.mpr h2
    have h4 : H n s = toEuclideanCLM (𝕜 := ℂ) ((τ : ℂ) • Q.localizedHamiltonian P G α ρ n s) :=
      (map_smul _ _ _).symm
    rw [h4]
    exact h3
  have hsol : ∀ (n : Fin N) (y : EuclideanSpace ℂ (Config X)), ∃ x : ℝ → _, x 0 = y ∧
      ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt x (-Complex.I • H n s (x s)) (Icc 0 1) s :=
    fun n y ↦ LinearEvolution.exists_solution zero_le_one
      (T := fun s ↦ ContinuousLinearMap.restrictScalars ℝ (-Complex.I • H n s))
      ((ContinuousLinearMap.restrictScalarsL ℂ _ _ ℝ ℝ).continuous.comp_continuousOn
        ((hHc n).fun_const_smul (-Complex.I))) y
  choose sol hsol0 hsol using hsol
  let start : ℕ → EuclideanSpace ℂ (Config X) := fun k ↦
    Nat.rec Ω (fun n y ↦ if h : n < N then sol ⟨n, h⟩ y 1 else y) k
  have hstart : ∀ n (h : n < N), start (n + 1) = sol ⟨n, h⟩ (start n) 1 := fun n h ↦ by
    change (if h : n < N then sol ⟨n, h⟩ (start n) 1 else start n) = _
    rw [dite_eq_left h]
  let ψ : ℕ → ℝ → EuclideanSpace ℂ (Config X) := fun n ↦
    if h : n < N then sol ⟨n, h⟩ (start n) else fun _ ↦ start n
  have hψ0 : ∀ n, ψ n 0 = start n := fun n ↦ by
    by_cases h : n < N
    · simp only [ψ, h, dite_true, hsol0]
    · simp only [ψ, h, dite_false]
  refine ⟨ψ, hψ0 0, fun n hn ↦ ?_, fun n s hs ↦ ?_, fun n hn ↦ ?_⟩
  · rw [hψ0, hstart n hn]; simp only [ψ, hn, dite_true]
  · simp only [ψ, n.isLt, dite_true]
    exact hsol n (start n) s hs
  · rw [hψ0]
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [hstart n hn, LinearEvolution.norm_eq_of_selfAdjoint (hHs ⟨n, hn⟩)
        (hsol ⟨n, hn⟩ (start n)) ⟨zero_le_one, le_rfl⟩, hsol0, ih (Nat.le_of_succ_le hn)]

/-- **The composed circuit.** The parameters `ρ`, `p`, `K` have polynomial growth in
`ℓ = 1 + log(2N/ε)` and depend only on the lower bound `q₀` of the filters, the gap `δ`, the
geometry `κ`, `D` and the bound `d` of the local dimensions. The `N` filters are ordered by a
colouring with `χ` colours such that the supports of the localized Hamiltonians with cutoff `ρ` are
disjoint for equal colours. Then the filtered state is prepared from `Ω` within the error `ε` with
`N p` ancilla qubits, depth `χ K` and `N K` gates. -/
theorem exists_circuit_of_coloring {q₀ δ : ℝ} (hq0 : 0 < q₀) (hq : q₀ ≤ 1) (hδ : 0 < δ)
    (κ D : ℕ) {d : ℕ} (hd : 1 ≤ d) : ∃ (ρ : ℝ → ℝ) (p K : ℝ → ℕ), HasPolynomialGrowth ρ ∧
    HasPolynomialGrowth (fun ℓ ↦ (p ℓ : ℝ)) ∧ HasPolynomialGrowth (fun ℓ ↦ (K ℓ : ℝ)) ∧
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
      (ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1) (χ : ℕ) (col : Fin N → ℕ) (_ : Monotone col)
      (_ : ∀ n, col n < χ)
      (_ : ∀ m n, m ≠ n → col m = col n →
        Disjoint (stageRegion G S T m (ρ (1 + Real.log (N / (ε / 2)))))
          (stageRegion G S T n (ρ (1 + Real.log (N / (ε / 2)))))),
      IsPreparedWithin Ω (Q.filteredState Ω) ε (N * p (1 + Real.log (N / (ε / 2))))
        (χ * K (1 + Real.log (N / (ε / 2)))) (N * K (1 + Real.log (N / (ε / 2)))) := by
  obtain ⟨C, χ₀, hC, hχ₀, hprep⟩ := exists_adiabatic_preparation one_pos hq0 hq hδ κ
  obtain ⟨K₀, c₀, hK₀, hc₀, hpath⟩ := exists_isGappedGevreyPath_stagePath one_pos hq0 hq
    (B := κ * (q₀⁻¹ ^ κ) ^ 2) (by positivity)
  obtain ⟨p₁, p₂, K, hp₁, hp₂, hK, hstage⟩ :=
    exists_stage_circuit (K₀ := K₀) one_pos hq hC hχ₀ hc₀ hq0 κ D hd
  refine ⟨fun ℓ ↦ χ₀ * ℓ ^ ((1 : ℝ) + 1), fun ℓ ↦ p₁ ℓ + p₂ ℓ, K,
    (HasPolynomialGrowth.const hχ₀.le).mul (HasPolynomialGrowth.id.rpow (by norm_num)),
    (hp₁.add hp₂).mono (fun _ _ ↦ Nat.cast_nonneg _) fun ℓ _ ↦ by push_cast; rfl, hK, ?_⟩
  intro V E _ _ _ X _ _ N S T hN G hG hG' hX Q hQ P hP hP1 Ω hΩ hker hgap ε hε hε1 χ col hcol
    hcolχ hdisj
  set ℓ := 1 + Real.log (N / (ε / 2)) with hℓdef
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNε : 1 ≤ N / (ε / 2) := (one_le_div (by positivity)).mpr (by linarith)
  have hℓ : 1 ≤ ℓ := le_add_of_nonneg_right (Real.log_nonneg hNε)
  have hΩ0 : Ω ≠ 0 := by rintro rfl; simp at hΩ
  have hgevrey : ∀ n : Fin N, IsGappedGevreyPath 1 K₀ c₀ (q₀ ^ 2 * δ)
      fun s ↦ toEuclideanCLM (𝕜 := ℂ) (Q.stagePath P 1 n s).hamiltonian := fun n ↦
    hpath hQ P hP n ((hQ.interpolate hq _).norm_nearPart_le hq hP1 n hG.card_touching
      (hG.card_touched n)) hδ (filteredState_norm _ hΩ0)
      ((parent_apply_eq_zero_iff hP hker hΩ0 _).mpr ⟨1, (one_smul _ _).symm⟩)
      fun y hy ↦ quadratic_gap_of_isGapped hP hker hΩ0 (hgap n n.isLt) hy
  choose U hU hUx using fun n ↦ hstage ℓ hℓ G hG hG' hX Q hQ P hP hP1 n (hgevrey n)
  let A := Fin N × (Fin (p₁ ℓ) ⊕ Fin (p₂ ℓ))
  set ρ := χ₀ * ℓ ^ ((1 : ℝ) + 1) with hρ
  have hρ0 : 0 < ρ := by
    have : 0 < ℓ := by linarith
    positivity
  obtain ⟨ψ, hψ0, hψ1, hψ, hψn⟩ := exists_localized_evolutions (τ := C * ℓ ^ ((1 : ℝ) + 1)) Q P hP
    G hρ0 (fun n ↦ (hgevrey n).contDiffOn.continuousOn) Ω
  obtain ⟨θ, hθ⟩ := hprep hN G hG Q hQ P hP hP1 Ω hΩ hker hgap (ε / 2) (by positivity)
    (by linarith) ψ hψ0 hψ1 hψ
  have hcirc : IsUnitaryCircuitWithin (X := WithQubits X A) (Geometry.sitesAndPairs (V ⊕ A) 1 1)
      Finset.univ (χ * K ℓ) (N * K ℓ) (stepProduct U N) :=
    (isUnitaryCircuitWithin_stepProduct U
      (fun n ↦ (stageRegion G S T n ρ).disjSum ({n} ×ˢ Finset.univ)) _ col hU hcol hcolχ
      fun m n hmn h ↦ by
      refine Finset.disjoint_left.mpr fun s h3 h4 ↦ ?_
      rcases s with v | a
      · exact Finset.disjoint_left.mp (hdisj m n hmn h) (Finset.inl_mem_disjSum.mp h3)
          (Finset.inl_mem_disjSum.mp h4)
      · have h5 := Finset.mem_product.mp (Finset.inr_mem_disjSum.mp h3)
        have h6 := Finset.mem_product.mp (Finset.inr_mem_disjSum.mp h4)
        exact hmn ((Finset.mem_singleton.mp h5.1).symm.trans
          (Finset.mem_singleton.mp h6.1))).mono subset_rfl le_rfl (by simp)
  have herr := norm_stepProduct_sub_le U (fun n ↦ (hU n).mem_unitaryGroup)
    (fun k ↦ addZeros X A (ψ k 0)) (η := Real.exp (-ℓ)) (fun n ↦ by
      have h2 := hUx n (ψ n) (hψ n)
      rwa [hψn n n.isLt.le, hΩ, mul_one, ← hψ1 n n.isLt] at h2) N le_rfl
  rw [hψ0] at herr
  refine ⟨A, inferInstance, inferInstance, χ * K ℓ, N * K ℓ, stepProduct U N, ?_,
    by push_cast; rfl, by push_cast; rfl, hcirc, θ, ?_⟩
  · simp [A, Fintype.card_prod, Fintype.card_sum]
  · have h2 : (N : ℝ) * Real.exp (-ℓ) ≤ ε / 2 := by
      have h3 : Real.exp (-ℓ) ≤ (N / (ε / 2))⁻¹ := by
        rw [← Real.exp_log (show (0 : ℝ) < N / (ε / 2) by positivity), ← Real.exp_neg]
        exact Real.exp_le_exp.mpr (by rw [hℓdef]; linarith)
      calc (N : ℝ) * Real.exp (-ℓ) ≤ N * (N / (ε / 2))⁻¹ := by gcongr
        _ = ε / 2 := by field_simp
    calc _ = ‖(toEuclideanCLM (𝕜 := ℂ) (stepProduct U N) (addZeros X A Ω) -
          addZeros X A (ψ N 0)) +
          addZeros X A (ψ N 0 - Complex.exp (θ * Complex.I) • Q.filteredState Ω)‖ := by
          rw [map_sub, map_smul]; congr 1; abel
      _ ≤ ε / 2 + ε / 2 := by
          refine (norm_add_le _ _).trans (add_le_add (herr.trans h2) ?_)
          rw [LinearIsometry.norm_map]
          exact hθ
      _ = ε := by ring

end TNLean.PEPS.CommutingFilters
