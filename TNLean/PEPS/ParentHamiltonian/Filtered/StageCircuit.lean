/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Circuit.Protocol.PolylogEvolution
public import QICLean.Circuit.Protocol.QubitAncillas
public import TNLean.PEPS.ParentHamiltonian.Filtered.StageRegion
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# A circuit for one step of the adiabatic preparation

Ge, Molnár and Cirac, [arXiv:1508.00570v2](https://arxiv.org/pdf/1508.00570), main text: the
evolution with one localized Hamiltonian `G_n(f(s))` for a polylogarithmic time "can be simulated
with only `O(polylog(N/ε))` gates". The Hamiltonian is a sum of polylogarithmically many constant
local terms and one smooth term on the bounded region where the filter `n` acts; the simulation
theorem for such Hamiltonians applies. Each step has its own ancilla qubits, initially and finally
in the state `|0 ⋯ 0⟩` up to the error.

## Main results

* `CommutingFilters.exists_stageJet` — the smooth changing term and its Gevrey bounds.
* `CommutingFilters.exists_stage_circuit` — the circuit of one step.
-/

@[expose] public section

open Matrix ManyBody Gevrey Adiabatic QuantumCircuit
open Set (Icc)
open scoped ComplexOrder Matrix.Norms.L2Operator

noncomputable section

namespace TNLean.PEPS.CommutingFilters

section Jet

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {N : ℕ} {S : Fin N → Finset V} {T : E → Finset V}

/-- The derivative of a path in a subspace of matrices is in the subspace. -/
private theorem mem_of_hasDerivWithinAt {n : Type*} [Finite n]
    (W : Submodule ℂ (Matrix n n ℂ)) {f : ℝ → Matrix n n ℂ} {f' : Matrix n n ℂ} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hf : ∀ u ∈ Icc (0 : ℝ) 1, f u ∈ W)
    (h : HasDerivWithinAt f f' (Icc 0 1) s) : f' ∈ W := by
  cases nonempty_fintype n
  classical
  have hW : IsClosed (W.restrictScalars ℝ : Set (Matrix n n ℂ)) :=
    (W.restrictScalars ℝ).isClosed_of_finiteDimensional
  have h1 : f' ∈ closure (Submodule.span ℝ (f '' Icc 0 1) : Set (Matrix n n ℂ)) := by
    rw [← h.derivWithin (uniqueDiffOn_Icc one_pos s hs)]
    exact range_derivWithin_subset_closure_span_image f (by simp)
      (Set.mem_range_self s)
  refine closure_minimal ?_ hW h1
  exact Submodule.span_le.mpr (by rintro _ ⟨u, hu, rfl⟩; exact hf u hu)

/-- **The changing term.** The path `H_n(f(s)) - H_n(0)` of the Hamiltonian with all terms, with its
derivatives, is supported on the changing region and is in the Gevrey class `1 + α`. -/
theorem exists_stageJet {Q : CommutingFilters X S} {P : Interaction X T} {α K c Δ B : ℝ}
    {n : Fin N} (h : IsGappedGevreyPath α K c Δ
      fun s ↦ toEuclideanCLM (𝕜 := ℂ) (Q.stagePath P α n s).hamiltonian)
    (hB : ∀ s, ‖(Q.stagePath P α n s).hamiltonian - (Q.stagePath P α n 0).hamiltonian‖ ≤ B) :
    ∃ v : ℕ → ℝ → Matrix (Config X) (Config X) ℂ, IsJet (Icc 0 1) v ∧
      (∀ s ∈ Icc (0 : ℝ) 1, v 0 s =
        (Q.stagePath P α n s).hamiltonian - (Q.stagePath P α n 0).hamiltonian) ∧
      (∀ k, ∀ s ∈ Icc (0 : ℝ) 1, v k s ∈ supportedOperators X (changingRegion S T n)) ∧
      ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, ‖v k s‖ ≤ max K B * c ^ k * weight α k := by
  let ι := toEuclideanCLM (𝕜 := ℂ) (n := Config X)
  let j : (EuclideanSpace ℂ (Config X) →L[ℂ] EuclideanSpace ℂ (Config X)) →ₗ[ℝ]
      Matrix (Config X) (Config X) ℂ := ι.symm.toLinearEquiv.toLinearMap.restrictScalars ℝ
  have hj : ∀ M, j (ι M) = M := fun M ↦ ι.symm_apply_apply M
  have hjn : ∀ A, ‖j A‖ = ‖A‖ := fun A ↦ by
    rw [← l2_opNorm_toEuclideanCLM]
    exact congrArg norm (ι.apply_symm_apply A)
  have : FiniteDimensional ℝ
      (EuclideanSpace ℂ (Config X) →L[ℂ] EuclideanSpace ℂ (Config X)) :=
    FiniteDimensional.complexToReal _
  have hJ : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc one_pos
  have h1 := (isJet_iteratedDerivWithin hJ h.contDiffOn).clm (LinearMap.toContinuousLinearMap j)
  let v : ℕ → ℝ → Matrix (Config X) (Config X) ℂ := fun k s ↦
    j (iteratedDerivWithin k (fun s ↦ ι (Q.stagePath P α n s).hamiltonian) (Icc 0 1) s) -
      if k = 0 then (Q.stagePath P α n 0).hamiltonian else 0
  have hv : IsJet (Icc 0 1) v := by
    intro k s hs
    have h2 := (h1 k s hs).sub_const (if k = 0 then (Q.stagePath P α n 0).hamiltonian else 0)
    simpa [v] using h2
  have hv0 : ∀ s, v 0 s =
      (Q.stagePath P α n s).hamiltonian - (Q.stagePath P α n 0).hamiltonian := fun s ↦ by
    simp only [v, iteratedDerivWithin_zero, ite_true, hj]
  refine ⟨v, hv, fun s _ ↦ hv0 s, fun k ↦ ?_, fun k s hs ↦ ?_⟩
  · induction k with
    | zero => exact fun s _ ↦ hv0 s ▸ Q.stagePath_sub_mem P α n s 0
    | succ k ih =>
      exact fun s hs ↦ mem_of_hasDerivWithinAt
        (supportedOperators X (changingRegion S T n)).toSubmodule hs ih (hv k s hs)
  · have hc := h.c_nonneg
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [hv0, pow_zero, mul_one, weight_zero, mul_one]
      exact (hB s).trans (le_max_right _ _)
    · have h3 : v k s =
          j (iteratedDerivWithin k (fun s ↦ ι (Q.stagePath P α n s).hamiltonian) (Icc 0 1) s) := by
        simp only [v, hk.ne', ite_false, sub_zero]
      rw [h3, hjn]
      refine (h.bound k hk s hs).trans ?_
      change K * c ^ k * weight α k ≤ _
      have := (weight_pos α k).le
      gcongr
      exact le_max_left _ _

open scoped Classical in
/-- The localized Hamiltonian is its value at `0` and the change of the Hamiltonian with all
terms. -/
theorem localizedHamiltonian_eq (Q : CommutingFilters X S) (P : Interaction X T)
    {G : SimpleGraph V} {α ρ : ℝ} (hρ : 0 < ρ) (n : Fin N) (s : ℝ) :
    Q.localizedHamiltonian P G α ρ n s =
      ∑ e ∈ localTerms G S T n ρ, (Q.stagePath P α n 0).term e +
        ((Q.stagePath P α n s).hamiltonian - (Q.stagePath P α n 0).hamiltonian) := by
  rw [← sub_eq_iff_eq_add', localizedHamiltonian, LocalInteraction.hamiltonian,
    LocalInteraction.hamiltonian, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ ?_
  rw [Q.stagePath_term_eq P α n (fun h ↦ he (mem_localTerms_of_touching hρ h)) s 0, sub_self]

omit [Fintype V] in
theorem changingRegion_subset_stageRegion {G : SimpleGraph V} {ρ : ℝ} (hρ : 0 < ρ) (n : Fin N) :
    changingRegion S T n ⊆ stageRegion G S T n ρ :=
  Finset.biUnion_subset.mpr fun _ he ↦
    Finset.subset_biUnion_of_mem (fun e ↦ region S (T e))
      (mem_localTerms_of_touching hρ (Finset.mem_filter.mp he).2)

omit [Fintype V] in
theorem card_changingRegion_le {G : SimpleGraph V} {κ : ℕ} (hG : BoundedGeometry G S T κ)
    (n : Fin N) : (changingRegion S T n).card ≤ κ * κ :=
  (Finset.card_biUnion_le_card_mul _ _ κ fun _ _ ↦ hG.card_region _).trans
    (Nat.mul_le_mul_right _ (hG.card_touched n))

end Jet

/-- The evolution of a state with the ancilla qubits in `|0 ⋯ 0⟩`. -/
private theorem hasDerivWithinAt_addZeros {V A : Type} [Fintype V] [DecidableEq V] [Fintype A]
    [DecidableEq A] {X : V → Type} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    {M : Matrix (Config X) (Config X) ℂ} {τ : ℂ} {x : ℝ → EuclideanSpace ℂ (Config X)} {s : ℝ}
    (hx : HasDerivWithinAt x (-Complex.I • τ • toEuclideanCLM (𝕜 := ℂ) M (x s)) (Icc 0 1) s) :
    HasDerivWithinAt (fun s ↦ addZeros X A (x s)) (-Complex.I •
      toEuclideanCLM (𝕜 := ℂ) (τ • withIdentity A M) (addZeros X A (x s))) (Icc 0 1) s := by
  refine (((addZeros X A).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt
    |>.comp_hasDerivWithinAt s hx).congr_deriv ?_
  change addZeros X A (-Complex.I • τ • toEuclideanCLM (𝕜 := ℂ) M (x s)) = _
  rw [map_smul, map_smul, map_smul, ← withIdentity_addZeros]
  rfl

/-- The localized Hamiltonian on the system with ancilla qubits. -/
private theorem sum_withIdentity_eq {V E A : Type} [Fintype V] [DecidableEq V] [Fintype E]
    [Fintype A] {X : V → Type} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    {N : ℕ} {S : Fin N → Finset V} {T : E → Finset V} (Q : CommutingFilters X S)
    (P : Interaction X T) {G : SimpleGraph V} {α ρ : ℝ} (hρ : 0 < ρ) (n : Fin N) (s : ℝ) :
    ((localTerms G S T n ρ).attach.toList.map fun e : {e // e ∈ localTerms G S T n ρ} ↦
        withIdentity A ((Q.stagePath P α n 0).term e)).sum +
      withIdentity A ((Q.stagePath P α n s).hamiltonian - (Q.stagePath P α n 0).hamiltonian) =
        withIdentity A (Q.localizedHamiltonian P G α ρ n s) := by
  classical
  rw [Q.localizedHamiltonian_eq P hρ n s, Finset.sum_map_toList]
  simp only [← withIdentityLM_apply, map_add, map_sum]
  rw [Finset.sum_attach (localTerms G S T n ρ)
    fun e ↦ withIdentityLM X A ((Q.stagePath P α n 0).term e)]

/-- The configuration `0 ⋯ 0` of a set of ancilla sites. -/
private theorem exists_zeroConfig {V A : Type*} {X : V → Type} (F : Finset (V ⊕ A))
    (hF : ∀ s ∈ F, s.isRight) : ∃ z : RegionConfig (WithQubits X A) F,
      ∀ a (h : .inr a ∈ F), z ⟨.inr a, h⟩ = (0 : Fin 2) :=
  ⟨fun s ↦ match s with
    | ⟨.inl v, h⟩ => absurd (hF _ h) (by simp)
    | ⟨.inr _, _⟩ => (0 : Fin 2), fun _ _ ↦ rfl⟩

/-- The two ancilla registers of the step `n`, in the state `|0 ⋯ 0⟩`. -/
private theorem exists_registers {V : Type} [Fintype V] [DecidableEq V] {X : V → Type}
    [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {N : ℕ} (n : Fin N) (a b : ℕ) :
    ∃ (F₁ F₂ : Finset (V ⊕ Fin N × (Fin a ⊕ Fin b)))
      (z₁ : RegionConfig (WithQubits X (Fin N × (Fin a ⊕ Fin b))) F₁)
      (z₂ : RegionConfig (WithQubits X (Fin N × (Fin a ⊕ Fin b))) F₂),
      Disjoint F₁ F₂ ∧ (∀ s ∈ F₁ ∪ F₂, ∃ i, s = .inr (n, i)) ∧ F₁.card = a ∧ F₂.card = b ∧
      ∀ x : EuclideanSpace ℂ (Config X),
        toEuclideanCLM (𝕜 := ℂ) (place F₁ (Matrix.single z₁ z₁ 1) *
          place F₂ (Matrix.single z₂ z₂ 1)) (addZeros X _ x) = addZeros X _ x := by
  let f₁ : Fin a ↪ V ⊕ Fin N × (Fin a ⊕ Fin b) := ⟨fun i ↦ .inr (n, .inl i), fun _ _ h ↦
    Sum.inl_injective (Prod.mk.inj (Sum.inr_injective h)).2⟩
  let f₂ : Fin b ↪ V ⊕ Fin N × (Fin a ⊕ Fin b) := ⟨fun i ↦ .inr (n, .inr i), fun _ _ h ↦
    Sum.inr_injective (Prod.mk.inj (Sum.inr_injective h)).2⟩
  have hF₁ : ∀ s ∈ Finset.univ.map f₁, ∃ i, s = .inr (n, .inl i) := fun s hs ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hs; exact ⟨i, rfl⟩
  have hF₂ : ∀ s ∈ Finset.univ.map f₂, ∃ i, s = .inr (n, .inr i) := fun s hs ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hs; exact ⟨i, rfl⟩
  have hr₁ : ∀ s ∈ Finset.univ.map f₁, s.isRight := fun s hs ↦ by
    obtain ⟨i, rfl⟩ := hF₁ s hs; rfl
  have hr₂ : ∀ s ∈ Finset.univ.map f₂, s.isRight := fun s hs ↦ by
    obtain ⟨i, rfl⟩ := hF₂ s hs; rfl
  obtain ⟨z₁, hz₁⟩ := exists_zeroConfig (X := X) _ hr₁
  obtain ⟨z₂, hz₂⟩ := exists_zeroConfig (X := X) _ hr₂
  refine ⟨_, _, z₁, z₂, Finset.disjoint_left.mpr fun s h1 h2 ↦ ?_, fun s hs ↦ ?_, by simp,
    by simp, fun x ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := hF₁ s h1
    obtain ⟨i', h3⟩ := hF₂ _ h2
    exact Sum.inl_ne_inr (Prod.mk.inj (Sum.inr_injective h3)).2
  · rcases Finset.mem_union.mp hs with h | h
    · obtain ⟨i, rfl⟩ := hF₁ s h; exact ⟨_, rfl⟩
    · obtain ⟨i, rfl⟩ := hF₂ s h; exact ⟨_, rfl⟩
  · rw [map_mul]
    change toEuclideanCLM (𝕜 := ℂ) (place _ (Matrix.single z₁ z₁ 1))
      (toEuclideanCLM (𝕜 := ℂ) (place _ (Matrix.single z₂ z₂ 1)) (addZeros X _ x)) = _
    rw [place_zero_addZeros _ hr₂ z₂ hz₂, place_zero_addZeros _ hr₁ z₁ hz₁]

/-- **The circuit of one step.** Let the evolution time be `C ℓ^{1+α}` and the cutoff `χ ℓ^{1+α}`.
There are numbers `p₁`, `p₂` of ancilla qubits for each step and a number `K` of gates, of
polynomial growth in `ℓ`, such that the evolution with each localized Hamiltonian is simulated
within `e^{-ℓ}` by `K(ℓ)` gates on pairs of sites, inside the support of the Hamiltonian and the
ancillas of this step. -/
theorem exists_stage_circuit {α q₀ C χ K₀ c₀ : ℝ} (hα : 0 < α) (hq : q₀ ≤ 1) (hC : 0 < C)
    (hχ : 0 < χ) (hc₀ : 0 ≤ c₀) (hq0 : 0 < q₀) (κ D : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    ∃ p₁ p₂ K : ℝ → ℕ, HasPolynomialGrowth (fun ℓ ↦ (p₁ ℓ : ℝ)) ∧
    HasPolynomialGrowth (fun ℓ ↦ (p₂ ℓ : ℝ)) ∧ HasPolynomialGrowth (fun ℓ ↦ (K ℓ : ℝ)) ∧
    ∀ ℓ, 1 ≤ ℓ → ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
      {X : V → Type} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
      {N : ℕ} {S : Fin N → Finset V} {T : E → Finset V}
      (G : SimpleGraph V) (_ : BoundedGeometry G S T κ) (_ : PolynomialGeometry G S κ D)
      (_ : ∀ v, Fintype.card (X v) ≤ d) (Q : CommutingFilters X S) (_ : Q.IsBounded q₀)
      (P : Interaction X T) (_ : ∀ e, (P.term e).PosSemidef) (_ : ∀ e, ‖P.term e‖ ≤ 1)
      (n : Fin N) {Δ : ℝ} (_ : IsGappedGevreyPath α K₀ c₀ Δ
        fun s ↦ toEuclideanCLM (𝕜 := ℂ) (Q.stagePath P α n s).hamiltonian),
      ∃ U, IsUnitaryCircuitWithin
          (X := WithQubits X (Fin N × (Fin (p₁ ℓ) ⊕ Fin (p₂ ℓ)))) (Geometry.sitesAndPairs _ 1 1)
          ((stageRegion G S T n (χ * ℓ ^ (1 + α))).disjSum ({n} ×ˢ Finset.univ)) (K ℓ) (K ℓ) U ∧
        ∀ x : ℝ → EuclideanSpace ℂ (Config X),
          (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt x (-Complex.I • ((C * ℓ ^ (1 + α) : ℝ) : ℂ) •
            toEuclideanCLM (𝕜 := ℂ) (Q.localizedHamiltonian P G α (χ * ℓ ^ (1 + α)) n s) (x s))
            (Icc 0 1) s) →
          ‖toEuclideanCLM (𝕜 := ℂ) U (addZeros X _ (x 0)) - addZeros X _ (x 1)‖ ≤
            Real.exp (-ℓ) * ‖x 0‖ := by
  have hpow : HasPolynomialGrowth fun ℓ ↦ ℓ ^ (1 + α) := HasPolynomialGrowth.id.rpow (by positivity)
  have hτ : HasPolynomialGrowth fun ℓ ↦ C * ℓ ^ (1 + α) :=
    (HasPolynomialGrowth.const hC.le).mul hpow
  have hρ := (HasPolynomialGrowth.const hχ.le).mul hpow
  set t := (q₀⁻¹ ^ κ) ^ 2
  have ht : 0 ≤ t := by positivity
  let m : ℝ → ℕ := fun ℓ ↦ κ * (κ * (⌈χ * ℓ ^ (1 + α)⌉₊ + 1) ^ D * κ)
  have hκ := HasPolynomialGrowth.const (Nat.cast_nonneg (α := ℝ) κ)
  have hm : HasPolynomialGrowth fun ℓ ↦ (m ℓ : ℝ) :=
    (hκ.mul ((hκ.mul ((hρ.natCeil.add (.const zero_le_one)).pow D)).mul hκ)).mono
      (fun _ _ ↦ Nat.cast_nonneg _) fun ℓ _ ↦ by simp [m]
  obtain ⟨p₁, p₂, K, hp₁, hp₂, hK, h⟩ := exists_polylog_evolution_circuit hτ hm ht
    (B := max K₀ (2 * (κ * t))) (le_max_of_le_right (by positivity)) hc₀ hα.le (κ + κ * κ) hd
  refine ⟨p₁, p₂, K, hp₁, hp₂, hK, ?_⟩
  intro ℓ hℓ V E _ _ _ X _ _ N S T G hG hG' hX Q hQ P hP hP1 n Δ hpath
  classical
  set A := Fin N × (Fin (p₁ ℓ) ⊕ Fin (p₂ ℓ))
  set ρ := χ * ℓ ^ (1 + α)
  have hρ0 : 0 < ρ := by have : 0 < ℓ := by linarith
                         positivity
  set R := stageRegion G S T n ρ
  let W : Finset (V ⊕ A) := R.disjSum ({n} ×ˢ Finset.univ)
  obtain ⟨F₁, F₂, z₁, z₂, hFd, hF, hc₁, hc₂, hz⟩ := exists_registers (X := X) n (p₁ ℓ) (p₂ ℓ)
  have hdis : ∀ (Y : Finset V) (F : Finset (V ⊕ A)), F ⊆ F₁ ∪ F₂ →
      Disjoint (Y.disjSum ∅) F := fun Y F hF' ↦ by
    refine Finset.disjoint_left.mpr fun s hs hs' ↦ ?_
    obtain ⟨i, rfl⟩ := hF s (hF' hs')
    simpa using Finset.inr_mem_disjSum.mp hs
  have hreg : F₁ ∪ F₂ ⊆ W := fun s hs ↦ by
    obtain ⟨i, rfl⟩ := hF s hs
    exact Finset.inr_mem_disjSum.mpr
      (Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, Finset.mem_univ _⟩)
  have hl : F₁ ⊆ F₁ ∪ F₂ := Finset.subset_union_left
  have hr : F₂ ⊆ F₁ ∪ F₂ := Finset.subset_union_right
  -- the changing term
  obtain ⟨v, hv, hv0, hvs, hvb⟩ := exists_stageJet hpath
    fun s ↦ norm_stagePath_sub_le hQ hq hP1 hG α n s 0
  let j := LinearMap.toContinuousLinearMap ((withIdentityLM X A).restrictScalars ℝ)
  have hdim : ∀ Y : Finset V, ∀ s ∈ Y.disjSum (∅ : Finset A),
      Fintype.card (WithQubits X A s) ≤ d := by
    intro Y s hs
    obtain ⟨v, -, rfl⟩ | ⟨a, ha, -⟩ := Finset.mem_disjSum.mp hs
    · exact hX v
    · simp at ha
  have hsub : ∀ Y : Finset V, Y ⊆ R → Y.disjSum (∅ : Finset A) ⊆ W := fun Y hY ↦
    Finset.disjSum_mono hY (Finset.empty_subset _)
  have hherm : ∀ s, (Q.localizedHamiltonian P G α ρ n s).IsHermitian := fun s ↦
    (isSelfAdjoint_sum _ fun e _ ↦
      ((parent_positive _ P hP e).isHermitian).isSelfAdjoint).isHermitian
  have hj : IsJet (Icc 0 1) fun k s ↦ withIdentity A (v k s) := hv.clm j
  have hjs : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, withIdentity A (v k s) ∈
      supportedOperators (WithQubits X A) ((changingRegion S T n).disjSum ∅) :=
    fun k s hs ↦ withIdentity_mem_supportedOperators (hvs k s hs)
  have hjb : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, ‖withIdentity A (v k s)‖ ≤
      max K₀ (2 * (κ * t)) * c₀ ^ k * weight α k :=
    fun k s hs ↦ (norm_withIdentity_le _).trans (hvb k s hs)
  let g : {e // e ∈ localTerms G S T n ρ} → Matrix (Config (WithQubits X A))
    (Config (WithQubits X A)) ℂ := fun e ↦ withIdentity A ((Q.stagePath P α n 0).term e)
  have hsum : ∀ s ∈ Icc (0 : ℝ) 1, ((localTerms G S T n ρ).attach.toList.map g).sum +
      withIdentity A (v 0 s) = withIdentity A (Q.localizedHamiltonian P G α ρ n s) :=
    fun s hs ↦ by rw [hv0 s hs]; exact sum_withIdentity_eq Q P hρ0 n s
  have hsh : ∀ s ∈ Icc (0 : ℝ) 1, (((localTerms G S T n ρ).attach.toList.map g).sum +
      withIdentity A (v 0 s)).IsHermitian := fun s hs ↦ by
    rw [hsum s hs, IsHermitian, conjTranspose_withIdentity, (hherm s).eq]
  have hgs : ∀ e : {e // e ∈ localTerms G S T n ρ}, g e ∈ 
      supportedOperators (WithQubits X A) ((region S (T e)).disjSum ∅) :=
    fun e ↦ withIdentity_mem_supportedOperators ((Q.stagePath P α n 0).mem e)
  have hgt : ∀ e : {e // e ∈ localTerms G S T n ρ}, ‖g e‖ ≤ t := fun e ↦
    (norm_withIdentity_le _).trans
    ((hQ.interpolate hq _).norm_parent_term_le hq (hP1 e) (hG.card_touching e))
  have hDσ : ∀ e, ((region S (T e)).disjSum (∅ : Finset A)).card ≤ κ + κ * κ := fun e ↦ by
    rw [Finset.card_disjSum, Finset.card_empty, add_zero]
    exact (hG.card_region e).trans (Nat.le_add_right _ _)
  have h₀σ : ((changingRegion S T n).disjSum (∅ : Finset A)).card ≤ κ + κ * κ := by
    rw [Finset.card_disjSum, Finset.card_empty, add_zero]
    exact (card_changingRegion_le hG n).trans (Nat.le_add_left _ _)
  have hL : (localTerms G S T n ρ).attach.toList.length ≤ m ℓ := by
    rw [Finset.length_toList, Finset.card_attach]
    exact card_localTerms_le hG hG' n (Nat.le_ceil _)
  have hF2 : ∀ s ∈ F₁ ∪ F₂, Fintype.card (WithQubits X A s) = 2 := fun s hs ↦ by
    obtain ⟨i, rfl⟩ := hF s hs
    exact Fintype.card_fin 2
  obtain ⟨U, hU, hUx⟩ := h ℓ hℓ (S := V ⊕ A) (X := WithQubits X A)
    (R := W) (E := F₁) (F := F₂) hFd (hl.trans hreg)
    (hr.trans hreg) hc₁ hc₂ hF2 z₁ z₂ (Λ := {e // e ∈ localTerms G S T n ρ})
    (D := fun e ↦ (region S (T e)).disjSum ∅) (D₀ := (changingRegion S T n).disjSum ∅)
    (L := (localTerms G S T n ρ).attach.toList)
    (fun e ↦ hdis _ _ hl) (fun e ↦ hdis _ _ hr)
    (fun e ↦ hsub _ (Finset.subset_biUnion_of_mem (fun e ↦ region S (T e)) e.property))
    (hdis _ _ hl) (hdis _ _ hr) (hsub _ (changingRegion_subset_stageRegion hρ0 n))
    (fun e ↦ hDσ e) h₀σ (fun e ↦ hdim _) (hdim _) hL (g := g) hgs hgt
    (v := fun k s ↦ withIdentity A (v k s)) hj hjs hjb hsh
  refine ⟨U, hU, fun x hx ↦ ?_⟩
  have h1 := hUx (fun s ↦ addZeros X A (x s)) (fun s hs ↦ ?_) fun s _ ↦ ?_
  · rwa [LinearIsometry.norm_map] at h1
  · refine (hasDerivWithinAt_addZeros (hx s hs)).congr_deriv ?_
    rw [← hsum s hs]
  · exact hz (x s)

end TNLean.PEPS.CommutingFilters
