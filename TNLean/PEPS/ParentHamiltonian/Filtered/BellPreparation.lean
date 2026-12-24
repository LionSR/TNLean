/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Filtered.AdiabaticPreparation
public import TNLean.PEPS.ParentHamiltonian.Filtered.GroundSpace
public import QICLean.ManyBody.Hamiltonian.SquareGap

/-!
# Adiabatic preparation of filtered Bell pairs

Ge, Molnár and Cirac, [arXiv:1508.00570v2](https://arxiv.org/pdf/1508.00570), main text. The
adiabatic algorithm with localized Hamiltonians prepares the state
`∏ Q_λ ⨂ |φ⁺⟩` of Eq. (3), which includes injective PEPS and purified Gibbs states of commuting
Hamiltonians. The Hamiltonian of the first step has no filters; it is a sum of commuting
projections, and its gap `1` is proved here. The gap of the other `N - 1` partial products is the
assumption of the source.

## Main results

* `CommutingFilters.bell_isGapped_unfiltered` — the gap of `∑ P_μ`.
* `CommutingFilters.exists_bell_preparation` — the error of the algorithm for Eq. (3).
-/

@[expose] public section

open Matrix ManyBody TNLean.PEPS.Bell
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

namespace TNLean.PEPS.Bell

variable {E U : Type} [Fintype E] [DecidableEq E] [Fintype U] [DecidableEq U] {d : ℕ} [NeZero d]

/-- The Bell complements are projections. -/
theorem constraints_isIdempotentElem (e : E) :
    IsIdempotentElem ((constraints E U d).term e) := by
  exact IsIdempotentElem.one_sub (projection_mul_self e)

theorem constraints_isStarProjection (e : E) : IsStarProjection ((constraints E U d).term e) :=
  ⟨constraints_isIdempotentElem e, (constraints_positive e).isHermitian⟩

theorem constraints_norm_le (e : E) : ‖(constraints E U d).term e‖ ≤ 1 :=
  IsStarProjection.norm_le _ (constraints_isStarProjection e)

omit [NeZero d] in
theorem constraints_commute (e f : E) :
    Commute ((constraints E U d).term e) ((constraints E U d).term f) := by
  by_cases h : e = f
  · subst h; exact Commute.refl _
  · exact commute_of_mem_supportedOperators_of_disjoint ((constraints E U d).mem e)
      ((constraints E U d).mem f) (pair_disjoint h)

/-- The normalized product of Bell pairs. -/
def bellState (E : Type) [Fintype E] [DecidableEq E] (d : ℕ) :
    EuclideanSpace ℂ (Registers E Empty d) :=
  let y : EuclideanSpace ℂ (Registers E Empty d) := WithLp.toLp 2 (extend E fun _ ↦ 1)
  ((‖y‖⁻¹ : ℝ) : ℂ) • y

omit [DecidableEq E] in
theorem toLp_extend_ne_zero :
    (WithLp.toLp 2 (extend (d := d) E (fun _ : Empty → Fin d ↦ 1)) :
      EuclideanSpace ℂ (Registers E Empty d)) ≠ 0 := by
  intro h
  have h1 : extend (d := d) E (fun _ : Empty → Fin d ↦ 1) = extend E 0 := by
    rw [map_zero]; exact congrArg WithLp.ofLp h
  exact one_ne_zero (congrFun (extend_injective h1) fun x ↦ x.elim)

theorem bellState_norm : ‖bellState E d‖ = 1 := by
  rw [bellState, norm_smul, Complex.norm_real, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr toLp_extend_ne_zero)]

/-- With every site paired, the Bell complements have the common kernel spanned by the product of
Bell pairs. -/
theorem constraints_kernel_eq_span (x : EuclideanSpace ℂ (Registers E Empty d)) :
    (∀ e, (constraints E Empty d).term e *ᵥ x.ofLp = 0) ↔
      x ∈ Submodule.span ℂ {bellState E d} := by
  have hn : (‖(WithLp.toLp 2 (extend (d := d) E (fun _ : Empty → Fin d ↦ 1)) :
      EuclideanSpace ℂ (Registers E Empty d))‖ : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.mpr toLp_extend_ne_zero
  rw [constraints_kernel, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    have h1 : c = c (fun x ↦ x.elim) • fun _ ↦ 1 := by
      funext u
      rw [Subsingleton.elim u fun x ↦ x.elim]
      simp
    refine ⟨c (fun x ↦ x.elim) *
      (‖(WithLp.toLp 2 (extend (d := d) E (fun _ : Empty → Fin d ↦ 1)) :
        EuclideanSpace ℂ (Registers E Empty d))‖ : ℂ), ?_⟩
    rw [bellState, smul_smul]
    push_cast
    rw [mul_assoc, mul_inv_cancel₀ hn, mul_one]
    apply WithLp.ofLp_injective
    rw [← hc]
    conv_rhs => rw [h1, map_smul]
    rfl
  · rintro ⟨a, rfl⟩
    refine ⟨(a * ((‖(WithLp.toLp 2 (extend (d := d) E (fun _ : Empty → Fin d ↦ 1)) :
      EuclideanSpace ℂ (Registers E Empty d))‖⁻¹ : ℝ) : ℂ)) • fun _ ↦ 1, ?_⟩
    rw [map_smul, bellState, smul_smul]
    rfl

end TNLean.PEPS.Bell

namespace TNLean.PEPS.CommutingFilters

variable {E : Type} [Fintype E] [DecidableEq E] {d N : ℕ} [NeZero d]
  {S : Fin N → Finset ((E × Bool) ⊕ Empty)}

/-- Without filters the parent Hamiltonian is the sum of the constraints. -/
theorem parent_prefixStage_zero {V E : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    {S : Fin N → Finset V} {T : E → Finset V} (Q : CommutingFilters X S) (P : Interaction X T)
    (e : E) : ((Q.interpolate (prefixStage N 0)).parent P).term e = P.term e := by
  have h1 : (Q.interpolate (prefixStage N 0)).dressing (T e) = 1 := by
    have h2 : (Q.interpolate (prefixStage N 0)).product (touching S (T e)) = 1 := by
      refine Finset.noncommProd_eq_pow_card _ _ _ 1 (fun i _ ↦ ?_) |>.trans (one_pow _)
      change Q.interpolateTerm i (prefixStage N 0 i) = 1
      rw [show prefixStage N 0 i = 0 by simp [prefixStage], Q.interpolateTerm_zero]
    rw [dressing, h2, inv_one]
  change (Q.interpolate (prefixStage N 0)).dressing (T e) * P.term e *
    (Q.interpolate (prefixStage N 0)).dressing (T e) = P.term e
  rw [h1, one_mul, mul_one]

/-- The sum of the Bell complements has the gap `1`. -/
theorem bell_isGapped_unfiltered (Q : CommutingFilters (fun _ : (E × Bool) ⊕ Empty ↦ Fin d) S) :
    IsGapped ((Q.interpolate (prefixStage N 0)).parent (constraints E Empty d)).hamiltonian
      0 1 := by
  have hH : ((Q.interpolate (prefixStage N 0)).parent (constraints E Empty d)).hamiltonian =
      ∑ e, (constraints E Empty d).term e :=
    Finset.sum_congr rfl fun e _ ↦ Q.parent_prefixStage_zero _ e
  rw [hH]
  refine isGapped_zero_sum_of_commute constraints_isStarProjection constraints_commute _ ?_
  rw [groundSpace_zero, Submodule.ne_bot_iff]
  have h1 := (constraints_kernel_eq_span (bellState E d)).mpr
    (Submodule.mem_span_singleton_self _)
  refine ⟨bellState E d, congrArg (WithLp.toLp 2) (?_ : _ *ᵥ (bellState E d).ofLp = 0), ?_⟩
  · rw [sum_mulVec]
    exact Finset.sum_eq_zero fun e _ ↦ h1 e
  · intro h0
    have h2 := bellState_norm (E := E) (d := d)
    rw [h0, norm_zero] at h2
    exact zero_ne_one h2

/-- **Adiabatic preparation of filtered Bell pairs**, arXiv:1508.00570v2, main text. For every
`α > 0`, every lower bound `q₀` of the filters, every gap `δ` and every bound `κ` of the geometry
there are constants `C`, `χ`, uniform in the number `N` of filters, in the lattice and in the
local dimension `d`, such that the following holds. Let `L = (1 + log(N/ε))^{1+α}`. Start from the
product of Bell pairs and evolve for the time `C L` with each of the `N` Hamiltonians of Eq. (7),
which contain the terms at distance less than `χ L` from the respective filter. If the parent
Hamiltonians of the products of the first `n` filters have the gap `δ` for `1 ≤ n < N`, then the
final state is within `ε` of the normalized state of Eq. (3), up to a phase. -/
theorem exists_bell_preparation {α q₀ δ : ℝ} (hα : 0 < α) (hq0 : 0 < q₀) (hq : q₀ ≤ 1)
    (hδ : 0 < δ) (κ : ℕ) : ∃ C χ : ℝ, 0 < C ∧ 0 < χ ∧
    ∀ {E : Type} [Fintype E] [DecidableEq E] {d N : ℕ} [NeZero d]
      {S : Fin N → Finset ((E × Bool) ⊕ Empty)} (_ : 1 ≤ N)
      (G : SimpleGraph ((E × Bool) ⊕ Empty)) (_ : BoundedGeometry G S (pair Empty) κ)
      (Q : CommutingFilters (fun _ : (E × Bool) ⊕ Empty ↦ Fin d) S) (_ : Q.IsBounded q₀)
      (_ : ∀ n, 1 ≤ n → n < N → IsGapped
        ((Q.interpolate (prefixStage N n)).parent (constraints E Empty d)).hamiltonian 0 δ)
      (ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1)
      (ψ : ℕ → ℝ → EuclideanSpace ℂ (Registers E Empty d)) (_ : ψ 0 0 = bellState E d)
      (_ : ∀ n < N, ψ (n + 1) 0 = ψ n 1)
      (_ : ∀ n : Fin N, ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (ψ n)
        (-Complex.I • ((C * (1 + Real.log (N / ε)) ^ (1 + α) : ℝ) : ℂ) • toEuclideanCLM (𝕜 := ℂ)
          (Q.localizedHamiltonian (constraints E Empty d) G α
            (χ * (1 + Real.log (N / ε)) ^ (1 + α)) n s) (ψ n s))
        (Set.Icc 0 1) s),
      ∃ θ : ℝ, ‖ψ N 0 - Complex.exp (θ * Complex.I) • Q.filteredState (bellState E d)‖ ≤ ε := by
  obtain ⟨C, χ, hC, hχ, h⟩ := exists_adiabatic_preparation hα hq0 hq (lt_min hδ one_pos) κ
  refine ⟨C, χ, hC, hχ, ?_⟩
  intro E _ _ d N _ S hN G hG Q hQ hgap ε hε hε1 ψ hψ0 hnext hψ
  refine h hN G hG Q hQ (constraints E Empty d) constraints_positive constraints_norm_le
    (bellState E d) bellState_norm constraints_kernel_eq_span (fun n hn ↦ ?_) ε hε hε1 ψ hψ0
    hnext hψ
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · exact Q.bell_isGapped_unfiltered.mono (min_le_right _ _)
  · exact (hgap n hn0 hn).mono (min_le_left _ _)

end TNLean.PEPS.CommutingFilters
