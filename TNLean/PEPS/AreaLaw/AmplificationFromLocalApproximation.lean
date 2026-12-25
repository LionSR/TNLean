/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.BoundaryTheorem
public import TNLean.PEPS.AreaLaw.Operators.RestoringOperator.TypicalProjectors
import TNLean.PEPS.AreaLaw.AmplificationCutClearance
import TNLean.PEPS.AreaLaw.Operators.RestoringOperator.AmplificationProofSteps
import TNLean.PEPS.AreaLaw.Operators.RestoringOperator.GoodRealizationUnitary
import QICLean.Analysis.Norm.MatrixKroneckerContraction
import QICLean.Channel.Dilation.RestoringNorm

/-!
# Amplification from a local approximation of the ground projection

The proof of Proposition 10.2 (`prop:amplification`) uses the dynamics of the Hamiltonian at one
point only. It needs an operator `L` on the graph neighborhood `N_{2r}(S₀)` which takes the
vector `ζ = B (Ω ⊗ ξ)`, with `B` a column operator on `S₀` of norm at most
`M₀ = e^{(𝓘 + 3w)/2}`, close to its ground component, and whose adjoint nearly fixes `Ω`. The
manuscript obtains `L` from the clocks of the time-filtered constraints; the frustration-free
note obtains it from the sweep of the range projections. This module proves that such an `L`
gives the conclusion of Proposition 10.2.

## Main statements

* `TNLean.PEPS.AreaLaw.amplifiedEstimate_of_approximate_groundProjection`.

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*, September 24, 2026,
  Proposition 10.2 (`prop:amplification`), `09-amplification.tex`, lines 298–364 and 501–576.
  Source revision: `openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
* Reading note *Entanglement across a cut in two-dimensional frustration-free ground states*,
  November 18, 2026, `docs/audits/2026-11-18_finite_range_frustration_free_area_law.tex`,
  Section "Amplification with the original frustration-free terms".

Independently formalized from the manuscript; no upstream Lean proof text is reused.
-/

@[expose] public section

open Matrix QuantumCircuit ManyBody
open scoped Kronecker Matrix.Norms.L2Operator

namespace TNLean.PEPS.AreaLaw

/-- The core `A ∩ T` lies in the collar `A ∩ T_L`. -/
theorem filter_mem_subset_collarPart {Λ : Finset (ℤ × ℤ)} (A : Finset ↥Λ) (T : Finset (ℤ × ℤ))
    (n : ℕ) : (A.filter fun x ↦ x.val ∈ T) ⊆ collarPart A T n := by
  intro x hx
  simp only [Finset.mem_filter] at hx ⊢
  refine ⟨hx.1, mem_ambientDilation_iff.mpr ⟨x.val, hx.2, ?_, ?_, ?_, ?_⟩⟩ <;> omega

/-- The Kronecker product is linear in its first factor: the case of a difference. -/
theorem _root_.Matrix.sub_kronecker {l m n p : Type*} (A B : Matrix l m ℂ) (C : Matrix n p ℂ) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext i j
  simp only [kroneckerMap_apply, Matrix.sub_apply, sub_mul]

/-- **Amplification from a local approximation of the ground projection.** Let `Ω` be a gapped
ground vector satisfying the collar estimate at the scale `n`, with `X = A ∩ T` and
`S₀ = A ∩ T_L`, and put `𝓘 = I_Ω(X : Λ ∖ S₀)`, `M₀ = exp ((𝓘 + 3 n^(3/5)) / 2)` and
`ε = n^(-4(M+2))`. Suppose that for every finite auxiliary system, every operator `B` on the
sites and this system, whose blocks act on `S₀` and with `‖B‖ ≤ M₀`, and every unit vector `ξ`
of the system, the vector `ζ = B (Ω ⊗ ξ)`, if of norm at most `M₀`, has an operator `L` on
`N_{2r}(S₀)` with
`‖(L ⊗ 1) ζ - (|Ω⟩⟨Ω| ⊗ 1) ζ‖ ≤ 3ε` and `‖Lᴴ Ω - Ω‖ ≤ ε`. Then the amplified estimate holds with
the radius `r`. Source: `09-amplification.tex`, lines 298–364 (the restoring operator) and
501–576 (the polar correction and the entropy comparison). -/
theorem amplifiedEstimate_of_approximate_groundProjection {q R : ℕ} (hq : 1 ≤ q)
    {J Δ C₀ C : ℝ} (hJ : 0 ≤ J) (hΔ : 0 < Δ) (hC₀ : 0 ≤ C₀) {M n : ℕ} (hn1 : 1 ≤ n)
    (hnN : typicalProjectionThreshold q R J Δ C₀ (4 * (M + 2)) ≤ n)
    (hnC : Exponents.collarRadiusThreshold C 1 ≤ n) (hC : 8 * √9 * (1 + C₀ * Real.log q) ≤ C)
    {Λ : Finset (ℤ × ℤ)} {h : PlaneInteraction Λ q R} (hh : ∀ X, (h.term X).IsHermitian)
    (hhJ : ∀ X, ‖h.term X‖ ≤ J) {E₀ : ℝ} {Ω : EuclideanSpace ℂ (↥Λ → Fin q)} (hΩ : ‖Ω‖ = 1)
    (hgap : IsGapped h.hamiltonian E₀ Δ)
    (hspan : groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω}) {A : Finset ↥Λ}
    {T : Finset (ℤ × ℤ)} (hcol : CollarEstimate Ω A T n C₀) {r : ℕ}
    (hr : (r : ℝ) ≤ C * (n : ℝ) ^ (Exponents.radiusExponent : ℝ))
    (hL : let X := A.filter fun x ↦ x.val ∈ T
      let M₀ := Real.exp ((regionMutualInformation Ω X (collarPart A T n)ᶜ +
        3 * (n : ℝ) ^ ((3 : ℝ) / 5)) / 2)
      let ε : ℝ := ((n : ℝ) ^ (4 * (M + 2)))⁻¹
      ∀ (S : Type) [Fintype S] [DecidableEq S]
        (B : Matrix ((↥Λ → Fin q) × S) ((↥Λ → Fin q) × S) ℂ) (ξ : S → ℂ),
        (∀ x y, (Matrix.of fun σ τ ↦ B (σ, x) (τ, y)) ∈
          supportedOperators (fun _ ↦ Fin q) (collarPart A T n)) →
        ‖B‖ ≤ M₀ → ‖WithLp.toLp 2 ξ‖ = 1 →
        let ζ := B *ᵥ fun c ↦ Ω c.1 * ξ c.2
        ‖WithLp.toLp 2 ζ‖ ≤ M₀ →
        ∃ L ∈ supportedOperators (fun _ ↦ Fin q)
            (graphNeighborhood (planeDomainGraph Λ) (collarPart A T n) (2 * r)),
          ‖WithLp.toLp 2 ((L ⊗ₖ (1 : Matrix S S ℂ)) *ᵥ ζ -
            (vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)) ⊗ₖ
              (1 : Matrix S S ℂ)) *ᵥ ζ)‖ ≤ 3 * ε ∧
          ‖WithLp.toLp 2 (Lᴴ *ᵥ WithLp.ofLp Ω) - Ω‖ ≤ ε) :
    AmplifiedEstimate Ω A T n M C := by
  obtain ⟨-, hXcut, hScut, hYcut, hcard⟩ := hcol
  refine ⟨r, hr, fun X' hX' Jset hJset ↦ ?_,
    graphNeighborhood_collar_subset_of_threshold_le C hnC r hr Λ A T⟩
  have : NeZero q := ⟨by omega⟩
  dsimp only at hL
  -- The regions `X`, `Y = S₀ ∖ X` and `S₀ = X ∪ Y`.
  have hXS := filter_mem_subset_collarPart A T n
  generalize (A.filter fun x ↦ x.val ∈ T) = X at *
  generalize collarPart A T n = S₀ at *
  obtain ⟨Y, hXY, rfl⟩ : ∃ Y, Disjoint X Y ∧ S₀ = X ∪ Y :=
    ⟨S₀ \ X, Finset.disjoint_sdiff, (Finset.union_sdiff_of_subset hXS).symm⟩
  rw [Finset.union_sdiff_cancel_left hXY] at hYcut
  set K := 4 * (M + 2) with hKdef
  set w : ℝ := (n : ℝ) ^ ((3 : ℝ) / 5)
  set ε : ℝ := ((n : ℝ) ^ K)⁻¹
  have hε0 : 0 ≤ ε := by positivity
  have hε1 : ε ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hn1))
  -- The typical projections and the restoring operator, with the ancillas as spectators.
  have hfail := typicalProjectors_three_cuts_of_threshold_le hq R hJ hΔ hC₀ K n hnN Λ h hh hhJ
    E₀ Ω hΩ hgap hspan X Y (X ∪ Y) hXcut hYcut hScut
  let blank : RegionalConfiguration q X → ℂ := fun x ↦ if x = fun _ ↦ 0 then 1 else 0
  have hblank : ‖WithLp.toLp 2 blank‖ = 1 := norm_toLp_single_eq_one _
  let U := restoringEigenbasis Ω X
  let 𝒲 := restoringTransport Ω X Y hXY
  let p := (regionState_isHermitian X Ω).eigenvalues
  let E := Entropy.typicalSet p (regionEntropy Ω X) w
  let Tq := typicalProjection Λ q Ω Y w
  let Q := restoringCutProjection Ω X Y hXY w
  let ψ := restoringVector Ω X Y hXY
  let Rp := 𝒲 * Entropy.restoringGlobal E p blank blank Q Tq * 𝒲ᴴ
  let Bp := 𝒲 * Entropy.restoringColumnGlobal E p blank blank Q Tq * 𝒲ᴴ
  let φ := 𝒲 *ᵥ (Entropy.restoringCopy blank blank ψ).ofLp
  let η := 𝒲 *ᵥ (Entropy.restoringRestored p ψ).ofLp
  let ξ : RegionalConfiguration q X × RegionalConfiguration q X → ℂ :=
    fun c ↦ blank c.1 * (U *ᵥ blank) c.2
  obtain ⟨hφ1, hη1, hRn, hBn, hcol, hgr, hadj⟩ := restoringTransport_estimates Ω hΩ X Y hXY w
    ((n : ℝ) ^ (-(2 * K : ℝ))) (hfail X (by simp)).2.2.2 (hfail Y (by simp)).2.2.2
    (hfail (X ∪ Y) (by simp)).2.2.2 blank blank blank hblank hblank hblank
  replace hφ1 : ‖WithLp.toLp 2 φ‖ = 1 := hφ1
  replace hη1 : ‖WithLp.toLp 2 η‖ = 1 := hη1
  replace hcol : Rp *ᵥ φ = Bp *ᵥ fun c ↦ Ω c.1 * ξ c.2 := hcol
  rw [sqrt_rpow_neg_two_mul] at hadj
  have hξ : ‖WithLp.toLp 2 ξ‖ = 1 := by
    refine (EuclideanSpace.norm_vecKron (WithLp.toLp 2 blank) (WithLp.toLp 2 (U *ᵥ blank))).trans ?_
    rw [norm_toLp_mulVec_of_conjTranspose_mul_self (restoringEigenbasis_unitary Ω X).2, hblank,
      mul_one]
  -- The supports of `B₀` and `R₀`.
  obtain ⟨PB, AB, hPB, hBsum⟩ :=
    restoringTransport_restoringColumnGlobal_eq_sum Ω X Y hXY E p blank blank Q Tq
  obtain ⟨PR, hPR, hRsum⟩ :=
    restoringTransport_restoringGlobal_eq_sum Ω X Y hXY E p blank blank Q Tq
  have hζn : ‖WithLp.toLp 2 (Rp *ᵥ φ)‖ ≤ Real.exp ((regionMutualInformation Ω X (X ∪ Y)ᶜ +
      3 * w) / 2) := by
    have h := Rp.l2_opNorm_mulVec (WithLp.toLp 2 φ)
    rw [hφ1, mul_one] at h
    exact h.trans hRn
  obtain ⟨L, hLsupp, hLζ, hLΩ⟩ := hL _ Bp ξ (fun x y ↦ by
      rw [show Bp = _ from hBsum]
      exact block_mem_supportedOperators_of_eq_sum _ hPB AB x y) hBn hξ (hcol ▸ hζn)
  rw [← hcol] at hLζ
  -- The local operator `R' = (L ⊗ 1) R₀` on the enlarged sites and its unitary correction.
  set I₂ := (1 : Matrix (RegionalConfiguration q X × RegionalConfiguration q X)
    (RegionalConfiguration q X × RegionalConfiguration q X) ℂ)
  replace hgr : ‖WithLp.toLp 2 ((vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)) ⊗ₖ I₂) *ᵥ
    (Rp *ᵥ φ))‖ ≤ 1 := hgr
  replace hadj : ‖WithLp.toLp 2 (((L ⊗ₖ I₂) * Rp)ᴴ *ᵥ η) - WithLp.toLp 2 φ‖ ≤
    3 * ε + ‖WithLp.toLp 2 (Lᴴ *ᵥ WithLp.ofLp Ω) - Ω‖ := hadj L
  set N := graphNeighborhood (planeDomainGraph Λ) (X ∪ Y) (2 * r)
  have hSN : X ∪ Y ⊆ N := subset_graphNeighborhood
  let sp := ancillaSplit q X
  have hvec (B : Matrix ((↥Λ → Fin q) × (RegionalConfiguration q X × RegionalConfiguration q X))
      ((↥Λ → Fin q) × (RegionalConfiguration q X × RegionalConfiguration q X)) ℂ)
      (v : (↥Λ → Fin q) × (RegionalConfiguration q X × RegionalConfiguration q X) → ℂ) :
      B.submatrix sp sp *ᵥ (v ∘ sp) = (B *ᵥ v) ∘ sp := by
    rw [submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  have hnorm (v : (↥Λ → Fin q) × (RegionalConfiguration q X × RegionalConfiguration q X) → ℂ) :
      ‖WithLp.toLp 2 (v ∘ sp)‖ = ‖WithLp.toLp 2 v‖ := EuclideanSpace.norm_toLp_comp_equiv sp v
  have hsupp : ((L ⊗ₖ I₂) * Rp).submatrix sp sp ∈ supportedOperators (fun _ ↦ Fin q)
      (N.disjSum (Finset.univ.disjSum ∅) : Finset (AncillaSites Λ X)) := by
    rw [← submatrix_mul_equiv _ _ _ sp]
    refine mul_mem (kronecker_one_submatrix_ancillaSplit_mem_supportedOperators hLsupp) ?_
    rw [show Rp = _ from hRsum]
    exact supportedOperators_mono (Finset.coe_subset.mpr (Finset.disjSum_mono hSN le_rfl))
      (sum_kronecker_submatrix_ancillaSplit_mem_supportedOperators E hPR _)
  obtain ⟨V, hVsupp, hVunit, hVerr⟩ := exists_supported_unitary_sub_le _ hsupp
    (φ := φ ∘ sp) (η := η ∘ sp) (a := 4 * ε) (b := 3 * ε) ((hnorm _).trans hφ1)
    ((hnorm _).trans hη1)
    (by
      rw [conjTranspose_submatrix, hvec, ← WithLp.toLp_sub]
      refine (hnorm (((L ⊗ₖ I₂) * Rp)ᴴ *ᵥ η - φ)).trans_le ?_
      rw [WithLp.toLp_sub]
      linarith only [hadj, hLΩ])
    (by
      rw [hvec, hnorm, ← mulVec_mulVec]
      have htri := norm_add_le (WithLp.toLp 2 ((L ⊗ₖ I₂) *ᵥ (Rp *ᵥ φ) -
        (vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)) ⊗ₖ I₂) *ᵥ (Rp *ᵥ φ)))
        (WithLp.toLp 2 ((vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)) ⊗ₖ I₂) *ᵥ (Rp *ᵥ φ)))
      rw [← WithLp.toLp_add, sub_add_cancel] at htri
      linarith only [htri, hLζ, hgr])
  -- The entropy comparison on the enlarged sites.
  have hδ : ‖WithLp.toLp 2 (V *ᵥ (φ ∘ sp)) - WithLp.toLp 2 (η ∘ sp)‖ ≤
      9 * (n : ℝ) ^ (-(K : ℝ) / 2) := by
    rw [← sqrt_inv_pow_eq_rpow]
    exact hVerr.trans (unitary_error_le hε0 hε1)
  have hdim : (X.card : ℝ) * Real.log q ≤ C₀ * Real.log q * (n : ℝ) ^ 2 := by
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Finset.card_le_card hXS)).trans hcard)
      (Real.log_nonneg (by exact_mod_cast hq))
  exact (mutualInformation_le_of_ancilla_unitary hΩ hXY (hXS.trans hSN) hJset hblank hblank
    hφ1 hη1 hVsupp hVunit hn1 le_rfl hδ hdim X' hX').trans
      (mul_le_mul_of_nonneg_right hC (by positivity))

end TNLean.PEPS.AreaLaw
