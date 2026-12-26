/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPDO.RFP.ExactMarkovGibbs
public import TNLean.MPS.Operator.Boundary.ProjectionBoundary
import TNLean.MPS.MPDO.RFP.GibbsSupport
import TNLean.MPS.MPDO.CommutingForm.BondProductMPO
import TNLean.MPS.Operator.Product.OperatorProduct
import QICLean.Entropy.Relative.LiebTraceExponential
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Uniform MPO projections of an exact MPDO fixed point

Multiplying the normalized state by the inverse Gibbs operator gives
a periodic tensor times a single constant. Interpolation gives one
tensor and one virtual insertion for each coefficient, simultaneously
for all lengths at least two. See
`docs/new-results/exact-mpdo-rfp-markov-gibbs.tex`, Step 6.
-/

@[expose] public section

open Matrix ManyBody NormedSpace
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace MPOTensor

variable {d D N : ℕ} {M : MPOTensor d D}

private theorem exp_list_sum (l : List (ChainOperator d N))
    (h : ∀ A ∈ l, ∀ C ∈ l, Commute A C) :
    exp l.sum = (l.map exp).prod := by
  induction l with
  | nil => simp
  | cons A l ih =>
    have ht (C) (hC : C ∈ l) := h C (List.mem_cons_of_mem _ hC)
    rw [List.sum_cons, List.map_cons, List.prod_cons, Matrix.exp_add_of_commute,
      ih (fun C hC Z hZ ↦ ht C hC Z (List.mem_cons_of_mem _ hZ))]
    exact Commute.list_sum_right _ _ fun C hC ↦ h A List.mem_cons_self C
      (List.mem_cons_of_mem _ hC)

/-- The inverse Gibbs operator of a commuting bond has a periodic
representation of bond dimension `d * d`, including on the kernel. -/
theorem CommutingBond.exists_mpo_exp_hamiltonian (B : CommutingBond d) :
    ∃ T : MPOTensor d (d * d), ∀ N, ∀ hN : 2 ≤ N, mpo T N = exp (B.hamiltonian hN) := by
  let C : CommutingBond d := {
    bond := exp B.interaction
    bond_pos := B.interaction_isHermitian.posDef_exp.posSemidef
    bond_comm := by
      intro N hN i j
      have he (k : Fin N) :
          placeAlong (X := fun _ ↦ Fin d) (ringWindow hN k) (exp B.interaction) =
          exp (placeAlong (X := fun _ ↦ Fin d) (ringWindow hN k) B.interaction) :=
        placeAlong_exp _ _
      rw [he, he]
      exact ((B.interaction_commute hN i j).exp_left.exp_right).eq }
  obtain ⟨T, ht⟩ := C.exists_mpo_product
  refine ⟨T, fun N hN ↦ ?_⟩
  let f := fun i : Fin N ↦
    placeAlong (X := fun _ ↦ Fin d) (ringWindow hN i) B.interaction
  have hc : ∀ A ∈ List.ofFn f, ∀ Z ∈ List.ofFn f, Commute A Z := by
    intro A hA Z hZ
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hA
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hZ
    exact B.interaction_commute hN i j
  rw [ht N hN, CommutingBond.hamiltonian, ← List.sum_ofFn, exp_list_sum _ hc,
    List.map_ofFn, CommutingBond.product]
  simp only [C, CommutingBond.bondAt, f, Function.comp_def]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext i
  exact placeAlong_exp _ _

/-- Dimension of the direct sum of the first `r` positive powers of
the relative operator, where `D` is the input MPDO bond dimension. -/
abbrev projectionBondDim (d D r : ℕ) : ℕ :=
  ∑ j ∈ Finset.range r, (d * d * D) ^ (j + 1)

/-- **Uniform projection form of the exact fixed-point theorem.**
The interaction, coefficients, virtual dimensions, tensors and boundary
insertions are chosen before the length. Each coefficient selects the
same polynomial in the relative operator on every ring. Its probability
is also independent of the length and need not equal the coefficient. -/
theorem IsRFPViaTS.exists_markov_gibbs_mpo (h : IsRFPViaTS M)
    (hM : IsMPDO M) (ht : (mpo M 1).trace ≠ 0) :
    ∃ (H : ChainOperator d 2) (s : Finset ℝ) (p : s → ℝ)
      (T : s → MPOTensor d (projectionBondDim d D s.card))
      (X : s → Matrix (Fin (projectionBondDim d D s.card))
        (Fin (projectionBondDim d D s.card)) ℂ),
      H.IsHermitian ∧ s.Nonempty ∧ s.card ≤ d ∧ (∀ t ∈ s, 0 < t) ∧
      (∀ t, 0 < p t) ∧ ∑ t, p t = 1 ∧
      ∀ N : ℕ, ∀ hN : 2 ≤ N,
        let term := fun i : Fin N ↦
          placeAlong (X := fun _ ↦ Fin d) (ringWindow hN i) H
        let P := fun t : s ↦ mpoWithBoundary (T t) (X t) N
        (∀ i j, Commute (term i) (term j)) ∧
        (∀ t, IsOrthogonalProjection (P t)) ∧ (∀ t u, t ≠ u → P t * P u = 0) ∧
        (∀ t, Commute (P t) (∑ i, term i)) ∧
        (∀ t, trace (normalizedMPO M N * P t) = (p t : ℂ)) ∧
        (normalizedMPO_posSemidef M N (hM N (by omega))).supportProj = ∑ t : s, P t ∧
        normalizedMPO M N = exp (-(∑ i, term i)) * ∑ t : s, (t.val : ℂ) • P t := by
  obtain ⟨B, b⟩ := h.exists_endpointReference hM ht
  obtain ⟨s, p, hc, hp, hpos, he⟩ := b.exists_gibbs_projections h hM ht
  have hsum : ∑ t : s, p t = 1 := by
    obtain ⟨P, hP, ho, hcP, hpr, hρ⟩ := he 0
    rw [← Finset.sum_coe_sort s (fun t ↦ (t : ℂ) • P t)] at hρ
    have hσ := normalizedMPO_posSemidef M (0 + 2) (hM _ (by decide))
    have hu := normalizedMPO_trace M (0 + 2) (by rw [h.trace_mpo_eq (by decide)]; exact ht)
    have hsupport := hσ.supportProj_eq_sum_of_gibbs
      (fun t : s ↦ Complex.ofReal_ne_zero.mpr (hp t t.property).ne')
      (fun t ↦ hP t) (fun t u htu ↦ ho _ _ (fun e ↦ htu (Subtype.ext e))) (fun t ↦ hcP t) hρ
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_one, ← hu, ← hσ.mul_supportProj_self, hsupport,
      Matrix.mul_sum, trace_sum]
    exact Finset.sum_congr rfl fun t _ ↦ (hpr t t.property).symm
  have hs : s.Nonempty := by
    by_contra hn
    have : IsEmpty s := ⟨fun t ↦ hn ⟨t, t.property⟩⟩
    simp at hsum
  obtain ⟨R, hr⟩ := B.exists_mpo_exp_hamiltonian
  let z := (mpo M 1).trace⁻¹
  choose T X hTX using fun t : s ↦
    exists_mpoWithBoundary_projection (mulTensor R M) z t.property (hp t t.property).ne'
  refine ⟨B.interaction, s, fun t ↦ p t, T, X, B.interaction_isHermitian, hs, hc, hp,
    fun t ↦ hpos t t.property, hsum, ?_⟩
  intro N hN
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  obtain ⟨P, hP, ho, hcP, hpr, hρ⟩ := he n
  have hn : 2 ≤ n + 2 := by omega
  have hQ : z • mpo (mulTensor R M) (n + 2) = ∑ t ∈ s, (t : ℂ) • P t := by
    have hz : z • mpo M (n + 2) = normalizedMPO M (n + 2) := by
      rw [normalizedMPO, h.trace_mpo_eq (by omega)]
    rw [mpo_mulTensor, hr _ hn, ← Matrix.mul_smul, hz, hρ, ← Matrix.mul_assoc,
      ← Matrix.exp_add_of_commute _ _ (Commute.refl (B.hamiltonian hn)).neg_right,
      add_neg_cancel]
    simp
  have hT (t : s) : mpoWithBoundary (T t) (X t) (n + 2) = P t :=
    hTX t _ P hP ho hQ
  dsimp only
  simp_rw [hT]
  have horth (t u : s) (htu : t ≠ u) := ho t u (fun e ↦ htu (Subtype.ext e))
  rw [← Finset.sum_coe_sort s (fun t ↦ (t : ℂ) • P t)] at hρ
  refine ⟨B.interaction_commute hn, fun t ↦ hP t, horth, fun t ↦ hcP t,
    fun t ↦ hpr t t.property, ?_, hρ⟩
  exact PosSemidef.supportProj_eq_sum_of_gibbs _
    (fun t : s ↦ Complex.ofReal_ne_zero.mpr (hp t t.property).ne')
    (fun t ↦ hP t) horth (fun t ↦ hcP t) hρ

end MPOTensor
