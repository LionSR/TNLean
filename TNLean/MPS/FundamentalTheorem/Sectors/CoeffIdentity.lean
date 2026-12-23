/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.CanonicalForm.BNT.Basic
import TNLean.MPS.CanonicalForm.BNTPresentation.LeftCanonical

/-!
# Coefficients of matched sectors

Let `β` match the basis tensors of two left-canonical bases of normal tensors, with
`mpv (Q.basis k) σ = ζ_k ^ N * mpv (P.basis (β k)) σ`.

* The phases have modulus one (`IsLeftCanonicalBNTPresentation.norm_phase_of_matched_mpv`).
* At a length where the states of `P` are linearly independent, a relation
  `mpv P.toTensor σ = c * mpv Q.toTensor σ` forces
  `P.coeff N (β k) = c * ζ_k ^ N * Q.coeff N k`
  (`single_length_coeff_identity_of_linearIndependent`).
* Hence equal matrix product vectors give `P.coeff N (β k) = ζ_k ^ N * Q.coeff N k` from some length
  on (`coeff_identity_via_matched_mpv_phase`), and proportional ones the same identity with one
  scalar `c N` for all sectors (`coeff_identity_via_matched_mpv_phase_proportional`).

## References

* arXiv:1606.00608, Appendix MPV, lines 1182--1188.
* arXiv:2011.12127, Definition 4.2, lines 1846--1850, and lines 1864--1884.
-/

open MPTensor

open Filter Topology

/- These `simp` lemmas search for an `IsEmpty` instance on every index type they meet, which
dominates the elaboration of this file. -/
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero IsEmpty.exists_iff IsEmpty.forall_iff
  Matrix.trace_eq_zero_of_isEmpty Matrix.dotProduct_of_isEmpty

namespace MPSTensor

variable {α : Type*} {P Q : SectorDecomposition α}

/-- **Unit phase of matched normalized basis tensors.**

If the matrix product vectors of two normalized basis tensors differ by the powers of `ζ`, then
`‖ζ‖ = 1`, because both self-overlaps tend to one. This closes the argument of arXiv:1606.00608,
lines 1080--1097, for normal tensors. -/
theorem IsLeftCanonicalBNTPresentation.norm_phase_of_matched_mpv [Fintype α]
    (hP : IsLeftCanonicalBNTPresentation P) (hQ : IsLeftCanonicalBNTPresentation Q)
    {j : Fin P.basisCount} {k : Fin Q.basisCount} {ζ : ℂ}
    (hmpv : ∀ (N : ℕ), 0 < N → ∀ σ : Fin N → α,
      mpv (Q.basis k) σ = ζ ^ N * mpv (P.basis j) σ) :
    ‖ζ‖ = 1 :=
  norm_eq_one_of_selfOverlap_scale_pos
    (by simpa using (hP.basis_normalized_self_overlap j).norm)
    (by simpa using (hQ.basis_normalized_self_overlap k).norm)
    (mpvOverlap_self_scale_of_mpv_eq_pow_mul_pos hmpv)

/-- **Coefficient identity at one length** (arXiv:1606.00608, Appendix MPV, lines 1187--1188).

At a length `N` where the states of the basis tensors of `P` are linearly independent, the
relations `V^(N)(P) = c V^(N)(Q)` and `V^(N)(Q_k) = ζ_k ^ N V^(N)(P_{β k})` give
`P.coeff N (β k) = c * ζ_k ^ N * Q.coeff N k`. -/
theorem single_length_coeff_identity_of_linearIndependent [Finite α]
    (β : Fin Q.basisCount ≃ Fin P.basisCount) (ζ : Fin Q.basisCount → ℂ) (N : ℕ) (c : ℂ)
    (hLI : LinearIndependent ℂ fun j => mpvState (P.basis j) N)
    (hProp : ∀ σ : Fin N → α, mpv P.toTensor σ = c * mpv Q.toTensor σ)
    (hMpv : ∀ k (σ : Fin N → α), mpv (Q.basis k) σ = ζ k ^ N * mpv (P.basis (β k)) σ)
    (k : Fin Q.basisCount) :
    P.coeff N (β k) = c * ζ k ^ N * Q.coeff N k := by
  have hState l : mpvState (Q.basis l) N = ζ l ^ N • mpvState (P.basis (β l)) N :=
    PiLp.ext fun σ => by simpa using hMpv l σ
  have h : mpvState P.toTensor N = c • mpvState Q.toTensor N :=
    PiLp.ext fun σ => by simpa using hProp σ
  rw [P.mpvState_toTensor_eq_sum_coeff, Q.mpvState_toTensor_eq_sum_coeff, ← β.sum_comp,
    Finset.smul_sum] at h
  refine (hLI.comp β β.injective).eq_coords_of_eq (f := fun k => P.coeff N (β k))
    (g := fun k => c * ζ k ^ N * Q.coeff N k) (h.trans (Finset.sum_congr rfl fun l _ => ?_)) k
  rw [hState, smul_smul, smul_smul, Function.comp, mul_right_comm, mul_assoc]

variable [Fintype α]

/-- **Coefficient identity for equal matrix product vectors** (arXiv:1606.00608, Appendix MPV,
lines 1187--1188). -/
theorem coeff_identity_via_matched_mpv_phase
    (hP : IsLeftCanonicalBNTPresentation P) (hEqual : SameMPV₂Pos P.toTensor Q.toTensor)
    (β : Fin Q.basisCount ≃ Fin P.basisCount) (ζ : Fin Q.basisCount → ℂ)
    (hζ_mpv : ∀ (k : Fin Q.basisCount) (N : ℕ), 0 < N → ∀ σ : Fin N → α,
      mpv (Q.basis k) σ = (ζ k) ^ N * mpv (P.basis (β k)) σ) :
    ∀ k : Fin Q.basisCount, ∃ N₀, ∀ N > N₀,
      P.coeff N (β k) = (ζ k) ^ N * Q.coeff N k := by
  obtain ⟨N₀, hLI⟩ := hP.eventually_li
  exact fun k => ⟨N₀, fun N hN => by
    simpa using single_length_coeff_identity_of_linearIndependent β ζ N 1 (hLI N hN)
      (by simpa using hEqual N (by omega)) (fun l => hζ_mpv l N (by omega)) k⟩

/-- **Coefficient identity for proportional matrix product vectors.**

The coefficients of matched sectors agree up to the powers of the phases and one scalar `c N`,
common to all sectors: it is the proportionality constant of the two vectors at length `N`
(arXiv:1606.00608, lines 1167--1170).

This is the complete conclusion on coefficients under the proportional hypothesis. In general
`c N` is not of the form `ξ ^ N`: if `C` is a normalized normal tensor, then `P = C ⊕ (1/2) C` and
`Q = C ⊕ (1/3) C` have proportional matrix product vectors with
`c N = (1 + 2⁻ᴺ) / (1 + 3⁻ᴺ)`. The copy weights therefore match only under a further hypothesis,
as in `ft_sector_bnt_proportional_global_gauge_of_coeff_identity`; see
`docs/paper-gaps/cpsv16_proportional_length_scalar_gap.tex`. -/
theorem coeff_identity_via_matched_mpv_phase_proportional
    (hP : IsLeftCanonicalBNTPresentation P)
    (hProp : EventuallyNonzeroProportionalMPV₂ P.toTensor Q.toTensor)
    (β : Fin Q.basisCount ≃ Fin P.basisCount) (ζ : Fin Q.basisCount → ℂ)
    (hζ_mpv : ∀ (k : Fin Q.basisCount) (N : ℕ) (σ : Fin N → α),
      mpv (Q.basis k) σ = (ζ k) ^ N * mpv (P.basis (β k)) σ) :
    ∃ c : ℕ → ℂ, (∀ᶠ N in atTop, c N ≠ 0) ∧
      ∃ N₀, ∀ N > N₀, ∀ k : Fin Q.basisCount,
        P.coeff N (β k) = c N * (ζ k) ^ N * Q.coeff N k := by
  obtain ⟨c, hc⟩ := Filter.Eventually.choice hProp
  obtain ⟨N₁, hLI⟩ := hP.eventually_li
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1 hc
  exact ⟨c, hc.mono fun _ h => h.1, max N₁ N₂, fun N hN =>
    single_length_coeff_identity_of_linearIndependent β ζ N (c N) (hLI N (by omega))
      (hN₂ N (by omega)).2 fun k => hζ_mpv k N⟩

end MPSTensor
