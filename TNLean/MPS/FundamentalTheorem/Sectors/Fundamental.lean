/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.BNTPresentation.LeftCanonical
import QICLean.Algebra.Unitary.IsometricFrameEmbedding
import TNLean.MPS.FundamentalTheorem.Sectors.Presentation
import TNLean.MPS.Transfer.Irreducible.UnitaryGauge
import TNLean.MPS.Tensor.DirectSum.MatchedBlocks
import TNLean.MPS.FundamentalTheorem.Sectors.CoeffIdentity
import TNLean.MPS.Tensor.BondReindex
import TNLean.MPS.Tensor.Gauge.CoisometryGauge
import TNLean.MPS.Transfer.Spectrum.GaugePhase
import QICLean.Analysis.Order.ComplexPhasePositivity

/-!
# The Fundamental Theorem with unitary similarities

Let `P` and `Q` be sector decompositions whose basis tensors are left-canonical and form a basis
of normal tensors.

* If their matrix product vectors are eventually proportional, the similarities that match the basis
  tensors in `fundamentalTheorem_proportional_of_isBNTSectorPresentation` can be taken unitary
  (`fundamentalTheorem_proportional_canonicalForm_unitary`).
* If the vectors are equal, the assembled tensors are related by one unitary similarity
  (`fundamentalTheorem_equal_canonicalForm_unitary`).

**Local fix (nonzero coefficients):** The canonical-form data used throughout this module list only
nonzero block coefficients, following the convention documented in
`docs/paper-gaps/cpsv16_bnt_uniqueness_zero_coefficient.tex`.

## References

* arXiv:1606.00608, Theorem 2.10 and Corollary 2.11, lines 349--361; Appendix MPV, lines
  1167--1199.
* arXiv:2011.12127, Theorem 4.4 and Corollary 4.5.
-/

@[expose] public section

open MPTensor

open scoped Matrix
open Filter

namespace MPSTensor

variable {α : Type*} [Fintype α] {P Q : SectorDecomposition α}

/-- Matched basis tensors that are left-canonical are related by a unitary similarity with the
same phase. -/
private lemma exists_unitary_conj_of_conj
    (hP : IsLeftCanonicalBNTPresentation P) (hQ : IsLeftCanonicalBNTPresentation Q)
    {j : Fin P.basisCount} {k : Fin Q.basisCount} (h : P.basisDim j = Q.basisDim k) {ζ : ℂ}
    (hζ : ‖ζ‖ = 1) {X : GL (Fin (Q.basisDim k)) ℂ}
    (hX : ∀ i, Q.basis k i = ζ • ((X : Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ) *
      (cast (congr_arg (fun n => MPTensor α (Fin n)) h) (P.basis j)) i *
      ((X⁻¹ : GL (Fin (Q.basisDim k)) ℂ) :
        Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ))) :
    ∃ U : Matrix.unitaryGroup (Fin (Q.basisDim k)) ℂ, ∀ i, Q.basis k i =
      ζ • ((U : Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ) *
        (cast (congr_arg (fun n => MPTensor α (Fin n)) h) (P.basis j)) i *
        (U : Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ)ᴴ) := by
  have : NeZero (Q.basisDim k) := ⟨(hQ.basis_dim_pos k).ne'⟩
  obtain ⟨U, -, -, -, -, hU⟩ := exists_unitaryConj_of_gaugePhase_data_of_leftCanonical_irreducible
    X ζ (Complex.ne_zero_of_norm_eq_one hζ) hX
    ((leftCanonical_cast_dim h (P.basis j)).2 (hP.basis_left_canonical j))
    (hQ.basis_left_canonical k)
    (hQ.basis_irreducible k)
  exact ⟨U, hU⟩

/-- **Proportional case with unitary similarities** (arXiv:1606.00608, Corollary A.6, lines
1197--1199).

If `P` and `Q` generate eventually proportional nonzero matrix product vectors, their basis tensors
are matched by a bijection, unit phases and unitary similarities. The vectors of matched basis
tensors differ by the powers of the phase, and the coefficients of matched sectors agree up to
these powers and one scalar `c N` common to all sectors.

arXiv:2011.12127, line 1905, normalizes `∑ i, A i * (A i)ᴴ = 1` instead of `∑ i, (A i)ᴴ * A i = 1`.
Transposing all matrices exchanges the two and reverses the chain, so the statements agree. -/
theorem fundamentalTheorem_proportional_canonicalForm_unitary
    (hP : IsLeftCanonicalBNTPresentation P) (hQ : IsLeftCanonicalBNTPresentation Q)
    (hProp : EventuallyNonzeroProportionalMPV₂ P.toTensor Q.toTensor) :
    ∃ (β : Fin Q.basisCount ≃ Fin P.basisCount)
      (hDim : ∀ k : Fin Q.basisCount, P.basisDim (β k) = Q.basisDim k)
      (ζ : Fin Q.basisCount → ℂ)
      (U : (k : Fin Q.basisCount) → Matrix.unitaryGroup (Fin (Q.basisDim k)) ℂ),
      (∀ k : Fin Q.basisCount, ‖ζ k‖ = 1) ∧
      (∀ (k : Fin Q.basisCount) (i : α),
        Q.basis k i =
          ζ k • ((U k : Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ) *
            (cast (congr_arg (fun n => MPTensor α (Fin n)) (hDim k)) (P.basis (β k))) i *
            (U k : Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ)ᴴ)) ∧
      (∀ (k : Fin Q.basisCount) (N : ℕ) (σ : Fin N → α),
        mpv (Q.basis k) σ = (ζ k) ^ N * mpv (P.basis (β k)) σ) ∧
      ∃ c : ℕ → ℂ, (∀ᶠ N in atTop, c N ≠ 0) ∧
        ∃ N₀ : ℕ, ∀ N > N₀, ∀ k : Fin Q.basisCount,
          P.coeff N (β k) = c N * (ζ k) ^ N * Q.coeff N k := by
  obtain ⟨β, hDim, ζ, X, hζ, hConj⟩ := 
    fundamentalTheorem_proportional_of_isBNTSectorPresentation hP.toIsBNTSectorPresentation
      hQ.toIsBNTSectorPresentation hProp
  choose U hU using fun k => exists_unitary_conj_of_conj hP hQ (hDim k) (hζ k) (hConj k)
  have hMpv := fun k N (σ : Fin N → α) => mpv_eq_pow_mul_of_cast_gaugePhase (hDim k) (hConj k) σ
  exact ⟨β, hDim, ζ, U, hζ, hU, hMpv,
    coeff_identity_via_matched_mpv_phase_proportional hP.eventually_li hProp β ζ hMpv⟩

/-- **Equal case with unitary similarities** (arXiv:1606.00608, Corollary A.6, lines 1197--1199,
with the direct-sum similarity of lines 1189--1192).

If `P` and `Q` generate the same matrix product vectors at every positive length, the matched
sectors, copies and weights are those of `ft_sector_data_of_isBNTSectorPresentation`, with unitary
similarities, and the assembled tensors have the same bond dimension and are related by one
unitary similarity. -/
theorem fundamentalTheorem_equal_canonicalForm_unitary
    (hP : IsLeftCanonicalBNTPresentation P) (hQ : IsLeftCanonicalBNTPresentation Q)
    (hEqual : SameMPV₂Pos P.toTensor Q.toTensor) :
    ∃ (β : Fin Q.basisCount ≃ Fin P.basisCount)
      (hDim : ∀ k : Fin Q.basisCount, P.basisDim (β k) = Q.basisDim k)
      (τ : (k : Fin Q.basisCount) → Fin (Q.copies k) ≃ Fin (P.copies (β k)))
      (ζ : Fin Q.basisCount → ℂ)
      (Ublock : (k : Fin Q.basisCount) → Matrix.unitaryGroup (Fin (Q.basisDim k)) ℂ)
      (hTotal : P.totalDim = Q.totalDim)
      (U : Matrix.unitaryGroup (Fin Q.totalDim) ℂ),
      (∀ k : Fin Q.basisCount, ‖ζ k‖ = 1) ∧
      (∀ (k : Fin Q.basisCount) (i : α), Q.basis k i =
        ζ k • ((Ublock k : Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ) *
          (cast (congr_arg (fun n => MPTensor α (Fin n)) (hDim k)) (P.basis (β k))) i *
          (Ublock k : Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ)ᴴ)) ∧
      (∀ (k : Fin Q.basisCount) (q : Fin (Q.copies k)),
        Q.weight k q = (ζ k)⁻¹ * P.weight (β k) (τ k q)) ∧
      (∀ i : α, Q.toTensor i =
        (U : Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ) *
          cast (by rw [hTotal] :
            Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ =
            Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ) (P.toTensor i) *
          (U : Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ)ᴴ) := by
  obtain ⟨β, hDim, τ, ζ, X, hζ, hConj, hWeight⟩ :=
    ft_sector_data_of_isBNTSectorPresentation hP.toIsBNTSectorPresentation
      hQ.toIsBNTSectorPresentation hEqual
  choose U hU using fun k => exists_unitary_conj_of_conj hP hQ (hDim k) (hζ k) (hConj k)
  obtain ⟨hTotal, Y, hY, hGlobal⟩ := SectorDecomposition.exists_conj_toTensor_of_matched_weights
    β hDim τ ζ (fun k => Complex.ne_zero_of_norm_eq_one (hζ k)) (fun k => unitaryGL (U k)) hU
    hWeight
  have hY := hY fun k => (U k).property
  refine ⟨β, hDim, τ, ζ, U, hTotal, ⟨_, hY⟩, hζ, hU, hWeight, fun i => ?_⟩
  rw [hGlobal i, Matrix.coe_gl_inv_eq_conjTranspose_of_mem_unitaryGroup Y hY]

end MPSTensor
