/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.CanonicalForm.BNTPresentation.SectorOverlap
import TNLean.MPS.Transfer.Spectrum.GaugePhase
import TNLean.MPS.FundamentalTheorem.Sectors.CoeffIdentity

/-!
# Matching the basis tensors of two proportional canonical forms

Let `P` and `Q` be left-canonical bases of normal tensors whose assembled tensors generate
eventually proportional nonzero matrix product vectors.

* Two basis tensors whose overlap does not decay have the same bond dimension and are related by a
  similarity and a phase (`dim_and_gaugePhase_of_nondecaying_overlap`).
* Every basis tensor of `P` has a non-decaying overlap with some basis tensor of `Q`
  (`exists_nondecaying_overlap_of_eventuallyProportional`): otherwise its state, those of the
  other basis tensors with decaying overlaps and those of `Q` are eventually linearly independent,
  and comparing coefficients makes its coefficient vanish at every large length.
* The resulting maps between the two bases are injective, hence bijective
  (`fundamentalTheorem_proportional_canonicalForm`).

## References

* arXiv:1606.00608, Theorem 2.10, lines 349--352 and 1167--1170, with the proof at line 1182.
* arXiv:2011.12127, Theorem 4.4, lines 1891--1894.
-/

open MPTensor

open scoped Matrix
open Filter Topology

namespace MPSTensor

variable {α : Type*} [Fintype α] {P Q : SectorDecomposition α}

/-- Basis tensors whose overlap does not decay have the same bond dimension and are related by a
similarity and a phase. -/
theorem dim_and_gaugePhase_of_nondecaying_overlap
    (hP : IsLeftCanonicalBNTPresentation P) (hQ : IsLeftCanonicalBNTPresentation Q)
    {j : Fin P.basisCount} {k : Fin Q.basisCount}
    (hnd : ¬ Tendsto (fun N : ℕ => mpvOverlap (P.basis j) (Q.basis k) N) atTop (𝓝 0)) :
    ∃ h : P.basisDim j = Q.basisDim k, GaugePhaseEquiv
      (cast (congr_arg (fun n => MPTensor α (Fin n)) h) (P.basis j)) (Q.basis k) := by
  have : NeZero (P.basisDim j) := ⟨(hP.basis_dim_pos j).ne'⟩
  have : NeZero (Q.basisDim k) := ⟨(hQ.basis_dim_pos k).ne'⟩
  have hDim : P.basisDim j = Q.basisDim k := by
    by_contra hne
    exact hnd (mpvOverlap_tendsto_zero_of_dim_ne_of_irreducible_TP _ _
      (hP.basis_irreducible j) (hQ.basis_irreducible k)
      (hP.basis_left_canonical j) (hQ.basis_left_canonical k) hne)
  refine ⟨hDim, ?_⟩
  by_contra hNot
  exact hnd (mpvOverlap_tendsto_zero_of_not_gaugePhaseEquiv_cast_left_of_irreducible_TP
    (hdim := hDim) (hA_irr := hP.basis_irreducible j) (hB_irr := hQ.basis_irreducible k)
    (hA_norm := hP.basis_left_canonical j) (hB_norm := hQ.basis_left_canonical k) (hNot := hNot))

/-- At most one basis tensor of `P` has a non-decaying overlap with a given basis tensor of
`Q`. -/
private lemma eq_of_nondecaying_overlap
    (hP : IsLeftCanonicalBNTPresentation P) (hQ : IsLeftCanonicalBNTPresentation Q)
    {j₁ j₂ : Fin P.basisCount} {k : Fin Q.basisCount}
    (h₁ : ¬ Tendsto (fun N : ℕ => mpvOverlap (P.basis j₁) (Q.basis k) N) atTop (𝓝 0))
    (h₂ : ¬ Tendsto (fun N : ℕ => mpvOverlap (P.basis j₂) (Q.basis k) N) atTop (𝓝 0)) :
    j₁ = j₂ := by
  by_contra hne
  obtain ⟨d₁, e₁⟩ := dim_and_gaugePhase_of_nondecaying_overlap hQ hP
    fun h => h₁ (tendsto_mpvOverlap_zero_swap _ _ h)
  obtain ⟨d₂, e₂⟩ := dim_and_gaugePhase_of_nondecaying_overlap hQ hP
    fun h => h₂ (tendsto_mpvOverlap_zero_swap _ _ h)
  exact hP.basis_distinct j₁ j₂ hne (d₁.symm.trans d₂)
    (gaugePhaseEquiv_cast_compose_via_centre d₁ d₂ e₁ e₂)

/-- Every basis tensor of `P` has a non-decaying overlap with some basis tensor of `Q`
(arXiv:1606.00608, Appendix MPV, line 1182). -/
theorem exists_nondecaying_overlap_of_eventuallyProportional
    (hP : IsLeftCanonicalBNTPresentation P) (hQ : IsLeftCanonicalBNTPresentation Q)
    (hProp : EventuallyNonzeroProportionalMPV₂ P.toTensor Q.toTensor) (j : Fin P.basisCount) :
    ∃ k : Fin Q.basisCount,
      ¬ Tendsto (fun N : ℕ => mpvOverlap (P.basis j) (Q.basis k) N) atTop (𝓝 0) := by
  refine P.exists_rel_of_mpvState_eq_sum (p := 1)
    (fun j k => ¬ Tendsto (fun N : ℕ => mpvOverlap (P.basis j) (Q.basis k) N) atTop (𝓝 0))
    (fun N k => mpvState (Q.basis k) N) (fun j k hk N _ => ?_) one_pos ?_ ?_ j
  · obtain ⟨hDim, X, ζ, hζ, hConj⟩ := dim_and_gaugePhase_of_nondecaying_overlap hP hQ hk
    exact ⟨(ζ ^ N)⁻¹, PiLp.ext fun σ => by
      simp only [mpvState_apply, PiLp.smul_apply, smul_eq_mul,
        mpv_eq_pow_mul_of_cast_gaugePhase hDim hConj σ, inv_mul_cancel_left₀ (pow_ne_zero N hζ)]⟩
  · exact (hP.combined_family_eventually_li hQ (Subtype.val_injective (p := fun j => ∀ k, ¬ ¬
      Tendsto (fun N : ℕ => mpvOverlap (P.basis j) (Q.basis k) N) atTop (𝓝 0)))
      fun j k => not_not.1 (j.property k)).mono fun _ h _ => h
  · refine hProp.mono fun N ⟨c, _, hEq⟩ => ⟨fun k => c * Q.coeff N k, ?_⟩
    have h : mpvState P.toTensor N = c • mpvState Q.toTensor N :=
      PiLp.ext fun σ => by simpa using hEq σ
    simp only [h, Q.mpvState_toTensor_eq_sum_coeff, Finset.smul_sum, smul_smul]

/-- **Fundamental Theorem, proportional case, for left-canonical bases of normal tensors**
(arXiv:1606.00608, Theorem 2.10, lines 349--352 and 1167--1170, with the proof at line 1182;
arXiv:2011.12127, Theorem 4.4).

If the assembled tensors of `P` and `Q` generate eventually proportional nonzero matrix product
vectors, a bijection `β` matches the basis tensors, the matched bond dimensions agree, and
`Q_k^i = ζ_k X_k P_{β k}^i X_k⁻¹` with phases of modulus one. No relation between the copy weights
is claimed or assumed. -/
theorem fundamentalTheorem_proportional_canonicalForm
    (hP : IsLeftCanonicalBNTPresentation P) (hQ : IsLeftCanonicalBNTPresentation Q)
    (hProp : EventuallyNonzeroProportionalMPV₂ P.toTensor Q.toTensor) :
    ∃ (β : Fin Q.basisCount ≃ Fin P.basisCount)
      (hDim : ∀ k : Fin Q.basisCount, P.basisDim (β k) = Q.basisDim k)
      (ζ : Fin Q.basisCount → ℂ)
      (X : (k : Fin Q.basisCount) → GL (Fin (Q.basisDim k)) ℂ),
      (∀ k : Fin Q.basisCount, ‖ζ k‖ = 1) ∧
      ∀ (k : Fin Q.basisCount) (i : α),
        Q.basis k i =
          ζ k • ((X k : Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ) *
            (cast (congr_arg (fun n => MPTensor α (Fin n)) (hDim k)) (P.basis (β k))) i *
            (((X k)⁻¹ : GL (Fin (Q.basisDim k)) ℂ) :
              Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ)) := by
  obtain ⟨β, hβ⟩ := exists_equiv_of_forall_exists_rel
    (exists_nondecaying_overlap_of_eventuallyProportional hQ hP hProp.symm)
    (fun j => (exists_nondecaying_overlap_of_eventuallyProportional hP hQ hProp j).imp
      fun _ h h' => h (tendsto_mpvOverlap_zero_swap _ _ h'))
    (eq_of_nondecaying_overlap hQ hP)
    (fun h₁ h₂ => eq_of_nondecaying_overlap hP hQ
      (fun h => h₁ (tendsto_mpvOverlap_zero_swap _ _ h))
      (fun h => h₂ (tendsto_mpvOverlap_zero_swap _ _ h)))
  choose hDim hGPE using fun k => dim_and_gaugePhase_of_nondecaying_overlap hP hQ
    fun h => hβ k (tendsto_mpvOverlap_zero_swap _ _ h)
  choose X ζ _ hConj using hGPE
  exact ⟨β, hDim, ζ, X, fun k => hP.norm_phase_of_matched_mpv hQ fun _ _ =>
    mpv_eq_pow_mul_of_cast_gaugePhase (hDim k) (hConj k), hConj⟩

end MPSTensor
