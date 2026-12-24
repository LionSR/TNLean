/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Matrix.MatrixAux
public import QICLean.Channel.KrausMap.ProjectiveResolution
public import QICLean.Channel.KrausMap.SupportCompletion
public import TNLean.MPS.CanonicalForm.VerticalForm.VerticalCF

/-!
# Channels between the physical spaces of matched vertical decompositions

Let `M` and `N` be two matrix product operator tensors on the same bond space, with vertical
canonical decompositions into sectors `μ_i ⊗ M_i` and `ν_i ⊗ N_i`. If the sectors are matched so
that `N_i U_i = U_i M_i` with `U_i` unitary and `tr ν_i = tr μ_i`, then discarding the multiplicity
space of the first tensor, conjugating by `U_i` and preparing the density matrix `ν_i / tr ν_i` is a
trace-preserving completely positive map which takes the letters of the vertical tensor of `M` to
those of `N`.

## Main results

* `Matrix.exists_isChannel_of_orthogonal_isometries`: channels defined on the ranges of isometries
  with pairwise orthogonal ranges assemble to a channel on the whole matrix algebra.
* `CPSVVerticalDecomposition.Matched`: the matching of two vertical decompositions.
* `CPSVVerticalDecomposition.Matched.exists_isChannel`: the channel between two matched vertical
  decompositions.

## References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2017] arXiv:1606.00608, Appendix C.4,
  lines 2065--2085
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder

/-- **Channels on orthogonal sectors.** Let the isometries `V p` have pairwise orthogonal ranges,
and let `T p` be a channel on the matrix algebra of the domain of `V p`. Then some channel takes
`∑ p, V p * X p * (V p)ᴴ` to `∑ p, T p (X p)`: outside the ranges it prepares a fixed state. -/
theorem Matrix.exists_isChannel_of_orthogonal_isometries {α β ι : Type*} [Fintype α] [Fintype β]
    (hβ : Nonempty α → Nonempty β) [Fintype ι] {n : ι → Type*} [∀ p, Fintype (n p)]
    [∀ p, DecidableEq (n p)]
    (V : ∀ p, Matrix α (n p) ℂ) (hiso : ∀ p, (V p)ᴴ * V p = 1)
    (horth : ∀ p q, p ≠ q → (V p)ᴴ * V q = 0)
    (T : ∀ p, Matrix (n p) (n p) ℂ →ₗ[ℂ] Matrix β β ℂ) (hT : ∀ p, IsChannel (T p)) :
    ∃ Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ, IsChannel Φ ∧
      ∀ X : ∀ p, Matrix (n p) (n p) ℂ, Φ (∑ p, V p * X p * (V p)ᴴ) = ∑ p, T p (X p) := by
  classical
  cases isEmpty_or_nonempty α with
  | inl _ =>
    have hX : ∀ p (X : Matrix (n p) (n p) ℂ), X = 0 := fun p X ↦ by
      rw [← Matrix.one_mul X, ← hiso p]
      ext
      simp [Matrix.mul_apply]
    exact ⟨0, ⟨isCPMap_zero, fun X ↦ by simp [Matrix.trace]⟩, fun X ↦ by simp [hX _ (X _)]⟩
  | inr h =>
  have := hβ h
  let P := ∑ p, V p * (V p)ᴴ
  have hPV : ∀ p, P * V p = V p := fun p ↦ by
    simp only [P, Matrix.sum_mul, Matrix.mul_assoc]
    rw [Finset.sum_eq_single p (fun q _ hq ↦ by rw [horth q p hq, Matrix.mul_zero]) (by simp),
      hiso, Matrix.mul_one]
  have hPherm : P.IsHermitian := by
    simp [P, Matrix.IsHermitian, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul]
  have hVP : ∀ p, (V p)ᴴ * P = (V p)ᴴ := fun p ↦ by
    simpa [hPherm.eq] using congrArg Matrix.conjTranspose (hPV p)
  have hPidem : P * P = P := by
    change P * (∑ p, V p * (V p)ᴴ) = _
    simp only [Matrix.mul_sum, ← Matrix.mul_assoc, hPV]
    rfl
  let E : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ := ∑ p, T p ∘ₗ singleKrausMap (V p)ᴴ
  have hE : ∀ X, E X = ∑ p, T p ((V p)ᴴ * X * V p) := fun X ↦ by simp [E]
  have hcp : IsCPMap E :=
    Finset.sum_induction _ IsCPMap (fun _ _ ↦ IsCPMap.add) isCPMap_zero
      fun p _ ↦ (hT p).cp.comp (singleKrausMap_isCPMap _)
  have htr : ∀ X, (E X).trace = (P * X).trace := fun X ↦ by
    simp only [hE, Matrix.trace_sum, (hT _).tp _, P, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
  refine ⟨Matrix.supportCompletion E P (Matrix.faithfulDensity β),
    Matrix.supportCompletion_isChannel E P _ hcp hPherm hPidem htr
      (Matrix.faithfulDensity_posDef β).posSemidef (Matrix.faithfulDensity_trace β), fun X ↦ ?_⟩
  rw [Matrix.supportCompletion_apply_of_supported E P _ _ hPherm hPidem, hE]
  · refine Finset.sum_congr rfl fun p _ ↦ congrArg (T p) ?_
    simp only [Matrix.mul_sum, Matrix.sum_mul]
    rw [Finset.sum_eq_single p (fun q _ hq ↦ ?_) (by simp)]
    · rw [Matrix.mul_assoc, Matrix.mul_assoc, hiso, Matrix.mul_one, ← Matrix.mul_assoc, hiso,
        Matrix.one_mul]
    · simp [← Matrix.mul_assoc, horth p q hq.symm]
  · simp only [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPV, Matrix.mul_assoc _ _ P, hVP]

namespace MPOTensor

variable {α α' : Type*} [Fintype α] [DecidableEq α] [Fintype α'] [DecidableEq α'] {D : ℕ}
  {M : MPTensor (α × α) (Fin D)} {N : MPTensor (α' × α') (Fin D)}

/-- Two vertical canonical decompositions, of tensors with the same bond space, are *matched* if a
bijection of their normal tensors relates the tensors by unitaries, `N_i U_i = U_i M_i`, and the
traces of their multiplicity matrices agree.

Source: arXiv:1606.00608, Appendix C.4, lines 1995--2010 and 2048--2064. -/
def CPSVVerticalDecomposition.Matched (D₁ : CPSVVerticalDecomposition M)
    (D₂ : CPSVVerticalDecomposition N) : Prop :=
  ∃ f : Fin D₁.labelCount ≃ Fin D₂.labelCount, ∀ i,
    (∃ U : Matrix (Fin (D₂.bondDim (f i))) (Fin (D₁.bondDim i)) ℂ,
      U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ ∀ v, D₂.tensor (f i) v * U = U * D₁.tensor i v) ∧
    ∑ q, D₂.weight (f i) q = ∑ q, D₁.weight i q

variable {D₁ : CPSVVerticalDecomposition M} {D₂ : CPSVVerticalDecomposition N}

theorem CPSVVerticalDecomposition.Matched.symm (h : D₁.Matched D₂) : D₂.Matched D₁ := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f.symm, fun j ↦ ?_⟩
  obtain ⟨i, rfl⟩ := f.surjective j
  rw [f.symm_apply_apply]
  obtain ⟨⟨U, hU, hU', hint⟩, htr⟩ := hf i
  refine ⟨⟨Uᴴ, by simpa using hU', by simpa using hU, fun v ↦ ?_⟩, htr.symm⟩
  calc D₁.tensor i v * Uᴴ = Uᴴ * (U * D₁.tensor i v) * Uᴴ := by
        rw [← Matrix.mul_assoc, hU', Matrix.one_mul]
    _ = Uᴴ * D₂.tensor (f i) v := by
        rw [← hint, Matrix.mul_assoc, Matrix.mul_assoc, hU, Matrix.mul_one]

/-- **The channel between matched vertical decompositions.** If `M` and `N` have matched vertical
canonical decompositions, then a trace-preserving completely positive map takes the vertical tensor
of `M` to that of `N`.

Source: arXiv:1606.00608, Appendix C.4, lines 2065--2085. -/
theorem CPSVVerticalDecomposition.Matched.exists_isChannel (h : D₁.Matched D₂)
    (hα : Nonempty α → Nonempty α') :
    ∃ Φ : Matrix α α ℂ →ₗ[ℂ] Matrix α' α' ℂ, IsChannel Φ ∧
      ∀ v, Φ (verticalTensor M v) = verticalTensor N v := by
  obtain ⟨f, hf⟩ := h
  choose hU htr using hf
  choose U hUU hUU' hint using hU
  obtain ⟨V, hV, hVV, hrec⟩ := D₁.exists_sectors
  obtain ⟨W, hW, -, hrec'⟩ := D₂.exists_sectors
  have hpos : ∀ i, 0 < ∑ q, D₂.weight (f i) q := fun i ↦
    have : Nonempty (Fin (D₂.multiplicity (f i))) := ⟨⟨0, D₂.multiplicity_pos _⟩⟩
    Finset.sum_pos (fun q _ ↦ D₂.weight_pos _ q) Finset.univ_nonempty
  let T : (p : (i : Fin D₁.labelCount) × Fin (D₁.multiplicity i)) →
      Matrix (Fin (D₁.bondDim p.1)) (Fin (D₁.bondDim p.1)) ℂ →ₗ[ℂ] Matrix α' α' ℂ := fun p ↦
    ∑ r, (D₂.weight (f p.1) r / ∑ q, D₂.weight (f p.1) q) •
      singleKrausMap (W ⟨f p.1, r⟩ * U p.1)
  have hT : ∀ p X, T p X = ∑ r, (D₂.weight (f p.1) r / ∑ q, D₂.weight (f p.1) q) •
      (W ⟨f p.1, r⟩ * U p.1 * X * (W ⟨f p.1, r⟩ * U p.1)ᴴ) := fun p X ↦ by simp [T]
  have hchan : ∀ p, IsChannel (T p) := fun p ↦ by
    refine ⟨Finset.sum_induction _ IsCPMap (fun _ _ ↦ IsCPMap.add) isCPMap_zero fun r _ ↦ ?_,
      fun X ↦ ?_⟩
    · rw [Complex.eq_coe_norm_of_nonneg (div_nonneg (D₂.weight_pos _ r).le (hpos p.1).le)]
      exact (singleKrausMap_isCPMap _).smul_nonneg (norm_nonneg _)
    have hiso : ∀ r, (W ⟨f p.1, r⟩ * U p.1)ᴴ * (W ⟨f p.1, r⟩ * U p.1) = 1 := fun r ↦ by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (W _), hW,
        Matrix.one_mul, hUU']
    simp only [hT, Matrix.trace_sum, Matrix.trace_smul]
    simp only [fun r ↦ Matrix.trace_mul_cycle (W ⟨f p.1, r⟩ * U p.1) X (W ⟨f p.1, r⟩ * U p.1)ᴴ,
      hiso, smul_eq_mul, ← Finset.sum_mul, ← Finset.sum_div,
      div_self (hpos p.1).ne', one_mul]
  obtain ⟨Φ, hΦ, hΦT⟩ := Matrix.exists_isChannel_of_orthogonal_isometries hα V hV hVV T hchan
  refine ⟨Φ, hΦ, fun v ↦ ?_⟩
  rw [hrec, hΦT, hrec', Fintype.sum_sigma, Fintype.sum_sigma, ← f.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hterm : ∀ r, W ⟨f i, r⟩ * U i * D₁.tensor i v * (W ⟨f i, r⟩ * U i)ᴴ =
      W ⟨f i, r⟩ * D₂.tensor (f i) v * (W ⟨f i, r⟩)ᴴ := fun r ↦ by
    rw [Matrix.mul_assoc (W _), ← hint, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U i), hUU, Matrix.one_mul]
  have hTi : ∀ q, T ⟨i, q⟩ (D₁.weight i q • D₁.tensor i v) = D₁.weight i q •
      ∑ r, (D₂.weight (f i) r / ∑ q, D₂.weight (f i) q) •
        (W ⟨f i, r⟩ * D₂.tensor (f i) v * (W ⟨f i, r⟩)ᴴ) := fun q ↦ by
    rw [map_smul, hT]
    simp only [hterm]
  refine (Finset.sum_congr rfl fun q _ ↦ hTi q).trans ?_
  rw [← Finset.sum_smul, ← htr, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [smul_smul, mul_comm, div_mul_cancel₀ _ (hpos i).ne', Matrix.mul_smul, Matrix.smul_mul]

end MPOTensor
