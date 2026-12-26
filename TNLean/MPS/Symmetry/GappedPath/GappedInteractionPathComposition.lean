/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.Interaction.GappedInteractionPath
public import TNLean.MPS.Tensor.Overlap
public import QICLean.ManyBody.Hamiltonian.FrustrationFree
public import QICLean.Analysis.Norm.MatrixOperatorSpace
public import QICLean.ManyBody.Hamiltonian.KernelGap

/-!
# Concatenation of symmetric gapped interaction paths

The common-space path condition of arXiv:1010.3732,
`sec:phases-definition-no-sym` and `sec:def-sym-phases`, is transitive.
Concatenation preserves the local norm bound and symmetry, and the minimum
of the two positive spectral-gap bounds is a uniform bound for the result.

It also contains the following results.

* `MPSTensor.isGapped_hamiltonian_translationInvariant_add_smul_sub`: the interpolation keeps the
  gap of its smaller endpoint.
* `MPSTensor.orderedGappedInteractionPath`: a gapped path from ordered interactions with common
  ground spaces.
-/

@[expose] public section

section GappedInteractionPathComposition

namespace MPSTensor.SymmetricGappedInteractionPath

variable {G : Type} [Group G] {d : ℕ}
variable {U : G →* Matrix.unitaryGroup (Fin d) ℂ}
variable {h₀ h₁ h₂ : MPOTensor.ChainOperator d 2}

/-- Restriction of the interaction to the parameter interval, regarded as
a continuous path. Source: arXiv:1010.3732, lines 413–426. -/
noncomputable def toPath (P : SymmetricGappedInteractionPath U h₀ h₁) : Path h₀ h₁ :=
  P.toGappedInteractionPath.toPath

/-- Concatenate the two continuous interactions and extend constantly beyond
the parameter interval. Source: arXiv:1010.3732, lines 413–426. -/
noncomputable def concatenatedInteraction
    (P : SymmetricGappedInteractionPath U h₀ h₁)
    (Q : SymmetricGappedInteractionPath U h₁ h₂) :
    ℝ → MPOTensor.ChainOperator d 2 :=
  P.toGappedInteractionPath.concatenatedInteraction Q.toGappedInteractionPath

/-- Each interaction in a concatenation occurs on one of the two original
paths. Source: arXiv:1010.3732, lines 413–426. -/
theorem concatenatedInteraction_mem
    (P : SymmetricGappedInteractionPath U h₀ h₁)
    (Q : SymmetricGappedInteractionPath U h₁ h₂) (γ : ℝ) :
    (∃ t ∈ Set.Icc (0 : ℝ) 1,
      P.concatenatedInteraction Q γ = P.interaction t) ∨
    (∃ t ∈ Set.Icc (0 : ℝ) 1,
      P.concatenatedInteraction Q γ = Q.interaction t) :=
  P.toGappedInteractionPath.concatenatedInteraction_mem Q.toGappedInteractionPath γ

/-- Concatenating symmetric gapped paths preserves a uniform positive gap.
Source: arXiv:1010.3732, `sec:phases-definition-no-sym` and
`sec:def-sym-phases`. -/
noncomputable def trans (P : SymmetricGappedInteractionPath U h₀ h₁)
    (Q : SymmetricGappedInteractionPath U h₁ h₂) :
    SymmetricGappedInteractionPath U h₀ h₂ :=
  { P.toGappedInteractionPath.trans Q.toGappedInteractionPath with
    symmetric := fun γ _ g N hN => by
      have : NeZero N := ⟨by omega⟩
      change Commute (ManyBody.Interaction.translationInvariant N
        (P.concatenatedInteraction Q γ)).hamiltonian
        (Matrix.piKronecker fun _ : Fin N => (U g : Matrix (Fin d) (Fin d) ℂ))
      rcases P.concatenatedInteraction_mem Q γ with ⟨t, ht, heq⟩ | ⟨t, ht, heq⟩
      · rw [heq]; exact P.symmetric t ht g N hN
      · rw [heq]; exact Q.symmetric t ht g N hN }

end MPSTensor.SymmetricGappedInteractionPath

end GappedInteractionPathComposition

section OrderedGappedInteractionPath

/-!
## A gapped path from ordered interactions with common ground spaces

Suppose two positive two-site interactions satisfy an operator inequality.
If the zero modes of the smaller periodic Hamiltonian are zero modes of the
larger one and the smaller Hamiltonian is uniformly gapped above zero, affine
interpolation preserves that gap (`ManyBody.IsGapped.of_le`). Endpoint
symmetry is also preserved throughout the path.

The ordered affine comparison is a lemma proved here; it is not stated in
the cited source. It is applied to compare independent-bond interactions
with canonical parent interactions after physical embedding, in the
fixed-point construction of arXiv:1010.3732, Section II.F.2. That section
interpolates by parent Hamiltonians of interpolated bond states and assumes
no operator order between interactions; the conjugated path
`Λ_γ h₀ Λ_γ` of Section II.D.2 is a different construction.

### References

- [arXiv:1010.3732](https://arxiv.org/abs/1010.3732) -- Schuch,
  Pérez-García, Cirac, *Classifying quantum phases using matrix product
  states and projected entangled pair states*, Section II.F.2 (application
  context)
-/

open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

open ManyBody

namespace MPSTensor

/-- The periodic Hamiltonian of the affine interpolation between two two-site interactions is
the affine interpolation of their periodic Hamiltonians. -/
theorem hamiltonian_translationInvariant_add_smul_sub {d N : ℕ}
    (A B : MPOTensor.ChainOperator d 2) (hN : 2 ≤ N) (γ : ℝ) :
    haveI : NeZero N := ⟨by omega⟩
    (Interaction.translationInvariant N (A + γ • (B - A))).hamiltonian =
      (Interaction.translationInvariant N A).hamiltonian +
        γ • ((Interaction.translationInvariant N B).hamiltonian -
          (Interaction.translationInvariant N A).hamiltonian) := by
  have : NeZero N := ⟨by omega⟩
  have hmap (i : Fin N) :
      placeAlong (X := fun _ ↦ Fin d) (ringWindow hN i) (A + γ • (B - A)) =
        placeAlong (X := fun _ ↦ Fin d) (ringWindow hN i) A +
          γ • (placeAlong (X := fun _ ↦ Fin d) (ringWindow hN i) B -
            placeAlong (X := fun _ ↦ Fin d) (ringWindow hN i) A) := by
    let f := (placeAlongHom (X := fun _ ↦ Fin d) (ringWindow hN i)).toAlgHom.toLinearMap
      |>.restrictScalars ℝ
    change f (A + γ • (B - A)) = f A + γ • (f B - f A)
    simp only [map_add, map_smul, map_sub]
  simp only [Interaction.hamiltonian_translationInvariant_of_le _ hN, hmap]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.smul_sum, smul_sub]

/-- If `0 ≤ A ≤ B`, every periodic zero mode of `A` is one of `B`, and the periodic Hamiltonian
of `A` is gapped by `δ` above zero energy, then so is that of `A + γ (B - A)` for every `γ ≥ 0`.
The comparison is applied in arXiv:1010.3732, Section II.F.2. -/
theorem isGapped_hamiltonian_translationInvariant_add_smul_sub {d N : ℕ}
    {A B : MPOTensor.ChainOperator d 2} (hA : A.PosSemidef) (hAB : A ≤ B) (hN : 2 ≤ N)
    (hker : haveI : NeZero N := ⟨by omega⟩
      ∀ x : Cfg d N → ℂ, (Interaction.translationInvariant N A).hamiltonian.mulVec x = 0 →
        (Interaction.translationInvariant N B).hamiltonian.mulVec x = 0)
    {δ : ℝ} (hgap : haveI : NeZero N := ⟨by omega⟩
      IsGapped (Interaction.translationInvariant N A).hamiltonian 0 δ) {γ : ℝ} (hγ : 0 ≤ γ) :
    haveI : NeZero N := ⟨by omega⟩
    IsGapped (Interaction.translationInvariant N (A + γ • (B - A))).hamiltonian 0 δ := by
  have : NeZero N := ⟨by omega⟩
  have hHA : (Interaction.translationInvariant N A).hamiltonian.PosSemidef :=
    Interaction.posSemidef_hamiltonian fun _ ↦
      Matrix.LE.le.posSemidef (Interaction.translationInvariant_term_nonneg hA.nonneg _)
  have hHAB : (Interaction.translationInvariant N A).hamiltonian ≤
      (Interaction.translationInvariant N B).hamiltonian := by
    simp only [Interaction.hamiltonian_translationInvariant_of_le _ hN]
    exact Finset.sum_le_sum fun i _ ↦
      placeAlong_le_placeAlong (X := fun _ ↦ Fin d) (ringWindow hN i) hAB
  rw [hamiltonian_translationInvariant_add_smul_sub A B hN]
  refine hgap.of_le hHA ?_ fun x hx ↦ ?_
  · rw [Matrix.le_iff, add_sub_cancel_left]
    exact (Matrix.le_iff.mp hHAB).smul hγ
  · rw [mem_groundSpace_iff_mulVec, Complex.ofReal_zero, zero_smul] at hx ⊢
    simp [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, hx, hker _ hx]

/-- Ordered positive interactions with common periodic zero modes are
connected by affine interpolation with the original uniform gap above zero.
The zero modes and gap (`IsGapped` at energy `0`) are hypotheses of this
comparison. The comparison is proved here and is not stated in the source;
it is applied in the isometric fixed-point construction of arXiv:1010.3732,
Section II.F.2. -/
noncomputable def orderedGappedInteractionPath
    {G : Type} [Group G] {d : ℕ}
    (U : G →* Matrix.unitaryGroup (Fin d) ℂ)
    (A B : MPOTensor.ChainOperator d 2)
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hAB : A ≤ B)
    (hAnorm : ‖A‖ ≤ 1) (hBnorm : ‖B‖ ≤ 1)
    (hker : ∀ (N : ℕ) (hN : 2 ≤ N) (x : Cfg d N → ℂ),
      haveI : NeZero N := ⟨by omega⟩;
      (Interaction.translationInvariant N A).hamiltonian.mulVec x = 0 →
        (Interaction.translationInvariant N B).hamiltonian.mulVec x = 0)
    (hgap : ∃ δ : ℝ, 0 < δ ∧ ∀ (N : ℕ) (hN : 2 ≤ N),
      haveI : NeZero N := ⟨by omega⟩;
      IsGapped (Interaction.translationInvariant N A).hamiltonian 0 δ)
    (hSymA : ∀ (N : ℕ) (hN : 2 ≤ N) (g : G),
      haveI : NeZero N := ⟨by omega⟩; Commute (Interaction.translationInvariant N A).hamiltonian
        (Matrix.piKronecker fun _ : Fin N => (U g : Matrix (Fin d) (Fin d) ℂ)))
    (hSymB : ∀ (N : ℕ) (hN : 2 ≤ N) (g : G),
      haveI : NeZero N := ⟨by omega⟩; Commute (Interaction.translationInvariant N B).hamiltonian
        (Matrix.piKronecker fun _ : Fin N => (U g : Matrix (Fin d) (Fin d) ℂ))) :
    SymmetricGappedInteractionPath U A B := by
  have hAffine (γ : ℝ) : A + γ • (B - A) = (1 - γ) • A + γ • B := by module
  refine {
    interaction := fun γ => A + γ • (B - A)
    interaction_zero := by simp
    interaction_one := by simp
    hermitian := ?_
    norm_le_one := ?_
    continuous := by fun_prop
    gap := ?_
    symmetric := ?_
  }
  · intro γ hγ
    rw [hAffine]
    exact ((hA.smul (sub_nonneg.mpr hγ.2)).add (hB.smul hγ.1)).isHermitian
  · intro γ hγ
    rw [hAffine]
    calc
      ‖(1 - γ) • A + γ • B‖ ≤ (1 - γ) * ‖A‖ + γ * ‖B‖ :=
        convexOn_univ_norm.2 (Set.mem_univ A) (Set.mem_univ B)
          (sub_nonneg.mpr hγ.2) hγ.1 (by ring)
      _ ≤ 1 := by linarith [mul_le_mul_of_nonneg_left hAnorm (sub_nonneg.mpr hγ.2),
        mul_le_mul_of_nonneg_left hBnorm hγ.1]
  · obtain ⟨δ, hδ, hGap⟩ := hgap
    exact ⟨δ, hδ, fun γ hγ N hN ↦ ⟨0, isGapped_hamiltonian_translationInvariant_add_smul_sub
      hA hAB hN (hker N hN) (hGap N hN) hγ.1⟩⟩
  · intro γ hγ g N hN
    have : NeZero N := ⟨by omega⟩
    rw [hamiltonian_translationInvariant_add_smul_sub A B hN]
    exact (hSymA N hN g).add_left (((hSymB N hN g).sub_left (hSymA N hN g)).smul_left γ)

end MPSTensor

end OrderedGappedInteractionPath
