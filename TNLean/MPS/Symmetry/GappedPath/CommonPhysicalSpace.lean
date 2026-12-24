/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.OnSite.PhysicalCharacterTwist
public import TNLean.MPS.Tensor.Physical.Blocking
public import TNLean.MPS.Tensor.Physical.PhysicalRotation
public import TNLean.MPS.Transfer.Correlation.EntanglementSpectrum

/-!
# Comparing two symmetric tensors in a common physical space

Phases of matrix product states with an on-site symmetry are compared after three operations on
the two tensors: a common number of sites is blocked, the physical representations may be multiplied
by characters of modulus one, and the two blocked physical spaces are included as orthogonal
subrepresentations of one common representation. The different notions of phase differ only in the
relation that is then asked of the two included tensors.

`MPSTensor.RelatedInCommonPhysicalSpace R` is this preparation for an arbitrary relation `R` between
tensors on a common physical space. The statements that do not depend on `R` are proved here: the
exchange of the two tensors, the invariance under characters, and the case of a single site.

## References

* Schuch, Pérez-García and Cirac, arXiv:1010.3732, Section II.C.2.
-/

@[expose] public section

open MPTensor

open scoped Matrix

namespace MPSTensor

variable {G : Type} [Group G] {d₀ d₁ D₀ D₁ : ℕ}

/-- Two tensors with on-site symmetries are related by `R` in a common physical space: for some
blocking length `k ≥ 1` there is a unitary representation `U` containing the `k`-fold tensor powers
of the two representations, multiplied by characters of modulus one, as orthogonal
subrepresentations, and `R` holds between the two blocked tensors included in the space of `U`.
arXiv:1010.3732, Section II.C.2, lines 439--466. -/
def RelatedInCommonPhysicalSpace
    (R : ∀ ⦃m : ℕ⦄, (G →* Matrix.unitaryGroup (Fin m) ℂ) →
      MPSTensor m D₀ → MPSTensor m D₁ → Prop)
    (A₀ : MPSTensor d₀ D₀) (A₁ : MPSTensor d₁ D₁)
    (U₀ : G →* Matrix.unitaryGroup (Fin d₀) ℂ)
    (U₁ : G →* Matrix.unitaryGroup (Fin d₁) ℂ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∃ m : ℕ,
    ∃ U : G →* Matrix.unitaryGroup (Fin m) ℂ,
    ∃ χ₀ χ₁ : G →* ℂ,
    (∀ g, ‖χ₀ g‖ = 1) ∧ (∀ g, ‖χ₁ g‖ = 1) ∧
    ∃ E₀ : Matrix (Fin m) (Fin k → Fin d₀) ℂ,
    ∃ E₁ : Matrix (Fin m) (Fin k → Fin d₁) ℂ,
    E₀ᴴ * E₀ = 1 ∧ E₁ᴴ * E₁ = 1 ∧ E₀ᴴ * E₁ = 0 ∧
    (∀ g, (U g : Matrix (Fin m) (Fin m) ℂ) * E₀ =
      E₀ * (χ₀ g • Matrix.piKronecker fun _ : Fin k ↦ (U₀ g : Matrix (Fin d₀) (Fin d₀) ℂ))) ∧
    (∀ g, (U g : Matrix (Fin m) (Fin m) ℂ) * E₁ =
      E₁ * (χ₁ g • Matrix.piKronecker fun _ : Fin k ↦ (U₁ g : Matrix (Fin d₁) (Fin d₁) ℂ))) ∧
    R U (rotatePhysical E₀ (Kraus.block A₀ k)) (rotatePhysical E₁ (Kraus.block A₁ k))

/-- One-site blocking reindexes the physical matrix by the canonical one-letter equivalence. -/
theorem blockKron_one_eq_submatrix {α β : Type*} (U : Matrix α β ℂ) :
    (Matrix.piKronecker fun _ : Fin 1 ↦ U) =
      U.submatrix (Equiv.funUnique (Fin 1) α) (Equiv.funUnique (Fin 1) β) := by
  ext i j
  simp

/-- Inclusion after one-site blocking is the original physical inclusion. -/
theorem rotatePhysical_submatrix_funUnique_block_one {d m D : ℕ}
    (E : Matrix (Fin m) (Fin d) ℂ) (A : MPSTensor d D) :
    rotatePhysical (E.submatrix id (Equiv.funUnique (Fin 1) (Fin d))) (Kraus.block A 1) =
      rotatePhysical E A := by
  funext i
  simp only [rotatePhysical, Matrix.submatrix_apply, id]
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin d)) _ _ fun j ↦ by
    simp [Kraus.block_apply, List.ofFn_succ, Kraus.evalWord_cons]

/-- **The virtual action on a blocked and included tensor.** Suppose the symmetry acts on the tensor
`A` as conjugation by `X`, and `E` intertwines `c` times the `k`-fold tensor power of the on-site
action with the action `U` on a larger space. Then the symmetry acts on the blocked tensor included
by `E` as `c` times conjugation by `X`. -/
theorem twistedTensor_rotatePhysical_block {d m D k : ℕ} {A : MPSTensor d D}
    {E : Matrix (Fin m) (Fin k → Fin d) ℂ} {V : G →* Matrix.unitaryGroup (Fin d) ℂ}
    {U : G →* Matrix.unitaryGroup (Fin m) ℂ} {g : G} {c : ℂ} {X : GL (Fin D) ℂ}
    (hE : (U g : Matrix (Fin m) (Fin m) ℂ) * E =
      E * (c • Matrix.piKronecker fun _ : Fin k ↦ (V g : Matrix (Fin d) (Fin d) ℂ)))
    (hX : ∀ i, twistedTensor A ((Matrix.unitaryGroup (Fin d) ℂ).subtype.comp V) g i =
      (X : Matrix (Fin D) (Fin D) ℂ) * A i * ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ))
    (i : Fin m) :
    twistedTensor (rotatePhysical E (Kraus.block A k))
        ((Matrix.unitaryGroup (Fin m) ℂ).subtype.comp U) g i =
      c • ((X : Matrix (Fin D) (Fin D) ℂ) * rotatePhysical E (Kraus.block A k) i *
        ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)) := by
  have hBlocked := twistedTensor_block_eq_gauge
    (U := (Matrix.unitaryGroup (Fin d) ℂ).subtype.comp V) hX k
  change rotatePhysical (U g : Matrix (Fin m) (Fin m) ℂ) (rotatePhysical E (Kraus.block A k)) i = _
  rw [rotatePhysical_rotatePhysical, hE, Matrix.mul_smul, ← Matrix.smul_mul,
    ← rotatePhysical_rotatePhysical]
  change (∑ j, (c • E) i j • twistedTensor (Kraus.block A k)
    (blockKronAction k ((Matrix.unitaryGroup (Fin d) ℂ).subtype.comp V)) g j) = _
  simp only [hBlocked, rotatePhysical, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, Matrix.smul_apply, smul_eq_mul, mul_smul]

namespace RelatedInCommonPhysicalSpace

variable {R : ∀ ⦃m : ℕ⦄, (G →* Matrix.unitaryGroup (Fin m) ℂ) →
    MPSTensor m D₀ → MPSTensor m D₁ → Prop}
  {A₀ : MPSTensor d₀ D₀} {A₁ : MPSTensor d₁ D₁}
  {U₀ U₀' : G →* Matrix.unitaryGroup (Fin d₀) ℂ} {U₁ U₁' : G →* Matrix.unitaryGroup (Fin d₁) ℂ}

/-- A weaker relation holds in the same common physical space. -/
theorem mono {R' : ∀ ⦃m : ℕ⦄, (G →* Matrix.unitaryGroup (Fin m) ℂ) →
      MPSTensor m D₀ → MPSTensor m D₁ → Prop}
    (hR : ∀ ⦃m⦄ (U : G →* Matrix.unitaryGroup (Fin m) ℂ) B₀ B₁, R U B₀ B₁ → R' U B₀ B₁)
    (h : RelatedInCommonPhysicalSpace R A₀ A₁ U₀ U₁) :
    RelatedInCommonPhysicalSpace R' A₀ A₁ U₀ U₁ := by
  obtain ⟨k, hk, m, U, χ₀, χ₁, hχ₀, hχ₁, E₀, E₁, hE₀, hE₁, hE, hCov₀, hCov₁, h⟩ := h
  exact ⟨k, hk, m, U, χ₀, χ₁, hχ₀, hχ₁, E₀, E₁, hE₀, hE₁, hE, hCov₀, hCov₁, hR U _ _ h⟩

/-- Exchanging the two tensors exchanges the two included subrepresentations. -/
theorem flip (h : RelatedInCommonPhysicalSpace R A₀ A₁ U₀ U₁) :
    RelatedInCommonPhysicalSpace (fun _ U B₁ B₀ ↦ R U B₀ B₁) A₁ A₀ U₁ U₀ := by
  obtain ⟨k, hk, m, U, χ₀, χ₁, hχ₀, hχ₁, E₀, E₁, hE₀, hE₁, hE, hCov₀, hCov₁, h⟩ := h
  refine ⟨k, hk, m, U, χ₁, χ₀, hχ₁, hχ₀, E₁, E₀, hE₁, hE₀, ?_, hCov₁, hCov₀, h⟩
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_zero] using congrArg Matrix.conjTranspose hE

/-- Multiplying the first on-site representation by a character of modulus one does not change the
relation: the character is absorbed in the one allowed by the definition. arXiv:1010.3732,
Section II.C.2, lines 440--453, and Appendix B, lines 2618--2632. -/
theorem of_smul_left (χ : G →* ℂ) (hχ : ∀ g, ‖χ g‖ = 1)
    (hU : ∀ g, (U₀' g : Matrix (Fin d₀) (Fin d₀) ℂ) = χ g • (U₀ g : Matrix (Fin d₀) (Fin d₀) ℂ))
    (h : RelatedInCommonPhysicalSpace R A₀ A₁ U₀ U₁) :
    RelatedInCommonPhysicalSpace R A₀ A₁ U₀' U₁ := by
  obtain ⟨k, hk, m, U, χ₀, χ₁, hχ₀, hχ₁, E₀, E₁, hE₀, hE₁, hE, hCov₀, hCov₁, h⟩ := h
  refine ⟨k, hk, m, U, χ₀ * (invMonoidHom.comp χ) ^ k, χ₁, fun g ↦ ?_, hχ₁, E₀, E₁,
    hE₀, hE₁, hE, fun g ↦ ?_, hCov₁, h⟩
  · simp [hχ₀, hχ]
  · have hχne : χ g ≠ 0 := norm_ne_zero_iff.mp (by rw [hχ g]; exact one_ne_zero)
    rw [hCov₀ g, hU g, Matrix.piKronecker_smul, Fintype.card_fin, smul_smul]
    congr 2
    simp only [MonoidHom.mul_apply, MonoidHom.pow_apply, MonoidHom.comp_apply,
      invMonoidHom_apply, inv_pow]
    rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero k hχne), mul_one]

/-- Removing characters of modulus one from the two on-site representations does not change the
relation. -/
theorem physicalCharacterUntwist_iff (χ₀ χ₁ : G →* ℂ) (hχ₀ : ∀ g, ‖χ₀ g‖ = 1)
    (hχ₁ : ∀ g, ‖χ₁ g‖ = 1) :
    RelatedInCommonPhysicalSpace R A₀ A₁ (physicalCharacterUntwist χ₀ hχ₀ U₀)
        (physicalCharacterUntwist χ₁ hχ₁ U₁) ↔
      RelatedInCommonPhysicalSpace R A₀ A₁ U₀ U₁ := by
  have hinv (χ : G →* ℂ) (hχ : ∀ g, ‖χ g‖ = 1) (g : G) : ‖(invMonoidHom.comp χ) g‖ = 1 := by
    simp [hχ]
  have hne (χ : G →* ℂ) (hχ : ∀ g, ‖χ g‖ = 1) (g : G) : χ g ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [hχ g]; exact one_ne_zero)
  constructor
  · intro h
    refine ((h.of_smul_left χ₀ hχ₀ fun g ↦ ?_).flip.of_smul_left χ₁ hχ₁ fun g ↦ ?_).flip
    · simp [smul_smul, mul_inv_cancel₀ (hne χ₀ hχ₀ g)]
    · simp [smul_smul, mul_inv_cancel₀ (hne χ₁ hχ₁ g)]
  · intro h
    exact ((h.of_smul_left _ (hinv χ₀ hχ₀) fun _ ↦ rfl).flip.of_smul_left _
      (hinv χ₁ hχ₁) fun _ ↦ rfl).flip

/-- **The case of a single site.** If the two on-site representations are included as orthogonal
subrepresentations of `U`, and `R` holds between the included tensors, then the tensors are related
by `R` in a common physical space, with blocking length one and trivial characters. -/
theorem of_oneSite {m : ℕ} (U : G →* Matrix.unitaryGroup (Fin m) ℂ)
    (E₀ : Matrix (Fin m) (Fin d₀) ℂ) (E₁ : Matrix (Fin m) (Fin d₁) ℂ)
    (hE₀ : E₀ᴴ * E₀ = 1) (hE₁ : E₁ᴴ * E₁ = 1) (hE : E₀ᴴ * E₁ = 0)
    (hCov₀ : ∀ g, (U g : Matrix (Fin m) (Fin m) ℂ) * E₀ =
      E₀ * (U₀ g : Matrix (Fin d₀) (Fin d₀) ℂ))
    (hCov₁ : ∀ g, (U g : Matrix (Fin m) (Fin m) ℂ) * E₁ =
      E₁ * (U₁ g : Matrix (Fin d₁) (Fin d₁) ℂ))
    (h : R U (rotatePhysical E₀ A₀) (rotatePhysical E₁ A₁)) :
    RelatedInCommonPhysicalSpace R A₀ A₁ U₀ U₁ := by
  have hGram {a b : ℕ} {P Q : Type} (E : Matrix (Fin m) (Fin a) ℂ)
      (F : Matrix (Fin m) (Fin b) ℂ) (r : P → Fin a) (c : Q → Fin b) :
      (E.submatrix id r)ᴴ * F.submatrix id c = (Eᴴ * F).submatrix r c := by
    rw [Matrix.conjTranspose_submatrix]
    exact (Matrix.submatrix_mul Eᴴ F r id c Function.bijective_id).symm
  have hCov {a : ℕ} (E : Matrix (Fin m) (Fin a) ℂ) (V : G →* Matrix.unitaryGroup (Fin a) ℂ)
      (hV : ∀ g, (U g : Matrix (Fin m) (Fin m) ℂ) * E = E * (V g : Matrix (Fin a) (Fin a) ℂ))
      (g : G) : (U g : Matrix (Fin m) (Fin m) ℂ) *
          E.submatrix id (Equiv.funUnique (Fin 1) (Fin a)) =
        E.submatrix id (Equiv.funUnique (Fin 1) (Fin a)) * ((1 : G →* ℂ) g •
          Matrix.piKronecker fun _ : Fin 1 ↦ (V g : Matrix (Fin a) (Fin a) ℂ)) := by
    rw [MonoidHom.one_apply, one_smul, blockKron_one_eq_submatrix]
    have hL := Matrix.submatrix_mul_equiv (U g : Matrix (Fin m) (Fin m) ℂ) E
      id (Equiv.refl _) (Equiv.funUnique (Fin 1) (Fin a))
    have hR := Matrix.submatrix_mul_equiv E (V g : Matrix (Fin a) (Fin a) ℂ)
      id (Equiv.funUnique (Fin 1) (Fin a)) (Equiv.funUnique (Fin 1) (Fin a))
    simpa only [Equiv.coe_refl, Matrix.submatrix_id_id] using
      hL.trans ((congrArg (fun M ↦ M.submatrix id (Equiv.funUnique (Fin 1) (Fin a)))
        (hV g)).trans hR.symm)
  refine ⟨1, zero_lt_one, m, U, 1, 1, by simp, by simp,
    E₀.submatrix id (Equiv.funUnique (Fin 1) (Fin d₀)),
    E₁.submatrix id (Equiv.funUnique (Fin 1) (Fin d₁)), ?_, ?_, ?_, hCov E₀ U₀ hCov₀,
    hCov E₁ U₁ hCov₁, ?_⟩
  · rw [hGram, hE₀, Matrix.submatrix_one_equiv]
  · rw [hGram, hE₁, Matrix.submatrix_one_equiv]
  · rw [hGram, hE]
    rfl
  · rwa [rotatePhysical_submatrix_funUnique_block_one,
      rotatePhysical_submatrix_funUnique_block_one]

end RelatedInCommonPhysicalSpace

end MPSTensor
