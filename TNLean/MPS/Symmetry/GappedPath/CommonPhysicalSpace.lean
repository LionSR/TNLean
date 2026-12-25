/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.OnSite.PhysicalCharacterTwist
public import TNLean.MPS.Tensor.Physical.PhysicalRotation
import TNLean.MPS.Tensor.Physical.Blocking
import TNLean.MPS.Transfer.Correlation.EntanglementSpectrum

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

/-- **The virtual action on a blocked tensor in a relabelled basis.** The symmetry acts on the
blocked tensor by conjugation with the same matrix as on the tensor itself. -/
theorem twistedTensor_reindexPhysical_block {d a D k : ℕ} {A : MPSTensor d D}
    (e : (Fin k → Fin d) ≃ Fin a) {V : G →* Matrix.unitaryGroup (Fin d) ℂ} {g : G}
    {X : GL (Fin D) ℂ}
    (hX : ∀ i, twistedTensor A ((Matrix.unitaryGroup (Fin d) ℂ).subtype.comp V) g i =
      (X : Matrix (Fin D) (Fin D) ℂ) * A i * ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ))
    (i : Fin a) :
    twistedTensor (Kraus.reindexPhysical e.symm (Kraus.block A k)) ((Matrix.unitaryGroup (Fin a)
        ℂ).subtype.comp (unitaryRepReindex e (blockUnitaryPhysicalAction V k))) g i =
      (X : Matrix (Fin D) (Fin D) ℂ) * Kraus.reindexPhysical e.symm (Kraus.block A k) i *
        ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) :=
  (e.symm.sum_comp fun j ↦ (Matrix.piKronecker fun _ : Fin k ↦ (V g : Matrix (Fin d) (Fin d) ℂ))
    (e.symm i) j • Kraus.block A k j).trans
    (twistedTensor_block_eq_gauge (U := (Matrix.unitaryGroup (Fin d) ℂ).subtype.comp V) hX k
      (e.symm i))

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

/-- **Relabelled blocks.** The definition with the basis of the blocked physical spaces relabelled:
the tensors blocked in `k` sites have physical indices `ι₀` and `ι₁`, on which the blocked on-site
representations are `V₀` and `V₁`. -/
theorem of_equiv {k m : ℕ} (hk : 0 < k) {ι₀ ι₁ : Type} [Fintype ι₀] [DecidableEq ι₀]
    [Fintype ι₁] [DecidableEq ι₁] (f₀ : (Fin k → Fin d₀) ≃ ι₀) (f₁ : (Fin k → Fin d₁) ≃ ι₁)
    {V₀ : G → Matrix ι₀ ι₀ ℂ} {V₁ : G → Matrix ι₁ ι₁ ℂ}
    (hV₀ : ∀ g, (V₀ g).submatrix f₀ f₀ =
      Matrix.piKronecker fun _ : Fin k ↦ (U₀ g : Matrix (Fin d₀) (Fin d₀) ℂ))
    (hV₁ : ∀ g, (V₁ g).submatrix f₁ f₁ =
      Matrix.piKronecker fun _ : Fin k ↦ (U₁ g : Matrix (Fin d₁) (Fin d₁) ℂ))
    (U : G →* Matrix.unitaryGroup (Fin m) ℂ) {χ₀ χ₁ : G →* ℂ} (hχ₀ : ∀ g, ‖χ₀ g‖ = 1)
    (hχ₁ : ∀ g, ‖χ₁ g‖ = 1) (E₀ : Matrix (Fin m) ι₀ ℂ) (E₁ : Matrix (Fin m) ι₁ ℂ)
    (hE₀ : E₀ᴴ * E₀ = 1) (hE₁ : E₁ᴴ * E₁ = 1) (hE : E₀ᴴ * E₁ = 0)
    (hCov₀ : ∀ g, (U g : Matrix (Fin m) (Fin m) ℂ) * E₀ = E₀ * (χ₀ g • V₀ g))
    (hCov₁ : ∀ g, (U g : Matrix (Fin m) (Fin m) ℂ) * E₁ = E₁ * (χ₁ g • V₁ g))
    (h : R U (rotatePhysical E₀ (Kraus.reindexPhysical f₀.symm (Kraus.block A₀ k)))
      (rotatePhysical E₁ (Kraus.reindexPhysical f₁.symm (Kraus.block A₁ k)))) :
    RelatedInCommonPhysicalSpace R A₀ A₁ U₀ U₁ := by
  have hGram {α β P Q : Type} [Fintype α] [Fintype β] (E : Matrix (Fin m) α ℂ)
      (F : Matrix (Fin m) β ℂ) (r : P → α) (c : Q → β) :
      (E.submatrix id r)ᴴ * F.submatrix id c = (Eᴴ * F).submatrix r c := by
    rw [Matrix.conjTranspose_submatrix]
    exact (Matrix.submatrix_mul Eᴴ F r id c Function.bijective_id).symm
  have hCov {d : ℕ} {ι : Type} [Fintype ι] (f : (Fin k → Fin d) ≃ ι) (E : Matrix (Fin m) ι ℂ)
      {V : Matrix ι ι ℂ} {W : Matrix (Fin d) (Fin d) ℂ} {M : Matrix (Fin m) (Fin m) ℂ} {c : ℂ}
      (hV : V.submatrix f f = Matrix.piKronecker fun _ : Fin k ↦ W) (hE : M * E = E * (c • V)) :
      M * E.submatrix id f =
        E.submatrix id f * (c • Matrix.piKronecker fun _ : Fin k ↦ W) := by
    rw [← hV]
    refine (Matrix.submatrix_mul_equiv M E id (Equiv.refl _) f).trans ?_
    rw [hE]
    exact (Matrix.submatrix_mul_equiv E (c • V) id f f).symm
  have hrot {d D : ℕ} {ι : Type} [Fintype ι] (f : (Fin k → Fin d) ≃ ι) (E : Matrix (Fin m) ι ℂ)
      (A : MPSTensor d D) : rotatePhysical (E.submatrix id f) (Kraus.block A k) =
        rotatePhysical E (Kraus.reindexPhysical f.symm (Kraus.block A k)) := by
    funext i
    simp only [rotatePhysical, Matrix.submatrix_apply, id]
    exact Fintype.sum_equiv f _ _ fun j ↦ by simp [Kraus.reindexPhysical]
  refine ⟨k, hk, m, U, χ₀, χ₁, hχ₀, hχ₁, E₀.submatrix id f₀, E₁.submatrix id f₁, ?_, ?_, ?_,
    fun g ↦ hCov f₀ E₀ (hV₀ g) (hCov₀ g), fun g ↦ hCov f₁ E₁ (hV₁ g) (hCov₁ g), ?_⟩
  · rw [hGram, hE₀, Matrix.submatrix_one_equiv]
  · rw [hGram, hE₁, Matrix.submatrix_one_equiv]
  · rw [hGram, hE]
    rfl
  · rwa [hrot, hrot]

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
    RelatedInCommonPhysicalSpace R A₀ A₁ U₀ U₁ :=
  have hblock {d D : ℕ} (A : MPSTensor d D) :
      Kraus.reindexPhysical (Equiv.funUnique (Fin 1) (Fin d)).symm (Kraus.block A 1) = A := by
    funext i
    simp [Kraus.reindexPhysical, Kraus.block_apply, List.ofFn_succ, Kraus.evalWord_cons]
  of_equiv one_pos (Equiv.funUnique (Fin 1) (Fin d₀)) (Equiv.funUnique (Fin 1) (Fin d₁))
    (fun g ↦ (blockKron_one_eq_submatrix _).symm) (fun g ↦ (blockKron_one_eq_submatrix _).symm)
    U (χ₀ := 1) (χ₁ := 1) (by simp) (by simp) E₀ E₁ hE₀ hE₁ hE (by simpa using hCov₀)
    (by simpa using hCov₁) (by rwa [hblock, hblock])

/-- **Blocking first.** If the tensors blocked in `k` sites, with the `k`-fold tensor powers of the
two on-site representations, in bases of the blocked physical spaces labelled by `Fin a₀` and
`Fin a₁`, are related in a common physical space, so are the tensors themselves. -/
theorem of_block {k a₀ a₁ : ℕ} (hk : 0 < k) (e₀ : (Fin k → Fin d₀) ≃ Fin a₀)
    (e₁ : (Fin k → Fin d₁) ≃ Fin a₁)
    (h : RelatedInCommonPhysicalSpace R (Kraus.reindexPhysical e₀.symm (Kraus.block A₀ k))
      (Kraus.reindexPhysical e₁.symm (Kraus.block A₁ k))
      (unitaryRepReindex e₀ (blockUnitaryPhysicalAction U₀ k))
      (unitaryRepReindex e₁ (blockUnitaryPhysicalAction U₁ k))) :
    RelatedInCommonPhysicalSpace R A₀ A₁ U₀ U₁ := by
  obtain ⟨n, hn, m, U, χ₀, χ₁, hχ₀, hχ₁, E₀, E₁, hE₀, hE₁, hE, hCov₀, hCov₁, h⟩ := h
  -- words of `k * n` letters as words of `n` labels of blocks
  let f {d a : ℕ} (e : (Fin k → Fin d) ≃ Fin a) : (Fin (k * n) → Fin d) ≃ (Fin n → Fin a) :=
    (nestedBlockEquiv (Fin d) rfl).trans (Equiv.arrowCongr (Equiv.refl _) e)
  have hf {d a : ℕ} (e : (Fin k → Fin d) ≃ Fin a) (W : Matrix (Fin d) (Fin d) ℂ) :
      (Matrix.piKronecker fun _ : Fin n ↦
          Matrix.reindex e e (Matrix.piKronecker fun _ : Fin k ↦ W)).submatrix (f e) (f e) =
        Matrix.piKronecker fun _ : Fin (k * n) ↦ W := by
    ext σ τ
    simp only [Matrix.submatrix_apply, Matrix.piKronecker_apply, f, Equiv.trans_apply,
      Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.coe_refl, Function.comp_apply, id,
      Matrix.reindex_apply, Equiv.symm_apply_apply]
    rw [← Fintype.prod_prod_type']
    exact Fintype.prod_equiv (finProdFinEquiv.trans (finCongr (Nat.mul_comm n k))) _ _
      fun _ ↦ rfl
  have hblock {d a D : ℕ} (e : (Fin k → Fin d) ≃ Fin a) (A : MPSTensor d D) :
      Kraus.reindexPhysical (f e).symm (Kraus.block A (k * n)) =
        Kraus.block (Kraus.reindexPhysical e.symm (Kraus.block A k)) n := by
    rw [← reindexPhysical_nestedBlockEquiv_block_block A (rfl : k * n = k * n)]
    funext σ
    change Kraus.evalWord (Kraus.block A k)
        (List.ofFn (nestedBlockEquiv (Fin d) rfl ((f e).symm σ))) =
      Kraus.evalWord (Kraus.reindexPhysical e.symm (Kraus.block A k)) (List.ofFn σ)
    rw [Kraus.evalWord_reindexPhysical, List.map_ofFn]
    exact congrArg (fun τ ↦ Kraus.evalWord (Kraus.block A k) (List.ofFn τ))
      ((nestedBlockEquiv (Fin d) rfl).apply_symm_apply _)
  exact of_equiv (Nat.mul_pos hk hn) (f e₀) (f e₁) (fun g ↦ hf e₀ (U₀ g))
    (fun g ↦ hf e₁ (U₁ g)) U hχ₀ hχ₁ E₀ E₁ hE₀ hE₁ hE hCov₀ hCov₁ (by rwa [hblock, hblock])

end RelatedInCommonPhysicalSpace

end MPSTensor
