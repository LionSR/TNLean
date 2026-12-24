/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Injectivity.Multiplicity.TorusBlockMultiplicityState
public import TNLean.PEPS.Injectivity.Regular.RegularTorusSite
import TNLean.PEPS.Injectivity.SemiRegular.RegularFourierCommutativity
import QICLean.Representation.Character.SemiRegularGroupAlgebra

/-!
# Character rigidity for two-by-two PEPS virtual fixed points

This module establishes the exact representation-theoretic classification underlying the footnote
to SCP10 Observation 6.6 (`Papers/1001.3807/paper_v3.tex`, lines 1904–1908):

1. **Character-determined equivalence and trace rigidity:** for finite-dimensional complex
   representations of a finite group `G`, equal characters imply representation equivalence
   (`nonempty_equiv_iff_character_eq_general`) and unitary equivalence for unitary matrix
   representations (`exists_unitary_intertwiner_iff_trace_eq`), and `χ_ρ(g) = dim V ↔ ρ(g) = 1`
   (`character_eq_finrank_iff`).
2. **Exact virtual fixed-point classification (`tensorSelf_equiv_tensorTrivial_iff`,
   `unitary_tensorSelf_equiv_tensorTrivial_iff`):** for any finite-dimensional complex
   representation `ρ` of dimension `n > 0`, `ρ ⊗ ρ ≅ ρ ⊗ 𝟙_m` holds if and only if `m = n` and
   `ρ ≅ Infl_{G/ker ρ}^G(L_{G/ker ρ})^{⊕ r}` where `r = n / [G : ker ρ] > 0`.
3. **Faithful specialization and non-abelian semi-regular no-go:**
   * Among faithful representations (`tensorSelf_equiv_tensorTrivial_iff_of_faithful`), the exact
     solutions are precisely the multiplicity-`r` regular representations `L_G^{⊕ r}` (`r ≥ 1`),
     with `L_G` unique of minimal dimension `|G|`.
   * Any faithful representation whose dimension is not a multiple of `|G|` fails
     `ρ ⊗ ρ ≅ ρ ⊗ 𝟙_m` for all `m ∈ ℕ` (`not_tensorSelf_equiv_tensorTrivial_of_faithful_not_dvd`).
   * For every non-abelian finite group `G`, the minimal (multiplicity-one) unitary semi-regular
     representation `V = ⨁_i D^i` (`dim V = ∑_i d_i < |G|`) cannot satisfy `V ⊗ V ≅ V ⊗ 𝟙_m` for
     any `m ∈ ℕ` (`not_tensorSelf_equiv_tensorTrivial_minimalSemiRegular_of_not_comm`).

Source: Schuch, Cirac, and Pérez-García (SCP10), arXiv:1001.3807, Observations 6.5–6.6 and
Section 7 (`Papers/1001.3807/paper_v3.tex`, lines 1828–1915, 2938–3019). Companion depth-1
ambient unitary renormalization for all `L_G^{⊕ r}` lives in `MultiplicityRegularTwoByTwoUnitary`,
and exact constant-depth local renormalization for all unitary semi-regular `Θ`-weighted PEPS
lives in `SemiRegularTwoByTwoRenormalization`; see
`docs/paper-gaps/scp10_two_by_two_regular_fixed_point.tex` and
`docs/paper-gaps/scp10_twisted_two_by_two_regular_fixed_point.tex`.
-/

@[expose] public section

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder DirectSum
namespace TNLean.PEPS

/-! ### Character-determined equivalence, matrix square roots, and trace rigidity -/

section CharacterRigidityFoundations

variable {G : Type*} [Group G]

private def directSumMapOfEquiv {ι κ V W : Type*} [DecidableEq ι] [DecidableEq κ]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {M : ι → Submodule ℂ V} {N : κ → Submodule ℂ W}
    (hM : DirectSum.IsInternal M) (hN : DirectSum.IsInternal N)
    (e : ι ≃ κ) (φ : ∀ i, M i ≃ₗ[ℂ] N (e i)) :
    { F : V ≃ₗ[ℂ] W // ∀ i (x : M i), F x.val = (φ i x).val } := by
  let cV : (⨁ i, M i) ≃ₗ[ℂ] V := LinearEquiv.ofBijective (DirectSum.coeLinearMap M) hM
  let cW : (⨁ j, N j) ≃ₗ[ℂ] W := LinearEquiv.ofBijective (DirectSum.coeLinearMap N) hN
  let fDir : (⨁ i, M i) →ₗ[ℂ] W :=
    DirectSum.toModule ℂ ι W fun i ↦ (N (e i)).subtype.comp (φ i).toLinearMap
  let gDir : (⨁ j, N j) →ₗ[ℂ] V :=
    DirectSum.toModule ℂ κ V fun j ↦ (M (e.symm j)).subtype.comp
      ((φ (e.symm j)).symm.toLinearMap.comp
        (LinearEquiv.ofEq _ _ (congrArg N (e.apply_symm_apply j).symm)).toLinearMap)
  let fLin : V →ₗ[ℂ] W := fDir.comp cV.symm.toLinearMap
  let gLin : W →ₗ[ℂ] V := gDir.comp cW.symm.toLinearMap
  have hf_apply (i : ι) (x : M i) : fLin x.val = (φ i x).val := by
    have hcoe : cV (DirectSum.lof ℂ ι (fun i ↦ M i) i x) = x.val :=
      DirectSum.coeLinearMap_of M i x
    change fDir (cV.symm x.val) = _
    rw [← hcoe, cV.symm_apply_apply]
    exact DirectSum.toModule_lof (M := fun i ↦ M i) ℂ i x
  have hg_apply (i : ι) (y : N (e i)) : gLin y.val = ((φ i).symm y).val := by
    have hcoe : cW (DirectSum.lof ℂ κ (fun j ↦ N j) (e i) y) = y.val :=
      DirectSum.coeLinearMap_of N (e i) y
    change gDir (cW.symm y.val) = _
    rw [← hcoe, cW.symm_apply_apply]
    dsimp only [gDir]
    rw [DirectSum.toModule_lof (M := fun j ↦ N j) ℂ (e i) y]
    have heq : ∀ (i' : ι) (hi' : i' = i) (z : N (e i')),
        (z : W) = y.val → ((φ i').symm z : V) = ((φ i).symm y : V) := by
      rintro _ rfl z hz; rw [Subtype.ext hz]
    exact heq (e.symm (e i)) (e.symm_apply_apply i) _ rfl
  have hgf : gLin.comp fLin = LinearMap.id := hM.linearMap_ext fun i v hv ↦ by
    simp only [LinearMap.comp_apply, LinearMap.id_apply, hf_apply i ⟨v, hv⟩,
      hg_apply i (φ i ⟨v, hv⟩), LinearEquiv.symm_apply_apply]
  have hfg : fLin.comp gLin = LinearMap.id := hN.linearMap_ext fun j w hw ↦ by
    obtain ⟨i, rfl⟩ := e.surjective j
    simp only [LinearMap.comp_apply, LinearMap.id_apply, hg_apply i ⟨w, hw⟩,
      hf_apply i ((φ i).symm ⟨w, hw⟩), LinearEquiv.apply_symm_apply]
  exact ⟨LinearEquiv.ofLinearMap fLin gLin hfg hgf, hf_apply⟩

/-- Two finite-dimensional complex representations of a finite group are equivalent if and only if
their characters coincide. Source: SCP10, Observation 6.5, lines 1834–1835. -/
theorem nonempty_equiv_iff_character_eq_general [Finite G]
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W) :
    Nonempty (ρ.Equiv σ) ↔ ρ.character = σ.character := by
  classical
  let := Fintype.ofFinite G
  let := Representation.invertibleFintypeCardComplex (G := G)
  refine ⟨fun ⟨φ⟩ ↦ Representation.char_iso φ, fun hchar ↦ ?_⟩
  obtain ⟨s, hsA, hs⟩ := Representation.exists_isInternal_isAtom ρ
  obtain ⟨t, htA, ht⟩ := Representation.exists_isInternal_isAtom σ
  let fS : s → (G → ℂ) := fun S ↦ S.val.toRepresentation.character
  let fT : t → (G → ℂ) := fun T ↦ T.val.toRepresentation.character
  have hfib (χ : G → ℂ) : Nonempty ({S : s // fS S = χ} ≃ {T : t // fT T = χ}) := by
    apply Fintype.card_eq.mp
    simp only [Fintype.card_subtype]
    by_cases hS : ∃ S₀ : s, fS S₀ = χ
    · obtain ⟨S₀, rfl⟩ := hS
      have := Subrepresentation.isIrreducible_toRepresentation_of_isAtom (hsA S₀.val S₀.property)
      have h1 := Representation.characterMultiplicity_eq_card ρ hsA hs S₀.val.toRepresentation
      have h2 := Representation.characterMultiplicity_eq_card σ htA ht S₀.val.toRepresentation
      have hmult : Representation.characterMultiplicity ρ (fS S₀) =
          Representation.characterMultiplicity σ (fS S₀) := by
        simp [Representation.characterMultiplicity, hchar]
      exact Nat.cast_injective (R := ℂ) (h1.symm.trans (hmult.trans h2))
    · by_cases hT : ∃ T₀ : t, fT T₀ = χ
      · obtain ⟨T₀, rfl⟩ := hT
        have := Subrepresentation.isIrreducible_toRepresentation_of_isAtom (htA T₀.val T₀.property)
        have h1 := Representation.characterMultiplicity_eq_card ρ hsA hs T₀.val.toRepresentation
        have h2 := Representation.characterMultiplicity_eq_card σ htA ht T₀.val.toRepresentation
        have hmult : Representation.characterMultiplicity ρ (fT T₀) =
            Representation.characterMultiplicity σ (fT T₀) := by
          simp [Representation.characterMultiplicity, hchar]
        exact Nat.cast_injective (R := ℂ) (h1.symm.trans (hmult.trans h2))
      · rw [Finset.filter_eq_empty_iff.mpr fun S _ h ↦ hS ⟨S, h⟩,
          Finset.filter_eq_empty_iff.mpr fun T _ h ↦ hT ⟨T, h⟩]
        rfl
  let eFib (χ : G → ℂ) := Classical.choice (hfib χ)
  let e : s ≃ t :=
    (Equiv.sigmaFiberEquiv fS).symm.trans
      ((Equiv.sigmaCongrRight eFib).trans (Equiv.sigmaFiberEquiv fT))
  have he_char (S : s) : fT (e S) = fS S := (eFib (fS S) ⟨S, rfl⟩).property
  have hsub (S : s) : Nonempty (S.val.toRepresentation.Equiv (e S).val.toRepresentation) := by
    have := Subrepresentation.isIrreducible_toRepresentation_of_isAtom (hsA S.val S.property)
    have :=
      Subrepresentation.isIrreducible_toRepresentation_of_isAtom (htA (e S).val (e S).property)
    exact (Representation.nonempty_equiv_iff_character_eq _ _).mpr (he_char S).symm
  let φ (S : s) := Classical.choice (hsub S)
  obtain ⟨F, hF⟩ := directSumMapOfEquiv hs ht e fun S ↦ (φ S).toLinearEquiv
  refine ⟨Representation.Equiv.mk F fun g ↦ ?_⟩
  have hlin : (F.symm.toLinearMap.comp (σ g)).comp F.toLinearMap = ρ g := by
    apply hs.linearMap_ext; intro S v hv
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    apply F.injective; rw [F.apply_symm_apply, hF S ⟨v, hv⟩,
      hF S ⟨ρ g v, S.val.apply_mem_toSubmodule g hv⟩]
    exact (congrArg Subtype.val (LinearMap.congr_fun ((φ S).isIntertwining' g) ⟨v, hv⟩)).symm
  ext v; have h := LinearMap.congr_fun hlin v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h
  exact (F.symm_apply_eq.mp h).symm

private theorem posDef_sqrt_and_invSqrt {X : Type*} [Fintype X] [DecidableEq X]
    {H : Matrix X X ℂ} (hH : H.PosDef) :
    ∃ P Pinv : Matrix X X ℂ, Pᴴ = P ∧ Pinvᴴ = Pinv ∧ P * P = H ∧ P * Pinv = 1 ∧ Pinv * P = 1 ∧
      ∀ A : Matrix X X ℂ, A * H = H * A → A * P = P * A ∧ A * Pinv = Pinv * A := by
  let U : Matrix X X ℂ := (hH.1.eigenvectorUnitary : Matrix X X ℂ)
  let μ : X → ℝ := hH.1.eigenvalues
  have hμ (i : X) : 0 < μ i := hH.eigenvalues_pos i
  have hUU : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hH.1.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := by
    simpa only [U, Matrix.star_eq_conjTranspose, Unitary.coe_star] using
      Unitary.coe_mul_star_self hH.1.eigenvectorUnitary
  have hspec : H = U * Matrix.diagonal (fun i ↦ (μ i : ℂ)) * Uᴴ := by
    simpa [U, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hH.1.spectral_theorem
  let D : Matrix X X ℂ := Matrix.diagonal fun i ↦ (Real.sqrt (μ i) : ℂ)
  let Di : Matrix X X ℂ := Matrix.diagonal fun i ↦ ((Real.sqrt (μ i))⁻¹ : ℂ)
  let P := U * D * Uᴴ; let Pinv := U * Di * Uᴴ
  have hcomm (f : ℝ → ℂ) (A : Matrix X X ℂ) (hA : A * H = H * A) :
      A * (U * Matrix.diagonal (fun i ↦ f (μ i)) * Uᴴ) =
        (U * Matrix.diagonal (fun i ↦ f (μ i)) * Uᴴ) * A := by
    let B := Uᴴ * A * U
    have hBD : B * Matrix.diagonal (fun i ↦ (μ i : ℂ)) =
        Matrix.diagonal (fun i ↦ (μ i : ℂ)) * B := by
      calc B * Matrix.diagonal (fun i ↦ (μ i : ℂ))
          = Uᴴ * (A * (U * Matrix.diagonal (fun i ↦ (μ i : ℂ)) * Uᴴ)) * U := by
              simp only [B, Matrix.mul_assoc]; rw [hUU, Matrix.mul_one]
        _ = Uᴴ * ((U * Matrix.diagonal (fun i ↦ (μ i : ℂ)) * Uᴴ) * A) * U := by
              rw [← hspec, hA, hspec]
        _ = Matrix.diagonal (fun i ↦ (μ i : ℂ)) * B := by
              simp only [B, ← Matrix.mul_assoc]; rw [hUU, Matrix.one_mul]
    have hBf : B * Matrix.diagonal (fun i ↦ f (μ i)) =
        Matrix.diagonal (fun i ↦ f (μ i)) * B := by
      ext i j; simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases hμij : μ i = μ j
      · rw [hμij]; ring
      · have hij := congrFun (congrFun hBD i) j
        simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hij
        have hzero : B i j = 0 := by
          have hsub : ((μ j : ℂ) - (μ i : ℂ)) * B i j = 0 := by linear_combination hij
          exact (mul_eq_zero.mp hsub).resolve_left
            (sub_ne_zero.mpr (Complex.ofReal_injective.ne (Ne.symm hμij)))
        simp [hzero]
    calc A * (U * Matrix.diagonal (fun i ↦ f (μ i)) * Uᴴ)
        = (U * Uᴴ) * A * U * Matrix.diagonal (fun i ↦ f (μ i)) * Uᴴ := by
            rw [hUU', Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = U * (B * Matrix.diagonal (fun i ↦ f (μ i))) * Uᴴ := by
            simp only [B, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i ↦ f (μ i)) * B) * Uᴴ := by rw [hBf]
      _ = U * Matrix.diagonal (fun i ↦ f (μ i)) * Uᴴ * A * (U * Uᴴ) := by
            simp only [B, Matrix.mul_assoc]
      _ = (U * Matrix.diagonal (fun i ↦ f (μ i)) * Uᴴ) * A := by rw [hUU', Matrix.mul_one]
  refine ⟨P, Pinv, ?_, ?_, ?_, ?_, ?_, fun A hA ↦ ⟨hcomm (fun t ↦ (Real.sqrt t : ℂ)) A hA,
      hcomm (fun t ↦ ((Real.sqrt t)⁻¹ : ℂ)) A hA⟩⟩
  · simp only [P, D, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2; congr 1; funext i; simp
  · simp only [Pinv, Di, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2; congr 1; funext i; simp
  · calc P * P = U * D * (Uᴴ * U) * D * Uᴴ := by simp [P, Matrix.mul_assoc]
      _ = U * (D * D) * Uᴴ := by rw [hUU, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = H := by
          rw [hspec]; congr 2; ext i j
          simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
          split_ifs <;> simp [← Complex.ofReal_mul, Real.mul_self_sqrt (hμ _).le]
  · calc P * Pinv = U * D * (Uᴴ * U) * Di * Uᴴ := by simp [P, Pinv, Matrix.mul_assoc]
      _ = U * (D * Di) * Uᴴ := by rw [hUU, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = U * 1 * Uᴴ := by
          congr 2; ext i j; simp only [D, Di, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
            Matrix.one_apply]
          split_ifs
          · exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hμ _)).ne')
          · rfl
      _ = 1 := by rw [Matrix.mul_one, hUU']
  · calc Pinv * P = U * Di * (Uᴴ * U) * D * Uᴴ := by simp [P, Pinv, Matrix.mul_assoc]
      _ = U * (Di * D) * Uᴴ := by rw [hUU, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = U * 1 * Uᴴ := by
          congr 2; ext i j; simp only [D, Di, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
            Matrix.one_apply]
          split_ifs
          · exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hμ _)).ne')
          · rfl
      _ = 1 := by rw [Matrix.mul_one, hUU']

/-- Two unitary matrix representations of a finite group are unitarily equivalent if and only if
their traces coincide for all group elements. Source: SCP10, Observation 6.5, lines 1834–1835. -/
theorem exists_unitary_intertwiner_iff_trace_eq [Finite G]
    {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (U₁ : G →* Matrix X X ℂ) (hU₁ : ∀ g, U₁ g ∈ Matrix.unitaryGroup X ℂ)
    (U₂ : G →* Matrix Y Y ℂ) (hU₂ : ∀ g, U₂ g ∈ Matrix.unitaryGroup Y ℂ) :
    (∃ W : Matrix Y X ℂ, W.IsUnitaryBetween ∧ ∀ g, W * U₁ g * Wᴴ = U₂ g) ↔
      ∀ g, (U₁ g).trace = (U₂ g).trace := by
  constructor
  · rintro ⟨W, ⟨hL, _⟩, hW⟩ g
    rw [← hW g, Matrix.trace_mul_cycle, hL, Matrix.one_mul]
  · intro htr
    let ρ₁ : Representation ℂ G (X → ℂ) := Matrix.toLinAlgEquiv'.toMonoidHom.comp U₁
    let ρ₂ : Representation ℂ G (Y → ℂ) := Matrix.toLinAlgEquiv'.toMonoidHom.comp U₂
    have hchar : ρ₁.character = ρ₂.character := funext fun g ↦ by
      change LinearMap.trace ℂ _ (Matrix.mulVecLin (U₁ g)) =
        LinearMap.trace ℂ _ (Matrix.mulVecLin (U₂ g))
      rw [Matrix.trace_mulVecLin_eq, Matrix.trace_mulVecLin_eq, htr g]
    obtain ⟨e⟩ := (nonempty_equiv_iff_character_eq_general ρ₁ ρ₂).mpr hchar
    let A : Matrix Y X ℂ := LinearMap.toMatrix' e.toLinearEquiv.toLinearMap
    let B : Matrix X Y ℂ := LinearMap.toMatrix' e.toLinearEquiv.symm.toLinearMap
    have hBA : B * A = 1 := by
      rw [← LinearMap.toMatrix'_comp, show e.toLinearEquiv.symm.toLinearMap.comp
          e.toLinearEquiv.toLinearMap = LinearMap.id from
          LinearMap.ext fun x ↦ e.toLinearEquiv.symm_apply_apply x, LinearMap.toMatrix'_id]
    have hcard : Fintype.card X = Fintype.card Y := by
      simpa only [Module.finrank_pi, Module.finrank_self, Finset.sum_const, Finset.card_univ,
        smul_eq_mul, mul_one] using e.toLinearEquiv.finrank_eq
    have hA_int (g : G) : A * U₁ g = U₂ g * A := by
      have h := congrArg LinearMap.toMatrix' (e.isIntertwining' g)
      change LinearMap.toMatrix' (e.toLinearEquiv.toLinearMap.comp (Matrix.mulVecLin (U₁ g))) =
        LinearMap.toMatrix' ((Matrix.mulVecLin (U₂ g)).comp e.toLinearEquiv.toLinearMap) at h
      simpa only [A, LinearMap.toMatrix'_comp, Matrix.toMatrix'_mulVecLin] using h
    have hH : (Aᴴ * A).PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_conjTranspose_mul_self A)
        fun x hx ↦ ?_
      have hAx : A *ᵥ x ≠ 0 := fun h0 ↦ hx <| by
        rw [← Matrix.one_mulVec x, ← hBA, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
      have hre : (star x ⬝ᵥ (Aᴴ * A) *ᵥ x) = star (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
        rw [← Matrix.mulVec_mulVec, Matrix.star_dotProduct_mulVec,
          Matrix.conjTranspose_conjTranspose]
      rw [hre]
      have hpos : (0 : ℝ) < ∑ y : Y, ‖(A *ᵥ x) y‖ ^ 2 := by
        obtain ⟨y₀, hy₀⟩ := Function.ne_iff.mp hAx
        have hy₀' : (A *ᵥ x) y₀ ≠ 0 := hy₀
        exact Finset.sum_pos' (fun y _ ↦ sq_nonneg _) ⟨y₀, Finset.mem_univ _, by positivity⟩
      have hsum : star (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = ((∑ y : Y, ‖(A *ᵥ x) y‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_mul',
          Complex.ofReal_sum, Complex.ofReal_pow]
      rw [hsum]; exact_mod_cast hpos
    obtain ⟨P, Pinv, _, hPinvH, hPP, hPPi, hPiP, hcomm⟩ := posDef_sqrt_and_invSqrt hH
    have hUcomm (g : G) : U₁ g * (Aᴴ * A) = (Aᴴ * A) * U₁ g := by
      have h1 : (U₁ g)ᴴ * (Aᴴ * A) * U₁ g = Aᴴ * A := by
        calc (U₁ g)ᴴ * (Aᴴ * A) * U₁ g = (A * U₁ g)ᴴ * (A * U₁ g) := by
              simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = (U₂ g * A)ᴴ * (U₂ g * A) := by rw [hA_int g]
          _ = Aᴴ * ((U₂ g)ᴴ * U₂ g) * A := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = Aᴴ * A := by
              rw [show (U₂ g)ᴴ * U₂ g = 1 from by
                simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (hU₂ g),
                Matrix.mul_one]
      have hU₁R : U₁ g * (U₁ g)ᴴ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (hU₁ g)
      calc U₁ g * (Aᴴ * A) = U₁ g * ((U₁ g)ᴴ * (Aᴴ * A) * U₁ g) := by rw [h1]
        _ = (U₁ g * (U₁ g)ᴴ) * (Aᴴ * A) * U₁ g := by simp [Matrix.mul_assoc]
        _ = (Aᴴ * A) * U₁ g := by rw [hU₁R, Matrix.one_mul]
    let W : Matrix Y X ℂ := A * Pinv
    have hWL : Wᴴ * W = 1 := by
      calc Wᴴ * W = Pinv * (Aᴴ * A) * Pinv := by
            simp [W, Matrix.conjTranspose_mul, hPinvH, Matrix.mul_assoc]
        _ = Pinv * (P * P) * Pinv := by rw [hPP]
        _ = (Pinv * P) * (P * Pinv) := by simp [Matrix.mul_assoc]
        _ = 1 := by rw [hPiP, hPPi, Matrix.mul_one]
    have hWR : W * Wᴴ = 1 :=
      (Matrix.mul_eq_one_comm_of_card_eq X Y ℂ hcard).mp hWL
    refine ⟨W, ⟨hWL, hWR⟩, fun g ↦ ?_⟩
    have hWint : W * U₁ g = U₂ g * W := by
      calc W * U₁ g = A * (Pinv * U₁ g) := by simp [W, Matrix.mul_assoc]
        _ = A * (U₁ g * Pinv) := by rw [(hcomm (U₁ g) (hUcomm g)).2]
        _ = (A * U₁ g) * Pinv := by rw [Matrix.mul_assoc]
        _ = (U₂ g * A) * Pinv := by rw [hA_int g]
        _ = U₂ g * W := by rw [Matrix.mul_assoc]
    rw [hWint, Matrix.mul_assoc, hWR, Matrix.mul_one]

/-- **Trace-equals-dimension rigidity:** for any finite-dimensional complex representation `ρ` of a
finite group `G`, `ρ.character g = dim V ↔ ρ g = 1`. Source: SCP10, Observation 6.6 footnote,
`Papers/1001.3807/paper_v3.tex`, lines 1904–1908. -/
theorem character_eq_finrank_iff [Finite G]
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (g : G) :
    ρ.character g = (Module.finrank ℂ V : ℂ) ↔ ρ g = 1 := by
  classical
  let := Fintype.ofFinite G
  refine ⟨fun htr ↦ ?_, fun hg ↦ by rw [Representation.character, hg, LinearMap.trace_one]⟩
  let b := Module.finBasis ℂ V
  let n := Module.finrank ℂ V
  let M : G →* Matrix (Fin n) (Fin n) ℂ := (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp ρ
  let S : Matrix (Fin n) (Fin n) ℂ := ∑ h : G, (M h)ᴴ * M h
  have hS : S.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (by simp only [S, Matrix.IsHermitian, Matrix.conjTranspose_sum,
          Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]) fun x hx ↦ ?_
    have hterm (h : G) : star x ⬝ᵥ ((M h)ᴴ * M h) *ᵥ x =
        ((∑ i : Fin n, ‖(M h *ᵥ x) i‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Matrix.mulVec_mulVec, Matrix.star_dotProduct_mulVec, Matrix.conjTranspose_conjTranspose]
      simp [dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_mul']
    have hsum : star x ⬝ᵥ S *ᵥ x = ((∑ h : G, ∑ i : Fin n, ‖(M h *ᵥ x) i‖ ^ 2 : ℝ) : ℂ) := by
      simp only [S, Matrix.sum_mulVec, dotProduct_sum, hterm, Complex.ofReal_sum]
    rw [hsum]
    have hpos : (0 : ℝ) < ∑ h : G, ∑ i : Fin n, ‖(M h *ᵥ x) i‖ ^ 2 := by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
      have hi₀' : x i₀ ≠ 0 := hi₀
      exact Finset.sum_pos' (fun h _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        ⟨1, Finset.mem_univ _, Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
          ⟨i₀, Finset.mem_univ _, by simp only [map_one, Matrix.one_mulVec]; positivity⟩⟩
    exact_mod_cast hpos
  have hS_inv : (M g)ᴴ * S * M g = S := by
    simp only [S, Matrix.mul_sum, Matrix.sum_mul]
    refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h ↦ ?_
    calc (M g)ᴴ * ((M h)ᴴ * M h) * M g = ((M g)ᴴ * (M h)ᴴ) * (M h * M g) := by
          simp only [Matrix.mul_assoc]
      _ = (M h * M g)ᴴ * (M h * M g) := by rw [Matrix.conjTranspose_mul]
      _ = (M (h * g))ᴴ * M (h * g) := by rw [map_mul]
  obtain ⟨P, Pinv, hPH, _, hPP, hPPi, hPiP, _⟩ := posDef_sqrt_and_invSqrt hS
  let U : Matrix (Fin n) (Fin n) ℂ := P * M g * Pinv
  have hU_unit : Uᴴ * U = 1 := by
    calc Uᴴ * U = Pinvᴴ * (M g)ᴴ * (Pᴴ * P) * M g * Pinv := by
          simp [U, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Pinvᴴ * ((M g)ᴴ * S * M g) * Pinv := by rw [hPH, hPP]; simp [Matrix.mul_assoc]
      _ = Pinvᴴ * (Pᴴ * P) * Pinv := by rw [hS_inv, hPH, hPP]
      _ = (P * Pinv)ᴴ * (P * Pinv) := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hPPi, Matrix.conjTranspose_one, Matrix.one_mul]
  have hU_tr : U.trace = (n : ℂ) := by
    calc U.trace = (M g * (Pinv * P)).trace := by
          rw [show U = P * (M g * Pinv) by simp [U, Matrix.mul_assoc], Matrix.trace_mul_comm]
          simp [Matrix.mul_assoc]
      _ = (M g).trace := by rw [hPiP, Matrix.mul_one]
      _ = ρ.character g := (LinearMap.trace_eq_matrix_trace ℂ b (ρ g)).symm
      _ = (n : ℂ) := htr
  have hfrob : ((1 - U)ᴴ * (1 - U)).trace = 0 := by
    calc ((1 - U)ᴴ * (1 - U)).trace = (1 - Uᴴ - U + Uᴴ * U).trace := by
          congr 1; simp [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]; abel
      _ = (1 : Matrix (Fin n) (Fin n) ℂ).trace - Uᴴ.trace - U.trace + (1 : Matrix _ _ ℂ).trace := by
          rw [hU_unit, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub]
      _ = (n : ℂ) - star U.trace - U.trace + (n : ℂ) := by
          simp [Matrix.trace_one, Matrix.trace_conjTranspose]
      _ = 0 := by rw [hU_tr]; simp
  have hsum0 : ∑ i : Fin n, ∑ j : Fin n, ‖(1 - U) i j‖ ^ 2 = 0 := by
    have hre := congrArg Complex.re hfrob
    have hlhs : (((1 - U)ᴴ * (1 - U)).trace).re = ∑ i : Fin n, ∑ j : Fin n, ‖(1 - U) i j‖ ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [Finset.sum_comm]
    simpa only [hlhs, Complex.zero_re] using hre
  have hU1 : U = 1 := (sub_eq_zero.mp <| Matrix.ext fun i j ↦ by
    have h1 : ∑ j' : Fin n, ‖(1 - U) i j'‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp
        hsum0 i (Finset.mem_univ i)
    have h2 : ‖(1 - U) i j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h1 j (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h2)).symm
  have hM1 : M g = 1 := by
    calc M g = (Pinv * P) * M g * (Pinv * P) := by rw [hPiP, Matrix.one_mul, Matrix.mul_one]
      _ = Pinv * U * P := by simp only [U, Matrix.mul_assoc]
      _ = 1 := by rw [hU1, Matrix.mul_one, hPiP]
  exact (LinearMap.toMatrixAlgEquiv b).injective (by simpa [M] using hM1)

end CharacterRigidityFoundations

/-! ### Exact virtual fixed-point classification and non-abelian semi-regular no-go -/

section CharacterRigidityClassification

variable {G : Type*} [Group G]

/-- Multiplicity-`r` regular matrix representation `g ↦ L_G(g) ⊗ I_r` on `G × Fin r`.
Source: SCP10, Observation 6.6 footnote, `Papers/1001.3807/paper_v3.tex`, lines 1904–1908. -/
def multiplicityRegularMatrix (G : Type*) [Group G] [Fintype G] [DecidableEq G] (r : ℕ) :
    G →* Matrix (G × Fin r) (G × Fin r) ℂ where
  toFun g := leftRegularMatrix G g ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)
  map_one' := by simp
  map_mul' g h := by rw [map_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- Representation form of `multiplicityRegularMatrix G r`. Source: SCP10, Obs. 6.6 footnote. -/
def multiplicityRegularRep (G : Type*) [Group G] [Fintype G] [DecidableEq G] (r : ℕ) :
    Representation ℂ G ((G × Fin r) → ℂ) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp (multiplicityRegularMatrix G r)

/-- Inflated multiplicity-`r` quotient regular matrix representation
`g ↦ L_{G/N}(gN) ⊗ I_r` on `(G ⧸ N) × Fin r`. Source: SCP10, Obs. 6.6 footnote. -/
def inflatedMultiplicityRegularMatrix (N : Subgroup G) [N.Normal] [Fintype (G ⧸ N)]
    [DecidableEq (G ⧸ N)] (r : ℕ) :
    G →* Matrix ((G ⧸ N) × Fin r) ((G ⧸ N) × Fin r) ℂ :=
  (multiplicityRegularMatrix (G ⧸ N) r).comp (QuotientGroup.mk' N)

/-- Representation form of `inflatedMultiplicityRegularMatrix N r`. Source: SCP10, Obs. 6.6. -/
def inflatedMultiplicityRegularRep (N : Subgroup G) [N.Normal] [Fintype (G ⧸ N)]
    [DecidableEq (G ⧸ N)] (r : ℕ) :
    Representation ℂ G (((G ⧸ N) × Fin r) → ℂ) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp (inflatedMultiplicityRegularMatrix N r)

/-- Every matrix `L_G(g) ⊗ I_r` is unitary. Source: SCP10, Observation 6.6. -/
theorem multiplicityRegularMatrix_mem_unitaryGroup [Fintype G] [DecidableEq G] (r : ℕ) (g : G) :
    multiplicityRegularMatrix G r g ∈ Matrix.unitaryGroup (G × Fin r) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, multiplicityRegularMatrix,
    MonoidHom.coe_mk, OneHom.coe_mk, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hL : (leftRegularMatrix G g)ᴴ * leftRegularMatrix G g = 1 := by
    ext x y; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, leftRegularMatrix_apply,
      Matrix.one_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (g * y)]
    · by_cases hxy : x = y
      · subst hxy; simp
      · simp [hxy, Ne.symm hxy]
    · intro z _ hz; exact ite_eq_right fun h ↦ hz h
    · simp
  rw [hL, Matrix.one_kronecker_one]

/-- Every matrix `L_{G/N}(gN) ⊗ I_r` is unitary. Source: SCP10, Observation 6.6. -/
theorem inflatedMultiplicityRegularMatrix_mem_unitaryGroup (N : Subgroup G) [N.Normal]
    [Fintype (G ⧸ N)] [DecidableEq (G ⧸ N)] (r : ℕ) (g : G) :
    inflatedMultiplicityRegularMatrix N r g ∈ Matrix.unitaryGroup ((G ⧸ N) × Fin r) ℂ :=
  multiplicityRegularMatrix_mem_unitaryGroup (G := G ⧸ N) r (QuotientGroup.mk g)

/-- `L_G^{⊕ r}` is semi-regular for every `r ≥ 1`. Source: SCP10, Definition 4.5, Obs. 6.6. -/
theorem isSemiRegular_multiplicityRegularMatrix (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (r : ℕ) [NeZero r] :
    Representation.IsSemiRegular (multiplicityRegularRep G r) := by
  apply Representation.isSemiRegular_of_linearIndependent
  rw [Fintype.linearIndependent_iff]
  intro c hc g
  have hmat : ∑ x : G, c x • multiplicityRegularMatrix G r x = 0 :=
    Matrix.toLinAlgEquiv'.injective (by simpa [map_sum, map_smul, multiplicityRegularRep] using hc)
  have hent := congrFun (congrFun hmat (g, ⟨0, NeZero.pos r⟩)) (1, ⟨0, NeZero.pos r⟩)
  simpa [multiplicityRegularMatrix, leftRegularMatrix_apply, Matrix.sum_apply,
    Matrix.smul_apply] using hent

private theorem trace_leftRegularMatrix [Fintype G] [DecidableEq G] (g : G) :
    (leftRegularMatrix G g).trace = if g = 1 then (Fintype.card G : ℂ) else 0 := by
  simp only [Matrix.trace, Matrix.diag, leftRegularMatrix_apply]
  by_cases hg : g = 1
  · subst hg; simp
  · rw [ite_eq_right (fun h ↦ (hg h).elim)]
    exact Finset.sum_eq_zero fun x _ ↦ ite_eq_right fun h ↦
      hg (mul_right_cancel (b := x) (by simpa using h.symm))

private theorem character_inflatedMultiplicityRegularRep (N : Subgroup G) [N.Normal]
    [Fintype (G ⧸ N)] [DecidableEq (G ⧸ N)] [DecidablePred (· ∈ N)] (r : ℕ) (g : G) :
    (inflatedMultiplicityRegularRep N r).character g =
      if g ∈ N then ((r * Nat.card (G ⧸ N) : ℕ) : ℂ) else 0 := by
  change LinearMap.trace ℂ _ (Matrix.mulVecLin (inflatedMultiplicityRegularMatrix N r g)) = _
  rw [Matrix.trace_mulVecLin_eq]
  change (leftRegularMatrix (G ⧸ N) (QuotientGroup.mk g) ⊗ₖ
      (1 : Matrix (Fin r) (Fin r) ℂ)).trace = _
  rw [Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_fin, trace_leftRegularMatrix,
    Nat.card_eq_fintype_card]
  by_cases hg : g ∈ N
  · have hq : (QuotientGroup.mk g : G ⧸ N) = 1 := (QuotientGroup.eq_one_iff g).mpr hg
    simp [hg, hq, mul_comm]
  · have hq : (QuotientGroup.mk g : G ⧸ N) ≠ 1 := fun h ↦ hg ((QuotientGroup.eq_one_iff g).mp h)
    simp [hg, hq]

/-- **Character rigidity theorem (SCP10 Obs. 6.6 footnote, `paper_v3.tex:1904–1908`):**
for any nonzero finite-dimensional complex representation `ρ` of a finite group `G` and any
`m : ℕ`, the splitting `ρ ⊗ ρ ≅ ρ ⊗ 𝟙_m` is equivalent to `χ_ρ(g)^2 = m χ_ρ(g)` for all `g`, and
holds if and only if `m = dim V` and `ρ ≅ Infl_{G/ker ρ}^G(L_{G/ker ρ})^{⊕ r}` with
`r = dim V / [G : ker ρ] > 0`. -/
theorem tensorSelf_equiv_tensorTrivial_iff [Finite G]
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (hV : 0 < Module.finrank ℂ V) (m : ℕ) :
    open Classical in
    let N := ρ.ker
    letI : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
    (Nonempty ((ρ.tprod ρ).Equiv (ρ.tprod (Representation.trivial ℂ G (Fin m → ℂ)))) ↔
      ∀ g : G, ρ.character g ^ 2 = (m : ℂ) * ρ.character g) ∧
    ((∀ g : G, ρ.character g ^ 2 = (m : ℂ) * ρ.character g) ↔
      m = Module.finrank ℂ V ∧ ∃ r : ℕ, 0 < r ∧
        r * Nat.card (G ⧸ N) = Module.finrank ℂ V ∧
        Nonempty (ρ.Equiv (inflatedMultiplicityRegularRep N r))) := by
  classical
  let := Fintype.ofFinite G
  let := Representation.invertibleFintypeCardComplex (G := G)
  dsimp only
  let N := ρ.ker
  let := Fintype.ofFinite (G ⧸ N)
  have hchar_triv (g : G) : (Representation.trivial ℂ G (Fin m → ℂ)).character g = (m : ℂ) := by
    simp [Representation.character, Representation.trivial]
  have h1 : Nonempty ((ρ.tprod ρ).Equiv (ρ.tprod (Representation.trivial ℂ G (Fin m → ℂ)))) ↔
      ∀ g : G, ρ.character g ^ 2 = (m : ℂ) * ρ.character g := by
    rw [nonempty_equiv_iff_character_eq_general, funext_iff]
    refine forall_congr' fun g ↦ ?_
    simp [Representation.char_tensor, hchar_triv, sq, mul_comm]
  refine ⟨h1, ⟨fun hsq ↦ ?_, ?_⟩⟩
  · have h1val := hsq 1
    rw [Representation.char_one] at h1val
    have hn0 : (Module.finrank ℂ V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hV.ne'
    have hm : m = Module.finrank ℂ V := Nat.cast_injective (R := ℂ) <|
      (mul_right_cancel₀ hn0 (by linear_combination h1val)).symm
    have hchar_eq (g : G) :
        ρ.character g = if g ∈ N then (Module.finrank ℂ V : ℂ) else 0 := by
      have hg : ρ.character g * (ρ.character g - (Module.finrank ℂ V : ℂ)) = 0 := by
        rw [hm] at hsq; linear_combination hsq g
      rcases mul_eq_zero.mp hg with h0 | hfull
      · have hnot : g ∉ N := fun hmem ↦ hn0 <| by
          have : ρ g = 1 := hmem
          rw [← (character_eq_finrank_iff ρ g).mpr this, h0]
        rw [ite_eq_right (fun h ↦ (hnot h).elim), h0]
      · have heq : ρ.character g = (Module.finrank ℂ V : ℂ) := sub_eq_zero.mp hfull
        have hmem : g ∈ N := (character_eq_finrank_iff ρ g).mp heq
        rw [ite_eq_left hmem, heq]
    let r : ℕ := Module.finrank ℂ (ρ.invariants)
    have havg := Representation.card_inv_mul_sum_char_eq_finrank ρ
    simp_rw [hchar_eq] at havg
    have hsumN : (∑ g : G, if g ∈ N then (Module.finrank ℂ V : ℂ) else 0) =
        (Nat.card N : ℂ) * (Module.finrank ℂ V : ℂ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card,
        ← Fintype.card_subtype]
    rw [hsumN] at havg
    have hlag : Nat.card G = Nat.card (G ⧸ N) * Nat.card N :=
      Subgroup.card_eq_card_quotient_mul_card_subgroup N
    have hmul_nat : r * Nat.card (G ⧸ N) = Module.finrank ℂ V := by
      have hC : ((r * Nat.card (G ⧸ N) : ℕ) : ℂ) * (Nat.card N : ℂ) =
          (Module.finrank ℂ V : ℂ) * (Nat.card N : ℂ) := by
        have hG0 : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
        have hGeq : (Nat.card G : ℂ) = (Nat.card (G ⧸ N) : ℂ) * (Nat.card N : ℂ) := by
          exact_mod_cast hlag
        have havg' : (Nat.card N : ℂ) * (Module.finrank ℂ V : ℂ) =
            (Nat.card G : ℂ) * (r : ℂ) := by
          have := congrArg ((Nat.card G : ℂ) * ·) havg
          rwa [← mul_assoc, mul_inv_cancel₀ hG0, one_mul] at this
        push_cast; rw [hGeq] at havg'; linear_combination -havg'
      exact Nat.cast_injective (R := ℂ) (mul_right_cancel₀
        (Nat.cast_ne_zero.mpr Nat.card_pos.ne') hC)
    have hr : 0 < r := by
      by_contra hr0; simp only [not_lt, Nat.le_zero] at hr0; rw [hr0, zero_mul] at hmul_nat; omega
    refine ⟨hm, r, hr, hmul_nat,
      (nonempty_equiv_iff_character_eq_general _ _).mpr <| funext fun g ↦ ?_⟩
    rw [hchar_eq g, character_inflatedMultiplicityRegularRep, hmul_nat]
  · rintro ⟨rfl, r, _, hmul, ⟨φ⟩⟩ g
    rw [Representation.char_iso φ, character_inflatedMultiplicityRegularRep, hmul]
    split_ifs <;> ring

/-- **Unitary character rigidity:** unitary matrix version of `tensorSelf_equiv_tensorTrivial_iff`,
yielding an explicit unitary intertwiner `Q * U g * Qᴴ = Infl_{G/ker U}^G(L_{G/ker U})^{⊕ r}(g)`.
Source: SCP10, Observation 6.6 footnote, lines 1904–1908. -/
theorem unitary_tensorSelf_equiv_tensorTrivial_iff [Finite G]
    {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (U : G →* Matrix X X ℂ) (hU : ∀ g, U g ∈ Matrix.unitaryGroup X ℂ) (m : ℕ) :
    open Classical in
    let N := U.ker
    letI : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
    (∃ W : Matrix (X × Fin m) (X × X) ℂ, W.IsUnitaryBetween ∧
        ∀ g, W * (U g ⊗ₖ U g) * Wᴴ = U g ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) ↔
      m = Fintype.card X ∧ ∃ r : ℕ, 0 < r ∧ r * Nat.card (G ⧸ N) = Fintype.card X ∧
        ∃ Q : Matrix ((G ⧸ N) × Fin r) X ℂ, Q.IsUnitaryBetween ∧
          ∀ g, Q * U g * Qᴴ = inflatedMultiplicityRegularMatrix N r g := by
  classical
  let := Fintype.ofFinite G
  dsimp only
  let N := U.ker
  let := Fintype.ofFinite (G ⧸ N)
  let ρ : Representation ℂ G (X → ℂ) := Matrix.toLinAlgEquiv'.toMonoidHom.comp U
  have hker : ρ.ker = N := by
    ext g; change Matrix.toLinAlgEquiv' (U g) = 1 ↔ U g = 1
    exact ⟨fun h ↦ Matrix.toLinAlgEquiv'.injective (h.trans (map_one _).symm),
      fun h ↦ by rw [h, map_one]⟩
  let Utens : G →* Matrix (X × X) (X × X) ℂ :=
    { toFun := fun g ↦ U g ⊗ₖ U g, map_one' := by simp
      map_mul' := fun g h ↦ by rw [map_mul, ← Matrix.mul_kronecker_mul] }
  let Utriv : G →* Matrix (X × Fin m) (X × Fin m) ℂ :=
    { toFun := fun g ↦ U g ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ), map_one' := by simp
      map_mul' := fun g h ↦ by rw [map_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one] }
  have hUtens : ∀ g, Utens g ∈ Matrix.unitaryGroup (X × X) ℂ := fun g ↦ by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    change (U g ⊗ₖ U g)ᴴ * (U g ⊗ₖ U g) = 1
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      show (U g)ᴴ * U g = 1 from by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (hU g),
      Matrix.one_kronecker_one]
  have hUtriv : ∀ g, Utriv g ∈ Matrix.unitaryGroup (X × Fin m) ℂ := fun g ↦ by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    change (U g ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))ᴴ * (U g ⊗ₖ 1) = 1
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, show (U g)ᴴ * U g = 1 from by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (hU g),
      Matrix.one_kronecker_one]
  have hρtr (g : G) : ρ.character g = (U g).trace := by
    change LinearMap.trace ℂ _ (Matrix.mulVecLin (U g)) = _; exact Matrix.trace_mulVecLin_eq (U g)
  have htr_iff : (∀ g, (Utens g).trace = (Utriv g).trace) ↔
      ∀ g, ρ.character g ^ 2 = (m : ℂ) * ρ.character g := forall_congr' fun g ↦ by
    change (U g ⊗ₖ U g).trace = (U g ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)).trace ↔ _
    rw [Matrix.trace_kronecker, Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_fin,
      hρtr g, sq, mul_comm (U g).trace (m : ℂ)]
  rw [show (∃ W : Matrix (X × Fin m) (X × X) ℂ, W.IsUnitaryBetween ∧
        ∀ g, W * (U g ⊗ₖ U g) * Wᴴ = U g ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) ↔
      ∀ g, (Utens g).trace = (Utriv g).trace from
    exists_unitary_intertwiner_iff_trace_eq Utens hUtens Utriv hUtriv, htr_iff]
  have hdim : Module.finrank ℂ (X → ℂ) = Fintype.card X := by simp
  have hrig := (tensorSelf_equiv_tensorTrivial_iff ρ (by rw [hdim]; exact Fintype.card_pos) m).2
  rw [hrig, hdim]
  have htrInf (r : ℕ) (g : G) :
      (inflatedMultiplicityRegularMatrix N r g).trace =
        if g ∈ N then ((r * Nat.card (G ⧸ N) : ℕ) : ℂ) else 0 := by
    rw [← character_inflatedMultiplicityRegularRep N r g]
    change _ = LinearMap.trace ℂ _ (Matrix.mulVecLin (inflatedMultiplicityRegularMatrix N r g))
    exact (Matrix.trace_mulVecLin_eq _).symm
  constructor
  · rintro ⟨hm, r, hr, hmul, ⟨φ⟩⟩
    rw [hker] at hmul
    refine ⟨hm, r, hr, hmul, ?_⟩
    apply (exists_unitary_intertwiner_iff_trace_eq U hU (inflatedMultiplicityRegularMatrix N r)
      (inflatedMultiplicityRegularMatrix_mem_unitaryGroup N r)).mpr
    intro g
    rw [← hρtr g, Representation.char_iso φ, character_inflatedMultiplicityRegularRep, htrInf]
    simp only [hker]
  · rintro ⟨hm, r, hr, hmul, Q, hQ, hQU⟩
    have hmul' : r * Nat.card (G ⧸ ρ.ker) = Fintype.card X := by simpa only [hker] using hmul
    refine ⟨hm, r, hr, hmul', (nonempty_equiv_iff_character_eq_general _ _).mpr ?_⟩
    funext g
    have htr := (exists_unitary_intertwiner_iff_trace_eq U hU
      (inflatedMultiplicityRegularMatrix N r)
      (inflatedMultiplicityRegularMatrix_mem_unitaryGroup N r)).mp ⟨Q, hQ, hQU⟩ g
    rw [hρtr g, htr, htrInf, character_inflatedMultiplicityRegularRep]
    simp only [hker]

/-- **Faithful character rigidity and minimal-dimension uniqueness of `L_G`:**
a faithful finite-dimensional representation `ρ` satisfies `ρ ⊗ ρ ≅ ρ ⊗ 𝟙_m` iff `m = dim V` and
`ρ ≅ L_G^{⊕ r}` for `r = dim V / |G| ≥ 1`. In particular, `|G| ∣ dim V`, and `L_G` is unique of
minimal dimension `|G|`. Source: SCP10, Observation 6.6 footnote, lines 1904–1908. -/
theorem tensorSelf_equiv_tensorTrivial_iff_of_faithful [Fintype G] [DecidableEq G]
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (hV : 0 < Module.finrank ℂ V) (hfaith : Function.Injective ρ)
    (m : ℕ) :
    Nonempty ((ρ.tprod ρ).Equiv (ρ.tprod (Representation.trivial ℂ G (Fin m → ℂ)))) ↔
      m = Module.finrank ℂ V ∧ ∃ r : ℕ, 0 < r ∧ r * Fintype.card G = Module.finrank ℂ V ∧
        Nonempty (ρ.Equiv (multiplicityRegularRep G r)) := by
  classical
  have hker : ρ.ker = ⊥ := by
    ext g; exact ⟨fun h ↦ hfaith (h.trans (map_one ρ).symm), fun h ↦ by
      rw [Subgroup.mem_bot.mp h]; exact map_one ρ⟩
  have hrig := tensorSelf_equiv_tensorTrivial_iff ρ hV m
  rw [hrig.1, hrig.2]
  have hcard : Nat.card (G ⧸ ρ.ker) = Fintype.card G := by
    rw [hker, Nat.card_eq_fintype_card]; exact Fintype.card_congr QuotientGroup.quotientBot.toEquiv
  have hchar_mult (r : ℕ) (g : G) :
      (multiplicityRegularRep G r).character g =
        if g = 1 then ((r * Fintype.card G : ℕ) : ℂ) else 0 := by
    change LinearMap.trace ℂ _ (Matrix.mulVecLin (multiplicityRegularMatrix G r g)) = _
    rw [Matrix.trace_mulVecLin_eq]
    change (leftRegularMatrix G g ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)).trace = _
    rw [Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_fin, trace_leftRegularMatrix]
    split_ifs <;> push_cast <;> ring
  let := Fintype.ofFinite (G ⧸ ρ.ker)
  have heq_rep (r : ℕ) :
      Nonempty (ρ.Equiv (inflatedMultiplicityRegularRep ρ.ker r)) ↔
        Nonempty (ρ.Equiv (multiplicityRegularRep G r)) := by
    rw [nonempty_equiv_iff_character_eq_general, nonempty_equiv_iff_character_eq_general]
    have hsame : (inflatedMultiplicityRegularRep ρ.ker r).character =
        (multiplicityRegularRep G r).character := funext fun g ↦ by
      rw [character_inflatedMultiplicityRegularRep, hchar_mult, hcard]
      simp only [hker, Subgroup.mem_bot]
    rw [hsame]
  simp only [hcard, heq_rep]

/-- **Sub-regular faithful no-go:** no faithful representation whose dimension is not divisible by
`|G|` (in particular `0 < dim V < |G|`) satisfies `ρ ⊗ ρ ≅ ρ ⊗ 𝟙_m` for any `m : ℕ`.
Source: SCP10, Observation 6.6 footnote, lines 1904–1908. -/
theorem not_tensorSelf_equiv_tensorTrivial_of_faithful_not_dvd [Fintype G]
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (hV : 0 < Module.finrank ℂ V) (hfaith : Function.Injective ρ)
    (hdvd : ¬ Fintype.card G ∣ Module.finrank ℂ V) (m : ℕ) :
    ¬ Nonempty ((ρ.tprod ρ).Equiv (ρ.tprod (Representation.trivial ℂ G (Fin m → ℂ)))) := by
  classical
  rw [tensorSelf_equiv_tensorTrivial_iff_of_faithful ρ hV hfaith m]
  rintro ⟨_, r, _, hmul, _⟩
  exact hdvd ⟨r, by linarith⟩

/-- **Non-abelian minimal semi-regular no-go:** for every non-abelian finite group `G`, the
minimal (multiplicity-one) unitary semi-regular representation `V = ⨁_i D^i` is faithful and
semi-regular of dimension `0 < ∑_i d_i < |G|`, and therefore satisfies `V ⊗ V ≇ V ⊗ 𝟙_m` for every
`m : ℕ`. Source: SCP10, Observation 6.6 footnote & Section 7, lines 1904–1908, 2947–2988. -/
theorem not_tensorSelf_equiv_tensorTrivial_minimalSemiRegular_of_not_comm [Fintype G]
    (hnoncomm : ¬ ∀ g h : G, g * h = h * g) :
    ∃ (K : ℕ) (d : Fin K → ℕ) (D : ∀ i, G →* Matrix (Fin (d i)) (Fin (d i)) ℂ),
      let U := blockMatrixRepresentation d D
      let ρ : Representation ℂ G ((Σ i, Fin (d i)) → ℂ) := Matrix.toLinAlgEquiv'.toMonoidHom.comp U
      (∀ i, 0 < d i) ∧ (∀ g, U g ∈ Matrix.unitaryGroup (Σ i, Fin (d i)) ℂ) ∧
      ρ.IsSemiRegular ∧ Function.Injective ρ ∧
      0 < Module.finrank ℂ ((Σ i, Fin (d i)) → ℂ) ∧
      Module.finrank ℂ ((Σ i, Fin (d i)) → ℂ) < Fintype.card G ∧
      ∀ m : ℕ, ¬ Nonempty ((ρ.tprod ρ).Equiv
        (ρ.tprod (Representation.trivial ℂ G (Fin m → ℂ)))) := by
  classical
  obtain ⟨K, d, D, hd, hUunit, hSemi, hlt_iff, _⟩ :=
    exists_smallestSemiRegular_dimension_strict_iff_not_mul_comm.{0} (G := G)
  let U := blockMatrixRepresentation d D
  let ρ : Representation ℂ G ((Σ i, Fin (d i)) → ℂ) := Matrix.toLinAlgEquiv'.toMonoidHom.comp U
  have hfaith : Function.Injective ρ :=
    (Representation.linearIndependent_of_isSemiRegular ρ hSemi).injective
  have hdim_eq : Module.finrank ℂ ((Σ i, Fin (d i)) → ℂ) = ∑ i, d i := by
    simp [Fintype.card_sigma, Fintype.card_fin]
  have hlt : Module.finrank ℂ ((Σ i, Fin (d i)) → ℂ) < Fintype.card G :=
    hdim_eq ▸ hlt_iff.mpr hnoncomm
  have hpos : 0 < Module.finrank ℂ ((Σ i, Fin (d i)) → ℂ) := by
    by_contra h0; simp only [not_lt, Nat.le_zero] at h0
    have hsub : Subsingleton ((Σ i, Fin (d i)) → ℂ) :=
      Module.finrank_zero_iff.mp h0
    have h1 : ∀ a b : G, a = b := fun a b ↦ hfaith (Subsingleton.elim _ _)
    exact hnoncomm fun a b ↦ by rw [h1 a 1, h1 b 1]
  refine ⟨K, d, D, hd, hUunit, hSemi, hfaith, hpos, hlt, fun m ↦
    not_tensorSelf_equiv_tensorTrivial_of_faithful_not_dvd ρ hpos hfaith
      (Nat.not_dvd_of_pos_of_lt hpos hlt) m⟩

end CharacterRigidityClassification
end TNLean.PEPS
