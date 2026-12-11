/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Operator.Boundary.PreBialgebraDualWeakHopfAxioms
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.MPO.MixedActiveMultiplicityRealization

/-!
# Böhm–Nill–Szlachányi C*-weak-Hopf axioms for active mixed-path realizations

Upgrades `MixedActiveMultiplicityFusionData` (`r ≥ 1`, `m : Fin r → ℕ`, `m unit = 1`) and
`MixedActiveMultiBlockFusionData` (`m = 1`) to the Böhm--Nill--Szlachányi C\*-weak-Hopf axioms on
`PreBialgebraDual D.boundaryStar` with `T = D.weakHopfRepresentation.pullThrough` and
`Ω = D.weakHopfRepresentation.integral`.

**Scope restriction (complete endpoint fusion and antipode sector-isometry):**
weak-counit multiplicativity uses complete endpoint fusion (`Δ_B(1_B) = P₀ ⊗ P₀ + P₁ ⊗ P₁`),
and the antipode axioms for `S(X) = (σ X)ᴴ` use blocked-word sector row/column isometry
at `D.spanLength`. Documented in `docs/paper-gaps/glm23_mixed_weak_hopf_realization.tex`.

## References
* Böhm--Nill--Szlachányi, J. Algebra 221 (1999), 385--438, Definitions 2.1 and 3.1.
* Garre-Rubio--Lootens--Molnár, arXiv:2203.12563v3, Section 5 and Appendix B.
* Molnár et al., arXiv:2204.05940v1, Section 4 and Section 6.
-/

set_option maxSynthPendingDepth 3
open scoped Matrix BigOperators Kronecker TensorProduct ComplexOrder
open MPOTensor (PreBialgebraBoundaryStar PreBialgebraDual CompleteZipperFusionFamily
  physicalAdjointTensor physicalAdjointTensor_changePhysicalBasis changePhysicalBasis_conj_bond)
open MPOTensor.CompleteZipperFusionFamily (WordBoundaryPreBialgebra wordBoundaryAntipodeLike
  wordBoundaryAntipodeLike_apply tensorPairEquiv_comul tensorPairEquiv_tmul
  biorthogonalAnalysis biorthogonalSynthesis biorthogonalAnalysis_mul_synthesis
  boundaryStarOfWordGauge_wordLetter)
open MPOTensor.CompleteZipperFusionFamily.WordBoundaryPreBialgebra (letter
  toBoundarySpaceAlgEquiv toBoundarySpaceAlgEquiv_letter span_letter_eq_top comul_letter
  counit_apply)
open MPOTensor.PreBialgebraDual (comul₂ mul₃ targetCounitMap sourceCounitMap dualMapOfEnd)
noncomputable section

namespace MPSTensor.MPOSymmetry

/-! ### Böhm–Nill–Szlachányi C*-weak-Hopf predicates and sector projectors -/

/-- Both weak-unit comultiplication laws on `PreBialgebraDual σ`.
Source: Böhm--Nill--Szlachányi, J. Algebra 221 (1999), Definition 2.1 (2.4). -/
def IsWeakUnitComul {B : Type*} [Ring B] [Algebra ℂ B] [PreBialgebra ℂ B]
    [FiniteDimensional ℂ B] (σ : PreBialgebraBoundaryStar B) : Prop :=
  let Δ1 := Coalgebra.comul (R := ℂ) (1 : PreBialgebraDual σ)
  let L := Δ1 ⊗ₜ[ℂ] (1 : PreBialgebraDual σ)
  let R := (TensorProduct.assoc ℂ _ _ _).symm ((1 : PreBialgebraDual σ) ⊗ₜ[ℂ] Δ1)
  L * R = comul₂ (PreBialgebraDual σ) 1 ∧ R * L = comul₂ (PreBialgebraDual σ) 1

/-- Both weak-counit multiplication laws on `PreBialgebraDual σ`.
Source: Böhm--Nill--Szlachányi, J. Algebra 221 (1999), Definition 2.1 (2.3). -/
def IsWeakCounitMul {B : Type*} [Ring B] [Algebra ℂ B] [PreBialgebra ℂ B]
    [FiniteDimensional ℂ B] (σ : PreBialgebraBoundaryStar B) : Prop :=
  let ε := Coalgebra.counit (R := ℂ) (A := PreBialgebraDual σ)
  (∀ f g h, LinearMap.mul' ℂ ℂ (TensorProduct.map (ε ∘ₗ LinearMap.mulLeft ℂ f)
      (ε ∘ₗ LinearMap.mulRight ℂ h) (Coalgebra.comul g)) = ε (f * g * h)) ∧
  (∀ f g h, LinearMap.mul' ℂ ℂ (TensorProduct.map (ε ∘ₗ LinearMap.mulRight ℂ h)
      (ε ∘ₗ LinearMap.mulLeft ℂ f) (Coalgebra.comul g)) = ε (f * g * h))

/-- Full Böhm--Nill--Szlachányi C\*-weak-Hopf algebra axioms on `PreBialgebraDual σ` with
antipode `T`, two-sided convolution-normalized functional `Ω`, C\*-positivity
`star f * f = 0 → f = 0`, and strict non-unitality `Δ(1) ≠ 1 ⊗ 1`.
Source: Böhm--Nill--Szlachányi, J. Algebra 221 (1999), Definitions 2.1 and 3.1. -/
def IsBNSWeakHopfData {B : Type*} [Ring B] [Algebra ℂ B] [PreBialgebra ℂ B]
    [FiniteDimensional ℂ B] (σ : PreBialgebraBoundaryStar B)
    (T : PreBialgebraDual σ →ₗ[ℂ] PreBialgebraDual σ) (Ω : PreBialgebraDual σ) : Prop :=
  let Δ := Coalgebra.comul (R := ℂ) (A := PreBialgebraDual σ)
  let ε := Coalgebra.counit (R := ℂ) (A := PreBialgebraDual σ)
  IsWeakUnitComul σ ∧ IsWeakCounitMul σ ∧ (Δ 1 ≠ 1 ⊗ₜ[ℂ] 1) ∧
  (∀ f : PreBialgebraDual σ, star f * f = 0 → f = 0) ∧
  (∀ f g, T (f * g) = T g * T f) ∧ T 1 = 1 ∧
  (∀ f, Δ (T f) = TensorProduct.comm ℂ _ _ (TensorProduct.map T T (Δ f))) ∧
  (∀ f, ε (T f) = ε f) ∧ (∀ f, T (T f) = f) ∧ (∀ f, T (star f) = star (T f)) ∧
  (∀ f, LinearMap.mul' ℂ _ (TensorProduct.map LinearMap.id T (Δ f)) = targetCounitMap _ f) ∧
  (∀ f, LinearMap.mul' ℂ _ (TensorProduct.map T LinearMap.id (Δ f)) = sourceCounitMap _ f) ∧
  (∀ f, mul₃ _ (TensorProduct.map (TensorProduct.map T LinearMap.id) T (comul₂ _ f)) = T f) ∧
  (LinearMap.mul' ℂ _ (TensorProduct.map LinearMap.id T (Δ Ω)) = 1) ∧
  (LinearMap.mul' ℂ _ (TensorProduct.map T LinearMap.id (Δ Ω)) = 1)

/-- Blockwise endpoint sector projector (`false` for endpoint 0, `true` for endpoint 1). -/
def mixedSectorProj {r : ℕ} (χ₀ χ₁ : Fin r → ℕ) (b : Bool) (a : Fin r) :
    Matrix (Fin (χ₀ a + χ₁ a)) (Fin (χ₀ a + χ₁ a)) ℂ :=
  (if b then Matrix.fromBlocks (0 : Matrix (Fin (χ₀ a)) (Fin (χ₀ a)) ℂ) 0 0 1
    else Matrix.fromBlocks (1 : Matrix (Fin (χ₀ a)) (Fin (χ₀ a)) ℂ) 0 0 0).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm

/-- Blocked-word sector row-isometry at length `L`. -/
def IsMixedWordRowIsometry {r D₀ D₁ L : ℕ} {d : Fin r → ℕ} (hL : 0 < L)
    (P : Bool → ∀ a : Fin r, Matrix (Fin (d a)) (Fin (d a)) ℂ)
    (T : ∀ a : Fin r, (Fin L → Fin ((D₀ + D₁) * (D₀ + D₁))) ×
      (Fin L → Fin ((D₀ + D₁) * (D₀ + D₁))) → Matrix (Fin (d a)) (Fin (d a)) ℂ) : Prop :=
  ∀ a u v, ∑ w, T a (u, w) * (T a (v, w))ᴴ =
    if u = v ∧ IsMixedChainCompatible D₀ D₁ u then P (physLeftSide D₀ D₁ (u ⟨0, hL⟩)) a else 0

/-- Blocked-word sector column-isometry at length `L`. -/
def IsMixedWordColIsometry {r D₀ D₁ L : ℕ} {d : Fin r → ℕ} (hL : 0 < L)
    (P : Bool → ∀ a : Fin r, Matrix (Fin (d a)) (Fin (d a)) ℂ)
    (T : ∀ a : Fin r, (Fin L → Fin ((D₀ + D₁) * (D₀ + D₁))) ×
      (Fin L → Fin ((D₀ + D₁) * (D₀ + D₁))) → Matrix (Fin (d a)) (Fin (d a)) ℂ) : Prop :=
  ∀ a u v, ∑ w, (T a (w, u))ᴴ * T a (w, v) =
    if u = v ∧ IsMixedChainCompatible D₀ D₁ u then
      P (physRightSide D₀ D₁ (u ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩)) a else 0

private theorem mixedSectorProj_apply {r : ℕ} (χ₀ χ₁ : Fin r → ℕ) (b : Bool) (a : Fin r) (x y) :
    mixedSectorProj χ₀ χ₁ b a x y =
      if (finSumFinEquiv.symm x).isRight = b ∧ x = y then 1 else 0 := by
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective x; obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective y
  simp only [mixedSectorProj, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    finSumFinEquiv.injective.eq_iff]
  cases b <;> rcases x with _ | _ <;> rcases y with _ | _ <;> simp [Matrix.one_apply]

private theorem mixedSectorProj_props {r : ℕ} (χ₀ χ₁ : Fin r → ℕ) :
    (mixedSectorProj χ₀ χ₁ false + mixedSectorProj χ₀ χ₁ true = 1) ∧
    (∀ b₁ b₂, mixedSectorProj χ₀ χ₁ b₁ * mixedSectorProj χ₀ χ₁ b₂ =
      if b₁ = b₂ then mixedSectorProj χ₀ χ₁ b₁ else 0) ∧
    (∀ b a, (mixedSectorProj χ₀ χ₁ b a)ᴴ = mixedSectorProj χ₀ χ₁ b a) :=
  ⟨funext fun a ↦ by
    ext x y; simp only [Pi.add_apply, Pi.one_apply, Matrix.add_apply, mixedSectorProj_apply,
      Matrix.one_apply]
    cases (finSumFinEquiv.symm x).isRight <;> by_cases h : x = y <;> simp [h],
   fun b₁ b₂ ↦ funext fun a ↦ by cases b₁ <;> cases b₂ <;> simp [mixedSectorProj,
    Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply],
   fun b a ↦ by cases b <;> simp [mixedSectorProj, Matrix.conjTranspose_submatrix,
    Matrix.fromBlocks_conjTranspose]⟩

private theorem mixedSectorProj_unit_eq_single {r : ℕ} {χ₀ χ₁ : Fin r → ℕ} {u : Fin r}
    (hχ₀ : χ₀ u = 1) (hχ₁ : χ₁ u = 1) (b : Bool) :
    mixedSectorProj χ₀ χ₁ b u =
      Matrix.single (unitSideBond (by omega : 0 < χ₀ u) (by omega : 0 < χ₁ u) b)
        (unitSideBond (by omega : 0 < χ₀ u) (by omega : 0 < χ₁ u) b) 1 := by
  ext x y; obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective x
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective y
  simp only [mixedSectorProj_apply, Matrix.single_apply, unitSideBond, Equiv.symm_apply_apply,
    finSumFinEquiv.injective.eq_iff]
  cases b <;> rcases x with _ | _ <;> rcases y with _ | _ <;>
    simp [show ∀ i : Fin (χ₀ u), i = ⟨0, by omega⟩ from fun _ ↦ Fin.ext (by omega),
      show ∀ i : Fin (χ₁ u), i = ⟨0, by omega⟩ from fun _ ↦ Fin.ext (by omega)]

private theorem unitSideBond_injective {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Function.Injective (unitSideBond hm hn) := fun b₁ b₂ h ↦ by
  have h' := finSumFinEquiv.injective h; cases b₁ <;> cases b₂ <;> simp at h' ⊢
private theorem tracePairing_unit_allOnes {r : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (Fus : CompleteZipperFusionFamily (Fin r) α) (unit : Fin r) (W : Fus.BoundarySpace)
    (hW : ∀ c, W c = if c = unit then Matrix.of fun _ _ ↦ (1 : ℂ) else 0) (X) :
    Fus.tracePairing W X = ((Matrix.of fun _ _ ↦ (1 : ℂ)) * X unit).trace := by
  rw [CompleteZipperFusionFamily.tracePairing_apply, Finset.sum_eq_single unit
    (fun c _ hc ↦ by simp [hW c, hc]) (by simp)]; simp [hW unit]

/-! ### Matrix, positivity, fusion, and gauge lemmas -/
private theorem eq_zero_of_sum_conjTranspose_mul_eq_zero {ι m n : Type} [Fintype ι] [Fintype m]
    {B : ι → Matrix m n ℂ} (h : ∑ w, (B w)ᴴ * B w = 0) (w : ι) : B w = 0 := by
  ext i j
  have hre : ∑ w' : ι, ∑ i' : m, Complex.normSq (B w' i' j) = 0 := by
    have h0 := congrArg Complex.re (congrFun (congrFun h j) j)
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply,
      Complex.zero_re] at h0
    convert h0 using 2 with w' _ i' _; simp [Complex.normSq_apply, Complex.mul_re]
  exact Complex.normSq_eq_zero.1 <|
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Complex.normSq_nonneg _).1
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Complex.normSq_nonneg _).1 hre w (Finset.mem_univ _)) i (Finset.mem_univ _)
private theorem trace_allOnes_mul_single_mul {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℂ) (a b) :
    ((Matrix.of fun _ _ ↦ (1 : ℂ)) * (P * Matrix.single a b 1)).trace *
        ((Matrix.of fun _ _ ↦ (1 : ℂ)) * (Matrix.single a b 1 * Q)).trace =
      ((Matrix.of fun _ _ ↦ (1 : ℂ)) * (P * Matrix.single a b 1 * Q)).trace := by
  set J : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun _ _ ↦ 1
  rw [← Matrix.mul_assoc J P, Matrix.trace_mul_single, ← Matrix.mul_assoc J,
    Matrix.trace_mul_comm (J * _), ← Matrix.mul_assoc Q J, Matrix.trace_mul_single,
    ← Matrix.mul_assoc J (P * _), Matrix.trace_mul_comm (J * _), ← Matrix.mul_assoc Q J,
    ← Matrix.mul_assoc (Q * J) P, Matrix.trace_mul_single]
  simp only [J, Matrix.mul_apply, Matrix.of_apply, one_mul, mul_one, op_smul_eq_smul, one_smul]
  rw [← Finset.mul_sum, mul_comm]
private theorem trace_allOnes_single_mul_single {n : ℕ} (a b c d : Fin n) :
    Matrix.trace ((Matrix.of fun (_ _ : Fin n) ↦ (1 : ℂ)) *
      (Matrix.single a b 1 * Matrix.single c d 1)) = if b = c then 1 else 0 := by
  by_cases h : b = c
  · subst h; rw [Matrix.single_mul_single_same]; simp [Matrix.trace_mul_single]
  · simp [Matrix.single_mul_single_of_ne _ _ _ _ h, h]
private theorem completeFusion_of_card_eq {r d : ℕ} {χ : Fin r → ℕ} {N : Fin r → Fin r → Fin r → ℕ}
    {T : ∀ a, MPTensor (Fin d × Fin d) (Fin (χ a))} {a b : Fin r}
    {V : ∀ c, Fin (N a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ}
    {W : ∀ c, Fin (N a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ}
    (hF : MPSTensor.IsBiorthogonalDecomposition (MPOTensor.mulTensor (T a) (T b))
      (fun q : (c : Fin r) × Fin (N a b c) ↦ T q.1) (fun q ↦ V q.1 q.2) (fun q ↦ W q.1 q.2))
    (hCard : ∑ c, N a b c * χ c = χ a * χ b) : ∑ c, ∑ μ, W c μ * V c μ = 1 := by
  let e := Fintype.equivOfCardEq (show Fintype.card ((c : Fin r) × (Fin (N a b c) × Fin (χ c))) =
    Fintype.card (Fin (χ a) × Fin (χ b)) by simp [Fintype.card_sigma, hCard])
  have h2 : (biorthogonalSynthesis (D := χ) W).submatrix e id *
      (biorthogonalAnalysis (D := χ) V).submatrix id e = 1 := mul_eq_one_comm.mp <| by
    rw [Matrix.submatrix_mul_equiv, biorthogonalAnalysis_mul_synthesis hF]
    ext _ _; simp [Matrix.one_apply]
  ext p q; obtain ⟨x, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨y, rfl⟩ := finProdFinEquiv.surjective q
  have hxy := congrFun (congrFun h2 (e.symm x)) (e.symm y)
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Equiv.apply_symm_apply,
    Matrix.one_apply, e.symm.injective.eq_iff] at hxy
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply, finProdFinEquiv.injective.eq_iff,
    ← hxy, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Fintype.sum_prod_type]; rfl
section BiorthogonalCoproduct
variable {r : ℕ} {χ₀ χ₁ : Fin r → ℕ} {N : Fin r → Fin r → Fin r → ℕ}
variable {VF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ c)) (Fin (χ₀ a * χ₀ b)) ℂ}
  {WF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ}
  {VF₁ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ c)) (Fin (χ₁ a * χ₁ b)) ℂ}
  {WF₁ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ}
private theorem biorthogonal_coproduct_sectorProj
    (hComp₀ : ∀ a b, ∑ c, ∑ μ, WF₀ a b c μ * VF₀ a b c μ = 1)
    (hComp₁ : ∀ a b, ∑ c, ∑ μ, WF₁ a b c μ * VF₁ a b c μ = 1) (b : Bool) (a b' : Fin r) :
    biorthogonalSynthesis (D := fun c ↦ χ₀ c + χ₁ c)
        (fun c μ ↦ mixedEndpointMPOFusionSynthesis (WF₀ a b' c μ) (WF₁ a b' c μ)) *
      Matrix.blockDiagonal' (fun c : Fin r ↦
        (1 : Matrix (Fin (N a b' c)) (Fin (N a b' c)) ℂ) ⊗ₖ mixedSectorProj χ₀ χ₁ b c) *
      biorthogonalAnalysis (D := fun c ↦ χ₀ c + χ₁ c)
        (fun c μ ↦ mixedEndpointMPOFusionAnalysis (VF₀ a b' c μ) (VF₁ a b' c μ)) =
      mixedSectorProj χ₀ χ₁ b a ⊗ₖ mixedSectorProj χ₀ χ₁ b b' := by
  let S c μ := mixedEndpointMPOFusionSynthesis (WF₀ a b' c μ) (WF₁ a b' c μ)
  let A c μ := mixedEndpointMPOFusionAnalysis (VF₀ a b' c μ) (VF₁ a b' c μ)
  let Dm := Matrix.blockDiagonal' (fun c : Fin r ↦
    (1 : Matrix (Fin (N a b' c)) (Fin (N a b' c)) ℂ) ⊗ₖ mixedSectorProj χ₀ χ₁ b c)
  ext ⟨x, y⟩ ⟨x', y'⟩
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective x; obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective y
  obtain ⟨x', rfl⟩ := finSumFinEquiv.surjective x'; obtain ⟨y', rfl⟩ := finSumFinEquiv.surjective y'
  have hCop : (biorthogonalSynthesis (D := fun c ↦ χ₀ c + χ₁ c) S * Dm *
        biorthogonalAnalysis (D := fun c ↦ χ₀ c + χ₁ c) A) (finSumFinEquiv x, finSumFinEquiv y)
        (finSumFinEquiv x', finSumFinEquiv y') =
      ∑ c, ∑ μ, (S c μ * mixedSectorProj χ₀ χ₁ b c * A c μ)
        (finProdFinEquiv (finSumFinEquiv x, finSumFinEquiv y))
        (finProdFinEquiv (finSumFinEquiv x', finSumFinEquiv y')) := by
    rw [Matrix.mul_apply, Fintype.sum_sigma]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have hSC (z) : (biorthogonalSynthesis (D := fun c ↦ χ₀ c + χ₁ c) S * Dm)
          (finSumFinEquiv x, finSumFinEquiv y) ⟨c, μ, z⟩ = (S c μ * mixedSectorProj χ₀ χ₁ b c)
          (finProdFinEquiv (finSumFinEquiv x, finSumFinEquiv y)) z := by
      rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single c (fun _ _ h ↦
        Finset.sum_eq_zero fun _ _ ↦ by
          dsimp only [Dm]; rw [Matrix.blockDiagonal'_apply_ne _ _ _ h, mul_zero]) (by simp)]
      simp [Dm, biorthogonalSynthesis, Matrix.blockDiagonal'_apply_eq, Matrix.one_apply,
        Fintype.sum_prod_type, Matrix.mul_apply]
    simp_rw [hSC]; rfl
  change _ = _; rw [hCop]
  have hfb {p q : Type} (M₁ : Matrix p p ℂ) (M₂ : Matrix p q ℂ) (M₃ : Matrix q p ℂ)
      (M₄ : Matrix q q ℂ) : (Matrix.fromBlocks M₁ M₂ M₃ M₄).submatrix Sum.inl Sum.inl = M₁ ∧
      (Matrix.fromBlocks M₁ M₂ M₃ M₄).submatrix Sum.inl Sum.inr = M₂ ∧
      (Matrix.fromBlocks M₁ M₂ M₃ M₄).submatrix Sum.inr Sum.inl = M₃ ∧
      (Matrix.fromBlocks M₁ M₂ M₃ M₄).submatrix Sum.inr Sum.inr = M₄ := ⟨rfl, rfl, rfl, rfl⟩
  simp_rw [show ∀ c μ, (S c μ * mixedSectorProj χ₀ χ₁ b c * A c μ)
      (finProdFinEquiv (finSumFinEquiv x, finSumFinEquiv y))
      (finProdFinEquiv (finSumFinEquiv x', finSumFinEquiv y')) = match b, x, y, x', y' with
      | false, .inl α, .inl β, .inl γ, .inl δ =>
        (WF₀ a b' c μ * VF₀ a b' c μ) (finProdFinEquiv (α, β)) (finProdFinEquiv (γ, δ))
      | true, .inr α, .inr β, .inr γ, .inr δ =>
        (WF₁ a b' c μ * VF₁ a b' c μ) (finProdFinEquiv (α, β)) (finProdFinEquiv (γ, δ))
      | _, _, _, _, _ => 0 from fun c μ ↦ by
    dsimp only [S, A]; rw [mixedSectorProj, mixedEndpointMPOFusion_sandwich]
    simp only [Matrix.submatrix_apply, show ∀ (u : Fin (χ₀ a) ⊕ Fin (χ₁ a))
      (v : Fin (χ₀ b') ⊕ Fin (χ₁ b')), (mixedEndpointActedEquiv _ _ _ _).symm
        (finProdFinEquiv (finSumFinEquiv u, finSumFinEquiv v)) = (u, v) from
      fun _ _ ↦ by simp [mixedEndpointActedEquiv], mixedEndpointFusion_sandwich_apply]
    cases b <;> rcases x with _ | _ <;> rcases y with _ | _ <;>
      rcases x' with _ | _ <;> rcases y' with _ | _ <;> simp [hfb]]
  cases b <;> rcases x with x | x <;> rcases y with y | y <;> rcases x' with x' | x' <;>
    rcases y' with y' | y' <;> simp only [Finset.sum_const_zero, Matrix.kroneckerMap_apply,
      mixedSectorProj_apply, Equiv.symm_apply_apply, finSumFinEquiv.injective.eq_iff,
      Sum.isRight_inl, Sum.isRight_inr, Bool.false_eq_true, Bool.true_eq_false, false_and, true_and,
      ↓reduceIte, mul_zero, zero_mul, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq]
  · by_cases hx : x = x' <;> by_cases hy : y = y' <;>
      simpa [hx, hy, Matrix.sum_apply, Matrix.one_apply, finProdFinEquiv.injective.eq_iff] using
        congrFun (congrFun (hComp₀ a b') (finProdFinEquiv (x, y))) (finProdFinEquiv (x', y'))
  · by_cases hx : x = x' <;> by_cases hy : y = y' <;>
      simpa [hx, hy, Matrix.sum_apply, Matrix.one_apply, finProdFinEquiv.injective.eq_iff] using
        congrFun (congrFun (hComp₁ a b') (finProdFinEquiv (x, y))) (finProdFinEquiv (x', y'))

private theorem isometricFusion_of_biorthogonal
    (hIsoF₀ : ∀ a b c μ, VF₀ a b c μ = (WF₀ a b c μ)ᴴ)
    (hIsoF₁ : ∀ a b c μ, VF₁ a b c μ = (WF₁ a b c μ)ᴴ) (a b : Fin r) :
    biorthogonalAnalysis (D := fun c ↦ χ₀ c + χ₁ c)
      (fun c μ ↦ mixedEndpointMPOFusionAnalysis (VF₀ a b c μ) (VF₁ a b c μ)) =
    (biorthogonalSynthesis (D := fun c ↦ χ₀ c + χ₁ c)
      (fun c μ ↦ mixedEndpointMPOFusionSynthesis (WF₀ a b c μ) (WF₁ a b c μ)))ᴴ := by
  ext ⟨c, μ, y⟩ x
  simp only [biorthogonalAnalysis, biorthogonalSynthesis, Matrix.conjTranspose_apply,
    mixedEndpointMPOFusionAnalysis, mixedEndpointMPOFusionSynthesis, Matrix.submatrix_apply,
    mixedEndpointFusionAnalysis, mixedEndpointFusionSynthesis]
  rcases finSumFinEquiv.symm y with _ | _ <;>
    rcases (mixedEndpointActedEquiv _ _ _ _).symm (finProdFinEquiv x) with ⟨_ | _, _ | _⟩ <;>
    simp [hIsoF₀, hIsoF₁, Matrix.conjTranspose_apply]
end BiorthogonalCoproduct
private theorem blockOp_unitaryGauge {r d L : ℕ} {D : Fin r → ℕ} {dual : Fin r → Fin r}
    {M : ∀ a : Fin r, MPOTensor d (D a)}
    (U : ∀ a, Matrix (Fin (D a)) (Fin (D (dual a))) ℂ) (hU : ∀ a, (U a)ᴴ * U a = 1)
    (hAdj : ∀ a i k, physicalAdjointTensor (M a) (i, k) = U a * M (dual a) (i, k) * (U a)ᴴ)
    (hL : 0 < L) (c : Fin r) (u v : Fin L → Fin d) :
    (U c).map (starRingEnd ℂ) * ((M (dual c)).blockOp L (u, v)).map (starRingEnd ℂ) *
      ((U c)ᴴ).map (starRingEnd ℂ) = (M c).blockOp L (v, u) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'; clear hL
  have hU' : ((U c)ᴴ).map (starRingEnd ℂ) * (U c).map (starRingEnd ℂ) = 1 := by
    rw [← Matrix.map_mul, hU c, Matrix.map_one (starRingEnd ℂ) (map_zero _) (map_one _)]
  have h1 (i k) : (U c).map (starRingEnd ℂ) * (M (dual c) (i, k)).map (starRingEnd ℂ) *
      ((U c)ᴴ).map (starRingEnd ℂ) = M c (k, i) := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← hAdj c i k]; ext _ _; simp [physicalAdjointTensor]
  induction n with
  | zero => simpa [MPTensor.blockOp_one] using h1 (u 0) (v 0)
  | succ n ih =>
    rw [MPTensor.blockOp_succ_apply (M (dual c)) (n + 1) u v, MPTensor.blockOp_succ_apply
      (M c) (n + 1) v u, Matrix.map_mul, ← h1 (u 0) (v 0), ← ih (u ∘ Fin.succ) (v ∘ Fin.succ)]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (((U c)ᴴ).map (starRingEnd ℂ)), hU', Matrix.one_mul]

/-! ### Shared word-boundary weak-Hopf core (opaque `Fus`, `σ` for fast elaboration) -/

private structure WordCore {r D₀ D₁ L : ℕ}
    (Fus : CompleteZipperFusionFamily (Fin r) (Fin L → Fin ((D₀ + D₁) * (D₀ + D₁))))
    (ε : Fus.BoundarySpace →ₗ[ℂ] ℂ)
    (hε_l : ∀ u v, (∑ w, ε (Fus.letter u w) • Fus.letter w v) = Fus.letter u v)
    (hε_r : ∀ u v, (∑ w, ε (Fus.letter w v) • Fus.letter u w) = Fus.letter u v)
    (σ : PreBialgebraBoundaryStar (Fus.WordBoundaryPreBialgebra ε hε_l hε_r)) where
  hL : 0 < L
  unit : Fin r
  sideBond : Bool → Fin (Fus.bondDim unit)
  hSideInj : Function.Injective sideBond
  P : Bool → Fus.BoundarySpace
  hP_add : P false + P true = 1
  hP_mul : ∀ b₁ b₂, P b₁ * P b₂ = if b₁ = b₂ then P b₁ else 0
  hP_star : ∀ b a, (P b a)ᴴ = P b a
  hP_unit : ∀ b, P b unit = Matrix.single (sideBond b) (sideBond b) 1
  hε_eq : ∀ X : Fus.BoundarySpace, ε X = ((Matrix.of fun _ _ ↦ (1 : ℂ)) * X unit).trace
  hUnitLetter : ∀ u v : Fin L → Fin ((D₀ + D₁) * (D₀ + D₁)),
    Fus.tensor unit (u, v) = if u = v ∧ IsMixedChainCompatible D₀ D₁ u then
      Matrix.single (sideBond (physLeftSide D₀ D₁ (u ⟨0, hL⟩)))
        (sideBond (physRightSide D₀ D₁ (u ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩))) 1 else 0
  hσ_word : ∀ u v : Fin L → Fin ((D₀ + D₁) * (D₀ + D₁)),
    σ.equiv (letter (Fus := Fus) (ε := ε) (hε_l := hε_l) (hε_r := hε_r) u v) = letter v u

section WordCoreProofs
variable {r D₀ D₁ L : ℕ}
variable {Fus : CompleteZipperFusionFamily (Fin r) (Fin L → Fin ((D₀ + D₁) * (D₀ + D₁)))}
  {ε : Fus.BoundarySpace →ₗ[ℂ] ℂ}
  {hε_l : ∀ u v, (∑ w, ε (Fus.letter u w) • Fus.letter w v) = Fus.letter u v}
  {hε_r : ∀ u v, (∑ w, ε (Fus.letter w v) • Fus.letter u w) = Fus.letter u v}
  {σ : PreBialgebraBoundaryStar (Fus.WordBoundaryPreBialgebra ε hε_l hε_r)}

private def wordIntegral (C : WordCore Fus ε hε_l hε_r σ) : PreBialgebraDual σ :=
  ⟨WithConv.toConv
    { toFun := fun X ↦ (toBoundarySpaceAlgEquiv X C.unit).trace
      map_add' := fun _ _ ↦ by simp [Matrix.trace_add]
      map_smul' := fun _ _ ↦ by simp }⟩
private theorem word_end_ext (F G : Fus.WordBoundaryPreBialgebra ε hε_l hε_r →ₗ[ℂ]
    Fus.WordBoundaryPreBialgebra ε hε_l hε_r)
    (h : ∀ u v a, toBoundarySpaceAlgEquiv (F (letter u v)) a =
      toBoundarySpaceAlgEquiv (G (letter u v)) a) (X) : F X = G X :=
  LinearMap.congr_fun (LinearMap.ext_on_range span_letter_eq_top fun ⟨u, v⟩ ↦
    toBoundarySpaceAlgEquiv.injective <| funext (h u v)) X
@[elab_as_elim]
private theorem word_span_ind {p : Fus.WordBoundaryPreBialgebra ε hε_l hε_r → Prop}
    (h0 : p 0) (hadd : ∀ x y, p x → p y → p (x + y)) (hsmul : ∀ (a : ℂ) x, p x → p (a • x))
    (hlet : ∀ u v, p (letter u v)) (x) : p x := by
  induction (show x ∈ Submodule.span ℂ (Set.range fun uv :
      (Fin L → Fin ((D₀ + D₁) * (D₀ + D₁))) × _ ↦
      letter (Fus := Fus) (ε := ε) (hε_l := hε_l) (hε_r := hε_r) uv.1 uv.2) by
    rw [span_letter_eq_top]; trivial) using Submodule.span_induction with
  | zero => exact h0 | add _ _ _ _ ih₁ ih₂ => exact hadd _ _ ih₁ ih₂
  | smul a _ _ ih => exact hsmul a _ ih | mem _ hm => obtain ⟨⟨u, v⟩, rfl⟩ := hm; exact hlet u v
private theorem core_comul_sectorProj_and_one (C : WordCore Fus ε hε_l hε_r σ)
    (hCop : ∀ b a b', Fus.coproduct (C.P b) a b' = C.P b a ⊗ₖ C.P b b') :
    let eB := toBoundarySpaceAlgEquiv (Fus := Fus) (ε := ε) (hε_l := hε_l) (hε_r := hε_r)
    (∀ b, Coalgebra.comul (R := ℂ) (eB.symm (C.P b)) = eB.symm (C.P b) ⊗ₜ[ℂ] eB.symm (C.P b)) ∧
    Coalgebra.comul (R := ℂ) (1 : Fus.WordBoundaryPreBialgebra ε hε_l hε_r) =
      eB.symm (C.P false) ⊗ₜ[ℂ] eB.symm (C.P false) +
      eB.symm (C.P true) ⊗ₜ[ℂ] eB.symm (C.P true) := by
  let eB := toBoundarySpaceAlgEquiv (Fus := Fus) (ε := ε) (hε_l := hε_l) (hε_r := hε_r)
  have hP (b : Bool) : Coalgebra.comul (R := ℂ) (eB.symm (C.P b)) =
      eB.symm (C.P b) ⊗ₜ[ℂ] eB.symm (C.P b) :=
    Fus.tensorPairEquiv.injective <| funext fun a ↦ funext fun b' ↦ by
      change Fus.tensorPairEquiv (Fus.comul (C.P b)) a b' =
        Fus.tensorPairEquiv (C.P b ⊗ₜ[ℂ] C.P b) a b'
      rw [tensorPairEquiv_comul, tensorPairEquiv_tmul]; exact hCop b a b'
  exact ⟨hP, by rw [show (1 : Fus.WordBoundaryPreBialgebra ε hε_l hε_r) =
    eB.symm (C.P false) + eB.symm (C.P true) from eB.injective <| by simp [eB, C.hP_add],
    map_add, hP false, hP true]⟩
private theorem core_weakUnit_comul (C : WordCore Fus ε hε_l hε_r σ) : IsWeakUnitComul σ := by
  have hlet (x z : Fus.WordBoundaryPreBialgebra ε hε_l hε_r) (u v) :
      ((∑ w, Coalgebra.counit (R := ℂ) (x * letter u w) *
          Coalgebra.counit (R := ℂ) (letter w v * z)) =
        Coalgebra.counit (R := ℂ) (x * letter u v * z)) ∧
      ((∑ w, Coalgebra.counit (R := ℂ) (letter u w * z) *
          Coalgebra.counit (R := ℂ) (x * letter w v)) =
        Coalgebra.counit (R := ℂ) (x * letter u v * z)) := by
    simp only [counit_apply, C.hε_eq, map_mul, Pi.mul_apply, toBoundarySpaceAlgEquiv_letter,
      CompleteZipperFusionFamily.letter]
    by_cases huv : u = v ∧ IsMixedChainCompatible D₀ D₁ u
    · obtain ⟨rfl, hu⟩ := huv
      refine ⟨?_, ?_⟩ <;> rw [Finset.sum_eq_single u (fun _ _ hw ↦ by
        simp [C.hUnitLetter, hw.symm]) (by simp), C.hUnitLetter u u, ite_eq_left ⟨rfl, hu⟩]
      · exact trace_allOnes_mul_single_mul _ _ _ _
      · rw [mul_comm]; exact trace_allOnes_mul_single_mul _ _ _ _
    · rw [C.hUnitLetter u v, ite_eq_right huv, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_zero,
        Matrix.trace_zero]
      have hoff (w) : Fus.tensor C.unit (u, w) = 0 ∨ Fus.tensor C.unit (w, v) = 0 := by
        by_cases h1 : u = w ∧ IsMixedChainCompatible D₀ D₁ u
        · obtain ⟨rfl, hu⟩ := h1; right; simp [C.hUnitLetter, show u ≠ v from fun h ↦ huv ⟨h, hu⟩]
        · left; simp [C.hUnitLetter, h1]
      refine ⟨?_, ?_⟩ <;> exact Finset.sum_eq_zero fun w _ ↦ by
        rcases hoff w with h | h <;> simp [h]
  refine ⟨(PreBialgebraDual.weakUnit_comul_left_iff σ).2 fun x y z ↦ ?_,
    (PreBialgebraDual.weakUnit_comul_right_iff σ).2 fun x y z ↦ ?_⟩ <;>
    induction y using word_span_ind with
    | h0 => simp | hadd _ _ ih₁ ih₂ => simp [map_add, mul_add, add_mul, ih₁, ih₂]
    | hsmul _ _ ih => simp [map_smul, ih]
    | hlet u v =>
      rw [comul_letter, map_sum, map_sum]
      first | simpa [TensorProduct.map_tmul] using (hlet x z u v).1
            | simpa [TensorProduct.map_tmul] using (hlet x z u v).2
private theorem core_comul_one_ne_tmul (C : WordCore Fus ε hε_l hε_r σ) :
    Coalgebra.comul (R := ℂ) (1 : PreBialgebraDual σ) ≠ 1 ⊗ₜ[ℂ] 1 := by
  let eB := toBoundarySpaceAlgEquiv (Fus := Fus) (ε := ε) (hε_l := hε_l) (hε_r := hε_r)
  refine PreBialgebraDual.comul_one_ne_tmul_of_counit_mul_ne σ (eB.symm (C.P false))
    (eB.symm (C.P true)) ?_
  have hεb (b : Bool) : Coalgebra.counit (R := ℂ) (eB.symm (C.P b)) = 1 := by
    rw [counit_apply, C.hε_eq]; change ((Matrix.of fun _ _ ↦ (1 : ℂ)) * C.P b C.unit).trace = 1
    rw [C.hP_unit b, Matrix.trace_mul_single]; simp
  rw [show eB.symm (C.P false) * eB.symm (C.P true) = 0 from eB.injective <| by simp [C.hP_mul],
    map_zero, hεb false, hεb true, one_mul]; exact zero_ne_one
private theorem core_weakCounit_mul (C : WordCore Fus ε hε_l hε_r σ)
    (hCop : ∀ b a b', Fus.coproduct (C.P b) a b' = C.P b a ⊗ₖ C.P b b') : IsWeakCounitMul σ := by
  let eB := toBoundarySpaceAlgEquiv (Fus := Fus) (ε := ε) (hε_l := hε_l) (hε_r := hε_r)
  obtain ⟨hP, h1⟩ := core_comul_sectorProj_and_one C hCop
  obtain ⟨hWL, hWR⟩ := PreBialgebraDual.weakUnit_comul_of_two_orth_idempotents (eB.symm (C.P false))
    (eB.symm (C.P true)) h1 (hP false) (hP true) (eB.injective <| by simp [C.hP_mul])
    (eB.injective <| by simp [C.hP_mul]) (eB.injective <| by simp [C.hP_mul])
    (eB.injective <| by simp [C.hP_mul])
  exact ⟨PreBialgebraDual.weakCounit_mul_left_of_weakUnit_comul σ hWL,
    PreBialgebraDual.weakCounit_mul_right_of_weakUnit_comul σ hWR⟩
private theorem core_antipode_unconditional (C : WordCore Fus ε hε_l hε_r σ) :
    let T := dualMapOfEnd σ (Fus.wordBoundaryAntipodeLike σ); let Ω := wordIntegral C
    (∀ f, Coalgebra.comul (R := ℂ) (T f) =
      TensorProduct.comm ℂ _ _ (TensorProduct.map T T (Coalgebra.comul (R := ℂ) f))) ∧
    (∀ f, Coalgebra.counit (R := ℂ) (T f) = Coalgebra.counit (R := ℂ) f) ∧
    T 1 = 1 ∧ (∀ f, star (T (star (T f))) = f) ∧
    (TensorProduct.comm ℂ _ _ (Coalgebra.comul (R := ℂ) Ω) = Coalgebra.comul (R := ℂ) Ω) ∧
    (LinearMap.mul' ℂ _ (TensorProduct.map LinearMap.id T (Coalgebra.comul Ω)) = 1) ∧
    (LinearMap.mul' ℂ _ (TensorProduct.map T LinearMap.id (Coalgebra.comul Ω)) = 1) := by
  intro T Ω; let eB := toBoundarySpaceAlgEquiv (Fus := Fus) (ε := ε) (hε_l := hε_l) (hε_r := hε_r)
  have hUO (u v) : ((∑ w, Fus.tensor C.unit (u, w) * (Fus.tensor C.unit (v, w))ᴴ).trace =
        ((Matrix.of fun _ _ ↦ (1 : ℂ)) * Fus.tensor C.unit (u, v)).trace) ∧
      ((∑ w, (Fus.tensor C.unit (w, u))ᴴ * Fus.tensor C.unit (w, v)).trace =
        ((Matrix.of fun _ _ ↦ (1 : ℂ)) * Fus.tensor C.unit (u, v)).trace) := by
    by_cases huv : u = v ∧ IsMixedChainCompatible D₀ D₁ u
    · obtain ⟨rfl, hu⟩ := huv; refine ⟨?_, ?_⟩
      · rw [Finset.sum_eq_single u (fun _ _ h ↦ by simp [C.hUnitLetter, h.symm]) (by simp),
          C.hUnitLetter u u, ite_eq_left ⟨rfl, hu⟩]
        simp [Matrix.conjTranspose_single, Matrix.single_mul_single_same, Matrix.trace_mul_single]
      · rw [Finset.sum_eq_single u (fun _ _ h ↦ by simp [C.hUnitLetter, h]) (by simp),
          C.hUnitLetter u u, ite_eq_left ⟨rfl, hu⟩]
        simp [Matrix.conjTranspose_single, Matrix.single_mul_single_same, Matrix.trace_mul_single]
    · have h0 {p q} (h : ¬ (p = q ∧ IsMixedChainCompatible D₀ D₁ p)) :
          Fus.tensor C.unit (p, q) = 0 := by rw [C.hUnitLetter, ite_eq_right h]
      rw [h0 huv, Matrix.mul_zero, Matrix.trace_zero]
      refine ⟨?_, ?_⟩
      · rw [Finset.sum_eq_zero fun w _ ↦ by
          by_cases h : u = w ∧ IsMixedChainCompatible D₀ D₁ u
          · rw [h0 fun e ↦ huv ⟨h.1.trans e.1.symm, h.2⟩]; simp
          · rw [h0 h]; simp, Matrix.trace_zero]
      · rw [Finset.sum_eq_zero fun w _ ↦ by
          by_cases h : w = u ∧ IsMixedChainCompatible D₀ D₁ w
          · rw [h0 fun e ↦ huv ⟨h.1.symm.trans e.1, h.1 ▸ h.2⟩]; simp
          · rw [h0 h]; simp, Matrix.trace_zero]
  have hconv (F : PreBialgebraDual σ) (hF : ∀ u v, F.toConv (letter u v) =
      ((Matrix.of fun _ _ ↦ (1 : ℂ)) * Fus.tensor C.unit (u, v)).trace) : F = 1 :=
    PreBialgebraDual.ext <| LinearMap.congr_fun <| LinearMap.ext_on_range span_letter_eq_top
      fun ⟨u, v⟩ ↦ by rw [hF u v]; exact (C.hε_eq (Fus.letter u v)).symm
  refine ⟨(PreBialgebraDual.dualMapOfEnd_comul_iff σ _).2 fun _ _ ↦ eB.injective <| funext fun _ ↦
      by simp only [eB, wordBoundaryAntipodeLike_apply, σ.map_mul, map_mul, Pi.mul_apply,
        Matrix.conjTranspose_mul],
    (PreBialgebraDual.dualMapOfEnd_counit_iff σ _).2 <| eB.injective <| funext fun _ ↦ by
      simp only [eB, wordBoundaryAntipodeLike_apply, σ.map_one, map_one, Pi.one_apply,
        Matrix.conjTranspose_one],
    (PreBialgebraDual.dualMapOfEnd_one_iff σ _).2 <| LinearMap.congr_fun
      (LinearMap.ext_on_range span_letter_eq_top fun ⟨u, v⟩ ↦ by
        simp only [LinearMap.comp_apply, counit_apply, C.hε_eq, wordBoundaryAntipodeLike_apply,
          C.hσ_word, toBoundarySpaceAlgEquiv_letter, CompleteZipperFusionFamily.letter,
          C.hUnitLetter]
        by_cases huv : u = v ∧ IsMixedChainCompatible D₀ D₁ u
        · obtain ⟨rfl, hu⟩ := huv; simp [hu, Matrix.conjTranspose_single, Matrix.trace_mul_single]
        · simp [huv, show ¬ (v = u ∧ IsMixedChainCompatible D₀ D₁ v) from
            fun h ↦ huv ⟨h.1.symm, h.1 ▸ h.2⟩] :
        Coalgebra.counit (R := ℂ) ∘ₗ Fus.wordBoundaryAntipodeLike σ = Coalgebra.counit),
    fun f ↦ PreBialgebraDual.ext fun X ↦ by
      change star (star (f.toConv (Fus.wordBoundaryAntipodeLike σ
        (σ.equiv (Fus.wordBoundaryAntipodeLike σ (σ.equiv X)))))) = f.toConv X
      rw [star_star]; congr 1; exact eB.injective <| funext fun _ ↦ by
        dsimp only [eB]; rw [wordBoundaryAntipodeLike_apply, σ.involutive,
          wordBoundaryAntipodeLike_apply, σ.involutive, Matrix.conjTranspose_conjTranspose],
    PreBialgebraDual.pairTensorEquiv_injective_ext σ fun X Y ↦ by
      rw [show ∀ p : PreBialgebraDual σ ⊗[ℂ] PreBialgebraDual σ,
          PreBialgebraDual.pairTensorEquiv σ (TensorProduct.comm ℂ _ _ p) (X ⊗ₜ[ℂ] Y) =
            PreBialgebraDual.pairTensorEquiv σ p (Y ⊗ₜ[ℂ] X) from fun p ↦ by
        induction p using TensorProduct.inductionOn with
        | add _ _ h₁ h₂ => simp [h₁, h₂] | tmul _ _ => simp [mul_comm],
        PreBialgebraDual.pairTensorEquiv_comul, PreBialgebraDual.pairTensorEquiv_comul]
      change (eB (Y * X) C.unit).trace = (eB (X * Y) C.unit).trace
      rw [map_mul, map_mul, Pi.mul_apply, Pi.mul_apply]; exact Matrix.trace_mul_comm _ _,
    hconv _ fun u v ↦ by
      rw [PreBialgebraDual.mul'_map_dualMapOfEnd_apply, comul_letter, map_sum, map_sum]
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.mul'_apply]
      change (eB (∑ w, letter u w * Fus.wordBoundaryAntipodeLike σ (letter w v)) C.unit).trace = _
      rw [map_sum]; simpa only [eB, Finset.sum_apply, map_mul, Pi.mul_apply,
        toBoundarySpaceAlgEquiv_letter, wordBoundaryAntipodeLike_apply, C.hσ_word,
        CompleteZipperFusionFamily.letter] using (hUO u v).1,
    hconv _ fun u v ↦ by
      rw [PreBialgebraDual.mul'_map_dualMapOfEnd_left_apply, comul_letter, map_sum, map_sum]
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.mul'_apply]
      change (eB (∑ w, Fus.wordBoundaryAntipodeLike σ (letter u w) * letter w v) C.unit).trace = _
      rw [map_sum]; simpa only [eB, Finset.sum_apply, map_mul, Pi.mul_apply,
        toBoundarySpaceAlgEquiv_letter, wordBoundaryAntipodeLike_apply, C.hσ_word,
        CompleteZipperFusionFamily.letter] using (hUO u v).2⟩
private theorem core_antipode_unitaryGauge (C : WordCore Fus ε hε_l hε_r σ)
    {dual : Fin r → Fin r}
    (U : ∀ c, Matrix (Fin (Fus.bondDim c)) (Fin (Fus.bondDim (dual c))) ℂ)
    (hWordU : ∀ c u v, (U c).map (starRingEnd ℂ) *
      (Fus.tensor (dual c) (u, v)).map (starRingEnd ℂ) * ((U c)ᴴ).map (starRingEnd ℂ) =
      Fus.tensor c (v, u)) :
    let T := dualMapOfEnd σ (Fus.wordBoundaryAntipodeLike σ)
    (∀ f, T (T f) = f) ∧ (∀ f, T (star f) = star (T f)) := by
  intro T; let eB := toBoundarySpaceAlgEquiv (Fus := Fus) (ε := ε) (hε_l := hε_l) (hε_r := hε_r)
  have hσ (X) (c : Fin r) : eB (σ.equiv X) c = (U c).map (starRingEnd ℂ) *
      (eB X (dual c)).map (starRingEnd ℂ) * ((U c)ᴴ).map (starRingEnd ℂ) := by
    induction X using word_span_ind with
    | h0 => simp
    | hadd _ _ ih₁ ih₂ => simp [ih₁, ih₂, Matrix.map_add, Matrix.mul_add, Matrix.add_mul]
    | hsmul _ _ ih =>
      ext _ _; simp only [map_smulₛₗ, RingHom.id_apply, Pi.smul_apply, ih, Matrix.smul_apply,
        Matrix.mul_apply, Matrix.map_apply, smul_eq_mul, map_mul, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    | hlet u v =>
      simp only [eB, C.hσ_word, toBoundarySpaceAlgEquiv_letter, CompleteZipperFusionFamily.letter]
      exact (hWordU c u v).symm
  have hcomm (X) : (eB.symm fun c ↦ (eB (σ.equiv X) c)ᴴ) = σ.equiv (eB.symm fun c ↦ (eB X c)ᴴ) := by
    refine eB.injective <| funext fun c ↦ ?_
    rw [AlgEquiv.apply_symm_apply, hσ, hσ, AlgEquiv.apply_symm_apply]
    have hmc {m n : Type} (A : Matrix m n ℂ) : (A.map (starRingEnd ℂ))ᴴ = Aᵀ ∧
        (Aᴴ).map (starRingEnd ℂ) = Aᵀ := ⟨by ext _ _; simp, by ext _ _; simp⟩
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (hmc _).1, (hmc _).1, (hmc _).1,
      (hmc _).2, Matrix.mul_assoc, show ((U c)ᴴ)ᵀ = (U c).map (starRingEnd ℂ) by ext _ _; simp,
      (hmc _).2]
  exact ⟨(PreBialgebraDual.dualMapOfEnd_involutive_iff σ _).2 fun X ↦ by
      change (eB.symm fun c ↦ (eB (σ.equiv (eB.symm fun d ↦ (eB (σ.equiv X) d)ᴴ)) c)ᴴ) = X
      rw [← hcomm (σ.equiv X)]; exact eB.injective <| funext fun _ ↦ by simp [eB, σ.involutive X],
    (PreBialgebraDual.dualMapOfEnd_star_iff σ _).2 fun X ↦ by
      change σ.equiv (eB.symm fun c ↦ (eB (σ.equiv X) c)ᴴ) =
        eB.symm fun c ↦ (eB (σ.equiv (σ.equiv X)) c)ᴴ
      rw [hcomm X, σ.involutive, σ.involutive]⟩
private theorem core_antipode_mul_of_isometricFusion (C : WordCore Fus ε hε_l hε_r σ)
    (hIso : ∀ a b, Fus.fusionAnalysis a b = (Fus.fusionSynthesis a b)ᴴ) (f g : PreBialgebraDual σ) :
    let T := dualMapOfEnd σ (Fus.wordBoundaryAntipodeLike σ); T (f * g) = T g * T f := by
  intro T
  let eB := toBoundarySpaceAlgEquiv (Fus := Fus) (ε := ε) (hε_l := hε_l) (hε_r := hε_r)
  suffices key : Coalgebra.comul ∘ₗ Fus.wordBoundaryAntipodeLike σ =
      (TensorProduct.comm ℂ _ _).toLinearMap ∘ₗ
        TensorProduct.map (Fus.wordBoundaryAntipodeLike σ) (Fus.wordBoundaryAntipodeLike σ) ∘ₗ
          Coalgebra.comul from
    (PreBialgebraDual.dualMapOfEnd_mul_iff σ _).2 (fun X ↦ by
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] using
        LinearMap.congr_fun key X) f g
  refine LinearMap.ext_on_range span_letter_eq_top fun ⟨u, v⟩ ↦ ?_
  have hS_l (p q) : Fus.wordBoundaryAntipodeLike σ (letter p q) =
      eB.symm fun c ↦ (Fus.tensor c (q, p))ᴴ :=
    eB.injective <| funext fun _ ↦ by simp [eB, C.hσ_word, CompleteZipperFusionFamily.letter]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, comul_letter, map_sum,
    TensorProduct.map_tmul, TensorProduct.comm_tmul, hS_l]
  apply Fus.tensorPairEquiv.injective; funext a b
  have hcop : Fus.coproduct (fun c ↦ (Fus.tensor c (v, u))ᴴ) a b =
      (Fus.coproduct (Fus.letter v u) a b)ᴴ := by
    rw [CompleteZipperFusionFamily.coproduct_apply, CompleteZipperFusionFamily.coproduct_apply,
      hIso a b, show Fus.directSum a b (fun c ↦ (Fus.tensor c (v, u))ᴴ) =
        (Fus.directSum a b (Fus.letter v u))ᴴ by
      simp only [CompleteZipperFusionFamily.directSum, Matrix.blockDiagonal'_conjTranspose]
      congr 1; funext _; ext ⟨_, _⟩ ⟨_, _⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
        CompleteZipperFusionFamily.letter, eq_comm]; split_ifs <;> simp,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  change Fus.tensorPairEquiv (Fus.comul (fun c ↦ (Fus.tensor c (v, u))ᴴ)) a b =
    Fus.tensorPairEquiv (∑ w, ((fun c ↦ (Fus.tensor c (v, w))ᴴ) : Fus.BoundarySpace) ⊗ₜ[ℂ]
      ((fun c ↦ (Fus.tensor c (w, u))ᴴ) : Fus.BoundarySpace)) a b
  rw [tensorPairEquiv_comul, hcop, CompleteZipperFusionFamily.coproduct_letter,
    Matrix.conjTranspose_sum, map_sum]; simp only [Finset.sum_apply, tensorPairEquiv_tmul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ext ⟨_, _⟩ ⟨_, _⟩; simp [Matrix.kroneckerMap_apply]
private theorem core_first_second_antipode (C : WordCore Fus ε hε_l hε_r σ)
    (hCop : ∀ b a b', Fus.coproduct (C.P b) a b' = C.P b a ⊗ₖ C.P b b')
    (hRowL : IsMixedWordRowIsometry C.hL C.P Fus.tensor)
    (hColL : IsMixedWordColIsometry C.hL C.P Fus.tensor) :
    let T := dualMapOfEnd σ (Fus.wordBoundaryAntipodeLike σ)
    (∀ f, LinearMap.mul' ℂ _ (TensorProduct.map LinearMap.id T (Coalgebra.comul f)) =
      targetCounitMap _ f) ∧
    (∀ f, LinearMap.mul' ℂ _ (TensorProduct.map T LinearMap.id (Coalgebra.comul f)) =
      sourceCounitMap _ f) := by
  let eB := toBoundarySpaceAlgEquiv (Fus := Fus) (ε := ε) (hε_l := hε_l) (hε_r := hε_r)
  have h1 := (core_comul_sectorProj_and_one C hCop).2
  have hts (u v : Fin L → Fin ((D₀ + D₁) * (D₀ + D₁))) :
      targetCounitMap (Fus.WordBoundaryPreBialgebra ε hε_l hε_r) (letter u v) =
        (if u = v ∧ IsMixedChainCompatible D₀ D₁ u then
          eB.symm (C.P (physLeftSide D₀ D₁ (u ⟨0, C.hL⟩))) else 0) ∧
      sourceCounitMap (Fus.WordBoundaryPreBialgebra ε hε_l hε_r) (letter u v) =
        (if u = v ∧ IsMixedChainCompatible D₀ D₁ u then
          eB.symm (C.P (physRightSide D₀ D₁ (u ⟨L - 1, Nat.sub_lt C.hL Nat.one_pos⟩))) else 0) := by
    have hεP (b : Bool) : Coalgebra.counit (R := ℂ) (eB.symm (C.P b) * letter u v) =
          (if (u = v ∧ IsMixedChainCompatible D₀ D₁ u) ∧ physLeftSide D₀ D₁ (u ⟨0, C.hL⟩) = b
            then 1 else 0) ∧
        Coalgebra.counit (R := ℂ) (letter u v * eB.symm (C.P b)) =
          (if (u = v ∧ IsMixedChainCompatible D₀ D₁ u) ∧
            physRightSide D₀ D₁ (u ⟨L - 1, Nat.sub_lt C.hL Nat.one_pos⟩) = b then 1 else 0) := by
      refine ⟨?_, ?_⟩ <;> (
        rw [counit_apply, C.hε_eq, map_mul, Pi.mul_apply, AlgEquiv.apply_symm_apply,
          toBoundarySpaceAlgEquiv_letter, CompleteZipperFusionFamily.letter, C.hP_unit,
          C.hUnitLetter]
        by_cases huv : u = v ∧ IsMixedChainCompatible D₀ D₁ u
        · obtain ⟨rfl, hu⟩ := huv; rw [ite_eq_left ⟨rfl, hu⟩, trace_allOnes_single_mul_single]
          simp [hu, C.hSideInj.eq_iff, eq_comm]
        · simp [huv])
    refine ⟨?_, ?_⟩
    · change TensorProduct.lid ℂ _ ((Coalgebra.counit (R := ℂ)).rTensor _
        (Coalgebra.comul (1 : Fus.WordBoundaryPreBialgebra ε hε_l hε_r) * (letter u v ⊗ₜ[ℂ] 1)))
          = _
      simp only [h1, add_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, map_add,
        LinearMap.rTensor_tmul, TensorProduct.lid_tmul, show ∀ b,
          Coalgebra.counit (R := ℂ) (toBoundarySpaceAlgEquiv.symm (C.P b) * letter u v) = _ from
          fun b ↦ (hεP b).1]
      by_cases huv : u = v ∧ IsMixedChainCompatible D₀ D₁ u
      · cases physLeftSide D₀ D₁ (u ⟨0, C.hL⟩) <;> simp [huv, eB]
      · simp [huv]
    · change TensorProduct.rid ℂ _ ((Coalgebra.counit (R := ℂ)).lTensor _
        ((1 ⊗ₜ[ℂ] letter u v) * Coalgebra.comul (1 : Fus.WordBoundaryPreBialgebra ε hε_l hε_r)))
          = _
      simp only [h1, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_add,
        LinearMap.lTensor_tmul, TensorProduct.rid_tmul, show ∀ b,
          Coalgebra.counit (R := ℂ) (letter u v * toBoundarySpaceAlgEquiv.symm (C.P b)) = _ from
          fun b ↦ (hεP b).2]
      by_cases huv : u = v ∧ IsMixedChainCompatible D₀ D₁ u
      · cases physRightSide D₀ D₁ (u ⟨L - 1, Nat.sub_lt C.hL Nat.one_pos⟩) <;> simp [huv, eB]
      · simp [huv]
  exact ⟨(PreBialgebraDual.mul'_map_right_eq_targetCounit_iff σ _).2 <| word_end_ext
      (LinearMap.mul' ℂ _ ∘ₗ TensorProduct.map LinearMap.id (Fus.wordBoundaryAntipodeLike σ) ∘ₗ
        Coalgebra.comul (R := ℂ)) (targetCounitMap _) fun u v a ↦ by
      simp only [LinearMap.comp_apply, comul_letter, map_sum]; rw [(hts u v).1]
      simp only [Finset.sum_apply, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.mul'_apply,
        map_mul, Pi.mul_apply, wordBoundaryAntipodeLike_apply, C.hσ_word,
        toBoundarySpaceAlgEquiv_letter, CompleteZipperFusionFamily.letter]
      rw [hRowL a u v]; split_ifs <;> simp [eB],
    (PreBialgebraDual.mul'_map_left_eq_sourceCounit_iff σ _).2 <| word_end_ext
      (LinearMap.mul' ℂ _ ∘ₗ TensorProduct.map (Fus.wordBoundaryAntipodeLike σ) LinearMap.id ∘ₗ
        Coalgebra.comul (R := ℂ)) (sourceCounitMap _) fun u v a ↦ by
      simp only [LinearMap.comp_apply, comul_letter, map_sum]; rw [(hts u v).2]
      simp only [Finset.sum_apply, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.mul'_apply,
        map_mul, Pi.mul_apply, wordBoundaryAntipodeLike_apply, C.hσ_word,
        toBoundarySpaceAlgEquiv_letter, CompleteZipperFusionFamily.letter]
      rw [hColL a u v]; split_ifs <;> simp [eB]⟩
private theorem core_thirdAntipode (C : WordCore Fus ε hε_l hε_r σ)
    (hColL : IsMixedWordColIsometry C.hL C.P Fus.tensor) (f : PreBialgebraDual σ) :
    let T := dualMapOfEnd σ (Fus.wordBoundaryAntipodeLike σ)
    mul₃ _ (TensorProduct.map (TensorProduct.map T LinearMap.id) T (comul₂ _ f)) = T f :=
  (PreBialgebraDual.thirdAntipode_dualMapOfEnd_iff σ _).2 (word_end_ext
    (mul₃ _ ∘ₗ TensorProduct.map (TensorProduct.map (Fus.wordBoundaryAntipodeLike σ) LinearMap.id)
      (Fus.wordBoundaryAntipodeLike σ) ∘ₗ comul₂ _) (Fus.wordBoundaryAntipodeLike σ) fun u v a ↦ by
    simp only [LinearMap.comp_apply, comul₂, comul_letter, map_sum, LinearMap.rTensor_tmul,
      TensorProduct.sum_tmul, Finset.sum_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      PreBialgebraDual.mul₃_tmul, map_mul, Pi.mul_apply, wordBoundaryAntipodeLike_apply,
      C.hσ_word, toBoundarySpaceAlgEquiv_letter, CompleteZipperFusionFamily.letter]
    rw [show (∑ w₂, ∑ w₁,
          (Fus.tensor a (w₁, u))ᴴ * Fus.tensor a (w₁, w₂) * (Fus.tensor a (v, w₂))ᴴ) =
        ∑ w₂, (if u = w₂ ∧ IsMixedChainCompatible D₀ D₁ u then
          C.P (physRightSide D₀ D₁ (u ⟨L - 1, Nat.sub_lt C.hL Nat.one_pos⟩)) a else 0) *
          (Fus.tensor a (v, w₂))ᴴ from
      Finset.sum_congr rfl fun w₂ _ ↦ by rw [← Matrix.sum_mul, hColL a u w₂]]
    by_cases hu : IsMixedChainCompatible D₀ D₁ u
    · rw [Finset.sum_eq_single u (fun _ _ hw ↦ by simp [Ne.symm hw]) (by simp)]
      simp only [hu, and_self, ↓reduceIte]
      set b := physRightSide D₀ D₁ (u ⟨L - 1, Nat.sub_lt C.hL Nat.one_pos⟩)
      have hPstar : (C.P b a)ᴴ = C.P b a := C.hP_star b a
      have hPidem : C.P b a * C.P b a = C.P b a := by simpa using congrFun (C.hP_mul b b) a
      have hQ : ∑ w, (Fus.tensor a (w, u) * (1 - C.P b a))ᴴ *
          (Fus.tensor a (w, u) * (1 - C.P b a)) = 0 :=
        calc _ = (1 - C.P b a) * (∑ w, (Fus.tensor a (w, u))ᴴ * Fus.tensor a (w, u)) *
                (1 - C.P b a) := by
              rw [Matrix.mul_sum, Matrix.sum_mul]; refine Finset.sum_congr rfl fun w _ ↦ ?_
              rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
                hPstar]; simp only [Matrix.mul_assoc]
          _ = (1 - C.P b a) * C.P b a * (1 - C.P b a) := by rw [hColL a u u, ite_eq_left ⟨rfl, hu⟩]
          _ = 0 := by simp [mul_sub, sub_mul, hPidem]
      have hv : Fus.tensor a (v, u) * C.P b a = Fus.tensor a (v, u) :=
        (sub_eq_zero.1 (by simpa [mul_sub] using
          eq_zero_of_sum_conjTranspose_mul_eq_zero hQ v)).symm
      have hs := congrArg Matrix.conjTranspose hv; rwa [Matrix.conjTranspose_mul, hPstar] at hs
    · simp only [hu, and_false, ↓reduceIte, Matrix.zero_mul, Finset.sum_const_zero]
      rw [eq_zero_of_sum_conjTranspose_mul_eq_zero (B := fun w ↦ Fus.tensor a (w, u))
        (by rw [hColL a u u]; simp [hu]) v, Matrix.conjTranspose_zero]) f
private theorem core_cstar_positivity (C : WordCore Fus ε hε_l hε_r σ)
    (f : PreBialgebraDual σ) (hf : star f * f = 0) : f = 0 := by
  have hlet (u v) : f.toConv (letter u v) = 0 := by
    have h0 := congrArg (fun g : PreBialgebraDual σ ↦ (g.toConv (letter v v)).re) hf
    rw [PreBialgebraDual.toConv_mul, PreBialgebraDual.toConv_zero] at h0
    change (LinearMap.mul' ℂ ℂ (TensorProduct.map (star f).toConv.ofConv f.toConv.ofConv
      (Coalgebra.comul (letter v v)))).re = 0 at h0
    rw [comul_letter, map_sum, map_sum, Complex.re_sum] at h0
    have hns : ∑ w, Complex.normSq (f.toConv (letter w v)) = 0 := by
      convert h0 using 2 with w _
      simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, PreBialgebraDual.star_apply,
        C.hσ_word, Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re,
        Complex.conj_im, neg_mul, sub_neg_eq_add]
    exact Complex.normSq_eq_zero.1 <|
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Complex.normSq_nonneg _).1 hns u
        (Finset.mem_univ _)
  exact PreBialgebraDual.ext <| LinearMap.congr_fun <| LinearMap.ext_on_range span_letter_eq_top
    fun ⟨u, v⟩ ↦ hlet u v
private theorem core_weakHopfAxioms (C : WordCore Fus ε hε_l hε_r σ)
    (hCop : ∀ b a b', Fus.coproduct (C.P b) a b' = C.P b a ⊗ₖ C.P b b') {dual : Fin r → Fin r}
    (U : ∀ c, Matrix (Fin (Fus.bondDim c)) (Fin (Fus.bondDim (dual c))) ℂ)
    (hWordU : ∀ c u v, (U c).map (starRingEnd ℂ) *
      (Fus.tensor (dual c) (u, v)).map (starRingEnd ℂ) * ((U c)ᴴ).map (starRingEnd ℂ) =
      Fus.tensor c (v, u))
    (hIso : ∀ a b, Fus.fusionAnalysis a b = (Fus.fusionSynthesis a b)ᴴ)
    (hRowL : IsMixedWordRowIsometry C.hL C.P Fus.tensor)
    (hColL : IsMixedWordColIsometry C.hL C.P Fus.tensor) :
    IsBNSWeakHopfData σ (dualMapOfEnd σ (Fus.wordBoundaryAntipodeLike σ)) (wordIntegral C) :=
  let hU := core_antipode_unconditional C
  let hUG := core_antipode_unitaryGauge C U hWordU
  let hFS := core_first_second_antipode C hCop hRowL hColL
  ⟨core_weakUnit_comul C, core_weakCounit_mul C hCop, core_comul_one_ne_tmul C,
    core_cstar_positivity C, core_antipode_mul_of_isometricFusion C hIso, hU.2.2.1, hU.1, hU.2.1,
    hUG.1, hUG.2, hFS.1, hFS.2, core_thirdAntipode C hColL, hU.2.2.2.2.2.1, hU.2.2.2.2.2.2⟩
end WordCoreProofs

/-! ### Böhm–Nill–Szlachányi weak-Hopf axioms for `MixedActiveMultiplicityFusionData` -/

namespace MixedActiveMultiplicityFusionData
variable {r d₀ d₁ D₀ D₁ : ℕ} [NeZero D₀] [NeZero D₁]
variable (D : MixedActiveMultiplicityFusionData r d₀ d₁ D₀ D₁)

private def wordCore : WordCore D.blockedFusionFamily
    (D.blockedFusionFamily.tracePairing D.counitWitness)
    D.counitWitness_word_left D.counitWitness_word_right D.boundaryStar :=
  { hL := D.spanLength_pos, unit := D.unit, sideBond := unitSideBond (D.hDim₀ _) (D.hDim₁ _)
    hSideInj := unitSideBond_injective _ _, P := mixedSectorProj D.χ₀ D.χ₁
    hP_add := (mixedSectorProj_props _ _).1, hP_mul := (mixedSectorProj_props _ _).2.1
    hP_star := (mixedSectorProj_props _ _).2.2, hP_unit := mixedSectorProj_unit_eq_single
      D.hχ₀_unit D.hχ₁_unit
    hε_eq := tracePairing_unit_allOnes D.blockedFusionFamily D.unit D.counitWitness fun _ ↦ rfl
    hUnitLetter := D.activeMixedMPO_unit_blockOp_apply
    hσ_word := boundaryStarOfWordGauge_wordLetter _ _ _ _ _ _ _ _ _ _ _ _ _ _ }

/-- Both weak-unit comultiplication laws on `PreBialgebraDual D.boundaryStar` (unconditional). -/
theorem weakUnit_comul : IsWeakUnitComul D.boundaryStar := core_weakUnit_comul D.wordCore

/-- Genuine non-unitality `Δ(1) ≠ 1 ⊗ 1` on `PreBialgebraDual D.boundaryStar` (unconditional). -/
theorem comul_one_ne_tmul :
    Coalgebra.comul (R := ℂ) (1 : PreBialgebraDual D.boundaryStar) ≠ 1 ⊗ₜ[ℂ] 1 :=
  core_comul_one_ne_tmul D.wordCore

/-- Both weak-counit multiplication laws under complete endpoint fusion. -/
theorem weakCounit_mul_of_completeFusion
    (hComp₀ : ∀ a b, ∑ c, ∑ μ, D.WF₀ a b c μ * D.VF₀ a b c μ = 1)
    (hComp₁ : ∀ a b, ∑ c, ∑ μ, D.WF₁ a b c μ * D.VF₁ a b c μ = 1) :
    IsWeakCounitMul D.boundaryStar :=
  core_weakCounit_mul D.wordCore fun b a b' ↦ biorthogonal_coproduct_sectorProj hComp₀ hComp₁ b a b'

/-- Both weak-counit multiplication laws when endpoint fusion dimensions match. -/
theorem weakCounit_mul_of_fusionDim_eq
    (hCard₀ : ∀ a b, ∑ c, D.N a b c * D.χ₀ c = D.χ₀ a * D.χ₀ b)
    (hCard₁ : ∀ a b, ∑ c, D.N a b c * D.χ₁ c = D.χ₁ a * D.χ₁ b) :
    IsWeakCounitMul D.boundaryStar :=
  D.weakCounit_mul_of_completeFusion
    (fun a b ↦ completeFusion_of_card_eq (D.hF₀ a b) (hCard₀ a b))
    (fun a b ↦ completeFusion_of_card_eq (D.hF₁ a b) (hCard₁ a b))

/-- Unconditional coalgebra anti-homomorphism, `T(1) = 1`, `(* ∘ T)² = id`, and integral laws. -/
theorem pullThrough_and_integral_unconditional :
    let T := D.weakHopfRepresentation.pullThrough; let Ω := D.weakHopfRepresentation.integral
    let Δ := Coalgebra.comul (R := ℂ) (A := PreBialgebraDual D.boundaryStar)
    let ε := Coalgebra.counit (R := ℂ) (A := PreBialgebraDual D.boundaryStar)
    (∀ f, Δ (T f) = TensorProduct.comm ℂ _ _ (TensorProduct.map T T (Δ f))) ∧
    (∀ f, ε (T f) = ε f) ∧ T 1 = 1 ∧ (∀ f, star (T (star (T f))) = f) ∧
    (TensorProduct.comm ℂ _ _ (Δ Ω) = Δ Ω) ∧
    (LinearMap.mul' ℂ _ (TensorProduct.map LinearMap.id T (Δ Ω)) = 1) ∧
    (LinearMap.mul' ℂ _ (TensorProduct.map T LinearMap.id (Δ Ω)) = 1) :=
  core_antipode_unconditional D.wordCore

/-- Involutivity, `*`-commutation, and algebra anti-homomorphism of `T`. -/
theorem pullThrough_star_involutive_and_mul
    (U : ∀ a, Matrix (Fin (D.χ₀ a + D.χ₁ a)) (Fin (D.χ₀ (D.dual a) + D.χ₁ (D.dual a))) ℂ)
    (hUnit : ∀ a, (U a)ᴴ * U a = 1)
    (hAdjU : ∀ a i k, physicalAdjointTensor (D.activeMixedMPO a) (i, k) =
      U a * D.activeMixedMPO (D.dual a) (i, k) * (U a)ᴴ)
    (hIsoF₀ : ∀ a b c μ, D.VF₀ a b c μ = (D.WF₀ a b c μ)ᴴ)
    (hIsoF₁ : ∀ a b c μ, D.VF₁ a b c μ = (D.WF₁ a b c μ)ᴴ) :
    let T := D.weakHopfRepresentation.pullThrough
    (∀ f, T (T f) = f) ∧ (∀ f, T (star f) = star (T f)) ∧ (∀ f g, T (f * g) = T g * T f) :=
  let h := core_antipode_unitaryGauge D.wordCore (dual := D.dual) U
    (fun c u v ↦ blockOp_unitaryGauge U hUnit hAdjU D.spanLength_pos c u v)
  ⟨h.1, h.2, core_antipode_mul_of_isometricFusion D.wordCore
    (isometricFusion_of_biorthogonal hIsoF₀ hIsoF₁)⟩

/-- Third Böhm--Nill--Szlachányi antipode axiom from blocked-word sector column-isometry alone. -/
theorem thirdAntipode_of_isMixedWordColIsometry
    (hCol : IsMixedWordColIsometry D.spanLength_pos (mixedSectorProj D.χ₀ D.χ₁)
      (fun a ↦ (D.activeMixedMPO a).blockOp D.spanLength))
    (f : PreBialgebraDual D.boundaryStar) :
    mul₃ _ (TensorProduct.map (TensorProduct.map D.weakHopfRepresentation.pullThrough LinearMap.id)
      D.weakHopfRepresentation.pullThrough (comul₂ _ f)) =
      D.weakHopfRepresentation.pullThrough f :=
  core_thirdAntipode D.wordCore hCol f

/-- Unitary endpoint gauges and unit-modulus coupling phases in `D.dualGauge` give unitary `U`. -/
theorem dualGauge_unitaryBondGauge
    (hUnit₀ : ∀ a, (D.dualGauge a).H₀ = ((D.dualGauge a).G₀)ᴴ)
    (hUnit₁ : ∀ a, (D.dualGauge a).H₁ = ((D.dualGauge a).G₁)ᴴ)
    (hUnitC : ∀ a, ((D.dualGauge a).c)⁻¹ = star (D.dualGauge a).c) :
    let U := fun a ↦ mixedEndpointBondGauge (D.dualGauge a).G₀ (D.dualGauge a).G₁ (D.dualGauge a).c
    (∀ a, (U a)ᴴ * U a = 1) ∧ (∀ a i k, physicalAdjointTensor (D.activeMixedMPO a) (i, k) =
      U a * D.activeMixedMPO (D.dual a) (i, k) * (U a)ᴴ) := by
  intro U
  have hUH (a : Fin r) : let g := D.dualGauge a
      mixedEndpointBondGauge g.H₀ g.H₁ g.c⁻¹ = (U a)ᴴ := by
    ext x y; obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective x
    obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective y
    rcases x with _ | _ <;> rcases y with _ | _ <;>
      simp [U, mixedEndpointBondGauge, hUnit₀, hUnit₁, hUnitC, Matrix.conjTranspose_apply]
  refine ⟨fun a ↦ ?_, fun a i k ↦ ?_⟩
  · let g := D.dualGauge a; rw [← hUH a]
    simpa only [inv_inv] using mixedEndpointBondGauge_mul g.H₀ g.H₁ g.G₀ g.G₁ (inv_ne_zero g.hc)
      g.hHG₀ g.hHG₁
  · let g := D.dualGauge a; rw [← hUH a]
    exact physicalAdjointTensor_mixedEndpointMPO_of_gauge g.hc
      (fun u v ↦ by simpa only [polarSupportMPO, physicalAdjointTensor_changePhysicalBasis]
        using changePhysicalBasis_conj_bond _ _ _ g.hT₀ u v)
      (fun u v ↦ by simpa only [polarSupportMPO, physicalAdjointTensor_changePhysicalBasis]
        using changePhysicalBasis_conj_bond _ _ _ g.hT₁ u v)
      g.hW₀ g.hW₁ g.hV₀ g.hV₁ g.hMN₀₁ g.hMN₁₀ i k

/-- Full Böhm--Nill--Szlachányi C\*-weak-Hopf axioms on `PreBialgebraDual D.boundaryStar`. -/
theorem weakHopfAxioms
    (hComp₀ : ∀ a b, ∑ c, ∑ μ, D.WF₀ a b c μ * D.VF₀ a b c μ = 1)
    (hComp₁ : ∀ a b, ∑ c, ∑ μ, D.WF₁ a b c μ * D.VF₁ a b c μ = 1)
    (U : ∀ a, Matrix (Fin (D.χ₀ a + D.χ₁ a)) (Fin (D.χ₀ (D.dual a) + D.χ₁ (D.dual a))) ℂ)
    (hUnit : ∀ a, (U a)ᴴ * U a = 1)
    (hAdjU : ∀ a i k, physicalAdjointTensor (D.activeMixedMPO a) (i, k) =
      U a * D.activeMixedMPO (D.dual a) (i, k) * (U a)ᴴ)
    (hIsoF₀ : ∀ a b c μ, D.VF₀ a b c μ = (D.WF₀ a b c μ)ᴴ)
    (hIsoF₁ : ∀ a b c μ, D.VF₁ a b c μ = (D.WF₁ a b c μ)ᴴ)
    (hRow : IsMixedWordRowIsometry D.spanLength_pos (mixedSectorProj D.χ₀ D.χ₁)
      (fun a ↦ (D.activeMixedMPO a).blockOp D.spanLength))
    (hCol : IsMixedWordColIsometry D.spanLength_pos (mixedSectorProj D.χ₀ D.χ₁)
      (fun a ↦ (D.activeMixedMPO a).blockOp D.spanLength)) :
    IsBNSWeakHopfData D.boundaryStar D.weakHopfRepresentation.pullThrough
      D.weakHopfRepresentation.integral :=
  core_weakHopfAxioms D.wordCore
    (fun b a b' ↦ biorthogonal_coproduct_sectorProj hComp₀ hComp₁ b a b')
    U (fun c u v ↦ blockOp_unitaryGauge U hUnit hAdjU D.spanLength_pos c u v)
    (isometricFusion_of_biorthogonal hIsoF₀ hIsoF₁) hRow hCol
end MixedActiveMultiplicityFusionData

/-! ### Böhm–Nill–Szlachányi weak-Hopf axioms for `MixedActiveMultiBlockFusionData` (`m = 1`) -/

namespace MixedActiveMultiBlockFusionData
variable {r d₀ d₁ D₀ D₁ : ℕ} [NeZero D₀] [NeZero D₁]
variable (D : MixedActiveMultiBlockFusionData r d₀ d₁ D₀ D₁)

private def wordCore : WordCore D.blockedFusionFamily
    (D.blockedFusionFamily.tracePairing D.counitWitness)
    D.counitWitness_word_left D.counitWitness_word_right D.boundaryStar :=
  { hL := D.spanLength_pos, unit := D.unit, sideBond := unitSideBond (D.hDim₀ _) (D.hDim₁ _)
    hSideInj := unitSideBond_injective _ _, P := mixedSectorProj D.χ₀ D.χ₁
    hP_add := (mixedSectorProj_props _ _).1, hP_mul := (mixedSectorProj_props _ _).2.1
    hP_star := (mixedSectorProj_props _ _).2.2, hP_unit := mixedSectorProj_unit_eq_single
      D.hχ₀_unit D.hχ₁_unit
    hε_eq := tracePairing_unit_allOnes D.blockedFusionFamily D.unit D.counitWitness fun _ ↦ rfl
    hUnitLetter := D.activeMixedMPO_unit_blockOp_apply
    hσ_word := boundaryStarOfWordGauge_wordLetter _ _ _ _ _ _ _ _ _ _ _ _ _ _ }

/-- Both weak-unit comultiplication laws on `PreBialgebraDual D.boundaryStar` (unconditional). -/
theorem weakUnit_comul : IsWeakUnitComul D.boundaryStar := core_weakUnit_comul D.wordCore

/-- Genuine non-unitality `Δ(1) ≠ 1 ⊗ 1` on `PreBialgebraDual D.boundaryStar` (unconditional). -/
theorem comul_one_ne_tmul :
    Coalgebra.comul (R := ℂ) (1 : PreBialgebraDual D.boundaryStar) ≠ 1 ⊗ₜ[ℂ] 1 :=
  core_comul_one_ne_tmul D.wordCore

/-- Both weak-counit multiplication laws under complete endpoint fusion. -/
theorem weakCounit_mul_of_completeFusion
    (hComp₀ : ∀ a b, ∑ c, ∑ μ, D.WF₀ a b c μ * D.VF₀ a b c μ = 1)
    (hComp₁ : ∀ a b, ∑ c, ∑ μ, D.WF₁ a b c μ * D.VF₁ a b c μ = 1) :
    IsWeakCounitMul D.boundaryStar :=
  core_weakCounit_mul D.wordCore fun b a b' ↦ biorthogonal_coproduct_sectorProj hComp₀ hComp₁ b a b'

/-- Full Böhm--Nill--Szlachányi C\*-weak-Hopf axioms for multiplicity-one (`m = 1`) data. -/
theorem weakHopfAxioms
    (hComp₀ : ∀ a b, ∑ c, ∑ μ, D.WF₀ a b c μ * D.VF₀ a b c μ = 1)
    (hComp₁ : ∀ a b, ∑ c, ∑ μ, D.WF₁ a b c μ * D.VF₁ a b c μ = 1)
    (U : ∀ a, Matrix (Fin (D.χ₀ a + D.χ₁ a)) (Fin (D.χ₀ (D.dual a) + D.χ₁ (D.dual a))) ℂ)
    (hUnit : ∀ a, (U a)ᴴ * U a = 1)
    (hAdjU : ∀ a i k, physicalAdjointTensor (D.activeMixedMPO a) (i, k) =
      U a * D.activeMixedMPO (D.dual a) (i, k) * (U a)ᴴ)
    (hIsoF₀ : ∀ a b c μ, D.VF₀ a b c μ = (D.WF₀ a b c μ)ᴴ)
    (hIsoF₁ : ∀ a b c μ, D.VF₁ a b c μ = (D.WF₁ a b c μ)ᴴ)
    (hRow : IsMixedWordRowIsometry D.spanLength_pos (mixedSectorProj D.χ₀ D.χ₁)
      (fun a ↦ (D.activeMixedMPO a).blockOp D.spanLength))
    (hCol : IsMixedWordColIsometry D.spanLength_pos (mixedSectorProj D.χ₀ D.χ₁)
      (fun a ↦ (D.activeMixedMPO a).blockOp D.spanLength)) :
    IsBNSWeakHopfData D.boundaryStar D.weakHopfRepresentation.pullThrough
      D.weakHopfRepresentation.integral :=
  core_weakHopfAxioms D.wordCore
    (fun b a b' ↦ biorthogonal_coproduct_sectorProj hComp₀ hComp₁ b a b')
    U (fun c u v ↦ blockOp_unitaryGauge U hUnit hAdjU D.spanLength_pos c u v)
    (isometricFusion_of_biorthogonal hIsoF₀ hIsoF₁) hRow hCol
end MixedActiveMultiBlockFusionData

end MPSTensor.MPOSymmetry
