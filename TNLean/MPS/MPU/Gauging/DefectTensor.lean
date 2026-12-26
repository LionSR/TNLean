/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.OperatorGroup.PermutedBlocks
public import TNLean.MPS.MPU.Gauging.AnomalyCommutation
public import TNLean.MPS.MPU.Gauging.ConcreteDefectGaugingCovariance
public import TNLean.MPS.MPU.Representation.StateEnd
import QICLean.Channel.Irreducible.CollatzWielandt
import QICLean.Channel.KrausMap.KrausMap
import QICLean.Kraus.Transfer
import TNLean.MPS.Operator.ActionTensorReduction
import TNLean.MPS.Tensor.Reduction.Reduction

/-!
# Defect tensors of a matrix product unitary representation

Let `g ↦ U_g` be a representation by matrix product unitaries and let `A_x` be injective matrix
product state tensors with `U_g |A_x⟩ = |A_{g x}⟩`. The defect tensor `g[x]` is the right end of a
`U_g`-string on the state `A_x`, closed by the action tensor. This module proves the part of
arXiv:2502.20257, Proposition `prop:unitarity_and_gauges` (lines 3268--3346), that concerns states.

* *Movement.* A defect is moved by one site by the unitary `w_R`
  (`BlockActionData.mul_defectTensor`).
* *Fusion.* Two neighbouring defects are fused by the unitary `λ^R_{g,h}`, up to the L-symbol:
  `λ^R_{g,h} g[hx] h[x] = L^x_{g,h} e[ghx] gh[x]` (`BlockActionData.fusion_defectTensor`,
  `eq:fusop2`). No blocking is needed: an end that can be moved arbitrarily far absorbs the long
  words in which the action tensors and the L-symbols are defined.
* *Normalization.* Let `ρ_x` be the Perron eigenvector of the transfer map of `A_x`. Moving the
  defect shows that `∑_s g[x]^s ρ_x g[x]^s†` is an eigenvector of the transfer map of `A_{gx}`,
  hence a multiple of `ρ_{gx}`. The action tensors can be rescaled so that the multiple is the
  Perron eigenvalue, and then unitarity of `λ^R` gives `|L^x_{g,h}| = 1`
  (`BlockActionData.IsNormalized.star_lSymbol_mul_self`).

For locally orthogonal blocks this produces the data of
`MPOTensor.LocallyOrthogonalDefectSystem`, from which the modified fusion operators and Gauss laws
of Lemma `lemma:modif` follow (`FusionGauge.exists_locallyOrthogonalDefectSystem`).
-/

@[expose] public section

open scoped ComplexOrder Matrix MatrixOrder ScalarCohomology
open Matrix MPTensor

namespace MPOTensor

namespace GroupFamily

variable {d : ℕ} {G : Type} [Group G] {X : Type*} [MulAction G X] {D : X → ℕ}
  {F : GroupFamily G (Fin d)} {A : (x : X) → MPSTensor d (D x)}

/-! ### Identifications of equal blocks -/

omit [Group G] [MulAction G X] in
theorem castIndex_mul_evalWord {y z : X} (e : y = z) (w : List (Fin d)) :
    castIndex D e * Kraus.evalWord (A y) w = Kraus.evalWord (A z) w * castIndex D e := by
  subst e
  simp

omit [Group G] [MulAction G X] in
theorem sameMPV₂Pos_of_eq {y z : X} (e : y = z) : SameMPV₂Pos (A y) (A z) := by
  subst e
  exact SameMPV₂Pos.refl _

omit [Group G] [MulAction G X] in
theorem castIndex_mul_apply {y z : X} (e : y = z) {n : ℕ} (M : Matrix (Fin (D y)) (Fin n) ℂ)
    (a : Fin (D z)) (b : Fin n) : (castIndex D e * M) a b = M (e ▸ a) b := by
  subst e
  simp

namespace BlockActionData

variable (ad : BlockActionData F A) (E : ∀ g, StringEnd (F.tensor g) (Fin d))

/-- The defect tensor `g[x]`: the right end of a `U_g`-string on the state `A_x`, closed by the
action tensor. Source: arXiv:2502.20257, Proposition `prop:def_tens_anomalous`. -/
noncomputable def defectTensor (g : G) (x : X) (s : Fin d) :
    Matrix (Fin (D (g • x))) (Fin (D x)) ℂ :=
  ad.V g x * (E g).rightEnd (A x) s

variable {ad} (hA : ∀ x, Kraus.IsInjective (A x))
  (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x)))

include hA hperm

theorem V_mul_actTensor_mul_rightEnd (g : G) (x : X) (i s : Fin d) :
    ad.V g x * actTensor (F.tensor g) (A x) i * (E g).rightEnd (A x) s =
      A (g • x) i * ad.defectTensor E g x s :=
  ((E g).isRightReachable (A x)).pull_through (hA x) (ad.isReduction g x)
    ((hperm g x).sameMPV₂Pos_actTensor (SameMPV₂Pos.refl _)) i s

/-- **Moving a defect by one site.** Source: arXiv:2502.20257, `eq:wLR` and
`sec:defect_tensors`. -/
theorem mul_defectTensor (g : G) (x : X) (i s : Fin d) :
    A (g • x) i * ad.defectTensor E g x s =
      ∑ q : Fin d × Fin d, (E g).move (i, s) q • (ad.defectTensor E g x q.1 * A x q.2) := by
  rw [← V_mul_actTensor_mul_rightEnd E hA hperm, Matrix.mul_assoc, (E g).actTensor_mul_rightEnd,
    Matrix.mul_sum]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [Matrix.mul_smul, defectTensor, Matrix.mul_assoc]

theorem actV_mul_rightStack (g h : G) (x : X) (p : Fin d × Fin d) :
    ad.actV g h x * (E g).rightStack (E h) (A x) p =
      ad.defectTensor E g (h • x) p.1 * ad.defectTensor E h x p.2 := by
  rw [actV, StringEnd.rightStack, Matrix.mul_assoc,
    ← Matrix.mul_assoc (mulTensorAssocInvMatrix _ _ _), mulTensorAssocInvMatrix_mul_matrix,
    Matrix.one_mul, Matrix.mul_assoc,
    (E g).idKron_mul_rightEnd_mul (V_mul_actTensor_mul_rightEnd E hA hperm h x · p.2)]
  simp only [defectTensor, Matrix.mul_assoc]

/-- **Fusion of neighbouring defects**: `λ^R_{g,h} g[hx] h[x] = L^x_{g,h} e[ghx] gh[x]`.
Source: arXiv:2502.20257, `eq:fusop2`, lines 3303--3332. -/
theorem fusion_defectTensor (hF : F.IsNormalRepresentation) (fd : FusionData F) (g h : G) (x : X)
    (k r : Fin d) :
    ∑ p, fd.fusion E g h (k, r) p •
        (ad.defectTensor E g (h • x) p.1 * ad.defectTensor E h x p.2) =
      ((PermutationCochains.twoCochainEquiv.symm (ad.lSymbol fd) x g h : ℂˣ) : ℂ) •
        (castIndex D (mul_smul g h x) *
          (A ((g * h) • x) k * ad.defectTensor E (g * h) x r)) := by
  set L := ((PermutationCochains.twoCochainEquiv.symm (ad.lSymbol fd) x g h : ℂˣ) : ℂ)
  set T := actTensor (mulTensor (F.tensor g) (F.tensor h)) (A x)
  have hT : SameMPV₂Pos T (A (g • h • x)) :=
    ((hperm g (h • x)).mulTensor (hperm h x)).sameMPV₂Pos_actTensor (SameMPV₂Pos.refl _)
  have hgh : SameMPV₂Pos (actTensor (F.tensor (g * h)) (A x)) (A ((g * h) • x)) :=
    (hperm (g * h) x).sameMPV₂Pos_actTensor (SameMPV₂Pos.refl _)
  have hS : SameMPV₂Pos T (actTensor (F.tensor (g * h)) (A x)) :=
    hT.trans ((sameMPV₂Pos_of_eq (mul_smul g h x).symm).trans hgh.symm)
  obtain ⟨N, hN⟩ := isDressedProportional_lSymbol (fd := fd) (ad := ad)
    (fun x ↦ (hA x).isNormal) hperm x g h
  obtain ⟨W, hW⟩ := ad.exists_isReduction_actV g h x
  rw [← sub_eq_zero]
  refine (hA (g • h • x)).eq_zero_of_evalWord_mul
    (N := N + F.bondDim g * F.bondDim h * D x) fun w hw ↦ ?_
  rw [Matrix.mul_sub, sub_eq_zero]
  calc _ = ad.actV g h x * (Kraus.evalWord T w *
        ∑ p, fd.fusion E g h (k, r) p • (E g).rightStack (E h) (A x) p) := by
        simp_rw [Matrix.mul_sum, Matrix.mul_smul]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [← actV_mul_rightStack E hA hperm, ← ((E g).isRightReachable_rightStack (E h)
          (A x)).evalWord_pull_through (hA x) hW hT, Matrix.mul_assoc]
    _ = ad.actV g h x * Kraus.evalWord T (w ++ [k]) *
        (kronId (fd.W g h) (D x) * (E (g * h)).rightEnd (A x) r) := by
        rw [FusionData.fusion, StringEnd.evalWord_mul_fuse_rightEnd (E g) (E h) (E (g * h)) (A x)
          (fd.isReduction g h) (hF.sameMPV₂Pos_mulTensor g h) hS w (by omega) k r]
        simp [T, Kraus.evalWord_append, Matrix.mul_assoc]
    _ = L • (castIndex D (mul_smul g h x) * (ad.V (g * h) x *
        (kronId (fd.V g h) (D x) * Kraus.evalWord T (w ++ [k]) * kronId (fd.W g h) (D x)) *
          (E (g * h)).rightEnd (A x) r)) := by
        rw [hN (w ++ [k]) (by simp; omega), fuseV]
        simp only [T, L, Matrix.smul_mul, Matrix.mul_assoc]
    _ = L • (castIndex D (mul_smul g h x) * (Kraus.evalWord (A ((g * h) • x)) (w ++ [k]) *
          ad.defectTensor E (g * h) x r)) := by
        rw [((fd.isReduction g h).actTensor_kronId (A x)).evalWord,
          ((E (g * h)).isRightReachable (A x)).evalWord_pull_through (hA x)
            (ad.isReduction (g * h) x) hgh, defectTensor]
    _ = _ := by
        rw [Matrix.mul_smul, ← Matrix.mul_assoc (Kraus.evalWord _ w), ← castIndex_mul_evalWord]
        simp [Kraus.evalWord_append, Matrix.mul_assoc]

/-! ### Normalization -/

omit hA hperm in
/-- A sum `∑ Y ρ Y†` is unchanged when the family `Y` is mixed by a matrix with orthonormal
columns. -/
theorem sum_mul_conjTranspose_of_isometry {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {m n : ℕ} {U : Matrix ι κ ℂ} (hU : Uᴴ * U = 1) (Y : κ → Matrix (Fin m) (Fin n) ℂ)
    (ρ : Matrix (Fin n) (Fin n) ℂ) :
    ∑ i, (∑ k, U i k • Y k) * ρ * (∑ k, U i k • Y k)ᴴ = ∑ k, Y k * ρ * (Y k)ᴴ := by
  have hu : ∀ k l, ∑ i, U i k * star (U i l) = if l = k then 1 else 0 := fun k l ↦ by
    have := congrFun₂ hU l k
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, mul_comm] using this
  calc _ = ∑ i, ∑ k, ∑ l, (U i k * star (U i l)) • (Y k * ρ * (Y l)ᴴ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp_rw [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.sum_mul,
          Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    _ = ∑ k, ∑ l, (∑ i, U i k * star (U i l)) • (Y k * ρ * (Y l)ᴴ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ ↦ (Finset.sum_smul ..).symm
    _ = _ := by
        simp_rw [hu, ite_smul, one_smul, zero_smul]
        simp

omit hA hperm [Group G] [MulAction G X] in
theorem sum_mul_mul_conjTranspose_mul {m n l : ℕ} (Y : Fin d → Matrix (Fin m) (Fin n) ℂ)
    (Z : Fin d → Matrix (Fin n) (Fin l) ℂ) (ρ : Matrix (Fin l) (Fin l) ℂ) :
    ∑ p : Fin d × Fin d, (Y p.1 * Z p.2) * ρ * (Y p.1 * Z p.2)ᴴ =
      Kraus.map Y (Kraus.map Z ρ) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Kraus.map_apply, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- The eigenvector of the transfer map of `A_x` is carried by a defect to one of `A_{gx}` for the
same eigenvalue. -/
theorem map_defect_eigenvector (g : G) (x : X) {ρ : Matrix (Fin (D x)) (Fin (D x)) ℂ} {r : ℂ}
    (hρ : Kraus.map (A x) ρ = r • ρ) :
    Kraus.map (A (g • x)) (Kraus.map (ad.defectTensor E g x) ρ) =
      r • Kraus.map (ad.defectTensor E g x) ρ := by
  rw [← sum_mul_mul_conjTranspose_mul]
  simp_rw [mul_defectTensor E hA hperm]
  rw [sum_mul_conjTranspose_of_isometry (E g).conjTranspose_mul_move
    (fun q ↦ ad.defectTensor E g x q.1 * A x q.2), sum_mul_mul_conjTranspose_mul, hρ,
    ← Kraus.mapLM_apply, map_smul, Kraus.mapLM_apply]

omit hperm in
/-- A defect tensor does not vanish. -/
theorem exists_defectTensor_ne_zero (hD : ∀ x, 0 < D x) (g : G) (x : X) :
    ∃ s, ad.defectTensor E g x s ≠ 0 := by
  by_contra! h
  have : Nonempty (Fin (D (g • x))) := ⟨⟨0, hD _⟩⟩
  refine one_ne_zero (α := Matrix (Fin (D (g • x))) (Fin (D (g • x))) ℂ)
    ((hA (g • x)).eq_zero_of_mul fun i ↦ ?_)
  have := (ad.isReduction g x).evalWord [i]
  simp only [Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one] at this
  rw [Matrix.one_mul, ← this, (E g).actTensor_eq_sum, Matrix.mul_sum]
  simp_rw [← Matrix.mul_assoc]
  change (∑ s, ad.defectTensor E g x s * _) * _ = 0
  simp [h]

omit hA hperm in
/-- The action tensors are normalized with respect to eigenvectors `ρ_x` of the transfer maps if
every defect carries `ρ_x` to `r_x ρ_{gx}` and the defect of the identity element is `A_x`. -/
structure IsNormalized (ad : BlockActionData F A) (E : ∀ g, StringEnd (F.tensor g) (Fin d))
    (ρ : ∀ x, Matrix (Fin (D x)) (Fin (D x)) ℂ) (r : X → ℝ) : Prop where
  map_defect : ∀ g x, Kraus.map (ad.defectTensor E g x) (ρ x) = (r x : ℂ) • ρ (g • x)
  defect_one : ∀ x s, ad.defectTensor E 1 x s = castIndex D (one_smul G x).symm * A x s

omit hA hperm in
/-- The transfer maps of injective tensors have positive definite eigenvectors. -/
theorem exists_posDef_eigenvector (hA : ∀ x, Kraus.IsInjective (A x)) (hD : ∀ x, 0 < D x) (x : X) :
    ∃ (ρ : Matrix (Fin (D x)) (Fin (D x)) ℂ) (r : ℝ), ρ.PosDef ∧ 0 < r ∧
      Kraus.map (A x) ρ = (r : ℂ) • ρ := by
  have : NeZero (D x) := ⟨(hD x).ne'⟩
  obtain ⟨ρ, r, -, hr, hρ, he, -⟩ := exists_posDef_eigenvector_of_irreducible_positive_of_ne_zero
    (Kraus.mapLM (A x)) (Kraus.isPositiveMap_mapLM _)
    (Kraus.injective_implies_irreducibleCP _ (hA x))
    (fun h ↦ by
      refine one_ne_zero (α := Matrix (Fin (D x)) (Fin (D x)) ℂ)
        ((hA x).eq_zero_of_mul fun i ↦ ?_)
      have h1 : ∑ i, A x i * (A x i)ᴴ = 0 := by
        simpa [Kraus.map_apply] using LinearMap.congr_fun h 1
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        (Matrix.posSemidef_self_mul_conjTranspose (A x i)).nonneg).1 h1 i (Finset.mem_univ i)
      rw [Matrix.one_mul]
      exact Matrix.self_mul_conjTranspose_eq_zero.1 h2)
  exact ⟨ρ, r, hρ, hr, he⟩

/-- Every defect carries the Perron eigenvector to a positive multiple of the Perron
eigenvector, and the Perron eigenvalue is constant on orbits. -/
theorem exists_map_defect (hD : ∀ x, 0 < D x)
    {ρ : ∀ x, Matrix (Fin (D x)) (Fin (D x)) ℂ} {r : X → ℝ} (hρ : ∀ x, (ρ x).PosDef)
    (hr : ∀ x, 0 < r x) (he : ∀ x, Kraus.map (A x) (ρ x) = (r x : ℂ) • ρ x) (g : G) (x : X) :
    r (g • x) = r x ∧ ∃ c : ℝ, 0 < c ∧
      Kraus.map (ad.defectTensor E g x) (ρ x) = (c : ℂ) • ρ (g • x) := by
  have : NeZero (D (g • x)) := ⟨(hD _).ne'⟩
  set σ := Kraus.map (ad.defectTensor E g x) (ρ x)
  have hσe : Kraus.mapLM (A (g • x)) σ = (r x : ℂ) • σ :=
    map_defect_eigenvector E hA hperm g x (he x)
  have hσ : σ.PosSemidef :=
    Matrix.posSemidef_sum _ fun s _ ↦ (hρ x).posSemidef.mul_mul_conjTranspose_same _
  have hσ0 : σ ≠ 0 := fun h0 ↦ by
    obtain ⟨s, hs⟩ := exists_defectTensor_ne_zero (ad := ad) E hA hD g x
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      ((hρ x).posSemidef.mul_mul_conjTranspose_same (ad.defectTensor E g x i)).nonneg).1 h0 s
        (Finset.mem_univ s)
    refine hs (Matrix.conjTranspose_eq_zero.1 (Matrix.ext_of_mulVec_single fun j ↦ ?_))
    rw [Matrix.zero_mulVec]
    by_contra hv
    refine (hρ x).dotProduct_mulVec_pos hv |>.ne' ?_
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.mulVec_mulVec,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
    simp only [h2, Matrix.zero_mulVec, dotProduct_zero]
  have hpos := Kraus.isPositiveMap_mapLM (A (g • x))
  have hirr := Kraus.injective_implies_irreducibleCP _ (hA (g • x))
  have hrr : r x = r (g • x) := positive_eigenvalue_eq_perron_of_irreducible_positive _ hpos hirr
    (hr _) (hρ _) (he (g • x)) (hr x) hσ hσ0 hσe
  refine ⟨hrr.symm, ?_⟩
  obtain ⟨c, hc⟩ := isHermitian_eigenvector_eq_smul_of_irreducible_positive _ hpos hirr
    (hr _).le (hρ (g • x)) (he (g • x)) hσ.isHermitian (hrr ▸ hσe)
  obtain ⟨htre, htim⟩ := Complex.lt_def.1 (hρ (g • x)).trace_pos
  obtain ⟨hsre, hsim⟩ := Complex.le_def.1 hσ.trace_nonneg
  rw [hc, Matrix.trace_smul, smul_eq_mul] at hsre hsim
  simp only [Complex.zero_re, Complex.zero_im] at htre htim hsre hsim
  rw [Complex.mul_re, ← htim, mul_zero, sub_zero] at hsre
  rw [Complex.mul_im, ← htim, mul_zero, zero_add] at hsim
  have hre : 0 ≤ c.re := nonneg_of_mul_nonneg_left hsre htre
  have him : c.im = 0 := (mul_eq_zero.1 hsim.symm).resolve_right htre.ne'
  have hc1 : c ≠ 0 := by
    rintro rfl
    exact hσ0 (by rw [hc, zero_smul])
  have hcr : ((c.re : ℝ) : ℂ) = c := Complex.ext rfl (by simp [him])
  refine ⟨c.re, lt_of_le_of_ne hre fun h ↦ hc1 ?_, by rw [hcr, hc]⟩
  rw [← hcr, ← h]
  simp

/-- The defect of the identity element is a multiple of the block tensor. -/
theorem exists_defectTensor_one (hD : ∀ x, 0 < D x) (hF : F.IsNormalRepresentation)
    (fd : FusionData F) (hfd : fd.fusion E 1 1 = 1) (x : X) :
    ∃ l : ℂ, l ≠ 0 ∧ ∀ s, ad.defectTensor E 1 x s =
      l • (castIndex D (one_smul G x).symm * A x s) := by
  suffices h : ∀ x, ∃ l : ℂ, ∀ s, ad.defectTensor E 1 x s =
      l • (castIndex D (one_smul G x).symm * A x s) by
    obtain ⟨l, hl⟩ := h x
    refine ⟨l, ?_, hl⟩
    rintro rfl
    obtain ⟨s, hs⟩ := exists_defectTensor_ne_zero (ad := ad) E hA hD 1 x
    exact hs (by rw [hl, zero_smul])
  suffices h : ∀ x : X, ∃ l : ℂ, ∀ s, ad.defectTensor E 1 ((1 : G) • x) s =
      l • (castIndex D (one_smul G ((1 : G) • x)).symm * A ((1 : G) • x) s) from
    fun x ↦ (one_smul G x) ▸ h x
  intro x
  refine ⟨((PermutationCochains.twoCochainEquiv.symm (ad.lSymbol fd) x 1 1 : ℂˣ) : ℂ),
    fun k ↦ ?_⟩
  have hcast : ∀ (a : G) (e : a = 1) (e' : a • x = (1 : G) • (1 : G) • x) (s : Fin d),
      castIndex D e' * (A (a • x) k * ad.defectTensor E a x s) =
        castIndex D (one_smul G ((1 : G) • x)).symm *
          (A ((1 : G) • x) k * ad.defectTensor E 1 x s) := by
    rintro a rfl e' s
    rfl
  have h : ∀ s, (ad.defectTensor E 1 ((1 : G) • x) k -
      ((PermutationCochains.twoCochainEquiv.symm (ad.lSymbol fd) x 1 1 : ℂˣ) : ℂ) •
        (castIndex D (one_smul G ((1 : G) • x)).symm * A ((1 : G) • x) k)) *
          ad.defectTensor E 1 x s = 0 := fun s ↦ by
    have := fusion_defectTensor (ad := ad) E hA hperm hF fd 1 1 x k s
    rw [hfd, hcast _ (one_mul 1)] at this
    rw [Matrix.sub_mul, sub_eq_zero, Matrix.smul_mul, Matrix.mul_assoc, ← this]
    simp [Matrix.one_apply, ite_smul]
  choose ρ r hρ hr he using exists_posDef_eigenvector hA hD
  obtain ⟨-, c, hc, hm⟩ := exists_map_defect (ad := ad) E hA hperm hD hρ hr he 1 x
  rw [← sub_eq_zero]
  set M := ad.defectTensor E 1 ((1 : G) • x) k - _
  have h0 : M * ((c : ℂ) • ρ ((1 : G) • x)) = 0 := by
    rw [← hm, Kraus.map_apply, Matrix.mul_sum]
    exact Finset.sum_eq_zero fun s _ ↦ by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.zero_mul, Matrix.zero_mul]
  rw [Matrix.mul_smul, smul_eq_zero_iff_right (by exact_mod_cast hc.ne')] at h0
  have hu := (hρ ((1 : G) • x)).isUnit
  rw [← Matrix.mul_one M, ← Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu),
    ← Matrix.mul_assoc, h0, Matrix.zero_mul]

omit hA hperm in
theorem map_castIndex_mul {y z : X} (e : y = z) {ρ : ∀ x, Matrix (Fin (D x)) (Fin (D x)) ℂ}
    {c : ℂ} (h : Kraus.map (A y) (ρ y) = c • ρ y) :
    Kraus.map (fun s ↦ castIndex D e * A y s) (ρ y) = c • ρ z := by
  subst e
  simpa using h

/-- **Existence of normalized action tensors.** Source: arXiv:2502.20257, Proposition
`prop:unitarity_and_gauges`, lines 3303--3346. -/
theorem exists_isNormalized (hD : ∀ x, 0 < D x) (hF : F.IsNormalRepresentation)
    (fd : FusionData F) (hfd : fd.fusion E 1 1 = 1)
    {ρ : ∀ x, Matrix (Fin (D x)) (Fin (D x)) ℂ} {r : X → ℝ} (hρ : ∀ x, (ρ x).PosDef)
    (hr : ∀ x, 0 < r x) (he : ∀ x, Kraus.map (A x) (ρ x) = (r x : ℂ) • ρ x) :
    ∃ ad : BlockActionData F A, ad.IsNormalized E ρ r := by
  classical
  obtain ⟨ad⟩ := nonempty_blockActionData (fun x ↦ (hA x).isNormal) hD hperm
  have hz : ∀ g x, ∃ z : ℂ, z ≠ 0 ∧
      Kraus.map (fun s ↦ z • ad.defectTensor E g x s) (ρ x) = (r x : ℂ) • ρ (g • x) ∧
      ∀ hg : g = 1, ∀ s, z • ad.defectTensor E g x s =
        castIndex D (by rw [hg, one_smul]) * A x s := by
    intro g x
    by_cases hg : g = 1
    · subst hg
      obtain ⟨l, hl0, hl⟩ := exists_defectTensor_one (ad := ad) E hA hperm hD hF fd hfd x
      have h1 : ∀ s, l⁻¹ • ad.defectTensor E 1 x s =
          castIndex D (one_smul G x).symm * A x s := fun s ↦ by
        rw [hl, smul_smul, inv_mul_cancel₀ hl0]
        exact one_smul ℂ _
      refine ⟨l⁻¹, inv_ne_zero hl0, ?_, fun _ s ↦ h1 s⟩
      simp_rw [h1]
      exact map_castIndex_mul _ (he x)
    · obtain ⟨-, c, hc, hm⟩ := exists_map_defect (ad := ad) E hA hperm hD hρ hr he g x
      have hq : 0 < r x / c := div_pos (hr x) hc
      refine ⟨(Real.sqrt (r x / c) : ℂ), by exact_mod_cast (Real.sqrt_pos.2 hq).ne', ?_,
        fun h ↦ absurd h hg⟩
      have : Kraus.map (fun s ↦ (Real.sqrt (r x / c) : ℂ) • ad.defectTensor E g x s) (ρ x) =
          ((Real.sqrt (r x / c) * Real.sqrt (r x / c) : ℝ) : ℂ) •
            Kraus.map (ad.defectTensor E g x) (ρ x) := by
        simp only [Kraus.map_apply, Finset.smul_sum, Matrix.conjTranspose_smul, Matrix.smul_mul,
          Matrix.mul_smul, smul_smul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
      rw [this, Real.mul_self_sqrt hq.le, hm, smul_smul, ← Complex.ofReal_mul,
        div_mul_cancel₀ _ hc.ne']
  choose z hz0 hzm hz1 using hz
  refine ⟨⟨fun g x ↦ (z g x)⁻¹⁻¹ • ad.V g x, fun g x ↦ (z g x)⁻¹ • ad.W g x, fun g x ↦
    (ad.isReduction g x).reciprocal_smul (inv_ne_zero (hz0 g x))⟩, fun g x ↦ ?_, fun x s ↦ ?_⟩
  · convert hzm g x using 2
    funext s
    simp only [defectTensor, inv_inv, Matrix.smul_mul]
  · simpa only [defectTensor, inv_inv, Matrix.smul_mul] using hz1 1 x rfl s

/-- **The L-symbols of normalized action tensors are phases.** Source: arXiv:2502.20257,
Proposition `prop:unitarity_and_gauges`, line 3341. -/
theorem IsNormalized.star_lSymbol_mul_self (hD : ∀ x, 0 < D x) (hF : F.IsNormalRepresentation)
    (fd : FusionData F) {ρ : ∀ x, Matrix (Fin (D x)) (Fin (D x)) ℂ} {r : X → ℝ}
    (had : ad.IsNormalized E ρ r) (hρ : ∀ x, (ρ x).PosDef) (hr : ∀ x, 0 < r x)
    (he : ∀ x, Kraus.map (A x) (ρ x) = (r x : ℂ) • ρ x) (x : X) (g h : G)
    (hu : (fd.fusion E g h)ᴴ * fd.fusion E g h = 1) :
    star ((PermutationCochains.twoCochainEquiv.symm (ad.lSymbol fd) x g h : ℂˣ) : ℂ) *
      ((PermutationCochains.twoCochainEquiv.symm (ad.lSymbol fd) x g h : ℂˣ) : ℂ) = 1 := by
  have key := sum_mul_conjTranspose_of_isometry hu
    (fun p ↦ ad.defectTensor E g (h • x) p.1 * ad.defectTensor E h x p.2) (ρ x)
  have hL := fun i : Fin d × Fin d ↦
    fusion_defectTensor (ad := ad) E hA hperm hF fd g h x i.1 i.2
  simp only [Prod.mk.eta] at hL
  set L := ((PermutationCochains.twoCochainEquiv.symm (ad.lSymbol fd) x g h : ℂˣ) : ℂ)
  have hcast : ∀ {y z : X} (e : y = z), castIndex D e * ρ y * (castIndex D e)ᴴ = ρ z := by
    rintro y z rfl
    simp
  have hr1 := (exists_map_defect (ad := ad) E hA hperm hD hρ hr he h x).1
  have hr2 := (exists_map_defect (ad := ad) E hA hperm hD hρ hr he (g * h) x).1
  have h1 : ∑ i : Fin d × Fin d, (∑ p, fd.fusion E g h i p •
      (ad.defectTensor E g (h • x) p.1 * ad.defectTensor E h x p.2)) * ρ x *
        (∑ p, fd.fusion E g h i p •
          (ad.defectTensor E g (h • x) p.1 * ad.defectTensor E h x p.2))ᴴ =
      (star L * L * (r x * r x)) • ρ (g • h • x) := by
    simp_rw [hL]
    calc _ = (L * star L) • (castIndex D (mul_smul g h x) *
          (∑ p : Fin d × Fin d, (A ((g * h) • x) p.1 * ad.defectTensor E (g * h) x p.2) * ρ x *
            (A ((g * h) • x) p.1 * ad.defectTensor E (g * h) x p.2)ᴴ) *
              (castIndex D (mul_smul g h x))ᴴ) := by
          rw [Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul (castIndex D _)]
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, mul_comm]
      _ = _ := by
          rw [sum_mul_mul_conjTranspose_mul, had.map_defect, ← Kraus.mapLM_apply, map_smul,
            Kraus.mapLM_apply, he, hr2]
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcast]
          congr 1
          ring
  rw [h1, sum_mul_mul_conjTranspose_mul, had.map_defect, ← Kraus.mapLM_apply, map_smul,
    Kraus.mapLM_apply, had.map_defect, hr1, smul_smul (r x : ℂ)] at key
  have : NeZero (D (g • h • x)) := ⟨(hD _).ne'⟩
  have hne : ρ (g • h • x) ≠ 0 := fun h0 ↦ by
    have := (hρ (g • h • x)).trace_pos
    simp [h0] at this
  have hrr : (r x * r x : ℂ) ≠ 0 := by exact_mod_cast (mul_pos (hr x) (hr x)).ne'
  exact mul_right_cancel₀ hrr ((smul_left_injective ℂ hne key).trans (one_mul _).symm)

end BlockActionData

/-! ### The defect system -/

section System

variable [Fintype X] [DecidableEq X]
  (T : (g : G) → (x : X) → Fin d → Matrix (Fin (D (g • x))) (Fin (D x)) ℂ)

omit [Fintype X] in
theorem defectBlockMatrix_apply (g : G) (s : Fin d) (y x : X) (a : Fin (D y)) (b : Fin (D x)) :
    defectBlockMatrix T g s ⟨y, a⟩ ⟨x, b⟩ =
      if h : g • x = y then (castIndex D h * T g x s) a b else 0 := by
  by_cases h : g • x = y
  · subst h
    simp [defectBlockMatrix]
  · simp [defectBlockMatrix, h, Ne.symm h]

theorem defectBlockMatrix_mul_apply (g h : G) (s t : Fin d) (y x : X) (a : Fin (D y))
    (b : Fin (D x)) :
    (defectBlockMatrix T g s * defectBlockMatrix T h t) ⟨y, a⟩ ⟨x, b⟩ =
      if e : g • h • x = y then (castIndex D e * (T g (h • x) s * T h x t)) a b else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single (h • x)]
  · simp_rw [defectBlockMatrix_apply]
    split_ifs with e
    · subst e
      simp only [castIndex_rfl, Matrix.one_mul]
      rw [Matrix.mul_apply]
    · simp
  · intro z _ hz
    simp [defectBlockMatrix_apply, hz.symm]
  · simp

/-- **The defect system of a matrix product unitary representation.** Locally orthogonal injective
blocks permuted by a representation, together with its unitary fusion operators `λ^R_{g,h}`, carry
defect tensors satisfying `eq:fusop2` with L-symbols of modulus one and with `e[x] = A_x`.
Source: arXiv:2502.20257, Proposition `prop:unitarity_and_gauges`, lines 3268--3346, and the
hypotheses of Lemma `lemma:modif`, lines 4215--4326. -/
theorem FusionGauge.exists_locallyOrthogonalDefectSystem (γ : FusionGauge F)
    (hF : F.IsNormalRepresentation) (hA : ∀ x, Kraus.IsInjective (A x)) (hD : ∀ x, 0 < D x)
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x)))
    (hloc : ∀ x y, x ≠ y → Kraus.mixedMapLM (A x) (A y) = 0) :
    ∃ (ad : BlockActionData F A) (S : LocallyOrthogonalDefectSystem d G X D),
      S.blocks = A ∧ S.fusionOp = γ.operator ∧
      S.defectMat = defectBlockMatrix (ad.defectTensor γ.ends) ∧
      ∀ x g h, S.lSymbol x g h = ((PermutationCochains.twoCochainEquiv.symm
        (ad.lSymbol γ.toFusionData) x g h : ℂˣ) : ℂ) := by
  choose ρ r hρ hr he using BlockActionData.exists_posDef_eigenvector hA hD
  obtain ⟨ad, had⟩ := BlockActionData.exists_isNormalized γ.ends hA hperm hD hF γ.toFusionData
    (γ.fusion_one_left 1) hρ hr he
  refine ⟨ad, {
    blocks := A
    locallyOrthogonal := hloc
    defectMat := defectBlockMatrix (ad.defectTensor γ.ends)
    defectMat_sector := defectBlockMatrix_sector _
    defectMat_one := fun i ↦ ?_
    fusionOp := γ.operator
    lSymbol := fun x g h ↦
      ((PermutationCochains.twoCochainEquiv.symm (ad.lSymbol γ.toFusionData) x g h : ℂˣ) : ℂ)
    lSymbol_unit := fun x g h ↦ had.star_lSymbol_mul_self γ.ends hA hperm hD hF γ.toFusionData
      hρ hr he x g h (Matrix.mem_unitaryGroup_iff'.1 (γ.fusion_mem_unitaryGroup g h))
    fusion_eq := ?_ }, rfl, rfl, rfl, fun _ _ _ ↦ rfl⟩
  · ext ⟨y, a⟩ ⟨x, b⟩
    rw [defectBlockMatrix_apply]
    by_cases h : x = y
    · subst h
      rw [dite_eq_left (one_smul G x), had.defect_one, castIndex_mul_castIndex_assoc,
        castIndex_rfl, Matrix.one_mul, Matrix.blockDiagonal'_apply_eq]
    · rw [dite_eq_right (by simpa using h), Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm h)]
  · rintro g h ⟨y, a⟩ ⟨x, b⟩
    funext m
    have hsum : ((γ.operator g h : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ) *ᵥ
        twoSiteDefectVector (defectBlockMatrix (ad.defectTensor γ.ends)) g h ⟨y, a⟩ ⟨x, b⟩) m =
        ∑ p : Fin d × Fin d, γ.fusion γ.ends g h (m 0, m 1) p *
          (defectBlockMatrix (ad.defectTensor γ.ends) g p.1 *
            defectBlockMatrix (ad.defectTensor γ.ends) h p.2) ⟨y, a⟩ ⟨x, b⟩ := by
      rw [← (finTwoArrowEquiv (Fin d)).sum_comp]
      rfl
    rw [hsum]
    simp only [Pi.smul_apply, twoSiteDefectVector, defectBlockMatrix_mul_apply, smul_eq_mul]
    by_cases e : g • h • x = y
    · subst e
      have e' : (1 : G) • (g * h) • x = g • h • x := by rw [one_smul, mul_smul]
      have hf := congrFun₂ (BlockActionData.fusion_defectTensor (ad := ad) γ.ends hA hperm hF
        γ.toFusionData g h x (m 0) (m 1)) a b
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hf
      rw [dite_eq_left e', had.defect_one, Matrix.mul_assoc, castIndex_mul_castIndex_assoc, ← hf]
      simp
    · have e' : ¬ (1 : G) • (g * h) • x = y := by rwa [one_smul, mul_smul]
      rw [dite_eq_right e']
      simp [e]

/-- **State-level gauging data of a representation by matrix product unitaries.** A finite group
represented by matrix product unitaries and permuting locally orthogonal injective blocks has
unitary fusion operators and defect tensors satisfying `eq:fusop2` with L-symbols of modulus one.
Hence it has the modified fusion operators of Lemma `lemma:modif` and modified Gauss laws fixing
the gauged state (`LocallyOrthogonalDefectSystem.exists_modifiedGaussLaw_fixing_gaugedMPS`).
Source: arXiv:2502.20257, Proposition `prop:unitarity_and_gauges`, lines 3268--3346, and Lemma
`lemma:modif`, lines 4215--4335. -/
theorem IsRepresentation.exists_locallyOrthogonalDefectSystem [Finite G]
    (hF : F.IsRepresentation) (hU : ∀ g, IsMPUCanonicalFormII (F.tensor g))
    (hA : ∀ x, Kraus.IsInjective (A x)) (hD : ∀ x, 0 < D x)
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x)))
    (hloc : ∀ x y, x ≠ y → Kraus.mixedMapLM (A x) (A y) = 0) :
    ∃ (γ : FusionGauge F) (ad : BlockActionData F A) (S : LocallyOrthogonalDefectSystem d G X D),
      S.blocks = A ∧ S.fusionOp = γ.operator ∧
      S.defectMat = defectBlockMatrix (ad.defectTensor γ.ends) := by
  obtain ⟨γ, -⟩ := hF.exists_fusionGauge hU
  obtain ⟨ad, S, h1, h2, h3, -⟩ :=
    γ.exists_locallyOrthogonalDefectSystem hF.isNormalRepresentation hA hD hperm hloc
  exact ⟨γ, ad, S, h1, h2, h3⟩

end System

end GroupFamily

end MPOTensor
