/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.QCA.SupportAlgebra.SiteChainGNVWIndex
public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Free
public import QICLean.Algebra.Matrix.KroneckerEmbed
public import QICLean.Algebra.OperatorSchmidt.Basic
public import QICLean.Algebra.Kronecker.TensorMap
public import QICLean.Algebra.StarSubalgebra.CommutingProduct
public import QICLean.Algebra.Kronecker.CommutingDecomposition
public import QICLean.Algebra.Kronecker.SupportAlgebra
public import QICLean.Algebra.Kronecker.SupportAlgebraCommutant
public import TNLean.QCA.QuasiLocal.QuasiLocalTranslation

/-!
# Direct GNVW normalization of the two one-site translations

The source Heisenberg shift moves observables left, so it is translation
by minus one. Its actual finite image is the full left tensor factor;
its supports are therefore full on the left and scalar on the right.
The opposite translation has the reversed pair of support factors.

Source: GNVW, arXiv:0910.3675v2, equations RR2x and dimtransfer and their
shift example, lines 1251--1268 and 1317--1329. The inverse-orientation
calculation is a convention check, not a printed composition/inversion law.

**Scope restriction (homogeneous chain):** The fixed on-site size is
positive; see `docs/paper-gaps/gnvw12_site_dependent_adjacent_generation_scope.tex`.
No regrouping-independence or composition theorem is used.

**Local fix (shift-example subscript):** The scalar support in the source
shift example is the odd support; line 1268 repeats the even subscript.
The correction is recorded in
`docs/paper-gaps/gnvw12_shift_example_subscript.tex`.
-/

@[expose] public section

namespace SpinChain

open SpinSystem

variable (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α]

/-- Translation has its actual singleton propagation neighbourhood.
This identifies the source Heisenberg shift orientation before enlarging
the neighbourhood; GNVW, arXiv:0910.3675v2, lines 609--621 and 1251--1268. -/
theorem quasiLocalTranslation_propagatesWithin_singleton (a : ℤ) :
    PropagatesWithin (quasiLocalTranslation ℤ α a) {a} := by
  intro Λ z hz
  obtain ⟨A, rfl⟩ := hz
  rw [quasiLocalTranslation_quasiLocalObservable, regionSumset_singleton_right]
  exact QuasiLocalSupportedIn.quasiLocalObservable _

/-- The source Heisenberg shift, which moves observables left and states
right, has the required nearest-neighbour presentation. Source: GNVW,
arXiv:0910.3675v2, lines 609--621 and 1251--1268. -/
theorem quasiLocalTranslation_propagatesWithin_neg_one :
    PropagatesWithin (quasiLocalTranslation ℤ α (-1)) (Finset.Icc (-1) 1) := by
  apply (quasiLocalTranslation_propagatesWithin_singleton α (-1)).mono
  intro a ha
  have ha' : a = -1 := Finset.mem_singleton.mp ha
  subst a
  norm_num

/-- The opposite observable translation also has a nearest-neighbour
presentation; this is the direct inverse-orientation convention check
for GNVW, arXiv:0910.3675v2, lines 609--621 and 1317--1329. -/
theorem quasiLocalTranslation_propagatesWithin_one :
    PropagatesWithin (quasiLocalTranslation ℤ α 1) (Finset.Icc (-1) 1) := by
  apply (quasiLocalTranslation_propagatesWithin_singleton α 1).mono
  intro a ha
  have ha' : a = 1 := Finset.mem_singleton.mp ha
  subst a
  norm_num

/-- Translation maps a full finite-region algebra onto the full algebra
of the translated region, not just into it. This is the local content
of the GNVW shift example, arXiv:0910.3675v2, lines 1251--1268. -/
theorem range_quasiLocalTranslation_comp_quasiLocalObservable (a : ℤ) (Λ : Finset ℤ) :
    ((quasiLocalTranslation ℤ α a).toStarAlgHom.comp (quasiLocalObservable α Λ)).range =
      (quasiLocalObservable α (translateRegion a Λ)).range := by
  ext z
  constructor
  · rintro ⟨A, rfl⟩
    exact ⟨localTranslation α a Λ A,
      (quasiLocalTranslation_quasiLocalObservable ℤ α a Λ A).symm⟩
  · rintro ⟨A, rfl⟩
    refine ⟨(localTranslation α a Λ).symm A, ?_⟩
    change quasiLocalTranslation ℤ α a
      (quasiLocalObservable α Λ ((localTranslation α a Λ).symm A)) = _
    rw [quasiLocalTranslation_quasiLocalObservable, StarAlgEquiv.apply_symm_apply]
    rfl

variable {α}

/-- The source left-moving observable shift sends the source even pair
exactly onto its left target pair; GNVW, arXiv:0910.3675v2, RR2x shift example. -/
theorem translateRegion_neg_one_evenPair (x : ℤ) :
    translateRegion (-1) (evenPair x) = leftPair x := by
  ext i
  simp only [mem_translateRegion, evenPair, leftPair,
    Finset.mem_insert, Finset.mem_singleton]
  omega

/-- The opposite observable shift sends the source even pair onto its
right target pair; direct GNVW convention check, arXiv:0910.3675v2, lines 1251--1268. -/
theorem translateRegion_one_evenPair (x : ℤ) :
    translateRegion 1 (evenPair x) = rightPair x := by
  ext i
  simp only [mem_translateRegion, evenPair, rightPair,
    Finset.mem_insert, Finset.mem_singleton]
  omega

namespace PropagatesWithin

open SpinSystem.PropagatesWithin

/-- The source shift's actual finite local image is the full left tensor
factor in canonical ordered coordinates; GNVW, arXiv:0910.3675v2,
equation RR2x and shift example, lines 1251--1268. -/
theorem evenPairLocalImage_quasiLocalTranslation_neg_one (x : ℤ) :
    evenPairLocalImage (quasiLocalTranslation_propagatesWithin_neg_one α) x =
      (Matrix.leftKroneckerEmbed (m := Config α (leftPair x))
        (n := Config α (rightPair x))).range := by
  apply StarSubalgebra.map_injective
    (SpinSystem.bipartiteMatrixToQuasiLocalObservable_injective (X := fun _ : ℤ ↦ α)
      (disjoint_leftPair_rightPair x))
  rw [evenPairLocalImage_map_bipartiteMatrixToQuasiLocalObservable,
    SpinSystem.map_range_leftKroneckerEmbed_bipartiteMatrixToQuasiLocalObservable,
    range_quasiLocalTranslation_comp_quasiLocalObservable, translateRegion_neg_one_evenPair]

/-- The opposite translation has the full right tensor factor as its
actual finite image; direct orientation check for GNVW,
arXiv:0910.3675v2, equation RR2x, lines 1251--1268. -/
theorem evenPairLocalImage_quasiLocalTranslation_one (x : ℤ) :
    evenPairLocalImage (quasiLocalTranslation_propagatesWithin_one α) x =
      (Matrix.rightKroneckerEmbed (m := Config α (leftPair x))
        (n := Config α (rightPair x))).range := by
  apply StarSubalgebra.map_injective
    (SpinSystem.bipartiteMatrixToQuasiLocalObservable_injective (X := fun _ : ℤ ↦ α)
      (disjoint_leftPair_rightPair x))
  rw [evenPairLocalImage_map_bipartiteMatrixToQuasiLocalObservable,
    SpinSystem.map_range_rightKroneckerEmbed_bipartiteMatrixToQuasiLocalObservable,
    range_quasiLocalTranslation_comp_quasiLocalObservable, translateRegion_one_evenPair]

/-- Directly computed full-even/scalar-odd support of the source shift.
The scalar factor corrects the repeated even subscript in GNVW's printed
example; arXiv:0910.3675v2, line 1268. -/
theorem supportAlgebras_quasiLocalTranslation_neg_one (x : ℤ) :
    evenSupportAlgebra (quasiLocalTranslation_propagatesWithin_neg_one α) x = ⊤ ∧
      oddSupportAlgebra (quasiLocalTranslation_propagatesWithin_neg_one α) x = ⊥ := by
  simp only [evenSupportAlgebra, oddSupportAlgebra,
    evenPairLocalImage_quasiLocalTranslation_neg_one,
    Matrix.leftSupportAlgebra_range_leftKroneckerEmbed,
    Matrix.rightSupportAlgebra_range_leftKroneckerEmbed, and_self]

/-- Directly computed scalar-even/full-odd supports of the opposite
translation; this checks the GNVW shift orientation without assuming
an index-inversion theorem, arXiv:0910.3675v2, lines 609--621 and 1317--1329. -/
theorem supportAlgebras_quasiLocalTranslation_one (x : ℤ) :
    evenSupportAlgebra (quasiLocalTranslation_propagatesWithin_one α) x = ⊥ ∧
      oddSupportAlgebra (quasiLocalTranslation_propagatesWithin_one α) x = ⊤ := by
  simp only [evenSupportAlgebra, oddSupportAlgebra,
    evenPairLocalImage_quasiLocalTranslation_one,
    Matrix.leftSupportAlgebra_range_rightKroneckerEmbed,
    Matrix.rightSupportAlgebra_range_rightKroneckerEmbed, and_self]

private noncomputable def fullMatrixSubtypeEquiv (m : Type*) [Fintype m] [DecidableEq m] :
    ↥(⊤ : StarSubalgebra ℂ (Matrix m m ℂ)) ≃⋆ₐ[ℂ] Matrix m m ℂ :=
  StarAlgEquiv.ofBijective (⊤ : StarSubalgebra ℂ (Matrix m m ℂ)).subtype
    ⟨Subtype.val_injective, fun A ↦ ⟨⟨A, StarSubalgebra.mem_top⟩, rfl⟩⟩

/-- The actual even support matrix size of the source shift is the full
physical pair size, computed by its full-matrix presentation;
GNVW, arXiv:0910.3675v2, shift example, lines 1251--1268 and 1325--1329. -/
theorem supportAlgebraMatrixSize_quasiLocalTranslation_neg_one_even (x : ℤ) :
    supportAlgebraMatrixSize (quasiLocalTranslation_propagatesWithin_neg_one α) (2 * x) =
      Fintype.card α * Fintype.card α := by
  let e : ↥(evenSupportAlgebra (quasiLocalTranslation_propagatesWithin_neg_one α) x)
      ≃⋆ₐ[ℂ] Matrix (Fin (Fintype.card (Config α (leftPair x))))
        (Fin (Fintype.card (Config α (leftPair x)))) ℂ := by
    rw [(supportAlgebras_quasiLocalTranslation_neg_one x).1]
    exact (fullMatrixSubtypeEquiv (Config α (leftPair x))).trans
      (Matrix.reindexStarAlgEquiv ℂ ℂ (Fintype.equivFin (Config α (leftPair x))))
  have hsize := supportAlgebraMatrixSize_even_eq_of_equiv
    (quasiLocalTranslation_propagatesWithin_neg_one α) x e
  have hcard : Fintype.card (Config α (leftPair x)) = Fintype.card α * Fintype.card α := by
    rw [card_config]
    have hne : 2 * x - 1 ≠ 2 * x := by omega
    simp [leftPair, hne, pow_two]
  exact hsize.trans hcard

/-- The source shift's scalar odd factor has actual matrix size one,
derived from its companion full factor and the product identity;
GNVW, arXiv:0910.3675v2, shift example, lines 1251--1268 and 1325--1329. -/
theorem supportAlgebraMatrixSize_quasiLocalTranslation_neg_one_odd (x : ℤ) :
    supportAlgebraMatrixSize (quasiLocalTranslation_propagatesWithin_neg_one α) (2 * x + 1) =
      1 := by
  have h := (supportAlgebraMatrixSize_spec
    (quasiLocalTranslation_propagatesWithin_neg_one α)).2.2.2.1 x
  rw [supportAlgebraMatrixSize_quasiLocalTranslation_neg_one_even] at h
  apply Nat.eq_of_mul_eq_mul_left
    (Nat.mul_pos (Fintype.card_pos (α := α)) (Fintype.card_pos (α := α)))
  simpa only [mul_one] using h

/-- The opposite translation's full odd support has matrix size equal to
the full physical pair size; direct inverse-orientation check for GNVW,
arXiv:0910.3675v2, lines 1251--1268 and 1325--1329. -/
theorem supportAlgebraMatrixSize_quasiLocalTranslation_one_odd (x : ℤ) :
    supportAlgebraMatrixSize (quasiLocalTranslation_propagatesWithin_one α) (2 * x + 1) =
      Fintype.card α * Fintype.card α := by
  let e : ↥(oddSupportAlgebra (quasiLocalTranslation_propagatesWithin_one α) x)
      ≃⋆ₐ[ℂ] Matrix (Fin (Fintype.card (Config α (rightPair x))))
        (Fin (Fintype.card (Config α (rightPair x)))) ℂ := by
    rw [(supportAlgebras_quasiLocalTranslation_one x).2]
    exact (fullMatrixSubtypeEquiv (Config α (rightPair x))).trans
      (Matrix.reindexStarAlgEquiv ℂ ℂ (Fintype.equivFin (Config α (rightPair x))))
  have hsize := supportAlgebraMatrixSize_odd_eq_of_equiv
    (quasiLocalTranslation_propagatesWithin_one α) x e
  have hcard : Fintype.card (Config α (rightPair x)) = Fintype.card α * Fintype.card α := by
    rw [card_config]
    have hne : 2 * x + 1 ≠ 2 * x + 2 := by omega
    simp [rightPair, hne, pow_two]
  exact hsize.trans hcard

/-- The opposite translation's scalar even support has matrix size one;
this follows directly from its computed full odd support and the actual
size identity, with no index-inversion premise. GNVW convention check,
arXiv:0910.3675v2, lines 1251--1268 and 1325--1329. -/
theorem supportAlgebraMatrixSize_quasiLocalTranslation_one_even (x : ℤ) :
    supportAlgebraMatrixSize (quasiLocalTranslation_propagatesWithin_one α) (2 * x) = 1 := by
  have h := (supportAlgebraMatrixSize_spec
    (quasiLocalTranslation_propagatesWithin_one α)).2.2.2.1 x
  rw [supportAlgebraMatrixSize_quasiLocalTranslation_one_odd] at h
  apply Nat.eq_of_mul_eq_mul_right
    (Nat.mul_pos (Fintype.card_pos (α := α)) (Fintype.card_pos (α := α)))
  simpa only [one_mul] using h

/-- Direct normalization of the source Heisenberg shift: moving
observables left, and states right, has positive-rational index `Fintype.card α`.
Source: GNVW, arXiv:0910.3675v2, dimtransfer shift calculation, lines 1325--1329. -/
theorem gnvwIndex_quasiLocalTranslation_neg_one :
    gnvwIndex (quasiLocalTranslation_propagatesWithin_neg_one α) =
      ⟨(Fintype.card α : ℚ), by exact_mod_cast Fintype.card_pos (α := α)⟩ := by
  apply Subtype.ext
  change (gnvwIndex (quasiLocalTranslation_propagatesWithin_neg_one α) : ℚ) =
    (Fintype.card α : ℚ)
  rw [coe_gnvwIndex_eq_even (quasiLocalTranslation_propagatesWithin_neg_one α) 0,
    supportAlgebraMatrixSize_quasiLocalTranslation_neg_one_even]
  have hd : (Fintype.card α : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := α)
  push_cast
  field_simp [hd]

/-- Direct inverse-orientation normalization: observable translation
right has index `(Fintype.card α)⁻¹`. This is a convention check from its actual finite
supports, without assuming a composition or inversion law; GNVW,
arXiv:0910.3675v2, lines 609--621 and 1325--1329. -/
theorem gnvwIndex_quasiLocalTranslation_one :
    gnvwIndex (quasiLocalTranslation_propagatesWithin_one α) =
      ⟨(Fintype.card α : ℚ)⁻¹, inv_pos.mpr (by exact_mod_cast Fintype.card_pos (α := α))⟩ := by
  apply Subtype.ext
  change (gnvwIndex (quasiLocalTranslation_propagatesWithin_one α) : ℚ) =
    (Fintype.card α : ℚ)⁻¹
  rw [coe_gnvwIndex_eq_even (quasiLocalTranslation_propagatesWithin_one α) 0,
    supportAlgebraMatrixSize_quasiLocalTranslation_one_even]
  simp only [Nat.cast_one, one_div]

end PropagatesWithin
end SpinChain
