/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import Mathlib.Algebra.Order.Positive.Field
import TNLean.QCA.SupportAlgebra.GNVWIndex
import TNLean.QCA.SupportAlgebra.SiteDependentSupportAlgebra

/-!
# The site-dependent positive-rational GNVW index and homogeneous specialization

Using the site-dependent support-algebra matrix sizes \(r(y) > 0\) and both adjacent-generation
identities \(r(2x) r(2x+1) = d(2x) d(2x+1)\) and \(r(2x+1) r(2x+2) = d(2x+1) d(2x+2)\) from
`TNLean.QCA.SupportAlgebra.SiteDependentSupportAlgebra`, this file defines the site-independent
positive rational GNVW index
\[
  \operatorname{ind}(\omega) = \frac{r(2x)}{d(2x)} = \frac{d(2x+1)}{r(2x+1)}
  = \frac{r(2x+2)}{d(2x+2)} \in \mathbb Q_{>0}
\]
for arbitrary site-dependent positive local dimensions \(d \colon \mathbb Z \to \mathbb N\).

We also establish the constant-dimension specialization: for \(d(y) \equiv |\alpha|\), the
site-dependent quasi-local C⋆-algebra is star-isomorphic to `SpinChain.QuasiLocalAlgebra α`, and
the site-dependent GNVW index equals `SpinChain.PropagatesWithin.gnvwIndex`.

## References

* Gross--Nesme--Vogts--Werner, arXiv:0910.3675v2, Section 7.2, equation `dimtransfer`,
  lines 1317--1329.
-/

open scoped BigOperators ComplexOrder Kronecker

namespace SiteDependentChain

/-! ### The site-independent positive rational GNVW index -/

namespace PropagatesWithin

variable {d : ℤ → ℕ} [∀ y, NeZero (d y)]
  {ω : QuasiLocalAlgebra d ≃⋆ₐ[ℂ] QuasiLocalAlgebra d}

/-- A coherent positive matrix-size family \(r \colon \mathbb Z \to \mathbb N\) for the
site-dependent support algebras (GNVW, arXiv:0910.3675v2, lines 1276--1318). -/
noncomputable def supportAlgebraMatrixSize
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) : ℤ → ℕ :=
  Classical.choose (exists_supportAlgebra_matrixSizes_mul hω)

/-- Presentations and both site-dependent product identities satisfied by
`supportAlgebraMatrixSize` (GNVW, arXiv:0910.3675v2, equations `AARReven` and `AARRodd`). -/
theorem supportAlgebraMatrixSize_spec
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) :
    (∀ y, NeZero (supportAlgebraMatrixSize hω y)) ∧
      (∀ x, Nonempty (↥(evenSupportAlgebra hω x) ≃⋆ₐ[ℂ]
        Matrix (Fin (supportAlgebraMatrixSize hω (2 * x)))
          (Fin (supportAlgebraMatrixSize hω (2 * x))) ℂ)) ∧
      (∀ x, Nonempty (↥(oddSupportAlgebra hω x) ≃⋆ₐ[ℂ]
        Matrix (Fin (supportAlgebraMatrixSize hω (2 * x + 1)))
          (Fin (supportAlgebraMatrixSize hω (2 * x + 1))) ℂ)) ∧
      (∀ x, supportAlgebraMatrixSize hω (2 * x) *
        supportAlgebraMatrixSize hω (2 * x + 1) = d (2 * x) * d (2 * x + 1)) ∧
      (∀ x, supportAlgebraMatrixSize hω (2 * x + 1) *
        supportAlgebraMatrixSize hω (2 * x + 2) = d (2 * x + 1) * d (2 * x + 2)) :=
  Classical.choose_spec (exists_supportAlgebra_matrixSizes_mul hω)

instance supportAlgebraMatrixSize_neZero
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (y : ℤ) :
    NeZero (supportAlgebraMatrixSize hω y) :=
  (supportAlgebraMatrixSize_spec hω).1 y

/-- Consecutive even ratios \(r(2x)/d(2x)\) and \(r(2x+2)/d(2x+2)\) are equal
(GNVW, arXiv:0910.3675v2, equation `dimtransfer`, lines 1317--1324). -/
theorem supportAlgebraMatrixSize_ratio_even_add_one
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) :
    (supportAlgebraMatrixSize hω (2 * (x + 1)) : ℚ) / (d (2 * (x + 1)) : ℚ) =
      (supportAlgebraMatrixSize hω (2 * x) : ℚ) / (d (2 * x) : ℚ) := by
  have hE := (supportAlgebraMatrixSize_spec hω).2.2.2.1 x
  have hO := (supportAlgebraMatrixSize_spec hω).2.2.2.2 x
  have h1 : (supportAlgebraMatrixSize hω (2 * x) : ℚ) / (d (2 * x) : ℚ) =
      (d (2 * x + 1) : ℚ) / (supportAlgebraMatrixSize hω (2 * x + 1) : ℚ) := by
    rw [div_eq_div_iff (by exact_mod_cast NeZero.ne (d (2 * x)))
      (by exact_mod_cast NeZero.ne (supportAlgebraMatrixSize hω (2 * x + 1)))]
    have hE' : supportAlgebraMatrixSize hω (2 * x) * supportAlgebraMatrixSize hω (2 * x + 1) =
        d (2 * x + 1) * d (2 * x) := by rw [hE, Nat.mul_comm]
    exact_mod_cast hE'
  have h2 : (d (2 * x + 1) : ℚ) / (supportAlgebraMatrixSize hω (2 * x + 1) : ℚ) =
      (supportAlgebraMatrixSize hω (2 * x + 2) : ℚ) / (d (2 * x + 2) : ℚ) := by
    rw [div_eq_div_iff (by exact_mod_cast NeZero.ne (supportAlgebraMatrixSize hω (2 * x + 1)))
      (by exact_mod_cast NeZero.ne (d (2 * x + 2)))]
    have hO' : d (2 * x + 1) * d (2 * x + 2) =
        supportAlgebraMatrixSize hω (2 * x + 2) * supportAlgebraMatrixSize hω (2 * x + 1) := by
      rw [Nat.mul_comm (supportAlgebraMatrixSize hω (2 * x + 2)), hO]
    exact_mod_cast hO'
  have hstep := (h1.trans h2).symm
  simpa only [show 2 * (x + 1) = 2 * x + 2 by ring] using hstep

/-- The site-dependent GNVW index in the multiplicative group of positive rationals
\(\mathbb Q_{>0}\) (GNVW, arXiv:0910.3675v2, equation `dimtransfer`, lines 1317--1329). -/
noncomputable def gnvwIndex (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) :
    {q : ℚ // 0 < q} :=
  ⟨(supportAlgebraMatrixSize hω 0 : ℚ) / (d 0 : ℚ),
    div_pos (by exact_mod_cast NeZero.pos (supportAlgebraMatrixSize hω 0))
      (by exact_mod_cast NeZero.pos (d 0))⟩

/-- At every cut \(x \in \mathbb Z\), the site-dependent GNVW index equals \(r(2x)/d(2x)\)
(GNVW, arXiv:0910.3675v2, equation `dimtransfer`, lines 1317--1324). -/
theorem coe_gnvwIndex_eq_even
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) :
    (gnvwIndex hω : ℚ) =
      (supportAlgebraMatrixSize hω (2 * x) : ℚ) / (d (2 * x) : ℚ) := by
  change (supportAlgebraMatrixSize hω 0 : ℚ) / (d 0 : ℚ) = _
  symm
  induction x using Int.induction_on with
  | zero => simp only [mul_zero]
  | succ i hi => rw [supportAlgebraMatrixSize_ratio_even_add_one, hi]
  | pred i hi =>
    have hstep := supportAlgebraMatrixSize_ratio_even_add_one hω (-(i : ℤ) - 1)
    rw [show -(i : ℤ) - 1 + 1 = -(i : ℤ) by ring] at hstep
    exact hstep.symm.trans hi

/-- Cut-independence of the site-dependent GNVW ratio \(r(2x)/d(2x) = r(2y)/d(2y)\)
(GNVW, arXiv:0910.3675v2, equation `dimtransfer`, lines 1317--1324). -/
theorem gnvwIndex_ratio_eq
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x y : ℤ) :
    (supportAlgebraMatrixSize hω (2 * x) : ℚ) / (d (2 * x) : ℚ) =
      (supportAlgebraMatrixSize hω (2 * y) : ℚ) / (d (2 * y) : ℚ) :=
  (coe_gnvwIndex_eq_even hω x).symm.trans (coe_gnvwIndex_eq_even hω y)

/-- Reciprocal odd-cut formula \(\operatorname{ind}(\omega) = d(2x+1) / r(2x+1)\)
(GNVW, arXiv:0910.3675v2, equation `dimtransfer`, lines 1317--1324). -/
theorem coe_gnvwIndex_eq_odd
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) :
    (gnvwIndex hω : ℚ) =
      (d (2 * x + 1) : ℚ) / (supportAlgebraMatrixSize hω (2 * x + 1) : ℚ) := by
  rw [coe_gnvwIndex_eq_even hω x,
    div_eq_div_iff (by exact_mod_cast NeZero.ne (d (2 * x)))
      (by exact_mod_cast NeZero.ne (supportAlgebraMatrixSize hω (2 * x + 1)))]
  have hE : supportAlgebraMatrixSize hω (2 * x) * supportAlgebraMatrixSize hω (2 * x + 1) =
      d (2 * x + 1) * d (2 * x) := by
    rw [(supportAlgebraMatrixSize_spec hω).2.2.2.1 x, Nat.mul_comm]
  exact_mod_cast hE

/-- Next-cut formula \(\operatorname{ind}(\omega) = r(2x+2) / d(2x+2)\)
(GNVW, arXiv:0910.3675v2, equation `dimtransfer`, lines 1317--1324). -/
theorem coe_gnvwIndex_eq_next_even
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) :
    (gnvwIndex hω : ℚ) =
      (supportAlgebraMatrixSize hω (2 * x + 2) : ℚ) / (d (2 * x + 2) : ℚ) := by
  simpa only [show 2 * (x + 1) = 2 * x + 2 by ring] using coe_gnvwIndex_eq_even hω (x + 1)

/-- Matrix-size uniqueness for an explicit presentation of \(\mathcal R_{2x}\). -/
theorem supportAlgebraMatrixSize_even_eq_of_equiv
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) {s : ℕ}
    (e : ↥(evenSupportAlgebra hω x) ≃⋆ₐ[ℂ] Matrix (Fin s) (Fin s) ℂ) :
    supportAlgebraMatrixSize hω (2 * x) = s := by
  obtain ⟨eChosen⟩ := (supportAlgebraMatrixSize_spec hω).2.1 x
  exact Matrix.matrixAlgEquiv_fin_eq (eChosen.symm.trans e).toAlgEquiv

/-- Matrix-size uniqueness for an explicit presentation of \(\mathcal R_{2x+1}\). -/
theorem supportAlgebraMatrixSize_odd_eq_of_equiv
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) {s : ℕ}
    (e : ↥(oddSupportAlgebra hω x) ≃⋆ₐ[ℂ] Matrix (Fin s) (Fin s) ℂ) :
    supportAlgebraMatrixSize hω (2 * x + 1) = s := by
  obtain ⟨eChosen⟩ := (supportAlgebraMatrixSize_spec hω).2.2.1 x
  exact Matrix.matrixAlgEquiv_fin_eq (eChosen.symm.trans e).toAlgEquiv

/-- Any explicit full-matrix presentation of \(\mathcal R_{2x}\) computes the site-dependent
GNVW index (GNVW, arXiv:0910.3675v2, lines 1278--1324). -/
theorem coe_gnvwIndex_eq_of_evenSupportAlgebra_equiv
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) {s : ℕ}
    (e : ↥(evenSupportAlgebra hω x) ≃⋆ₐ[ℂ] Matrix (Fin s) (Fin s) ℂ) :
    (gnvwIndex hω : ℚ) = (s : ℚ) / (d (2 * x) : ℚ) := by
  rw [coe_gnvwIndex_eq_even hω x, supportAlgebraMatrixSize_even_eq_of_equiv hω x e]

/-- Any explicit full-matrix presentation of \(\mathcal R_{2x+1}\) computes the site-dependent
GNVW index (GNVW, arXiv:0910.3675v2, lines 1278--1324). -/
theorem coe_gnvwIndex_eq_of_oddSupportAlgebra_equiv
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) {s : ℕ}
    (e : ↥(oddSupportAlgebra hω x) ≃⋆ₐ[ℂ] Matrix (Fin s) (Fin s) ℂ) :
    (gnvwIndex hω : ℚ) = (d (2 * x + 1) : ℚ) / (s : ℚ) := by
  rw [coe_gnvwIndex_eq_odd hω x, supportAlgebraMatrixSize_odd_eq_of_equiv hω x e]

end PropagatesWithin

/-! ### Constant-dimension specialization recovering the homogeneous GNVW index -/

section HomogeneousSpecialization

attribute [local instance] CStarMatrix.instNorm CStarMatrix.instNormedAddCommGroup
  CStarMatrix.instNormedRing CStarMatrix.instCStarRing

variable (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α]

/-- Canonical star-algebra isomorphism identifying the homogeneous quasi-local algebra
`SpinChain.QuasiLocalAlgebra α` with the constant-dimension specialization
`SiteDependentChain.QuasiLocalAlgebra (fun _ ↦ Fintype.card α)`. -/
noncomputable def homogQuasiLocalEquiv :
    SpinChain.QuasiLocalAlgebra α ≃⋆ₐ[ℂ] QuasiLocalAlgebra (fun _ ↦ Fintype.card α) :=
  SpinSystem.relabelQuasiLocalEquiv (fun _ : ℤ ↦ Fintype.equivFin α)

/-- `homogQuasiLocalEquiv` intertwines finite-region embeddings. -/
theorem homogQuasiLocalEquiv_quasiLocalObservable (Λ : Finset ℤ) (A : SpinChain.LocalAlgebra α Λ) :
    homogQuasiLocalEquiv α (SpinChain.quasiLocalObservable α Λ A) =
      quasiLocalObservable (fun _ ↦ Fintype.card α) Λ
        (SpinSystem.relabelLocalEquiv (fun _ : ℤ ↦ Fintype.equivFin α) Λ A) :=
  SpinSystem.relabelQuasiLocalEquiv_quasiLocalObservable (fun _ : ℤ ↦ Fintype.equivFin α) Λ A

/-- `homogQuasiLocalEquiv` maps each finite-region subalgebra onto the corresponding
constant-dimension finite-region subalgebra. -/
theorem homogQuasiLocalEquiv_range (Λ : Finset ℤ) :
    ((SpinChain.quasiLocalObservable α Λ).range).map (homogQuasiLocalEquiv α).toStarAlgHom =
      (quasiLocalObservable (fun _ ↦ Fintype.card α) Λ).range :=
  SpinSystem.relabelQuasiLocalEquiv_range (fun _ : ℤ ↦ Fintype.equivFin α) Λ

variable {α}

/-- Conjugating a homogeneous finite-propagation automorphism along `homogQuasiLocalEquiv`
preserves its propagation neighbourhood. -/
theorem propagatesWithin_homogConjugate
    {ω : SpinChain.QuasiLocalAlgebra α ≃⋆ₐ[ℂ] SpinChain.QuasiLocalAlgebra α} {𝓝 : Finset ℤ}
    (hω : SpinChain.PropagatesWithin ω 𝓝) :
    PropagatesWithin
      ((homogQuasiLocalEquiv α).symm.trans (ω.trans (homogQuasiLocalEquiv α))) 𝓝 := by
  rintro Λ _ ⟨A, rfl⟩
  let eL := SpinSystem.relabelLocalEquiv (fun _ : ℤ ↦ Fintype.equivFin α)
  have h1 : (homogQuasiLocalEquiv α).symm
      (quasiLocalObservable (fun _ ↦ Fintype.card α) Λ A) =
      SpinChain.quasiLocalObservable α Λ ((eL Λ).symm A) :=
    (homogQuasiLocalEquiv α).injective <| by
      change homogQuasiLocalEquiv α ((homogQuasiLocalEquiv α).symm
          (quasiLocalObservable (fun _ ↦ Fintype.card α) Λ A)) =
        homogQuasiLocalEquiv α (SpinChain.quasiLocalObservable α Λ ((eL Λ).symm A))
      rw [StarAlgEquiv.apply_symm_apply, homogQuasiLocalEquiv_quasiLocalObservable,
        StarAlgEquiv.apply_symm_apply]
  obtain ⟨B, hB⟩ := hω Λ _ ⟨(eL Λ).symm A, rfl⟩
  refine ⟨eL _ B, ?_⟩
  change quasiLocalObservable _ _ (eL _ B) =
    homogQuasiLocalEquiv α (ω ((homogQuasiLocalEquiv α).symm (quasiLocalObservable _ Λ A)))
  rw [h1, ← hB, homogQuasiLocalEquiv_quasiLocalObservable]

/-- Constant-dimension specialization: the site-dependent GNVW index at constant dimension
\(d(y) \equiv |\alpha|\) equals the homogeneous `SpinChain` GNVW index
(GNVW, arXiv:0910.3675v2, equation `dimtransfer`, lines 1317--1329). -/
theorem gnvwIndex_homogConjugate_eq
    {ω : SpinChain.QuasiLocalAlgebra α ≃⋆ₐ[ℂ] SpinChain.QuasiLocalAlgebra α}
    (hω : SpinChain.PropagatesWithin ω (Finset.Icc (-1) 1)) :
    PropagatesWithin.gnvwIndex (propagatesWithin_homogConjugate hω) =
      SpinChain.PropagatesWithin.gnvwIndex hω := by
  let hω' := propagatesWithin_homogConjugate hω
  let e := fun _ : ℤ ↦ Fintype.equivFin α
  let eL := SpinSystem.relabelConfigEquiv e (SpinChain.leftPair 0)
  let eR := SpinSystem.relabelConfigEquiv e (SpinChain.rightPair 0)
  have hImg : PropagatesWithin.evenPairLocalImage hω' 0 =
      (SpinChain.PropagatesWithin.evenPairLocalImage hω 0).map
        (Matrix.matrixReindexStarAlgEquiv (eL.prodCongr eR)).toStarAlgHom := by
    let hLP := SpinChain.disjoint_leftPair_rightPair 0
    have hcomp (B : SpinChain.LocalAlgebra α (SpinChain.leftPair 0 ∪ SpinChain.rightPair 0)) :
        SpinSystem.bipartiteLocalAlgebraEquiv hLP (SpinSystem.relabelLocalEquiv e _ B) =
          Matrix.matrixReindexStarAlgEquiv (eL.prodCongr eR)
            (SpinChain.bipartiteLocalAlgebraEquiv hLP B) := by
      ext ⟨p, q⟩ ⟨p', q'⟩
      have hcfg (u : Config (fun _ ↦ Fintype.card α) (SpinChain.leftPair 0))
          (v : Config (fun _ ↦ Fintype.card α) (SpinChain.rightPair 0)) :
          (SpinSystem.relabelConfigEquiv e _).symm ((ManyBody.regionUnionEquiv hLP).symm (u, v)) =
            (ManyBody.regionUnionEquiv hLP).symm (eL.symm u, eR.symm v) := by
        funext i
        by_cases hi : i.val ∈ SpinChain.leftPair 0 <;>
          simp [SpinSystem.relabelConfigEquiv, ManyBody.regionUnionEquiv, eL, eR, hi]
      change CStarMatrix.ofMatrix.symm B
          ((SpinSystem.relabelConfigEquiv e _).symm ((ManyBody.regionUnionEquiv hLP).symm (p, q)))
          ((SpinSystem.relabelConfigEquiv e _).symm
            ((ManyBody.regionUnionEquiv hLP).symm (p', q'))) =
        CStarMatrix.ofMatrix.symm B
          ((ManyBody.regionUnionEquiv hLP).symm (eL.symm p, eR.symm q))
          ((ManyBody.regionUnionEquiv hLP).symm (eL.symm p', eR.symm q'))
      rw [hcfg p q, hcfg p' q']
    have hloc (A : SpinChain.LocalAlgebra α (SpinChain.evenPair 0)) :
        hω'.localRestrictionTo (SpinChain.regionSumset_evenPair 0)
            (SpinSystem.relabelLocalEquiv e (SpinChain.evenPair 0) A) =
          SpinSystem.relabelLocalEquiv e _ (SpinChain.regionSumset_evenPair 0 ▸
            hω.localRestriction (SpinChain.evenPair 0) A) := by
      apply SpinSystem.quasiLocalObservable_injective (fun _ : ℤ ↦ Fin (Fintype.card α))
      rw [hω'.quasiLocalObservable_localRestrictionTo,
        ← homogQuasiLocalEquiv_quasiLocalObservable,
        ← homogQuasiLocalEquiv_quasiLocalObservable]
      rw [StarAlgEquiv.trans_apply, StarAlgEquiv.trans_apply, StarAlgEquiv.symm_apply_apply]
      exact congrArg (homogQuasiLocalEquiv α)
        (SpinChain.PropagatesWithin.quasiLocalObservable_transport_localRestriction hω
          (SpinChain.regionSumset_evenPair 0) A).symm
    ext X
    simp only [PropagatesWithin.evenPairLocalImage, SpinChain.PropagatesWithin.evenPairLocalImage,
      SpinChain.PropagatesWithin.bipartiteLocalRestrictionRange,
      SpinChain.StarSubalgebra.bipartiteReindex, StarSubalgebra.mem_map]
    constructor
    · rintro ⟨_, ⟨A, rfl⟩, rfl⟩
      refine ⟨_, ⟨SpinChain.regionSumset_evenPair 0 ▸
          hω.localRestriction (SpinChain.evenPair 0) ((SpinSystem.relabelLocalEquiv e _).symm A),
        (SpinChain.PropagatesWithin.mem_transport_localRestrictionRange_iff hω
          (SpinChain.regionSumset_evenPair 0) _).mpr ⟨_, rfl⟩, rfl⟩, ?_⟩
      change Matrix.matrixReindexStarAlgEquiv (eL.prodCongr eR)
          (SpinChain.bipartiteLocalAlgebraEquiv hLP _) =
        SpinSystem.bipartiteLocalAlgebraEquiv hLP (hω'.localRestrictionTo _ A)
      rw [← hcomp, ← hloc, StarAlgEquiv.apply_symm_apply]
    · rintro ⟨_, ⟨B, hB, rfl⟩, rfl⟩
      obtain ⟨A₀, rfl⟩ := (SpinChain.PropagatesWithin.mem_transport_localRestrictionRange_iff hω
        (SpinChain.regionSumset_evenPair 0) B).mp hB
      refine ⟨hω'.localRestrictionTo (SpinChain.regionSumset_evenPair 0)
          (SpinSystem.relabelLocalEquiv e _ A₀), ⟨_, rfl⟩, ?_⟩
      change SpinSystem.bipartiteLocalAlgebraEquiv hLP
          (hω'.localRestrictionTo _ (SpinSystem.relabelLocalEquiv e _ A₀)) = _
      rw [hloc, hcomp]; rfl
  have hSupp : PropagatesWithin.evenSupportAlgebra hω' 0 =
      (SpinChain.PropagatesWithin.evenSupportAlgebra hω 0).map
        (Matrix.matrixReindexStarAlgEquiv eL).toStarAlgHom := by
    rw [PropagatesWithin.evenSupportAlgebra, hImg,
      Matrix.leftSupportAlgebra_map_matrixReindexStarAlgEquiv]
    rfl
  obtain ⟨eSpin⟩ := (SpinChain.PropagatesWithin.supportAlgebraMatrixSize_spec hω).2.1 0
  let eMap := (SpinChain.PropagatesWithin.evenSupportAlgebra hω 0).equivMapOfInjective
    (Matrix.matrixReindexStarAlgEquiv eL).toStarAlgHom
    (Matrix.matrixReindexStarAlgEquiv eL).injective
  let eSite : ↥(PropagatesWithin.evenSupportAlgebra hω' 0) ≃⋆ₐ[ℂ]
      Matrix (Fin (SpinChain.PropagatesWithin.supportAlgebraMatrixSize hω 0))
        (Fin (SpinChain.PropagatesWithin.supportAlgebraMatrixSize hω 0)) ℂ := by
    rw [hSupp]; exact eMap.symm.trans eSpin
  apply Subtype.ext
  change (PropagatesWithin.gnvwIndex hω' : ℚ) = (SpinChain.PropagatesWithin.gnvwIndex hω : ℚ)
  rw [PropagatesWithin.coe_gnvwIndex_eq_of_evenSupportAlgebra_equiv hω' 0 eSite]
  rfl

end HomogeneousSpecialization

end SiteDependentChain
