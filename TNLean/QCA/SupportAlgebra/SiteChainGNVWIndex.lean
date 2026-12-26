/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.QCA.SupportAlgebra.SiteChainSupportAlgebra
import QICLean.Algebra.Kronecker.SupportAlgebraCommutant
import QICLean.Algebra.MatrixAlgebra.SkolemNoether

/-!
# The positive-rational GNVW index for general one-dimensional spin systems

Using the support-algebra matrix sizes \(r(y) > 0\) and both adjacent-generation identities
\(r(2x) r(2x+1) = |X(2x)| |X(2x+1)|\) and \(r(2x+1) r(2x+2) = |X(2x+1)| |X(2x+2)|\) from
`TNLean.QCA.SupportAlgebra.SiteChainSupportAlgebra`, this file defines the unified site-independent
positive rational GNVW index
\[
  \operatorname{ind}(\omega) = \frac{r(2x)}{|X(2x)|} = \frac{|X(2x+1)|}{r(2x+1)}
  = \frac{r(2x+2)}{|X(2x+2)|} \in \mathbb Q_{>0}
\]
for arbitrary nonempty finite site alphabets `X : ℤ → Type*`, simultaneously covering both
homogeneous `SpinChain` (`X _ = α`) and site-dependent `SiteDependentChain` (`X y = Fin (d y)`).

## References

* Gross--Nesme--Vogts--Werner, arXiv:0910.3675v2, Section 7.2, equation `dimtransfer`,
  lines 1317--1329.
-/

@[expose] public section

open scoped BigOperators ComplexOrder Kronecker

namespace SpinSystem

namespace PropagatesWithin

variable {X : ℤ → Type*} [∀ y, Fintype (X y)] [∀ y, DecidableEq (X y)] [∀ y, Nonempty (X y)]
  {ω : QuasiLocalAlgebra X ≃⋆ₐ[ℂ] QuasiLocalAlgebra X}

/-- A coherent positive matrix-size family \(r \colon \mathbb Z \to \mathbb N\) for the
support algebras (GNVW, arXiv:0910.3675v2, lines 1276--1318). -/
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
      (∀ x, supportAlgebraMatrixSize hω (2 * x) * supportAlgebraMatrixSize hω (2 * x + 1) =
        Fintype.card (X (2 * x)) * Fintype.card (X (2 * x + 1))) ∧
      (∀ x, supportAlgebraMatrixSize hω (2 * x + 1) * supportAlgebraMatrixSize hω (2 * x + 2) =
        Fintype.card (X (2 * x + 1)) * Fintype.card (X (2 * x + 2))) :=
  Classical.choose_spec (exists_supportAlgebra_matrixSizes_mul hω)

/-- Single global positivity instance for support-algebra matrix sizes. -/
instance supportAlgebraMatrixSize_neZero
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (y : ℤ) :
    NeZero (supportAlgebraMatrixSize hω y) :=
  (supportAlgebraMatrixSize_spec hω).1 y

/-- Consecutive even ratios \(r(2x)/|X(2x)|\) and \(r(2x+2)/|X(2x+2)|\) are equal
(GNVW, arXiv:0910.3675v2, equation `dimtransfer`, lines 1317--1324). -/
theorem supportAlgebraMatrixSize_ratio_even_add_one
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) :
    (supportAlgebraMatrixSize hω (2 * (x + 1)) : ℚ) / (Fintype.card (X (2 * (x + 1))) : ℚ) =
      (supportAlgebraMatrixSize hω (2 * x) : ℚ) / (Fintype.card (X (2 * x)) : ℚ) := by
  have hE := (supportAlgebraMatrixSize_spec hω).2.2.2.1 x
  have hO := (supportAlgebraMatrixSize_spec hω).2.2.2.2 x
  have h1 : (supportAlgebraMatrixSize hω (2 * x) : ℚ) / (Fintype.card (X (2 * x)) : ℚ) =
      (Fintype.card (X (2 * x + 1)) : ℚ) / (supportAlgebraMatrixSize hω (2 * x + 1) : ℚ) := by
    rw [div_eq_div_iff (by exact_mod_cast Fintype.card_ne_zero (α := X (2 * x)))
      (by exact_mod_cast NeZero.ne (supportAlgebraMatrixSize hω (2 * x + 1)))]
    have hE' : supportAlgebraMatrixSize hω (2 * x) * supportAlgebraMatrixSize hω (2 * x + 1) =
        Fintype.card (X (2 * x + 1)) * Fintype.card (X (2 * x)) := by rw [hE, Nat.mul_comm]
    exact_mod_cast hE'
  have h2 : (Fintype.card (X (2 * x + 1)) : ℚ) / (supportAlgebraMatrixSize hω (2 * x + 1) : ℚ) =
      (supportAlgebraMatrixSize hω (2 * x + 2) : ℚ) / (Fintype.card (X (2 * x + 2)) : ℚ) := by
    rw [div_eq_div_iff (by exact_mod_cast NeZero.ne (supportAlgebraMatrixSize hω (2 * x + 1)))
      (by exact_mod_cast Fintype.card_ne_zero (α := X (2 * x + 2)))]
    have hO' : Fintype.card (X (2 * x + 1)) * Fintype.card (X (2 * x + 2)) =
        supportAlgebraMatrixSize hω (2 * x + 2) * supportAlgebraMatrixSize hω (2 * x + 1) := by
      rw [Nat.mul_comm (supportAlgebraMatrixSize hω (2 * x + 2)), hO]
    exact_mod_cast hO'
  have hstep := (h1.trans h2).symm
  simpa only [show 2 * (x + 1) = 2 * x + 2 by ring] using hstep

/-- The GNVW index in the multiplicative group of positive rationals \(\mathbb Q_{>0}\)
(GNVW, arXiv:0910.3675v2, equation `dimtransfer`, lines 1317--1329). -/
noncomputable def gnvwIndex (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) :
    {q : ℚ // 0 < q} :=
  ⟨(supportAlgebraMatrixSize hω 0 : ℚ) / (Fintype.card (X 0) : ℚ),
    div_pos (by exact_mod_cast NeZero.pos (supportAlgebraMatrixSize hω 0))
      (by exact_mod_cast Fintype.card_pos (α := X 0))⟩

/-- At every cut \(x \in \mathbb Z\), the GNVW index equals \(r(2x)/|X(2x)|\)
(GNVW, arXiv:0910.3675v2, equation `dimtransfer`, lines 1317--1324). -/
theorem coe_gnvwIndex_eq_even
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) :
    (gnvwIndex hω : ℚ) =
      (supportAlgebraMatrixSize hω (2 * x) : ℚ) / (Fintype.card (X (2 * x)) : ℚ) := by
  change (supportAlgebraMatrixSize hω 0 : ℚ) / (Fintype.card (X 0) : ℚ) = _
  symm
  induction x using Int.induction_on with
  | zero => simp only [mul_zero]
  | succ i hi => rw [supportAlgebraMatrixSize_ratio_even_add_one, hi]
  | pred i hi =>
    have hstep := supportAlgebraMatrixSize_ratio_even_add_one hω (-(i : ℤ) - 1)
    rw [show -(i : ℤ) - 1 + 1 = -(i : ℤ) by ring] at hstep
    exact hstep.symm.trans hi

/-- Cut-independence of the GNVW ratio \(r(2x)/|X(2x)| = r(2y)/|X(2y)|\)
(GNVW, arXiv:0910.3675v2, equation `dimtransfer`, lines 1317--1324). -/
theorem gnvwIndex_ratio_eq
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x y : ℤ) :
    (supportAlgebraMatrixSize hω (2 * x) : ℚ) / (Fintype.card (X (2 * x)) : ℚ) =
      (supportAlgebraMatrixSize hω (2 * y) : ℚ) / (Fintype.card (X (2 * y)) : ℚ) :=
  (coe_gnvwIndex_eq_even hω x).symm.trans (coe_gnvwIndex_eq_even hω y)

/-- Reciprocal odd-cut formula \(\operatorname{ind}(\omega) = |X(2x+1)| / r(2x+1)\)
(GNVW, arXiv:0910.3675v2, equation `dimtransfer`, lines 1317--1324). -/
theorem coe_gnvwIndex_eq_odd
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) :
    (gnvwIndex hω : ℚ) =
      (Fintype.card (X (2 * x + 1)) : ℚ) / (supportAlgebraMatrixSize hω (2 * x + 1) : ℚ) := by
  rw [coe_gnvwIndex_eq_even hω x,
    div_eq_div_iff (by exact_mod_cast Fintype.card_ne_zero (α := X (2 * x)))
      (by exact_mod_cast NeZero.ne (supportAlgebraMatrixSize hω (2 * x + 1)))]
  have hE : supportAlgebraMatrixSize hω (2 * x) * supportAlgebraMatrixSize hω (2 * x + 1) =
      Fintype.card (X (2 * x + 1)) * Fintype.card (X (2 * x)) := by
    rw [(supportAlgebraMatrixSize_spec hω).2.2.2.1 x, Nat.mul_comm]
  exact_mod_cast hE

/-- Next-cut formula \(\operatorname{ind}(\omega) = r(2x+2) / |X(2x+2)|\)
(GNVW, arXiv:0910.3675v2, equation `dimtransfer`, lines 1317--1324). -/
theorem coe_gnvwIndex_eq_next_even
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) :
    (gnvwIndex hω : ℚ) =
      (supportAlgebraMatrixSize hω (2 * x + 2) : ℚ) / (Fintype.card (X (2 * x + 2)) : ℚ) := by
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

/-- Any explicit full-matrix presentation of \(\mathcal R_{2x}\) computes the GNVW index
(GNVW, arXiv:0910.3675v2, lines 1278--1324). -/
theorem coe_gnvwIndex_eq_of_evenSupportAlgebra_equiv
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) {s : ℕ}
    (e : ↥(evenSupportAlgebra hω x) ≃⋆ₐ[ℂ] Matrix (Fin s) (Fin s) ℂ) :
    (gnvwIndex hω : ℚ) = (s : ℚ) / (Fintype.card (X (2 * x)) : ℚ) := by
  rw [coe_gnvwIndex_eq_even hω x, supportAlgebraMatrixSize_even_eq_of_equiv hω x e]

/-- Any explicit full-matrix presentation of \(\mathcal R_{2x+1}\) computes the GNVW index
(GNVW, arXiv:0910.3675v2, lines 1278--1324). -/
theorem coe_gnvwIndex_eq_of_oddSupportAlgebra_equiv
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) {s : ℕ}
    (e : ↥(oddSupportAlgebra hω x) ≃⋆ₐ[ℂ] Matrix (Fin s) (Fin s) ℂ) :
    (gnvwIndex hω : ℚ) = (Fintype.card (X (2 * x + 1)) : ℚ) / (s : ℚ) := by
  rw [coe_gnvwIndex_eq_odd hω x, supportAlgebraMatrixSize_odd_eq_of_equiv hω x e]

/-- On a constant-alphabet chain, consecutive even cuts have identical matrix size. -/
theorem supportAlgebraMatrixSize_even_add_one {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {ω : SpinChain.QuasiLocalAlgebra α ≃⋆ₐ[ℂ] SpinChain.QuasiLocalAlgebra α}
    (hω : SpinChain.PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) :
    supportAlgebraMatrixSize hω (2 * (x + 1)) = supportAlgebraMatrixSize hω (2 * x) := by
  have h := supportAlgebraMatrixSize_ratio_even_add_one hω x
  have hcard : (Fintype.card α : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := α)
  have hq : (supportAlgebraMatrixSize hω (2 * (x + 1)) : ℚ) =
      (supportAlgebraMatrixSize hω (2 * x) : ℚ) := by
    exact (div_left_inj₀ hcard).mp h
  exact_mod_cast hq

/-- On a constant-alphabet chain, the even support matrix size is independent of the cut. -/
theorem supportAlgebraMatrixSize_even_eq_zero {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {ω : SpinChain.QuasiLocalAlgebra α ≃⋆ₐ[ℂ] SpinChain.QuasiLocalAlgebra α}
    (hω : SpinChain.PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) :
    supportAlgebraMatrixSize hω (2 * x) = supportAlgebraMatrixSize hω 0 := by
  have h := gnvwIndex_ratio_eq hω x 0
  have hcard : (Fintype.card α : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := α)
  have hq : (supportAlgebraMatrixSize hω (2 * x) : ℚ) = (supportAlgebraMatrixSize hω 0 : ℚ) := by
    simpa only [mul_zero] using (div_left_inj₀ hcard).mp h
  exact_mod_cast hq

/-- Invariance of the GNVW index under sitewise alphabet relabeling. -/
theorem gnvwIndex_relabelConjugate_eq {Y : ℤ → Type*} [∀ y, Fintype (Y y)]
    [∀ y, DecidableEq (Y y)] [∀ y, Nonempty (Y y)] (e : ∀ y, X y ≃ Y y)
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1))
    (hω' : PropagatesWithin
      ((relabelQuasiLocalEquiv e).symm.trans (ω.trans (relabelQuasiLocalEquiv e)))
      (Finset.Icc (-1) 1)) :
    gnvwIndex hω' = gnvwIndex hω := by
  let eL := relabelConfigEquiv e (SpinChain.leftPair 0)
  let eR := relabelConfigEquiv e (SpinChain.rightPair 0)
  have hImg : evenPairLocalImage hω' 0 =
      (evenPairLocalImage hω 0).map
        (Matrix.reindexStarAlgEquiv ℂ ℂ (eL.prodCongr eR)).toStarAlgHom := by
    let hLP := SpinChain.disjoint_leftPair_rightPair 0
    have hcomp (B : LocalAlgebra X (SpinChain.leftPair 0 ∪ SpinChain.rightPair 0)) :
        bipartiteLocalAlgebraEquiv hLP (relabelLocalEquiv e _ B) =
          Matrix.reindexStarAlgEquiv ℂ ℂ (eL.prodCongr eR)
            (bipartiteLocalAlgebraEquiv hLP B) := by
      ext ⟨p, q⟩ ⟨p', q'⟩
      have hcfg (u : ManyBody.RegionConfig Y (SpinChain.leftPair 0))
          (v : ManyBody.RegionConfig Y (SpinChain.rightPair 0)) :
          (relabelConfigEquiv e _).symm ((ManyBody.regionUnionEquiv hLP).symm (u, v)) =
            (ManyBody.regionUnionEquiv hLP).symm (eL.symm u, eR.symm v) := by
        funext i
        by_cases hi : i.val ∈ SpinChain.leftPair 0 <;>
          simp [relabelConfigEquiv, ManyBody.regionUnionEquiv, eL, eR, hi]
      change CStarMatrix.ofMatrix.symm B
          ((relabelConfigEquiv e _).symm ((ManyBody.regionUnionEquiv hLP).symm (p, q)))
          ((relabelConfigEquiv e _).symm ((ManyBody.regionUnionEquiv hLP).symm (p', q'))) =
        CStarMatrix.ofMatrix.symm B
          ((ManyBody.regionUnionEquiv hLP).symm (eL.symm p, eR.symm q))
          ((ManyBody.regionUnionEquiv hLP).symm (eL.symm p', eR.symm q'))
      rw [hcfg p q, hcfg p' q']
    have hloc (A : LocalAlgebra X (SpinChain.evenPair 0)) :
        hω'.localRestrictionTo (SpinChain.regionSumset_evenPair 0)
            (relabelLocalEquiv e (SpinChain.evenPair 0) A) =
          relabelLocalEquiv e _ (hω.localRestrictionTo (SpinChain.regionSumset_evenPair 0) A) := by
      apply quasiLocalObservable_injective Y
      rw [hω'.quasiLocalObservable_localRestrictionTo,
        ← relabelQuasiLocalEquiv_quasiLocalObservable,
        ← relabelQuasiLocalEquiv_quasiLocalObservable,
        StarAlgEquiv.trans_apply, StarAlgEquiv.trans_apply, StarAlgEquiv.symm_apply_apply,
        hω.quasiLocalObservable_localRestrictionTo]
    ext M
    simp only [evenPairLocalImage, bipartiteLocalRestrictionRange, StarSubalgebra.mem_map]
    constructor
    · rintro ⟨_, ⟨A, rfl⟩, rfl⟩
      refine ⟨_, ⟨_, ⟨(relabelLocalEquiv e _).symm A, rfl⟩, rfl⟩, ?_⟩
      change Matrix.reindexStarAlgEquiv ℂ ℂ (eL.prodCongr eR)
          (bipartiteLocalAlgebraEquiv hLP
            (hω.localRestrictionTo (SpinChain.regionSumset_evenPair 0)
              ((relabelLocalEquiv e (SpinChain.evenPair 0)).symm A))) =
        bipartiteLocalAlgebraEquiv hLP
          (hω'.localRestrictionTo (SpinChain.regionSumset_evenPair 0) A)
      rw [← hcomp, ← hloc, StarAlgEquiv.apply_symm_apply]
    · rintro ⟨_, ⟨_, ⟨A₀, rfl⟩, rfl⟩, rfl⟩
      refine ⟨hω'.localRestrictionTo (SpinChain.regionSumset_evenPair 0)
          (relabelLocalEquiv e _ A₀), ⟨_, rfl⟩, ?_⟩
      change bipartiteLocalAlgebraEquiv hLP
          (hω'.localRestrictionTo (SpinChain.regionSumset_evenPair 0)
            (relabelLocalEquiv e _ A₀)) = _
      rw [hloc, hcomp]; rfl
  have hSupp : evenSupportAlgebra hω' 0 =
      (evenSupportAlgebra hω 0).map (Matrix.reindexStarAlgEquiv ℂ ℂ eL).toStarAlgHom := by
    rw [evenSupportAlgebra, hImg, Matrix.leftSupportAlgebra_map_matrixReindexStarAlgEquiv]; rfl
  obtain ⟨eSpin⟩ := (supportAlgebraMatrixSize_spec hω).2.1 0
  let eMap := (evenSupportAlgebra hω 0).equivMapOfInjective
    (Matrix.reindexStarAlgEquiv ℂ ℂ eL).toStarAlgHom
    (Matrix.reindexStarAlgEquiv ℂ ℂ eL).injective
  let eSite : ↥(evenSupportAlgebra hω' 0) ≃⋆ₐ[ℂ]
      Matrix (Fin (supportAlgebraMatrixSize hω 0)) (Fin (supportAlgebraMatrixSize hω 0)) ℂ := by
    rw [hSupp]; exact eMap.symm.trans eSpin
  apply Subtype.ext
  change (gnvwIndex hω' : ℚ) = (gnvwIndex hω : ℚ)
  rw [coe_gnvwIndex_eq_of_evenSupportAlgebra_equiv hω' 0 eSite]
  simp only [mul_zero]
  rw [Fintype.card_congr (e 0).symm]
  rfl

end PropagatesWithin

end SpinSystem

/-! ### Constant-dimension relabeling bridge into `SiteDependentChain` -/

namespace SiteDependentChain

variable (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α]

/-- Canonical star-algebra isomorphism identifying `SpinChain.QuasiLocalAlgebra α` with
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

/-- Constant-dimension specialization: the GNVW index is invariant under `homogQuasiLocalEquiv`. -/
theorem gnvwIndex_homogConjugate_eq
    {ω : SpinChain.QuasiLocalAlgebra α ≃⋆ₐ[ℂ] SpinChain.QuasiLocalAlgebra α}
    (hω : SpinChain.PropagatesWithin ω (Finset.Icc (-1) 1)) :
    SpinSystem.PropagatesWithin.gnvwIndex (propagatesWithin_homogConjugate hω) =
      SpinSystem.PropagatesWithin.gnvwIndex hω :=
  SpinSystem.PropagatesWithin.gnvwIndex_relabelConjugate_eq (fun _ : ℤ ↦ Fintype.equivFin α) hω
    (propagatesWithin_homogConjugate hω)

end SiteDependentChain
