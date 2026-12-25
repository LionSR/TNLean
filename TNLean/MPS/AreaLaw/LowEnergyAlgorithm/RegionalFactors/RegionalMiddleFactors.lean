/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.OperatorSchmidt.MatrixFactorExchange
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.RegionalFactors.SelectedMiddleData
public import QICLean.Algebra.Word.TwoMarkerMiddleWords
import QICLean.Algebra.OperatorSchmidt.TwoMarkerMiddleFactors

/-!
# Regional middle factors under a change of region

A middle decomposition in three-region coordinates gives a decomposition
on the actual middle and its actual complement, retaining the prescribed
middle operators. Increasing interval coordinates are transported by their
supplied site equivalence.

For two arbitrary finite regions, the old-only sites, new-only sites,
intersection and common exterior give compatible configuration coordinates.
The existing matrix-factor exchange then produces a new middle family
before the old exterior coefficients are supplied.

These are identities of regional matrices. Physical site ordering and
matrix product representation bounds are separate statements.

## References

Supporting algebra for ALVV, arXiv:1602.08828v2,
Proposition 5.7, lines 1324–1333.
-/

@[expose] public section

section SelectedCoefficientDecomposition

/-!
## Prescribed middle factors of selected two-marker coefficients

The two exterior regions are grouped together while the selected middle
region is kept as the other tensor factor. The ordinary interpolation
weights enter the middle sum, and the two selected crossings remain
unweighted.

The two windows, central operator, weights, degree and crossing frequencies
determine one prescribed middle family. It is retained for every supported
pair of exterior bulk operators and every scalar combination of degrees
through the supplied cutoff. Only the exterior coefficient matrices depend
on these later choices.

## References

Supporting algebra for ALVV, arXiv:1602.08828v2,
Proposition 5.7, lines 1324–1333.
-/

open ManyBody (disjoint_interval_interval interval)

open Matrix WordMultiplicity
open scoped BigOperators Kronecker

noncomputable section

namespace TNLean.MPS.AreaLaw

/-- The two exterior tensor factors are grouped together, with the middle
factor retained as the second tensor factor. This only rearranges the
three regional configuration types; no sites within a region are permuted.
ALVV, arXiv:1602.08828v2, Proposition 5.7, lines 1324–1333. -/
def exteriorMiddleEquiv (l m n : Type*) :
    ((l × m) × n) ≃ ((l × n) × m) :=
  (Equiv.prodAssoc l m n).trans
    ((Equiv.prodCongr (Equiv.refl l) (Equiv.prodComm m n)).trans
      (Equiv.prodAssoc l n m).symm)

/-- Grouping the two exterior regions together turns a regional sum into an ordinary tensor sum.
ALVV, arXiv:1602.08828v2, equation H-mid-cut, lines 810–821. -/
private theorem regionalSum_reindex_exteriorMiddle {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (T E : Finset V)
    (B : Matrix (T → Fin q) (T → Fin q) ℂ)
    (C : Matrix (↥((T ∪ E) \ T) → Fin q) (↥((T ∪ E) \ T) → Fin q) ℂ)
    (D : Matrix ({x // x ∉ T ∪ E} → Fin q) ({x // x ∉ T ∪ E} → Fin q) ℂ) :
    (regionalSum T E B C D).reindex (exteriorMiddleEquiv _ _ _) (exteriorMiddleEquiv _ _ _) =
      (B ⊗ₖ 1 + 1 ⊗ₖ D) ⊗ₖ 1 + 1 ⊗ₖ C := by
  ext ⟨⟨a, c⟩, b⟩ ⟨⟨a', c'⟩, b'⟩
  change B a a' * (1 : Matrix _ _ ℂ) b b' * (1 : Matrix _ _ ℂ) c c' +
      (1 : Matrix _ _ ℂ) a a' * C b b' * (1 : Matrix _ _ ℂ) c c' +
      (1 : Matrix _ _ ℂ) (a, b) (a', b') * D c c' =
    (B a a' * (1 : Matrix _ _ ℂ) c c' + (1 : Matrix _ _ ℂ) a a' * D c c') *
        (1 : Matrix _ _ ℂ) b b' +
      (1 : Matrix _ _ ℂ) (a, c) (a', c') * C b b'
  rw [← Matrix.one_kronecker_one, ← Matrix.one_kronecker_one, Matrix.kroneckerMap_apply,
    Matrix.kroneckerMap_apply]
  ring

/-- A ring homomorphism commutes with extracting the two marked coefficients.
The order of every noncommutative product is retained.
ALVV, arXiv:1602.08828v2, Proposition 5.7, lines 1324–1333. -/
private theorem map_twoMarkerCoefficient
    {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (D U V : R) (r i j : ℕ) :
    f (twoMarkerCoefficient D U V r i j) =
      twoMarkerCoefficient (f D) (f U) (f V) r i j := by
  let F : Polynomial (Polynomial R) :=
    Polynomial.C (Polynomial.C D + Polynomial.C V * Polynomial.X) +
      Polynomial.C (Polynomial.C U) * Polynomial.X
  let G : Polynomial (Polynomial S) :=
    Polynomial.C (Polynomial.C (f D) + Polynomial.C (f V) * Polynomial.X) +
      Polynomial.C (Polynomial.C (f U)) * Polynomial.X
  have hFG : F.map (Polynomial.mapRingHom f) = G := by
    simp only [F, G, Polynomial.map_add, Polynomial.map_C,
      Polynomial.coe_mapRingHom, Polynomial.map_mul, Polynomial.map_X]
  have hpow : (F ^ r).map (Polynomial.mapRingHom f) = G ^ r := by
    rw [Polynomial.map_pow, hFG]
  have hcoeff := congrArg
    (fun P : Polynomial (Polynomial S) ↦ (P.coeff i).coeff j) hpow
  simpa only [Polynomial.coeff_map, Polynomial.coe_mapRingHom, F, G,
    twoMarkerCoefficient] using hcoeff

/-- One physical middle family works for all supported exterior bulk terms
and all scalar polynomial coefficients. The ordinary interpolation weights
are retained, while the two selected crossings are unweighted, as in QICLean's
weighted-frequency coefficient identity. ALVV, arXiv:1602.08828v2,
Proposition 5.7, lines 1324–1333. -/
theorem exists_physical_twoMarkerCoefficient_prescribed_middle_decomposition
    {L q ℓ a b : ℕ}
    (WL WR : Fin (2 * ℓ) → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
    (hleft : ∀ r, ManyBody.IsSupportedOn (WL r)
      (interval L (a + r.val) (a + r.val + 2)))
    (hright : ∀ r, ManyBody.IsSupportedOn (WR r)
      (interval L (b + r.val) (b + r.val + 2)))
    (hab : a + 2 * ℓ ≤ b) (hb : b + 2 * ℓ ≤ L - 1)
    (p s : Fin (2 * ℓ))
    (M : Matrix ((interval L (a + 2 * ℓ) (b + 1)) → Fin q)
      ((interval L (a + 2 * ℓ) (b + 1)) → Fin q) ℂ)
    (z : ((Fin (2 * ℓ) ⊕ Fin (2 * ℓ)) ⊕ Fin 3) → ℂ)
    (k i j : ℕ) :
    let K := interval L (a + 2 * ℓ) (b + 1)
    let T := interval L 0 (a + p.val + 1)
    let E := interval L (a + p.val + 1) (b + s.val + 1)
    let hTE : Disjoint T E := disjoint_interval_interval (L := L) 0 _ _
    let Mid := (T ∪ E) \ T
    let g := ManyBody.threeCutEquiv (fun _ : Fin L ↦ Fin q)
      (Finset.subset_union_left : T ⊆ T ∪ E)
    let e := exteriorMiddleEquiv (T → Fin q) (Mid → Fin q) ({v // v ∉ T ∪ E} → Fin q)
    let CL : Finset Mid := Finset.univ.filter (fun x : Mid ↦ x.val.val < a + 2 * ℓ + 1)
    let CR : Finset Mid := Finset.univ.filter (fun x : Mid ↦ b ≤ x.val.val)
    let hKE : K ⊆ Mid := (core_and_strict_core_subset_selected_middle
      (L := L) (a := a) (b := b) p s).1.trans (Finset.union_sdiff_cancel_left hTE).ge
    let ME := ManyBody.placeAlong (X := fun _ ↦ Fin q)
      ⟨fun x : K ↦ (⟨x.val, hKE x.property⟩ : Mid),
        fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩ M
    let Pmid := ManyBody.place (X := fun _ ↦ Fin q) K M
    let O : Finset ((Fin (2 * ℓ) ⊕ Fin (2 * ℓ)) ⊕ Fin 3) :=
      (Finset.univ.erase (Sum.inl (Sum.inl p))).erase (Sum.inl (Sum.inr s))
    ∃ (eL eR : Mid) (A KL KR : Matrix (Mid → Fin q) (Mid → Fin q) ℂ),
      eL.val.val = a + p.val + 1 ∧ eR.val.val = b + s.val ∧
      A = z (Sum.inr 1) • ME + KL + KR ∧
      ManyBody.IsSupportedOn KL CL ∧
      ManyBody.IsSupportedOn KR CR ∧
      (∀ t : Fin (q * q), ManyBody.IsSupportedOn (siteMatrixUnit eL t) CL) ∧
      (∀ t : Fin (q * q), ManyBody.IsSupportedOn (siteMatrixUnit eR t) CR) ∧
      let Psi := fun f : TwoMarkerMiddleIndex k i j (q * q) (q * q) ↦
        twoMarkerMiddleFactor A (siteMatrixUnit eL) (siteMatrixUnit eR) f
      ∀ (PL PR : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ),
        ManyBody.IsSupportedOn PL (interval L 0 (a + 1)) →
        ManyBody.IsSupportedOn PR (interval L (b + 2 * ℓ) L) →
        let F : ((Fin (2 * ℓ) ⊕ Fin (2 * ℓ)) ⊕ Fin 3) →
            Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ :=
          Sum.elim (Sum.elim WL WR) ![PL, Pmid, PR]
        let Dphys := ∑ t ∈ O, z t • F t
        ∀ c : Fin (k + 1) → ℂ,
          ∃ B : TwoMarkerMiddleIndex k i j (q * q) (q * q) →
              Matrix ((T → Fin q) × ({v // v ∉ T ∪ E} → Fin q))
                ((T → Fin q) × ({v // v ∉ T ∪ E} → Fin q)) ℂ,
            (∑ r : Fin (k + 1),
                c r • twoMarkerCoefficient Dphys (WL p) (WR s) r.val i j).reindex
                (g.trans e) (g.trans e) =
              ∑ f, B f ⊗ₖ Psi f := by
  classical
  intro K T E hTE Mid g e CL CR hKE ME Pmid O
  obtain ⟨eL, eR, HM, UL, VR, AL, BR, heL, heR, _hactual, hUL, hVR,
      hAL, hBR, hNL, hNR, hweighted, hlate⟩ :=
    exists_physical_selected_window_fixed_middle_data
      WL WR hleft hright hab hb p s M
  obtain ⟨KL, KR, hA, hKL, hKR⟩ := hweighted z
  refine ⟨eL, eR, ∑ t ∈ O, z t • HM t, KL, KR, heL, heR, hA, hKL, hKR, hNL, hNR, ?_⟩
  intro Psi PL PR hPL hPR F Dphys c
  obtain ⟨HL, HR, hlocal, _hLmid, _hRmid⟩ := hlate PL PR hPL hPR
  let f := Matrix.reindexAlgEquiv ℂ ℂ (g.trans e)
  have hD : f Dphys = (∑ t ∈ O, z t • (HL t ⊗ₖ 1 + 1 ⊗ₖ HR t)) ⊗ₖ 1 +
      1 ⊗ₖ (∑ t ∈ O, z t • HM t) := by
    have hF (t) (ht : t ∈ O) : f (F t) = (HL t ⊗ₖ 1 + 1 ⊗ₖ HR t) ⊗ₖ 1 + 1 ⊗ₖ HM t :=
      (congrArg (Matrix.reindex e e) (hlocal t (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
        (Finset.mem_erase.mp ht).1)).trans (regionalSum_reindex_exteriorMiddle T E _ _ _)
    rw [map_sum, Finset.sum_congr rfl fun t ht ↦ (map_smul f _ _).trans
      (congrArg (z t • ·) (hF t ht))]
    simp only [smul_add, Finset.sum_add_distrib]
    congr 1
    · ext x y
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.kroneckerMap_apply,
        smul_eq_mul, ← Finset.sum_add_distrib, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · ext x y
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
        smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hU : f (WL p) = ∑ t, (AL t ⊗ₖ 1) ⊗ₖ siteMatrixUnit eL t := by
    refine (congrArg (Matrix.reindex e e) hUL).trans ?_
    rw [hAL]
    ext ⟨⟨a, c⟩, b⟩ ⟨⟨a', c'⟩, b'⟩
    change (∑ t, AL t ⊗ₖ siteMatrixUnit eL t) (a, b) (a', b') * (1 : Matrix _ _ ℂ) c c' = _
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun t _ ↦ mul_right_comm _ _ _
  have hV : f (WR s) = ∑ t, (1 ⊗ₖ BR t) ⊗ₖ siteMatrixUnit eR t := by
    refine (congrArg (Matrix.reindex e e) hVR).trans ?_
    rw [hBR]
    ext ⟨⟨a, c⟩, b⟩ ⟨⟨a', c'⟩, b'⟩
    change (1 : Matrix _ _ ℂ) a a' * (∑ t, siteMatrixUnit eR t ⊗ₖ BR t) (b, c) (b', c') = _
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  obtain ⟨B, hB⟩ := exists_sum_twoMarkerCoefficient_decomposition
    (∑ t ∈ O, z t • (HL t ⊗ₖ 1 + 1 ⊗ₖ HR t)) (∑ t ∈ O, z t • HM t)
    (fun t ↦ AL t ⊗ₖ 1) (siteMatrixUnit eL) (fun t ↦ 1 ⊗ₖ BR t) (siteMatrixUnit eR) k i j c
  refine ⟨B, Eq.trans ?_ hB⟩
  rw [← hD, ← hU, ← hV]
  refine (map_sum f _ _).trans (Finset.sum_congr rfl fun r _ ↦ (map_smul f _ _).trans ?_)
  exact congrArg (c r • ·) (map_twoMarkerCoefficient f.toRingHom _ _ _ r.val i j)

end TNLean.MPS.AreaLaw

end

end SelectedCoefficientDecomposition

section RegionalMiddleFactors

open Matrix
open scoped BigOperators Kronecker

noncomputable section

namespace TNLean.MPS.AreaLaw

/-- Recombine the two exterior pieces as the actual complement of the middle.
This is a configuration identity for the regional decomposition used in ALVV,
arXiv:1602.08828v2, Proposition 5.7, lines 1324–1333. -/
private def threeCutExteriorConfigEquiv {Ω : Type*} [DecidableEq Ω]
    (q : ℕ) (T E : Finset Ω) (hTE : Disjoint T E) :
    ManyBody.ComplConfig (fun _ : Ω ↦ Fin q) E ≃
      ((T → Fin q) × ({v // v ∉ T ∪ E} → Fin q)) :=
  (ManyBody.complementUnionEquiv (fun _ : Ω ↦ Fin q) E T hTE.symm).trans
    ((Equiv.refl _).prodCongr
      (Equiv.arrowCongr (Equiv.subtypeEquivRight fun _ ↦ by rw [Finset.union_comm E T])
        (Equiv.refl (Fin q))))

/-- The configurations of `E` read as those of the middle region `(T ∪ E) \ T` of the
three-region coordinates, which is `E` for disjoint `T` and `E`. -/
private def threeCutMiddleConfigEquiv {Ω : Type*} [DecidableEq Ω]
    (q : ℕ) (T E : Finset Ω) (hTE : Disjoint T E) :
    (E → Fin q) ≃ (↥((T ∪ E) \ T) → Fin q) :=
  Equiv.arrowCongr (Equiv.subtypeEquivRight fun _ ↦ by
    rw [Finset.union_sdiff_cancel_left hTE]) (Equiv.refl (Fin q))

/-- Regrouping the three regional coordinates agrees with splitting off the
middle and then reading its actual complement. Supporting ALVV,
arXiv:1602.08828v2, Proposition 5.7, lines 1324–1333. -/
private theorem exteriorMiddle_threeCut_apply
    {Ω : Type*} [DecidableEq Ω]
    (q : ℕ) (T E : Finset Ω) (hTE : Disjoint T E) (x : Ω → Fin q) :
    exteriorMiddleEquiv (T → Fin q) (↥((T ∪ E) \ T) → Fin q) ({v // v ∉ T ∪ E} → Fin q)
        (ManyBody.threeCutEquiv (fun _ ↦ Fin q) (Finset.subset_union_left : T ⊆ T ∪ E) x) =
      (threeCutExteriorConfigEquiv q T E hTE
        ((ManyBody.cutEquiv (fun _ : Ω ↦ Fin q) E x).2),
        threeCutMiddleConfigEquiv q T E hTE
          (ManyBody.cutEquiv (fun _ : Ω ↦ Fin q) E x).1) := by
  apply Prod.ext
  · apply Prod.ext
    · funext v
      simp [exteriorMiddleEquiv, threeCutExteriorConfigEquiv,
        ManyBody.complementUnionEquiv, Equiv.prodCongr]
    · funext v
      rfl
  · funext v
    rfl

/-- Convert increasing middle coordinates and the three-region exterior into
an operator identity on the actual middle region and its complement. The
increasing coordinates `eE` of `E` are read on the middle region `(T ∪ E) \ T`
of the three-region coordinates, which is `E`. The middle family is prescribed
before exterior coefficients. Supporting ALVV, arXiv:1602.08828v2,
Proposition 5.7, lines 1324–1333. -/
theorem exists_regional_exterior_of_natural_threeCut_decomposition
    {Ω ι R : Type*} [DecidableEq Ω] [Fintype ι] [Semiring R]
    {q N : ℕ} (T E : Finset Ω) (hTE : Disjoint T E) (eE : Fin N ≃ E)
    (X : Matrix (Ω → Fin q) (Ω → Fin q) R)
    (V : ι → Matrix (Fin N → Fin q) (Fin N → Fin q) R)
    (B : ι → Matrix ((T → Fin q) × ({v // v ∉ T ∪ E} → Fin q))
      ((T → Fin q) × ({v // v ∉ T ∪ E} → Fin q)) R)
    (hX :
      let eM : Fin N ≃ ↥((T ∪ E) \ T) :=
        eE.trans (Equiv.subtypeEquivRight fun _ ↦ by rw [Finset.union_sdiff_cancel_left hTE])
      let f := (ManyBody.threeCutEquiv (fun _ ↦ Fin q)
          (Finset.subset_union_left : T ⊆ T ∪ E)).trans
        (exteriorMiddleEquiv (T → Fin q) (↥((T ∪ E) \ T) → Fin q)
          ({v // v ∉ T ∪ E} → Fin q))
      (X.reindex f f).submatrix
          (fun x : ((T → Fin q) × ({v // v ∉ T ∪ E} → Fin q)) × (Fin N → Fin q) ↦
            (x.1, x.2 ∘ eM.symm))
          (fun x : ((T → Fin q) × ({v // v ∉ T ∪ E} → Fin q)) × (Fin N → Fin q) ↦
            (x.1, x.2 ∘ eM.symm)) = ∑ r, B r ⊗ₖ V r) :
    ∃ M : ι → Matrix ({v // v ∉ E} → Fin q) ({v // v ∉ E} → Fin q) R,
      X = (∑ r, M r ⊗ₖ (V r).submatrix (fun σ : E → Fin q ↦ σ ∘ eE)
          (fun σ : E → Fin q ↦ σ ∘ eE)).submatrix
        ((ManyBody.cutEquiv (fun _ : Ω ↦ Fin q) E).trans (Equiv.prodComm _ _))
        ((ManyBody.cutEquiv (fun _ : Ω ↦ Fin q) E).trans (Equiv.prodComm _ _)) := by
  refine ⟨fun t ↦ (B t).submatrix (threeCutExteriorConfigEquiv q T E hTE)
    (threeCutExteriorConfigEquiv q T E hTE), ?_⟩
  let eM : Fin N ≃ ↥((T ∪ E) \ T) :=
    eE.trans (Equiv.subtypeEquivRight fun _ ↦ by rw [Finset.union_sdiff_cancel_left hTE])
  let coords (x : Ω → Fin q) := (threeCutExteriorConfigEquiv q T E hTE
    ((ManyBody.cutEquiv (fun _ : Ω ↦ Fin q) E x).2),
      (ManyBody.cutEquiv (fun _ : Ω ↦ Fin q) E x).1 ∘ eE)
  have hcoords (x : Ω → Fin q) : ((ManyBody.threeCutEquiv (fun _ ↦ Fin q)
      (Finset.subset_union_left : T ⊆ T ∪ E)).trans (exteriorMiddleEquiv _ _ _)).symm
        ((coords x).1, (coords x).2 ∘ eM.symm) = x := by
    rw [Equiv.symm_apply_eq]
    refine Eq.trans ?_ (exteriorMiddle_threeCut_apply q T E hTE x).symm
    refine Prod.ext rfl (funext fun v ↦ ?_)
    exact congrArg (fun w : ↥((T ∪ E) \ T) ↦ x w.val) (eM.apply_symm_apply v)
  ext x y
  have hentry := congrFun (congrFun hX (coords x)) (coords y)
  replace hentry := (congrArg₂ X (hcoords x) (hcoords y)).symm.trans hentry
  simpa [coords, Matrix.sum_apply, Matrix.kroneckerMap_apply] using hentry

end TNLean.MPS.AreaLaw

namespace TNLean.MPS.AreaLaw

variable {V : Type*} [DecidableEq V] (β : V → Type*)

/-- Split the old middle into its removed sites and the intersection. -/
def changingOldMiddleConfigEquiv (E J : Finset V) :
    ManyBody.RegionConfig β E ≃ ManyBody.RegionConfig β (E \ J) × ManyBody.RegionConfig β (E ∩ J) :=
  (ManyBody.configurationCongr β (Finset.sdiff_union_inter E J).symm).trans
    (ManyBody.regionUnionEquiv (β := β) (X := E \ J) (T := E ∩ J) (by
      apply Finset.disjoint_left.mpr
      intro v hA hC
      exact (Finset.mem_sdiff.mp hA).2 (Finset.mem_inter.mp hC).2))

/-- Split the old exterior into the newly retained sites and the common exterior. -/
private def changingOldExteriorConfigEquiv (E J : Finset V) :
    ManyBody.ComplConfig β E ≃
      ManyBody.RegionConfig β (J \ E) × ManyBody.ComplConfig β (E ∪ J) :=
  (ManyBody.complementUnionEquiv β E (J \ E) (by
    apply Finset.disjoint_left.mpr
    intro v hE hB
    exact (Finset.mem_sdiff.mp hB).2 hE)).trans
      ((Equiv.refl _).prodCongr
        (Equiv.piCongrLeft' _ (Equiv.subtypeEquivRight fun _ ↦ by
          rw [Finset.union_sdiff_self_eq_union (s := E) (t := J)])))

/-- Split the new middle, using the same literal intersection as the old split. -/
def changingNewMiddleConfigEquiv (E J : Finset V) :
    ManyBody.RegionConfig β J ≃ ManyBody.RegionConfig β (J \ E) × ManyBody.RegionConfig β (E ∩ J) :=
  (changingOldMiddleConfigEquiv β J E).trans
    ((Equiv.refl _).prodCongr (ManyBody.configurationCongr β (Finset.inter_comm J E)))

/-- Split the new exterior, using the same literal common exterior. -/
private def changingNewExteriorConfigEquiv (E J : Finset V) :
    ManyBody.ComplConfig β J ≃
      ManyBody.RegionConfig β (E \ J) × ManyBody.ComplConfig β (E ∪ J) :=
  (changingOldExteriorConfigEquiv β J E).trans
    ((Equiv.refl _).prodCongr
      (Equiv.piCongrLeft' _ (Equiv.subtypeEquivRight fun _ ↦ by
        rw [Finset.union_comm J E])))

/-- Old exterior-first coordinates refined into the four actual regions. -/
private def changingOldConfigEquiv (E J : Finset V) :
    ((v : V) → β v) ≃
      ((ManyBody.RegionConfig β (J \ E) × ManyBody.ComplConfig β (E ∪ J)) ×
        (ManyBody.RegionConfig β (E \ J) × ManyBody.RegionConfig β (E ∩ J))) :=
  ((ManyBody.cutEquiv β E).trans (Equiv.prodComm _ _)).trans
    ((changingOldExteriorConfigEquiv β E J).prodCongr
      (changingOldMiddleConfigEquiv β E J))

/-- New exterior-first coordinates refined into the same four actual regions. -/
private def changingNewConfigEquiv (E J : Finset V) :
    ((v : V) → β v) ≃
      ((ManyBody.RegionConfig β (E \ J) × ManyBody.ComplConfig β (E ∪ J)) ×
        (ManyBody.RegionConfig β (J \ E) × ManyBody.RegionConfig β (E ∩ J))) :=
  ((ManyBody.cutEquiv β J).trans (Equiv.prodComm _ _)).trans
    ((changingNewExteriorConfigEquiv β E J).prodCongr
      (changingNewMiddleConfigEquiv β E J))

/-- Every old four-region coordinate is the restriction to its actual sites. -/
private theorem changingOldConfigEquiv_apply (E J : Finset V)
    (x : (v : V) → β v) :
    changingOldConfigEquiv β E J x =
      ((fun v : ↥(J \ E) ↦ x v.val, fun v : {v // v ∉ E ∪ J} ↦ x v.val),
        (fun v : ↥(E \ J) ↦ x v.val, fun v : ↥(E ∩ J) ↦ x v.val)) := by
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> funext v <;>
    exact ManyBody.configurationCongr_apply β _ _ _

/-- Every new four-region coordinate is the restriction to its actual sites. -/
private theorem changingNewConfigEquiv_apply (E J : Finset V)
    (x : (v : V) → β v) :
    changingNewConfigEquiv β E J x =
      ((fun v : ↥(E \ J) ↦ x v.val, fun v : {v // v ∉ E ∪ J} ↦ x v.val),
        (fun v : ↥(J \ E) ↦ x v.val, fun v : ↥(E ∩ J) ↦ x v.val)) := by
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> funext v
  · exact ManyBody.configurationCongr_apply β (Finset.sdiff_union_inter J E).symm _ _
  · exact (ManyBody.configurationCongr_apply β (Finset.inter_comm J E) _ v).trans
      (ManyBody.configurationCongr_apply β (Finset.sdiff_union_inter J E).symm _ _)

/-- Refining the old cut then regrouping equals refining the new cut.
This is a coordinate identity on the four actual finite regions, supporting
ALVV, arXiv:1602.08828v2, Proposition 5.7, lines 1332–1333. -/
private theorem changingMiddleConfig_commutes (E J : Finset V)
    (x : (v : V) → β v) :
    Matrix.middleFactorExchangeEquiv (changingOldConfigEquiv β E J x) =
      changingNewConfigEquiv β E J x := by
  rw [changingOldConfigEquiv_apply, changingNewConfigEquiv_apply]
  rfl

end TNLean.MPS.AreaLaw

namespace TNLean.MPS.AreaLaw

variable {Ω : Type*} [DecidableEq Ω] (β : Ω → Type*)

/-- Transfer an old middle family to a prescribed new region using only the
old middle operators and standard matrix-unit labels. The configurations
are literal restrictions to the four regions. Supporting ALVV,
arXiv:1602.08828v2, Proposition 5.7, lines 1332–1333. -/
noncomputable def changingRegionalMiddleFamily {R ι : Type*} [Semiring R]
    (E J : Finset Ω)
    (V : ι → Matrix (ManyBody.RegionConfig β E) (ManyBody.RegionConfig β E) R) :
    (ι × (ManyBody.RegionConfig β (E \ J) × ManyBody.RegionConfig β (E \ J)) ×
      (ManyBody.RegionConfig β (J \ E) × ManyBody.RegionConfig β (J \ E))) →
      Matrix (ManyBody.RegionConfig β J) (ManyBody.RegionConfig β J) R := by
  classical
  exact fun r ↦
    (Matrix.exchangedMiddleFamily
      (fun t ↦ (V t).reindex (changingOldMiddleConfigEquiv β E J)
        (changingOldMiddleConfigEquiv β E J)) r).reindex
      (changingNewMiddleConfigEquiv β E J).symm
      (changingNewMiddleConfigEquiv β E J).symm

/-- Changing regions preserves a decomposition with one fixed middle family.
The family on the new region depends only on the old middle family. All old
exterior coefficients may be supplied afterwards. No ordering or MPO
assertion is made by this purely regional matrix identity. Supporting ALVV,
arXiv:1602.08828v2, Proposition 5.7, lines 1332–1333. -/
theorem exists_changingRegional_exterior_family
    {R ι : Type*} [Semiring R] [Fintype ι] [∀ v, Fintype (β v)]
    (E J : Finset Ω)
    (V : ι → Matrix (ManyBody.RegionConfig β E) (ManyBody.RegionConfig β E) R)
    (M : ι → Matrix (ManyBody.ComplConfig β E) (ManyBody.ComplConfig β E) R) :
    ∃ Mnew : (ι × (ManyBody.RegionConfig β (E \ J) × ManyBody.RegionConfig β (E \ J)) ×
        (ManyBody.RegionConfig β (J \ E) × ManyBody.RegionConfig β (J \ E))) →
        Matrix (ManyBody.ComplConfig β J) (ManyBody.ComplConfig β J) R,
      (∑ t, M t ⊗ₖ V t).submatrix
        ((ManyBody.cutEquiv β E).trans (Equiv.prodComm _ _))
        ((ManyBody.cutEquiv β E).trans (Equiv.prodComm _ _)) =
      (∑ r, Mnew r ⊗ₖ changingRegionalMiddleFamily β E J V r).submatrix
        ((ManyBody.cutEquiv β J).trans (Equiv.prodComm _ _))
        ((ManyBody.cutEquiv β J).trans (Equiv.prodComm _ _)) := by
  classical
  let Mfour := fun t ↦ (M t).reindex (changingOldExteriorConfigEquiv β E J)
    (changingOldExteriorConfigEquiv β E J)
  let Vfour := fun t ↦ (V t).reindex (changingOldMiddleConfigEquiv β E J)
    (changingOldMiddleConfigEquiv β E J)
  let Mnew := fun r : (ι × (ManyBody.RegionConfig β (E \ J) × ManyBody.RegionConfig β (E \ J)) ×
      (ManyBody.RegionConfig β (J \ E) × ManyBody.RegionConfig β (J \ E))) ↦
    ((Matrix.single r.2.1.1 r.2.1.2 (1 : R)) ⊗ₖ
      Matrix.operatorBlock (Mfour r.1) r.2.2.1 r.2.2.2).reindex
        (changingNewExteriorConfigEquiv β E J).symm
        (changingNewExteriorConfigEquiv β E J).symm
  refine ⟨Mnew, ?_⟩
  have h := Matrix.reindex_sum_kronecker_middleFactorExchange Vfour Mfour
  ext σ τ
  have hentry := congrArg
    (fun Z ↦ Z (changingNewConfigEquiv β E J σ) (changingNewConfigEquiv β E J τ)) h
  have hσ : Matrix.middleFactorExchangeEquiv.symm (changingNewConfigEquiv β E J σ) =
      changingOldConfigEquiv β E J σ := by
    rw [← changingMiddleConfig_commutes β E J σ, Equiv.symm_apply_apply]
  have hτ : Matrix.middleFactorExchangeEquiv.symm (changingNewConfigEquiv β E J τ) =
      changingOldConfigEquiv β E J τ := by
    rw [← changingMiddleConfig_commutes β E J τ, Equiv.symm_apply_apply]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply] at hentry
  rw [hσ, hτ] at hentry
  simpa [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    Matrix.reindex_apply, Mfour, Vfour, Mnew, changingRegionalMiddleFamily,
    changingOldConfigEquiv, changingNewConfigEquiv] using hentry

end TNLean.MPS.AreaLaw

end

section

open Matrix
open scoped BigOperators Kronecker

namespace TNLean.MPS.AreaLaw

/-- A common regional family can be transported and numbered before any
exterior coefficients are supplied. The cardinality is the exact cost of
the two configuration spaces transferred across the regional boundary.
Auxiliary to ALVV, arXiv:1602.08828v2, Proposition 5.7, lines 1324–1333.
No positivity, interval, spectral, bond-dimension or running-time assertion
is required for this finite matrix identity. -/
theorem exists_changingRegional_family_fin
    {Ω ι : Type*} [DecidableEq Ω] [Fintype ι]
    (q : ℕ) (E J : Finset Ω)
    (V : ι → Matrix (E → Fin q) (E → Fin q) ℂ) :
    ∃ (N : ℕ) (W : Fin N → Matrix (J → Fin q) (J → Fin q) ℂ),
      N = Fintype.card ι * q ^ (2 * (E \ J).card + 2 * (J \ E).card) ∧
      ∀ M : ι → Matrix ({v // v ∉ E} → Fin q) ({v // v ∉ E} → Fin q) ℂ,
        ∃ Mnew : Fin N → Matrix ({v // v ∉ J} → Fin q) ({v // v ∉ J} → Fin q) ℂ,
          (∑ t, M t ⊗ₖ V t).submatrix
              ((ManyBody.cutEquiv (fun _ : Ω ↦ Fin q) E).trans (Equiv.prodComm _ _))
              ((ManyBody.cutEquiv (fun _ : Ω ↦ Fin q) E).trans (Equiv.prodComm _ _)) =
            (∑ r, Mnew r ⊗ₖ W r).submatrix
              ((ManyBody.cutEquiv (fun _ : Ω ↦ Fin q) J).trans (Equiv.prodComm _ _))
              ((ManyBody.cutEquiv (fun _ : Ω ↦ Fin q) J).trans (Equiv.prodComm _ _)) := by
  classical
  let β := fun _ : Ω ↦ Fin q
  let A := E \ J
  let B := J \ E
  let I := ι × (ManyBody.RegionConfig β A × ManyBody.RegionConfig β A) ×
    (ManyBody.RegionConfig β B × ManyBody.RegionConfig β B)
  let Wall := changingRegionalMiddleFamily β E J V
  let e := Fintype.equivFin I
  have hcard : Fintype.card I = Fintype.card ι * q ^ (2 * A.card + 2 * B.card) := by
    calc
      Fintype.card I = Fintype.card ι * Fintype.card (ManyBody.RegionConfig β A) ^ 2 *
          Fintype.card (ManyBody.RegionConfig β B) ^ 2 := Matrix.card_exchangedMiddleFamily_index
      _ = Fintype.card ι * q ^ (2 * A.card + 2 * B.card) := by
        simp only [ManyBody.RegionConfig, β, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_coe, ← pow_mul]
        rw [Nat.mul_assoc, ← pow_add]
        rw [show A.card * 2 + B.card * 2 = 2 * A.card + 2 * B.card by omega]
  refine ⟨Fintype.card I, fun r ↦ Wall (e.symm r), hcard, ?_⟩
  intro M
  obtain ⟨Mnew, hMnew⟩ := exists_changingRegional_exterior_family β E J V M
  refine ⟨fun r ↦ Mnew (e.symm r), hMnew.trans ?_⟩
  exact congrArg (fun P ↦ P.submatrix
    ((ManyBody.cutEquiv β J).trans (Equiv.prodComm _ _))
    ((ManyBody.cutEquiv β J).trans (Equiv.prodComm _ _)))
    (e.symm.sum_comp (fun r ↦ Mnew r ⊗ₖ Wall r)).symm

end TNLean.MPS.AreaLaw

end

end RegionalMiddleFactors
