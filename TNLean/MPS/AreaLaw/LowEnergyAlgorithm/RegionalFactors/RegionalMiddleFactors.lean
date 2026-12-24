/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.OperatorSchmidt.MatrixFactorExchange
public import QICLean.ManyBody.Sites.RegionMatrix
public import QICLean.ManyBody.Sites.ThreeRegion.Cut
public import Mathlib.Data.Fintype.EquivFin
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.RegionalFactors.SelectedMiddleData
public import QICLean.Algebra.OperatorSchmidt.TwoMarkerMiddleFactors
public import QICLean.Algebra.Word.TwoMarkerMiddleWords
public import Mathlib.LinearAlgebra.Matrix.Reindex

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

open Classical in
/-- Regrouping the three regions gives the ordinary tensor sum and preserves
the prescribed middle factors of both crossings.
ALVV, arXiv:1602.08828v2, equation H-mid-cut, lines 810–821,
and Proposition 5.7, lines 1324–1333. -/
private theorem three_region_reindex_prescribed_factors
    {l m n : Type*} [DecidableEq l] [DecidableEq m] [DecidableEq n]
    {rU rV : ℕ}
    (HL : Matrix l l ℂ) (HM : Matrix m m ℂ) (HR : Matrix n n ℂ)
    (AL : Fin rU → Matrix l l ℂ) (UM : Fin rU → Matrix m m ℂ)
    (VM : Fin rV → Matrix m m ℂ) (BR : Fin rV → Matrix n n ℂ) :
    let e := exteriorMiddleEquiv l m n
    let D := (HL ⊗ₖ (1 : Matrix m m ℂ)) ⊗ₖ (1 : Matrix n n ℂ) +
      ((1 : Matrix l l ℂ) ⊗ₖ HM) ⊗ₖ (1 : Matrix n n ℂ) +
      (1 : Matrix (l × m) (l × m) ℂ) ⊗ₖ HR
    let U := (∑ z, AL z ⊗ₖ UM z) ⊗ₖ (1 : Matrix n n ℂ)
    let V := ((1 : Matrix l l ℂ) ⊗ₖ (∑ z, VM z ⊗ₖ BR z)).reindex
      (Equiv.prodAssoc l m n).symm (Equiv.prodAssoc l m n).symm
    D.reindex e e =
        (HL ⊗ₖ (1 : Matrix n n ℂ) + (1 : Matrix l l ℂ) ⊗ₖ HR) ⊗ₖ
            (1 : Matrix m m ℂ) +
          (1 : Matrix (l × n) (l × n) ℂ) ⊗ₖ HM ∧
      U.reindex e e = ∑ z, (AL z ⊗ₖ (1 : Matrix n n ℂ)) ⊗ₖ UM z ∧
      V.reindex e e = ∑ z, ((1 : Matrix l l ℂ) ⊗ₖ BR z) ⊗ₖ VM z := by
  intro e D U V
  refine ⟨?_, ?_, ?_⟩ <;>
    ext ⟨⟨a, c⟩, b⟩ ⟨⟨a', c'⟩, b'⟩ <;>
    by_cases ha : a = a' <;> by_cases hb : b = b' <;> by_cases hc : c = c' <;>
    simp [e, D, U, V, exteriorMiddleEquiv, Matrix.reindex_apply,
      Matrix.kroneckerMap_apply, Matrix.sum_apply,
      Finset.mul_sum, ha, hb, hc, mul_comm, add_right_comm]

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

open Classical in
/-- Regrouping commutes with a scalar sum of the two marked coefficients.
Supporting ALVV, arXiv:1602.08828v2, Proposition 5.7, lines 1324–1333. -/
private theorem reindex_sum_twoMarkerCoefficient
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β)
    (D U V : Matrix α α ℂ) (k i j : ℕ) (c : Fin (k + 1) → ℂ) :
    (∑ r : Fin (k + 1), c r • twoMarkerCoefficient D U V r.val i j).reindex e e =
      ∑ r : Fin (k + 1), c r •
        twoMarkerCoefficient (D.reindex e e) (U.reindex e e) (V.reindex e e) r.val i j := by
  change (Matrix.reindexAlgEquiv ℂ ℂ e)
      (∑ r : Fin (k + 1), c r • twoMarkerCoefficient D U V r.val i j) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [map_smul]
  exact congrArg (fun X ↦ c r • X)
    (map_twoMarkerCoefficient (Matrix.reindexAlgEquiv ℂ ℂ e).toRingHom D U V r.val i j)

open Classical in
/-- All scalar combinations through degree k are sums with the same prescribed middle
products. Only its two exterior factors are combined.
ALVV, arXiv:1602.08828v2, Proposition 5.7, lines 1324–1333.
The family depends on HM, UM, VM and the degree and frequencies, and is
independent of HL, HR, AL, BR and the scalar coefficients c. -/
private theorem exists_sum_three_region_twoMarkerCoefficient_decomposition_with_decidable
    {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    [DecidableEq l] [DecidableEq m] [DecidableEq n] {rU rV : ℕ}
    (HL : Matrix l l ℂ) (HM : Matrix m m ℂ) (HR : Matrix n n ℂ)
    (AL : Fin rU → Matrix l l ℂ) (UM : Fin rU → Matrix m m ℂ)
    (VM : Fin rV → Matrix m m ℂ) (BR : Fin rV → Matrix n n ℂ)
    (k i j : ℕ) (c : Fin (k + 1) → ℂ) :
    let e := exteriorMiddleEquiv l m n
    let D := (HL ⊗ₖ (1 : Matrix m m ℂ)) ⊗ₖ (1 : Matrix n n ℂ) +
      ((1 : Matrix l l ℂ) ⊗ₖ HM) ⊗ₖ (1 : Matrix n n ℂ) +
      (1 : Matrix (l × m) (l × m) ℂ) ⊗ₖ HR
    let U := (∑ z, AL z ⊗ₖ UM z) ⊗ₖ (1 : Matrix n n ℂ)
    let V := ((1 : Matrix l l ℂ) ⊗ₖ (∑ z, VM z ⊗ₖ BR z)).reindex
      (Equiv.prodAssoc l m n).symm (Equiv.prodAssoc l m n).symm
    ∃ B : TwoMarkerMiddleIndex k i j rU rV → Matrix (l × n) (l × n) ℂ,
      (∑ r : Fin (k + 1), c r • twoMarkerCoefficient D U V r.val i j).reindex e e =
        ∑ p, B p ⊗ₖ twoMarkerMiddleFactor HM UM VM p := by
  intro e D U V
  obtain ⟨hD, hU, hV⟩ := three_region_reindex_prescribed_factors HL HM HR AL UM VM BR
  obtain ⟨B, hB⟩ := exists_sum_twoMarkerCoefficient_decomposition
    (HL ⊗ₖ (1 : Matrix n n ℂ) + (1 : Matrix l l ℂ) ⊗ₖ HR) HM
    (fun z ↦ AL z ⊗ₖ (1 : Matrix n n ℂ)) UM
    (fun z ↦ (1 : Matrix l l ℂ) ⊗ₖ BR z) VM k i j c
  refine ⟨B, Eq.trans ?_ hB⟩
  have htrans := reindex_sum_twoMarkerCoefficient e D U V k i j c
  rw [hD, hU, hV] at htrans
  exact htrans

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
    let N := fun (e₀ : Mid) (t : Fin (q * q)) ↦
      ManyBody.placeAlong (X := fun _ ↦ Fin q)
        ⟨fun _ : Fin 1 ↦ e₀, fun a b _ ↦ Subsingleton.elim a b⟩
        (Matrix.single
          (fun _ : Fin 1 ↦ (finProdFinEquiv.symm t).1)
          (fun _ : Fin 1 ↦ (finProdFinEquiv.symm t).2) (1 : ℂ))
    ∃ (eL eR : Mid) (A KL KR : Matrix (Mid → Fin q) (Mid → Fin q) ℂ),
      eL.val.val = a + p.val + 1 ∧ eR.val.val = b + s.val ∧
      A = z (Sum.inr 1) • ME + KL + KR ∧
      ManyBody.IsSupportedOn KL CL ∧
      ManyBody.IsSupportedOn KR CR ∧
      (∀ t, ManyBody.IsSupportedOn (N eL t) CL) ∧
      (∀ t, ManyBody.IsSupportedOn (N eR t) CR) ∧
      let Psi := fun f : TwoMarkerMiddleIndex k i j (q * q) (q * q) ↦
        twoMarkerMiddleFactor A (N eL) (N eR) f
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
  intro K T E hTE Mid g e CL CR hKE ME Pmid O N
  obtain ⟨eL, eR, HM, UL, VR, AL, BR, heL, heR, _hactual, hUL, hVR,
      hAL, hBR, hNL, hNR, hweighted, hlate⟩ :=
    exists_physical_selected_window_fixed_middle_data
      WL WR hleft hright hab hb p s M
  let A : Matrix (Mid → Fin q) (Mid → Fin q) ℂ := ∑ t ∈ O, z t • HM t
  obtain ⟨KL, KR, hA, hKL, hKR⟩ := hweighted z
  refine ⟨eL, eR, A, KL, KR, heL, heR, hA, hKL, hKR, hNL, hNR, ?_⟩
  intro Psi PL PR hPL hPR F Dphys c
  obtain ⟨HL, HR, hlocal, _hLmid, _hRmid⟩ := hlate PL PR hPL hPR
  let Lz : Matrix (T → Fin q) (T → Fin q) ℂ := ∑ t ∈ O, z t • HL t
  let Rz : Matrix ({v // v ∉ T ∪ E} → Fin q) ({v // v ∉ T ∪ E} → Fin q) ℂ :=
    ∑ t ∈ O, z t • HR t
  let D₀ := (Lz ⊗ₖ (1 : Matrix (Mid → Fin q) (Mid → Fin q) ℂ)) ⊗ₖ
        (1 : Matrix ({v // v ∉ T ∪ E} → Fin q) ({v // v ∉ T ∪ E} → Fin q) ℂ) +
      ((1 : Matrix (T → Fin q) (T → Fin q) ℂ) ⊗ₖ A) ⊗ₖ
        (1 : Matrix ({v // v ∉ T ∪ E} → Fin q) ({v // v ∉ T ∪ E} → Fin q) ℂ) +
      (1 : Matrix ((T → Fin q) × (Mid → Fin q))
        ((T → Fin q) × (Mid → Fin q)) ℂ) ⊗ₖ Rz
  let U₀ := (∑ t, AL t ⊗ₖ N eL t) ⊗ₖ
    (1 : Matrix ({v // v ∉ T ∪ E} → Fin q) ({v // v ∉ T ∪ E} → Fin q) ℂ)
  let V₀ := ((1 : Matrix (T → Fin q) (T → Fin q) ℂ) ⊗ₖ
      (∑ t, N eR t ⊗ₖ BR t)).reindex
        (Equiv.prodAssoc (T → Fin q) (Mid → Fin q) ({v // v ∉ T ∪ E} → Fin q)).symm
        (Equiv.prodAssoc (T → Fin q) (Mid → Fin q) ({v // v ∉ T ∪ E} → Fin q)).symm
  have hD : Dphys.reindex g g = D₀ := by
    calc
      _ = ∑ t ∈ O, z t • (F t).submatrix g.symm g.symm := by
        ext x y
        simp only [Dphys, Matrix.reindex_apply, Matrix.submatrix_apply,
          Matrix.sum_apply, Matrix.smul_apply]
      _ = ∑ t ∈ O, z t •
          ((HL t ⊗ₖ (1 : Matrix (Mid → Fin q) (Mid → Fin q) ℂ)) ⊗ₖ
              (1 : Matrix ({v // v ∉ T ∪ E} → Fin q) ({v // v ∉ T ∪ E} → Fin q) ℂ) +
            ((1 : Matrix (T → Fin q) (T → Fin q) ℂ) ⊗ₖ HM t) ⊗ₖ
              (1 : Matrix ({v // v ∉ T ∪ E} → Fin q) ({v // v ∉ T ∪ E} → Fin q) ℂ) +
            (1 : Matrix ((T → Fin q) × (Mid → Fin q))
              ((T → Fin q) × (Mid → Fin q)) ℂ) ⊗ₖ HR t) := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have htr : t ≠ Sum.inl (Sum.inr s) := (Finset.mem_erase.mp ht).1
        have htl : t ≠ Sum.inl (Sum.inl p) :=
          (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
        rw [hlocal t htl htr]
      _ = D₀ := by
        let fullConfig := ((T → Fin q) × (Mid → Fin q)) × ({v // v ∉ T ∪ E} → Fin q)
        let outer : Matrix ((T → Fin q) × (Mid → Fin q))
            ((T → Fin q) × (Mid → Fin q)) ℂ →ₗ[ℂ] Matrix fullConfig fullConfig ℂ :=
          (Matrix.kroneckerBilinear (R := ℂ) (α := ℂ)).flip
            (1 : Matrix ({v // v ∉ T ∪ E} → Fin q) ({v // v ∉ T ∪ E} → Fin q) ℂ)
        let leftMap : Matrix (T → Fin q) (T → Fin q) ℂ →ₗ[ℂ]
            Matrix fullConfig fullConfig ℂ :=
          outer.comp ((Matrix.kroneckerBilinear (R := ℂ) (α := ℂ)).flip
            (1 : Matrix (Mid → Fin q) (Mid → Fin q) ℂ))
        let middleMap : Matrix (Mid → Fin q) (Mid → Fin q) ℂ →ₗ[ℂ]
            Matrix fullConfig fullConfig ℂ :=
          outer.comp ((Matrix.kroneckerBilinear (R := ℂ) (α := ℂ))
            (1 : Matrix (T → Fin q) (T → Fin q) ℂ))
        let rightMap : Matrix ({v // v ∉ T ∪ E} → Fin q) ({v // v ∉ T ∪ E} → Fin q) ℂ →ₗ[ℂ]
            Matrix fullConfig fullConfig ℂ :=
          (Matrix.kroneckerBilinear (R := ℂ) (α := ℂ))
            (1 : Matrix ((T → Fin q) × (Mid → Fin q))
              ((T → Fin q) × (Mid → Fin q)) ℂ)
        change (∑ t ∈ O, z t • (leftMap (HL t) + middleMap (HM t) + rightMap (HR t))) =
          leftMap (∑ t ∈ O, z t • HL t) + middleMap (∑ t ∈ O, z t • HM t) +
            rightMap (∑ t ∈ O, z t • HR t)
        simp only [smul_add, Finset.sum_add_distrib, map_sum, map_smul]
  have hU : (WL p).reindex g g = U₀ := by
    change (WL p).submatrix g.symm g.symm = _
    rw [hUL, hAL]
  have hV : (WR s).reindex g g = V₀ := by
    change (WR s).submatrix g.symm g.symm = _
    rw [hVR, hBR]
  obtain ⟨B, hB⟩ := exists_sum_three_region_twoMarkerCoefficient_decomposition_with_decidable
    Lz A Rz AL (N eL) (N eR) BR k i j c
  change (∑ r : Fin (k + 1), c r • twoMarkerCoefficient D₀ U₀ V₀ r.val i j).reindex e e =
    ∑ f, B f ⊗ₖ twoMarkerMiddleFactor A (N eL) (N eR) f at hB
  have hfirst := reindex_sum_twoMarkerCoefficient g Dphys (WL p) (WR s) k i j c
  rw [hD, hU, hV] at hfirst
  refine ⟨B, ?_⟩
  calc
    (∑ r : Fin (k + 1), c r • twoMarkerCoefficient Dphys (WL p) (WR s) r.val i j).reindex
        (g.trans e) (g.trans e) =
      ((∑ r : Fin (k + 1), c r • twoMarkerCoefficient Dphys (WL p) (WR s) r.val i j).reindex
        g g).reindex e e := by
      ext x y
      rfl
    _ = (∑ r : Fin (k + 1), c r • twoMarkerCoefficient D₀ U₀ V₀ r.val i j).reindex e e := by
      rw [hfirst]
    _ = ∑ f, B f ⊗ₖ Psi f := hB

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

/-- A three-region middle decomposition is a decomposition over the actual
middle and its actual complement, with precisely the same middle family read on
`E`. Only exterior coefficients are pulled back. This closes the regional
coordinate identification in ALVV, arXiv:1602.08828v2,
Proposition 5.7, lines 1324–1333. -/
private theorem exists_regional_exterior_of_threeCut_decomposition
    {Ω ι R : Type*} [DecidableEq Ω] [Fintype ι] [Semiring R]
    (q : ℕ) (T E : Finset Ω) (hTE : Disjoint T E)
    (X : Matrix (Ω → Fin q) (Ω → Fin q) R)
    (V : ι → Matrix (↥((T ∪ E) \ T) → Fin q) (↥((T ∪ E) \ T) → Fin q) R)
    (B : ι → Matrix ((T → Fin q) × ({v // v ∉ T ∪ E} → Fin q))
      ((T → Fin q) × ({v // v ∉ T ∪ E} → Fin q)) R)
    (hX : X.reindex
        ((ManyBody.threeCutEquiv (fun _ ↦ Fin q) (Finset.subset_union_left : T ⊆ T ∪ E)).trans
          (exteriorMiddleEquiv (T → Fin q) (↥((T ∪ E) \ T) → Fin q)
            ({v // v ∉ T ∪ E} → Fin q)))
        ((ManyBody.threeCutEquiv (fun _ ↦ Fin q) (Finset.subset_union_left : T ⊆ T ∪ E)).trans
          (exteriorMiddleEquiv (T → Fin q) (↥((T ∪ E) \ T) → Fin q)
            ({v // v ∉ T ∪ E} → Fin q))) =
        ∑ t, B t ⊗ₖ V t) :
    ∃ M : ι → Matrix ({v // v ∉ E} → Fin q) ({v // v ∉ E} → Fin q) R,
      X = (∑ t, M t ⊗ₖ (V t).submatrix (threeCutMiddleConfigEquiv q T E hTE)
          (threeCutMiddleConfigEquiv q T E hTE)).submatrix
        ((ManyBody.cutEquiv (fun _ : Ω ↦ Fin q) E).trans (Equiv.prodComm _ _))
        ((ManyBody.cutEquiv (fun _ : Ω ↦ Fin q) E).trans (Equiv.prodComm _ _)) := by
  let f := (ManyBody.threeCutEquiv (fun _ ↦ Fin q) (Finset.subset_union_left : T ⊆ T ∪ E)).trans
    (exteriorMiddleEquiv (T → Fin q) (↥((T ∪ E) \ T) → Fin q) ({v // v ∉ T ∪ E} → Fin q))
  let M := fun t ↦ (B t).submatrix (threeCutExteriorConfigEquiv q T E hTE)
    (threeCutExteriorConfigEquiv q T E hTE)
  refine ⟨M, ?_⟩
  ext x y
  have hentry := congrArg (fun Z ↦ Z (f x) (f y)) hX
  change X (f.symm (f x)) (f.symm (f y)) = (∑ t, B t ⊗ₖ V t) (f x) (f y) at hentry
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hentry
  have hx : f x = _ := exteriorMiddle_threeCut_apply q T E hTE x
  have hy : f y = _ := exteriorMiddle_threeCut_apply q T E hTE y
  rw [hx, hy] at hentry
  simpa [M, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply] using hentry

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
  let eM : Fin N ≃ ↥((T ∪ E) \ T) :=
    eE.trans (Equiv.subtypeEquivRight fun _ ↦ by rw [Finset.union_sdiff_cancel_left hTE])
  let f := (ManyBody.threeCutEquiv (fun _ ↦ Fin q)
      (Finset.subset_union_left : T ⊆ T ∪ E)).trans
    (exteriorMiddleEquiv (T → Fin q) (↥((T ∪ E) \ T) → Fin q)
      ({v // v ∉ T ∪ E} → Fin q))
  replace hX : (X.reindex f f).submatrix
      (fun x : ((T → Fin q) × ({v // v ∉ T ∪ E} → Fin q)) × (Fin N → Fin q) ↦
        (x.1, x.2 ∘ eM.symm))
      (fun x : ((T → Fin q) × ({v // v ∉ T ∪ E} → Fin q)) × (Fin N → Fin q) ↦
        (x.1, x.2 ∘ eM.symm)) = ∑ r, B r ⊗ₖ V r := hX
  let Vphys := fun r ↦ (V r).submatrix (fun σ : ↥((T ∪ E) \ T) → Fin q ↦ σ ∘ eM)
    (fun σ : ↥((T ∪ E) \ T) → Fin q ↦ σ ∘ eM)
  have hphys : X.reindex f f = ∑ r, B r ⊗ₖ Vphys r := by
    ext x y
    let xn := (x.1, x.2 ∘ eM)
    let yn := (y.1, y.2 ∘ eM)
    have hx : (x.1, (x.2 ∘ eM) ∘ eM.symm) = x := by
      apply Prod.ext
      · rfl
      · funext v
        simp only [Function.comp_apply, eM.apply_symm_apply]
    have hy : (y.1, (y.2 ∘ eM) ∘ eM.symm) = y := by
      apply Prod.ext
      · rfl
      · funext v
        simp only [Function.comp_apply, eM.apply_symm_apply]
    have hentry := congrArg (fun Z ↦ Z xn yn) hX
    simp only [Matrix.submatrix_apply] at hentry
    change (X.reindex f f) (x.1, (x.2 ∘ eM) ∘ eM.symm)
      (y.1, (y.2 ∘ eM) ∘ eM.symm) = (∑ r, B r ⊗ₖ V r) xn yn at hentry
    rw [hx, hy] at hentry
    simpa only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Vphys,
      Matrix.submatrix_apply, xn, yn] using hentry
  obtain ⟨M, hM⟩ := exists_regional_exterior_of_threeCut_decomposition
    q T E hTE X Vphys B hphys
  exact ⟨M, hM.trans rfl⟩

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
  apply Prod.ext
  · apply Prod.ext
    · funext v
      simp [changingOldConfigEquiv, changingOldExteriorConfigEquiv,
        Equiv.prodCongr, ManyBody.complementUnionEquiv]
    · funext v
      rfl
  · apply Prod.ext
    · funext v
      simp [changingOldConfigEquiv, changingOldMiddleConfigEquiv,
        Equiv.prodCongr, ManyBody.regionUnionEquiv, ManyBody.configurationCongr_apply]
    · funext v
      simp [changingOldConfigEquiv, changingOldMiddleConfigEquiv,
        Equiv.prodCongr, ManyBody.regionUnionEquiv, ManyBody.configurationCongr_apply]

/-- Every new four-region coordinate is the restriction to its actual sites. -/
private theorem changingNewConfigEquiv_apply (E J : Finset V)
    (x : (v : V) → β v) :
    changingNewConfigEquiv β E J x =
      ((fun v : ↥(E \ J) ↦ x v.val, fun v : {v // v ∉ E ∪ J} ↦ x v.val),
        (fun v : ↥(J \ E) ↦ x v.val, fun v : ↥(E ∩ J) ↦ x v.val)) := by
  apply Prod.ext
  · apply Prod.ext
    · funext v
      simp [changingNewConfigEquiv, changingNewExteriorConfigEquiv,
        changingOldExteriorConfigEquiv, Equiv.prodCongr, ManyBody.complementUnionEquiv]
    · funext v
      rfl
  · apply Prod.ext
    · funext v
      simp [changingNewConfigEquiv, changingNewMiddleConfigEquiv,
        changingOldMiddleConfigEquiv, Equiv.prodCongr,
        ManyBody.regionUnionEquiv, ManyBody.configurationCongr_apply]
    · funext v
      simp [changingNewConfigEquiv, changingNewMiddleConfigEquiv,
        changingOldMiddleConfigEquiv, Equiv.prodCongr,
        ManyBody.regionUnionEquiv, ManyBody.configurationCongr_apply]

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
