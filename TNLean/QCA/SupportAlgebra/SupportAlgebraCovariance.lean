/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.QCA.SupportAlgebra.SiteIndexedSupportAlgebra
import QICLean.Algebra.Kronecker.SupportAlgebraCommutant

/-!
# Two-site translation covariance of the site-indexed support algebras

For a translation-covariant star-automorphism of the homogeneous quasi-local observable algebra
with nearest-neighbour propagation, the site-indexed support algebras
\((\mathcal R_y)_{y\in\mathbb Z}\) of `TNLean.QCA.SupportAlgebra.SiteIndexedSupportAlgebra` satisfy
\[
  \tau_2(\mathcal R_y)=\mathcal R_{y+2},
\]
where \(\tau_2\) is translation by two sites of the original chain, that is, by one blocked cell.
In the two parities this reads
\[
  \tau_2(\mathcal R_{2x})=\mathcal R_{2x+2},\qquad
  \tau_2(\mathcal R_{2x+1})=\mathcal R_{2x+3}.
\]
Translation covariance is used only here; the construction of the family itself uses the
star-automorphism and its propagation region alone.

The corresponding one-site formula \(\tau_1(\mathcal R_y)=\mathcal R_{y+1}\) is false in general
and is not asserted anywhere in this file: the even source pair \(E_x=\{2x,2x+1\}\) is carried to
\(E_{x+1}\) by translation by two, while translation by one does not preserve the even pairing at
all. Gross--Nesme--Vogts--Werner give the shift automorphism as an explicit counterexample at
arXiv:0910.3675v2, lines 1267--1268: there the even algebra is a two-site full matrix algebra
while the odd algebra is the scalars, and no translation carries one onto the other. That example
repeats the even subscript on line 1268 where the odd one is meant; the intended reading is used
in this sentence only, and no declaration below refers to the example.

The proof replaces the finite matrix coefficients by their quasi-local compressions. Writing
\(\Gamma\) and \(\Delta\) for the two ordered target regions, the left coefficient of an element
\(V\) of the image algebra at a pair of \(\Delta\)-configurations is
\[
  \sum_{k}\, e_{k i}^{\Delta}\, V\, e_{j k}^{\Delta},
\]
a sum of products taken entirely inside the quasi-local algebra. Both matrix coefficient families
therefore become families of quasi-local elements to which lattice translation applies directly.

**Scope restriction (homogeneous automorphic chain):** as in
`TNLean.QCA.SupportAlgebra.SiteIndexedSupportAlgebra`, the one-site matrix size is the fixed
positive size \(d\) of the present quasi-local algebra, whereas
Gross--Nesme--Vogts--Werner allow it to depend on the site. Their cellular automata are moreover
not assumed translation covariant, so the theorems below are not covariance theorems of that
paper: covariance under translation of the support algebras is supplied by Schumacher--Werner,
quant-ph/0405174, lines 1199--1206 and 1218--1226, and the translation-covariant fixed-\(d\)
setting by Cirac et al., arXiv:1703.09188, lines 2292--2298. Schumacher--Werner state the
translated-support identity for a translation-commuting homomorphism on the cube lattice in
arbitrary dimension with the cubic nearest-neighbour scheme, quant-ph/0405174, lines 309--318 and
920--941; the theorems below treat its one-dimensional invertible case. See the
[Schumacher--Werner covariance scope note](https://sirui-lu.com/TNLean/paper-gaps/sw04_support_covariance_scope.pdf)
and the
[homogeneous-chain scope note](https://sirui-lu.com/TNLean/paper-gaps/gnvw12_site_dependent_adjacent_generation_scope.pdf).

No commutation theorem, matrix-factor classification, adjacent-block generation equality, or
index is proved here.

## Main results

* `Matrix.leftKroneckerEmbed_bipartiteSlice_eq_sum` and
  `Matrix.rightKroneckerEmbed_operatorBlock_eq_sum` express a matrix coefficient of a bipartite
  matrix through compressions by matrix units of the complementary factor.
* `SpinChain.matrixToQuasiLocalObservable_bipartiteSlice_eq_sum` and
  `SpinChain.matrixToQuasiLocalObservable_operatorBlock_eq_sum` are the quasi-local forms of
  those two expressions.
* `SpinChain.translateRegion_evenPair`, `SpinChain.translateRegion_leftPair`, and
  `SpinChain.translateRegion_rightPair` translate the three two-site regions by two sites.
* `SpinChain.PropagatesWithin.embeddedEvenSupportAlgebra_map_quasiLocalTranslation_two` and
  `SpinChain.PropagatesWithin.embeddedOddSupportAlgebra_map_quasiLocalTranslation_two` are the two
  parity formulas.
* `SpinChain.PropagatesWithin.embeddedSupportAlgebra_map_quasiLocalTranslation_two` is the unified
  formula \(\tau_2(\mathcal R_y)=\mathcal R_{y+2}\).

## References

* Schumacher--Werner, quant-ph/0405174, definition `defBBq`, lines 1199--1206, and the
  translated-support calculation, lines 1218--1226.
* Gross--Nesme--Vogts--Werner, arXiv:0910.3675v2, equation `RR2x`, lines 1251--1266, and the shift
  example, lines 1267--1268.
* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:1703.09188, lines 2292--2298 and 2313--2328.
-/

open scoped BigOperators Kronecker

namespace SpinChain

/-! ### Translation of the three two-site regions -/

/-- Translating the even source pair by two sites advances its index:
\(E_x+2=E_{x+1}\).

Source context: this is the blocked-cell shift used by GNVW, arXiv:0910.3675v2,
lines 1251--1266, and by Cirac et al., arXiv:1703.09188, lines 2313--2318. -/
lemma translateRegion_evenPair (x : ℤ) :
    translateRegion 2 (evenPair x) = evenPair (x + 1) := by
  ext y
  simp only [mem_translateRegion, evenPair, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- Translating the left target pair by two sites advances its index:
\(L_x+2=L_{x+1}\).

Source context: GNVW, arXiv:0910.3675v2, lines 1251--1266. -/
lemma translateRegion_leftPair (x : ℤ) :
    translateRegion 2 (leftPair x) = leftPair (x + 1) := by
  ext y
  simp only [mem_translateRegion, leftPair, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- Translating the right target pair by two sites advances its index:
\(P_x+2=P_{x+1}\).

Source context: GNVW, arXiv:0910.3675v2, lines 1251--1266. -/
lemma translateRegion_rightPair (x : ℤ) :
    translateRegion 2 (rightPair x) = rightPair (x + 1) := by
  ext y
  simp only [mem_translateRegion, rightPair, Finset.mem_insert, Finset.mem_singleton]
  omega

/-! ### Quasi-local compressions of the matrix coefficients -/

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

/-- Transporting a finite-region observable along an equality of regions does not change the
quasi-local observable it represents. -/
private lemma quasiLocalObservable_cast {U V : Finset ℤ} (h : U = V) (A : LocalAlgebra α U) :
    quasiLocalObservable α V (h ▸ A) = quasiLocalObservable α U A := by
  subst h
  rfl

omit [Nonempty α] in
/-- Reading the left Kronecker embedding back in the observable algebra of the union gives the
canonical inclusion from the first region. -/
private lemma bipartiteLocalAlgebraEquiv_symm_leftKroneckerEmbed {Γ Δ : Finset ℤ}
    (hΓΔ : Disjoint Γ Δ) (M : Matrix (Config α Γ) (Config α Γ) ℂ) :
    (bipartiteLocalAlgebraEquiv hΓΔ).symm (Matrix.leftKroneckerEmbed M) =
      localInclusion (α := α) Finset.subset_union_left
        (CStarMatrix.ofMatrixStarAlgEquiv M) := by
  rw [StarAlgEquiv.symm_apply_eq]
  exact (bipartiteLocalAlgebraEquiv_localInclusion_left hΓΔ
    (CStarMatrix.ofMatrixStarAlgEquiv M)).symm

omit [Nonempty α] in
/-- Reading the right Kronecker embedding back in the observable algebra of the union gives the
canonical inclusion from the second region. -/
private lemma bipartiteLocalAlgebraEquiv_symm_rightKroneckerEmbed {Γ Δ : Finset ℤ}
    (hΓΔ : Disjoint Γ Δ) (M : Matrix (Config α Δ) (Config α Δ) ℂ) :
    (bipartiteLocalAlgebraEquiv hΓΔ).symm (Matrix.rightKroneckerEmbed M) =
      localInclusion (α := α) Finset.subset_union_right
        (CStarMatrix.ofMatrixStarAlgEquiv M) := by
  rw [StarAlgEquiv.symm_apply_eq]
  exact (bipartiteLocalAlgebraEquiv_localInclusion_right hΓΔ
    (CStarMatrix.ofMatrixStarAlgEquiv M)).symm

/-- In bipartite coordinates for two disjoint regions, the canonical quasi-local copy of a
first-factor matrix coefficient is a sum of compressions by matrix units of the second region.

The first region supplies the left tensor factor and the second the right one, as in GNVW,
arXiv:0910.3675v2, equation `RR2x`, lines 1249--1266. The identity itself is the quasi-local form
of the coefficient family of Schumacher--Werner, quant-ph/0405174, lines 1137--1169; it is not
displayed separately in either source. -/
theorem matrixToQuasiLocalObservable_bipartiteSlice_eq_sum
    {Γ Δ : Finset ℤ} (hΓΔ : Disjoint Γ Δ) (A : LocalAlgebra α (Γ ∪ Δ))
    (i j : Config α Δ) :
    matrixToQuasiLocalObservable α Γ
        (Matrix.bipartiteSlice (bipartiteLocalAlgebraEquiv hΓΔ A) i j) =
      ∑ k : Config α Δ,
        matrixToQuasiLocalObservable α Δ (Matrix.single k i (1 : ℂ)) *
          quasiLocalObservable α (Γ ∪ Δ) A *
          matrixToQuasiLocalObservable α Δ (Matrix.single j k (1 : ℂ)) := by
  have hlocal :
      localInclusion (α := α) Finset.subset_union_left
          (CStarMatrix.ofMatrixStarAlgEquiv
            (Matrix.bipartiteSlice (bipartiteLocalAlgebraEquiv hΓΔ A) i j)) =
        ∑ k : Config α Δ,
          localInclusion (α := α) Finset.subset_union_right
              (CStarMatrix.ofMatrixStarAlgEquiv (Matrix.single k i (1 : ℂ))) * A *
            localInclusion (α := α) Finset.subset_union_right
              (CStarMatrix.ofMatrixStarAlgEquiv (Matrix.single j k (1 : ℂ))) := by
    rw [← bipartiteLocalAlgebraEquiv_symm_leftKroneckerEmbed hΓΔ,
      Matrix.leftKroneckerEmbed_bipartiteSlice_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_mul, bipartiteLocalAlgebraEquiv_symm_rightKroneckerEmbed,
      bipartiteLocalAlgebraEquiv_symm_rightKroneckerEmbed, StarAlgEquiv.symm_apply_apply]
  have hstart : matrixToQuasiLocalObservable α Γ
      (Matrix.bipartiteSlice (bipartiteLocalAlgebraEquiv hΓΔ A) i j) =
      quasiLocalObservable α Γ (CStarMatrix.ofMatrixStarAlgEquiv
        (Matrix.bipartiteSlice (bipartiteLocalAlgebraEquiv hΓΔ A) i j)) := rfl
  rw [hstart,
    ← quasiLocalObservable_localInclusion α (show Γ ⊆ Γ ∪ Δ from Finset.subset_union_left),
    hlocal, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_mul, quasiLocalObservable_localInclusion,
    quasiLocalObservable_localInclusion]
  rfl

/-- In bipartite coordinates for two disjoint regions, the canonical quasi-local copy of a
second-factor matrix coefficient is a sum of compressions by matrix units of the first region.

This is the symmetric counterpart of
`SpinChain.matrixToQuasiLocalObservable_bipartiteSlice_eq_sum` for the coefficient family of GNVW,
arXiv:0910.3675v2, lines 1211--1219. -/
theorem matrixToQuasiLocalObservable_operatorBlock_eq_sum
    {Γ Δ : Finset ℤ} (hΓΔ : Disjoint Γ Δ) (A : LocalAlgebra α (Γ ∪ Δ))
    (i j : Config α Γ) :
    matrixToQuasiLocalObservable α Δ
        (Matrix.operatorBlock (bipartiteLocalAlgebraEquiv hΓΔ A) i j) =
      ∑ k : Config α Γ,
        matrixToQuasiLocalObservable α Γ (Matrix.single k i (1 : ℂ)) *
          quasiLocalObservable α (Γ ∪ Δ) A *
          matrixToQuasiLocalObservable α Γ (Matrix.single j k (1 : ℂ)) := by
  have hlocal :
      localInclusion (α := α) Finset.subset_union_right
          (CStarMatrix.ofMatrixStarAlgEquiv
            (Matrix.operatorBlock (bipartiteLocalAlgebraEquiv hΓΔ A) i j)) =
        ∑ k : Config α Γ,
          localInclusion (α := α) Finset.subset_union_left
              (CStarMatrix.ofMatrixStarAlgEquiv (Matrix.single k i (1 : ℂ))) * A *
            localInclusion (α := α) Finset.subset_union_left
              (CStarMatrix.ofMatrixStarAlgEquiv (Matrix.single j k (1 : ℂ))) := by
    rw [← bipartiteLocalAlgebraEquiv_symm_rightKroneckerEmbed hΓΔ,
      Matrix.rightKroneckerEmbed_operatorBlock_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_mul, bipartiteLocalAlgebraEquiv_symm_leftKroneckerEmbed,
      bipartiteLocalAlgebraEquiv_symm_leftKroneckerEmbed, StarAlgEquiv.symm_apply_apply]
  have hstart : matrixToQuasiLocalObservable α Δ
      (Matrix.operatorBlock (bipartiteLocalAlgebraEquiv hΓΔ A) i j) =
      quasiLocalObservable α Δ (CStarMatrix.ofMatrixStarAlgEquiv
        (Matrix.operatorBlock (bipartiteLocalAlgebraEquiv hΓΔ A) i j)) := rfl
  rw [hstart,
    ← quasiLocalObservable_localInclusion α (show Δ ⊆ Γ ∪ Δ from Finset.subset_union_right),
    hlocal, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_mul, quasiLocalObservable_localInclusion,
    quasiLocalObservable_localInclusion]
  rfl

/-- Translation of a quasi-local observable presented by an ordinary matrix in finite-region
coordinates reindexes that matrix by the configuration translation. -/
private lemma quasiLocalTranslation_matrixToQuasiLocalObservable (a : ℤ) (Θ : Finset ℤ)
    (M : Matrix (Config α Θ) (Config α Θ) ℂ) :
    quasiLocalTranslation α a (matrixToQuasiLocalObservable α Θ M) =
      matrixToQuasiLocalObservable α (translateRegion a Θ)
        (Matrix.reindex (Config.translation α a Θ) (Config.translation α a Θ) M) := by
  rw [matrixToQuasiLocalObservable, StarAlgHom.comp_apply,
    quasiLocalTranslation_quasiLocalObservable, matrixToQuasiLocalObservable,
    StarAlgHom.comp_apply]
  rfl

/-- Translation of a quasi-local matrix unit in finite-region coordinates is the matrix unit at
the translated configurations. -/
private lemma quasiLocalTranslation_matrixToQuasiLocalObservable_single (a : ℤ) (Θ : Finset ℤ)
    (p q : Config α Θ) :
    quasiLocalTranslation α a (matrixToQuasiLocalObservable α Θ (Matrix.single p q (1 : ℂ))) =
      matrixToQuasiLocalObservable α (translateRegion a Θ)
        (Matrix.single (Config.translation α a Θ p) (Config.translation α a Θ q) (1 : ℂ)) := by
  rw [quasiLocalTranslation_matrixToQuasiLocalObservable, Matrix.reindex_apply,
    Matrix.submatrix_single_equiv, Equiv.symm_symm]

/-! ### The quasi-local generator families -/

namespace PropagatesWithin

variable {ω : QuasiLocalAlgebra α ≃⋆ₐ[ℂ] QuasiLocalAlgebra α} {𝓝 : Finset ℤ}

/-- The compressions of the image of the observable algebra on a source region by the matrix
units of a second region.

Taking the second region to be the right target pair gives the generators of the even support
algebra, and taking it to be the left target pair gives those of the odd support algebra. The
remaining target region never enters. -/
private noncomputable def compressionGenerators
    (ω : QuasiLocalAlgebra α ≃⋆ₐ[ℂ] QuasiLocalAlgebra α) (Λ Θ : Finset ℤ) :
    Set (QuasiLocalAlgebra α) :=
  {g | ∃ (B : LocalAlgebra α Λ) (i j : Config α Θ),
    g = ∑ k : Config α Θ,
      matrixToQuasiLocalObservable α Θ (Matrix.single k i (1 : ℂ)) *
        ω (quasiLocalObservable α Λ B) *
        matrixToQuasiLocalObservable α Θ (Matrix.single j k (1 : ℂ))}

/-- The transported finite local image consists of the finite-region observables whose quasi-local
copies are the images of the source observable algebra. -/
private lemma mem_localRestrictionRange_cast (hω : PropagatesWithin ω 𝓝) {Λ U : Finset ℤ}
    (h : regionSumset Λ 𝓝 = U) (A : LocalAlgebra α U) :
    A ∈ h ▸ hω.localRestrictionRange Λ ↔
      ∃ B : LocalAlgebra α Λ,
        ω (quasiLocalObservable α Λ B) = quasiLocalObservable α U A := by
  subst h
  have hmem : A ∈ hω.localRestrictionRange Λ ↔
      ∃ B : LocalAlgebra α Λ, hω.localRestriction Λ B = A := Iff.rfl
  rw [hmem]
  constructor
  · rintro ⟨B, rfl⟩
    exact ⟨B, (hω.quasiLocalObservable_localRestriction Λ B).symm⟩
  · rintro ⟨B, hB⟩
    refine ⟨B, ?_⟩
    apply quasiLocalObservable_injective α (regionSumset Λ 𝓝)
    rw [hω.quasiLocalObservable_localRestriction, hB]

/-- The canonical quasi-local copy of the left support algebra is generated by the quasi-local
compressions of the first-factor coefficients. -/
private theorem map_leftSupportAlgebra_eq_adjoin (hω : PropagatesWithin ω 𝓝)
    (Λ Γ Δ : Finset ℤ) (hΓΔ : Disjoint Γ Δ) (htarget : regionSumset Λ 𝓝 = Γ ∪ Δ) :
    (Matrix.leftSupportAlgebra (hω.bipartiteLocalRestrictionRange Λ Γ Δ hΓΔ htarget)).map
        (matrixToQuasiLocalObservable α Γ) =
      StarAlgebra.adjoin ℂ (compressionGenerators ω Λ Δ) := by
  rw [Matrix.leftSupportAlgebra, StarAlgHom.map_adjoin]
  congr 1
  ext g
  simp only [Set.mem_image, Matrix.leftCoefficientSet, Set.mem_ofPred_eq,
    compressionGenerators, bipartiteLocalRestrictionRange, StarSubalgebra.bipartiteReindex,
    StarSubalgebra.mem_map]
  constructor
  · rintro ⟨M, ⟨X, ⟨A, hA, rfl⟩, i, j, rfl⟩, rfl⟩
    obtain ⟨B, hB⟩ := (hω.mem_localRestrictionRange_cast htarget A).mp hA
    refine ⟨B, i, j, ?_⟩
    rw [show (bipartiteLocalAlgebraEquiv hΓΔ).toStarAlgHom A =
      bipartiteLocalAlgebraEquiv hΓΔ A from rfl,
      matrixToQuasiLocalObservable_bipartiteSlice_eq_sum hΓΔ A i j, hB]
  · rintro ⟨B, i, j, rfl⟩
    refine ⟨Matrix.bipartiteSlice
      (bipartiteLocalAlgebraEquiv hΓΔ (htarget ▸ hω.localRestriction Λ B)) i j,
      ⟨_, ⟨htarget ▸ hω.localRestriction Λ B, ?_, rfl⟩, i, j, rfl⟩, ?_⟩
    · refine (hω.mem_localRestrictionRange_cast htarget _).mpr ⟨B, ?_⟩
      rw [quasiLocalObservable_cast, hω.quasiLocalObservable_localRestriction]
    · rw [matrixToQuasiLocalObservable_bipartiteSlice_eq_sum hΓΔ _ i j,
        quasiLocalObservable_cast, hω.quasiLocalObservable_localRestriction]

/-- The canonical quasi-local copy of the right support algebra is generated by the quasi-local
compressions of the second-factor coefficients. -/
private theorem map_rightSupportAlgebra_eq_adjoin (hω : PropagatesWithin ω 𝓝)
    (Λ Γ Δ : Finset ℤ) (hΓΔ : Disjoint Γ Δ) (htarget : regionSumset Λ 𝓝 = Γ ∪ Δ) :
    (Matrix.rightSupportAlgebra (hω.bipartiteLocalRestrictionRange Λ Γ Δ hΓΔ htarget)).map
        (matrixToQuasiLocalObservable α Δ) =
      StarAlgebra.adjoin ℂ (compressionGenerators ω Λ Γ) := by
  rw [Matrix.rightSupportAlgebra, StarAlgHom.map_adjoin]
  congr 1
  ext g
  simp only [Set.mem_image, Matrix.rightCoefficientSet, Set.mem_ofPred_eq,
    compressionGenerators, bipartiteLocalRestrictionRange, StarSubalgebra.bipartiteReindex,
    StarSubalgebra.mem_map]
  constructor
  · rintro ⟨M, ⟨X, ⟨A, hA, rfl⟩, i, j, rfl⟩, rfl⟩
    obtain ⟨B, hB⟩ := (hω.mem_localRestrictionRange_cast htarget A).mp hA
    refine ⟨B, i, j, ?_⟩
    rw [show (bipartiteLocalAlgebraEquiv hΓΔ).toStarAlgHom A =
      bipartiteLocalAlgebraEquiv hΓΔ A from rfl,
      matrixToQuasiLocalObservable_operatorBlock_eq_sum hΓΔ A i j, hB]
  · rintro ⟨B, i, j, rfl⟩
    refine ⟨Matrix.operatorBlock
      (bipartiteLocalAlgebraEquiv hΓΔ (htarget ▸ hω.localRestriction Λ B)) i j,
      ⟨_, ⟨htarget ▸ hω.localRestriction Λ B, ?_, rfl⟩, i, j, rfl⟩, ?_⟩
    · refine (hω.mem_localRestrictionRange_cast htarget _).mpr ⟨B, ?_⟩
      rw [quasiLocalObservable_cast, hω.quasiLocalObservable_localRestriction]
    · rw [matrixToQuasiLocalObservable_operatorBlock_eq_sum hΓΔ _ i j,
        quasiLocalObservable_cast, hω.quasiLocalObservable_localRestriction]

/-! ### Translation of the generator families -/

/-- A star-automorphism commuting with one lattice translation commutes with it pointwise. -/
private lemma apply_quasiLocalTranslation_of_commute {a : ℤ}
    (hcomm : Commute ω (quasiLocalTranslation α a)) (A : QuasiLocalAlgebra α) :
    ω (quasiLocalTranslation α a A) = quasiLocalTranslation α a (ω A) := by
  simpa only [StarAlgEquiv.mul_apply] using DFunLike.congr_fun hcomm.eq A

/-- Translating one compression produces the corresponding compression for the translated source
and compressing regions. -/
private lemma quasiLocalTranslation_compressionGenerator {a : ℤ}
    (hcomm : Commute ω (quasiLocalTranslation α a)) (Λ Δ : Finset ℤ)
    (B : LocalAlgebra α Λ) (i j : Config α Δ) :
    quasiLocalTranslation α a
        (∑ k : Config α Δ,
          matrixToQuasiLocalObservable α Δ (Matrix.single k i (1 : ℂ)) *
            ω (quasiLocalObservable α Λ B) *
            matrixToQuasiLocalObservable α Δ (Matrix.single j k (1 : ℂ))) =
      ∑ k : Config α (translateRegion a Δ),
        matrixToQuasiLocalObservable α (translateRegion a Δ)
            (Matrix.single k (Config.translation α a Δ i) (1 : ℂ)) *
          ω (quasiLocalObservable α (translateRegion a Λ) (localTranslation α a Λ B)) *
          matrixToQuasiLocalObservable α (translateRegion a Δ)
            (Matrix.single (Config.translation α a Δ j) k (1 : ℂ)) := by
  rw [map_sum, ← Equiv.sum_comp (Config.translation α a Δ)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_mul, quasiLocalTranslation_matrixToQuasiLocalObservable_single,
    quasiLocalTranslation_matrixToQuasiLocalObservable_single,
    ← apply_quasiLocalTranslation_of_commute hcomm,
    quasiLocalTranslation_quasiLocalObservable]

/-- Translation carries the compressions of a source region by a second region to the
compressions of the two translated regions. -/
private theorem image_compressionGenerators {a : ℤ}
    (hcomm : Commute ω (quasiLocalTranslation α a)) (Λ Θ : Finset ℤ) :
    quasiLocalTranslation α a '' compressionGenerators ω Λ Θ =
      compressionGenerators ω (translateRegion a Λ) (translateRegion a Θ) := by
  ext g
  simp only [Set.mem_image, compressionGenerators, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h, ⟨B, i, j, rfl⟩, rfl⟩
    exact ⟨localTranslation α a Λ B, Config.translation α a Θ i, Config.translation α a Θ j,
      quasiLocalTranslation_compressionGenerator hcomm Λ Θ B i j⟩
  · rintro ⟨B, i, j, rfl⟩
    refine ⟨_, ⟨(localTranslation α a Λ).symm B, (Config.translation α a Θ).symm i,
      (Config.translation α a Θ).symm j, rfl⟩, ?_⟩
    rw [quasiLocalTranslation_compressionGenerator hcomm Λ Θ, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, StarAlgEquiv.apply_symm_apply]

/-! ### Two-site covariance -/

/-- Translation by two sites advances the even support algebra by one blocked cell:
\[
  \tau_2(\mathcal R_{2x})=\mathcal R_{2x+2}.
\]

The shift is by two sites of the original chain, that is, by one blocked cell; the corresponding
one-site formula is false in general, as the module docstring records.

Source: Schumacher--Werner, quant-ph/0405174, definition `defBBq`, lines 1199--1206, and the
translated-support calculation, lines 1218--1226, in the homogeneous translation-covariant setting
of Cirac et al., arXiv:1703.09188, lines 2292--2298, for the support algebras of GNVW,
arXiv:0910.3675v2, equation `RR2x`, lines 1251--1266. See the homogeneous-chain scope statement in
the module docstring. -/
theorem embeddedEvenSupportAlgebra_map_quasiLocalTranslation_two
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (hcov : TranslationCovariant ω) (x : ℤ) :
    (embeddedEvenSupportAlgebra hω x).map (quasiLocalTranslation α 2).toStarAlgHom =
      embeddedEvenSupportAlgebra hω (x + 1) := by
  rw [embeddedEvenSupportAlgebra, evenSupportAlgebra, evenPairLocalImage,
    hω.map_leftSupportAlgebra_eq_adjoin, StarAlgHom.map_adjoin,
    show ((quasiLocalTranslation α 2).toStarAlgHom : QuasiLocalAlgebra α → QuasiLocalAlgebra α) =
      quasiLocalTranslation α 2 from rfl,
    image_compressionGenerators (hcov 2), translateRegion_evenPair, translateRegion_rightPair,
    embeddedEvenSupportAlgebra, evenSupportAlgebra, evenPairLocalImage,
    hω.map_leftSupportAlgebra_eq_adjoin]

/-- Translation by two sites advances the odd support algebra by one blocked cell:
\[
  \tau_2(\mathcal R_{2x+1})=\mathcal R_{2x+3}.
\]

The shift is by two sites of the original chain, that is, by one blocked cell; the corresponding
one-site formula is false in general, as the module docstring records.

Source: Schumacher--Werner, quant-ph/0405174, definition `defBBq`, lines 1199--1206, and the
translated-support calculation, lines 1218--1226, in the homogeneous translation-covariant setting
of Cirac et al., arXiv:1703.09188, lines 2292--2298, for the support algebras of GNVW,
arXiv:0910.3675v2, equation `RR2x`, lines 1251--1266. See the homogeneous-chain scope statement in
the module docstring. -/
theorem embeddedOddSupportAlgebra_map_quasiLocalTranslation_two
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (hcov : TranslationCovariant ω) (x : ℤ) :
    (embeddedOddSupportAlgebra hω x).map (quasiLocalTranslation α 2).toStarAlgHom =
      embeddedOddSupportAlgebra hω (x + 1) := by
  rw [embeddedOddSupportAlgebra, oddSupportAlgebra, evenPairLocalImage,
    hω.map_rightSupportAlgebra_eq_adjoin, StarAlgHom.map_adjoin,
    show ((quasiLocalTranslation α 2).toStarAlgHom : QuasiLocalAlgebra α → QuasiLocalAlgebra α) =
      quasiLocalTranslation α 2 from rfl,
    image_compressionGenerators (hcov 2), translateRegion_evenPair, translateRegion_leftPair,
    embeddedOddSupportAlgebra, oddSupportAlgebra, evenPairLocalImage,
    hω.map_rightSupportAlgebra_eq_adjoin]

/-- Two-site translation covariance of the unified site-indexed support-algebra family:
\[
  \tau_2(\mathcal R_y)=\mathcal R_{y+2}\qquad(y\in\mathbb Z).
\]

The displacement is two sites of the original chain, that is, one blocked cell. The one-site
formula \(\tau_1(\mathcal R_y)=\mathcal R_{y+1}\) is false in general and is not asserted; see the
module docstring.

Source: Schumacher--Werner, quant-ph/0405174, definition `defBBq`, lines 1199--1206, and the
translated-support calculation, lines 1218--1226, in the homogeneous translation-covariant setting
of Cirac et al., arXiv:1703.09188, lines 2292--2298, for the support algebras of GNVW,
arXiv:0910.3675v2, equation `RR2x`, lines 1251--1266. GNVW allow site-dependent cell algebras and
assume no translation covariance, so this is not a covariance theorem of that paper. See the
homogeneous-chain scope statement in the module docstring. -/
theorem embeddedSupportAlgebra_map_quasiLocalTranslation_two
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (hcov : TranslationCovariant ω) (y : ℤ) :
    (embeddedSupportAlgebra hω y).map (quasiLocalTranslation α 2).toStarAlgHom =
      embeddedSupportAlgebra hω (y + 2) := by
  obtain ⟨x, hx | hx⟩ := Int.even_or_odd' y
  · subst hx
    rw [embeddedSupportAlgebra_even, show 2 * x + 2 = 2 * (x + 1) by ring,
      embeddedSupportAlgebra_even, embeddedEvenSupportAlgebra_map_quasiLocalTranslation_two hω hcov]
  · subst hx
    rw [embeddedSupportAlgebra_odd, show 2 * x + 1 + 2 = 2 * (x + 1) + 1 by ring,
      embeddedSupportAlgebra_odd, embeddedOddSupportAlgebra_map_quasiLocalTranslation_two hω hcov]

/-- The even parity formula for the unified family:
\[
  \tau_2(\mathcal R_{2x})=\mathcal R_{2x+2}.
\]

Source: as for `SpinChain.PropagatesWithin.embeddedSupportAlgebra_map_quasiLocalTranslation_two`,
with the even index of GNVW, arXiv:0910.3675v2, equation `RR2x`, lines 1261--1266. -/
theorem embeddedSupportAlgebra_map_quasiLocalTranslation_two_even
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (hcov : TranslationCovariant ω) (x : ℤ) :
    (embeddedSupportAlgebra hω (2 * x)).map (quasiLocalTranslation α 2).toStarAlgHom =
      embeddedSupportAlgebra hω (2 * x + 2) :=
  embeddedSupportAlgebra_map_quasiLocalTranslation_two hω hcov (2 * x)

/-- The odd parity formula for the unified family:
\[
  \tau_2(\mathcal R_{2x+1})=\mathcal R_{2x+3}.
\]

Source: as for `SpinChain.PropagatesWithin.embeddedSupportAlgebra_map_quasiLocalTranslation_two`,
with the odd index of GNVW, arXiv:0910.3675v2, equation `RR2x`, lines 1261--1266. -/
theorem embeddedSupportAlgebra_map_quasiLocalTranslation_two_odd
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (hcov : TranslationCovariant ω) (x : ℤ) :
    (embeddedSupportAlgebra hω (2 * x + 1)).map (quasiLocalTranslation α 2).toStarAlgHom =
      embeddedSupportAlgebra hω (2 * x + 3) := by
  have h := embeddedSupportAlgebra_map_quasiLocalTranslation_two hω hcov (2 * x + 1)
  rwa [show 2 * x + 1 + 2 = 2 * x + 3 by ring] at h

end PropagatesWithin

end SpinChain
