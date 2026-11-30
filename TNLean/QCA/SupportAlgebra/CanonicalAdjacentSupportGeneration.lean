/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.QCA.SupportAlgebra.AdjacentSupportGeneration

/-!
# Adjacent generation in the canonical finite matrix coordinates

Faithful finite-region embeddings reflect the derived quasi-local
adjacent-generation equalities. The first equality is stated in the
ordered left/right bipartite matrix algebra, and the second in the common
physical pair, after its canonical equality of regions.

Source: GNVW, arXiv:0910.3675v2, equations AARReven and AARRodd,
source lines 1276--1315.

**Scope restriction (homogeneous chain):** The fixed on-site dimension is
positive. The site-dependent GNVW setting is separate; see
`docs/paper-gaps/gnvw12_site_dependent_adjacent_generation_scope.tex`.
-/

namespace SpinChain
namespace PropagatesWithin

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
  {ω : QuasiLocalAlgebra α ≃⋆ₐ[ℂ] QuasiLocalAlgebra α}

private theorem map_transport_matrixSubalgebra {Λ Γ : Finset ℤ} (h : Λ = Γ)
    (S : StarSubalgebra ℂ (Matrix (Config α Γ) (Config α Γ) ℂ)) :
    (h.symm ▸ S).map (matrixToQuasiLocalObservable α Λ) =
      S.map (matrixToQuasiLocalObservable α Γ) := by
  subst Γ
  rfl

/-- The two actual support algebras fill the common physical-pair matrix
algebra, in the source odd--even order. The equality of regions identifies
the second factor with its canonical copy on that pair; GNVW,
arXiv:0910.3675v2, equation AARRodd, source lines 1306--1315. -/
theorem oddSupportAlgebra_sup_evenSupportAlgebra_eq_top
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) :
    oddSupportAlgebra hω x ⊔
      ((rightPair_eq_leftPair_add_one x).symm ▸ evenSupportAlgebra hω (x + 1)) = ⊤ := by
  let f := matrixToQuasiLocalObservable α (rightPair x)
  have hf : Function.Injective f :=
    (quasiLocalObservable_injective α (rightPair x)).comp
      CStarMatrix.ofMatrixStarAlgEquiv.injective
  apply StarSubalgebra.map_injective hf
  rw [StarSubalgebra.map_sup,
    map_transport_matrixSubalgebra (rightPair_eq_leftPair_add_one x)]
  change embeddedOddSupportAlgebra hω x ⊔ embeddedEvenSupportAlgebra hω (x + 1) =
    (⊤ : StarSubalgebra ℂ (Matrix (Config α (rightPair x)) (Config α (rightPair x)) ℂ)).map f
  rw [adjacentSupportJoin_eq_range_rightPair hω x, ← StarAlgHom.range_eq_map_top]
  ext z
  constructor
  · rintro ⟨A, rfl⟩
    exact ⟨CStarMatrix.ofMatrixStarAlgEquiv.symm A, by
      change quasiLocalObservable α (rightPair x)
        (CStarMatrix.ofMatrixStarAlgEquiv (CStarMatrix.ofMatrixStarAlgEquiv.symm A)) = _
      rw [StarAlgEquiv.apply_symm_apply]
      rfl⟩
  · rintro ⟨A, rfl⟩
    exact ⟨CStarMatrix.ofMatrixStarAlgEquiv A, rfl⟩

/-- The actual finite image maps to the automorphic image of its source
pair under the faithful canonical bipartite embedding. Source: GNVW,
arXiv:0910.3675v2, local image before AARReven, lines 1251--1287. -/
theorem evenPairLocalImage_map_bipartiteMatrixToQuasiLocalObservable
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) :
    (evenPairLocalImage hω x).map
      (bipartiteMatrixToQuasiLocalObservable (disjoint_leftPair_rightPair x)) =
        (ω.toStarAlgHom.comp (quasiLocalObservable α (evenPair x))).range := by
  let hdisj := disjoint_leftPair_rightPair x
  let htarget := regionSumset_evenPair x
  let e := bipartiteLocalAlgebraEquiv (α := α) hdisj
  ext z
  constructor
  · rintro ⟨X, hX, rfl⟩
    rw [evenPairLocalImage, bipartiteLocalRestrictionRange,
      StarSubalgebra.bipartiteReindex] at hX
    obtain ⟨b, hb, rfl⟩ := StarSubalgebra.mem_map.mp hX
    obtain ⟨A, hA⟩ := (mem_transport_localRestrictionRange_iff hω htarget b).mp hb
    refine ⟨A, ?_⟩
    change ω (quasiLocalObservable α (evenPair x) A) =
      quasiLocalObservable α (leftPair x ∪ rightPair x)
        (e.symm (bipartiteLocalAlgebraEquiv hdisj b))
    rw [StarAlgEquiv.symm_apply_apply, hA]
    exact (quasiLocalObservable_transport_localRestriction hω htarget A).symm
  · rintro ⟨A, rfl⟩
    let b := htarget ▸ hω.localRestriction (evenPair x) A
    refine ⟨e b, ?_, ?_⟩
    · rw [evenPairLocalImage, bipartiteLocalRestrictionRange,
        StarSubalgebra.bipartiteReindex]
      apply StarSubalgebra.mem_map.mpr
      refine ⟨b, ?_, rfl⟩
      exact (mem_transport_localRestrictionRange_iff hω htarget b).mpr ⟨A, rfl⟩
    · change quasiLocalObservable α (leftPair x ∪ rightPair x) (e.symm (e b)) =
        ω (quasiLocalObservable α (evenPair x) A)
      rw [StarAlgEquiv.symm_apply_apply]
      exact quasiLocalObservable_transport_localRestriction hω htarget A

/-- The finite local image is the join of the ordered left and right
support factors in canonical bipartite coordinates. This is an equality
of bundled star-subalgebras, rather than only their underlying subspaces;
GNVW, arXiv:0910.3675v2, equation AARReven, source lines 1276--1287. -/
theorem evenPairLocalImage_eq_sup_supportAlgebra
    (hω : PropagatesWithin ω (Finset.Icc (-1) 1)) (x : ℤ) :
    evenPairLocalImage hω x =
      (evenSupportAlgebra hω x).map
        (Matrix.leftKroneckerEmbed (n := Config α (rightPair x))) ⊔
      (oddSupportAlgebra hω x).map
        (Matrix.rightKroneckerEmbed (m := Config α (leftPair x))) := by
  classical
  let hdisj := disjoint_leftPair_rightPair x
  let φ := bipartiteMatrixToQuasiLocalObservable (α := α) hdisj
  have hφ : Function.Injective φ := bipartiteMatrixToQuasiLocalObservable_injective hdisj
  have hleft : φ.comp (Matrix.leftKroneckerEmbed (n := Config α (rightPair x))) =
      matrixToQuasiLocalObservable α (leftPair x) :=
    StarAlgHom.ext (bipartiteMatrixToQuasiLocalObservable_leftKroneckerEmbed hdisj)
  have hright : φ.comp (Matrix.rightKroneckerEmbed (m := Config α (leftPair x))) =
      matrixToQuasiLocalObservable α (rightPair x) :=
    StarAlgHom.ext (bipartiteMatrixToQuasiLocalObservable_rightKroneckerEmbed hdisj)
  have himage := evenPairLocalImage_map_bipartiteMatrixToQuasiLocalObservable hω x
  apply StarSubalgebra.map_injective hφ
  rw [StarSubalgebra.map_sup, StarSubalgebra.map_map, StarSubalgebra.map_map, hleft, hright,
    himage, range_image_evenPair_eq_adjacentSupportJoin hω x]
  rfl

end PropagatesWithin
end SpinChain
