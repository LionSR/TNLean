/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.QCA.Automorphism.FinitePropagation
import QICLean.Algebra.Kronecker.SupportAlgebraCommutant
import TNLean.QCA.QuasiLocal.SiteQuasiLocalCommutant
import Mathlib.Analysis.CStarAlgebra.Hom
import QICLean.ManyBody.Sites.CutMatrix

/-!
# Pair-blocking geometry, even-pair generation, and matrix-coefficient compressions on \(\mathbb Z\)

This module gathers the pure finite-region pair geometry on \(\mathbb Z\)
(\(E_x = \{2x, 2x+1\}\), \(L_x = \{2x-1, 2x\}\), \(P_x = \{2x+1, 2x+2\}\), parity-indexed
support regions, and disjointness/translation identities) together with:

* `SpinSystem` even-pair algebraic generation, uniqueness of continuous star-homomorphisms, and
  commutation-by-even-pairs for arbitrary site-dependent alphabets `X : ℤ → Type*`.
* General bipartite matrix-coefficient compression identities
  (`matrixToQuasiLocalObservable_bipartiteSlice_eq_sum`,
  `matrixToQuasiLocalObservable_operatorBlock_eq_sum`) for arbitrary `(V, X)`.
* The `SiteDependentChain` `abbrev` specialization of `SpinSystem` to `X y = Fin (d y)`.

## References

* Gross--Nesme--Vogts--Werner, arXiv:0910.3675v2, Sections 5.2 and 7.2, lines 557--608 and
  1211--1287.
* Schumacher--Werner, quant-ph/0405174, Lemma `lem:localrule`, lines 331--365, and Section 4.3,
  lines 1137--1194.
-/

@[expose] public section

open scoped BigOperators ComplexOrder Kronecker

namespace SpinChain

open SpinSystem

/-! ### Adjacent two-site regions on \(\mathbb Z\) -/

/-- The even source pair \(E_x = \{2x, 2x+1\}\).
Source context: GNVW, arXiv:0910.3675v2, equation `RR2x`, lines 1251--1266. -/
def evenPair (x : ℤ) : Finset ℤ :=
  {2 * x, 2 * x + 1}

/-- The left target pair \(L_x = \{2x-1, 2x\}\).
Source context: GNVW, arXiv:0910.3675v2, equation `RR2x`, lines 1251--1266. -/
def leftPair (x : ℤ) : Finset ℤ :=
  {2 * x - 1, 2 * x}

/-- The right target pair \(P_x = \{2x+1, 2x+2\}\).
Source context: GNVW, arXiv:0910.3675v2, equation `RR2x`, lines 1251--1266. -/
def rightPair (x : ℤ) : Finset ℤ :=
  {2 * x + 1, 2 * x + 2}

/-- The nearest-neighbour enlargement of \(E_x\) is the ordered union \(L_x \cup P_x\). -/
lemma regionSumset_evenPair (x : ℤ) :
    regionSumset (evenPair x) (Finset.Icc (-1) 1) = leftPair x ∪ rightPair x := by
  ext y
  simp only [mem_regionSumset, evenPair, leftPair, rightPair, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_union, Finset.mem_Icc]
  constructor
  · rintro ⟨j, hj, a, ha, rfl⟩
    rcases hj with rfl | rfl <;> omega
  · rintro ((rfl | rfl) | rfl | rfl)
    · exact ⟨2 * x, Or.inl rfl, -1, by omega⟩
    · exact ⟨2 * x, Or.inl rfl, 0, by omega⟩
    · exact ⟨2 * x, Or.inl rfl, 1, by omega⟩
    · exact ⟨2 * x + 1, Or.inr rfl, 1, by omega⟩

/-- The two target pairs \(L_x\) and \(P_x\) are disjoint. -/
lemma disjoint_leftPair_rightPair (x : ℤ) : Disjoint (leftPair x) (rightPair x) := by
  rw [Finset.disjoint_left]
  intro a haL haR
  simp only [leftPair, rightPair, Finset.mem_insert, Finset.mem_singleton] at haL haR
  omega

/-- The right target pair of \(E_x\) is the left target pair of \(E_{x+1}\): \(P_x = L_{x+1}\). -/
lemma rightPair_eq_leftPair_add_one (x : ℤ) : rightPair x = leftPair (x + 1) := by
  ext y
  simp only [rightPair, leftPair, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- Translating \(E_x\) by two sites advances its index: \(E_x + 2 = E_{x+1}\). -/
lemma translateRegion_evenPair (x : ℤ) :
    translateRegion 2 (evenPair x) = evenPair (x + 1) := by
  ext y
  simp only [mem_translateRegion, evenPair, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- Translating \(L_x\) by two sites advances its index: \(L_x + 2 = L_{x+1}\). -/
lemma translateRegion_leftPair (x : ℤ) :
    translateRegion 2 (leftPair x) = leftPair (x + 1) := by
  ext y
  simp only [mem_translateRegion, leftPair, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- Translating \(P_x\) by two sites advances its index: \(P_x + 2 = P_{x+1}\). -/
lemma translateRegion_rightPair (x : ℤ) :
    translateRegion 2 (rightPair x) = rightPair (x + 1) := by
  ext y
  simp only [mem_translateRegion, rightPair, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- The three target pairs \(L_x, P_x, P_{x+1}\) are pairwise disjoint. -/
lemma disjoint_leftPair_union_rightPair_rightPair_add_one (x : ℤ) :
    Disjoint (leftPair x ∪ rightPair x) (rightPair (x + 1)) := by
  rw [Finset.disjoint_left]
  intro i hi hj
  simp only [leftPair, rightPair, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton] at hi hj
  omega

/-- The common target of two consecutive finite images is the six-site region
\(\{2x-1, 2x, 2x+1, 2x+2, 2x+3, 2x+4\}\). -/
lemma leftPair_union_rightPair_union_rightPair_add_one (x : ℤ) :
    (leftPair x ∪ rightPair x) ∪ rightPair (x + 1) =
      {2 * x - 1, 2 * x, 2 * x + 1, 2 * x + 2, 2 * x + 3, 2 * x + 4} := by
  ext i
  simp only [leftPair, rightPair, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton]
  omega

/-- Distinct even pairs are disjoint. -/
lemma disjoint_evenPair_of_ne {x y : ℤ} (hxy : x ≠ y) :
    Disjoint (evenPair x) (evenPair y) := by
  rw [Finset.disjoint_left]
  intro a hax hay
  simp only [evenPair, Finset.mem_insert, Finset.mem_singleton] at hax hay
  omega

/-- Every finite integer region is covered by finitely many even pairs. -/
lemma subset_biUnion_evenPair (Λ : Finset ℤ) :
    Λ ⊆ (Λ.image fun i ↦ i / 2).biUnion evenPair := by
  intro i hi
  refine Finset.mem_biUnion.mpr ⟨i / 2, Finset.mem_image_of_mem _ hi, ?_⟩
  simp only [evenPair, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- Parity-indexed physical support region: \(L_{y/2}\) for even \(y\) and \(P_{y/2}\) for
odd \(y\). -/
def supportRegion (y : ℤ) : Finset ℤ :=
  if y % 2 = 0 then leftPair (y / 2) else rightPair (y / 2)

@[simp]
lemma supportRegion_even (x : ℤ) : supportRegion (2 * x) = leftPair x := by
  simp [supportRegion]

@[simp]
lemma supportRegion_odd (x : ℤ) : supportRegion (2 * x + 1) = rightPair x := by
  rw [supportRegion]
  simp only [Int.mul_add_emod_self_left, Int.one_emod_two, one_ne_zero, ↓reduceIte]
  congr 1; omega

/-- For distinct indices, physical support regions are disjoint except for the consecutive
odd--even pair, in either order. -/
theorem supportRegion_disjoint_or_consecutive {y z : ℤ} (hyz : y ≠ z) :
    Disjoint (supportRegion y) (supportRegion z) ∨
      (∃ x, y = 2 * x + 1 ∧ z = 2 * x + 2) ∨
      ∃ x, z = 2 * x + 1 ∧ y = 2 * x + 2 := by
  have hLL : ∀ {a b : ℤ}, a ≠ b → Disjoint (leftPair a) (leftPair b) := fun h ↦ by
    rw [Finset.disjoint_left]; intro i ha hb
    simp only [leftPair, Finset.mem_insert, Finset.mem_singleton] at ha hb; omega
  have hRR : ∀ {a b : ℤ}, a ≠ b → Disjoint (rightPair a) (rightPair b) := fun h ↦ by
    rw [Finset.disjoint_left]; intro i ha hb
    simp only [rightPair, Finset.mem_insert, Finset.mem_singleton] at ha hb; omega
  have hLR : ∀ {a b : ℤ}, a ≠ b + 1 → Disjoint (leftPair a) (rightPair b) := fun h ↦ by
    rw [Finset.disjoint_left]; intro i ha hb
    simp only [leftPair, rightPair, Finset.mem_insert, Finset.mem_singleton] at ha hb; omega
  by_cases hy : y % 2 = 0 <;> by_cases hz : z % 2 = 0
  · have hy' : y = 2 * (y / 2) := by omega
    have hz' : z = 2 * (z / 2) := by omega
    left; rw [hy', hz', supportRegion_even, supportRegion_even]; exact hLL (by omega)
  · have hy' : y = 2 * (y / 2) := by omega
    have hz' : z = 2 * (z / 2) + 1 := by omega
    by_cases h : y / 2 = z / 2 + 1
    · right; right; exact ⟨z / 2, hz', by omega⟩
    · left; rw [hy', hz', supportRegion_even, supportRegion_odd]; exact hLR h
  · have hy' : y = 2 * (y / 2) + 1 := by omega
    have hz' : z = 2 * (z / 2) := by omega
    by_cases h : z / 2 = y / 2 + 1
    · right; left; exact ⟨y / 2, hy', by omega⟩
    · left; rw [hy', hz', supportRegion_odd, supportRegion_even]; exact (hLR h).symm
  · have hy' : y = 2 * (y / 2) + 1 := by omega
    have hz' : z = 2 * (z / 2) + 1 := by omega
    left; rw [hy', hz', supportRegion_odd, supportRegion_odd]; exact hRR (by omega)

end SpinChain

namespace SpinSystem

/-! ### Even-pair generation and commutation on `SpinSystem` (`V = ℤ`) -/

section EvenPairGeneration

/-- Two-site configuration count `|X a| * |X b|` for distinct sites `a ≠ b`. -/
theorem card_regionConfig_pair {V : Type*} [DecidableEq V]
    (X : V → Type*) [∀ v, Fintype (X v)] {a b : V} (hab : a ≠ b) :
    Fintype.card (ManyBody.RegionConfig X ({a, b} : Finset V)) =
      Fintype.card (X a) * Fintype.card (X b) := by
  rw [ManyBody.card_regionConfig, Finset.prod_pair hab]

/-- The even pairs meeting a finite set of pair labels generate no more than the join of all
even-pair algebras. -/
theorem range_localObservable_biUnion_evenPair_le
    (X : ℤ → Type*) [∀ y, Fintype (X y)] [∀ y, DecidableEq (X y)] (S : Finset ℤ) :
    (localObservable X (S.biUnion SpinChain.evenPair)).range ≤
      ⨆ x : ℤ, (localObservable X (SpinChain.evenPair x)).range := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.biUnion_empty]
    exact (range_localObservable_mono X (Finset.empty_subset (SpinChain.evenPair 0))).trans
      (le_iSup (fun x : ℤ ↦ (localObservable X (SpinChain.evenPair x)).range) 0)
  | @insert x₀ S' hx₀ ih =>
    have hdisj : Disjoint (SpinChain.evenPair x₀) (S'.biUnion SpinChain.evenPair) := by
      rw [Finset.disjoint_biUnion_right]
      exact fun y hy ↦ SpinChain.disjoint_evenPair_of_ne (by rintro rfl; exact hx₀ hy)
    rw [Finset.biUnion_insert, range_localObservable_union X hdisj]
    exact sup_le (le_iSup (fun x : ℤ ↦ (localObservable X (SpinChain.evenPair x)).range) x₀) ih

/-- The even-pair algebras \(\mathcal A_{E_x}\) generate \(\mathcal A_{\mathrm{loc}}(X)\)
(GNVW, arXiv:0910.3675v2, lines 592--596 and 1252--1256). -/
theorem iSup_range_localObservable_evenPair
    (X : ℤ → Type*) [∀ y, Fintype (X y)] [∀ y, DecidableEq (X y)] :
    (⨆ x : ℤ, (localObservable X (SpinChain.evenPair x)).range) = ⊤ := by
  refine eq_top_iff.mpr fun z _ ↦ ?_
  obtain ⟨Λ, a, rfl⟩ := DirectLimit.exists_eq_mk (localAlgebraMap X) z
  exact range_localObservable_biUnion_evenPair_le X _
    (range_localObservable_mono X (SpinChain.subset_biUnion_evenPair Λ) ⟨a, rfl⟩)

/-- Continuous star-algebra homomorphisms on `QuasiLocalAlgebra X` are determined by their values
on every physical even pair (Schumacher--Werner, Lemma `lem:localrule`, lines 341--365). -/
theorem quasiLocalStarAlgHom_ext_evenPair
    {X : ℤ → Type*} [∀ y, Fintype (X y)] [∀ y, DecidableEq (X y)] [∀ y, Nonempty (X y)]
    (f g : QuasiLocalAlgebra X →⋆ₐ[ℂ] QuasiLocalAlgebra X)
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ (x : ℤ) (A : LocalAlgebra X (SpinChain.evenPair x)),
      f (quasiLocalObservable X (SpinChain.evenPair x) A) =
        g (quasiLocalObservable X (SpinChain.evenPair x) A)) : f = g := by
  let S := StarAlgHom.equalizer (f.comp (algebraicToQuasiLocal X))
    (g.comp (algebraicToQuasiLocal X))
  have hle : (⨆ x : ℤ, (localObservable X (SpinChain.evenPair x)).range) ≤ S := by
    refine iSup_le fun x ↦ ?_
    rintro _ ⟨A, rfl⟩
    exact h x A
  have hlocal (A : AlgebraicLocalAlgebra X) :
      f (algebraicToQuasiLocal X A) = g (algebraicToQuasiLocal X A) :=
    hle (by rw [iSup_range_localObservable_evenPair]; exact StarSubalgebra.mem_top)
  exact DFunLike.coe_injective (UniformSpace.Completion.ext hf hg hlocal)

/-- Commutation with the automorphic images of all even-pair algebras implies global commutation
(GNVW, arXiv:0910.3675v2, Section 7.2, lines 1276--1287). -/
theorem commute_of_forall_commute_image_evenPair
    {X : ℤ → Type*} [∀ y, Fintype (X y)] [∀ y, DecidableEq (X y)] [∀ y, Nonempty (X y)]
    (ω : QuasiLocalAlgebra X ≃⋆ₐ[ℂ] QuasiLocalAlgebra X) {z : QuasiLocalAlgebra X}
    (hz : ∀ x : ℤ, ∀ A : LocalAlgebra X (SpinChain.evenPair x),
      Commute z (ω (quasiLocalObservable X (SpinChain.evenPair x) A)))
    (a : QuasiLocalAlgebra X) : Commute z a := by
  let C := StarSubalgebra.centralizer ℂ ({z} : Set (QuasiLocalAlgebra X))
  have hle : (⨆ x : ℤ, (localObservable X (SpinChain.evenPair x)).range) ≤
      C.comap (ω.toStarAlgHom.comp (algebraicToQuasiLocal X)) := by
    refine iSup_le fun x _ ⟨A, hA⟩ ↦ ?_
    rw [← hA]; change ω (quasiLocalObservable X (SpinChain.evenPair x) A) ∈ C
    rw [StarSubalgebra.mem_centralizer_iff]; rintro g rfl
    have hstar := congrArg star (hz x (star A)).eq
    simp only [map_star, star_mul, star_star] at hstar
    exact ⟨(hz x A).eq, hstar.symm⟩
  have hlocal (A : AlgebraicLocalAlgebra X) : ω (algebraicToQuasiLocal X A) ∈ C :=
    hle (by rw [iSup_range_localObservable_evenPair]; exact StarSubalgebra.mem_top)
  have hclosedC : IsClosed (C : Set (QuasiLocalAlgebra X)) := by
    rw [show C = StarSubalgebra.centralizer ℂ ({z} : Set (QuasiLocalAlgebra X)) from rfl,
      StarSubalgebra.coe_centralizer]
    exact Set.isClosed_centralizer _
  have hcont : Continuous (ω : QuasiLocalAlgebra X → QuasiLocalAlgebra X) :=
    (NonUnitalStarAlgHom.isometry ω.toStarAlgHom ω.injective).continuous
  have ha : a ∈ C := by
    simpa only [StarAlgEquiv.apply_symm_apply] using
      isClosed_property (denseRange_algebraicToQuasiLocal X)
        (p := fun x ↦ ω x ∈ C) (hclosedC.preimage hcont) hlocal (ω.symm a)
  exact ((StarSubalgebra.mem_centralizer_iff ℂ).mp ha z rfl).1

end EvenPairGeneration

/-! ### Quasi-local compressions of bipartite matrix coefficients -/

section MatrixCoefficientCompressions

variable {V : Type*} [DecidableEq V]
  {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)]

omit [∀ v, Nonempty (X v)] in
private lemma bipartiteLocalAlgebraEquiv_symm_leftKroneckerEmbed {Γ Δ : Finset V}
    (hΓΔ : Disjoint Γ Δ) (M : Matrix (ManyBody.RegionConfig X Γ) (ManyBody.RegionConfig X Γ) ℂ) :
    (bipartiteLocalAlgebraEquiv (X := X) hΓΔ).symm (Matrix.leftKroneckerEmbed M) =
      localInclusion (X := X) Finset.subset_union_left (CStarMatrix.ofMatrixStarAlgEquiv M) := by
  rw [StarAlgEquiv.symm_apply_eq]
  exact (bipartiteLocalAlgebraEquiv_localInclusion_left (X := X) hΓΔ
    (CStarMatrix.ofMatrixStarAlgEquiv M)).symm

omit [∀ v, Nonempty (X v)] in
private lemma bipartiteLocalAlgebraEquiv_symm_rightKroneckerEmbed {Γ Δ : Finset V}
    (hΓΔ : Disjoint Γ Δ) (M : Matrix (ManyBody.RegionConfig X Δ) (ManyBody.RegionConfig X Δ) ℂ) :
    (bipartiteLocalAlgebraEquiv (X := X) hΓΔ).symm (Matrix.rightKroneckerEmbed M) =
      localInclusion (X := X) Finset.subset_union_right (CStarMatrix.ofMatrixStarAlgEquiv M) := by
  rw [StarAlgEquiv.symm_apply_eq]
  exact (bipartiteLocalAlgebraEquiv_localInclusion_right (X := X) hΓΔ
    (CStarMatrix.ofMatrixStarAlgEquiv M)).symm

/-- In bipartite coordinates for two disjoint regions, the canonical quasi-local copy of a
first-factor matrix coefficient is a sum of compressions by matrix units of the second region. -/
theorem matrixToQuasiLocalObservable_bipartiteSlice_eq_sum
    {Γ Δ : Finset V} (hΓΔ : Disjoint Γ Δ) (A : LocalAlgebra X (Γ ∪ Δ))
    (i j : ManyBody.RegionConfig X Δ) :
    matrixToQuasiLocalObservable X Γ
        (Matrix.bipartiteSlice (bipartiteLocalAlgebraEquiv (X := X) hΓΔ A) i j) =
      ∑ k : ManyBody.RegionConfig X Δ,
        matrixToQuasiLocalObservable X Δ (Matrix.single k i (1 : ℂ)) *
          quasiLocalObservable X (Γ ∪ Δ) A *
          matrixToQuasiLocalObservable X Δ (Matrix.single j k (1 : ℂ)) := by
  have hlocal :
      localInclusion (X := X) Finset.subset_union_left
          (CStarMatrix.ofMatrixStarAlgEquiv
            (Matrix.bipartiteSlice (bipartiteLocalAlgebraEquiv (X := X) hΓΔ A) i j)) =
        ∑ k : ManyBody.RegionConfig X Δ,
          localInclusion (X := X) Finset.subset_union_right
              (CStarMatrix.ofMatrixStarAlgEquiv (Matrix.single k i (1 : ℂ))) * A *
            localInclusion (X := X) Finset.subset_union_right
              (CStarMatrix.ofMatrixStarAlgEquiv (Matrix.single j k (1 : ℂ))) := by
    rw [← bipartiteLocalAlgebraEquiv_symm_leftKroneckerEmbed hΓΔ,
      Matrix.leftKroneckerEmbed_bipartiteSlice_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_mul, bipartiteLocalAlgebraEquiv_symm_rightKroneckerEmbed,
      bipartiteLocalAlgebraEquiv_symm_rightKroneckerEmbed, StarAlgEquiv.symm_apply_apply]
  have hstart : matrixToQuasiLocalObservable X Γ
      (Matrix.bipartiteSlice (bipartiteLocalAlgebraEquiv (X := X) hΓΔ A) i j) =
      quasiLocalObservable X Γ (CStarMatrix.ofMatrixStarAlgEquiv
        (Matrix.bipartiteSlice (bipartiteLocalAlgebraEquiv (X := X) hΓΔ A) i j)) := rfl
  rw [hstart,
    ← quasiLocalObservable_localInclusion X (show Γ ⊆ Γ ∪ Δ from Finset.subset_union_left),
    hlocal, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_mul, quasiLocalObservable_localInclusion, quasiLocalObservable_localInclusion]
  rfl

/-- In bipartite coordinates for two disjoint regions, the canonical quasi-local copy of a
second-factor matrix coefficient is a sum of compressions by matrix units of the first region. -/
theorem matrixToQuasiLocalObservable_operatorBlock_eq_sum
    {Γ Δ : Finset V} (hΓΔ : Disjoint Γ Δ) (A : LocalAlgebra X (Γ ∪ Δ))
    (i j : ManyBody.RegionConfig X Γ) :
    matrixToQuasiLocalObservable X Δ
        (Matrix.operatorBlock (bipartiteLocalAlgebraEquiv (X := X) hΓΔ A) i j) =
      ∑ k : ManyBody.RegionConfig X Γ,
        matrixToQuasiLocalObservable X Γ (Matrix.single k i (1 : ℂ)) *
          quasiLocalObservable X (Γ ∪ Δ) A *
          matrixToQuasiLocalObservable X Γ (Matrix.single j k (1 : ℂ)) := by
  have hlocal :
      localInclusion (X := X) Finset.subset_union_right
          (CStarMatrix.ofMatrixStarAlgEquiv
            (Matrix.operatorBlock (bipartiteLocalAlgebraEquiv (X := X) hΓΔ A) i j)) =
        ∑ k : ManyBody.RegionConfig X Γ,
          localInclusion (X := X) Finset.subset_union_left
              (CStarMatrix.ofMatrixStarAlgEquiv (Matrix.single k i (1 : ℂ))) * A *
            localInclusion (X := X) Finset.subset_union_left
              (CStarMatrix.ofMatrixStarAlgEquiv (Matrix.single j k (1 : ℂ))) := by
    rw [← bipartiteLocalAlgebraEquiv_symm_rightKroneckerEmbed hΓΔ,
      Matrix.rightKroneckerEmbed_operatorBlock_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_mul, bipartiteLocalAlgebraEquiv_symm_leftKroneckerEmbed,
      bipartiteLocalAlgebraEquiv_symm_leftKroneckerEmbed, StarAlgEquiv.symm_apply_apply]
  have hstart : matrixToQuasiLocalObservable X Δ
      (Matrix.operatorBlock (bipartiteLocalAlgebraEquiv (X := X) hΓΔ A) i j) =
      quasiLocalObservable X Δ (CStarMatrix.ofMatrixStarAlgEquiv
        (Matrix.operatorBlock (bipartiteLocalAlgebraEquiv (X := X) hΓΔ A) i j)) := rfl
  rw [hstart,
    ← quasiLocalObservable_localInclusion X (show Δ ⊆ Γ ∪ Δ from Finset.subset_union_right),
    hlocal, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_mul, quasiLocalObservable_localInclusion, quasiLocalObservable_localInclusion]
  rfl

end MatrixCoefficientCompressions

end SpinSystem

/-! ### Site-dependent specialization of `SpinSystem` (`X y = Fin (d y)`) -/

namespace SiteDependentChain

/-- Spin configurations on \(\Lambda \subset \mathbb Z\) with site-dependent sizes \(d(y)\). -/
abbrev Config (d : ℤ → ℕ) (Λ : Finset ℤ) :=
  ManyBody.RegionConfig (fun y : ℤ ↦ Fin (d y)) Λ

/-- Finite-region observable C⋆-algebra \(\mathcal A_\Lambda\) for site-dependent dimensions. -/
abbrev LocalAlgebra (d : ℤ → ℕ) (Λ : Finset ℤ) :=
  SpinSystem.LocalAlgebra (fun y : ℤ ↦ Fin (d y)) Λ

/-- Finite-region Hilbert-space dimension \(\prod_{y \in \Lambda} d(y)\). -/
theorem card_config (d : ℤ → ℕ) (Λ : Finset ℤ) :
    Fintype.card (Config d Λ) = ∏ y ∈ Λ, d y := by
  simpa only [Fintype.card_fin] using
    ManyBody.card_regionConfig (X := fun y : ℤ ↦ Fin (d y)) Λ

/-- Two-site configuration count \(d(a) d(b)\) for distinct sites \(a \ne b\). -/
theorem card_config_pair (d : ℤ → ℕ) {a b : ℤ} (hab : a ≠ b) :
    Fintype.card (Config d ({a, b} : Finset ℤ)) = d a * d b := by
  rw [card_config, Finset.prod_pair hab]

/-- Algebraic local observable algebra \(\mathcal A_{\mathrm{loc}}(d)\). -/
abbrev AlgebraicLocalAlgebra (d : ℤ → ℕ) :=
  SpinSystem.AlgebraicLocalAlgebra (fun y : ℤ ↦ Fin (d y))

/-- Canonical inclusion \(\mathcal A_\Lambda \hookrightarrow \mathcal A_{\mathrm{loc}}(d)\). -/
noncomputable abbrev localObservable (d : ℤ → ℕ) (Λ : Finset ℤ) :
    LocalAlgebra d Λ →⋆ₐ[ℂ] AlgebraicLocalAlgebra d :=
  SpinSystem.localObservable (fun y : ℤ ↦ Fin (d y)) Λ

/-- Quasi-local C⋆-algebra \(\mathcal A(d)\) with site-dependent cell dimensions \(d(y)\). -/
abbrev QuasiLocalAlgebra (d : ℤ → ℕ) [∀ y, NeZero (d y)] :=
  SpinSystem.QuasiLocalAlgebra (fun y : ℤ ↦ Fin (d y))

/-- Canonical isometric inclusion \(\mathcal A_\Lambda \hookrightarrow \mathcal A(d)\). -/
noncomputable abbrev quasiLocalObservable (d : ℤ → ℕ) [∀ y, NeZero (d y)] (Λ : Finset ℤ) :
    LocalAlgebra d Λ →⋆ₐ[ℂ] QuasiLocalAlgebra d :=
  SpinSystem.quasiLocalObservable (fun y : ℤ ↦ Fin (d y)) Λ

/-- Canonical embedding of plain finite-region matrices into \(\mathcal A(d)\). -/
noncomputable abbrev matrixToQuasiLocalObservable (d : ℤ → ℕ) [∀ y, NeZero (d y)] (Λ : Finset ℤ) :
    Matrix (Config d Λ) (Config d Λ) ℂ →⋆ₐ[ℂ] QuasiLocalAlgebra d :=
  SpinSystem.matrixToQuasiLocalObservable (fun y : ℤ ↦ Fin (d y)) Λ

/-- Site-dependent specialization of `SpinSystem.PropagatesWithin`. -/
abbrev PropagatesWithin {d : ℤ → ℕ} [∀ y, NeZero (d y)]
    (ω : QuasiLocalAlgebra d ≃⋆ₐ[ℂ] QuasiLocalAlgebra d) (𝓝 : Finset ℤ) : Prop :=
  SpinSystem.PropagatesWithin (X := fun y : ℤ ↦ Fin (d y)) ω 𝓝

end SiteDependentChain
