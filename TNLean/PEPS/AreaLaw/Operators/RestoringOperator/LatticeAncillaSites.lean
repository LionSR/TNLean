/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.Operators.RestoringOperator.LatticeAncillaTransport
public import QICLean.ManyBody.Entropy.RegionEntropy
public import QICLean.ManyBody.Sites.PlacedConfiguration
public import QICLean.ManyBody.Sites.Placement.PlaceAlong
public import QICLean.ManyBody.Entropy.SumSitesProduct

/-!
# The physical sites enlarged by two copies of the target

The final entropy comparison of the amplification proof treats the two ancillary copies
`s', e'` of the target `X` as additional sites, each copy carrying the local dimension `q`.
This module sets up the enlarged site set `Λ ⊔ (X ⊔ X)`, whose configurations are pairs of a
physical configuration and two configurations of `X`, and identifies there:

* physical operators, operators on `s'`, and the supports of the transported restoring
  operator `R₀`;
* the restored vector `η = Ω ⊗ χ`, in which the copy `e'` has no mutual information with
  any physical region;
* the copied vector `φ`, which is `Ω` with the target relabelled as `e'`, tensored with
  blank vectors on `X` and `s'`; its mutual information between a part of `e'` and a
  physical region disjoint from `X` equals that of `Ω` between the corresponding part of
  `X` and the same region.

## Main definitions

* `TNLean.PEPS.AreaLaw.AncillaSites`, `TNLean.PEPS.AreaLaw.ancillaSplit`,
  `TNLean.PEPS.AreaLaw.ancillaCopyRegion`.

## Main statements

* `TNLean.PEPS.AreaLaw.kronecker_submatrix_ancillaSplit_mem_supportedOperators`.
* `TNLean.PEPS.AreaLaw.mutualInformation_ancillaProduct_copy_eq_zero`.
* `TNLean.PEPS.AreaLaw.mutualInformation_ancillaCopy_eq`.

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*, September 24, 2026,
  proof of Proposition 10.2 (`prop:amplification`), `09-amplification.tex`, lines 330–347
  and 547–556: the copies `s', e'` of the Hilbert space on `X`, the swapped and restored
  vectors, and the comparison of `I(e' : J)` with `I_Ω(X : J)`.
  Source revision: `openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.

Independently formalized from the manuscript; no upstream Lean proof text is reused.
-/

@[expose] public section

open Matrix QuantumCircuit
open scoped Kronecker

namespace TNLean.PEPS.AreaLaw

variable {Λ : Finset (ℤ × ℤ)} {q : ℕ}

/-- The physical sites of `Λ` together with two copies `s'` and `e'` of the target `X`.
Source: `09-amplification.tex`, lines 330–331. -/
abbrev AncillaSites (Λ : Finset (ℤ × ℤ)) (X : Finset ↥Λ) := ↥Λ ⊕ (↥X ⊕ ↥X)

/-- Shortcut instance, which keeps instance search on regions of the enlarged sites short. -/
instance (X : Finset ↥Λ) : DecidableEq (AncillaSites Λ X) := inferInstance

/-- Shortcut instance, which keeps instance search on regions of the enlarged sites short. -/
instance (X : Finset ↥Λ) : Fintype (AncillaSites Λ X) := inferInstance

/-- The configurations of the enlarged sites as a physical configuration together with the
configurations of `s'` and of `e'`. -/
def ancillaSplit (q : ℕ) (X : Finset ↥Λ) :
    (AncillaSites Λ X → Fin q) ≃
      (↥Λ → Fin q) × (RegionalConfiguration q X × RegionalConfiguration q X) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).trans
    ((Equiv.refl _).prodCongr (Equiv.sumArrowEquivProdArrow _ _ _))

theorem ancillaSplit_apply (X : Finset ↥Λ) (c : AncillaSites Λ X → Fin q) :
    ancillaSplit q X c = (c ∘ Sum.inl, (c ∘ Sum.inr ∘ Sum.inl, c ∘ Sum.inr ∘ Sum.inr)) :=
  rfl

/-- The copy `e'` of a part `X'` of the target, as a region of the enlarged sites. -/
def ancillaCopyRegion {X : Finset ↥Λ} (X' : Finset ↥X) : Finset (AncillaSites Λ X) :=
  (∅ : Finset ↥Λ).disjSum ((∅ : Finset ↥X).disjSum X')

/-- A physical region, as a region of the enlarged sites. -/
def ancillaPhysicalRegion (X J : Finset ↥Λ) : Finset (AncillaSites Λ X) :=
  J.disjSum ∅

/-! ### Operators -/

/-- A physical operator acting trivially on both copies is placed on the physical sites. -/
theorem kronecker_one_submatrix_ancillaSplit (X : Finset ↥Λ)
    (L : Matrix (↥Λ → Fin q) (↥Λ → Fin q) ℂ) :
    (L ⊗ₖ (1 : Matrix (RegionalConfiguration q X × RegionalConfiguration q X)
      (RegionalConfiguration q X × RegionalConfiguration q X) ℂ)).submatrix
        (ancillaSplit q X) (ancillaSplit q X) =
      ManyBody.placeAlong (X := fun _ ↦ Fin q)
        (Function.Embedding.inl : ↥Λ ↪ AncillaSites Λ X) L := by
  ext c c'
  simp only [submatrix_apply, kroneckerMap_apply, Matrix.one_apply, ManyBody.placeAlong_apply]
  have hagree : (ancillaSplit q X c).2 = (ancillaSplit q X c').2 ↔
      ∀ v, (∀ u, (Function.Embedding.inl : ↥Λ ↪ AncillaSites Λ X) u ≠ v) →
        c v = c' v := by
    rw [ancillaSplit_apply, ancillaSplit_apply]
    constructor
    · intro h i hi
      rcases i with i | i | i
      · exact absurd rfl (hi i)
      · exact congrFun (Prod.ext_iff.mp h).1 i
      · exact congrFun (Prod.ext_iff.mp h).2 i
    · intro h
      exact Prod.ext (funext fun x => h _ fun j => Sum.inl_ne_inr)
        (funext fun x => h _ fun j => Sum.inl_ne_inr)
  by_cases h : (ancillaSplit q X c).2 = (ancillaSplit q X c').2
  · rw [ite_eq_left h, ite_eq_left (hagree.mp h), mul_one]
    rfl
  · rw [ite_eq_right h, ite_eq_right (mt hagree.mpr h), mul_zero]

/-- An operator on the copy `s'` alone is placed on the sites of `s'`. -/
theorem one_kronecker_submatrix_ancillaSplit (X : Finset ↥Λ)
    (b : Matrix (RegionalConfiguration q X) (RegionalConfiguration q X) ℂ) :
    ((1 : Matrix (↥Λ → Fin q) (↥Λ → Fin q) ℂ) ⊗ₖ
      (b ⊗ₖ (1 : Matrix (RegionalConfiguration q X) (RegionalConfiguration q X) ℂ))).submatrix
        (ancillaSplit q X) (ancillaSplit q X) =
      ManyBody.placeAlong (X := fun _ ↦ Fin q)
        (⟨Sum.inr ∘ Sum.inl, Sum.inr_injective.comp Sum.inl_injective⟩ :
          ↥X ↪ AncillaSites Λ X) b := by
  ext c c'
  simp only [submatrix_apply, kroneckerMap_apply, Matrix.one_apply, ManyBody.placeAlong_apply]
  have hagree : (ancillaSplit q X c).1 = (ancillaSplit q X c').1 ∧
      (ancillaSplit q X c).2.2 = (ancillaSplit q X c').2.2 ↔
      ∀ v, (∀ u, (⟨Sum.inr ∘ Sum.inl, Sum.inr_injective.comp Sum.inl_injective⟩ :
        ↥X ↪ AncillaSites Λ X) u ≠ v) → c v = c' v := by
    rw [ancillaSplit_apply, ancillaSplit_apply]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases i with i | i | i
      · exact congrFun h1 i
      · exact absurd rfl (hi i)
      · exact congrFun h2 i
    · intro h
      exact ⟨funext fun x => h _ fun j => by simp,
        funext fun x => h _ fun j => by simp⟩
  by_cases h : (ancillaSplit q X c).1 = (ancillaSplit q X c').1 ∧
      (ancillaSplit q X c).2.2 = (ancillaSplit q X c').2.2
  · rw [ite_eq_left h.1, ite_eq_left h.2, ite_eq_left (hagree.mp h), one_mul, mul_one]
    rfl
  · rw [ite_eq_right (mt hagree.mpr h)]
    rcases not_and_or.mp h with h1 | h2
    · rw [ite_eq_right h1, zero_mul]
    · rw [ite_eq_right h2, mul_zero, mul_zero]

/-- **Supports on the enlarged sites.** An operator `P ⊗ (b ⊗ 1_{e'})`, with `P` acting on a
physical region `S` and `b` acting on `s'`, acts on `S ⊔ s'`.
Source: `09-amplification.tex`, lines 345–346 and 524–525. -/
theorem kronecker_submatrix_ancillaSplit_mem_supportedOperators {X S : Finset ↥Λ}
    {P : Matrix (↥Λ → Fin q) (↥Λ → Fin q) ℂ}
    (hP : P ∈ ManyBody.supportedOperators (fun _ ↦ Fin q) S)
    (b : Matrix (RegionalConfiguration q X) (RegionalConfiguration q X) ℂ) :
    (P ⊗ₖ (b ⊗ₖ (1 : Matrix (RegionalConfiguration q X) (RegionalConfiguration q X) ℂ))).submatrix
        (ancillaSplit q X) (ancillaSplit q X) ∈
      ManyBody.supportedOperators (fun _ ↦ Fin q)
          (S.disjSum (Finset.univ.disjSum ∅) : Finset (AncillaSites Λ X)) := by
  have hsplit : P ⊗ₖ (b ⊗ₖ (1 : Matrix (RegionalConfiguration q X)
      (RegionalConfiguration q X) ℂ)) = (P ⊗ₖ (1 : Matrix (RegionalConfiguration q X ×
        RegionalConfiguration q X) (RegionalConfiguration q X × RegionalConfiguration q X) ℂ)) *
      ((1 : Matrix (↥Λ → Fin q) (↥Λ → Fin q) ℂ) ⊗ₖ
        (b ⊗ₖ (1 : Matrix (RegionalConfiguration q X) (RegionalConfiguration q X) ℂ))) := by
    rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [hsplit, ← submatrix_mul_equiv _ _ _ (ancillaSplit q X),
    kronecker_one_submatrix_ancillaSplit, one_kronecker_submatrix_ancillaSplit]
  refine mul_mem (ManyBody.supportedOperators_mono ?_
    (ManyBody.placeAlong_mem_supportedOperators_map (X := fun _ ↦ Fin q)
      (Function.Embedding.inl : ↥Λ ↪ AncillaSites Λ X) hP))
    (ManyBody.supportedOperators_mono ?_ (ManyBody.placeAlong_mem_supportedOperators
      (X := fun _ ↦ Fin q) (⟨Sum.inr ∘ Sum.inl, Sum.inr_injective.comp Sum.inl_injective⟩ :
        ↥X ↪ AncillaSites Λ X) b))
  · intro _ h
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp h
    simpa using hv
  · intro _ h
    obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp h
    simp

/-- **Physical operators on the enlarged sites.** A physical operator acting on a region `S`,
tensored with the identity on both copies, acts on `S ⊔ s'`. -/
theorem kronecker_one_submatrix_ancillaSplit_mem_supportedOperators {X S : Finset ↥Λ}
    {L : Matrix (↥Λ → Fin q) (↥Λ → Fin q) ℂ}
    (hL : L ∈ ManyBody.supportedOperators (fun _ ↦ Fin q) S) :
    (L ⊗ₖ (1 : Matrix (RegionalConfiguration q X × RegionalConfiguration q X)
      (RegionalConfiguration q X × RegionalConfiguration q X) ℂ)).submatrix
        (ancillaSplit q X) (ancillaSplit q X) ∈
      ManyBody.supportedOperators (fun _ ↦ Fin q)
          (S.disjSum (Finset.univ.disjSum ∅) : Finset (AncillaSites Λ X)) := by
  rw [kronecker_one_submatrix_ancillaSplit]
  refine ManyBody.supportedOperators_mono ?_
      (ManyBody.placeAlong_mem_supportedOperators_map (X := fun _ ↦ Fin q)
        (Function.Embedding.inl : ↥Λ ↪ AncillaSites Λ X) hL)
  intro _ h
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp h
  simpa using hv

/-! ### Vectors and mutual information -/

/-- The value of `restoringSplit` inverted at a configuration whose `X` part is replaced. -/
theorem restoringSplit_symm_replace (X Y : Finset ↥Λ) (hXY : Disjoint X Y)
    (c : ↥Λ → Fin q) (e : RegionalConfiguration q X) :
    (restoringSplit q X Y hXY).symm ((e, (restoringSplit q X Y hXY c).1.2),
        (restoringSplit q X Y hXY c).2) =
      fun v => if hv : v ∈ X then e ⟨v, hv⟩ else c v := by
  funext v
  change (ManyBody.cutEquiv (fun _ : ↥Λ ↦ Fin q) (X ∪ Y)).symm
    ((ManyBody.regionUnionEquiv (β := fun _ : ↥Λ ↦ Fin q) hXY).symm
      (e, fun w : ↥Y => c w), fun w => c w) v = _
  by_cases hv : v ∈ X ∪ Y
  · rw [ManyBody.cutEquiv_symm_apply_mem _ _ hv]
    by_cases hvX : v ∈ X
    · simp [ManyBody.regionUnionEquiv, hvX]
    · simp [ManyBody.regionUnionEquiv, hvX]
  · have hvX : v ∉ X := fun h => hv (Finset.mem_union_left Y h)
    rw [ManyBody.cutEquiv_symm_apply_not_mem _ _ hv]
    simp [hvX]

/-- The swap of each site of the target `X` with its copy in `e'`. -/
def ancillaSwapFun (X : Finset ↥Λ) : AncillaSites Λ X → AncillaSites Λ X
  | .inl v => if hv : v ∈ X then .inr (.inr ⟨v, hv⟩) else .inl v
  | .inr (.inl x) => .inr (.inl x)
  | .inr (.inr x) => .inl x.val

theorem ancillaSwapFun_involutive (X : Finset ↥Λ) :
    Function.Involutive (ancillaSwapFun X) := by
  rintro (v | x | x)
  · by_cases hv : v ∈ X <;> simp [ancillaSwapFun, hv]
  · rfl
  · simp [ancillaSwapFun, x.property]

/-- The swap of the target with its copy `e'`, as a permutation of the enlarged sites. -/
def ancillaSwap (X : Finset ↥Λ) : Equiv.Perm (AncillaSites Λ X) :=
  (ancillaSwapFun_involutive X).toPerm _

/-- **The restored vector has a product reduction on `e'` and a physical region.** For a
unit physical vector `Ω` and a unit ancillary vector `χ`, the vector `Ω ⊗ χ` on the enlarged
sites has no mutual information between `e'` and any physical region.
Source: `09-amplification.tex`, lines 342–347 and 550–551. -/
theorem mutualInformation_ancillaProduct_copy_eq_zero {X : Finset ↥Λ}
    {Ω : EuclideanSpace ℂ (↥Λ → Fin q)} (hΩ : ‖Ω‖ = 1)
    {χ : RegionalConfiguration q X × RegionalConfiguration q X → ℂ}
    (hχ : ‖WithLp.toLp 2 χ‖ = 1) (X' : Finset ↥X) (J : Finset ↥Λ) :
    ManyBody.regionMutualInformation
        (WithLp.toLp 2 ((fun c => Ω c.1 * χ c.2) ∘ ancillaSplit q X))
        (ancillaCopyRegion X') (ancillaPhysicalRegion X J) = 0 := by
  set g : EuclideanSpace ℂ (↥X ⊕ ↥X → Fin q) :=
    WithLp.toLp 2 fun d => χ (d ∘ Sum.inl, d ∘ Sum.inr)
  have hg : ‖g‖ = 1 := by
    rw [← hχ]
    exact EuclideanSpace.norm_toLp_comp_equiv (Equiv.sumArrowEquivProdArrow _ _ _) χ
  have hvec : WithLp.toLp 2 ((fun c => Ω c.1 * χ c.2) ∘ ancillaSplit q X) =
      ManyBody.sumSitesProduct (X := fun _ : AncillaSites Λ X => Fin q) Ω g := rfl
  rw [hvec, ancillaCopyRegion, ancillaPhysicalRegion]
  exact ManyBody.regionMutualInformation_sumSitesProduct_inr_inl
    (X := fun _ : AncillaSites Λ X => Fin q) (f := Ω) (g := g) hΩ hg _ J

/-- **The copied vector carries the original reduction of the target, on `e'`.** Let `φ` be
the vector whose value at a physical configuration `c` and an ancillary pair `(s, e)` is
`a(s) b(c_X) Ω(c')`, where `c'` agrees with `c` off `X` and reads `e` on `X`, for unit
vectors `a, b`. For a part `X'` of `X` and a physical region `J` disjoint from `X`, the
mutual information of `φ` between the copy of `X'` in `e'` and `J` equals `I_Ω(X' : J)`.
Source: `09-amplification.tex`, lines 342–344 and 547–550. -/
theorem mutualInformation_ancillaCopy_eq {X Y : Finset ↥Λ} (hXY : Disjoint X Y)
    {Ω : EuclideanSpace ℂ (↥Λ → Fin q)} (hΩ : ‖Ω‖ = 1) {a b : RegionalConfiguration q X → ℂ}
    (ha : ‖WithLp.toLp 2 a‖ = 1) (hb : ‖WithLp.toLp 2 b‖ = 1) (X' : Finset ↥X)
    {J : Finset ↥Λ} (hJ : Disjoint J X) :
    ManyBody.regionMutualInformation
        (WithLp.toLp 2 ((fun c : (↥Λ → Fin q) × (RegionalConfiguration q X ×
          RegionalConfiguration q X) => a c.2.1 * b (restoringSplit q X Y hXY c.1).1.1 *
            Ω ((restoringSplit q X Y hXY).symm ((c.2.2, (restoringSplit q X Y hXY c.1).1.2),
              (restoringSplit q X Y hXY c.1).2))) ∘ ancillaSplit q X))
        (ancillaCopyRegion X') (ancillaPhysicalRegion X J) =
      ManyBody.regionMutualInformation Ω (X'.map
        (Function.Embedding.subtype _)) J := by
  set g : EuclideanSpace ℂ (↥X ⊕ ↥X → Fin q) :=
    WithLp.toLp 2 fun d => a (d ∘ Sum.inl) * b (d ∘ Sum.inr)
  have hab : ‖WithLp.toLp 2 (fun p : RegionalConfiguration q X × RegionalConfiguration q X =>
      a p.1 * b p.2)‖ = 1 := by
    have h := EuclideanSpace.norm_vecKron (WithLp.toLp 2 a) (WithLp.toLp 2 b)
    rw [ha, hb, mul_one] at h
    exact h
  have hg : ‖g‖ = 1 := by
    rw [← hab]
    exact EuclideanSpace.norm_toLp_comp_equiv (Equiv.sumArrowEquivProdArrow ↥X ↥X (Fin q))
      (fun p : RegionalConfiguration q X × RegionalConfiguration q X => a p.1 * b p.2)
  have hσ : ∀ x, (ancillaSwap X).symm x = ancillaSwapFun X x := fun x => rfl
  have hvec : WithLp.toLp 2 ((fun c : (↥Λ → Fin q) × (RegionalConfiguration q X ×
      RegionalConfiguration q X) => a c.2.1 * b (restoringSplit q X Y hXY c.1).1.1 *
        Ω ((restoringSplit q X Y hXY).symm ((c.2.2, (restoringSplit q X Y hXY c.1).1.2),
          (restoringSplit q X Y hXY c.1).2))) ∘ ancillaSplit q X) =
      ManyBody.relabelVector (ancillaSwap X).symm (fun _ ↦ Equiv.refl (Fin q))
        (ManyBody.sumSitesProduct (X := fun _ : AncillaSites Λ X => Fin q) Ω g) := by
    rw [ManyBody.relabelVector]
    congr 1
    funext c
    have h0 : (ManyBody.siteConfigurationEquiv (ancillaSwap X).symm
        fun _ ↦ Equiv.refl (Fin q)).symm c = c ∘ (ancillaSwap X).symm :=
      funext fun v ↦ ManyBody.siteConfigurationEquiv_symm_apply _ _ c v
    simp only [h0, Function.comp_apply, ancillaSplit_apply, restoringSplit_symm_replace,
      ManyBody.sumSitesProduct, g, PiLp.toLp_apply]
    have h1 : (fun v => c ((ancillaSwap X).symm (Sum.inl v))) =
        fun v => if hv : v ∈ X then c (Sum.inr (Sum.inr ⟨v, hv⟩)) else c (Sum.inl v) := by
      funext v
      simp only [hσ, ancillaSwapFun]
      split_ifs <;> rfl
    have h2 : (fun b => c ((ancillaSwap X).symm (Sum.inr b))) ∘ Sum.inl =
        c ∘ Sum.inr ∘ Sum.inl := rfl
    have h3 : (fun b => c ((ancillaSwap X).symm (Sum.inr b))) ∘ Sum.inr =
        fun x : ↥X => c (Sum.inl x.val) := rfl
    rw [h1, h2, h3]
    have h4 : (restoringSplit q X Y hXY (c ∘ Sum.inl)).1.1 = fun x : ↥X => c (Sum.inl x.val) :=
      rfl
    rw [h4]
    ring
  have hcopy : (ancillaCopyRegion X').map (ancillaSwap X).toEmbedding =
      (X'.map (Function.Embedding.subtype _)).disjSum ∅ := by
    ext x
    rw [Finset.mem_map_equiv, hσ]
    rcases x with v | y | y
    · by_cases hv : v ∈ X
      · simp only [ancillaSwapFun, hv, dite_true, ancillaCopyRegion, Finset.inr_mem_disjSum,
          Finset.inl_mem_disjSum, Finset.mem_map, Function.Embedding.coe_subtype]
        constructor
        · intro h
          exact ⟨_, h, rfl⟩
        · rintro ⟨x, hx, rfl⟩
          exact hx
      · simp only [ancillaSwapFun, hv, dite_false, ancillaCopyRegion, Finset.inl_mem_disjSum,
          Finset.notMem_empty, false_iff, Finset.mem_map, Function.Embedding.coe_subtype,
          not_exists, not_and]
        exact fun x _ hx => hv (hx ▸ x.property)
    · simp [ancillaSwapFun, ancillaCopyRegion]
    · simp [ancillaSwapFun, ancillaCopyRegion]
  have hphys : (ancillaPhysicalRegion X J).map (ancillaSwap X).toEmbedding = J.disjSum ∅ := by
    ext x
    rw [Finset.mem_map_equiv, hσ]
    rcases x with v | y | y
    · by_cases hv : v ∈ X
      · have hvJ : v ∉ J := fun h => Finset.disjoint_left.mp hJ h hv
        simp [ancillaSwapFun, ancillaPhysicalRegion, hv, hvJ]
      · simp [ancillaSwapFun, ancillaPhysicalRegion, hv]
    · simp [ancillaSwapFun, ancillaPhysicalRegion]
    · have hyJ : (y : ↥Λ) ∉ J := fun h => Finset.disjoint_left.mp hJ h y.property
      simp [ancillaSwapFun, ancillaPhysicalRegion, hyJ]
  rw [hvec, ManyBody.regionMutualInformation_relabel
    ((ancillaCopyRegion X').map (ancillaSwap X).toEmbedding)
    ((ancillaPhysicalRegion X J).map (ancillaSwap X).toEmbedding) _ _ (ancillaSwap X).symm
    (fun _ ↦ Finset.mem_map_equiv) (fun _ ↦ Finset.mem_map_equiv), hcopy, hphys]
  exact ManyBody.regionMutualInformation_sumSitesProduct_inl
    (X := fun _ : AncillaSites Λ X => Fin q) (f := Ω) (g := g) hΩ hg _ _

end TNLean.PEPS.AreaLaw
