/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Entropy.Cut.RegionSplit
public import QICLean.ManyBody.Sites.Product.ProductVector
public import TNLean.PEPS.Approximation.Local.ShiftRecords
public import TNLean.PEPS.Approximation.Local.TilePurification
public import TNLean.PEPS.Approximation.Local.NestedMarginals

/-!
# Assemble the physical tile branches

Regroup the unmarked-site configurations into the data and register configurations of
the tiles. A product of unit tile vectors gives a unit vector on the free sites. After
inserting the physical marker configuration, the marginal on the data of one tile is
the partial trace of that tile's vector over its own register.
-/

@[expose] public section

open ManyBody Matrix QuantumCircuit
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace TNLean.PEPS.Approximation.ShiftedTiling

variable {L m w q : ℕ} [NeZero m]

/-- The indices of the tiles for the shift `t`. -/
abbrev Idx (L : ℕ) (t : ZMod m) := AxisIndex L t × AxisIndex L t

/-- The tile that contains the site `v`. -/
def owner (hL : 3 * m ≤ L) (t : ZMod m) (v : SquareLatticeVertex L L) : Idx L t :=
  (locate hL t v.1, locate hL t v.2)

private theorem data_owner (hL : 3 * m ≤ L) (hw : w < m) {t : ZMod m} {k : Idx L t}
    {v : SquareLatticeVertex L L} (hv : v ∈ dataSites hw t k.1 k.2) : owner hL t v = k :=
  Prod.ext_iff.mpr ((mem_tile_iff hL ..).mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1)

private theorem reg_owner (hL : 3 * m ≤ L) (hw : w < m) {t : ZMod m} {k : Idx L t}
    {v : SquareLatticeVertex L L} (hv : v ∈ register hw t k.1 k.2) : owner hL t v = k :=
  Prod.ext_iff.mpr ((mem_tile_iff hL ..).mp (register_subset_tile hw t k.1 k.2 hv))

private theorem data_free (hw : w < m) {t : ZMod m} {k : Idx L t} {v : SquareLatticeVertex L L}
    (hv : v ∈ dataSites hw t k.1 k.2) : v ∈ unmarked L t :=
  (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).2

private theorem reg_free (hw : w < m) {t : ZMod m} {k : Idx L t} {v : SquareLatticeVertex L L}
    (hv : v ∈ register hw t k.1 k.2) : v ∈ unmarked L t := by
  obtain ⟨hx, _, _, _, hy⟩ := register_residues hw hv
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hy⟩

/-- The labels of the data sites and of the register sites of tile `k`. -/
abbrev Coords (hw : w < m) (q : ℕ) (t : ZMod m) (k : Idx L t) :=
  (dataSites hw t k.1 k.2 → Fin q) × (register hw t k.1 k.2 → Fin q)

/-- The labels of the unmarked sites of tile `k`, split into data and register sites. -/
def fiberCoords (hL : 3 * m ≤ L) (hw : w < m) (q : ℕ) (t : ZMod m) (k : Idx L t) :
    ({v : unmarked L t // owner hL t v.val = k} → Fin q) ≃ Coords hw q t k where
  toFun σ := (fun v ↦ σ ⟨⟨v.val, by exact data_free hw v.property⟩, by
      exact data_owner hL hw v.property⟩,
    fun v ↦ σ ⟨⟨v.val, by exact reg_free hw v.property⟩, by exact reg_owner hL hw v.property⟩)
  invFun p v := if h : v.val.val ∈ register hw t k.1 k.2 then p.2 ⟨_, h⟩ else
    p.1 ⟨v.val.val, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr
      ⟨(mem_tile_iff hL ..).mpr (Prod.ext_iff.mp v.property), v.val.property⟩, h⟩⟩
  left_inv σ := by funext v; dsimp only; split <;> rfl
  right_inv p := by
    apply Prod.ext
    · funext v
      exact dite_eq_right (Finset.mem_sdiff.mp v.property).2
    · funext v
      exact dite_eq_left v.property

/-- The labels of all unmarked sites, tile by tile, split into data and register sites. -/
def freeCoords (hL : 3 * m ≤ L) (hw : w < m) (q : ℕ) (t : ZMod m) :
    (unmarked L t → Fin q) ≃ ((k : Idx L t) → Coords hw q t k) :=
  Equiv.piCongrFiberwise (fiberCoords hL hw q t)

/-- Put a family of purified tile states on precisely the unmarked sites. -/
noncomputable def tileProduct (hL : 3 * m ≤ L) (hw : w < m) (t : ZMod m)
    (u : (k : AxisIndex L t × AxisIndex L t) → EuclideanSpace ℂ
      ((dataSites hw t k.1 k.2 → Fin q) × (register hw t k.1 k.2 → Fin q))) :
    EuclideanSpace ℂ (unmarked L t → Fin q) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (freeCoords hL hw q t).symm)
    (WithLp.toLp 2 (productVector fun k a ↦ u k a))

/-- The product on the free sites preserves the multiplication of tile norms. -/
theorem norm_tileProduct (hL : 3 * m ≤ L) (hw : w < m) (t : ZMod m)
    (u : (k : AxisIndex L t × AxisIndex L t) → EuclideanSpace ℂ
      ((dataSites hw t k.1 k.2 → Fin q) × (register hw t k.1 k.2 → Fin q))) :
    ‖tileProduct hL hw t u‖ = ∏ k, ‖u k‖ :=
  ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ _).norm_map _).trans (norm_toLp_productVector u)

private abbrev OtherCoords (hw : w < m) (q : ℕ) (t : ZMod m) (k : Idx L t) :=
  (l : {l : Idx L t // l ≠ k}) → Coords hw q t l.val

private abbrev Marker (L q : ℕ) (t : ZMod m) := ComplConfig (Qudits (SquareLatticeVertex L L) q)
  (unmarked L t)

private def splitAtData (hL : 3 * m ≤ L) (hw : w < m) (q : ℕ) (t : ZMod m) (k : Idx L t) :
    (SquareLatticeVertex L L → Fin q) ≃ (dataSites hw t k.1 k.2 → Fin q) ×
      ((register hw t k.1 k.2 → Fin q) × (OtherCoords hw q t k × Marker L q t)) :=
  (cutEquiv (Qudits _ q) (unmarked L t)).trans <|
    (((freeCoords hL hw q t).trans (Equiv.piSplitAt k _)).prodCongr (Equiv.refl _)).trans <|
    (Equiv.prodAssoc _ _ _).trans (Equiv.prodAssoc _ _ _)

private theorem isRegionSplit_data (hL : 3 * m ≤ L) (hw : w < m) (q : ℕ) (t : ZMod m)
    (k : Idx L t) : Entropy.IsRegionSplit (dataSites hw t k.1 k.2) (Equiv.refl _)
      (splitAtData hL hw q t k) where
  fst _ := rfl
  snd σ τ := by
    let B := dataSites hw t k.1 k.2
    let P := register hw t k.1 k.2
    let vals (δ : SquareLatticeVertex L L → Fin q) (l : Idx L t) : Coords hw q t l :=
      (fun p ↦ δ p.val, fun p ↦ δ p.val)
    let rest (δ : SquareLatticeVertex L L → Fin q) :
        (P → Fin q) × (OtherCoords hw q t k × Marker L q t) :=
      (fun v ↦ δ v.val, fun l ↦ vals δ l.val, fun v ↦ δ v.val)
    change rest σ = rest τ ↔ _
    constructor
    · intro he v hv
      by_cases hu : v ∈ unmarked L t
      · let l := owner hL t v
        have ht : v ∈ tile t l.1 l.2 := (mem_tile_iff hL ..).mpr ⟨rfl, rfl⟩
        by_cases hl : l = k
        · have hp : v ∈ P := by
            by_contra hn
            apply hv
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hl ▸ ht, hu⟩, hn⟩
          exact congrArg (fun p ↦ p.1 ⟨v, hp⟩) he
        · have hr := congrArg (fun p ↦ p.2.1 ⟨l, hl⟩) he
          by_cases hp : v ∈ register hw t l.1 l.2
          · exact congrArg (fun p ↦ p.2 ⟨v, hp⟩) hr
          · exact congrArg (fun p ↦ p.1 ⟨v, Finset.mem_sdiff.mpr
              ⟨Finset.mem_inter.mpr ⟨ht, hu⟩, hp⟩⟩) hr
      · exact congrArg (fun p ↦ p.2.2 ⟨v, hu⟩) he
    · intro h
      apply Prod.ext
      · funext v
        exact h _ (fun hb ↦ (Finset.mem_sdiff.mp hb).2 v.property)
      apply Prod.ext
      · funext l
        apply Prod.ext
        · funext v
          exact h _ fun hb ↦ l.property ((data_owner hL hw v.property).symm.trans
            (data_owner hL hw hb))
        · funext v
          exact h _ fun hb ↦ l.property ((reg_owner hL hw v.property).symm.trans
            (data_owner hL hw hb))
      · funext v
        exact h _ (fun hb ↦ v.property (data_free hw hb))

private theorem unit_mass {A : Type*} [Fintype A] (f : EuclideanSpace ℂ A) (hf : ‖f‖ = 1) :
    ∑ a, f a * star (f a) = 1 := by
  change f.ofLp ⬝ᵥ star f.ofLp = 1
  rw [← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K, hf]
  simp only [Complex.coe_algebraMap, Complex.ofReal_one, one_pow]

private theorem trace_out_unit_factor {A P C : Type*} [Fintype P] [Fintype C]
    (f : A × P → ℂ) (g : C → ℂ) (hg : ∑ r, g r * star (g r) = 1) :
    let u (x : A × (P × C)) := f (x.1, x.2.1) * g x.2.2
    partialTraceRight (vecMulVec u (star u)) = partialTraceRight (vecMulVec f (star f)) := by
  ext a b
  simp only [partialTraceRight_apply, vecMulVec_apply, Pi.star_apply, Fintype.sum_prod_type,
    star_mul]
  apply Finset.sum_congr rfl
  intro p _
  calc
    _ = ∑ r, (f (a,p) * star (f (b,p))) * (g r * star (g r)) := by
      apply Finset.sum_congr rfl
      intros
      ring
    _ = _ := by rw [← Finset.mul_sum, hg, mul_one]

/-- In the marked product of unit tile vectors, tracing down to the data of one tile keeps
precisely its own register partial trace. All other tiles and the physical record have mass one. -/
theorem regionState_tileProduct_data (hL : 3 * m ≤ L) (hw : w < m) (hq : 2 ≤ q) (t : ZMod m)
    (u : (k : AxisIndex L t × AxisIndex L t) → EuclideanSpace ℂ
      ((dataSites hw t k.1 k.2 → Fin q) × (register hw t k.1 k.2 → Fin q)))
    (hu : ∀ k, ‖u k‖ = 1) (k : AxisIndex L t × AxisIndex L t) :
    regionState (markedState hq t (tileProduct hL hw t u)) (dataSites hw t k.1 k.2) =
      partialTraceRight (vecMulVec (u k).ofLp (star (u k).ofLp)) := by
  classical
  let e := splitAtData hL hw q t k
  let Ψ := markedState hq t (tileProduct hL hw t u)
  let other : EuclideanSpace ℂ (OtherCoords hw q t k) :=
    WithLp.toLp 2 (productVector fun (l : {l : Idx L t // l ≠ k}) a ↦ u l.val a)
  have hother : ‖other‖ = 1 := by
    change ‖WithLp.toLp 2 _‖ = 1
    rw [norm_toLp_productVector (fun l : {l : Idx L t // l ≠ k} ↦ u l.val)]
    simp [hu]
  let g (z : OtherCoords hw q t k × Marker L q t) : ℂ :=
    if z.2 = markerBasis hq t then other z.1 else 0
  have hg : ∑ z, g z * star (g z) = 1 := by
    rw [Fintype.sum_prod_type]
    apply Eq.trans _ (unit_mass other hother)
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_eq_single (markerBasis hq t)]
    · simp [g]
    · intro b _ hb
      simp [g, hb]
    · simp only [Finset.mem_univ, not_true_eq_false, RCLike.star_def, mul_eq_zero, map_eq_zero,
        or_self, IsEmpty.forall_iff]
  have coeff (σ) : Ψ σ = u k ((e σ).1, (e σ).2.1) * g (e σ).2.2 := by
    let δ := (cutEquiv _ (unmarked L t) σ).2
    let a := freeCoords hL hw q t ((cutEquiv _ (unmarked L t) σ).1)
    by_cases hδ : δ = markerBasis hq t
    · refine (ite_eq_left hδ).trans
        ((Fintype.prod_eq_mul_prod_subtype_ne (fun l ↦ u l (a l)) k).trans ?_)
      exact congrArg (u k (a k) * ·) (ite_eq_left hδ).symm
    · refine (ite_eq_right hδ).trans ((mul_zero (u k (a k))).symm.trans ?_)
      exact congrArg (u k (a k) * ·) (ite_eq_right hδ).symm
  have he : Ψ.ofLp ∘ e.symm = fun x ↦ u k (x.1,x.2.1) * g x.2.2 := by
    funext x
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using coeff (e.symm x)
  have hc := (isRegionSplit_data hL hw q t k).partialTraceRight_vecMulVec Ψ.ofLp
  change partialTraceRight (vecMulVec (Ψ.ofLp ∘ e.symm) (star (Ψ.ofLp ∘ e.symm))) =
    regionState Ψ (dataSites hw t k.1 k.2) at hc
  rw [← hc, he]
  exact trace_out_unit_factor _ _ hg

end TNLean.PEPS.Approximation.ShiftedTiling
