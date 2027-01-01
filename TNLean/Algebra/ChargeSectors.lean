/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
public import TNLean.Algebra.ChargeVertex
import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Tactic.Linarith

/-!
# Common finite-index charge sectors

Full lattice equivalence and agreement on finite-index invariant sectors
give different classifications. If the charge lattice spans two rational
copies of one positive quadratic space, the weaker equivalence is precisely
isometry of that quadratic space over the rationals.

For a torus with rational metric and rational antisymmetric background,
the space is the target vector space with twice that metric. See the
finite shift notes for TNLean #11725 for the field-theoretic interpretation.
-/

@[expose] public section

namespace ChargeSpectrum

open scoped nonZeroDivisors

variable {L M U V : Type*} [AddCommGroup L] [AddCommGroup M]
  [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]

/-- Some finite-index charge sectors agree, with their energy, spin and addition. -/
def HaveCommonSectors (Q : QuadraticMap ℤ L ℝ) (s : QuadraticForm ℤ L)
    (R : QuadraticMap ℤ M ℝ) (t : QuadraticForm ℤ M) : Prop :=
  ∃ (P : AddSubgroup L) (N : AddSubgroup M), P.FiniteIndex ∧ N.FiniteIndex ∧
    ∃ e : P ≃+ N, ∀ x : P, Q x = R (e x) ∧ s x = t (e x)

/-- Rational left and right momentum coordinates. Each rational pair has a
nonzero multiple in the charge lattice. The two squared lengths give
half the energy plus or minus the spin. -/
structure IsChiralFrame (Q : QuadraticMap ℤ L ℝ) (s : QuadraticForm ℤ L)
    (g : QuadraticForm ℚ U) (i : L →+ U × U) : Prop where
  positive : g.PosDef
  injective : Function.Injective i
  full : ∀ z, ∃ n : ℕ, 0 < n ∧ ∃ x, i x = n • z
  energy : ∀ x, Q x = ↑(g (i x).1 + g (i x).2)
  spin : ∀ x, 2 * (s x : ℚ) = g (i x).1 - g (i x).2

private theorem rationalization (i : L →+ U) (hi : Function.Injective i)
    (full : ∀ u, ∃ n : ℕ, 0 < n ∧ ∃ x, i x = n • u) :
    IsLocalizedModule ℤ⁰ i.toIntLinearMap := by
  constructor
  · intro n
    rw [Module.End.isUnit_iff]
    have hn : ((n : ℤ) : ℚ) ≠ 0 := by
      exact_mod_cast mem_nonZeroDivisors_iff_ne_zero.mp n.property
    have h : ⇑(algebraMap ℤ (Module.End ℤ U) (n : ℤ)) =
        ⇑(LinearEquiv.smulOfNeZero ℚ U _ hn) := by
      funext u
      rw [Module.algebraMap_end_apply, ← Int.cast_smul_eq_zsmul ℚ]
      rfl
    rw [h]
    exact (LinearEquiv.smulOfNeZero ℚ U _ hn).bijective
  · intro u
    obtain ⟨n, hn, x, hx⟩ := full u
    refine ⟨(x, ⟨n, mem_nonZeroDivisors_iff_ne_zero.mpr (by exact_mod_cast hn.ne')⟩), ?_⟩
    change (n : ℤ) • u = i x
    rw [Nat.cast_smul_eq_nsmul, hx]
  · intro x y h
    exact ⟨1, by rw [hi h]⟩

private theorem equivalent_of_common_lattice {g : QuadraticForm ℚ U} {h : QuadraticForm ℚ V}
    (i : L →+ U) (j : L →+ V)
    (hi : Function.Injective i) (hj : Function.Injective j)
    (fi : ∀ u, ∃ n : ℕ, 0 < n ∧ ∃ x, i x = n • u)
    (fj : ∀ v, ∃ n : ℕ, 0 < n ∧ ∃ x, j x = n • v)
    (same : ∀ x, g (i x) = h (j x)) : g.Equivalent h := by
  let _ := rationalization i hi fi
  let _ := rationalization j hj fj
  let e := IsLocalizedModule.linearEquiv ℤ⁰ i.toIntLinearMap j.toIntLinearMap
  let f := e.toAddEquiv.toAddMonoidHom.toRatLinearMap
  refine ⟨{ LinearEquiv.ofBijective f e.bijective with map_app' := fun u ↦ ?_ }⟩
  change h (e u) = g u
  obtain ⟨n, hn, x, hx⟩ := fi u
  have he : e (i x) = j x := IsLocalizedModule.linearEquiv_apply ℤ⁰
    i.toIntLinearMap j.toIntLinearMap x
  have H := same x
  rw [← he, hx, map_nsmul e, ← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ,
    g.map_smul, h.map_smul] at H
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  exact smul_right_injective ℚ (mul_ne_zero hn' hn') H.symm

omit [Module ℚ U] in
private theorem full_restrict (i : L →+ U)
    (fi : ∀ u, ∃ n : ℕ, 0 < n ∧ ∃ x, i x = n • u)
    (P : AddSubgroup L) [P.FiniteIndex] (u : U) :
    ∃ n : ℕ, 0 < n ∧ ∃ x : P, i x = n • u := by
  obtain ⟨n, hn, x, hx⟩ := fi u
  refine ⟨P.index * n, Nat.mul_pos AddSubgroup.index_pos hn, ⟨_, P.nsmul_index_mem x⟩, ?_⟩
  change i (P.index • x) = _
  rw [map_nsmul, hx, mul_smul]

variable {Q : QuadraticMap ℤ L ℝ} {s : QuadraticForm ℤ L}
  {R : QuadraticMap ℤ M ℝ} {t : QuadraticForm ℤ M}
  {g : QuadraticForm ℚ U} {h : QuadraticForm ℚ V}
  {i : L →+ U × U} {j : M →+ V × V}

/-- Purely left-moving vectors of any matching finite-index pair suffice
to recover the rational quadratic form. -/
theorem IsChiralFrame.equivalent_of_common (a : IsChiralFrame Q s g i)
    (b : IsChiralFrame R t h j) (H : HaveCommonSectors Q s R t) : g.Equivalent h := by
  obtain ⟨P, N, hP, hN, e, he⟩ := H
  have same (x : P) :
      g (i x).1 = h (j (e x)).1 ∧ g (i x).2 = h (j (e x)).2 := by
    have hq := (he x).1
    rw [a.energy, b.energy] at hq
    have hsum := Rat.cast_injective hq
    have hd := a.spin x
    rw [(he x).2, b.spin] at hd
    constructor <;> linarith only [hsum, hd]
  let S := ((AddMonoidHom.snd U U).comp (i.comp P.subtype)).ker
  have left (x : P) : x ∈ S ↔ (i x).2 = 0 := Iff.rfl
  have right (x : P) : x ∈ S ↔ (j (e x)).2 = 0 := by
    rw [left]
    constructor
    · intro hx
      apply b.positive.anisotropic
      rw [← (same x).2, hx, QuadraticMap.map_zero]
    · intro hx
      apply a.positive.anisotropic
      rw [(same x).2, hx, QuadraticMap.map_zero]
  let l := (AddMonoidHom.fst U U).comp ((i.comp P.subtype).comp S.subtype)
  let r := (AddMonoidHom.fst V V).comp
    (((j.comp N.subtype).comp e.toAddMonoidHom).comp S.subtype)
  refine equivalent_of_common_lattice l r ?_ ?_ ?_ ?_ fun x ↦ (same x.val).1
  · intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    apply a.injective
    exact Prod.ext hxy (((left x).mp x.property).trans ((left y).mp y.property).symm)
  · intro x y hxy
    apply Subtype.ext
    apply e.injective
    apply Subtype.ext
    apply b.injective
    exact Prod.ext hxy (((right x).mp x.property).trans ((right y).mp y.property).symm)
  · intro u
    obtain ⟨n, hn, x, hx⟩ := full_restrict i a.full P (u, 0)
    have hz : (i x).2 = 0 := by rw [hx]; exact smul_zero n
    refine ⟨n, hn, ⟨x, (left x).mpr hz⟩, ?_⟩
    exact congrArg Prod.fst hx
  · intro v
    obtain ⟨n, hn, y, hy⟩ := full_restrict j b.full N (v, 0)
    obtain ⟨x, rfl⟩ := e.surjective y
    have hz : (j (e x)).2 = 0 := by rw [hy]; exact smul_zero n
    refine ⟨n, hn, ⟨x, (right x).mpr hz⟩, ?_⟩
    exact congrArg Prod.fst hy

omit [Module ℚ V] in
private theorem finiteIndex_preimage [IsAddFG L] (k : L →+ V) (m : M →+ V)
    (fm : ∀ v, ∃ n : ℕ, 0 < n ∧ ∃ y, m y = n • v) :
    (m.range.comap k).FiniteIndex := by
  let P := m.range.comap k
  apply AddSubgroup.finiteIndex_iff_finite_quotient.mpr
  apply AddCommGroup.finite_of_fg_isAddTorsion
  intro z
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective P z
  obtain ⟨n, hn, y, hy⟩ := fm (k x)
  apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
  refine ⟨n, hn, ?_⟩
  rw [← map_nsmul]
  change (↑(n • x) : L ⧸ P) = 0
  rw [QuotientAddGroup.eq_zero_iff]
  exact ⟨y, by rw [map_nsmul, hy]⟩

omit [Module ℚ V] in
private theorem match_preimages (k : L →+ V) (m : M →+ V)
    (hk : Function.Injective k) (hm : Function.Injective m) :
    ∃ e : m.range.comap k ≃+ k.range.comap m, ∀ x : m.range.comap k, k x = m (e x) := by
  let P := m.range.comap k
  let N := k.range.comap m
  have hr : P.map k = N.map m := by
    rw [AddSubgroup.map_comap_eq, AddSubgroup.map_comap_eq, inf_comm]
  let l := P.equivMapOfInjective k hk
  let r := N.equivMapOfInjective m hm
  refine ⟨(l.trans (AddEquiv.addSubgroupCongr hr)).trans r.symm, fun x ↦ ?_⟩
  have he := r.apply_symm_apply ((AddEquiv.addSubgroupCongr hr) (l x))
  exact (congrArg Subtype.val he).symm

/-- After a rational isometry, the two charge lattices meet in a subgroup
of finite index in both. This is the other direction of the classification. -/
theorem IsChiralFrame.common_iff_equivalent [IsAddFG L] [IsAddFG M]
    (a : IsChiralFrame Q s g i) (b : IsChiralFrame R t h j) :
    HaveCommonSectors Q s R t ↔ g.Equivalent h := by
  refine ⟨a.equivalent_of_common b, ?_⟩
  rintro ⟨e⟩
  let d := LinearEquiv.prodCongr e.toLinearEquiv e.toLinearEquiv
  let k := d.toAddEquiv.toAddMonoidHom.comp i
  have fk (v : V × V) : ∃ n : ℕ, 0 < n ∧ ∃ x, k x = n • v := by
    obtain ⟨u, rfl⟩ := d.surjective v
    obtain ⟨n, hn, x, hx⟩ := a.full u
    refine ⟨n, hn, x, ?_⟩
    change d (i x) = _
    rw [hx, map_nsmul]
  obtain ⟨p, hp⟩ := match_preimages k j (d.injective.comp a.injective) b.injective
  refine ⟨_, _, finiteIndex_preimage k j b.full, finiteIndex_preimage j k fk, p, fun x ↦ ?_⟩
  have hl : h (k x).1 = g (i x).1 := e.map_app _
  have hr : h (k x).2 = g (i x).2 := e.map_app _
  constructor
  · rw [a.energy, b.energy, ← hp x, hl, hr]
  · have ht := b.spin (p x)
    rw [← hp x, hl, hr, ← a.spin] at ht
    exact_mod_cast (mul_left_cancel₀ (by norm_num : (2 : ℚ) ≠ 0) ht).symm

/-- For a finitely generated free charge lattice the weaker test is also
exactly agreement of vertex powers and signs on finite-index sectors. -/
theorem IsChiralFrame.common_products_iff_equivalent [Module.Free ℤ L]
    [IsAddFG L] [IsAddFG M] {c : LinearMap.BilinMap ℤ L ℤ} {d : LinearMap.BilinMap ℤ M ℤ}
    (a : IsChiralFrame Q c.toQuadraticMap g i) (b : IsChiralFrame R d.toQuadraticMap h j) :
    (∃ (P : AddSubgroup L) (N : AddSubgroup M), P.FiniteIndex ∧ N.FiniteIndex ∧
      ∃ e : P ≃+ N, PreservesVertexProducts
        (Q.comp P.subtype.toIntLinearMap) (R.comp N.subtype.toIntLinearMap)
        (c.compl₁₂ P.subtype.toIntLinearMap P.subtype.toIntLinearMap)
        (d.compl₁₂ N.subtype.toIntLinearMap N.subtype.toIntLinearMap) e) ↔ g.Equivalent h := by
  rw [← a.common_iff_equivalent b]
  unfold HaveCommonSectors
  refine exists_congr fun P ↦ exists_congr fun N ↦ and_congr_right fun _ ↦ ?_
  let _ : Module.Free ℤ P := inferInstanceAs (Module.Free ℤ (AddSubgroup.toIntSubmodule P))
  exact and_congr_right fun _ ↦ exists_congr fun e ↦ preservesVertexProducts_iff _ _ _ _ e

end ChargeSpectrum
