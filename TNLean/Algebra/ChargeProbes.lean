/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.ChargeBalance
public import TNLean.Algebra.ChargeFrame
public import TNLean.Algebra.ChargeVertex
public import Mathlib.RingTheory.IsTensorProduct
import Mathlib.Tactic.Linarith

/-!
# Testing a reference theory by one-sided energy bounds

A marked bulk isometry fixes the residue of the pairings. A small enough
cost gives the exact signed Gram matrix on the probes. Integrality then
extends the probes to a single map, and balance identifies the whole
energy. This is the implication from a finite certificate to the
classification in the measurement argument for TNLean #11725.
-/

@[expose] public section

namespace ChargeSpectrum

open LinearMap (BilinMap)

variable {ι L M U V : Type*} [AddCommGroup L] [AddCommGroup M]
  [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]

/-- A real presentation of the two charge forms. The real space is obtained
by extension of scalars on the charge lattice. The bilinear form is the
polarization of the spin, bounded by the energy. -/
structure IsRealCharge (Q : QuadraticMap ℤ L ℝ) (s : QuadraticForm ℤ L)
    (i : L →+ U) (H : QuadraticForm ℝ U) (B : BilinMap ℝ U ℝ) : Prop where
  base : IsBaseChange ℝ i.toIntLinearMap
  energy : ∀ x, H (i x) = Q x
  pair : ∀ x y, B (i x) (i y) = s.polarBilin x y
  bound : ∀ x y, 2 * B x y ≤ H x + H y

namespace IsRealCharge

variable {Q : QuadraticMap ℤ L ℝ} {R : QuadraticMap ℤ M ℝ}
  {s : QuadraticForm ℤ L} {t : QuadraticForm ℤ M}
  {i : L →+ U} {j : M →+ V}
  {H : QuadraticForm ℝ U} {K : QuadraticForm ℝ V}
  {B : BilinMap ℝ U ℝ} {C : BilinMap ℝ V ℝ}

private theorem small (a : IsRealCharge Q s i H B) {n : ℕ} {x y : L}
    (hx : 2 * Q x < n) (hy : 2 * Q y < n) :
    2 * |(s.polarBilin x y : ℝ)| < n := by
  have hp := a.bound (i x) (i y)
  have hm := a.bound (i x) (-i y)
  rw [a.pair, a.energy, a.energy] at hp
  rw [map_neg, a.pair, H.map_neg, a.energy, a.energy] at hm
  rcases le_total 0 (s.polarBilin x y : ℝ) with h | h
  · rw [abs_of_nonneg h]
    linarith
  · rw [abs_of_nonpos h]
    linarith

private theorem exact_pair (a : IsRealCharge Q s i H B) (b : IsRealCharge R t j K C)
    {n : ℕ} {x y : L} {u v : M} (hx : 2 * Q x < n) (hy : 2 * Q y < n)
    (hu : R u ≤ Q x) (hv : R v ≤ Q y)
    (hc : (s.polarBilin x y : ZMod n) = t.polarBilin u v) :
    s.polarBilin x y = t.polarBilin u v := by
  have h₁ := a.small hx hy
  have h₂ := b.small (n := n) (x := u) (y := v) (by linarith) (by linarith)
  have h : |(t.polarBilin u v : ℝ) - s.polarBilin x y| < n :=
    (abs_sub _ _).trans_lt (by linarith)
  apply Eq.symm
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hc)
  exact_mod_cast h

private theorem lift_pair (a : IsRealCharge Q s i H B) (b : IsRealCharge R t j K C)
    (e : L ≃+ M) (he : ∀ x y, s.polarBilin x y = t.polarBilin (e x) (e y)) :
    ∃ E : U →ₗ[ℝ] V, (∀ x, E (i x) = j (e x)) ∧ ∀ u v, B u v = C (E u) (E v) := by
  let f := (j.comp e.toAddMonoidHom).toIntLinearMap
  let E := a.base.lift f
  have lift (x : L) : E (i x) = j (e x) := a.base.lift_eq f x
  have pair : B = C.compl₁₂ E E := by
    apply a.base.algHom_ext
    intro x
    apply a.base.algHom_ext
    intro y
    change B (i x) (i y) = C (E (i x)) (E (i y))
    rw [lift, lift, a.pair, b.pair, he]
  exact ⟨E, lift, fun u v ↦ LinearMap.congr_fun (LinearMap.congr_fun pair u) v⟩

/-- Once the marked bulk has been identified, testing upper bounds on a
balanced reference family suffices to identify all charge products. One
state of the indicated cost or less in each tested candidate sector suffices.
The level must clear the index and be larger than twice each tested cost. -/
theorem exists_vertexProducts_of_probes [Fintype ι] [Module.Free ℤ L] [Module.Free ℤ M]
    {c : BilinMap ℤ L ℤ} {d : BilinMap ℤ M ℤ}
    [c.toQuadraticMap.polarBilin.IsPerfPair] [d.toQuadraticMap.polarBilin.IsPerfPair]
    (a : IsRealCharge Q c.toQuadraticMap i H B) (b : IsRealCharge R d.toQuadraticMap j K C)
    (x : ι → L) {v : ι → U} {w : ι → ℝ}
    (bal : IsBalanced H B (fun l ↦ i (x l)) v w)
    {J k : ℕ} (hJ : J ≠ 0) (hk : 2 ≤ k)
    (cover : ∀ u, J • u ∈ AddSubgroup.closure (Set.range x))
    (small : ∀ l, 2 * Q (x l) < (↑(J * k) : ℝ))
    (α : Residues (J * k) L ≃+ Residues (J * k) M)
    (bulk : ∃ β, IsBulkLift c.toQuadraticMap d.toQuadraticMap α β)
    (test : ∀ l, ∃ y : M, α (residue (J * k) (x l)) = residue (J * k) y ∧ R y ≤ Q (x l)) :
    ∃ e : L ≃+ M, PreservesVertexProducts Q R c d e ∧
      ∀ l, α (residue (J * k) (x l)) = residue (J * k) (e (x l)) := by
  choose y hlabel hcost using test
  have hphase := (spin_eq_iff_exists_bulk_isometry (s := c.toQuadraticMap)
    (t := d.toQuadraticMap) (mul_ne_zero hJ (by omega)) α).mpr bulk
  have pair (l m : ι) :
      c.toQuadraticMap.polarBilin (x l) (x m) = d.toQuadraticMap.polarBilin (y l) (y m) := by
    apply a.exact_pair b (small l) (small m) (hcost l) (hcost m)
    have hs := hphase (x l + x m) (y l + y m) (by rw [map_add, map_add, hlabel, hlabel, map_add])
    simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, Int.cast_sub,
      hs, hphase _ _ (hlabel l), hphase _ _ (hlabel m)]
  have frame : IsMarkedFrame c.toQuadraticMap d.toQuadraticMap x y J k α :=
    ⟨hJ, hk, cover, hlabel, pair⟩
  obtain ⟨e, ⟨mark, isom⟩, _⟩ := frame.existsUnique_isometry
  obtain ⟨E, lift, signed⟩ := a.lift_pair b e isom
  have eq : K.comp E = H := by
    apply bal.eq_of_sum_le
    · intro u z
      rw [signed]
      exact b.bound _ _
    apply Finset.sum_le_sum
    intro l _
    apply mul_le_mul_of_nonneg_left _ (bal.weight l).le
    change K (E (i (x l))) ≤ H (i (x l))
    rw [lift, mark, b.energy, a.energy]
    exact hcost l
  refine ⟨e, (preservesVertexProducts_iff _ _ _ _ _).mpr fun u ↦ ⟨?_, ?_⟩, ?_⟩
  · rw [← a.energy, ← b.energy, ← lift, ← eq]
    rfl
  · have hu := isom u u
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polarBilin_apply_apply,
      c.toQuadraticMap.polar_self, d.toQuadraticMap.polar_self] at hu
    exact (nsmul_right_inj (by decide : 2 ≠ 0)).mp hu
  · intro l
    rw [mark, hlabel]

end IsRealCharge

end ChargeSpectrum
