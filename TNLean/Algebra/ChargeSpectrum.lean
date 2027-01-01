/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Order.Extension.Well
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recovering a charge lattice from sector minima

A positive quadratic energy on an additive lattice is determined, up to a unique
label-preserving isometry, by its minimum in each class modulo `n` for any `n ≥ 3`.
Choose each generator shortest outside the subgroup generated so far. The sum
and difference of two distinct choices minimize modulo `n`, including when `n = 3`.

This is the inverse problem for finite shift spectra in TNLean #11725.
The sector function is the vonorm map of arXiv:2506.08934, Definition 2.
There Theorem 2 treats the sorted entries in rank three.
The level-two question of recovery up to unmarked isometry is the
Conway–Sloane conjecture (arXiv:2102.11139, §5).
-/

@[expose] public section

namespace ChargeSpectrum

open QuadraticMap (polar)
open AddSubgroup (closure subset_closure)

variable {L M A : Type*} [AddCommGroup L] [AddCommGroup M] [AddCommGroup A]

/-- Charge group modulo `n`. The group for the bulk at level `n` uses modulus `n * n`. -/
abbrev Residues (n : ℕ) (L : Type*) [AddCommGroup L] :=
  L ⧸ (nsmulAddMonoidHom (α := L) n).range

/-- The canonical charge label of an integral vector. -/
def residue (n : ℕ) : L →+ Residues n L := QuotientAddGroup.mk' _

theorem residue_surjective (n : ℕ) : Function.Surjective (residue (L := L) n) :=
  QuotientAddGroup.mk'_surjective _

theorem residue_eq_zero_iff (n : ℕ) (x : L) : residue n x = 0 ↔ ∃ z, x = n • z := by
  change (↑x : Residues n L) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  exact exists_congr fun _ ↦ eq_comm

theorem residue_eq_iff (n : ℕ) (x y : L) :
    residue n x = residue n y ↔ ∃ z, x = y + n • z := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
  exact exists_congr fun z ↦ by rw [sub_eq_iff_eq_add, add_comm (n • z)]

/-- The labels are the charges modulo `n`, and `f` records the exact sector minima.
Well-founded energy descent holds in particular for lattices with finite energy sublevels. -/
structure IsLevelSpectrum (n : ℕ) (Q : QuadraticMap ℤ L ℝ) (p : L →+ A) (f : A → ℝ) : Prop where
  level : 3 ≤ n
  positive : Q.PosDef
  descent : WellFounded fun x y ↦ Q x < Q y
  kernel : ∀ x, p x = 0 ↔ ∃ z, x = n • z
  lower : ∀ x, f (p x) ≤ Q x
  attain : ∀ a, ∃ x, p x = a ∧ Q x = f a

/-- Generators detected individually and in pairs by the finite energy table. -/
structure IsDetected (Q : QuadraticMap ℤ L ℝ) (p : L →+ A) (f : A → ℝ) (S : Set L) : Prop where
  generate : closure S = ⊤
  unique : ∀ x ∈ S, ∀ y, p y = p x → Q y ≤ Q x → y = x
  pair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
    Q (x + y) = f (p x + p y) ∧ Q (x - y) = f (p x - p y)

variable {n : ℕ} {Q : QuadraticMap ℤ L ℝ} {R : QuadraticMap ℤ M ℝ}
  {p : L →+ A} {r : M →+ A} {f : A → ℝ} {x y : L}

private theorem translate (Q : QuadraticMap ℤ L ℝ) (x z : L) (n : ℕ) :
    Q (x + n • z) = Q x + n * (polar Q x z + n * Q z) := by
  rw [QuadraticMap.map_add Q x, ← Nat.cast_smul_eq_nsmul ℤ, Q.map_smul,
    Q.polar_smul_right, zsmul_eq_mul, zsmul_eq_mul]
  push_cast
  ring

private theorem diff (Q : QuadraticMap ℤ L ℝ) (x y : L) :
    Q (x - y) = Q x + Q y - polar Q x y := by
  rw [sub_eq_add_neg, QuadraticMap.map_add Q x (-y), Q.map_neg, Q.polar_neg_right]
  rfl

namespace IsLevelSpectrum

/-- A shortest vector outside any subgroup is shortest in its parity class. -/
private theorem bound (h : IsLevelSpectrum n Q p f) {P : AddSubgroup L}
    (hx : x ∉ P) (hm : ∀ w, w ∉ P → Q x ≤ Q w) (z : L) :
    -2 * Q z ≤ polar Q x z := by
  by_cases hxz : x + z ∈ P
  · have hz : z ∉ P := fun hz ↦ hx ((add_mem_cancel_right hz).mp hxz)
    have hh := h.positive.nonneg (x + z)
    rw [QuadraticMap.map_add Q x z] at hh
    linarith [hm _ hz]
  · have hh := hm _ hxz
    rw [QuadraticMap.map_add Q x z] at hh
    linarith [h.positive.nonneg z]

private theorem rigid (h : IsLevelSpectrum n Q p f)
    (hx : ∀ z, -2 * Q z ≤ polar Q x z) (hy : p y = p x) (hle : Q y ≤ Q x) : y = x := by
  obtain ⟨z, hz⟩ := (h.kernel (y - x)).mp (by rw [map_sub, hy, sub_self])
  by_cases he : z = 0
  · rw [he, smul_zero] at hz
    exact sub_eq_zero.mp hz
  have hn : (3 : ℝ) ≤ n := by exact_mod_cast h.level
  have hpos : 0 < polar Q x z + n * Q z := by nlinarith [hx z, h.positive z he]
  rw [show y = x + n • z by rw [← hz, add_sub_cancel], translate] at hle
  exact False.elim ((not_lt_of_ge hle) (lt_add_of_pos_right _ (mul_pos (by linarith) hpos)))

private theorem minimum (h : IsLevelSpectrum n Q p f)
    (hx : ∀ z, -3 * Q z ≤ polar Q x z) : Q x = f (p x) := by
  obtain ⟨y, hy, hq⟩ := h.attain (p x)
  obtain ⟨z, hz⟩ := (h.kernel (y - x)).mp (by rw [map_sub, hy, sub_self])
  have hn : (3 : ℝ) ≤ n := by exact_mod_cast h.level
  refine le_antisymm ?_ (h.lower x)
  rw [← hq, show y = x + n • z by rw [← hz, add_sub_cancel], translate]
  exact le_add_of_nonneg_right (mul_nonneg (by linarith) (by nlinarith [hx z, h.positive.nonneg z]))

/-- In a pair, either the displacement preserves the old subgroup, or it moves
the earlier vector outside. One of the two bounds therefore improves by one. -/
private theorem pair_minimum (h : IsLevelSpectrum n Q p f) {P : AddSubgroup L}
    (hx : x ∉ P) (hm : ∀ w, w ∉ P → Q x ≤ Q w)
    (hy : y ∈ P) (hle : Q y ≤ Q x) (hb : ∀ z, -2 * Q z ≤ polar Q y z) :
    Q (x + y) = f (p x + p y) := by
  rw [← map_add]
  apply h.minimum
  intro z
  rw [Q.polar_add_left]
  by_cases hz : z ∈ P
  · have hxz : x + z ∉ P := fun hu ↦ hx ((add_mem_cancel_right hz).mp hu)
    have hh := hm _ hxz
    rw [QuadraticMap.map_add Q x z] at hh
    linarith [hb z]
  · have hyz : y + z ∉ P := fun hu ↦ hz ((add_mem_cancel_left hy).mp hu)
    have hh := hm _ hyz
    rw [QuadraticMap.map_add Q y z] at hh
    linarith [h.bound hx hm z]

/-- Order by energy, breaking ties arbitrarily. Keep each vector outside the
subgroup generated by all earlier vectors. Those choices are detected. -/
theorem exists_detected (h : IsLevelSpectrum n Q p f) : ∃ S, IsDetected Q p f S := by
  let _ := h.descent
  obtain ⟨s, hs, hwell⟩ := WellFounded.exists_well_order_ge (fun x y ↦ Q x < Q y)
  let P (x : L) := closure {y | s y x}
  let S := {x | x ∉ P x}
  have hm (u w : L) (hw : w ∉ P u) : Q u ≤ Q w :=
    le_of_not_gt fun hlt ↦ hw (subset_closure (hs w u hlt))
  have hbound (x : L) (hx : x ∈ S) := h.bound (P := P x) hx (hm x)
  have pair (x y : L) (hx : x ∈ S) (hy : y ∈ S) (hyx : s y x) :
      Q (x + y) = f (p x + p y) ∧ Q (x - y) = f (p x - p y) := by
    have hmem : y ∈ P x := subset_closure hyx
    have hle : Q y ≤ Q x := le_of_not_gt fun hlt ↦ asymm hyx (hs x y hlt)
    refine ⟨h.pair_minimum hx (hm x) hmem hle (hbound y hy), ?_⟩
    rw [sub_eq_add_neg, sub_eq_add_neg, ← map_neg]
    refine h.pair_minimum hx (hm x) (P x |>.neg_mem hmem) (by simpa using hle) ?_
    intro z
    simpa using hbound y hy (-z)
  refine ⟨S, ?_, fun x hx _ ↦ h.rigid (hbound x hx), ?_⟩
  · rw [AddSubgroup.eq_top_iff']
    intro x
    induction x using hwell.wf.induction with
    | h x ih =>
      by_cases hx : x ∈ P x
      · have hp : P x ≤ closure S := (AddSubgroup.closure_le _).mpr fun z hz ↦ ih z hz
        exact hp hx
      · exact subset_closure hx
  · intro x hx y hy hne
    rcases trichotomous_of s y x with hyx | hxy | hxy
    · exact pair x y hx hy hyx
    · exact (hne hxy.symm).elim
    · obtain ⟨ha, hb⟩ := pair y x hy hx hxy
      refine ⟨by rw [add_comm, add_comm (p x), ha], ?_⟩
      apply le_antisymm _ (by rw [← map_sub]; exact h.lower _)
      obtain ⟨z, hz, hq⟩ := h.attain (p x - p y)
      rw [Q.map_sub, hb, ← hq, ← Q.map_neg z, ← neg_sub (p x), ← hz, ← map_neg]
      exact h.lower _

end IsLevelSpectrum

namespace IsDetected

variable {S : Set L} {g : A → ℝ}

/-- With finitely many sectors the detected generators form a finite set. -/
theorem finite [Finite A] (hs : IsDetected Q p f S) : S.Finite := by
  have hinj : Set.InjOn p S := by
    intro x hx y hy hxy
    rcases le_total (Q x) (Q y) with hle | hle
    · exact hs.unique y hy x hxy hle
    · exact (hs.unique x hx y hxy.symm hle).symm
  exact Set.Finite.of_finite_image (Set.toFinite _) hinj

private theorem graph (hs : IsDetected Q p f S) (hpos : R.PosDef) (w : L → M)
    (hp : ∀ x ∈ S, p x = r (w x))
    (hb : ∀ x ∈ S, ∀ y ∈ S, polar Q x y = polar R (w x) (w y)) :
    ∃ e : L →+ M, ∀ x, p x = r (e x) ∧ Q x = R (e x) := by
  let G := closure ((fun x ↦ (x, w x)) '' S)
  have pair (u v : L × M) (hu : u ∈ G) (hv : v ∈ G) :
      polar Q u.1 v.1 = polar R u.2 v.2 := by
    induction hu, hv using AddSubgroup.closure_induction₂ with
    | mem u v hu hv =>
      obtain ⟨x, hx, rfl⟩ := hu
      obtain ⟨y, hy, rfl⟩ := hv
      exact hb x hx y hy
    | zero_left | zero_right => simp
    | add_left _ _ _ _ _ _ hx hy | add_right _ _ _ _ _ _ hx hy => simp [hx, hy]
    | neg_left _ _ _ _ hx | neg_right _ _ _ _ hx => simp [hx]
  have energy (u : L × M) (hu : u ∈ G) : Q u.1 = R u.2 := by
    have eq := pair u u hu hu
    rw [Q.polar_self, R.polar_self] at eq
    exact (nsmul_right_inj (by decide : 2 ≠ 0)).mp eq
  have label (u : L × M) (hu : u ∈ G) : p u.1 = r u.2 := by
    induction hu using AddSubgroup.closure_induction with
    | mem u hu =>
      obtain ⟨x, hx, rfl⟩ := hu
      exact hp x hx
    | zero => simp
    | add _ _ _ _ ha hb => simp [ha, hb]
    | neg _ _ ha => simp [ha]
  have unique {x : L} {y z : M} (hy : (x, y) ∈ G) (hz : (x, z) ∈ G) : y = z := by
    have eq := energy _ (G.sub_mem hy hz)
    apply sub_eq_zero.mp
    apply hpos.anisotropic
    simpa only [Prod.fst_sub, Prod.snd_sub, sub_self, map_zero] using eq.symm
  have left (x : L) : ∃ y, (x, y) ∈ G := by
    have hx : x ∈ closure S := hs.generate.symm ▸ AddSubgroup.mem_top x
    induction hx using AddSubgroup.closure_induction with
    | mem u hu => exact ⟨w u, subset_closure ⟨u, hu, rfl⟩⟩
    | zero => exact ⟨0, G.zero_mem⟩
    | neg _ _ h =>
      obtain ⟨y, hy⟩ := h
      exact ⟨-y, G.neg_mem hy⟩
    | add _ _ _ _ ha hb =>
      obtain ⟨u, hu⟩ := ha
      obtain ⟨v, hv⟩ := hb
      exact ⟨u + v, G.add_mem hu hv⟩
  choose u hu using left
  let e : L →+ M :=
    { toFun := u
      map_zero' := unique (hu 0) G.zero_mem
      map_add' := fun x y ↦ unique (hu _) (G.add_mem (hu x) (hu y)) }
  exact ⟨e, fun x ↦ ⟨label _ (hu x), energy _ (hu x)⟩⟩

/-- It suffices to match the detected single energies and to bound both pair
energies from below. The parallelogram law forces equality for each pair.
This one-sided test gives an isometric additive map into the second lattice. -/
theorem exists_hom_of_tests (hs : IsDetected Q p f S) (h : IsLevelSpectrum n Q p f)
    (k : IsLevelSpectrum n R r g)
    (hf : ∀ x ∈ S, f (p x) = g (p x))
    (hp : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      f (p x + p y) ≤ g (p x + p y) ∧ f (p x - p y) ≤ g (p x - p y)) :
    ∃ e : L →+ M, ∀ x, p x = r (e x) ∧ Q x = R (e x) := by
  choose v hv using k.attain
  let w (x : L) := v (p x)
  have hw (x : L) : r (w x) = p x := (hv _).1
  have he (x : L) (hx : x ∈ S) : Q x = R (w x) := by
    obtain ⟨y, hy, hq⟩ := h.attain (p x)
    have hyx := hs.unique x hx y hy (hq.le.trans (h.lower x))
    exact (congrArg Q hyx.symm).trans (hq.trans ((hf x hx).trans (hv _).2.symm))
  refine hs.graph k.positive w (fun x _ ↦ (hw x).symm) ?_
  intro x hx y hy
  by_cases hxy : x = y
  · subst y
    rw [Q.polar_self, R.polar_self, he x hx]
  obtain ⟨ha, hb⟩ := hs.pair x hx y hy hxy
  obtain ⟨hc, hd⟩ := hp x hx y hy hxy
  have ha' := k.lower (w x + w y)
  have hb' := k.lower (w x - w y)
  rw [map_add, hw, hw, QuadraticMap.map_add R] at ha'
  rw [map_sub, hw, hw, diff] at hb'
  rw [QuadraticMap.map_add Q, he x hx, he y hy] at ha
  rw [diff, he x hx, he y hy] at hb
  linarith

end IsDetected

namespace IsLevelSpectrum

/-- An energy-preserving additive endomorphism trivial on the labels is the identity. -/
theorem fixed (h : IsLevelSpectrum n Q p f) (e : L →+ L)
    (he : ∀ x, p x = p (e x) ∧ Q x = Q (e x)) (x : L) : e x = x := by
  obtain ⟨S, hs⟩ := h.exists_detected
  have hfix : Set.EqOn e (AddMonoidHom.id L) S :=
    fun u hu ↦ hs.unique u hu _ (he u).1.symm (he u).2.symm.le
  exact AddMonoidHom.eqOn_closure hfix (hs.generate.symm ▸ AddSubgroup.mem_top x)

/-- Every labelling by residues of a discrete positive lattice admits a sector table. -/
theorem exists_table (hn : 3 ≤ n) (hpos : Q.PosDef) (hw : WellFounded fun x y ↦ Q x < Q y)
    (hs : Function.Surjective p) (hk : ∀ x, p x = 0 ↔ ∃ z, x = n • z) :
    ∃ f, IsLevelSpectrum n Q p f := by
  have hm (a : A) : ∃ x, p x = a ∧ ∀ y, p y = a → Q x ≤ Q y := by
    obtain ⟨x, hx, hu⟩ := hw.has_min {y | p y = a} (hs a)
    exact ⟨x, hx, fun y hy ↦ le_of_not_gt (hu y hy)⟩
  choose w hwmin using hm
  exact ⟨fun a ↦ Q (w a), hn, hpos, hw, hk, fun x ↦ (hwmin _).2 x rfl,
    fun a ↦ ⟨w a, (hwmin a).1, rfl⟩⟩

/-- Rigidity without a given labelling. Every additive isometry congruent to the
identity at level at least three acts trivially. -/
theorem fixed_of_congruent (hn : 3 ≤ n) (hpos : Q.PosDef)
    (hw : WellFounded fun x y ↦ Q x < Q y) (e : L →+ L)
    (he : ∀ x, Q x = Q (e x)) (hc : ∀ x, ∃ z, e x - x = n • z) (x : L) : e x = x := by
  obtain ⟨_, h⟩ := exists_table hn hpos hw (residue_surjective n) (residue_eq_zero_iff n)
  refine h.fixed e (fun y ↦ ⟨?_, he y⟩) x
  apply Eq.symm
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
  exact hc y

private theorem exists_hom (h : IsLevelSpectrum n Q p f) (k : IsLevelSpectrum n R r f) :
    ∃ e : L →+ M, ∀ x, p x = r (e x) ∧ Q x = R (e x) := by
  obtain ⟨S, hs⟩ := h.exists_detected
  exact hs.exists_hom_of_tests h k (fun _ _ ↦ rfl) (fun _ _ _ _ _ ↦ ⟨le_rfl, le_rfl⟩)

/-- Two realizations of the same table have a unique additive isometry over the labels.
An arbitrary additive relabelling can be composed with the second charge map first. -/
theorem existsUnique_isometry (h : IsLevelSpectrum n Q p f) (k : IsLevelSpectrum n R r f) :
    ∃! e : L ≃+ M, ∀ x, p x = r (e x) ∧ Q x = R (e x) := by
  obtain ⟨e, he⟩ := h.exists_hom k
  obtain ⟨d, hd⟩ := k.exists_hom h
  have left (g : L →+ M) (hg : ∀ x, p x = r (g x) ∧ Q x = R (g x)) :
      Function.LeftInverse d g :=
    h.fixed (d.comp g) fun x ↦ ⟨(hg x).1.trans (hd _).1, (hg x).2.trans (hd _).2⟩
  have right : Function.LeftInverse e d :=
    k.fixed (e.comp d) fun y ↦ ⟨(hd y).1.trans (he _).1, (hd y).2.trans (he _).2⟩
  let a : L ≃+ M := { e with invFun := d, left_inv := left e he, right_inv := right }
  refine ⟨a, he, ?_⟩
  intro b hb
  ext x
  exact right.injective ((left b.toAddMonoidHom hb x).trans (left e he x).symm)

end IsLevelSpectrum

end ChargeSpectrum
