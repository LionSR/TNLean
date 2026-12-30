/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Gap.BoxTorsion
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Displacements of the discrete torsion function

For the matching upper bound on the joint box threshold we need to
control *all* translated overlaps, not just incident pairs. Extend the
torsion function by zero to the lattice. Its directional Laplacians are
nonnegative, so slices are symmetric and increase up to the middle.
The autocorrelation has the same property by pairing reflected sites.
In particular every nonzero displacement costs at least one unit step.
-/

@[expose] public section

noncomputable section

open Finset

namespace TNLean.PEPS.BoxWeights.Lattice

variable {d n : ℕ}

/-- Lattice vectors, also used as displacements. -/
abbrev Vec (d : ℕ) := Fin d → ℤ

/-- Coordinates of a box site in the lattice. -/
def point (x : Box d n) : Vec d := fun i ↦ (x i).val

theorem point_injective : Function.Injective (point (d := d) (n := n)) := by
  intro x y h
  exact funext fun i ↦ Fin.ext (Int.ofNat_inj.mp (congrFun h i))

/-- Positive unit displacement in the given direction. -/
def axis (i : Fin d) : Vec d := fun j ↦ if j = i then 1 else 0

@[simp] lemma axis_self (i : Fin d) : axis i i = 1 := by simp [axis]

@[simp] lemma axis_ne {i j : Fin d} (h : j ≠ i) : axis i j = 0 := by simp [axis, h]

/-- Extension by zero from the interior box. -/
def extend (f : Box d n → ℝ) (z : Vec d) : ℝ := ∑ x, if point x = z then f x else 0

@[simp] lemma extend_point (f : Box d n → ℝ) (x : Box d n) :
    extend f (point x) = f x := by
  simp [extend, point_injective.eq_iff]

lemma extend_zero_of_outside (f : Box d n → ℝ) {z : Vec d} (i : Fin d)
    (h : z i < 0 ∨ n ≤ z i) : extend f z = 0 := by
  refine sum_eq_zero fun x _ ↦ ite_eq_right ?_
  intro hx
  have he := congrFun hx i
  simp only [point] at he
  omega

lemma point_or_outside (n : ℕ) (z : Vec d) :
    (∃ x : Box d n, point x = z) ∨ ∃ i, z i < 0 ∨ n ≤ z i := by
  by_cases h : ∀ i, 0 ≤ z i ∧ z i < n
  · left
    refine ⟨fun i ↦ ⟨(z i).toNat, by have := h i; omega⟩, ?_⟩
    funext i
    exact Int.toNat_of_nonneg (h i).1
  · right
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact ⟨i, by omega⟩

theorem extend_sum (f : Box d n → ℝ) (g : Vec d → ℝ) :
    ∑' z, extend f z * g z = ∑ x, f x * g (point x) := by
  let e : Box d n ↪ Vec d := ⟨point, point_injective⟩
  rw [tsum_eq_sum (s := univ.map e)]
  · rw [sum_map]
    exact sum_congr rfl fun x _ ↦ by simp [e]
  · intro z hz
    have h : extend f z = 0 := sum_eq_zero fun x _ ↦ ite_eq_right fun hx ↦
      hz (mem_map.mpr ⟨x, mem_univ _, hx⟩)
    rw [h, zero_mul]

theorem summable_extend_mul (f : Box d n → ℝ) (g : Vec d → ℝ) :
    Summable (fun z ↦ extend f z * g z) := by
  exact summable_of_ne_finset_zero (s := univ.image (point (d := d) (n := n))) fun z hz ↦ by
    have h : extend f z = 0 := sum_eq_zero fun x _ ↦ ite_eq_right fun hx ↦
      hz (mem_image.mpr ⟨x, mem_univ _, hx⟩)
    rw [h, zero_mul]

variable [NeZero n]

theorem step_front (f : Box d n → ℝ) (i : Fin d) (x : Box d n) :
    step i true f x = extend f (point x + axis i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  simp only [step, LinearMap.coe_mk, AddHom.coe_mk, ite_true]
  by_cases h : x i = Fin.last m
  · rw [ite_eq_left (by simp [h])]
    exact (extend_zero_of_outside f i (Or.inr (by simp [point, h]))).symm
  · have hx : (x i + 1).val = (x i).val + 1 := by rw [Fin.val_add_one, ite_eq_right h]
    have he : x i + 1 ≠ 0 := by
      intro hh
      rw [hh, Fin.val_zero] at hx
      omega
    rw [ite_eq_right he, show point x + axis i = point (Function.update x i (x i + 1)) by
      funext j
      by_cases hj : j = i
      · subst j
        simp [point, hx]
      · simp [point, hj]]
    rw [extend_point]

theorem step_back (f : Box d n → ℝ) (i : Fin d) (x : Box d n) :
    step i false f x = extend f (point x - axis i) := by
  simp only [step, LinearMap.coe_mk, AddHom.coe_mk, Bool.false_eq_true, ite_false]
  by_cases h : x i = 0
  · rw [ite_eq_left h]
    exact (extend_zero_of_outside f i (Or.inl (by simp [point, h]))).symm
  · have hh : 1 ≤ (x i).val := Fin.pos_iff_ne_zero.mpr h
    rw [ite_eq_right h, show point x - axis i = point (Function.update x i (x i - 1)) by
      funext j
      by_cases hj : j = i
      · subst j
        simp [point, Fin.val_sub_one_of_ne_zero h, Int.ofNat_sub hh]
      · simp [point, hj]]
    rw [extend_point]

theorem part_eq (f : Box d n → ℝ) (i : Fin d) (x : Box d n) :
    part i f x = 2 * f x - extend f (point x + axis i) - extend f (point x - axis i) := by
  rw [← step_front, ← step_back]
  change f x - step i true f x + (f x - step i false f x) = _
  ring

/-- The lattice function used to assign the weights. -/
def field (d n : ℕ) [NeZero d] [NeZero n] : Vec d → ℝ := extend (torsion d n)

/-- Zero-padded spatial autocorrelation at an arbitrary displacement. -/
def corr (n : ℕ) [NeZero n] [NeZero d] (z : Vec d) : ℝ :=
  ∑ x, torsion d n x * field d n (point x + z)

variable [NeZero d]

@[simp] theorem field_point (x : Box d n) : field d n (point x) = torsion d n x :=
  extend_point _ _

theorem field_nonneg (z : Vec d) : 0 ≤ field d n z := by
  rcases point_or_outside n z with ⟨x, rfl⟩ | ⟨i, hi⟩
  · rw [field_point]
    exact nonneg_of_laplace (by simp) _
  · exact (extend_zero_of_outside _ i hi).ge

theorem corr_nonneg (z : Vec d) : 0 ≤ corr n z :=
  sum_nonneg fun x _ ↦ mul_nonneg (by rw [← field_point]; exact field_nonneg _) (field_nonneg _)

theorem corr_eq_tsum (z : Vec d) : corr n z = ∑' x, field d n x * field d n (x + z) :=
  (extend_sum _ (fun x ↦ field d n (x + z))).symm

/-- Translating both centers reduces to a single displacement. -/
theorem translate_pair (x y : Vec d) :
    ∑' z, field d n (x - z) * field d n (y - z) = corr n (y - x) := by
  let e := Equiv.subLeft x
  rw [corr_eq_tsum, ← e.tsum_eq (fun z ↦ field d n z * field d n (z + (y - x)))]
  exact tsum_congr fun z ↦ by
    change _ = field d n (x - z) * field d n (x - z + (y - x))
    rw [show x - z + (y - x) = y - z by abel]

private structure Motion (d n : ℕ) where
  perm : Equiv.Perm (Fin d)
  box : Equiv.Perm (Box d n)
  move : Vec d → Vec d
  vec : Vec d → Vec d
  inj : Function.Injective move
  point_move (x) : point (box x) = move (point x)
  add (x y) : move (x + y) = move x + vec y
  unit (i) : vec (axis i) = axis (perm i) ∨ vec (axis i) = -axis (perm i)

namespace Motion

omit [NeZero d] [NeZero n] in
private lemma move_sub (g : Motion d n) (x y : Vec d) : g.move (x - y) = g.move x - g.vec y :=
  eq_sub_of_add_eq (by rw [← g.add, sub_add_cancel])

omit [NeZero d] [NeZero n] in
private lemma extend_comp (g : Motion d n) (f : Box d n → ℝ) (z : Vec d) :
    extend (f ∘ g.box) z = extend f (g.move z) := by
  rw [extend, extend, ← Equiv.sum_comp g.box (fun x ↦ if point x = g.move z then f x else 0)]
  simp only [Function.comp_apply, g.point_move, g.inj.eq_iff]

omit [NeZero d] in
private lemma part_comp (g : Motion d n) (i : Fin d) (f : Box d n → ℝ) (x : Box d n) :
    part i (f ∘ g.box) x = part (g.perm i) f (g.box x) := by
  rw [part_eq, part_eq, g.extend_comp, g.extend_comp, g.add, g.move_sub, ← g.point_move]
  rcases g.unit i with h | h
  · rw [h, Function.comp_apply]
  · rw [h, sub_neg_eq_add, ← sub_eq_add_neg, Function.comp_apply]
    ring

private lemma invariant (g : Motion d n) : torsion d n ∘ g.box = torsion d n := by
  refine (exists_unique_torsion d n).unique ?_ laplace_torsion
  funext x
  have h := congrFun (laplace_torsion (d := d) (n := n)) (g.box x)
  rw [laplace_apply] at h ⊢
  simp_rw [g.part_comp]
  exact (Equiv.sum_comp g.perm (fun j ↦ part j (torsion d n) (g.box x))).trans h

private lemma field_move (g : Motion d n) (z : Vec d) : field d n (g.move z) = field d n z := by
  rw [field, ← g.extend_comp, g.invariant]

private lemma corr_move (g : Motion d n) (z : Vec d) : corr n (g.vec z) = corr n z := by
  rw [corr, ← Equiv.sum_comp g.box (fun x ↦ torsion d n x * field d n (point x + g.vec z)), corr]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [g.point_move, ← g.add, g.field_move, ← Function.comp_apply (f := torsion d n)
    (g := g.box), g.invariant]

end Motion

private def permute (n : ℕ) (e : Equiv.Perm (Fin d)) : Motion d n where
  perm := e
  box := e.arrowCongr (Equiv.refl (Fin n))
  move z := z ∘ e.symm
  vec z := z ∘ e.symm
  inj := fun _ _ h ↦ funext fun i ↦ by simpa using congrFun h (e i)
  point_move _ := rfl
  add _ _ := rfl
  unit i := Or.inl (by
    funext j
    simp [axis, Equiv.symm_apply_eq])

theorem corr_perm (e : Equiv.Perm (Fin d)) (z : Vec d) : corr n (z ∘ e.symm) = corr n z :=
  (permute n e).corr_move _

/-- Reflect a lattice point through the midpoint of the chosen coordinate. -/
def mirror (n : ℕ) (i : Fin d) (z : Vec d) : Vec d :=
  Function.update z i (n - 1 - z i)

/-- Reverse a displacement in one coordinate. -/
def flip (i : Fin d) (z : Vec d) : Vec d := Function.update z i (-z i)

private def reflection (n : ℕ) (i : Fin d) : Motion d n where
  perm := Equiv.refl _
  box := Function.Involutive.toPerm (fun x ↦ Function.update x i (x i).rev) (by
    intro x
    simp)
  move := mirror n i
  vec := flip i
  inj := Function.Involutive.injective (by intro z; simp [mirror])
  point_move x := by
    change point (Function.update x i (x i).rev) = _
    funext j
    by_cases hj : j = i
    · subst j
      simp only [point, Function.update_self, mirror, Fin.val_rev]
      omega
    · simp [point, mirror, hj]
  add x y := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [mirror, flip]
      abel
    · simp [mirror, flip, hj]
  unit j := by
    by_cases h : j = i
    · subst j
      right
      funext k
      by_cases hk : k = i <;> simp [flip, hk]
    · left
      simp [flip, Ne.symm h]

theorem field_mirror (i : Fin d) (z : Vec d) : field d n (mirror n i z) = field d n z :=
  (reflection n i).field_move _

theorem corr_flip (i : Fin d) (z : Vec d) : corr n (flip i z) = corr n z :=
  (reflection n i).corr_move _

private lemma int_chain {a b : ℤ} (hab : a ≤ b) (f : ℤ → ℝ)
    (h : ∀ k, a ≤ k → k < b → f k ≤ f (k + 1)) : f a ≤ f b := by
  suffices ∀ m : ℕ, a + m ≤ b → f a ≤ f (a + m) by
    simpa using this (b-a).toNat (by omega) |>.trans_eq
      (congrArg f (show a + ((b-a).toNat : ℤ) = b by omega))
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    intro hm
    rw [Nat.cast_succ, ← add_assoc] at hm ⊢
    exact (ih (by omega)).trans (h _ (by omega) (by omega))

omit [NeZero n] in
private lemma symmetric_slice {f : ℤ → ℝ}
    (hf : ∀ t, 0 ≤ f t) (hf₀ : ∀ t, t < 0 → f t = 0)
    (hs : ∀ k, f (n - 1 - k) = f k)
    (hc : ∀ k : ℤ, 0 ≤ k → k < n → f (k + 1) + f (k - 1) ≤ 2 * f k)
    {s t : ℤ} (h : s ≤ t) (hm : s + t ≤ n - 1) :
    f s ≤ f t := by
  by_cases h₀ : s < 0
  · rw [hf₀ _ h₀]
    exact hf _
  have hstep (k : ℤ) (hk : 0 ≤ k) (hk' : 2 * (k + 1) ≤ n) : f k ≤ f (k + 1) := by
    have he := int_chain (show k + 1 ≤ n - (k + 1) by omega)
      (fun j ↦ f (j - 1) - f j) (fun j hj hj' ↦ by
        rw [add_sub_cancel_right]
        linarith only [hc j (by omega) (by omega)])
    rw [show (n : ℤ) - (k + 1) - 1 = n - 1 - (k + 1) by omega, hs,
      show (n : ℤ) - (k + 1) = n - 1 - k by omega, hs, add_sub_cancel_right] at he
    linarith
  by_cases hmid : t ≤ n - 1 - t
  · exact int_chain h f (fun k hk hk' ↦ hstep k (by omega) (by omega))
  · rw [← hs t]
    exact int_chain (by omega) f (fun k hk hk' ↦ hstep k (by omega) (by omega))

omit [NeZero d] in
/-- A directional Laplacian of a zero extension agrees with the
extended Laplacian inside the slab for that coordinate. -/
theorem extend_part (f : Box d n → ℝ) (i : Fin d) (z : Vec d)
    (hl : 0 ≤ z i) (hu : z i < n) :
    extend (part i f) z = 2 * extend f z - extend f (z + axis i) - extend f (z - axis i) := by
  rcases point_or_outside n z with ⟨x, rfl⟩ | ⟨j, hj⟩
  · rw [extend_point, part_eq, extend_point]
  · have h : j ≠ i := by rintro rfl; omega
    rw [extend_zero_of_outside _ j hj, extend_zero_of_outside _ j hj,
      extend_zero_of_outside _ j (z := z + axis i) (by simpa [h] using hj),
      extend_zero_of_outside _ j (z := z - axis i) (by simpa [h] using hj)]
    simp

private lemma part_extend (i : Fin d) (z : Vec d) (hl : 0 ≤ z i) (hu : z i < n) :
    extend (part i (torsion d n)) z =
      2 * field d n z - field d n (z + axis i) - field d n (z - axis i) :=
  extend_part _ _ _ hl hu

private lemma field_concave (i : Fin d) (z : Vec d) (hl : 0 ≤ z i) (hu : z i < n) :
    field d n (z + axis i) + field d n (z - axis i) ≤ 2 * field d n z := by
  have h : 0 ≤ extend (part i (torsion d n)) z := by
    refine sum_nonneg fun x _ ↦ ?_
    split
    · exact part_nonneg i x
    · exact le_rfl
  rw [part_extend i z hl hu] at h
  linarith

/-- All sections of the zero extension are nondecreasing towards their
common midpoint. -/
theorem field_mono {x y : Vec d} (i : Fin d) (ho : ∀ j, j ≠ i → x j = y j)
    (h : x i ≤ y i) (hm : x i + y i ≤ n - 1) :
    field d n x ≤ field d n y := by
  let f t := field d n (Function.update x i t)
  have hf (k) : f k = field d n (Function.update x i k) := rfl
  have he : Function.update x i (y i) = y := by
    funext j
    by_cases hj : j = i
    · simp [hj]
    · simp [hj, ho j hj]
  suffices f (x i) ≤ f (y i) by simpa only [hf, Function.update_eq_self, he] using this
  refine symmetric_slice (fun k ↦ field_nonneg _) (fun k hk ↦ ?_) (fun k ↦ ?_)
    (fun k hk hk' ↦ ?_) h hm
  · exact extend_zero_of_outside _ i (Or.inl (by simpa using hk))
  · simpa only [f, mirror, Function.update_self, Function.update_idem] using
      field_mirror (n := n) i (Function.update x i k)
  · have hh := field_concave (n := n) i (Function.update x i k) (by simpa using hk)
      (by simpa using hk')
    have ha : Function.update x i k + axis i = Function.update x i (k + 1) := by
      funext j
      by_cases hj : j = i <;> simp [hj]
    have hb : Function.update x i k - axis i = Function.update x i (k - 1) := by
      funext j
      by_cases hj : j = i <;> simp [hj]
    rwa [ha, hb] at hh

-- Reflect across the midpoint of the two shifted sections.
private def paired (n : ℕ) (i : Fin d) (z x : Vec d) : Vec d :=
  Function.update x i ((n : ℤ) - 2 - 2 * z i - x i)

omit [NeZero d] [NeZero n] in
private lemma paired_twice (i : Fin d) (z : Vec d) :
    Function.Involutive (paired n i z) := by
  intro x
  simp [paired]

private lemma reflected_diff (i : Fin d) (z x : Vec d) :
    field d n (paired n i z x + z) - field d n (paired n i z x + z + axis i) =
      field d n (x + z + axis i) - field d n (x + z) := by
  have he : paired n i z x + z = mirror n i (x + z + axis i) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp only [paired, mirror, Pi.add_apply, Function.update_self, axis_self]
      omega
    · simp [paired, mirror, hj]
  have hf : paired n i z x + z + axis i = mirror n i (x + z) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp only [paired, mirror, Pi.add_apply, Function.update_self, axis_self]
      omega
    · simp [paired, mirror, hj]
  rw [hf, he, field_mirror, field_mirror]

/-- Moving a section one further step along any axis cannot increase the
autocorrelation. The reflected pair argument includes steps off the box. -/
theorem corr_step (i : Fin d) {z : Vec d} (hz : 0 ≤ z i) :
    corr n (z + axis i) ≤ corr n z := by
  let f x := field d n x * (field d n (x + z) - field d n (x + z + axis i))
  let e := (paired_twice (n := n) i z).toPerm _
  have hp (x : Vec d) (hx : x i ≤ e x i) : 0 ≤ f x + f (e x) := by
    change x i ≤ paired n i z x i at hx
    simp only [paired, Function.update_self] at hx
    have he : field d n x ≤ field d n (paired n i z x) := by
      apply field_mono i (fun j hj ↦ by simp [paired, hj])
      · simpa [paired] using hx
      · simp only [paired, Function.update_self]
        omega
    have hf : field d n (x + z) ≤ field d n (x + z + axis i) := by
      apply field_mono i (fun j hj ↦ by simp [hj])
      · simp
      · simp only [Pi.add_apply, axis_self]
        omega
    change 0 ≤ f x + f (paired n i z x)
    unfold f
    rw [reflected_diff]
    linarith only [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hf)]
  have hpair (x : Vec d) : 0 ≤ f x + f (e x) := by
    rcases le_total (x i) (e x i) with h | h
    · exact hp x h
    have hx : e (e x) = x := paired_twice i z x
    rw [add_comm]
    have hh := hp (e x) (by rwa [hx])
    rwa [hx] at hh
  have hs : Summable f := summable_extend_mul _ _
  have h0 : 0 ≤ ∑' x, (f x + f (e x)) := tsum_nonneg hpair
  have hs' : Summable (fun x ↦ f (e x)) := e.summable_iff.mpr hs
  rw [hs.tsum_add hs', e.tsum_eq] at h0
  have h1 : ∑' x, f x = corr n z - corr n (z + axis i) := by
    have ht (w : Vec d) : Summable (fun x ↦ field d n x * field d n (x + w)) :=
      summable_extend_mul _ _
    rw [corr_eq_tsum, corr_eq_tsum, ← (ht z).tsum_sub (ht (z + axis i))]
    exact tsum_congr fun x ↦ by simp only [f, add_assoc, mul_sub]
  linarith only [h1, h0]

private lemma corr_update (z : Vec d) (i : Fin d) {a b : ℤ} (ha : 0 ≤ a) (hab : a ≤ b) :
    corr n (Function.update z i b) ≤ corr n (Function.update z i a) := by
  have he := int_chain hab (fun k ↦ -corr n (Function.update z i k))
    (fun k hk _ ↦ by
      rw [neg_le_neg_iff]
      have h := corr_step (n := n) i (z := Function.update z i k)
        (by simpa using ha.trans hk)
      rwa [show Function.update z i k + axis i = Function.update z i (k + 1) by
        funext j; by_cases hj : j = i <;> simp [hj]] at h)
  exact neg_le_neg_iff.mp he

private lemma corr_zero_coord (z : Vec d) (i : Fin d) :
    corr n z ≤ corr n (Function.update z i 0) := by
  rcases le_total 0 (z i) with h | h
  · simpa using corr_update (n := n) z i le_rfl h
  rw [← corr_flip i z]
  exact corr_update z i le_rfl (neg_nonneg.mpr h)

private lemma corr_zero_outside (z : Vec d) (s : Finset (Fin d)) :
    corr n z ≤ corr n (fun i ↦ if i ∈ s then 0 else z i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    refine ih.trans ((corr_zero_coord _ i).trans_eq ?_)
    congr 1
    funext j
    by_cases hj : j = i <;> simp [hj]

theorem corr_axis_eq (i j : Fin d) : corr n (axis i) = corr n (axis j) := by
  have h := corr_perm (n := n) (Equiv.swap i j) (axis i)
  have he : axis i ∘ (Equiv.swap i j).symm = axis j := by
    funext k
    simp only [axis, Function.comp_apply, Equiv.symm_apply_eq, Equiv.swap_apply_left]
  rwa [he, eq_comm] at h

private lemma corr_coordinate (j : Fin d) {z : Vec d} {a : ℤ} (ha : 0 ≤ a)
    (hz : a ≤ |z j|) : corr n z ≤ corr n (Function.update (0 : Vec d) j a) := by
  have he := corr_zero_outside (n := n) z (univ.erase j)
  have hu : (fun k ↦ if k ∈ univ.erase j then 0 else z k) =
      Function.update (0 : Vec d) j (z j) := by
    funext k
    by_cases hk : k = j <;> simp [hk]
  rw [hu] at he
  refine he.trans ?_
  rcases le_total 0 (z j) with h | h
  · exact corr_update 0 j ha (by rwa [abs_of_nonneg h] at hz)
  rw [← corr_flip j, flip, Function.update_self, Function.update_idem]
  exact corr_update 0 j ha (by rwa [abs_of_nonpos h] at hz)

/-- **Every nonzero displacement.** The largest overlap of the torsion
function with any nontrivial translate occurs at a nearest neighbour. -/
theorem corr_le_axis (i : Fin d) {z : Vec d} (hz : z ≠ 0) : corr n z ≤ corr n (axis i) := by
  obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by
    by_contra! h
    exact hz (funext h)
  have h₁ : axis j = Function.update (0 : Vec d) j 1 := by
    funext k
    by_cases hk : k = j <;> simp [hk]
  rw [corr_axis_eq i j, h₁]
  exact corr_coordinate j (by norm_num) (by have := abs_pos.mpr hj; omega)

theorem corr_neg_axis (i : Fin d) : corr n (-axis i) = corr n (axis i) := by
  rw [← corr_flip i (axis i)]
  congr 1
  funext j
  by_cases h : j = i <;> simp [flip, h]

/-- The same value at all distinct-axis diagonals. -/
theorem corr_diag {i j k l : Fin d} (hij : i ≠ j) (hkl : k ≠ l) :
    corr n (axis i + axis j) = corr n (axis k + axis l) := by
  let u := Equiv.swap i k
  let e := u.trans (Equiv.swap (u j) l)
  have ha : u i = k := Equiv.swap_apply_left _ _
  have hb : k ≠ u j := by rw [← ha]; exact u.injective.ne hij
  have h₁ : e i = k :=
    (congrArg (Equiv.swap (u j) l) ha).trans (Equiv.swap_apply_of_ne_of_ne hb hkl)
  have h₂ : e j = l := Equiv.swap_apply_left _ _
  rw [← corr_perm e (axis i + axis j)]
  congr 1
  funext x
  simp only [Function.comp_apply, Pi.add_apply, axis, Equiv.symm_apply_eq, h₁, h₂]

theorem corr_add_flip {i j : Fin d} (h : i ≠ j) :
    corr n (axis i - axis j) = corr n (axis i + axis j) := by
  rw [← corr_flip j (axis i + axis j)]
  congr 1
  funext k
  by_cases hk : k = j
  · subst k
    simp [flip, Ne.symm h]
  · simp [flip, hk]

theorem corr_neg_add {i j : Fin d} (h : i ≠ j) :
    corr n (-axis i + axis j) = corr n (axis i + axis j) := by
  rw [add_comm, ← sub_eq_add_neg, corr_add_flip h.symm, add_comm]

theorem corr_neg_sub {i j : Fin d} (h : i ≠ j) :
    corr n (-axis i - axis j) = corr n (axis i + axis j) := by
  rw [← corr_flip j (-axis i - axis j), ← corr_neg_add h]
  congr 1
  funext k
  by_cases hk : k = j
  · subst k
    simp [flip, Ne.symm h]
  · simp [flip, hk]

private lemma corr_self : corr n (0 : Vec d) = ∑ x, torsion d n x * torsion d n x := by
  simp [corr]

private lemma corr_back (i : Fin d) : ∑ x, torsion d n x * field d n (point x - axis i) =
    corr n (axis i) := by
  rw [← corr_neg_axis i, corr]
  simp only [sub_eq_add_neg]

private lemma part_sum_eq (i : Fin d) :
    ∑ x, torsion d n x * part i (torsion d n) x =
      2 * (corr n (0 : Vec d) - corr n (axis i)) := by
  simp_rw [part_eq, ← show field d n = extend (torsion d n) from rfl,
    mul_sub, mul_left_comm (torsion d n _) (2 : ℝ), sum_sub_distrib, ← mul_sum]
  rw [corr_self, corr_back, show (∑ x, torsion d n x * field d n (point x + axis i)) =
    corr n (axis i) from rfl]
  ring

/-- Nearest-neighbour loss of autocorrelation is exactly the rigidity
divided by twice the dimension. -/
theorem corr_loss (i : Fin d) :
    corr n (0 : Vec d) - corr n (axis i) = rigidity d n / (2 * d) := by
  have he : ∑ j, ∑ x, torsion d n x * part j (torsion d n) x = rigidity d n := by
    rw [sum_comm]
    simp [← mul_sum, sum_part, rigidity]
  have hs (j : Fin d) : ∑ x, torsion d n x * part j (torsion d n) x =
      2 * (corr n (0 : Vec d) - corr n (axis i)) := (part_sum_eq j).trans (by rw [corr_axis_eq j i])
  simp_rw [hs] at he
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at he
  have hd := NeZero.pos d
  rw [eq_div_iff (by positivity)]
  linarith only [he]

private lemma part_cross {i j : Fin d} (h : i ≠ j) :
    ∑ x, part i (torsion d n) x * part j (torsion d n) x =
      4 * (corr n (0 : Vec d) - 2 * corr n (axis i) + corr n (axis i + axis j)) := by
  have he : ∑ x, part i (torsion d n) x * part j (torsion d n) x =
      ∑ x, part i (part j (torsion d n)) x * torsion d n x := by
    rw [sum_part_mul, sum_part_mul]
    simp only [mul_comm]
  have ht (v : Vec d) (hv : v j = 0) :
      ∑ x, extend (part j (torsion d n)) (point x + v) * torsion d n x =
        2 * corr n v - corr n (v + axis j) - corr n (v - axis j) := by
    have hu (x : Box d n) := part_extend (n := n) j (point x + v)
      (by simp [point, hv]) (by simp [point, hv])
    simp_rw [hu]
    simp only [corr, sub_eq_add_neg, add_assoc, mul_comm (torsion d n _),
      ← sum_neg_distrib, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring
  rw [he]
  have hs (x : Box d n) : part i (part j (torsion d n)) x * torsion d n x =
      2 * (torsion d n x * part j (torsion d n) x) -
        extend (part j (torsion d n)) (point x + axis i) * torsion d n x -
        extend (part j (torsion d n)) (point x + -axis i) * torsion d n x := by
    rw [part_eq, sub_eq_add_neg (point x)]
    ring
  simp_rw [hs, sum_sub_distrib, ← mul_sum]
  rw [part_sum_eq, ht (axis i) (axis_ne h.symm), ht (-axis i) (by simp [h.symm]),
    corr_neg_axis, corr_neg_add h, corr_neg_sub h, corr_add_flip h, corr_axis_eq j i]
  ring

/-- Strict positivity at every site follows already from the unit source. -/
theorem torsion_pos (x : Box d n) : 0 < torsion d n x := by
  have h : 1 ≤ (d : ℝ) * (2 * torsion d n x) := by
    rw [← sum_part x]
    have hi (i : Fin d) : part i (torsion d n) x ≤ 2 * torsion d n x := by
      rw [part_eq]
      exact (sub_le_self _ (field_nonneg _)).trans (sub_le_self _ (field_nonneg _))
    simpa using sum_le_sum (s := univ) fun i _ ↦ hi i
  have hd : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  exact pos_of_mul_pos_right
    (pos_of_mul_pos_right (zero_lt_one.trans_le h) hd.le) (by norm_num)

theorem rigidity_pos : 0 < rigidity d n :=
  sum_pos (fun x _ ↦ torsion_pos x) univ_nonempty

theorem corr_pos : 0 < corr n (0 : Vec d) := by
  rw [corr_self]
  exact sum_pos (fun x _ ↦ mul_pos (torsion_pos x) (torsion_pos x)) univ_nonempty

/-- Excess of the mean overlap of the four endpoints of a corner
over the nearest-neighbour overlap. -/
def excess (n : ℕ) [NeZero n] (i j : Fin d) : ℝ :=
  (corr n (0 : Vec d) - 2 * corr n (axis i) + corr n (axis i + axis j)) / 4

theorem excess_eq {i j : Fin d} (h : i ≠ j) :
    16 * excess n i j = ∑ x, part i (torsion d n) x * part j (torsion d n) x := by
  rw [part_cross h, excess]
  ring

theorem excess_nonneg {i j : Fin d} (h : i ≠ j) : 0 ≤ excess n i j := by
  have hn := (excess_eq (n := n) h).trans_ge
    (sum_nonneg fun x _ ↦ mul_nonneg (part_nonneg i x) (part_nonneg j x))
  linarith

private lemma spread (x : Box d n) :
    (d : ℝ) * ∑ i, ∑ j ∈ univ.erase i,
      part i (torsion d n) x * part j (torsion d n) x ≤ d - 1 := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin d ↦ (1 : ℝ))
    (fun i ↦ part i (torsion d n) x)
  simp [sum_part] at h
  simp only [sum_erase_eq_sub (mem_univ _), ← mul_sum, sum_part, mul_one, sum_sub_distrib]
  simp only [sq] at h
  linarith

/-- The corner excess costs only a volume term, of lower order than
the rigidity. The constant is attained on the one-site box. -/
theorem excess_le {i j : Fin d} (h : i ≠ j) :
    excess n i j ≤ (n : ℝ) ^ d / (16 * (d : ℝ) ^ 2) := by
  have hd : 1 < d := by
    have := i.isLt
    have := j.isLt
    have := Fin.val_ne_of_ne h
    omega
  have hd' : (0 : ℝ) < d - 1 := by exact sub_pos.mpr (by exact_mod_cast hd)
  have hs (k : Fin d) : ∑ l ∈ univ.erase k, ∑ x,
      part k (torsion d n) x * part l (torsion d n) x =
      (d - 1 : ℝ) * (16 * excess n i j) := by
    have he (l : Fin d) (hl : l ∈ univ.erase k) : ∑ x,
        part k (torsion d n) x * part l (torsion d n) x = 16 * excess n i j := by
      have hkl : k ≠ l := (ne_of_mem_erase hl).symm
      rw [← excess_eq hkl, excess, excess, corr_diag hkl h, corr_axis_eq k i]
    rw [sum_congr rfl he, sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ k),
      card_univ, Fintype.card_fin, Nat.cast_sub hd.le, Nat.cast_one]
  have hp := sum_le_sum (s := univ) fun (x : Box d n) _ ↦ spread x
  rw [← mul_sum, sum_comm] at hp
  simp_rw [sum_comm (s := (univ : Finset (Box d n))) (t := univ.erase _), hs] at hp
  simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fin, Box, Fintype.card_fun,
    Nat.cast_pow] at hp
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hd'
  linarith only [hp]


-- Subtract the common face value from the sum of the two neighbours.
-- This combination vanishes just outside either end of a coordinate
-- line. Thus its Dirichlet Laplacian has no boundary remainder there.
private def neighbours (n : ℕ) [NeZero n] (i : Fin d) (z : Vec d) : ℝ :=
  field d n (z + axis i) + field d n (z - axis i) - field d n (Function.update z i 0)

private lemma neighbours_extend (i : Fin d) {z : Vec d} (hl : -1 ≤ z i) (hu : z i ≤ n) :
    extend (neighbours n i ∘ point (n := n)) z = neighbours n i z := by
  rcases point_or_outside n z with ⟨x, rfl⟩ | ⟨j, hj⟩
  · rw [extend_point]; rfl
  rw [extend_zero_of_outside _ j hj, neighbours]
  by_cases h : j = i
  · subst j
    rcases hj with h | h
    · have he : z + axis i = Function.update z i 0 := by
        funext k
        by_cases hk : k = i
        · simp [hk]; omega
        · simp [hk]
      unfold field
      rw [he, extend_zero_of_outside _ i (z := z - axis i)
        (Or.inl (by simp; omega))]
      ring
    · have he : mirror n i (z - axis i) = Function.update z i 0 := by
        funext k
        by_cases hk : k = i
        · simp [mirror, hk]; omega
        · simp [mirror, hk]
      rw [← field_mirror i (z - axis i), he]
      unfold field
      rw [extend_zero_of_outside _ i (z := z + axis i) (Or.inr (by simp; omega))]
      ring
  · unfold field
    rw [extend_zero_of_outside _ j (z := z + axis i) (by simpa [h] using hj),
      extend_zero_of_outside _ j (z := z - axis i) (by simpa [h] using hj),
      extend_zero_of_outside _ j (z := Function.update z i 0) (by simpa [h] using hj)]
    simp

private lemma neighbours_nonneg (hn : 2 ≤ n) (i : Fin d) (x : Box d n) :
    0 ≤ neighbours n i (point x) := by
  rw [neighbours, sub_nonneg]
  have hf (z : Vec d) (hz : 0 ≤ z i) (hz' : z i < n)
      (he : ∀ j, j ≠ i → point x j = z j) :
      field d n (Function.update (point x) i 0) ≤ field d n z := by
    apply field_mono i (fun j hj ↦ by simp [hj, he j hj])
    · simpa using hz
    · rw [Function.update_self]; omega
  have hx : 0 ≤ point x i ∧ point x i < n := by simp [point]
  by_cases h : point x i + 1 < n
  · exact (hf (point x + axis i) (by simp; omega) (by simpa using h)
      (fun j hj ↦ by simp [hj])).trans (le_add_of_nonneg_right (field_nonneg _))
  · exact (hf (point x - axis i) (by simp; omega) (by simp; omega)
      (fun j hj ↦ by simp [hj])).trans (le_add_of_nonneg_left (field_nonneg _))

private lemma neighbours_part (i : Fin d) (x : Box d n) :
    part i (neighbours n i ∘ point) x =
      2 * field d n (point x + axis i) + 2 * field d n (point x - axis i) -
      2 * torsion d n x - field d n (point x + (axis i + axis i)) -
      field d n (point x + (-axis i - axis i)) := by
  have hx : 0 ≤ point x i ∧ point x i < n := by simp [point]
  have he (z : Vec d) (hz : ∀ j, j ≠ i → z j = 0) :
      Function.update (point x + z) i 0 = Function.update (point x) i 0 := by
    funext j
    by_cases h : j = i <;> simp [h, hz j]
  rw [part_eq, neighbours_extend i (by simp; omega) (by simp; omega),
    neighbours_extend i (by simp; omega) (by simp; omega)]
  simp only [Function.comp_apply, neighbours, add_sub_cancel_right, sub_add_cancel, field_point]
  simp only [sub_eq_add_neg, add_assoc, he (axis i) (fun _ h ↦ axis_ne h),
    he (-axis i) (fun _ h ↦ by simp [h])]
  ring


private lemma corr_neg_two (i : Fin d) :
    corr n (-axis i - axis i) = corr n (axis i + axis i) := by
  rw [← corr_flip i (axis i + axis i)]
  congr 1
  funext j
  by_cases h : j = i <;> simp [flip, h]

private lemma neighbours_sum (i : Fin d) :
    ∑ x, neighbours n i (point x) * part i (torsion d n) x =
      4 * corr n (axis i) - 2 * corr n (0 : Vec d) - 2 * corr n (axis i + axis i) := by
  let f := neighbours n i ∘ point (n := n)
  have he : ∑ x, neighbours n i (point x) * part i (torsion d n) x =
      ∑ x, torsion d n x * part i f x := by
    have hs : ∑ x, part i (torsion d n) x * f x =
        ∑ x, part i f x * torsion d n x := by
      rw [sum_part_mul, sum_part_mul]
      simp only [mul_comm]
    exact (sum_congr rfl fun x _ ↦ mul_comm _ _).trans
      (hs.trans (sum_congr rfl fun x _ ↦ mul_comm _ _))
  rw [he]
  have hm (x : Box d n) : torsion d n x * part i f x =
      2 * (torsion d n x * field d n (point x + axis i)) +
      2 * (torsion d n x * field d n (point x - axis i)) -
      2 * (torsion d n x * torsion d n x) -
      torsion d n x * field d n (point x + (axis i + axis i)) -
      torsion d n x * field d n (point x + (-axis i - axis i)) := by
    unfold f
    rw [neighbours_part]
    ring
  simp_rw [hm, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  rw [corr_back, ← corr_self,
    show (∑ x, torsion d n x * field d n (point x + (axis i + axis i))) =
      corr n (axis i + axis i) from rfl,
    show (∑ x, torsion d n x * field d n (point x + (-axis i - axis i))) =
      corr n (-axis i - axis i) from rfl, corr_neg_two,
    show (∑ x, torsion d n x * field d n (point x + axis i)) = corr n (axis i) from rfl]
  ring

/-- A double step along an axis loses at least twice the nearest-neighbour
loss. The two-step displacement is especially useful for plaquette tests. -/
theorem corr_two_le (hn : 2 ≤ n) (i : Fin d) :
    corr n (axis i + axis i) ≤ 2 * corr n (axis i) - corr n (0 : Vec d) := by
  have h := (neighbours_sum (n := n) i).symm.trans_ge (sum_nonneg fun x _ ↦
    mul_nonneg (neighbours_nonneg hn i x) (part_nonneg i x))
  linarith only [h]

/-- If a coordinate of the displacement has modulus at least two,
the overlap is at most the one-step diagonal overlap. -/
theorem corr_far {i j : Fin d} (h : i ≠ j) (hn : 2 ≤ n)
    {z : Vec d} (k : Fin d) (hk : 2 ≤ |z k|) :
    corr n z ≤ corr n (axis i + axis j) := by
  have he : Function.update (0 : Vec d) k 2 = axis k + axis k := by
    funext t
    by_cases ht : t = k <;> simp [ht]
  refine (corr_coordinate k (by norm_num) hk).trans ?_
  rw [he]
  apply (corr_two_le hn k).trans
  rw [corr_axis_eq k i]
  have hx := excess_nonneg (n := n) h
  unfold excess at hx
  linarith only [hx]


private lemma source_sum (i : Fin d) :
    ∑ x, part i (torsion d n) x = (n : ℝ) ^ d / d := by
  have he (j : Fin d) :
      ∑ x, part i (torsion d n) x = ∑ x, part j (torsion d n) x := by
    let g := permute n (Equiv.swap i j)
    have hp : g.perm i = j := Equiv.swap_apply_left _ _
    rw [← Equiv.sum_comp g.box (fun x ↦ part j (torsion d n) x)]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [← hp, ← g.part_comp, g.invariant]
  have hs : ∑ _ : Fin d, ∑ x, part i (torsion d n) x = (n : ℝ) ^ d := by
    rw [sum_congr rfl (g := fun j ↦ ∑ x, part j (torsion d n) x) (fun j _ ↦ he j),
      sum_comm]
    simp [sum_part, Box]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hd := NeZero.pos d
  rw [eq_div_iff (by positivity), mul_comm, hs]

private lemma source_le (i : Fin d) (x : Box d n) : part i (torsion d n) x ≤ 1 :=
  (single_le_sum (f := fun j ↦ part j (torsion d n) x)
    (fun j _ ↦ part_nonneg j x) (mem_univ i)).trans_eq (sum_part x)

-- The first difference decreases by at most one at each step. The
-- exterior values are zero, so the slopes at the ends are opposite.
private lemma face_le (i : Fin d) (z : Vec d) :
    field d n (Function.update z i 0) ≤ n / 2 := by
  let f (k : ℤ) := field d n (Function.update z i k)
  have he (k : ℤ) (hk : 0 ≤ k) (hk' : k < n) :
      2 * f k - f (k + 1) - f (k - 1) ≤ 1 := by
    let p := Function.update z i k
    have ha : p + axis i = Function.update z i (k + 1) := by
      funext j
      by_cases h : j = i <;> simp [p, h]
    have hb : p - axis i = Function.update z i (k - 1) := by
      funext j
      by_cases h : j = i <;> simp [p, h]
    have hx := part_extend (n := n) i p (by simpa [p] using hk) (by simpa [p] using hk')
    rw [ha, hb] at hx
    refine hx.symm.trans_le ?_
    rcases point_or_outside n p with ⟨x, h⟩ | ⟨j, hj⟩
    · rw [← h, extend_point]
      exact source_le i x
    · rw [extend_zero_of_outside _ j hj]; norm_num
  have h := int_chain (show (0 : ℤ) ≤ n by omega) (fun k ↦ f k - f (k - 1) + k)
    (fun k hk hk' ↦ by
      rw [add_sub_cancel_right, Int.cast_add, Int.cast_one]
      linarith only [he k hk hk'])
  have h₀ : f (-1) = 0 := extend_zero_of_outside _ i (Or.inl (by simp))
  have h₁ : f n = 0 := extend_zero_of_outside _ i (Or.inr (by simp))
  have hm : f ((n : ℤ) - 1) = f 0 := by
    simpa only [f, mirror, Function.update_self, Function.update_idem, sub_zero] using
      field_mirror (n := n) i (Function.update z i 0)
  rw [zero_sub, h₀, h₁, hm, Int.cast_zero, Int.cast_natCast] at h
  change f 0 ≤ _
  linarith only [h]

/-- The departure of the two-step loss from four times the one-step
loss is a boundary correction, with an explicit bound of order `n^(d+1)`. -/
theorem corr_two_error (i : Fin d) :
    let E := corr n (axis i + axis i) + 3 * corr n (0 : Vec d) - 4 * corr n (axis i)
    0 ≤ E ∧ E ≤ (n : ℝ) ^ d * (n + 2) / (4 * d) := by
  let p := part i (torsion d n)
  let b (x : Box d n) := field d n (Function.update (point x) i 0)
  have he : ∑ x, (p x + b x) * p x =
      2 * (corr n (axis i + axis i) + 3 * corr n (0 : Vec d) - 4 * corr n (axis i)) := by
    have hx (x : Box d n) : (p x + b x) * p x =
        2 * (torsion d n x * p x) - neighbours n i (point x) * p x := by
      change (part i _ x + b x) * p x = _
      rw [part_eq]
      unfold b neighbours field
      ring
    simp_rw [hx, sum_sub_distrib, ← mul_sum]
    unfold p
    rw [part_sum_eq, neighbours_sum]
    ring
  have hh := sum_nonneg (s := univ) fun x _ ↦ mul_nonneg
    (add_nonneg (part_nonneg (n := n) i x) (show 0 ≤ b x from field_nonneg _))
    (part_nonneg i x)
  change 0 ≤ ∑ x, (p x + b x) * p x at hh
  have hu : ∑ x, (p x + b x) * p x ≤ (1 + n / 2) * ((n : ℝ) ^ d / d) := by
    rw [← source_sum i, mul_sum]
    exact sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right
      (add_le_add (source_le i x) (face_le i _)) (part_nonneg i x)
  dsimp
  rw [he] at hh hu
  refine ⟨by linarith only [hh], ?_⟩
  have heq : (1 + n / 2) * ((n : ℝ) ^ d / d) =
      2 * ((n : ℝ) ^ d * (n + 2) / (4 * d)) := by ring
  rw [heq] at hu
  linarith only [hu]

end TNLean.PEPS.BoxWeights.Lattice
