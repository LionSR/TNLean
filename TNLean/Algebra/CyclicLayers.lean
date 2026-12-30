/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.CyclicBuffers

/-!
# Layer rigidity for arbitrary functions on short cyclic intervals

Strictly below half the ring length the two replacement sites can
interact with each other. Descending in the separation of the original
pair controls this interaction. At the same time, the mixed difference
can be trimmed to the arc between the endpoints. This leaves enough
unused sites to pad to the prescribed weight.
-/

@[expose] public section

open Finset

namespace ZMod

variable {V ι : Type*} [DecidableEq V] [Fintype ι] {T : ι → Finset V}
  {f : ι → Finset V → ℝ} {N L k d : ℕ} {E : ℝ} {i j v : V}

private def Flat (F : Finset V → ℝ) (k : ℕ) (i j : V) : Prop :=
  ∀ A : Finset V, i ∉ A → j ∉ A → A.card + 2 ≤ k → mixedDifference F i j A = 0

private theorem Flat.symm {F : Finset V → ℝ} (h : Flat F k i j) : Flat F k j i := by
  intro A hj hi hA
  have he := h A hi hj hA
  unfold mixedDifference at *
  rw [insert_comm]
  linarith only [he]

private theorem Flat.insert_eq {F : Finset V → ℝ} (h : Flat F k i v) (hij : i ≠ j) (hv : v ≠ j)
    (A : Finset V) (hi : i ∉ A) (hu : v ∉ A) (hc : A.card + 3 ≤ k) :
    mixedDifference F i j (insert v A) = mixedDifference F i j A := by
  have he := h (insert j A) (by simp [hij, hi]) (by simp [hv, hu])
    (by have := card_insert_le j A; omega)
  have he' := h A hi hu (by omega)
  unfold mixedDifference at *
  rw [insert_comm j v]
  linarith only [he, he']

private theorem insert_irrelevant (hf : ∀ t, IsLocalOn (f t) (T t))
    (ht : ¬∃ t, i ∈ T t ∧ j ∈ T t ∧ v ∈ T t) (A : Finset V) :
    mixedDifference (fun B ↦ ∑ t, f t B) i j (insert v A) =
      mixedDifference (fun B ↦ ∑ t, f t B) i j A := by
  rw [mixedDifference_sum, mixedDifference_sum]
  refine sum_congr rfl fun t _ ↦ ?_
  by_cases h : i ∈ T t ∧ j ∈ T t
  · exact ((hf t).mixedDifference i j).insert_eq (fun hv ↦ ht ⟨t, h.1, h.2, hv⟩) A
  rw [(hf t).mixedDifference_eq_zero h, (hf t).mixedDifference_eq_zero h]

private theorem trim {F : Finset V → ℝ} {D : Finset V}
    (h : ∀ v ∉ D, ∀ A : Finset V, i ∉ A → j ∉ A → v ∉ A → A.card + 3 ≤ k →
      mixedDifference F i j (insert v A) = mixedDifference F i j A)
    (A : Finset V) (hi : i ∉ A) (hj : j ∉ A) (ha : A.card + 2 ≤ k) :
    mixedDifference F i j A = mixedDifference F i j (A ∩ D) := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hs : A ⊆ D
    · rw [inter_eq_left.mpr hs]
    obtain ⟨v, hv, hv'⟩ := not_subset.mp hs
    have he : (A.erase v) ∩ D = A ∩ D := by
      ext u
      by_cases hu : u = v <;> simp [hu, hv']
    have hi' : i ∉ A.erase v := fun h ↦ hi (mem_erase.mp h).2
    have hj' : j ∉ A.erase v := fun h ↦ hj (mem_erase.mp h).2
    have hc := card_erase_add_one hv
    have hu := h v hv' (A.erase v) hi' hj' (notMem_erase _ _) (by omega)
    rw [insert_erase hv, ih _ (erase_ssubset hv) hi' hj' (by omega), he] at hu
    exact hu

variable {e : V ≃ ZMod N}

private def FlatFrom (e : V ≃ ZMod N) (F : Finset V → ℝ) (k d : ℕ) : Prop :=
  ∀ ⦃i j : V⦄ ⦃s : ℕ⦄, d ≤ s → s + d ≤ N → e j = e i + s → Flat F k i j

omit [DecidableEq V] in
private theorem step_ne {s : ℕ} (hs : 0 < s) (hu : s < N) (he : e j = e i + s) : i ≠ j := by
  intro h
  rw [h] at he
  have hh := congrArg ZMod.val (add_left_cancel ((add_zero (e j)).trans he))
  rw [val_zero, val_natCast_of_lt hu] at hh
  omega

private def arc (e : V ≃ ZMod N) (i : V) (d : ℕ) : Finset V :=
  (range (d + 1)).image fun a : ℕ ↦ e.symm (e i + a)

private theorem in_arc (he : e j = e i + d) : j ∈ arc e i d :=
  mem_image.mpr ⟨d, mem_range.mpr (by omega), by rw [← he]; simp⟩

private theorem not_in_arc {s : ℕ} (hs : d < s) (hu : s < N)
    (he : e j = e i + s) : j ∉ arc e i d := by
  intro h
  obtain ⟨a, ha, hh⟩ := mem_image.mp h
  have h' := congrArg e hh
  rw [Equiv.apply_symm_apply, he] at h'
  have hv := congrArg ZMod.val (add_left_cancel h')
  have := mem_range.mp ha
  rw [val_natCast_of_lt (by omega), val_natCast_of_lt hu] at hv
  omega

omit [Fintype ι] in
private theorem larger_pair (hN : 2 * L < N) (hT : ∀ t, FitsCyclicInterval e (T t) L)
    (hd : d < L) (he : e j = e i + d) (hv : v ∉ arc e i d)
    (ht : ∃ t, i ∈ T t ∧ j ∈ T t ∧ v ∈ T t)
    {F : Finset V → ℝ} (h : FlatFrom e F k (d + 1)) :
    Flat F k i v ∨ Flat F k j v := by
  obtain ⟨t, hi, hj, hvt⟩ := ht
  obtain ⟨z, hz⟩ := hT t
  obtain ⟨a, ha, hai⟩ := mem_image.mp (hz hi)
  obtain ⟨b, hb, hbj⟩ := mem_image.mp (hz hj)
  obtain ⟨c, hc, hcv⟩ := mem_image.mp (hz hvt)
  have h₁ : e i = z + a := by rw [← hai]; simp
  have h₂ : e j = z + b := by rw [← hbj]; simp
  have h₃ : e v = z + c := by rw [← hcv]; simp
  simp only [mem_range] at ha hb hc
  rw [h₁, h₂, add_assoc, ← Nat.cast_add] at he
  have hb' := congrArg ZMod.val (add_left_cancel he)
  rw [val_natCast_of_lt (by omega), val_natCast_of_lt (by omega)] at hb'
  by_cases hca : c < a
  · right
    apply Flat.symm
    exact h (s := b - c) (by omega) (by omega)
      (by rw [h₂, h₃, Nat.cast_sub (by omega : c ≤ b)]; abel)
  by_cases hbc : b < c
  · exact Or.inl (h (s := c - a) (by omega) (by omega)
      (by rw [h₁, h₃, Nat.cast_sub (by omega : a ≤ c)]; abel))
  exfalso
  apply hv
  refine mem_image.mpr ⟨c - a, mem_range.mpr (by omega), ?_⟩
  apply e.injective
  rw [Equiv.apply_symm_apply, h₁, h₃, Nat.cast_sub (by omega : a ≤ c)]
  abel

variable [NeZero N]

private theorem flat_step (hN : 2 * L < N) (hT : ∀ t, FitsCyclicInterval e (T t) L)
    (hf : ∀ t, IsLocalOn (f t) (T t)) (hk : k + L ≤ N)
    (hc : ∀ A : Finset V, A.card = k → ∑ t, f t A = E)
    (hd₀ : 0 < d) (hd : d < L) (he : e j = e i + d)
    (h : FlatFrom e (fun A ↦ ∑ t, f t A) k (d + 1)) :
    Flat (fun A ↦ ∑ t, f t A) k i j := by
  let : Fintype V := Fintype.ofEquiv _ e.symm
  let F (A : Finset V) := ∑ t, f t A
  let D := arc e i d
  have hiD : i ∈ D := mem_image.mpr ⟨0, mem_range.mpr (by omega), by simp⟩
  have hjD : j ∈ D := in_arc he
  have hij := step_ne hd₀ (by omega) he
  have htrim (A : Finset V) (hi : i ∉ A) (hj : j ∉ A) (ha : A.card + 2 ≤ k) :
      mixedDifference F i j A = mixedDifference F i j (A ∩ D) := by
    refine trim ?_ A hi hj ha
    intro v hv B h₁ h₂ h₃ hb
    by_cases ht : ∃ t, i ∈ T t ∧ j ∈ T t ∧ v ∈ T t
    · rcases larger_pair hN hT hd he hv ht h with hm | hm
      · exact hm.insert_eq hij (ne_of_mem_of_not_mem hjD hv).symm B h₁ h₃ hb
      · have hh := hm.insert_eq hij.symm (ne_of_mem_of_not_mem hiD hv).symm B h₂ h₃ hb
        unfold mixedDifference at hh ⊢
        rw [insert_comm j i, insert_comm j i] at hh
        linarith only [hh]
    · exact insert_irrelevant hf ht B
  let x := e.symm (e j - L)
  let y := e.symm (e i + L)
  have hx : e j = e x + L := by simp [x]
  have hy : e y = e i + L := e.apply_symm_apply _
  have hx' : e x = e i + ((N + d - L : ℕ) : ZMod N) := by
    rw [Nat.cast_sub (by omega : L ≤ N + d), Nat.cast_add, natCast_self, zero_add]
    exact (e.apply_symm_apply _).trans (by rw [he]; abel)
  have hxy : e y = e x + ((2 * L - d : ℕ) : ZMod N) := by
    rw [hy, hx', Nat.cast_sub (by omega : L ≤ N + d),
      Nat.cast_sub (by omega : d ≤ 2 * L), Nat.cast_add, natCast_self, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have nx : x ∉ D := not_in_arc (by omega) (by omega) hx'
  have ny : y ∉ D := not_in_arc hd (by omega) hy
  have nxy := step_ne (by omega) (by omega) hxy
  intro A hi hj ha
  let B := A ∩ D
  have hb : B.card + 2 ≤ k := le_trans (Nat.add_le_add_right (card_le_card inter_subset_left) 2) ha
  have hd' : D.card ≤ L := (card_image_le.trans_eq (card_range _)).trans hd
  have hpad : k - 2 - B.card ≤ (insert x (insert y D))ᶜ.card := by
    rw [card_compl, card_insert_of_notMem (by simp [nx, nxy]), card_insert_of_notMem ny,
      Fintype.card_congr e, ZMod.card]
    omega
  obtain ⟨P, hp⟩ := powersetCard_nonempty.mpr hpad
  obtain ⟨hp', hpc⟩ := mem_powersetCard.mp hp
  have hP (v) (hv : v ∈ P) : v ≠ x ∧ v ≠ y ∧ v ∉ D := by simpa using hp' hv
  have hPD : Disjoint P D := disjoint_left.mpr fun v hv ↦ (hP v hv).2.2
  have hcard : (P ∪ B).card + 2 = k := by
    rw [card_union_of_disjoint (hPD.mono_right inter_subset_right)]
    change P.card + B.card + 2 = k
    omega
  have ni : i ∉ P ∪ B := fun hi' ↦ (mem_union.mp hi').elim
    (fun hp ↦ (hP i hp).2.2 hiD) (fun hb ↦ hi (mem_inter.mp hb).1)
  have nj : j ∉ P ∪ B := fun hj' ↦ (mem_union.mp hj').elim
    (fun hp ↦ (hP j hp).2.2 hjD) (fun hb ↦ hj (mem_inter.mp hb).1)
  have nx' : x ∉ P ∪ B := fun hx ↦ (mem_union.mp hx).elim
    (fun hp ↦ (hP x hp).1 rfl) (fun hb ↦ nx (mem_inter.mp hb).2)
  have ny' : y ∉ P ∪ B := fun hy ↦ (mem_union.mp hy).elim
    (fun hp ↦ (hP y hp).2.1 rfl) (fun hb ↦ ny (mem_inter.mp hb).2)
  have hpB : (P ∪ B) ∩ D = A ∩ D := by
    rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp hPD, empty_union,
      inter_eq_left.mpr (show B ⊆ D from inter_subset_right)]
  have ht := htrim _ ni nj hcard.le
  rw [hpB] at ht
  change mixedDifference F i j A = 0
  rw [htrim A hi hj ha, ← ht]
  exact mixedDifference_eq_zero_of_exchange hc hij (step_ne (by omega) (by omega) hy)
    (step_ne (by omega) (by omega) hx) nxy _ hcard ni nj nx' ny'
    (h hd (by omega) hy _ ni ny' hcard.le) (h hd (by omega) hx _ nx' nj hcard.le)
    (h (by omega) (by omega) hxy _ nx' ny' hcard.le)

omit [DecidableEq V] [NeZero N] in
private theorem flip_step {s : ℕ} (hs : s ≤ N) (he : e j = e i + s) :
    e i = e j + ((N - s : ℕ) : ZMod N) := by
  rw [he, Nat.cast_sub hs, natCast_self]
  abel

private theorem flat_from (hN : 2 * L < N) (hT : ∀ t, FitsCyclicInterval e (T t) L)
    (hf : ∀ t, IsLocalOn (f t) (T t)) (hk : k + L ≤ N)
    (hc : ∀ A : Finset V, A.card = k → ∑ t, f t A = E)
    (d : ℕ) (hd : 0 < d) : FlatFrom e (fun A ↦ ∑ t, f t A) k d := by
  by_cases hl : L ≤ d
  · intro i j s hlo hhi he A _ _ _
    exact mixedDifference_eq_zero_of_no_support hf
      (fun t ↦ (hT t).not_both (hl.trans hlo) (by omega) he) A
  have h := flat_from hN hT hf hk hc (d + 1) (by omega)
  intro i j s hlo hhi he
  by_cases h₁ : d = s
  · subst s
    exact flat_step hN hT hf hk hc hd (by omega) he h
  by_cases h₂ : s + d = N
  · have he' := flip_step (by omega) he
    rw [show N - s = d by omega] at he'
    exact (flat_step hN hT hf hk hc hd (by omega) he' h).symm
  exact h (by omega) (by omega) he
termination_by L - d

/-- **Cyclic layer rigidity.** If a sum of arbitrary real functions
on intervals shorter than half the ring is constant on a nontrivial
layer leaving at least `L` empty sites, it is affine in the count up to
that layer. For an interior layer it is affine on all configurations. -/
theorem FitsCyclicInterval.exists_affine (hN : 2 * L < N)
    (hT : ∀ t, FitsCyclicInterval e (T t) L) (hf : ∀ t, IsLocalOn (f t) (T t))
    (hk₀ : 0 < k) (hk' : k < N) (hk : k + L ≤ N)
    (hc : ∀ A : Finset V, A.card = k → ∑ t, f t A = E) :
    ∃ a : ℝ, ∀ A : Finset V, A.card ≤ k ∨ L ≤ k →
      ∑ t, f t A = E + ((A.card : ℝ) - k) * a := by
  let : Fintype V := Fintype.ofEquiv _ e.symm
  have hcard := (Fintype.card_congr e).trans (ZMod.card N)
  apply exists_affine_of_mixedDifference_eq_zero (fun t ↦ (hT t).card_le) hf hk₀
    (by omega) hc
  intro i j hij
  have he : e j = e i + ((e j - e i).val : ZMod N) := by simp
  have hp : 0 < (e j - e i).val := Nat.pos_of_ne_zero fun h ↦
    hij (e.injective (by simpa [h] using he.symm))
  exact flat_from hN hT hf hk hc 1 zero_lt_one hp (ZMod.val_lt _) he

end ZMod
