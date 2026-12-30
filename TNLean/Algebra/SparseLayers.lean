/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.BooleanDifferences

/-!
# Rigidity of a constant layer of a sparse sum of set functions

If a sum of local functions is constant at weight `k`, two replacement
sites outside each interacting pair give a vanishing second difference.
A finite-difference interpolation removes the padding needed to stay at
weight `k`. The function is affine in cardinality up through that layer.
If each term depends on at most `k` coordinates it is affine everywhere.
-/

@[expose] public section

noncomputable section

namespace Finset

variable {V ι : Type*} [Fintype V] {T : ι → Finset V} {L k : ℕ}

/-- Every interacting pair admits two replacement sites which avoid
the cross interactions. The region `D` contains all terms touching
both original sites and has at least `L` sites outside. -/
structure SparseSupports (T : ι → Finset V) (L : ℕ) : Prop where
  card_le : ∀ t, (T t).card ≤ L
  buffers : ∀ i j, i ≠ j → (∃ t, i ∈ T t ∧ j ∈ T t) →
    ∃ (D : Finset V) (x y : V), D.card + L ≤ Fintype.card V ∧
      (∀ t, i ∈ T t → j ∈ T t → T t ⊆ D) ∧
      x ∉ D ∧ y ∉ D ∧ x ≠ y ∧
      (∀ t, ¬(i ∈ T t ∧ y ∈ T t)) ∧
      (∀ t, ¬(x ∈ T t ∧ j ∈ T t)) ∧
      (∀ t, ¬(x ∈ T t ∧ y ∈ T t))

variable [DecidableEq V] [Fintype ι] {f : ι → Finset V → ℝ} {E : ℝ} {D : Finset V}
  {i j x y : V}

omit [Fintype V] in
/-- Pairs belonging to no common support have zero mixed difference. -/
theorem mixedDifference_eq_zero_of_no_support (hf : ∀ t, IsLocalOn (f t) (T t))
    (h : ∀ t, ¬(i ∈ T t ∧ j ∈ T t)) (A : Finset V) :
    mixedDifference (fun B ↦ ∑ t, f t B) i j A = 0 := by
  rw [mixedDifference_sum]
  exact sum_eq_zero fun t _ ↦ (hf t).mixedDifference_eq_zero (h t) A

omit [Fintype V] in
private theorem mixed_local (hf : ∀ t, IsLocalOn (f t) (T t))
    (h : ∀ t, i ∈ T t → j ∈ T t → T t ⊆ D) :
    IsLocalOn (mixedDifference (fun B ↦ ∑ t, f t B) i j) D := by
  intro A B he
  rw [mixedDifference_sum, mixedDifference_sum]
  refine sum_congr rfl fun t _ ↦ ?_
  by_cases ht : i ∈ T t ∧ j ∈ T t
  · exact (hf t).mixedDifference i j A B fun v hv ↦ he v (h t ht.1 ht.2 hv)
  · rw [(hf t).mixedDifference_eq_zero ht, (hf t).mixedDifference_eq_zero ht]

omit [Fintype V] in
private theorem mixed_order (hf : ∀ t, IsLocalOn (f t) (T t)) (ht : ∀ t, (T t).card ≤ L)
    (hij : i ≠ j) (A S : Finset V) (hi : i ∉ S) (hj : j ∉ S) (hs : S.card = L - 1) :
    alternatingSum (fun B ↦ mixedDifference (fun C ↦ ∑ t, f t C) i j (B ∪ A)) S = 0 := by
  simp_rw [mixedDifference_sum]
  rw [alternatingSum_sum (fun t B ↦ mixedDifference (f t) i j (B ∪ A))]
  refine sum_eq_zero fun t _ ↦ ?_
  by_cases he : i ∈ T t ∧ j ∈ T t
  · have hl : IsLocalOn (fun B ↦ mixedDifference (f t) i j (B ∪ A)) (T t) := by
      intro B C h
      apply (hf t).mixedDifference
      intro v hv
      simp only [mem_union, h v hv]
    apply hl.alternatingSum_eq_zero
    intro hS
    have hcard := (card_le_card (show insert i (insert j S) ⊆ T t from
      insert_subset he.1 (insert_subset he.2 hS))).trans (ht t)
    rw [card_insert_of_notMem (by simp [hij, hi]), card_insert_of_notMem hj] at hcard
    omega
  · simp [alternatingSum, (hf t).mixedDifference_eq_zero he]

omit [Fintype V] in
/-- Compare four configurations of the same size. If three cross
differences vanish, the fourth must vanish as well. -/
theorem mixedDifference_eq_zero_of_exchange {F : Finset V → ℝ}
    (hc : ∀ A : Finset V, A.card = k → F A = E)
    (hij : i ≠ j) (hiy' : i ≠ y) (hxj' : x ≠ j) (hxy' : x ≠ y)
    (A : Finset V) (hA : A.card + 2 = k)
    (hi : i ∉ A) (hj : j ∉ A) (hx : x ∉ A) (hy : y ∉ A)
    (h₁ : mixedDifference F i y A = 0) (h₂ : mixedDifference F x j A = 0)
    (h₃ : mixedDifference F x y A = 0) : mixedDifference F i j A = 0 := by
  have h (u v : V) (hu : u ∉ A) (hv : v ∉ A) (huv : u ≠ v) :
      F (insert u (insert v A)) = E :=
    hc _ (by rw [card_insert_of_notMem (by simp [huv, hu]), card_insert_of_notMem hv]; omega)
  simp only [mixedDifference, h i j hi hj hij, h i y hi hy hiy', h x j hx hj hxj',
    h x y hx hy hxy'] at h₁ h₂ h₃ ⊢
  linarith only [h₁, h₂, h₃]

/-- A constant Hamming layer forces all pair differences to vanish
through that layer. Only the individual supports are constrained. -/
theorem SparseSupports.mixedDifference_eq_zero (hs : SparseSupports T L)
    (hf : ∀ t, IsLocalOn (f t) (T t)) (hk : k + L ≤ Fintype.card V)
    (hc : ∀ A : Finset V, A.card = k → ∑ t, f t A = E)
    (hij : i ≠ j) (A : Finset V) (hi : i ∉ A) (hj : j ∉ A) (hA : A.card + 2 ≤ k) :
    mixedDifference (fun B ↦ ∑ t, f t B) i j A = 0 := by
  by_cases he : ∃ t, i ∈ T t ∧ j ∈ T t
  · obtain ⟨D, x, y, hD, ht, hx, hy, hxy', hiy, hxj, hxy⟩ := hs.buffers i j hij he
    obtain ⟨t, hit, hjt⟩ := he
    have hiD := ht t hit hjt hit
    have hjD := ht t hit hjt hjt
    have hL : 2 ≤ L := by
      rw [← card_pair hij]
      exact (card_le_card (insert_subset hit (singleton_subset_iff.mpr hjt))).trans (hs.card_le t)
    let U := (D.erase i).erase j
    have hU : U.card + 2 = D.card := by
      have h₁ := card_erase_add_one hiD
      have h₂ := card_erase_add_one (show j ∈ D.erase i by simp [hjD, hij.symm])
      unfold U
      omega
    have hlocal := mixed_local hf ht
    rw [hlocal A (A ∩ D) (by intro v hv; simp [hv])]
    have hsub : A ∩ D ⊆ U := fun v hv ↦
      mem_erase.mpr ⟨ne_of_mem_of_not_mem (mem_inter.mp hv).1 hj, mem_erase.mpr
        ⟨ne_of_mem_of_not_mem (mem_inter.mp hv).1 hi, (mem_inter.mp hv).2⟩⟩
    have hz (B : Finset V) (hB : B ⊆ U) (hb : k + D.card - Fintype.card V ≤ B.card)
        (hb' : B.card ≤ k - 2) :
        mixedDifference (fun C ↦ ∑ t, f t C) i j B = 0 := by
      have hBD : B ⊆ D := hB.trans (erase_subset _ _ |>.trans (erase_subset _ _))
      have hpad : k - 2 - B.card ≤ (insert x (insert y D))ᶜ.card := by
        rw [card_compl, card_insert_of_notMem (by simp [hx, hxy']), card_insert_of_notMem hy]
        omega
      obtain ⟨P, hp⟩ := powersetCard_nonempty.mpr hpad
      obtain ⟨hp', hpc⟩ := mem_powersetCard.mp hp
      have hP (v) (hv : v ∈ P) : v ≠ x ∧ v ≠ y ∧ v ∉ D := by
        simpa using hp' hv
      have hd : Disjoint P B := disjoint_left.mpr fun v hv h ↦ (hP v hv).2.2 (hBD h)
      rw [hlocal B (P ∪ B) (by
        intro v hv
        simp only [mem_union]
        exact ⟨Or.inr, fun h ↦ h.resolve_left fun hp ↦ (hP v hp).2.2 hv⟩)]
      refine mixedDifference_eq_zero_of_exchange hc hij (ne_of_mem_of_not_mem hiD hy)
        (ne_of_mem_of_not_mem hjD hx).symm hxy' _ ?_ ?_ ?_ ?_ ?_
        (mixedDifference_eq_zero_of_no_support hf hiy _)
        (mixedDifference_eq_zero_of_no_support hf hxj _)
        (mixedDifference_eq_zero_of_no_support hf hxy _)
      · rw [card_union_of_disjoint hd]; omega
      · exact fun h ↦ (mem_union.mp h).elim (fun hp ↦ (hP i hp).2.2 hiD)
          (fun hb ↦ (mem_erase.mp (mem_erase.mp (hB hb)).2).1 rfl)
      · exact fun h ↦ (mem_union.mp h).elim (fun hp ↦ (hP j hp).2.2 hjD)
          (fun hb ↦ (mem_erase.mp (hB hb)).1 rfl)
      · exact fun h ↦ (mem_union.mp h).elim (fun hp ↦ (hP x hp).1 rfl) (fun hb ↦ hx (hBD hb))
      · exact fun h ↦ (mem_union.mp h).elim (fun hp ↦ (hP y hp).2.1 rfl) (fun hb ↦ hy (hBD hb))
    have hr : (A ∩ D).card ≤ k - 2 := (card_le_card inter_subset_left).trans (by omega)
    by_cases ha : k + D.card ≤ Fintype.card V
    · exact hz _ hsub (by omega) hr
    apply eq_zero_below_layers (d := L - 1) (by omega) (by omega) _ hz _ hsub hr
    intro B _ S hS hcard
    have h₁ : S ⊆ U := hS.trans sdiff_subset
    exact mixed_order hf hs.card_le hij B S (by
      intro he; exact (mem_erase.mp (mem_erase.mp (h₁ he)).2).1 rfl)
      (fun he ↦ (mem_erase.mp (h₁ he)).1 rfl) hcard
  · exact mixedDifference_eq_zero_of_no_support hf (not_exists.mp he) _

omit [Fintype V] in
private theorem increment_eq
    (hm : ∀ {i j : V}, i ≠ j → ∀ A : Finset V, i ∉ A → j ∉ A → A.card + 2 ≤ k →
      mixedDifference (fun B ↦ ∑ t, f t B) i j A = 0)
    (i : V) (A : Finset V) (hi : i ∉ A) (ha : A.card < k) :
    let F (B : Finset V) := ∑ t, f t B
    F (insert i A) - F A = F {i} - F ∅ := by
  induction A using Finset.induction_on with
  | empty => rfl
  | @insert j A hj ih =>
    rw [card_insert_of_notMem hj] at ha
    have hij : i ≠ j := fun h ↦ hi (mem_insert.mpr (Or.inl h))
    have hi' : i ∉ A := fun h ↦ hi (mem_insert_of_mem h)
    have hm := hm hij A hi' hj (by omega)
    dsimp only [mixedDifference] at hm ⊢
    have h := ih hi' (by omega)
    dsimp only at h
    linarith only [h, hm]

private theorem same_increment
    (hm : ∀ {i j : V}, i ≠ j → ∀ A : Finset V, i ∉ A → j ∉ A → A.card + 2 ≤ k →
      mixedDifference (fun B ↦ ∑ t, f t B) i j A = 0)
    (hk₀ : 0 < k) (hk' : k < Fintype.card V)
    (hc : ∀ A : Finset V, A.card = k → ∑ t, f t A = E) (i j : V) :
    (∑ t, f t {i}) - (∑ t, f t ∅) = (∑ t, f t {j}) - ∑ t, f t ∅ := by
  by_cases he : i = j
  · rw [he]
  obtain ⟨A, hA⟩ := powersetCard_nonempty.mpr
    (show k - 1 ≤ ({i, j} : Finset V)ᶜ.card by rw [card_compl, card_pair he]; omega)
  obtain ⟨ha, hcA⟩ := mem_powersetCard.mp hA
  have hi : i ∉ A := fun h ↦ mem_compl.mp (ha h) (by simp)
  have hj : j ∉ A := fun h ↦ mem_compl.mp (ha h) (by simp)
  have h₁ := increment_eq hm i A hi (by omega)
  have h₂ := increment_eq hm j A hj (by omega)
  dsimp only at h₁ h₂
  rw [hc _ (by rw [card_insert_of_notMem hi]; omega)] at h₁
  rw [hc _ (by rw [card_insert_of_notMem hj]; omega)] at h₂
  exact h₁.symm.trans h₂

/-- Vanishing pair differences imply affinity up to the chosen
layer. A degree bound propagates the law to all higher layers. -/
theorem exists_affine_of_mixedDifference_eq_zero (ht : ∀ t, (T t).card ≤ L)
    (hf : ∀ t, IsLocalOn (f t) (T t)) (hk₀ : 0 < k) (hk' : k < Fintype.card V)
    (hc : ∀ A : Finset V, A.card = k → ∑ t, f t A = E)
    (hm : ∀ {i j : V}, i ≠ j → ∀ A : Finset V, i ∉ A → j ∉ A → A.card + 2 ≤ k →
      mixedDifference (fun B ↦ ∑ t, f t B) i j A = 0) :
    ∃ a : ℝ, ∀ A : Finset V, A.card ≤ k ∨ L ≤ k →
      ∑ t, f t A = E + ((A.card : ℝ) - k) * a := by
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp (hk₀.trans hk')
  let F (A : Finset V) := ∑ t, f t A
  let a := F {j} - F ∅
  have hlow (A : Finset V) (ha : A.card ≤ k) : F A = F ∅ + A.card * a := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert i A hi ih =>
      rw [card_insert_of_notMem hi] at ha ⊢
      have he : F (insert i A) - F A = a :=
        (increment_eq hm i A hi ha).trans (same_increment hm hk₀ hk' hc i j)
      rw [Nat.cast_add, Nat.cast_one]
      linarith only [he, ih (by omega)]
  have hall (A : Finset V) (ha : A.card ≤ k ∨ L ≤ k) : F A = F ∅ + A.card * a := by
    induction A using Finset.strongInductionOn with
    | _ A ih =>
      by_cases hA : A.card ≤ k
      · exact hlow A hA
      have hz : alternatingSum F A = 0 := by
        rw [show F = (fun A ↦ ∑ t, f t A) by rfl, alternatingSum_sum]
        exact sum_eq_zero fun t _ ↦ (hf t).alternatingSum_eq_zero fun h ↦ by
          have := (card_le_card h).trans (ht t)
          omega
      rw [alternatingSum_eq_of_affine_on_ssubsets a (F ∅) (by omega)
        (fun B hB ↦ ih B hB (Or.inr (ha.resolve_left hA)))] at hz
      exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by simp))
  obtain ⟨S, hS⟩ := powersetCard_nonempty.mpr (show k ≤ (univ : Finset V).card by
    rw [card_univ]; omega)
  have hcard := (mem_powersetCard.mp hS).2
  have he : E = F ∅ + k * a := (hc S hcard).symm.trans ((hlow S hcard.le).trans (by rw [hcard]))
  refine ⟨a, fun A hA ↦ (hall A hA).trans ?_⟩
  rw [he]
  ring

omit [DecidableEq V] in
/-- **Sparse layer rigidity.** The sum is affine in cardinality below
the prescribed layer. A layer at least as large as every support
determines the function on the whole Boolean lattice. -/
theorem SparseSupports.exists_affine (hs : SparseSupports T L)
    (hf : ∀ t, IsLocalOn (f t) (T t)) (hk₀ : 0 < k) (hk' : k < Fintype.card V)
    (hk : k + L ≤ Fintype.card V) (hc : ∀ A : Finset V, A.card = k → ∑ t, f t A = E) :
    ∃ a : ℝ, ∀ A : Finset V, A.card ≤ k ∨ L ≤ k →
      ∑ t, f t A = E + ((A.card : ℝ) - k) * a := by
  classical
  exact exists_affine_of_mixedDifference_eq_zero hs.card_le hf hk₀ hk' hc
    (fun hij ↦ hs.mixedDifference_eq_zero hf hk hc hij)

omit [Fintype V] [DecidableEq V] in
private theorem abs_sum_alternatingSum_local {J : ℝ} {g : Finset V → ℝ} {U : Finset V}
    (hl : IsLocalOn g D) (hD : D ⊆ U) (p : ℕ)
    (h : ∀ j, |∑ A ∈ D.powersetCard j, g A| ≤ (D.card.choose j : ℝ) * J) :
    |∑ S ∈ U.powersetCard p, alternatingSum g S| ≤ 2 ^ p * (D.card.choose p : ℝ) * J := by
  have hs : D.powersetCard p ⊆ U.powersetCard p := fun A ha ↦
    mem_powersetCard.mpr ⟨(mem_powersetCard.mp ha).1.trans hD, (mem_powersetCard.mp ha).2⟩
  rw [← sum_subset hs (fun A ha he ↦ hl.alternatingSum_eq_zero fun had ↦
    he (mem_powersetCard.mpr ⟨had, (mem_powersetCard.mp ha).2⟩))]
  exact abs_sum_alternatingSum_le p h

omit [DecidableEq V] in
/-- **First possible departure from the affine law.** Only terms
containing the entire new set can contribute. Layer averages within
each support suffice to control the sum of errors. -/
theorem abs_next_layer_of_affine (hf : ∀ t, IsLocalOn (f t) (T t))
    (hk : 0 < k) {a : ℝ}
    (ha : ∀ A : Finset V, A.card ≤ k → ∑ t, f t A = E + ((A.card : ℝ) - k) * a)
    {J : ι → ℝ} (hJ : ∀ t j, |∑ A ∈ (T t).powersetCard j, f t A| ≤
      ((T t).card.choose j : ℝ) * J t) :
    |(∑ A ∈ (univ : Finset V).powersetCard (k + 1), ∑ t, f t A) -
      ((Fintype.card V).choose (k + 1) : ℝ) * (E + a)| ≤
      2 ^ (k + 1) * ∑ t, ((T t).card.choose (k + 1) : ℝ) * J t := by
  let U := (univ : Finset V).powersetCard (k + 1)
  have he (S : Finset V) (hs : S ∈ U) :
      ∑ t, alternatingSum (f t) S = (-1 : ℝ) ^ (k + 1) * ((∑ t, f t S) - (E + a)) := by
    have hcard := (mem_powersetCard.mp hs).2
    rw [← alternatingSum_sum, alternatingSum_eq_of_affine_on_ssubsets a (E - k * a) (by omega)]
    · rw [hcard, Nat.cast_add, Nat.cast_one]
      ring
    · intro A ht
      have := card_lt_card ht
      rw [ha A (by omega)]
      ring
  have hb := abs_sum_le_sum_abs (fun t ↦ ∑ S ∈ U, alternatingSum (f t) S) univ
  have hle := hb.trans (sum_le_sum (s := univ) fun t _ ↦
    abs_sum_alternatingSum_local (hf t) (subset_univ _) (k + 1) (hJ t))
  rw [sum_comm, sum_congr rfl he, ← mul_sum, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    sum_sub_distrib, sum_const, nsmul_eq_mul, show U.card = _ by
      unfold U; rw [card_powersetCard, card_univ]] at hle
  rw [mul_sum]
  simpa only [U, mul_assoc] using hle

end Finset
