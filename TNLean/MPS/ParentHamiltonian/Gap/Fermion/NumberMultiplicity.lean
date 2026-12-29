/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Gap.Fermion.NumberSector

/-!
# Multiplicities at a Fermi level

For arbitrary real mode energies, every mode strictly below the
Fermi level must be occupied, and every mode strictly above it must
be empty. Choosing the remaining occupations on the level itself
gives the exact degeneracy, also for a completely flat band.
-/

@[expose] public section

noncomputable section

open Matrix Polynomial Finset

namespace ManyBody.Fermion

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W] {k : ℕ}

/-- Fixed-size minimizing sets contain precisely the prescribed low
modes, together with an arbitrary choice from the tying level. -/
theorem sum_eq_iff_of_fermiLevel (d : V → ℝ) (a : ℝ) {s t : Finset V}
    (hl : (univ.filter fun i ↦ d i < a) ⊆ s) (hu : s ⊆ univ.filter fun i ↦ d i ≤ a)
    (hc : t.card = s.card) :
    (∑ i ∈ t, d i) = ∑ i ∈ s, d i ↔
      (univ.filter fun i ↦ d i < a) ⊆ t ∧ t ⊆ univ.filter fun i ↦ d i ≤ a := by
  classical
  let f (u : Finset V) (i : V) : ℝ := if i ∈ u then d i - a else 0
  have he (u : Finset V) : ∑ i, f u i = ∑ i ∈ u, d i - u.card * a := by
    simp only [f, sum_ite_mem, univ_inter, sum_sub_distrib, sum_const, nsmul_eq_mul]
  have hs (i : V) : f s i = min (d i - a) 0 := by
    by_cases hi : i ∈ s
    · rw [min_eq_left (sub_nonpos.mpr (mem_filter.mp (hu hi)).2)]
      simp [f, hi]
    have ha : a ≤ d i := le_of_not_gt fun h ↦ hi (hl (mem_filter.mpr ⟨mem_univ _, h⟩))
    simp [f, hi, min_eq_right (sub_nonneg.mpr ha)]
  have hle (i : V) (_ : i ∈ univ) : f s i ≤ f t i := by
    rw [hs]
    unfold f
    split
    · exact min_le_left _ _
    exact min_le_right _ _
  rw [eq_comm, ← sub_left_inj (a := (s.card : ℝ) * a), ← he s,
    ← show ∑ i, f t i = ∑ i ∈ t, d i - s.card * a by rw [he, hc],
    sum_eq_sum_iff_of_le hle]
  constructor
  · intro h
    constructor
    · intro i hi
      by_contra hn
      have hz := h i (mem_univ i)
      rw [hs, min_eq_left (sub_nonpos.mpr (mem_filter.mp hi).2.le)] at hz
      exact (sub_neg.mpr (mem_filter.mp hi).2).ne (by simpa [f, hn] using hz)
    intro i hi
    have hz := h i (mem_univ i)
    rw [hs, show f t i = d i - a by simp [f, hi]] at hz
    exact mem_filter.mpr ⟨mem_univ _, sub_nonpos.mp (hz ▸ min_le_right (d i - a) 0)⟩
  rintro ⟨ht, ht'⟩ i _
  rw [hs]
  by_cases hi : i ∈ t
  · rw [min_eq_left (sub_nonpos.mpr (mem_filter.mp (ht' hi)).2)]
    simp [f, hi]
  have ha : a ≤ d i := le_of_not_gt fun h ↦ hi (ht (mem_filter.mpr ⟨mem_univ _, h⟩))
  simp [f, hi, min_eq_right (sub_nonneg.mpr ha)]

/-- **Binomial multiplicity.** The number of choices of the partially
filled level is exactly the ground degeneracy for a spectrum labelled by
fixed-size subsets. The set `s` certifies the filling at level `a`. -/
theorem finrank_groundSpace_of_fermiLevel {H : Matrix W W ℂ} (hH : H.IsHermitian)
    (d : V → ℝ) (a : ℝ)
    (h : H.charpoly = ∏ t : {t : Finset V // t.card = k}, (X - C (↑(∑ i ∈ t.val, d i) : ℂ)))
    {s : Finset V} (hs : s.card = k) (hl : (univ.filter fun i ↦ d i < a) ⊆ s)
    (hu : s ⊆ univ.filter fun i ↦ d i ≤ a) :
    let l := (univ.filter fun i ↦ d i < a).card
    let u := (univ.filter fun i ↦ d i ≤ a).card
    Module.finrank ℂ (groundSpace H (∑ i ∈ s, d i)) = (u - l).choose (k - l) := by
  classical
  dsimp only
  let S := univ.filter fun i ↦ d i < a
  let U := univ.filter fun i ↦ d i ≤ a
  rw [groundSpace, hH.finrank_eigenspace_of_charpoly h,
    ← card_filter_powersetCard_subset S U k (hl.trans hu) ((card_le_card hl).trans_eq hs),
    ← Fintype.card_coe]
  refine Fintype.card_congr (Equiv.ofBijective
    (fun t ↦ (⟨t.val.val, ?_⟩ : ↥((U.powersetCard k).filter (S ⊆ ·)))) ⟨?_, ?_⟩)
  · have ht := (sum_eq_iff_of_fermiLevel d a hl hu (t.val.property.trans hs.symm)).mp
      (Complex.ofReal_inj.mp t.property)
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨ht.2, t.val.property⟩, ht.1⟩
  · intro _ _ he
    have hv := congrArg Subtype.val he
    exact Subtype.ext (Subtype.ext hv)
  intro t
  obtain ⟨ht, ht'⟩ := mem_filter.mp t.property
  obtain ⟨h₁, h₂⟩ := mem_powersetCard.mp ht
  exact ⟨⟨⟨t, h₂⟩, Complex.ofReal_inj.mpr
    ((sum_eq_iff_of_fermiLevel d a hl hu (h₂.trans hs.symm)).mpr ⟨ht', h₁⟩)⟩, rfl⟩

variable {N l u : ℕ} {H : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ}

/-- For sorted modes with a tying interval `[l,u)`, choose `k-l` of its
`u-l` elements. The interval may be empty or the entire list. -/
theorem finrank_groundSpace_numberSector (hH : H.IsHermitian) (d : ℕ → ℝ)
    (h : (numberSector H k).charpoly =
      ∏ s : {s : Finset (Fin N) // s.card = k}, (X - C (↑(∑ i ∈ s.val, d i.val) : ℂ)))
    (a : ℝ) (hl : l ≤ k) (hk : k ≤ u) (hu : u ≤ N)
    (h₁ : ∀ i < N, d i < a ↔ i < l) (h₂ : ∀ i < N, d i ≤ a ↔ i < u) :
    Module.finrank ℂ (groundSpace (numberSector H k) (∑ j ∈ range k, d j)) =
      (u - l).choose (k - l) := by
  have ht : (numberSector H k).IsHermitian := hH.submatrix _
  have el : (univ.filter fun i : Fin N ↦ d i.val < a) = firstModes (hl.trans (hk.trans hu)) := by
    ext i
    simp [h₁ i i.isLt, mem_firstModes]
  have eu : (univ.filter fun i : Fin N ↦ d i.val ≤ a) = firstModes hu := by
    ext i
    simp [h₂ i i.isLt, mem_firstModes]
  rw [← sum_firstModes (hk.trans hu) d,
    finrank_groundSpace_of_fermiLevel ht (fun i : Fin N ↦ d i.val) a h
      (card_firstModes (hk.trans hu)) _ _, el, eu, card_firstModes, card_firstModes]
  · rw [el]
    exact fun _ hi ↦ (mem_firstModes _).mpr (((mem_firstModes _).mp hi).trans_le hl)
  rw [eu]
  exact fun _ hi ↦ (mem_firstModes _).mpr (((mem_firstModes _).mp hi).trans_le hk)

/-- A strict cut has a unique minimizing set, including the empty
and full sectors with the strictness condition vacuous. -/
theorem finrank_groundSpace_numberSector_of_lt (hH : H.IsHermitian)
    (d : ℕ → ℝ) (hd : Monotone (fun i : Fin N ↦ d i.val)) (hk : k ≤ N)
    (h : (numberSector H k).charpoly =
      ∏ s : {s : Finset (Fin N) // s.card = k}, (X - C (↑(∑ i ∈ s.val, d i.val) : ℂ)))
    (hlt : 0 < k → k < N → d (k - 1) < d k) :
    Module.finrank ℂ (groundSpace (numberSector H k) (∑ j ∈ range k, d j)) = 1 := by
  obtain ⟨a, hl, hu⟩ : ∃ a : ℝ, (∀ i < k, d i < a) ∧ (∀ j < N, k ≤ j → a < d j) := by
    have hm (i j : ℕ) (hi : i ≤ j) (hj : j < N) : d i ≤ d j :=
      hd (show (⟨i, by omega⟩ : Fin N) ≤ ⟨j, hj⟩ from hi)
    rcases eq_zero_or_pos k with rfl | h₀
    · exact ⟨d 0 - 1, fun i hi ↦ by omega,
        fun j hj h ↦ (sub_lt_self _ one_pos).trans_le (hm _ _ h hj)⟩
    rcases hk.eq_or_lt with rfl | hN
    · exact ⟨d (k - 1) + 1, fun i hi ↦ (hm i (k - 1) (by omega) (by omega)).trans_lt
        (lt_add_one _), fun j hj h ↦ by omega⟩
    obtain ⟨a, ha, hb⟩ := exists_between (hlt h₀ hN)
    exact ⟨a, fun i hi ↦ (hm i (k - 1) (by omega) (by omega)).trans_lt ha,
      fun j hj h ↦ hb.trans_le (hm _ _ h hj)⟩
  rw [finrank_groundSpace_numberSector hH d h a le_rfl le_rfl hk _ _, Nat.sub_self,
    Nat.choose_zero_right]
  · exact fun i hi ↦ ⟨fun h ↦ lt_of_not_ge (fun hi' ↦ h.not_ge (hu i hi hi').le), hl i⟩
  exact fun i hi ↦ ⟨fun h ↦ lt_of_not_ge (fun hi' ↦ (hu i hi hi').not_ge h),
    fun h ↦ (hl i h).le⟩

/-- At a double level straddling the cut there are exactly two
choices for the final particle. -/
theorem finrank_groundSpace_numberSector_of_double (hH : H.IsHermitian)
    (d : ℕ → ℝ) (hd : Monotone (fun i : Fin N ↦ d i.val)) (hk : 0 < k) (hkN : k < N)
    (h : (numberSector H k).charpoly =
      ∏ s : {s : Finset (Fin N) // s.card = k}, (X - C (↑(∑ i ∈ s.val, d i.val) : ℂ)))
    (he : d (k - 1) = d k) (hl : 2 ≤ k → d (k - 2) < d k)
    (hu : k + 1 < N → d k < d (k + 1)) :
    Module.finrank ℂ (groundSpace (numberSector H k) (∑ j ∈ range k, d j)) = 2 := by
  have hm (i j : ℕ) (hi : i ≤ j) (hj : j < N) : d i ≤ d j :=
    hd (show (⟨i, by omega⟩ : Fin N) ≤ ⟨j, hj⟩ from hi)
  rw [finrank_groundSpace_numberSector hH d h (d k) (Nat.sub_le k 1) k.le_succ hkN _ _,
    show k - (k - 1) = 1 by omega, show k + 1 - (k - 1) = 2 by omega, Nat.choose_one_right]
  · intro i hi
    constructor
    · intro hlt
      by_contra! hge
      exact hlt.not_ge (he ▸ hm (k - 1) i hge hi)
    exact fun hlt ↦ (hm i (k - 2) (by omega) (by omega)).trans_lt (hl (by omega))
  intro i hi
  exact ⟨fun hle ↦ lt_of_not_ge (fun hge ↦
    ((hu (by omega)).trans_le (hm (k + 1) i hge hi)).not_ge hle),
    fun hlt ↦ hm i k (by omega) hkN⟩

end ManyBody.Fermion
