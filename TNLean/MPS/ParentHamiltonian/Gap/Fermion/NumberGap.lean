/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Gap.Fermion.NumberSector

/-!
# Fixed-number excitation gaps

All positive costs are bounded below by one of the positive exchanges
across a Fermi level, even with ties at that level. A strict separation
reduces the entire test to a single pair of adjacent energies.
-/

@[expose] public section

open Matrix Polynomial
open scoped ComplexOrder

namespace ManyBody.Fermion

variable {V W : Type*} [Fintype W] [DecidableEq W] [DecidableEq V]

private theorem sum_difference (d : V → ℝ) {s t : Finset V} (h : s.card = t.card) :
    ∃ e : ↥(s \ t) ≃ ↥(t \ s), (∑ i ∈ t, d i) - (∑ i ∈ s, d i) =
      ∑ i : ↥(s \ t), (d (e i) - d i) := by
  let e : ↥(s \ t) ≃ ↥(t \ s) := Fintype.equivOfCardEq (by
    simpa only [Fintype.card_coe] using Finset.card_sdiff_comm h)
  refine ⟨e, ?_⟩
  rw [Finset.sum_sub_distrib, show (∑ i : ↥(s \ t), d (e i)) = ∑ j : ↥(t \ s), d j from
    e.sum_comp (fun j ↦ d j), Finset.sum_coe_sort, Finset.sum_coe_sort,
    Finset.sum_sdiff_sub_sum_sdiff]

omit [DecidableEq V] in
/-- A particle-hole test for any Hamiltonian whose spectrum is all
fixed-cardinality subset sums. One ground occupation set `s` suffices,
and exchanges of zero energy are ignored. -/
theorem isGapped_iff_of_fixed_subset_sums {H : Matrix W W ℂ} {k : ℕ} (d : V → ℝ)
    (h : ∀ μ : ℂ, Module.End.HasEigenvalue (toEuclideanLin H) μ ↔
      ∃ t : Finset V, t.card = k ∧ μ = ↑(∑ i ∈ t, d i))
    (s : Finset V) (hs : s.card = k) (hd : ∀ i ∈ s, ∀ j ∉ s, d i ≤ d j) {γ : ℝ} :
    IsGapped H (∑ i ∈ s, d i) γ ↔ ∀ i ∈ s, ∀ j ∉ s, d i = d j ∨ γ ≤ d j - d i := by
  classical
  constructor
  · intro hg i hi j hj
    have hje : j ∉ s.erase i := fun h ↦ hj (Finset.mem_of_mem_erase h)
    have hc : (insert j (s.erase i)).card = k := by
      rw [Finset.card_insert_of_notMem hje, Finset.card_erase_add_one hi, hs]
    have he := hg.2 _ ((h _).mpr ⟨_, hc, rfl⟩)
    rw [Complex.ofReal_inj, Complex.real_le_real, Finset.sum_insert hje,
      Finset.sum_erase_eq_sub hi] at he
    exact he.imp (fun h ↦ by linarith only [h]) (fun h ↦ by linarith only [h])
  intro ht
  refine ⟨Module.End.hasEigenvalue_iff.mp ((h _).mpr ⟨s, hs, rfl⟩), fun μ hμ ↦ ?_⟩
  obtain ⟨t, htk, rfl⟩ := (h μ).mp hμ
  rw [Complex.ofReal_inj, Complex.real_le_real, ← sub_eq_zero, add_comm, ← le_sub_iff_add_le]
  obtain ⟨e, he⟩ := sum_difference d (hs.trans htk.symm)
  rw [he]
  have h₁ (i : ↥(s \ t)) := (Finset.mem_sdiff.mp i.property).1
  have h₂ (i : ↥(s \ t)) := (Finset.mem_sdiff.mp (e i).property).2
  by_cases hz : ∀ i : ↥(s \ t), d i = d (e i)
  · exact Or.inl (Finset.sum_eq_zero fun i _ ↦ sub_eq_zero.mpr (hz i).symm)
  push Not at hz
  obtain ⟨i, hi⟩ := hz
  exact Or.inr (((ht i (h₁ i) (e i) (h₂ i)).resolve_left hi).trans
    (Finset.single_le_sum (f := fun i : ↥(s \ t) ↦ d (e i) - d i)
      (fun j _ ↦ sub_nonneg.mpr (hd j (h₁ j) (e j) (h₂ j)))
      (Finset.mem_univ i)))

variable {N k : ℕ} {H : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ}

/-- At fixed number and with sorted mode energies, it suffices to
check occupied-unoccupied pairs crossing the Fermi level. -/
theorem isGapped_numberSector_iff (d : ℕ → ℝ) (hd : Monotone (fun i : Fin N ↦ d i.val))
    (hk : k ≤ N)
    (h : (numberSector H k).charpoly =
      ∏ s : {s : Finset (Fin N) // s.card = k}, (X - C (↑(∑ i ∈ s.val, d i.val) : ℂ)))
    {γ : ℝ} :
    IsGapped (numberSector H k) (∑ j ∈ Finset.range k, d j) γ ↔
      ∀ i j : Fin N, i.val < k → k ≤ j.val → d i.val = d j.val ∨ γ ≤ d j.val - d i.val := by
  let s := firstModes hk
  have hs : s.card = k := card_firstModes hk
  have hm (i : Fin N) : i ∈ s ↔ i.val < k := mem_firstModes hk
  have he : (∑ i ∈ s, d i.val) = ∑ j ∈ Finset.range k, d j := sum_firstModes hk d
  have hle (i) (hi : i ∈ s) (j) (hj : j ∉ s) : d i.val ≤ d j.val := by
    simp only [hm, not_lt] at hi hj
    exact hd (show i ≤ j from (hi.trans_le hj).le)
  rw [← he, isGapped_iff_of_fixed_subset_sums (H := numberSector H k) (k := k)
    (fun i : Fin N ↦ d i.val)
    (fun _ ↦ hasEigenvalue_numberSector_iff (H := H) (k := k) (fun i ↦ d i.val) h) s hs hle]
  simp only [hm, not_lt]
  exact ⟨fun h i j hi ↦ h i hi j, fun h i hi j ↦ h i j hi⟩

/-- If the highest occupied and lowest empty energies are distinct,
their difference is the exact many-body gap at fixed number. -/
theorem isGapped_numberSector_iff_of_lt (d : ℕ → ℝ)
    (hd : Monotone (fun i : Fin N ↦ d i.val)) (hk : 0 < k) (hkN : k < N)
    (h : (numberSector H k).charpoly =
      ∏ s : {s : Finset (Fin N) // s.card = k}, (X - C (↑(∑ i ∈ s.val, d i.val) : ℂ)))
    (hlt : d (k - 1) < d k) {γ : ℝ} :
    IsGapped (numberSector H k) (∑ j ∈ Finset.range k, d j) γ ↔ γ ≤ d k - d (k - 1) := by
  rw [isGapped_numberSector_iff d hd hkN.le h]
  constructor
  · exact fun h ↦ (h ⟨k - 1, by omega⟩ ⟨k, hkN⟩ (by simp; omega) le_rfl).resolve_left hlt.ne
  intro hγ i j hi hj
  have h₁ : d i.val ≤ d (k - 1) := hd (show i ≤ ⟨k - 1, by omega⟩ by exact Fin.le_def.mpr (by
    simp; omega))
  have h₂ : d k ≤ d j.val := hd (show (⟨k, hkN⟩ : Fin N) ≤ j from hj)
  exact Or.inr (hγ.trans (sub_le_sub h₂ h₁))

/-- With a double level at the cut, check only the next level on
either side, omitting an absent neighbour at an endpoint. -/
theorem isGapped_numberSector_iff_of_double (d : ℕ → ℝ)
    (hd : Monotone (fun i : Fin N ↦ d i.val)) (hk : 0 < k) (hkN : k < N)
    (h : (numberSector H k).charpoly =
      ∏ s : {s : Finset (Fin N) // s.card = k}, (X - C (↑(∑ i ∈ s.val, d i.val) : ℂ)))
    (he : d (k - 1) = d k) (hl : 2 ≤ k → d (k - 2) < d k)
    (hu : k + 1 < N → d k < d (k + 1)) {γ : ℝ} :
    IsGapped (numberSector H k) (∑ j ∈ Finset.range k, d j) γ ↔
      (2 ≤ k → γ ≤ d k - d (k - 2)) ∧ (k + 1 < N → γ ≤ d (k + 1) - d k) := by
  rw [isGapped_numberSector_iff d hd hkN.le h]
  have hmono (i j : ℕ) (hi : i ≤ j) (hj : j < N) : d i ≤ d j :=
    hd (show (⟨i, by omega⟩ : Fin N) ≤ ⟨j, hj⟩ from hi)
  constructor
  · intro hg
    constructor
    · intro h₂
      exact (hg ⟨k - 2, by omega⟩ ⟨k, hkN⟩ (by simp; omega) le_rfl).resolve_left (hl h₂).ne
    · intro h₂
      have he' := hg ⟨k - 1, by omega⟩ ⟨k + 1, h₂⟩ (by simp; omega) (by simp)
      simp only [he] at he'
      exact he'.resolve_left (hu h₂).ne
  rintro ⟨h₁, h₂⟩ i j hi hj
  rcases eq_or_ne i.val (k - 1) with hi' | hne
  · rw [hi', he]
    rcases hj.eq_or_lt with heq | hlt
    · exact Or.inl (congrArg d heq)
    exact Or.inr ((h₂ (by omega)).trans (sub_le_sub (hmono _ _ hlt j.isLt) le_rfl))
  exact Or.inr ((h₁ (by omega)).trans
    (sub_le_sub (hmono _ _ hj j.isLt) (hmono _ _ (by omega) (by omega))))

end ManyBody.Fermion
