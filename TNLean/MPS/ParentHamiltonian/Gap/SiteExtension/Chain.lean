/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Gap.SiteExtension.Deletion
public import QICLean.ManyBody.Hamiltonian.Models
public import Mathlib.RingTheory.Multiplicity

/-!
# Ground multiplicity and spectral clusters on an open chain

Each run of `q ^ m` consecutive levels starting at an index divisible
by `q ^ m` has width at most `m` for positive contractions. The gap
bound therefore depends on the exponent of `q` dividing the ground
multiplicity, even when `q` is composite. These are project results.
-/

@[expose] public section

noncomputable section

open Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace ManyBody.BondInteraction

variable {L q : ℕ} [NeZero q] {Φ : BondInteraction L q} {E Δ : ℝ}

private theorem incidentWeight_tail (L m : ℕ) :
    incidentWeight (fun i : Fin (L - 1) ↦ interval L i.val (i.val + 2))
      (interval L 0 (L - m)) (fun _ ↦ 1) ≤ m := by
  let p (i : Fin (L - 1)) := ¬interval L i.val (i.val + 2) ⊆ interval L 0 (L - m)
  have he (i : Fin (L - 1)) (hi : i ∈ univ.filter p) : L - m < i.val + 2 := by
    by_contra! h
    apply (mem_filter.mp hi).2
    intro v hv
    rw [mem_interval] at hv ⊢
    omega
  have hc : #(univ.filter p) ≤ #(range m) := by
    apply card_le_card_of_injOn (fun i : Fin (L - 1) ↦ L - 2 - i.val)
    · intro i hi
      have := he i hi
      exact mem_range.mpr (by dsimp; omega)
    · intro i _ j _ hij
      dsimp at hij
      exact Fin.ext (by omega)
  rw [card_range] at hc
  refine le_trans (b := (#(univ.filter p) : ℝ)) ?_ (by exact_mod_cast hc)
  rw [← sum_boole]
  simp [incidentWeight]

/-- Spectral clustering in groups of size `q ^ m`. -/
theorem countLE_roundUp (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    {m : ℕ} (hm : m ≤ L) (a : ℝ) :
    let h := Interaction.isHermitian_hamiltonian
      (Φ := Φ) (fun i ↦ (IsSelfAdjoint.of_nonneg (h0 i)).isHermitian)
    q ^ m * (h.countLE a ⌈/⌉ q ^ m) ≤ h.countLE (a + m) := by
  have hh : ∀ i, (Φ.term i).IsHermitian :=
    fun i ↦ (IsSelfAdjoint.of_nonneg (h0 i)).isHermitian
  have h := Interaction.countLE_roundUp (Φ := Φ) hh (ℓ := fun _ ↦ 0) (r := fun _ ↦ 1)
    (fun i ↦ by simpa using h0 i) (fun i ↦ by simpa using h1 i) (interval L 0 (L - m)) a
  dsimp only at h ⊢
  have he : Fintype.card (ComplConfig (fun _ : Fin L ↦ Fin q) (interval L 0 (L - m))) =
      q ^ m := by
    rw [Fintype.card_pi, prod_const, Fintype.card_fin, card_univ,
      Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin, card_interval_zero,
      min_eq_right (Nat.sub_le L m), Nat.sub_sub_self hm]
  rw [he] at h
  exact h.trans ((Interaction.isHermitian_hamiltonian hh).countLE_mono
    (add_le_add_right (by simpa only [Pi.sub_def, sub_zero] using incidentWeight_tail L m) a))

/-- Omitting the rightmost sites yields divisibility of the ground multiplicity. -/
theorem pow_dvd_finrank_ground_of_lt_gap (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    (hg : IsGapped Φ.hamiltonian E Δ) {m : ℕ} (hm : m ≤ L) (hmΔ : (m : ℝ) < Δ) :
    q ^ m ∣ Module.finrank ℂ (groundSpace Φ.hamiltonian E) :=
  hg.dvd_finrank_of_roundUp (q := q ^ m) _ (pow_pos (Nat.pos_of_ne_zero (NeZero.ne _)) _)
    (countLE_roundUp h0 h1 hm E) hmΔ

/-- The gap is at most one plus the number of factors of the site
dimension dividing the ground degeneracy. A proper ground space is
essential because a scalar Hamiltonian has no excited level. -/
theorem gap_le_multiplicity_add_one (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    (hg : IsGapped Φ.hamiltonian E Δ) (hne : groundSpace Φ.hamiltonian E ≠ ⊤) :
    Δ ≤ multiplicity q (Module.finrank ℂ (groundSpace Φ.hamiltonian E)) + (1 : ℝ) := by
  let g := Module.finrank ℂ (groundSpace Φ.hamiltonian E)
  have hlt : g < q ^ L := by
    simpa [finrank_euclideanSpace, Fintype.card_fun] using Submodule.finrank_lt hne
  have hpos : 0 < g := Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp
    ((isGapped_iff_eigenvalues (Interaction.isHermitian_hamiltonian (Φ := Φ)
      (fun i ↦ (IsSelfAdjoint.of_nonneg (h0 i)).isHermitian))).mp hg).1)
  have hnd : ¬q ^ L ∣ g := fun h ↦ hlt.not_ge (Nat.le_of_dvd hpos h)
  have hf : FiniteMultiplicity q g := by
    rw [← not_not (a := FiniteMultiplicity q g), FiniteMultiplicity.not_iff_forall]
    exact fun h ↦ hnd (h L)
  have hm : multiplicity q g + 1 ≤ L := Nat.succ_le_of_lt <|
    lt_of_not_ge fun h ↦ hnd (pow_dvd_of_le_multiplicity h)
  by_contra! h
  exact hf.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)
    (pow_dvd_finrank_ground_of_lt_gap h0 h1 hg hm (by push_cast; exact h))

end ManyBody.BondInteraction
