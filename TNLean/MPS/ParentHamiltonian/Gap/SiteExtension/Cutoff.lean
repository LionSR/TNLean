/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Gap.SiteExtension.Spectrum
public import TNLean.MPS.ParentHamiltonian.Gap.LevelCount

/-!
# Preservation of a low-energy window under local isometries

Suppose each energy assigned to the unused space is at least the
corresponding local maximum. Replacing terms by those energies raises
the Hamiltonian. Any new sector leaves at least one original site
idle, forcing multiplicities at least as large as its dimension.
Consequently a window with fewer levels than that dimension cannot
acquire new states. No frustration-freeness or positivity is assumed.

These are project results.
-/

@[expose] public section

noncomputable section

open Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace ManyBody

open SiteExtension

variable {V : Type*} [Fintype V] [DecidableEq V] {X Y : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] [∀ v, DecidableEq (X v)]
  [∀ v, DecidableEq (Y v)] {U : (v : V) → Matrix (Y v) (X v) ℂ}
  {ι : Type*} [Fintype ι] {T : ι → Finset V} {Φ : Interaction X T}
  {c : ι → ℝ} {b : V → Bool} {E Δ : ℝ}

namespace SiteExtension

/-- The sites on which a given pattern retains the original degrees
of freedom. -/
def activeSites (b : V → Bool) : Finset V := univ.filter fun v ↦ b v = true

omit [DecidableEq V] [∀ v, DecidableEq (X v)] [∀ v, DecidableEq (Y v)] in
theorem exists_inactive_of_ne_all (hb : b ≠ fun _ ↦ true) (hs : sectorDimension X Y b ≠ 0) :
    ∃ v, v ∉ activeSites b ∧ Fintype.card (X v) < Fintype.card (Y v) := by
  obtain ⟨v, hv⟩ := Function.ne_iff.mp hb
  have hm : v ∉ activeSites b := by simp [activeSites, hv]
  refine ⟨v, hm, ?_⟩
  by_contra! h
  apply hs
  exact prod_eq_zero (mem_univ v) (by simp [hv, Nat.sub_eq_zero_of_le h])

omit [∀ v, DecidableEq (X v)] in
theorem card_le_card_complConfig [∀ v, Nonempty (X v)] {D : Finset V} {v : V}
    (hv : v ∉ D) : Fintype.card (X v) ≤ Fintype.card (ComplConfig X D) := by
  rw [Fintype.card_pi]
  exact single_le_prod (f := fun i : {v // v ∉ D} ↦ Fintype.card (X i))
    (fun i _ ↦ Fintype.card_pos) (mem_univ ⟨v, hv⟩)

end SiteExtension

namespace Interaction

theorem replaceInactive_supported (Φ : Interaction X T) (c : ι → ℝ) (b : V → Bool) :
    (Φ.replaceInactive c b).hamiltonian ∈ supportedOperators X (activeSites b) := by
  refine sum_mem fun i _ ↦ ?_
  simp only [replaceInactive]
  split
  · rename_i h
    exact supportedOperators_mono (fun v hv ↦ mem_filter.mpr ⟨mem_univ _, h v hv⟩) (Φ.mem i)
  · exact SMulMemClass.smul_mem _ (one_mem _)

theorem hamiltonian_le_replaceInactive (hc : ∀ i, Φ.term i ≤ (c i : ℂ) • 1) (b : V → Bool) :
    Φ.hamiltonian ≤ (Φ.replaceInactive c b).hamiltonian := by
  refine sum_le_sum fun i _ ↦ ?_
  simp only [replaceInactive]
  split
  · exact le_rfl
  · exact hc i

variable [∀ v, Nonempty (X v)]

omit [∀ v, DecidableEq (Y v)] in
/-- A nontrivial branch cannot contribute to any cutoff that counts
fewer states in the original system than the dimension of each
strictly enlarged site. -/
theorem countLE_replaceInactive_eq_zero (hh : ∀ i, (Φ.term i).IsHermitian)
    (hc : ∀ i, Φ.term i ≤ (c i : ℂ) • 1)
    (hd : ∀ v, Fintype.card (X v) < Fintype.card (Y v) →
      (isHermitian_hamiltonian hh).countLE E < Fintype.card (X v))
    (hb : b ≠ fun _ ↦ true) (hs : sectorDimension X Y b ≠ 0) :
    (isHermitian_hamiltonian (isHermitian_replaceInactive_term hh c b)).countLE E = 0 := by
  obtain ⟨v, hv, hm⟩ := exists_inactive_of_ne_all hb hs
  apply Nat.eq_zero_of_not_pos
  intro hp
  have h := card_complConfig_le_countLE (isHermitian_hamiltonian hh)
    (isHermitian_hamiltonian (isHermitian_replaceInactive_term hh c b))
    (Φ.replaceInactive_supported c b) (hamiltonian_le_replaceInactive hc b) hp
  exact (hd v hm).not_ge ((card_le_card_complConfig hv).trans h)

/-- Exact number of levels up to a cutoff, resolved by active sites. -/
theorem countLE_extendSites (hU : ∀ v, (U v).IsIsometry)
    (hh : ∀ i, (Φ.term i).IsHermitian) (c : ι → ℝ) (E : ℝ) :
    let h := isHermitian_hamiltonian (isHermitian_extendSites_term hh U c)
    let h' := fun b ↦ isHermitian_hamiltonian (isHermitian_replaceInactive_term hh c b)
    Fintype.card (Config X) * h.countLE E =
      ∑ b, sectorDimension X Y b * (h' b).countLE E := by
  have he := sum_eigenvalues_extendSites hU hh c (fun a ↦ if a ≤ E then 1 else 0)
  dsimp only
  simp only [IsHermitian.countLE_eq_sum]
  exact_mod_cast he

/-- Exact preservation of the low-energy counting function. -/
theorem countLE_extendSites_eq (hU : ∀ v, (U v).IsIsometry)
    (hh : ∀ i, (Φ.term i).IsHermitian) (hc : ∀ i, Φ.term i ≤ (c i : ℂ) • 1)
    (hd : ∀ v, Fintype.card (X v) < Fintype.card (Y v) →
      (isHermitian_hamiltonian hh).countLE E < Fintype.card (X v)) :
    (isHermitian_hamiltonian (isHermitian_extendSites_term hh U c)).countLE E =
      (isHermitian_hamiltonian hh).countLE E := by
  have h := countLE_extendSites hU hh c E
  dsimp only at h
  apply Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α := Config X))
  rw [h, sum_eq_single (fun _ ↦ true), sectorDimension_all]
  · simp only [replaceInactive_all]
  · intro b _ hb
    by_cases hs : sectorDimension X Y b = 0
    · rw [hs, zero_mul]
    rw [countLE_replaceInactive_eq_zero hh hc hd hb hs, mul_zero]
  · simp

end Interaction

end ManyBody
