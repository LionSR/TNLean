/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Gap.SiteExtension.Equality

/-!
# Exact gap transfer for physical isometries

If the ground degeneracy is smaller than the original dimension of
each strictly enlarged site, every positive gap transfers with the
same size. This applies in particular to a unique ground state of a
spin system. The retained ground space is exactly the isometric image.

No assumption of commutativity or frustration freeness enters the
argument. These are project results.
-/

@[expose] public section

noncomputable section

open Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace ManyBody

namespace Interaction

open SiteExtension

variable {V : Type*} [Fintype V] [DecidableEq V] {X Y : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] [∀ v, DecidableEq (X v)]
  [∀ v, DecidableEq (Y v)] {U : (v : V) → Matrix (Y v) (X v) ℂ}
  {ι : Type*} [Fintype ι] {T : ι → Finset V} {Φ : Interaction X T}
  {c : ι → ℝ} {b : V → Bool} {E Δ : ℝ}

variable [∀ v, Nonempty (X v)]

/-- Preservation of the individual multiplicities in a low-energy window.
The counting assumption concerns the whole spectrum up to `E`. -/
theorem finrank_groundSpace_extendSites_eq (hU : ∀ v, (U v).IsIsometry)
    (hh : ∀ i, (Φ.term i).IsHermitian) (hc : ∀ i, Φ.term i ≤ (c i : ℂ) • 1)
    (hd : ∀ v, Fintype.card (X v) < Fintype.card (Y v) →
      (isHermitian_hamiltonian hh).countLE E < Fintype.card (X v)) :
    Module.finrank ℂ (groundSpace (Φ.extendSites U c).hamiltonian E) =
      Module.finrank ℂ (groundSpace Φ.hamiltonian E) := by
  apply Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α := Config X))
  rw [finrank_groundSpace_extendSites hU hh c E, sum_eq_single (fun _ ↦ true),
    sectorDimension_all, replaceInactive_all]
  · intro b _ hb
    by_cases hs : sectorDimension X Y b = 0
    · rw [hs, zero_mul]
    have h := finrank_groundSpace_le_countLE
      (isHermitian_hamiltonian (isHermitian_replaceInactive_term hh c b)) (le_refl E)
    rw [countLE_replaceInactive_eq_zero hh hc hd hb hs] at h
    rw [Nat.eq_zero_of_le_zero h, mul_zero]
  · simp

/-- Every eigenspace in this window is exactly the included eigenspace. -/
theorem groundSpace_extendSites_eq_map (hU : ∀ v, (U v).IsIsometry)
    (hh : ∀ i, (Φ.term i).IsHermitian) (hc : ∀ i, Φ.term i ≤ (c i : ℂ) • 1)
    (hd : ∀ v, Fintype.card (X v) < Fintype.card (Y v) →
      (isHermitian_hamiltonian hh).countLE E < Fintype.card (X v)) :
    groundSpace (Φ.extendSites U c).hamiltonian E =
      Submodule.map (toEuclideanLin (piKronecker U)) (groundSpace Φ.hamiltonian E) := by
  refine (groundSpace_extendSites_eq_map_iff hU hh c E).mpr fun b hb hs ↦ ?_
  have h := finrank_groundSpace_le_countLE
    (isHermitian_hamiltonian (isHermitian_replaceInactive_term hh c b)) (le_refl E)
  rw [countLE_replaceInactive_eq_zero hh hc hd hb hs] at h
  exact Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h)

/-- The extension reflects every positive gap, independently of the
degeneracy. In particular it cannot raise a gap. -/
theorem isGapped_of_extendSites (hU : ∀ v, (U v).IsIsometry)
    (hh : ∀ i, (Φ.term i).IsHermitian) (hc : ∀ i, Φ.term i ≤ (c i : ℂ) • 1)
    (hΔ : 0 < Δ) (hg : IsGapped (Φ.extendSites U c).hamiltonian E Δ) :
    IsGapped Φ.hamiltonian E Δ := by
  have hH := isHermitian_hamiltonian hh
  have hH' := isHermitian_hamiltonian (isHermitian_extendSites_term hh U c)
  obtain ⟨he, hd⟩ := (isGapped_iff_no_other_levels hH').mp hg
  have hx (a : ℝ) (ha : a < E + Δ) (hne : a ≠ E) : groundSpace Φ.hamiltonian a = ⊥ := by
    have h := Φ.finrank_groundSpace_le_extendSites hU c a
    rw [Submodule.finrank_eq_zero.mpr (hd a ha hne)] at h
    exact Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h)
  refine (isGapped_iff_no_other_levels hH).mpr ⟨?_, hx⟩
  intro hbot
  have hz : hH.countLE E = 0 := by
    rw [IsHermitian.countLE, card_eq_zero, filter_eq_empty_iff]
    intro i _ hi
    have hne := (groundSpace_ne_bot_iff_exists_eigenvalue hH (hH.eigenvalues i)).mpr ⟨i, rfl⟩
    rcases hi.eq_or_lt with h | h
    · exact hne (h ▸ hbot)
    exact hne (hx _ (by linarith) h.ne)
  have h := groundSpace_extendSites_eq_map hU hh hc (E := E)
    (fun v _ ↦ hz.trans_lt Fintype.card_pos)
  rw [hbot, Submodule.map_bot] at h
  exact he h

/-- **Exact preservation of the gap.** For positive gaps this is an
equivalence if the original ground degeneracy is smaller than the
local dimension at every site gaining unused degrees of freedom. -/
theorem isGapped_extendSites_iff (hU : ∀ v, (U v).IsIsometry)
    (hh : ∀ i, (Φ.term i).IsHermitian) (hc : ∀ i, Φ.term i ≤ (c i : ℂ) • 1)
    (hd : ∀ v, Fintype.card (X v) < Fintype.card (Y v) →
      Module.finrank ℂ (groundSpace Φ.hamiltonian E) < Fintype.card (X v))
    (hΔ : 0 < Δ) :
    IsGapped (Φ.extendSites U c).hamiltonian E Δ ↔ IsGapped Φ.hamiltonian E Δ := by
  refine ⟨isGapped_of_extendSites hU hh hc hΔ, fun hg ↦ ?_⟩
  have hH := isHermitian_hamiltonian hh
  have hH' := isHermitian_hamiltonian (isHermitian_extendSites_term hh U c)
  have he (a : ℝ) (ha : a < E + Δ) :=
    finrank_groundSpace_extendSites_eq hU hh hc (E := a)
      (fun v hv ↦ (hg.countLE_le hH ha).trans_lt (hd v hv))
  obtain ⟨h0, h1⟩ := (isGapped_iff_no_other_levels hH).mp hg
  rw [isGapped_iff_no_other_levels hH']
  constructor
  · rw [ne_eq, ← Submodule.finrank_eq_zero, he E (by linarith), Submodule.finrank_eq_zero]
    exact h0
  · intro a ha hne
    rw [← Submodule.finrank_eq_zero, he a ha, Submodule.finrank_eq_zero]
    exact h1 a ha hne

end Interaction

end ManyBody
