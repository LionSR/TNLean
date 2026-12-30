/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Gap.SiteExtension.Cutoff
public import Mathlib.Algebra.Order.Floor.Div
import QICLean.ManyBody.Hamiltonian.HermitianPart
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Locality forces clusters in the spectrum

If a Hamiltonian can be approximated by an operator omitting sites of
total dimension `q`, the number of eigenvalues below any threshold has
to reach the next multiple of `q` within twice the approximation error.
This gives a divisibility obstruction for *every* spectral gap. It also
works for a non-Hermitian approximant and for separate bounds on the
terms touching the omitted sites.

These are project results. The divisibility conclusion strengthens
the counting bound for positive bonds of an open chain.
-/

@[expose] public section

noncomputable section

open Matrix Finset ComplexStarModule
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)]
  {D : Finset V} {H A : Matrix (Config X) (Config X) ℂ}
  {a w u v E Δ : ℝ}

/-- A spectral window controlled by a supported approximation must
contain enough states to complete the next block of multiplicity. -/
theorem countLE_roundUp_of_supported (hH : H.IsHermitian) (hA : A.IsHermitian)
    (hD : A ∈ supportedOperators X D) (hu : A ≤ H + u • 1) (hv : H ≤ A + v • 1)
    (hw : u + v ≤ w) (a : ℝ) :
    let q := Fintype.card (ComplConfig X D)
    q * (hH.countLE a ⌈/⌉ q) ≤ hH.countLE (a + w) := by
  obtain ⟨r, hr⟩ := card_complConfig_dvd_countLE hA hD (a + u)
  have hlo := hA.countLE_add hH hu a
  have hhi := (hH.countLE_add hA hv (a + u)).trans
    (hH.countLE_mono (show a + u + v ≤ a + w by linarith))
  rw [hr] at hlo hhi
  exact (Nat.mul_le_mul_left _ ((ceilDiv_le_iff_le_mul Fintype.card_pos).mpr hlo)).trans hhi

/-- For a general approximant the optimal scalar centre can be
absorbed in the supported algebra. -/
theorem countLE_roundUp_of_norm_le (hH : H.IsHermitian)
    (hD : A ∈ supportedOperators X D) (hw : ‖H - A‖ ≤ w) (a : ℝ) :
    let q := Fintype.card (ComplConfig X D)
    q * (hH.countLE a ⌈/⌉ q) ≤ hH.countLE (a + 2 * w) := by
  let B : Matrix (Config X) (Config X) ℂ := ℜ A
  have hB : B.IsHermitian := (ℜ A).property.isHermitian
  have hBD : B ∈ supportedOperators X D := coe_realPart_mem_of_star_mem
    (S := (supportedOperators X D).toSubmodule.restrictScalars ℝ) hD
      (show star A ∈ supportedOperators X D from star_mem hD)
  have hn : ‖H - B‖ ≤ w := by
    have he : (ℜ (H - A) : Matrix (Config X) (Config X) ℂ) = H - B := by
      rw [map_sub, Subtype.coe_mk]
      simp [hH.isSelfAdjoint.coe_realPart, B]
    rw [← he]
    exact (realPart.norm_le _).trans hw
  have le_shift {C K : Matrix (Config X) (Config X) ℂ} (h : (C - K).IsHermitian)
      (hn' : ‖C - K‖ ≤ w) : C ≤ K + w • 1 := by
    apply sub_le_iff_le_add'.mp
    refine (IsSelfAdjoint.le_algebraMap_norm_self _ h.isSelfAdjoint).trans ?_
    rw [Algebra.algebraMap_eq_smul_one]
    exact smul_le_smul_of_nonneg_right hn' zero_le_one
  exact countLE_roundUp_of_supported hH hB hBD
    (le_shift (hB.sub hH) (by rwa [norm_sub_rev])) (le_shift (hH.sub hB) hn) (two_mul w).ge a

omit [∀ v, Nonempty (X v)] in
/-- Divisibility follows whenever the count stays constant up to the
right end of a clustering bound. -/
theorem dvd_countLE_of_roundUp {q : ℕ} (hq : 0 < q) (hH : H.IsHermitian)
    (hr : q * (hH.countLE a ⌈/⌉ q) ≤ hH.countLE (a + w))
    (hc : hH.countLE (a + w) ≤ hH.countLE a) : q ∣ hH.countLE a :=
  ⟨_, ((ceilDiv_le_iff_le_mul hq).mp le_rfl).antisymm (hr.trans hc)⟩

omit [∀ v, Nonempty (X v)] in
/-- At a ground-state gap it suffices to check the ground multiplicity. -/
theorem IsGapped.dvd_finrank_of_roundUp {q : ℕ} (hg : IsGapped H E Δ)
    (hH : H.IsHermitian) (hq : 0 < q)
    (hr : q * (hH.countLE E ⌈/⌉ q) ≤ hH.countLE (E + w)) (hw : w < Δ) :
    q ∣ Module.finrank ℂ (groundSpace H E) := by
  have hle := finrank_groundSpace_le_countLE hH (le_refl E)
  have hge := hg.countLE_le hH (add_lt_add_right hw E)
  exact ⟨_, (hle.trans ((ceilDiv_le_iff_le_mul hq).mp le_rfl)).antisymm (hr.trans hge)⟩

/-- A large gap with incompatible degeneracy precludes approximation
by any operator on the retained sites. -/
theorem IsGapped.le_two_mul_norm_sub_of_not_dvd (hg : IsGapped H E Δ)
    (hH : H.IsHermitian) (hD : A ∈ supportedOperators X D)
    (hd : ¬Fintype.card (ComplConfig X D) ∣ Module.finrank ℂ (groundSpace H E)) :
    Δ ≤ 2 * ‖H - A‖ :=
  le_of_not_gt fun h ↦ hd (hg.dvd_finrank_of_roundUp hH Fintype.card_pos
    (countLE_roundUp_of_norm_le hH hD le_rfl E) h)

open SiteExtension

variable {ι : Type*} [Fintype ι] {T : ι → Finset V} {Φ : Interaction X T} {c ℓ r : ι → ℝ}

/-- Total weight of the terms touching the complement of `D`, counting
each such term only once. -/
def incidentWeight (T : ι → Finset V) (D : Finset V) (ω : ι → ℝ) : ℝ :=
  ∑ i, if T i ⊆ D then 0 else ω i

namespace Interaction

omit [∀ v, Nonempty (X v)] in
/-- Replacing terms by their upper bounds costs at most their total width. -/
theorem replaceInactive_le_add (hℓ : ∀ i, (ℓ i : ℂ) • 1 ≤ Φ.term i)
    (c : ι → ℝ) (b : V → Bool) :
    (Φ.replaceInactive c b).hamiltonian ≤
      Φ.hamiltonian + incidentWeight T (activeSites b) (c - ℓ) • 1 := by
  unfold incidentWeight LocalInteraction.hamiltonian
  rw [sum_smul, ← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  have he : T i ⊆ activeSites b ↔ ∀ v ∈ T i, b v = true := by
    simp [subset_iff, activeSites]
  simp only [replaceInactive, he]
  split
  · rw [zero_smul, add_zero]
  · simp only [Pi.sub_apply, sub_smul, Complex.coe_smul]
    rw [← sub_le_iff_le_add, sub_sub_cancel]
    simpa only [Complex.coe_smul] using hℓ i

omit [∀ v, Nonempty (X v)] in
/-- Raising each deleted term by a margin raises all energies by the
sum of the margins on the deleted terms. -/
theorem add_le_replaceInactive (hr : ∀ i, Φ.term i ≤ (r i : ℂ) • 1)
    (c : ι → ℝ) (b : V → Bool) :
    Φ.hamiltonian + incidentWeight T (activeSites b) (c - r) • 1 ≤
      (Φ.replaceInactive c b).hamiltonian := by
  unfold incidentWeight LocalInteraction.hamiltonian
  rw [sum_smul, ← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  have he : T i ⊆ activeSites b ↔ ∀ v ∈ T i, b v = true := by
    simp [subset_iff, activeSites]
  simp only [replaceInactive, he]
  split
  · rw [zero_smul, add_zero]
  · simp only [Pi.sub_apply, sub_smul, Complex.coe_smul]
    rw [← le_sub_iff_add_le, sub_sub_cancel]
    simpa only [Complex.coe_smul] using hr i

/-- Clustering within the total width of the terms touching the omitted sites. -/
theorem countLE_roundUp (hh : ∀ i, (Φ.term i).IsHermitian)
    (hℓ : ∀ i, (ℓ i : ℂ) • 1 ≤ Φ.term i) (hr : ∀ i, Φ.term i ≤ (r i : ℂ) • 1)
    (D : Finset V) (a : ℝ) :
    let q := Fintype.card (ComplConfig X D)
    let h := isHermitian_hamiltonian hh
    q * (h.countLE a ⌈/⌉ q) ≤ h.countLE (a + incidentWeight T D (r - ℓ)) := by
  let b (v : V) := decide (v ∈ D)
  have he : activeSites b = D := by ext; simp [b, activeSites]
  have hi := replaceInactive_le_add hℓ r b
  have hm := Φ.replaceInactive_supported r b
  rw [he] at hi hm
  exact countLE_roundUp_of_supported (isHermitian_hamiltonian hh)
    (isHermitian_hamiltonian (isHermitian_replaceInactive_term hh r b)) hm hi
      (v := 0) (by simpa only [zero_smul, add_zero] using hamiltonian_le_replaceInactive hr b)
      (by rw [add_zero]) a

/-- Any set of sites whose incident width lies below the gap contributes
its full Hilbert dimension as a divisor of the ground degeneracy. -/
theorem dvd_finrank_of_incidentWeight_lt (hh : ∀ i, (Φ.term i).IsHermitian)
    (hℓ : ∀ i, (ℓ i : ℂ) • 1 ≤ Φ.term i) (hr : ∀ i, Φ.term i ≤ (r i : ℂ) • 1)
    (hg : IsGapped Φ.hamiltonian E Δ) (hw : incidentWeight T D (r - ℓ) < Δ) :
    Fintype.card (ComplConfig X D) ∣ Module.finrank ℂ (groundSpace Φ.hamiltonian E) :=
  hg.dvd_finrank_of_roundUp (isHermitian_hamiltonian hh) Fintype.card_pos
    (countLE_roundUp hh hℓ hr D E) hw

end Interaction

end ManyBody
