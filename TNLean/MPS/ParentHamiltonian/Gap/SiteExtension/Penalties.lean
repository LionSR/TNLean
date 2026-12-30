/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Gap.SiteExtension.SingleSite

/-!
# Exact gap of a frustration-free physical extension

For positive terms with a common zero, the energy at the bottom
of any sector is exactly the sum of the penalties for the terms
meeting an unused site. For nonnegative penalties this gives the
minimum of the old gap and the smallest incident penalty at a site
whose dimension increases. No individual norm bound is needed.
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

namespace Interaction

/-- Active terms are positive, so the scalar penalties give a lower
bound in every sector. -/
theorem incidentWeight_le_eigenvalues_replaceInactive
    (hp : ∀ i, 0 ≤ Φ.term i) (c : ι → ℝ) (b : V → Bool) (j : Config X) :
    incidentWeight T (activeSites b) c ≤ (isHermitian_hamiltonian
      (isHermitian_replaceInactive_term
        (fun i ↦ (IsSelfAdjoint.of_nonneg (hp i)).isHermitian) c b)).eigenvalues j := by
  have h0 : (0 : Matrix (Config X) (Config X) ℂ).IsHermitian := isHermitian_zero
  have hB := isHermitian_hamiltonian (isHermitian_replaceInactive_term
    (fun i ↦ (IsSelfAdjoint.of_nonneg (hp i)).isHermitian) c b)
  have hle : incidentWeight T (activeSites b) c • 1 ≤
      (Φ.replaceInactive c b).hamiltonian := by
    unfold incidentWeight LocalInteraction.hamiltonian
    rw [sum_smul]
    refine sum_le_sum fun i _ ↦ ?_
    have he : T i ⊆ activeSites b ↔ ∀ v ∈ T i, b v = true := by
      simp [subset_iff, activeSites]
    simp only [replaceInactive, he, Complex.coe_smul]
    split
    · rw [zero_smul]
      exact hp i
    · exact le_rfl
  have h := h0.eigenvalues_le_add hB (w := -incidentWeight T (activeSites b) c)
    (by rw [neg_smul, ← sub_eq_add_neg]; exact sub_nonneg.mpr hle) j
  rw [h0.eigenvalues_eq_zero_iff.mpr rfl, Pi.zero_apply, ← sub_eq_add_neg] at h
  exact sub_nonneg.mp h

/-- **Exact sector minimum**, even for negative scalar penalties. -/
theorem isLeast_replaceInactive (hp : ∀ i, 0 ≤ Φ.term i)
    (hz : groundSpace Φ.hamiltonian 0 ≠ ⊥) (c : ι → ℝ) (b : V → Bool) :
    IsLeast (Set.range (isHermitian_hamiltonian
      (isHermitian_replaceInactive_term
        (fun i ↦ (IsSelfAdjoint.of_nonneg (hp i)).isHermitian) c b)).eigenvalues)
      (incidentWeight T (activeSites b) c) := by
  have hH := isHermitian_hamiltonian (fun i ↦ (IsSelfAdjoint.of_nonneg (hp i)).isHermitian)
  have hB := isHermitian_hamiltonian (isHermitian_replaceInactive_term
    (fun i ↦ (IsSelfAdjoint.of_nonneg (hp i)).isHermitian) c b)
  obtain ⟨j, hj⟩ := (groundSpace_ne_bot_iff_exists_eigenvalue hH 0).mp hz
  constructor
  · refine ⟨j, le_antisymm ?_ (incidentWeight_le_eigenvalues_replaceInactive hp c b j)⟩
    have hle := replaceInactive_le_add (Φ := Φ) (ℓ := 0) (fun i ↦ by simpa using hp i) c b
    rw [sub_zero] at hle
    exact (hB.eigenvalues_le_add hH hle j).trans_eq (by rw [hj, zero_add])
  · rintro _ ⟨i, rfl⟩
    exact incidentWeight_le_eigenvalues_replaceInactive hp c b i

variable [∀ v, Nonempty (X v)]

/-- If every new local state costs a positive incident penalty,
the zero eigenspace is exactly the image, even for a trivial kernel. -/
theorem groundSpace_extendSites_zero_eq_map (hU : ∀ v, (U v).IsIsometry)
    (hp : ∀ i, 0 ≤ Φ.term i) (hc : ∀ i, 0 ≤ c i)
    (hs : ∀ v, Fintype.card (X v) < Fintype.card (Y v) → 0 < ∑ i with v ∈ T i, c i) :
    groundSpace (Φ.extendSites U c).hamiltonian 0 =
      Submodule.map (toEuclideanLin (piKronecker U)) (groundSpace Φ.hamiltonian 0) := by
  have hh (i) := (IsSelfAdjoint.of_nonneg (hp i)).isHermitian
  refine (groundSpace_extendSites_eq_map_iff hU hh c 0).mpr fun b hb he ↦ ?_
  obtain ⟨v, hv, hm⟩ := exists_inactive_of_ne_all hb he
  by_contra hn
  obtain ⟨j, hj⟩ := (groundSpace_ne_bot_iff_exists_eigenvalue
    (isHermitian_hamiltonian (isHermitian_replaceInactive_term hh c b)) 0).mp hn
  have hsub : activeSites b ⊆ activeSites (exceptSite v) := by
    simp [activeSites_exceptSite, subset_iff, hv]
  have hweight := (incidentWeight_antitone T hc hsub).trans
    (incidentWeight_le_eigenvalues_replaceInactive hp c b j)
  simp only [incidentWeight_exceptSite, hj] at hweight
  exact (hs v hm).not_ge hweight

/-- **Exact extension criterion for positive terms.** A spectral gap
above zero with the prescribed kernel survives if and only if it was
present originally and every newly available site costs at least
that gap. Neither translation invariance nor commutation is needed. -/
theorem isGapped_and_eq_map_extendSites_zero_iff (hU : ∀ v, (U v).IsIsometry)
    (hp : ∀ i, 0 ≤ Φ.term i) (hc : ∀ i, 0 ≤ c i) (hΔ : 0 < Δ) :
    IsGapped (Φ.extendSites U c).hamiltonian 0 Δ ∧
      groundSpace (Φ.extendSites U c).hamiltonian 0 =
        Submodule.map (toEuclideanLin (piKronecker U)) (groundSpace Φ.hamiltonian 0) ↔
    IsGapped Φ.hamiltonian 0 Δ ∧
      ∀ v, Fintype.card (X v) < Fintype.card (Y v) → Δ ≤ ∑ i with v ∈ T i, c i := by
  have hh (i) := (IsSelfAdjoint.of_nonneg (hp i)).isHermitian
  rw [isGapped_and_eq_map_extendSites_iff hU hh c hΔ, zero_add]
  refine and_congr_right fun hg ↦ ?_
  have hz := ((isGapped_iff_eigenvalues (isHermitian_hamiltonian hh)).mp hg).1
  have he (b : V → Bool) :
      (∀ j, Δ ≤ (isHermitian_hamiltonian (isHermitian_replaceInactive_term hh c b)).eigenvalues j) ↔
        Δ ≤ incidentWeight T (activeSites b) c := by
    obtain ⟨⟨j, hj⟩, _⟩ := isLeast_replaceInactive hp hz c b
    exact ⟨fun h ↦ (h j).trans_eq hj,
      fun h j ↦ h.trans (incidentWeight_le_eigenvalues_replaceInactive hp c b j)⟩
  simp only [he]
  suffices h : (∀ b : V → Bool, b ≠ (fun _ ↦ true) → sectorDimension X Y b ≠ 0 →
      Δ ≤ incidentWeight T (activeSites b) c) ↔
      ∀ v, Fintype.card (X v) < Fintype.card (Y v) →
        Δ ≤ incidentWeight T (activeSites (exceptSite v)) c by
    simpa only [incidentWeight_exceptSite] using h
  refine forall_inactive_iff fun b v hv h ↦ h.trans (incidentWeight_antitone T hc ?_)
  simp [activeSites_exceptSite, subset_iff, hv]

/-- With positive incident penalties, the full gap above zero is
the smaller of the original gap and the cheapest additional site. -/
theorem isGapped_extendSites_zero_iff (hU : ∀ v, (U v).IsIsometry)
    (hp : ∀ i, 0 ≤ Φ.term i) (hc : ∀ i, 0 ≤ c i) (hΔ : 0 < Δ)
    (hs : ∀ v, Fintype.card (X v) < Fintype.card (Y v) → 0 < ∑ i with v ∈ T i, c i) :
    IsGapped (Φ.extendSites U c).hamiltonian 0 Δ ↔ IsGapped Φ.hamiltonian 0 Δ ∧
      ∀ v, Fintype.card (X v) < Fintype.card (Y v) → Δ ≤ ∑ i with v ∈ T i, c i := by
  rw [← isGapped_and_eq_map_extendSites_zero_iff hU hp hc hΔ,
    and_iff_left (groundSpace_extendSites_zero_eq_map hU hp hc hs)]

end Interaction

end ManyBody
