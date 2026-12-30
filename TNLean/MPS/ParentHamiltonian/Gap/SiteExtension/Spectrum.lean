/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Gap.SiteExtension.Local

/-!
# All spectral multiplicities of an isometric extension

For each pattern of active sites the spectrum is that of the original
Hamiltonian with terms meeting any inactive site replaced by their
scalar energies. The weight of this spectrum, with its original
multiplicities, is the dimension of the corresponding sector divided
by the dimension of the original Hilbert space.

These are project results for arbitrary Hermitian terms.
-/

@[expose] public section

noncomputable section

open Matrix Finset

namespace ManyBody

open SiteExtension

variable {V : Type*} [Fintype V] [DecidableEq V] {X Y : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] [∀ v, DecidableEq (X v)]
  [∀ v, DecidableEq (Y v)] {U : (v : V) → Matrix (Y v) (X v) ℂ}
  {ι : Type*} {T : ι → Finset V} {D : Finset V}

namespace SiteExtension

omit [Fintype V] [DecidableEq V] in
private theorem active_region (U : (v : V) → Matrix (Y v) (X v) ℂ)
    (b : V → Bool) (a : Labels X Y) (h : ∀ v ∈ D, b v = true) :
    let M := regionMap (fun v ↦ inclusionFrame (U v) (b v) (a v)) D
    M = regionMap U D ∨ M = 0 := by
  dsimp only
  by_cases hz : ∃ v ∈ D, inclusionFrame (U v) true (a v) = 0
  · obtain ⟨v, hv, he⟩ := hz
    right
    rw [regionMap, piKronecker_eq_zero_iff]
    exact ⟨⟨v, hv⟩, by simpa only [h v hv] using he⟩
  push Not at hz
  left
  unfold regionMap
  congr 1
  funext v
  dsimp only
  rw [h v v.property]
  exact (inclusionFrame_true (U v) (a v)).resolve_right (hz v v.property)

omit [Fintype V] in
private theorem inactive_region (hU : ∀ v, (U v).IsIsometry)
    (b : V → Bool) (a : Labels X Y) (h : ¬ ∀ v ∈ D, b v = true) :
    (regionMap U D)ᴴ * regionMap (fun v ↦ inclusionFrame (U v) (b v) (a v)) D = 0 := by
  push Not at h
  obtain ⟨v, hv, he⟩ := h
  have he' : b v = false := by simpa using he
  unfold regionMap
  rw [conjTranspose_piKronecker, piKronecker_mul, piKronecker_eq_zero_iff]
  exact ⟨⟨v, hv⟩, by simpa only [he'] using (hU v).conjTranspose_mul_inclusionFrame_false (a v)⟩

end SiteExtension

namespace Interaction

/-- The full tensor isometry intertwines each term individually. -/
theorem extendSites_term_mul (Φ : Interaction X T) (hU : ∀ v, (U v).IsIsometry)
    (c : ι → ℝ) (i : ι) :
    (Φ.extendSites U c).term i * piKronecker U = piKronecker U * Φ.term i := by
  conv_rhs => rhs; rw [← Φ.place_localMatrix i]
  exact (piKronecker_mul_place U ((regionMap_isIsometry hU (T i)).extendBy_mul
    (c i) (Φ.localMatrix i)).symm).symm

/-- For a general pattern the intertwiners suppress the nonscalar
part of exactly those terms that meet an inactive site. -/
theorem extendSites_term_mul_frame (Φ : Interaction X T) (hU : ∀ v, (U v).IsIsometry)
    (c : ι → ℝ) (b : V → Bool) (a : Labels X Y) (i : ι) :
    (Φ.extendSites U c).term i * productFrame U b a =
      productFrame U b a * (Φ.replaceInactive c b).term i := by
  let F (v : V) := inclusionFrame (U v) (b v) (a v)
  let M := regionMap F (T i)
  let K := Φ.localMatrix i
  let J := (regionMap U (T i)).extendBy (c i) K
  change place (T i) J * piKronecker F = piKronecker F *
    (if ∀ v ∈ T i, b v = true then Φ.term i else (c i : ℂ) • 1)
  split
  · rename_i h
    rw [← place_localMatrix Φ i]
    symm
    apply piKronecker_mul_place
    change M * K = J * M
    rcases active_region (D := T i) U b a h with he | he
    · rw [show M = _ from he]
      exact ((regionMap_isIsometry hU (T i)).extendBy_mul _ _).symm
    · rw [show M = 0 from he, Matrix.zero_mul, Matrix.mul_zero]
  · rename_i h
    rw [← place_one (X := X) (D := T i), ← place_smul]
    symm
    apply piKronecker_mul_place
    exact (extendBy_mul_of_orthogonal (inactive_region hU b a h) _ K).symm

variable [Fintype ι] {Φ : Interaction X T}

/-- Exact intertwining on the encoded subspace. -/
theorem hamiltonian_extendSites_mul (Φ : Interaction X T) (hU : ∀ v, (U v).IsIsometry)
    (c : ι → ℝ) :
    (Φ.extendSites U c).hamiltonian * piKronecker U = piKronecker U * Φ.hamiltonian := by
  simp only [LocalInteraction.hamiltonian, Matrix.sum_mul, Matrix.mul_sum,
    Φ.extendSites_term_mul hU]

/-- Intertwining for every pattern, including vacancies. -/
theorem hamiltonian_extendSites_mul_frame (Φ : Interaction X T)
    (hU : ∀ v, (U v).IsIsometry) (c : ι → ℝ) (b : V → Bool) (a : Labels X Y) :
    (Φ.extendSites U c).hamiltonian * productFrame U b a =
      productFrame U b a * (Φ.replaceInactive c b).hamiltonian := by
  simp only [LocalInteraction.hamiltonian, Matrix.sum_mul, Matrix.mul_sum,
    Φ.extendSites_term_mul_frame hU]

variable [∀ v, Nonempty (X v)]

/-- **Spectral sum identity.** The test function is arbitrary and
the weights are integers. The scalar penalties need not be positive. -/
theorem sum_eigenvalues_extendSites (hU : ∀ v, (U v).IsIsometry)
    (hh : ∀ i, (Φ.term i).IsHermitian) (c : ι → ℝ) (f : ℝ → ℝ) :
    let h := isHermitian_hamiltonian (isHermitian_extendSites_term hh U c)
    let h' := fun b ↦ isHermitian_hamiltonian (isHermitian_replaceInactive_term hh c b)
    Fintype.card (Config X) * (∑ j, f (h.eigenvalues j)) =
      ∑ b, sectorDimension X Y b * ∑ i, f ((h' b).eigenvalues i) :=
  (isHermitian_hamiltonian (isHermitian_extendSites_term hh U c)).sum_eigenvalues_of_intertwining
    (fun b ↦ isHermitian_hamiltonian (isHermitian_replaceInactive_term hh c b))
    (sum_productFrame_target hU) (sum_productFrame_source hU)
    (Φ.hamiltonian_extendSites_mul_frame hU c) f

/-- **Exact multiplicity at every energy** for independent on-site
isometric extensions of an interacting system. -/
theorem finrank_groundSpace_extendSites (hU : ∀ v, (U v).IsIsometry)
    (hh : ∀ i, (Φ.term i).IsHermitian) (c : ι → ℝ) (E : ℝ) :
    Fintype.card (Config X) * Module.finrank ℂ (groundSpace (Φ.extendSites U c).hamiltonian E) =
      ∑ b, sectorDimension X Y b *
        Module.finrank ℂ (groundSpace (Φ.replaceInactive c b).hamiltonian E) :=
  (isHermitian_hamiltonian (isHermitian_extendSites_term hh U c)).finrank_eigenspace_of_intertwining
    (fun b ↦ isHermitian_hamiltonian (isHermitian_replaceInactive_term hh c b))
    (sum_productFrame_target hU) (sum_productFrame_source hU)
    (Φ.hamiltonian_extendSites_mul_frame hU c) E

end Interaction

end ManyBody
