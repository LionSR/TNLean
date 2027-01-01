/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Cover.StripCover

/-!
# Uniform propagation through a strip cover

A single cover works for every subfamily of a positive interaction.
We delete terms near the strip endpoints and localize the relative
evolution with the factorial Lieb–Robinson bound. Three factors
then suffice even as the number of strips grows.
-/

@[expose] public section

open ManyBody Matrix SpectralFilter
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder NNReal

namespace TNLean.PEPS.TorusCover

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    {X : V → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {S : ι → Finset V} {Φ : Interaction X S} {g : SimpleGraph V} {a d : ℕ}
    {L K : List (Finset ι)} {u v : EuclideanSpace ℂ (Config X)}
    {r : ℕ} {s : ℝ≥0} {δ T : ℝ}

/-- A diameter, a support size and the sum of term norms at a site. -/
structure TermBounds (g : SimpleGraph V) (Φ : Interaction X S)
    (a l : ℕ) (b : ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ Φ.term i
  diam : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, g.edist x y ≤ a
  size : ∀ i, (S i).card ≤ l
  pos : 0 ≤ b
  budget : ∀ x, ∑ i ∈ Finset.univ.filter (fun i ↦ x ∈ S i), ‖Φ.term i‖ ≤ b

variable {l : ℕ} {b : ℝ}

omit [DecidableEq ι] in
theorem TermBounds.restrict (h : TermBounds g Φ a l b) (p : ι → Prop) [DecidablePred p] :
    TermBounds g (Φ.restrict p) a l b :=
  ⟨fun i ↦ LocalInteraction.restrict_term_nonneg (h.nonneg i), h.diam, h.size, h.pos,
    fun x ↦ (Finset.sum_le_sum fun i _ ↦ Φ.norm_restrict_term_le p i).trans (h.budget x)⟩

/-- Factorial tail for a collar of width `(d+1)a` around the removed terms. -/
noncomputable def propagationError (Φ : Interaction X S) (J : Finset ι)
    (l d : ℕ) (b T : ℝ) : ℝ :=
  2 * (∑ i ∈ J, ‖Φ.term i‖) * (2 * l * b) ^ (d + 1) * T ^ (d + 2) /
    (d + 2).factorial

variable (c : StripCover g S a d)

theorem StripCover.factorize (h : TermBounds g Φ a l b) (W : Finset ι) {t : ℝ}
    (ht : |t| ≤ T) :
    let Ψ := Φ.restrict (· ∈ W)
    let B := Ψ.partialHamiltonian c.omitted
    let K := Ψ.partialHamiltonian c.inside
    ‖hermitianUnitaryPath (Φ.partialHamiltonian W) t -
      relativeUnitary K (K - B) t * hermitianUnitaryPath (Ψ.hamiltonian - B) t‖ ≤
        propagationError Φ c.omitted l d b T := by
  intro Ψ B K
  have hΨ : TermBounds g Ψ a l b := h.restrict _
  have hh : ∀ i, (Ψ.term i).IsHermitian :=
    fun i ↦ (nonneg_iff_posSemidef.mp (hΨ.nonneg i)).isHermitian
  have hr := LocalInteraction.norm_relativeUnitary_sub_truncation_le g Ψ hh a h.diam l
    h.size h.pos hΨ.budget c.omitted c.collar d c.clearance t
  have he : Ψ.hamiltonian = Φ.partialHamiltonian W := by
    simp [Ψ, LocalInteraction.hamiltonian_restrict]
  have hp : 0 ≤ Ψ.hamiltonian - B :=
    sub_nonneg.mpr (partial_le_of_subset hΨ.nonneg (Finset.subset_univ _))
  have hn := path_norm_le (nonneg_iff_posSemidef.mp hp).isHermitian t
  rw [← he]
  let U := relativeUnitary Ψ.hamiltonian (Ψ.hamiltonian - B) t
  let U' := relativeUnitary K (K - B) t
  have hmul : (U - U') * hermitianUnitaryPath (Ψ.hamiltonian - B) t =
      hermitianUnitaryPath Ψ.hamiltonian t -
        U' * hermitianUnitaryPath (Ψ.hamiltonian - B) t := by
    rw [sub_mul]
    simp only [U, relativeUnitary, mul_assoc, hermitianUnitaryPath_neg_mul, mul_one]
  rw [← hmul]
  refine (norm_mul_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hn).trans (hr.trans ?_))
  unfold propagationError
  have := h.pos
  gcongr
  exact Φ.norm_restrict_term_le _ _

/-- The common error bound from the two layers for a time budget `T`. -/
noncomputable def StripCover.error (Φ : Interaction X S) (l r : ℕ) (b δ T : ℝ) : ℝ :=
  propagationError Φ c.omitted l d b T + 2 * Real.sqrt (2 / r) +
    Real.sqrt (2 * T * (c.centers.length * δ)) +
    2 * Real.sqrt (2 * T * (c.endpoints.length * δ))

/-- Simultaneous approximate invariance for all partial Hamiltonians. -/
def StableWithin (Φ : Interaction X S) (ε : ℝ → ℝ)
    (v : EuclideanSpace ℂ (Config X)) : Prop :=
  ∀ (W : Finset ι) (T t : ℝ), |t| ≤ T →
    ‖toEuclideanLin (hermitianUnitaryPath (Φ.partialHamiltonian W) t) v - v‖ ≤ ε T

omit [DecidableEq ι] in
theorem StripCover.stable (h : TermBounds g Φ a l b)
    (hv : Filtered (stripTerms Φ c.centers) (stripTerms Φ c.endpoints) δ r v) :
    StableWithin Φ (c.error Φ l r b δ) v := by
  classical
  intro W T t ht
  let Ψ := Φ.restrict (· ∈ W)
  have hp : ∀ i, 0 ≤ Ψ.term i := (h.restrict _).nonneg
  have he := hv.three_evolutions
    (sub_nonneg.mpr (partial_le_of_subset hp (Finset.subset_univ _)))
    (partial_nonneg hp c.inside)
    (sub_nonneg.mpr (partial_le_of_subset hp c.omitted_subset))
    (c.first_energy h.nonneg W) (c.second_energy h.nonneg (· ∈ W))
    ((sub_le_self _ (partial_nonneg hp _)).trans (c.second_energy h.nonneg (· ∈ W)))
    ht (c.factorize h W ht)
  simpa only [stripTerms, List.length_map, StripCover.error] using he

omit [DecidableEq ι] in
/-- One stopping time and one concrete circuit prepare both inputs.
No hypothesis on low energies is required. -/
theorem StripCover.exists_stable_pair (h : TermBounds g Φ a l b)
    (hδ : 0 < δ) (hs : 1 ≤ (s : ℝ) * δ ^ 2)
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hr : 0 < r) :
    let f := sweep (stripTerms Φ c.centers) (stripTerms Φ c.endpoints) s
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ r ∧
      StableWithin Φ (c.error Φ l r b δ) (f^[j] u) ∧
      StableWithin Φ (c.error Φ l r b δ) (f^[j] v) := by
  obtain ⟨j, hj, hj', hu', hv'⟩ := exists_filtered_pair
    (c.separated₁.isLayer h.nonneg) (c.separated₂.isLayer h.nonneg) hδ hs hu hv hr
  exact ⟨j, hj, hj', c.stable h hu', c.stable h hv'⟩

end TNLean.PEPS.TorusCover
