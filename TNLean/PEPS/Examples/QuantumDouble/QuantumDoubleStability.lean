/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.DecayFunction
public import QICLean.ManyBody.Sites.Lattice.TorusBox
public import TNLean.PEPS.Examples.QuantumDouble.QuantumDoubleLatticeHamiltonian
public import TNLean.PEPS.Injectivity.Closure.PairConjugacy
import QICLean.ManyBody.Dynamics.RapidDecay
import QICLean.ManyBody.Hamiltonian.Stability.Commuting
import QICLean.ManyBody.Hamiltonian.Stability.RegionProjection
import QICLean.Representation.Permutation.IsotypicDimension
import QICLean.Spectral.Projection.KernelProjection
import QICLean.Spectral.Projection.SpectralPatch
import TNLean.PEPS.Examples.QuantumDouble.QuantumDoubleLocalOrder
import TNLean.PEPS.Examples.QuantumDouble.QuantumDoubleTorusKernel

/-!
# Stability of the quantum double models

Let `G` be a finite group, not necessarily abelian, and let `H₀` be the blocked quantum double
Hamiltonian of `G` on a torus. Its ground space has a basis indexed by the conjugacy classes of
commuting pairs of elements of `G`. Under a perturbation by a sum of small operators on boxes whose
norms decay with the radius like a stretched exponential, exactly as many eigenvalues remain within
`ε L` of some energy `e`, where `ε L ≤ C e^{-c L^β}`, all other eigenvalues are at least
`e + 1 / 2`, and the whole spectrum moves by a small relative amount. The threshold on the strength
of the perturbation does not depend on the size of the torus.

The terms of `H₀` are commuting projections, so this is an instance of the theorem of Bravyi,
Hastings and Michalakis, `ManyBody.exists_band_stability_of_commute`. Its hypothesis is local
topological quantum order, `TNLean.PEPS.exists_compression_quantumDoubleKInteraction`.

## Main results

* `TNLean.PEPS.exists_quantumDoubleK_stability` — the statement with the projection onto the states
  that come from the ground space.
* `TNLean.PEPS.exists_quantumDoubleK_stability_eigenvalues` — the statement for the eigenvalues.

## References

* S. Bravyi, M. B. Hastings and S. Michalakis, *Topological quantum order: stability under local
  perturbations*, arXiv:1001.0344, Theorem `thm:main`.
* S. X. Cui, D. Ding, X. Han, G. Penington, D. Ranard, B. C. Rayhaun and Z. Shangnan, *Kitaev's
  quantum double model as an error correcting code*, arXiv:1908.02829.
* N. Schuch, I. Cirac and D. Pérez-García, *PEPS as ground states: degeneracy and topology*,
  arXiv:1001.3807v3, Eq. 7.10.
-/

public section

open Matrix
open ManyBody (HasStretchedDecay HasStretchedRate torusBox torusBoxGraph supportedOperators)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace TNLean.PEPS

universe u

variable {G : Type u} [Group G] [Fintype G] [DecidableEq G]

/-- The quantum double Hamiltonian is Hermitian. -/
theorem isHermitian_quantumDoubleKHamiltonian (width height : ℕ) [NeZero width] [NeZero height]
    [Fact (2 < width)] [Fact (2 < height)] :
    (quantumDoubleKHamiltonian G width height).IsHermitian :=
  ManyBody.Interaction.isHermitian_hamiltonian fun i =>
    (quantumDoubleKInteraction_isStarProjection i).isSelfAdjoint

private theorem trace_regionGroundProjection_quantumDoubleK (width height : ℕ) [NeZero width]
    [NeZero height] [Fact (2 < width)] [Fact (2 < height)] :
    ((quantumDoubleKInteraction G width height).regionGroundProjection Finset.univ).trace =
      Nat.card (CommutingPairConjugacyClass G) := by
  have hP := ManyBody.Interaction.isStarProjection_regionGroundProjection
    (quantumDoubleKInteraction G width height) Finset.univ
  rw [PermutationRepresentation.trace_eq_finrank_range_of_mul_self hP.isIdempotentElem.eq,
    ← finrank_ker_quantumDoubleKHamiltonian (width := width) (height := height)]
  suffices h : LinearMap.range (toLin'
      ((quantumDoubleKInteraction G width height).regionGroundProjection Finset.univ)) =
        (mulVecLin (quantumDoubleKHamiltonian G width height)).ker by rw [h]
  ext ψ
  rw [LinearMap.mem_ker, mulVecLin_apply, ManyBody.Interaction.regionGroundProjection_univ,
    ← kernelProjection_mulVec_eq_self_iff
      (isHermitian_quantumDoubleKHamiltonian (G := G) width height)]
  rw [ManyBody.Interaction.regionGroundProjection_univ] at hP
  constructor
  · rintro ⟨φ, rfl⟩
    change _ *ᵥ (_ *ᵥ φ) = _ *ᵥ φ
    rw [mulVec_mulVec]
    exact congrArg (· *ᵥ φ) hP.isIdempotentElem.eq
  · exact fun h => ⟨ψ, h⟩

/-- **Stability of the quantum double models.** Let `f ≥ 0` decay like a stretched exponential, and
let `κ` bound the ratio of the periods to a length `L`. There are a threshold `J₀ > 0`, a constant
`c₁`, a function `ε` with `ε L ≤ C e^{-c L^β}` for any chosen `β < α`, and a length `L₀` such that
the following holds for the quantum double of `G` on every torus with periods between `L` and `κ L`,
for every `L ≥ L₀`. Let `V_{x,r}` be Hermitian operators on the boxes of radius `r` about the sites
`x`, with `‖V_{x,r}‖ ≤ J f r` and `J ≤ J₀`. Then there are an orthogonal projection `P` that
commutes with `H = H₀ + ∑_{x,r} V_{x,r}`, whose rank is the number of conjugacy classes of commuting
pairs of elements of `G`, and an energy `e` such that `H` is within `ε L` of `e` on the range of
`P`, and `H ≥ e + 1 / 2` on its orthogonal complement. Moreover, for the eigenvalues in decreasing
order, `λᵢ(H)` differs from `e + λᵢ(H₀)` by at most `J c₁ λᵢ(H₀) + ε L`. Bravyi, Hastings and
Michalakis, arXiv:1001.0344, Theorem `thm:main`, for the quantum double models. None of the
constants depends on `G`. -/
theorem exists_quantumDoubleK_stability (κ : ℕ) {f : ℕ → ℝ} {Cf cf α β : ℝ} (hcf : 0 < cf)
    (hβ : 0 < β) (hβα : β < α) (hα1 : α ≤ 1) (hf : HasStretchedDecay f Cf cf α)
    (hf0 : ∀ r, 0 ≤ f r) :
    ∃ J₀ : ℝ, 0 < J₀ ∧ ∃ c₁ : ℝ, 0 ≤ c₁ ∧ ∃ ε : ℕ → ℝ, HasStretchedRate ε β ∧ ∃ L₀ : ℕ,
      ∀ {G : Type u} [Group G] [Fintype G] [DecidableEq G] (L width height : ℕ) [NeZero width]
        [NeZero height] [Fact (2 < width)] [Fact (2 < height)],
        L₀ ≤ L → L ≤ width → L ≤ height → width ≤ κ * L → height ≤ κ * L → ∀ (N : ℕ)
        (V : TorusVertex width height → Fin N → Matrix (QuantumDoubleKLatticeConfig width height G)
          (QuantumDoubleKLatticeConfig width height G) ℂ) (J : ℝ),
        0 ≤ J → J ≤ J₀ →
        (∀ x (r : Fin N), V x r ∈
          supportedOperators (fun _ : TorusVertex width height => G × G × G × G)
            (torusBox id x r)) →
        (∀ x r, (V x r).IsHermitian) → (∀ x (r : Fin N), ‖V x r‖ ≤ J * f r) →
        ∃ (P : Matrix (QuantumDoubleKLatticeConfig width height G)
            (QuantumDoubleKLatticeConfig width height G) ℂ) (e : ℝ), IsStarProjection P ∧
          P.trace = Nat.card (CommutingPairConjugacyClass G) ∧
          Commute (quantumDoubleKHamiltonian G width height + ∑ x, ∑ r, V x r) P ∧
          ‖(quantumDoubleKHamiltonian G width height + ∑ x, ∑ r, V x r - (e : ℂ) • 1) * P‖ ≤ ε L ∧
          ((e + 1 / 2 : ℝ) : ℂ) • (1 - P) ≤
            (quantumDoubleKHamiltonian G width height + ∑ x, ∑ r, V x r) * (1 - P) ∧
          ∀ (hH : (quantumDoubleKHamiltonian G width height + ∑ x, ∑ r, V x r).IsHermitian) i,
            |hH.eigenvalues₀ i -
                (e + (isHermitian_quantumDoubleKHamiltonian width height).eigenvalues₀ i)| ≤
              J * c₁ * (isHermitian_quantumDoubleKHamiltonian width height).eigenvalues₀ i +
                ε L := by
  obtain ⟨J₀, hJ₀, c₁, hc₁, ε, hε, M₀, h⟩ :=
    ManyBody.exists_band_stability_of_commute.{0, u, 0} 1 9 2 36 (49 * (κ : ℝ) ^ 2 + 4) 2 hcf hβ hβα
      hα1 hf hf0
  -- the linear size is the largest `M` with `2 M + 6 ≤ L`
  refine ⟨J₀, hJ₀, c₁, hc₁, fun L => ε ((L - 6) / 2), ?_, 2 * M₀ + 6, ?_⟩
  · have hβ1 := hβα.le.trans hα1
    have hpred {δ : ℕ → ℝ} (hδ : HasStretchedRate δ β) :
        HasStretchedRate (fun L => δ (L - 1)) β :=
      hδ.comp_of_le hβ hβ1 (φ := (· - 1)) fun r => by omega
    exact hpred <| hpred <| hpred <| hpred <| hpred <| hpred <|
      hε.comp_of_le hβ hβ1 (φ := (· / 2)) fun r => by omega
  intro G _ _ _ L width height _ _ _ _ hL hw hh hw' hh' N V J hJ hJ1 hV hVh hVn
  set M := (L - 6) / 2 with hM
  have hcard : (Fintype.card (TorusVertex width height) : ℝ) ≤
      (49 * (κ : ℝ) ^ 2 + 4) * ((M : ℝ) + 1) ^ 2 := by
    have h1 : L ≤ 7 * (M + 1) := by omega
    have h2 : width * height ≤ κ * (7 * (M + 1)) * (κ * (7 * (M + 1))) :=
      Nat.mul_le_mul (hw'.trans (Nat.mul_le_mul_left κ h1)) (hh'.trans (Nat.mul_le_mul_left κ h1))
    rw [Fintype.card_prod, ZMod.card, ZMod.card]
    have h3 : ((width * height : ℕ) : ℝ) ≤ κ * (7 * ((M : ℝ) + 1)) * (κ * (7 * (M + 1))) := by
      exact_mod_cast h2
    nlinarith [sq_nonneg ((M : ℝ) + 1)]
  have hp := quantumDoubleKInteraction_isStarProjection (width := width) (height := height) (G := G)
  let Ψ : ManyBody.Interaction (fun _ : TorusVertex width height => G × G × G × G)
      (fun k : TorusVertex width height × Fin N => ManyBody.graphBall
        (torusBoxGraph (id : TorusVertex width height → TorusVertex width height)) k.1
        (k.2 : ℕ)) :=
    { term := fun k => V k.1 k.2
      mem := fun k => ManyBody.supportedOperators_mono (torusBox_id_subset_graphBall k.1 k.2)
        (hV k.1 k.2) }
  have hΨ : Ψ.hamiltonian = ∑ x, ∑ r, V x r := by
    simp [Ψ, ManyBody.LocalInteraction.hamiltonian, Fintype.sum_prod_type]
  obtain ⟨P, e, hP, hc, htr, h1, h2, h3⟩ := h _ (quantumDoubleKInteraction G width height)
    (isUniformlyLocal_quantumDoubleKInteraction (by nlinarith [sq_nonneg (κ : ℝ)]))
    quantumDoubleKInteraction_posSemidef (fun i => (hp i).isIdempotentElem.eq.ge)
    quantumDoubleKInteraction_commute zeroSpace_quantumDoubleKInteraction_ne_bot M (by omega) hcard
    (fun x r l hr hl _ O hO => exists_compression_quantumDoubleKInteraction (x := x) (r := r)
      (by omega) (by omega)
      ((ManyBody.torusBox_mono _ x (by omega)).trans (torusBox_id_subset_graphBall x (r + l)))
      (ManyBody.supportedOperators_mono (ManyBody.graphBall_torusBoxGraph_subset x r) hO))
    N Ψ J hJ hJ1 (fun k => hVh k.1 k.2) fun k => hVn k.1 k.2
  rw [hΨ] at hc h1 h2
  simp only [hΨ] at h3
  exact ⟨P, e, hP, htr.trans (trace_regionGroundProjection_quantumDoubleK width height), hc, h1, h2,
    h3 (isHermitian_quantumDoubleKHamiltonian width height)⟩

/-- **Stability of the ground state degeneracy and of the gap of the quantum double models.** Under
the hypotheses of `exists_quantumDoubleK_stability`, on every large torus the number of eigenvalues
of the perturbed Hamiltonian within `ε L` of some energy `e`, counted with multiplicity, is the
number of conjugacy classes of commuting pairs of elements of `G`, and all other eigenvalues are at
least `e + 1 / 2`; the `i`-th eigenvalue differs from `e + λᵢ(H₀)` by at most
`J c₁ λᵢ(H₀) + ε L`. Bravyi, Hastings and Michalakis, arXiv:1001.0344, Theorem `thm:main`, for the
quantum double models. -/
theorem exists_quantumDoubleK_stability_eigenvalues (κ : ℕ) {f : ℕ → ℝ} {Cf cf α β : ℝ}
    (hcf : 0 < cf) (hβ : 0 < β) (hβα : β < α) (hα1 : α ≤ 1) (hf : HasStretchedDecay f Cf cf α)
    (hf0 : ∀ r, 0 ≤ f r) :
    ∃ J₀ : ℝ, 0 < J₀ ∧ ∃ c₁ : ℝ, 0 ≤ c₁ ∧ ∃ ε : ℕ → ℝ, HasStretchedRate ε β ∧ ∃ L₀ : ℕ,
      ∀ {G : Type u} [Group G] [Fintype G] [DecidableEq G] (L width height : ℕ) [NeZero width]
        [NeZero height] [Fact (2 < width)] [Fact (2 < height)],
        L₀ ≤ L → L ≤ width → L ≤ height → width ≤ κ * L → height ≤ κ * L → ∀ (N : ℕ)
        (V : TorusVertex width height → Fin N → Matrix (QuantumDoubleKLatticeConfig width height G)
          (QuantumDoubleKLatticeConfig width height G) ℂ) (J : ℝ),
        0 ≤ J → J ≤ J₀ →
        (∀ x (r : Fin N), V x r ∈
          supportedOperators (fun _ : TorusVertex width height => G × G × G × G)
            (torusBox id x r)) →
        (∀ x r, (V x r).IsHermitian) → (∀ x (r : Fin N), ‖V x r‖ ≤ J * f r) →
        ∃ (hH : (quantumDoubleKHamiltonian G width height + ∑ x, ∑ r, V x r).IsHermitian) (e : ℝ),
          (Finset.univ.filter fun i => |hH.eigenvalues i - e| ≤ ε L).card =
            Nat.card (CommutingPairConjugacyClass G) ∧
          (∀ i, |hH.eigenvalues i - e| ≤ ε L ∨ e + 1 / 2 ≤ hH.eigenvalues i) ∧
          ∀ i, |hH.eigenvalues₀ i -
                (e + (isHermitian_quantumDoubleKHamiltonian width height).eigenvalues₀ i)| ≤
              J * c₁ * (isHermitian_quantumDoubleKHamiltonian width height).eigenvalues₀ i +
                ε L := by
  obtain ⟨J₀, hJ₀, c₁, hc₁, ε, hε, L₀, h⟩ :=
    exists_quantumDoubleK_stability.{u} κ hcf hβ hβα hα1 hf hf0
  obtain ⟨L₁, hL₁⟩ := Filter.eventually_atTop.mp
    ((hε.hasRapidDecay hβ).tendsto_zero.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2))
  refine ⟨J₀, hJ₀, c₁, hc₁, ε, hε, max L₀ L₁, ?_⟩
  intro G _ _ _ L width height _ _ _ _ hL hw hh hw' hh' N V J hJ hJ1 hV hVh hVn
  obtain ⟨P, e, hP, htr, hc, h1, h2, h3⟩ := h L width height ((le_max_left _ _).trans hL) hw hh hw'
    hh' N V J hJ hJ1 hV hVh hVn
  have hH : (quantumDoubleKHamiltonian G width height + ∑ x, ∑ r, V x r).IsHermitian :=
    (isHermitian_quantumDoubleKHamiltonian width height).add (isSelfAdjoint_sum _ fun x _ =>
      isSelfAdjoint_sum _ fun r _ => (hVh x r).isSelfAdjoint)
  have hε1 := hL₁ L ((le_max_right _ _).trans hL)
  refine ⟨hH, e, ?_, hH.eigenvalues_of_patch hP hc h1 h2 hε1, h3 hH⟩
  exact_mod_cast (hH.card_eigenvalues_of_patch hP hc h1 h2 hε1).trans htr

end TNLean.PEPS
