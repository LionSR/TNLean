/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Sites.Lattice.IntegerRectangle
public import QICLean.ManyBody.Sites.Template.LatticeDyadicRect
public import QICLean.ManyBody.Entropy.Template.CappedDyadicEntropyCover
public import QICLean.ManyBody.Sites.Template.RectangleShellCounts
public import TNLean.PEPS.AreaLaw.Polygons.SafeRectangles.InitialBoxEstimate
public import Mathlib.Data.Nat.Log
public import QICLean.ManyBody.Hamiltonian.GroundSpace
public import QICLean.ManyBody.Sites.Template.Layers
public import QICLean.ManyBody.Entropy.RegionEntropy
public import TNLean.PEPS.AreaLaw.Collar.Scales.Exponents
public import QICLean.ManyBody.Entropy.Template.TwoFamilies
public import QICLean.ManyBody.Entropy.RegionEntropyInequalities
public import QICLean.ManyBody.Entropy.Template.TemplateEntropy

/-!
# Safety inside a dilated parent rectangle

A safe parent controls every smaller rectangle contained in its dilation,
provided the smaller rectangle's safety radius plus the dilation radius
fits inside the parent's safety radius.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
September 24, 2026, proof of Proposition 9.5 (`prop:small-box`),
`08-scanner.tex`, lines 707–729, at
`openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
This is the geometric clearance step for the rectangle bootstrap.
Original formalization from the manuscript; no upstream Lean proof text reused.

## Safety of selected squares in a weak-rectangle shell

A safe rectangle controls the selected squares in its dilated shell
whenever the square and dilation radii fit in its original clearance.
This uses the safe-box condition and does not require template separation.

Source: OpenAI, A two-dimensional area law from a global spectral gap,
September 24, 2026, proof of Proposition 9.5, 08-scanner.tex, lines 717–729,
at openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a.
The scalar clearance condition is stated explicitly for this auxiliary lemma.
Original formalization from the manuscript; no upstream Lean proof text reused.

## Entropy of a weak-rectangle shell from a safe-box estimate

A pointwise safe-box estimate and the parent's safe-box clearance bound
the entropy of its actual physical shell. The weighted partition and
the safety of all selected squares are derived from the rectangle.

Source: OpenAI, A two-dimensional area law from a global spectral gap,
September 24, 2026, proof of Proposition 9.5,
08-scanner.tex, lines 717–729,
at openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a.
This is a conditional shell estimate, not the one-step entropy improvement
or Proposition 9.5 itself.
Original formalization from the manuscript; no upstream Lean proof text reused.

## Uniform weak-rectangle shell entropy at the initial exponent

The initial safe-rectangle estimate bounds the entropy of the actual shell
of the same ground vector. One nonnegative constant and one initial exponent
are chosen before every safety parameter, domain, Hamiltonian, energy,
vector, cut, parent rectangle and shell scale.

This is an auxiliary consequence at the initial existential exponent.
The pointwise safe-rectangle estimate is derived from the gapped-ground-state
hypothesis, and both the pointwise and shell estimates concern the original
vector. The arbitrary-exponent shell estimate and physical exponent
improvement remain separate results.

### References

OpenAI, *A two-dimensional area law from a global spectral gap*, September 24,
2026, Proposition 3.3 (`prop:initial-box`), `02-initial.tex`, lines 590–604,
and the rectangle-shell entropy input in the proof of Proposition 9.5
(`prop:small-box`), `08-scanner.tex`, lines 717–729, at
`openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
Original formalization from the manuscript; no upstream Lean proof text reused.
-/

@[expose] public section

open ManyBody (IntRect IsSafe rectRegion supDist)

section

namespace TNLean.PEPS.AreaLaw

/-- Safety passes from a parent to a rectangle in its dilation when the two
radii fit inside the parent's safety radius. Source: `08-scanner.tex`,
lines 723–729, in the proof of Proposition 9.5 (`prop:small-box`). -/
theorem _root_.ManyBody.IsSafe.of_subset_dilate {Λ : Finset (ℤ × ℤ)} {A : Finset ↥Λ}
    {D₀ j : ℕ} {Q Q' : IntRect} (hsafe : IsSafe Λ A D₀ Q)
    (hsub : Q'.toFinset ⊆ (Q.dilate j).toFinset)
    (hbudget : D₀ * Q'.size + j ≤ D₀ * Q.size) : IsSafe Λ A D₀ Q' := by
  intro e he z hz p hp
  by_contra! hnear
  have hzparent : z.val ∈ (Q.dilate (D₀ * Q.size)).toFinset :=
    Q.toFinset_dilate_mono (d := j + D₀ * Q'.size) (by omega)
      (IntRect.mem_dilate_of_supDist_le (hsub hp) hnear)
  rw [IntRect.toFinset_dilate] at hzparent
  obtain ⟨v, hv, hvz⟩ := Finset.mem_biUnion.mp hzparent
  have hfar := hsafe e he z hz v hv
  obtain ⟨hx, hy⟩ := Finset.mem_product.mp hvz
  simp only [Finset.mem_Icc, supDist] at hx hy hfar
  omega

end TNLean.PEPS.AreaLaw

end

section

namespace TNLean.PEPS.AreaLaw

/-- Every selected square is safe when the cap and dilation radii fit in the
parent clearance. Source: proof of Proposition 9.5, 08-scanner.tex,
lines 723–729. -/
theorem _root_.ManyBody.IsSafe.isSafe_cappedDyadicPartition_shell
    {Λ : Finset (ℤ × ℤ)} {A : Finset ↥Λ} {D₀ : ℕ} {Q : IntRect}
    (hsafe : IsSafe Λ A D₀ Q) (j L K k : ℕ) (z : ℤ × ℤ)
    (hj : j ≤ L) (hcap : 2 ^ K ≤ L)
    (hbudget : D₀ * L + L ≤ D₀ * Q.size)
    (hcell : (k, z) ∈ ManyBody.cappedDyadicPartition
      ((Q.dilate j).toFinset \ Q.toFinset) K) :
    IsSafe Λ A D₀ (ManyBody.latticeDyadicRect k z) := by
  obtain ⟨hk, hsub, _⟩ := (ManyBody.mem_cappedDyadicPartition _ _ _ _).mp hcell
  have hsize : (ManyBody.latticeDyadicRect k z).size ≤ L := by
    rw [ManyBody.size_latticeDyadicRect]
    exact (Nat.pow_le_pow_right (n := 2) (by decide) hk).trans hcap
  have hcellBudget : D₀ * (ManyBody.latticeDyadicRect k z).size + j ≤ D₀ * Q.size :=
    (Nat.add_le_add (Nat.mul_le_mul_left D₀ hsize) hj).trans hbudget
  apply hsafe.of_subset_dilate (j := j) ?_ hcellBudget
  simpa only [ManyBody.toFinset_latticeDyadicRect] using
    hsub.trans Finset.sdiff_subset

end TNLean.PEPS.AreaLaw

end

section

namespace TNLean.PEPS.AreaLaw

/-- The actual shell entropy under a pointwise estimate on safe rectangles.
Source: proof of Proposition 9.5, 08-scanner.tex, lines 717–729.
The explicit scalar budget supplies the selected squares' clearance. -/
theorem _root_.ManyBody.IntRect.regionEntropy_shell_le_of_safe_box
    (Λ : Finset (ℤ × ℤ)) (q D₀ : ℕ) (Ω : EuclideanSpace ℂ (↥Λ → Fin q)) (hΩ : ‖Ω‖ = 1)
    (A : Finset ↥Λ) (Q : IntRect) (hsafe : IsSafe Λ A D₀ Q)
    (j L K : ℕ) (hj : j ≤ L) (hL : L ≤ Q.size)
    (hlo : 2 ^ K ≤ L) (hhi : L < 2 ^ (K + 1))
    (hbudget : D₀ * L + L ≤ D₀ * Q.size)
    (e C : ℝ) (he : 0 < e) (hC : 0 ≤ C)
    (hbox : ∀ Q' : IntRect, IsSafe Λ A D₀ Q' →
      ManyBody.regionEntropy Ω (rectRegion A Q') ≤ C * (Q'.size : ℝ) ^ (1 + e)) :
    ManyBody.regionEntropy Ω
      (A.filter fun x ↦ x.val ∈ (Q.dilate j).toFinset \ Q.toFinset) ≤
      C * (24 + 64 / ((2 : ℝ) ^ e - 1)) * (Q.size : ℝ) * (L : ℝ) ^ e := by
  have hsafeCells : ∀ c ∈ ManyBody.cappedDyadicPartition
      ((Q.dilate j).toFinset \ Q.toFinset) K,
      IsSafe Λ A D₀ (ManyBody.latticeDyadicRect c.1 c.2) := by
    intro c hc
    exact hsafe.isSafe_cappedDyadicPartition_shell j L K c.1 c.2 hj hlo hbudget hc
  have hcover := ManyBody.regionEntropy_filter_le_weighted_cover
    Λ q D₀ Ω hΩ A ((Q.dilate j).toFinset \ Q.toFinset) K e C hsafeCells hbox
  have hweighted := mul_le_mul_of_nonneg_left
    (Q.sum_rpow_cappedDyadicPartition_shell_le j L K hj hL hlo hhi e he) hC
  exact hcover.trans (by simpa only [mul_assoc] using hweighted)

end TNLean.PEPS.AreaLaw

end

open ManyBody (abs_regionEntropy_filter_union_sub_le)

