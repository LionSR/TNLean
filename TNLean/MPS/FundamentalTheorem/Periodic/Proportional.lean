/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.DirectSum.SectorDecomposition
public import TNLean.MPS.FundamentalTheorem.Periodic.RepeatedBlocks
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import TNLean.MPS.CanonicalForm.Periodic.SectorNormalization

/-!
# The fundamental theorem for tensors in irreducible form, proportional case

Two tensors in irreducible form with proportional matrix product vectors have the same bases of
periodic tensors, up to a bijection, unit phases and similarities. If a periodic block of the
first tensor were not repeated with any block of the second, its vectors would be linearly
independent of the vectors of the second basis at all large common multiples of the periods, so
the sum of the powers of its multiplicities would vanish there. This is impossible, since the
multiplicities are nonzero.

## Main results

* `SectorDecomposition.exists_hetRepeatedBlocks_of_mpvState_eq_sum`: if the vectors of a tensor lie
  in the span of those of a family, every block is repeated with a member of the family.
* `SectorDecomposition.exists_hetRepeatedBlocks_of_eventuallyProportional`: every block of one
  tensor is repeated with a block of the other.
* `fundamentalTheorem_periodic_proportional_sectorDecomposition`: the bijection, for given periods.
* `fundamentalTheorem_periodic_proportional_irreducibleForm`: the source theorem, with the periods
  derived from irreducibility and spectral radius one.

## Reference

* De las Cuevas, Cirac, Schuch, Perez-Garcia,
  *Irreducible forms of Matrix Product States: Theory and Applications*,
  arXiv:1708.00029, theorem `thm:bd`, lines 613--631.
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators Matrix.Norms.Operator

namespace MPSTensor

variable {α : Type*} [Fintype α]

/-- If the matrix product vectors of a tensor in irreducible form are, at all large lengths,
combinations of the vectors of a finite family of pairwise non-repeated periodic tensors, then
every periodic block of the tensor is repeated with a member of the family.

Source: arXiv:1708.00029, proof of theorem `thm:bd`, lines 630--631. -/
theorem SectorDecomposition.exists_hetRepeatedBlocks_of_mpvState_eq_sum
    {κ : Type*} [Fintype κ] {dimB : κ → ℕ} {B : (k : κ) → MPTensor α (Fin (dimB k))}
    {P : SectorDecomposition α} {periodP : Fin P.basisCount → ℕ} {periodB : κ → ℕ}
    (hPerP : ∀ j, IsSpectrallyPeriodic (periodP j) (P.basis j))
    (hPerB : ∀ k, IsSpectrallyPeriodic (periodB k) (B k))
    (hNonRepP : ∀ i j, i ≠ j → ¬ HetRepeatedBlocks (P.basis i) (P.basis j))
    (hNonRepB : ∀ i j, i ≠ j → ¬ HetRepeatedBlocks (B i) (B j))
    (hSpan : ∀ᶠ N in Filter.atTop, ∃ b : κ → ℂ,
      mpvState P.toTensor N = ∑ k, b k • mpvState (B k) N) (j : Fin P.basisCount) :
    ∃ k, HetRepeatedBlocks (P.basis j) (B k) := by
  -- the blocks of `P` repeated with no member of the family, together with the whole family
  let ι := {j // ∀ k, ¬ HetRepeatedBlocks (P.basis j) (B k)} ⊕ κ
  let dim : ι → ℕ := Sum.elim (fun j => P.basisDim j) dimB
  let C : (x : ι) → MPTensor α (Fin (dim x)) :=
    Sum.rec (motive := fun x => MPTensor α (Fin (dim x))) (fun j => P.basis j) B
  let period : ι → ℕ := Sum.elim (fun j => periodP j) periodB
  let : Fintype ι := Fintype.ofFinite ι
  have hLI := eventually_linearIndependent_of_isSpectrallyPeriodic C (period := period)
    (by rintro (j | k); exacts [hPerP j, hPerB k])
    (by
      rintro (i | k) (j | l) h
      exacts [hNonRepP i j fun hij => h (congrArg Sum.inl (Subtype.ext hij)), i.property l,
        fun hr => j.property k hr.symm, hNonRepB k l fun hkl => h (congrArg Sum.inr hkl)])
  refine P.exists_rel_of_mpvState_eq_sum (p := Finset.univ.lcm period)
    (fun j k => HetRepeatedBlocks (P.basis j) (B k)) (fun N k => mpvState (B k) N)
    (fun j k h N _ => ?_) (Nat.pos_of_ne_zero fun h => ?_) ?_ hSpan j
  · obtain ⟨ζ, -, hζ⟩ := hetRepeatedBlocks_iff_exists_scalarGaugeEquiv.1 h
    exact ⟨ζ ^ N, PiLp.ext fun σ => by simpa using hζ.mpv_eq σ⟩
  · obtain ⟨j | k, -, h0⟩ := Finset.lcm_eq_zero_iff.1 h
    exacts [(hPerP j).period_pos.ne' h0, (hPerB k).period_pos.ne' h0]
  · filter_upwards [hLI] with N h hN
    convert h.comp (fun x => ⟨x, (Finset.dvd_lcm (Finset.mem_univ x)).trans hN⟩)
      (fun x y hxy => congrArg Subtype.val hxy) using 1
    exact funext (Sum.rec (fun _ => rfl) fun _ => rfl)

/-- Every periodic block of a tensor in irreducible form is repeated with a block of every other
such tensor whose matrix product vectors are proportional to those of the first at all large
lengths.

Source: arXiv:1708.00029, proof of theorem `thm:bd`, lines 630--631. -/
theorem SectorDecomposition.exists_hetRepeatedBlocks_of_eventuallyProportional
    {P Q : SectorDecomposition α}
    {periodP : Fin P.basisCount → ℕ} {periodQ : Fin Q.basisCount → ℕ}
    (hPerP : ∀ j, IsSpectrallyPeriodic (periodP j) (P.basis j))
    (hPerQ : ∀ k, IsSpectrallyPeriodic (periodQ k) (Q.basis k))
    (hNonRepP : ∀ i j, i ≠ j → ¬ HetRepeatedBlocks (P.basis i) (P.basis j))
    (hNonRepQ : ∀ i j, i ≠ j → ¬ HetRepeatedBlocks (Q.basis i) (Q.basis j))
    (hProp : EventuallyNonzeroProportionalMPV₂ P.toTensor Q.toTensor) (j : Fin P.basisCount) :
    ∃ k, HetRepeatedBlocks (P.basis j) (Q.basis k) := by
  refine exists_hetRepeatedBlocks_of_mpvState_eq_sum hPerP hPerQ hNonRepP hNonRepQ
    (hProp.mono fun N ⟨c, _, hEq⟩ => ⟨fun k => c * Q.coeff N k, ?_⟩) j
  have h : mpvState P.toTensor N = c • mpvState Q.toTensor N :=
    PiLp.ext fun σ => by simpa using hEq σ
  simp only [h, Q.mpvState_toTensor_eq_sum_coeff, Finset.smul_sum, smul_smul]

/-- **Fundamental theorem for matrix product states, proportional case.**

Let two tensors carry the multiplicity-bearing irreducible forms
\(A^i=\bigoplus_{j\in J}(R_j\otimes A^i_j)\) and
\(B^i=\bigoplus_{k\in K}(S_k\otimes B^i_k)\), with \(R_j\) and \(S_k\) diagonal
with nonzero entries and with pairwise non-repeated bases of periodic tensors
\(\{A_j\}\) and \(\{B_k\}\).  If the two generated matrix-product vectors are
proportional by a nonzero scalar at every sufficiently large length, then there is a bijection
\(\pi\colon J\to K\) matching each
\(A_j\) with the single \(B_{\pi(j)}\) of the same period, for which
\(A^i_j=\xi_jY_jB^i_{\pi(j)}Y_j^{-1}\) with a unit-modulus scalar \(\xi_j\) and
an invertible \(Y_j\).

Source: arXiv:1708.00029, theorem `thm:bd`, lines 613--623, over the
irreducible forms `eq:bdnr`, line 294, and `eq:Bbdnr`, line 582; the
period clause is the last clause of proposition
`equal-or-orthogonal-generalized`, lines 602--604. The source assumes proportionality at every
length.

The periods are received as input here, whereas the source derives them from
irreducibility and spectral radius one at lines 257--258. This is the working
form; the source statement, with the periods produced, is
`fundamentalTheorem_periodic_proportional_irreducibleForm`. -/
theorem fundamentalTheorem_periodic_proportional_sectorDecomposition
    (P Q : SectorDecomposition α)
    (periodP : Fin P.basisCount → ℕ)
    (periodQ : Fin Q.basisCount → ℕ)
    (hPerP : ∀ j, IsSpectrallyPeriodic (periodP j) (P.basis j))
    (hPerQ : ∀ k, IsSpectrallyPeriodic (periodQ k) (Q.basis k))
    (hNonRepP : ∀ i j, i ≠ j → ¬ HetRepeatedBlocks (P.basis i) (P.basis j))
    (hNonRepQ : ∀ i j, i ≠ j → ¬ HetRepeatedBlocks (Q.basis i) (Q.basis j))
    (hProp : EventuallyNonzeroProportionalMPV₂ P.toTensor Q.toTensor) :
    PeriodicBasisMatchingWitness P.basis Q.basis periodP periodQ := by
  obtain ⟨perm, h⟩ := exists_equiv_of_forall_exists_hetRepeatedBlocks hNonRepP hNonRepQ
    (SectorDecomposition.exists_hetRepeatedBlocks_of_eventuallyProportional
      hPerP hPerQ hNonRepP hNonRepQ hProp)
    (SectorDecomposition.exists_hetRepeatedBlocks_of_eventuallyProportional
      hPerQ hPerP hNonRepQ hNonRepP hProp.symm)
  exact ⟨perm, fun j => ⟨(hPerP j).period_eq_of_hetRepeatedBlocks (hPerQ _) (h j), h j⟩⟩

/-- **Fundamental theorem for matrix product states, proportional case, over
the source's irreducible form.**

The two block families are required only to be irreducible with transfer maps
of spectral radius one, which is the source's irreducible form at
arXiv:1708.00029, lines 248--261.  The periods are produced by the theorem,
as at lines 257--258, together with the witnesses that each block is spectrally
periodic of the produced period; the matching bijection then equates the
periods of matched blocks.

Source: arXiv:1708.00029, theorem `thm:bd`, lines 613--623, over the
irreducible forms `eq:bdnr`, line 294, and `eq:Bbdnr`, line 582. -/
theorem fundamentalTheorem_periodic_proportional_irreducibleForm
    (P Q : SectorDecomposition α)
    (hIrrP : ∀ j, Kraus.IsIrreducibleFamily (P.basis j))
    (hRadP : ∀ j,
      spectralRadius ℂ
        ((Module.End.toContinuousLinearMap
            (Matrix (Fin (P.basisDim j)) (Fin (P.basisDim j)) ℂ))
          (Kraus.mapLM (ι := α) (n := Fin (P.basisDim j)) (P.basis j))) = 1)
    (hIrrQ : ∀ k, Kraus.IsIrreducibleFamily (Q.basis k))
    (hRadQ : ∀ k,
      spectralRadius ℂ
        ((Module.End.toContinuousLinearMap
            (Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ))
          (Kraus.mapLM (ι := α) (n := Fin (Q.basisDim k)) (Q.basis k))) = 1)
    (hNonRepP : ∀ i j, i ≠ j → ¬ HetRepeatedBlocks (P.basis i) (P.basis j))
    (hNonRepQ : ∀ i j, i ≠ j → ¬ HetRepeatedBlocks (Q.basis i) (Q.basis j))
    (hProp : EventuallyNonzeroProportionalMPV₂ P.toTensor Q.toTensor) :
    ∃ (periodP : Fin P.basisCount → ℕ) (periodQ : Fin Q.basisCount → ℕ),
      (∀ j, IsSpectrallyPeriodic (periodP j) (P.basis j)) ∧
      (∀ k, IsSpectrallyPeriodic (periodQ k) (Q.basis k)) ∧
      PeriodicBasisMatchingWitness P.basis Q.basis periodP periodQ := by
  choose periodP hPerP using fun j =>
    exists_isSpectrallyPeriodic_of_irreducible_of_spectralRadius_one
      (hIrrP j) (hRadP j)
  choose periodQ hPerQ using fun k =>
    exists_isSpectrallyPeriodic_of_irreducible_of_spectralRadius_one
      (hIrrQ k) (hRadQ k)
  exact ⟨periodP, periodQ, hPerP, hPerQ,
    fundamentalTheorem_periodic_proportional_sectorDecomposition P Q periodP periodQ
      hPerP hPerQ hNonRepP hNonRepQ hProp⟩

end MPSTensor
