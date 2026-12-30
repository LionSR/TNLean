/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.Models
public import TNLean.MPS.Tensor.GroundSpace.GroundSpace
public import TNLean.MPS.Tensor.Overlap
import TNLean.MPS.Tensor.Words.CyclicTraceForcedBond
import TNLean.MPS.Tensor.Words.LetterSpan
import TNLean.MPS.Tensor.Words.Basic
import TNLean.MPS.ParentHamiltonian.Interaction.PrimeLengthBondDimensionDichotomy
import TNLean.MPS.Tensor.Gauge.GaugeUniqueness
import TNLean.MPS.Operator.DensityOperator.PeriodicFiniteRepresentation
import TNLean.MPS.ParentHamiltonian.Interaction.FiniteVolumeConstraintPropagation

/-!
# The finite-prefix ground-state construction for the product branch

For a normal bond-one tensor, actual periodic product amplitudes are
nonzero at every positive volume. A local MPS-space inclusion in the
kernel of the fixed interaction therefore supplies an actual
zero-momentum ground vector at every permitted short volume as well.
Global uniqueness then gives the same single bond-one ground family at
all positive lengths, with no short-vector representation premise.

**Scope restriction (bond-one branch):** this discharges the finite-prefix
step when the normal tensor derived in the eventual branch has bond one.
At larger bond dimension the seven-site counterexample shows that uniqueness
in every volume need not supply a short zero-momentum vector. See
`docs/paper-gaps/spwc10_ground_state_dichotomy_quantifiers.tex`.
For a nonzero bond-one input the same tensor suffices as soon as the
ring contains one local term, even if the complement is empty.

Source: SPWC10, arXiv:0909.5347, Theorem 5 and proof, main.tex lines 850--880.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace MPSTensor

variable {d L : ℕ}

/-- Normality supplies a nonzero letter; the bond-one product formula
then proves actual state nonvanishing at every positive length.
Source: SPWC10, Theorem 5, lines 850--880, product-branch specialization. -/
theorem mpvState_ne_zero_of_normal_bondOne (B : MPSTensor d 1)
    (hB : Kraus.IsNormal B) (M : ℕ) (hM : 0 < M) : mpvState B M ≠ 0 := by
  obtain ⟨σ, hσ⟩ := exists_mpv_ne_zero_of_bondOne B (exists_apply_ne_zero_of_isNormal hB) hM
  intro hzero
  apply hσ
  simpa only [mpvState_apply, PiLp.zero_apply] using
    congrArg (fun v : MPVSpace (Fin d) M ↦ v σ) hzero

/-- The actual derived local-kernel inclusion gives nonzero
zero-momentum ground vectors at every permitted positive length in the
normal bond-one branch. In particular it covers the entire finite prefix.
Source: SPWC10, Theorem 5 proof, lines 873--880, product-branch specialization. -/
theorem exists_cyclic_ground_of_normal_bondOne_local_kernel
    (h : Matrix (Cfg d L) (Cfg d L) ℂ) (B : MPSTensor d 1)
    (hB : Kraus.IsNormal B) (hker : ((groundSpace B L).map (WithLp.linearEquiv 2 ℂ
        _).symm.toLinearMap) ≤ LinearMap.ker (Matrix.toEuclideanLin h))
    (M : ℕ) [NeZero M] (hLM : L ≤ M) :
    ∃ ψ : MPVSpace (Fin d) M, ψ ≠ 0 ∧
      Matrix.toEuclideanLin (ManyBody.Interaction.translationInvariant M h).hamiltonian ψ = 0 ∧
      ∀ (s : Fin M) (σ : Fin M → Fin d), ψ (fun k ↦ σ (k + s)) = ψ σ := by
  exact ⟨mpvState B M, mpvState_ne_zero_of_normal_bondOne B hB M (NeZero.pos M),
    toEuclideanLin_hamiltonian_translationInvariant_mpvState_eq_zero_of_map_groundSpace_le_ker
      B h hker hLM,
    mpvState_cyclic_invariant B⟩

/-- All-volume uniqueness for the translates on the ring of a local matrix identifies the actual
product vectors as one uniform bond-one family, including every positive short volume. No short
MPS representation or zero-momentum premise is assumed. Source: SPWC10, Theorem 5,
lines 850--880, normal bond-one branch. -/
theorem uniform_bondOne_ground_family_translationInvariant_of_normal_local_kernel
    (h : Matrix (Cfg d L) (Cfg d L) ℂ)
    (hUnique : ∀ M [NeZero M], L ≤ M →
      Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin
      (ManyBody.Interaction.translationInvariant M h).hamiltonian)) = 1)
    (B : MPSTensor d 1) (hB : Kraus.IsNormal B)
    (hker : ((groundSpace B L).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) ≤ LinearMap.ker
        (Matrix.toEuclideanLin h)) :
    ∀ M [NeZero M], L ≤ M → mpvState B M ≠ 0 ∧
      LinearMap.ker (Matrix.toEuclideanLin
        (ManyBody.Interaction.translationInvariant M h).hamiltonian) = ℂ ∙ mpvState B M := by
  intro M _ hLM
  have hnonzero := mpvState_ne_zero_of_normal_bondOne B hB M (NeZero.pos M)
  have hzero :=
    toEuclideanLin_hamiltonian_translationInvariant_mpvState_eq_zero_of_map_groundSpace_le_ker
      B h hker hLM
  exact ⟨hnonzero, eq_span_singleton_of_mem_of_finrank_eq_one (hUnique M hLM) hzero hnonzero⟩

/-- One nonzero product ground vector at any permitted length forces
the *same* bond-one tensor to generate the unique ground lines at every
permitted positive length. This strengthens the product branch of SPWC10,
Theorem 5, lines 861--880. -/
theorem uniform_bondOne_ground_family_of_finite_ring
    (h : Matrix (Cfg d L) (Cfg d L) ℂ) (hh : h.PosSemidef)
    (hUnique : ∀ M [NeZero M], L ≤ M →
      Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin
        (ManyBody.Interaction.translationInvariant M h).hamiltonian)) = 1)
    {N : ℕ} [NeZero N] (A : MPSTensor d 1) (hLN : L ≤ N)
    (hA : mpvState A N ≠ 0)
    (hzero : Matrix.toEuclideanLin
        (ManyBody.Interaction.translationInvariant N h).hamiltonian (mpvState A N) = 0) :
    ∀ M [NeZero M], L ≤ M → mpvState A M ≠ 0 ∧
      LinearMap.ker (Matrix.toEuclideanLin
        (ManyBody.Interaction.translationInvariant M h).hamiltonian) = ℂ ∙ mpvState A M := by
  have hne : ∃ σ : Cfg d N, MPTensor.mpv A σ ≠ 0 := by
    by_contra! hz
    exact hA (PiLp.ext fun σ ↦ hz σ)
  obtain ⟨a, ha⟩ := exists_apply_ne_zero_of_mpv_ne_zero A (NeZero.pos N) hne
  have hn : Kraus.IsNormal A := isNormal_of_bondOne a (by
    intro he
    exact ha (by ext i j; simpa [Subsingleton.elim i 0, Subsingleton.elim j 0] using he))
  intro M _ hLM
  exact normal_ground_family_of_length_bound h hh hUnique A hn
    (by simpa [wordSpanBound] using hLN) hzero
    M (max_le hLM (show 1 ≤ M from NeZero.pos M))

end MPSTensor
